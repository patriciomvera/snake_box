import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436734566) (lf 57349) (lf 57349)) (lf 4228243495) (lf 1794139) (lf 140754468831452)) (node (lf 13825851536) (lf 4228341787) (lf 53332690051105) (lf 3326235)) (node (lf 990879889489084564) (lf 954875284410613892) (lf 1080992019110232232) (lf 10469212167)) (node (lf 10847144907794660253702) (lf 909391) (lf 8855513644349823500462) (lf 109962706092076))) (node (node (node (lf 10000343173) (lf 131956428636256) (lf 10000343173) (lf 10000343173)) (lf 62125695688749) (lf 68725987057755) (lf 140754603065566)) (node (lf 14027202705) (lf 8389140525) (lf 8302034753247350751392) (lf 3277107)) (node (lf 18143888220177) (lf 128107668906121) (lf 1071986469458690218) (lf 524312)) (node (lf 22542538801160) (lf 132505178579145) (lf 141303419347177) (lf 116560715481146))) (node (node (lf 40133852274697) (lf 97318524526761) (lf 123709890978005) (lf 1157564759124410608)) (node (lf 14295408773) (lf 11732696719070832476190) (lf 7315677253) (lf 3342663)) (node (lf 1335331) (lf 1794253) (lf 110016824881924623630434348) (lf 10469507100)) (node (lf 96218878664867) (lf 51132995625029) (lf 1007667) (lf 16643981376))) (node (node (lf 95118293082253) (lf 1507492) (lf 9298167940976811344076) (lf 3211529)) (node (lf 14631256219) (lf 1614019) (lf 1071984270166999238) (lf 3211615)) (node (lf 3020234789) (lf 7315628109) (lf 62129856929839) (lf 11274838056)) (node (lf 130303739125925) (lf 1777875) (lf 136904768684216) (lf 16912449603)))) (node (node (node (node (lf 9518817198302440767492) (lf 16644694136) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 6241869851) (lf 140754468831452)) (node (lf 2214731785) (lf 105015911211163) (lf 53332622934048) (lf 3211559)) (node (lf 2214846491) (lf 15503794375) (lf 7449976939) (lf 524295)) (node (lf 11745435815) (lf 1958095) (lf 1974385) (lf 123156845821996))) (node (node (node (lf 11074117765) (lf 131956831289446) (lf 11074117765) (lf 11074117765)) (lf 35737416605737) (lf 53332555767885) (lf 140203706269886)) (node (lf 1220629) (lf 1423205655862673436) (lf 9445746396616225063072) (lf 3244349)) (node (lf 53328528777233) (lf 8560262142083443769480) (lf 62129722712109) (lf 647192)) (node (lf 8560118009301034123428) (lf 123709085524113) (lf 9445818464107210014928) (lf 136351925076026))) (node (node (lf 79791760605864921497911300) (lf 132503030833321) (lf 121510733455517) (lf 1157563659344281824)) (node (lf 1677885448) (lf 17114325167) (lf 7248560164) (lf 3260747)) (node (lf 3615787041520735256611) (lf 1794243) (lf 139104396091597) (lf 10469629980)) (node (lf 129205167038635) (lf 50583239802948) (lf 549504032302579762) (lf 1695811))) (node (node (lf 112711552966797) (lf 12349374612) (lf 53332690034719) (lf 3162383)) (node (lf 6241361941) (lf 1613893) (lf 1071983720075411622) (lf 3342687)) (node (lf 11342749859) (lf 15906513101) (lf 69826438324327) (lf 13892911144)) (node (lf 792728653582860428) (lf 1728711) (lf 8389615675) (lf 13422420040)))) (node (node (node (node (lf 13020446852) (lf 17047347326) (lf 13020446852) (lf 13020446852)) (lf 16040452267) (lf 14967087323) (lf 69826438225983)) (node (lf 5436088337) (lf 12550750362) (lf 141302345490593) (lf 3195179)) (node (lf 423372451981025306) (lf 40136939708425) (lf 7181459499) (lf 15033171975)) (node (lf 15503581351) (lf 62128917192781) (lf 62129722499121) (lf 138550008840236))) (node (node (node (lf 13221798021) (lf 136355548954736) (lf 13221798021) (lf 13221798021)) (lf 62126769446957) (lf 53332555702301) (lf 141304358969585)) (node (lf 15944596496389) (lf 35738356244511) (lf 811043) (lf 3309887)) (node (lf 53330676293657) (lf 876621) (lf 7584194637) (lf 15435874328)) (node (lf 1400875) (lf 1728595) (lf 9445818464106941382832) (lf 1597504))) (node (node (lf 92368641532036) (lf 1080961229026328744) (lf 123709890928797) (lf 3227907)) (node (lf 50031738724379) (lf 35738356162593) (lf 1892455) (lf 3211601)) (node (lf 11476983971) (lf 1679437) (lf 1135039063399416012) (lf 126454307012636)) (node (lf 1053937981860438178) (lf 50583239688212) (lf 8121147495) (lf 14228676692))) (node (node (lf 647185) (lf 12752191654) (lf 12913288357382577569822) (lf 3293455)) (node (lf 121506840682651) (lf 46734412128261) (lf 136904835915977) (lf 3244399)) (node (lf 11342749829) (lf 15906611405) (lf 110621361578709332567638062) (lf 131952670539816)) (node (lf 1062946280693858444) (lf 14564368585) (lf 8255266875) (lf 131954818023496)))) (node (node (node (node (lf 4630585349) (lf 136353669906516) (lf 4630585349) (lf 4630585349)) (lf 8781505959783715651750) (lf 14698569883) (lf 572024230268092478)) (node (lf 10805715081) (lf 3959791645) (lf 123709622460577) (lf 3178801)) (node (lf 53328528793629) (lf 40136872591368) (lf 15906726059) (lf 10469212184)) (node (lf 26940786663433) (lf 62127843385361) (lf 62129655382064) (lf 13087752250))) (node (node (node (lf 581639) (lf 139654620758136) (lf 581639) (lf 581639)) (lf 62125695639569) (lf 68725718556701) (lf 141304224751841)) (node (lf 10182728842672787832836) (lf 69823216705583) (lf 15772475619) (lf 3227973)) (node (lf 123705863938193) (lf 876635) (lf 62129722466349) (lf 17046683672)) (node (lf 58827831861283) (lf 1745107) (lf 974931) (lf 14227767360))) (node (node (lf 9887797112474236461060) (lf 3959840803) (lf 139103053717709) (lf 3293443)) (node (lf 10404369013426366930962) (lf 565315) (lf 531485236082262054) (lf 3195219)) (node (lf 24741763391523) (lf 5436448781) (lf 1135039063399170220) (lf 139648446742556)) (node (lf 7315267629) (lf 990910679573217428) (lf 141303956185273) (lf 15436636262))) (node (node (lf 9961593105864873607174) (lf 16711622825) (lf 17114587355) (lf 3162395)) (node (lf 88521223348365) (lf 112713432342661) (lf 136905372803241) (lf 3252619)) (node (lf 25841275035683) (lf 1695823) (lf 140203907735783) (lf 102266124582956)) (node (lf 4228259887) (lf 16711885001) (lf 8389615709) (lf 14227767375))))) (node (node (node (node (node (lf 155655) (lf 16107044943) (lf 155655) (lf 155655)) (lf 7449468967) (lf 6376104027) (lf 17181941996)) (node (lf 1187857) (lf 8254906427) (lf 53332689952801) (lf 3178785)) (node (lf 990879889489084556) (lf 1630279) (lf 1117020816129196200) (lf 11274616839)) (node (lf 10847144907794593103878) (lf 1712335) (lf 9372026984762365821102) (lf 11543371820))) (node (node (node (lf 11074084997) (lf 136354475212896) (lf 11074084997) (lf 11074084997)) (lf 35737416622121) (lf 53332555816989) (lf 140754603065534)) (node (lf 7674638256168252833928) (lf 8389140509) (lf 9445746397716005191840) (lf 3309875)) (node (lf 35736342732825) (lf 8560262142083443769540) (lf 1941613) (lf 548888)) (node (lf 26391030841352) (lf 132506252353741) (lf 141303419347153) (lf 123157785346106))) (node (node (lf 40134926016521) (lf 132503030849709) (lf 139103322218715) (lf 1157564759124410592)) (node (lf 116558702747780) (lf 12819325103) (lf 6644342821) (lf 3162443)) (node (lf 2617548835) (lf 1925325) (lf 139104396091627) (lf 10469531676)) (node (lf 102816082665643) (lf 51132995624981) (lf 811091) (lf 16912449600))) (node (node (lf 112710479126669) (lf 1507476) (lf 8265136760400524181660) (lf 3227913)) (node (lf 1286173) (lf 1630403) (lf 1071984270166999206) (lf 3244383)) (node (lf 2751766533) (lf 7315496973) (lf 69826572574823) (lf 13087604776)) (node (lf 130303739125901) (lf 1827033) (lf 8523849851) (lf 16913031292)))) (node (node (node (node (lf 1335429) (lf 16912449615) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 6376087635) (lf 2089087)) (node (lf 3288473609) (lf 12752216234) (lf 53332622835744) (lf 3227943)) (node (lf 4228128799) (lf 1035941177416278210) (lf 7315742763) (lf 1597447)) (node (lf 15503532199) (lf 1712209) (lf 62129856946257) (lf 126455380754476))) (node (node (node (lf 13221601413) (lf 136354877866086) (lf 13221601413) (lf 13221601413)) (lf 26941055115281) (lf 68725987057749) (lf 141304359002361)) (node (lf 15944596496403) (lf 1423205656265326620) (lf 1859683) (lf 3277117)) (node (lf 53330676293661) (lf 647245) (lf 8389501035) (lf 1695768)) (node (lf 8560118005452542083208) (lf 132505178546321) (lf 9445818464107210014896) (lf 138550948364346))) (node (node (lf 92918464454789) (lf 132503030833297) (lf 139103053766813) (lf 3162371)) (node (lf 2147688456) (lf 139650796044462) (lf 6577225764) (lf 3293515)) (node (lf 11208532131) (lf 1925315) (lf 139104396091565) (lf 13892812828)) (node (lf 102816082649251) (lf 50583239802900) (lf 1859795) (lf 1597519))) (node (node (lf 918820095555379332) (lf 12819308711) (lf 69825498701855) (lf 3211535)) (node (lf 3394345040695296950284) (lf 5167980613) (lf 136905372803303) (lf 3178861)) (node (lf 11611185315) (lf 14832738501) (lf 69826438324271) (lf 116559507521576)) (node (lf 1062946280693907620) (lf 1827015) (lf 8523833451) (lf 13893173320)))) (node (node (node (node (lf 1089541) (lf 123159530176596) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 14832853203) (lf 572024230805094494)) (node (lf 5436219409) (lf 4362559533) (lf 141302345474265) (lf 3244331)) (node (lf 1318945) (lf 44535120453641) (lf 4501501009324950700074) (lf 16107044871)) (node (lf 1035923583082487970) (lf 53331750395921) (lf 62129789829200) (lf 139649520484396))) (node (node (node (lf 7231862348606289805445) (lf 138554572243056) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62125695672337) (lf 68725987057693) (lf 141304358969569)) (node (lf 46731190542357) (lf 69823350956091) (lf 7181492323) (lf 3350935)) (node (lf 53330676293649) (lf 745551) (lf 7584194605) (lf 16107044888)) (node (lf 32438613270563) (lf 6107603027) (lf 9445818463007429755056) (lf 13422362688))) (node (node (lf 109960827576452) (lf 1080961229026328720) (lf 139103322218701) (lf 3252619)) (node (lf 50031738707987) (lf 4362477601) (lf 61029808365607) (lf 3244369)) (node (lf 15235113123) (lf 5436448837) (lf 1135039063399415980) (lf 131951865233436)) (node (lf 1053944579064422562) (lf 121510599237843) (lf 8523800679) (lf 15033172035))) (node (node (lf 385055) (lf 1515689) (lf 15101321435) (lf 3326223)) (node (lf 86322065875085) (lf 5704818693) (lf 136904835915945) (lf 3285391)) (node (lf 11611185285) (lf 14832738445) (lf 110621361574202983892762670) (lf 136350717116456)) (node (lf 1433647) (lf 16711885013) (lf 8255135803) (lf 136352864600136)))) (node (node (node (node (lf 2483200005) (lf 138552693194836) (lf 2483200005) (lf 2483200005)) (lf 1450033) (lf 999920078253867162) (lf 572022031244836926)) (node (lf 11879456905) (lf 8389091373) (lf 141302345441441) (lf 3309873)) (node (lf 35736342749209) (lf 43985364631560) (lf 16040943843) (lf 11274616856)) (node (lf 26940786647049) (lf 62128917192721) (lf 141303419363565) (lf 109963645616186))) (node (node (node (lf 1122313) (lf 139654889193596) (lf 1122313) (lf 1122313)) (lf 62126769446929) (lf 105181121531399715726917660) (lf 141304224686305)) (node (lf 10537312389) (lf 69823216705567) (lf 15504007331) (lf 3293509)) (node (lf 10805805200) (lf 12175328519692063703106) (lf 8389501005) (lf 92369446043676)) (node (lf 10994520702001000833058) (lf 14698586323) (lf 974899) (lf 15033172032))) (node (node (lf 9887797121270329483268) (lf 3959840787) (lf 121510330736797) (lf 3326211)) (node (lf 120409073885339) (lf 581699) (lf 531481387455791142) (lf 3178845)) (node (lf 2751766563) (lf 6241755205) (lf 1957999) (lf 94569274638376)) (node (lf 3020201997) (lf 972894631594852500) (lf 140754200363224) (lf 16107044931))) (node (node (lf 1433745) (lf 1531963) (lf 1144037465621479630) (lf 3195163)) (node (lf 121506840682645) (lf 117111478853765) (lf 132506789159081) (lf 3187075)) (node (lf 56627600613411) (lf 663631) (lf 132507192058031) (lf 11543248940)) (node (lf 7449485359) (lf 123709622493385) (lf 8389501021) (lf 14228774996))))) (node (node (node (node (node (lf 286727) (lf 16107823216) (lf 286727) (lf 286727)) (lf 7449600047) (lf 6241869907) (lf 17181941980)) (node (lf 1140957193) (lf 3959840811) (lf 53332555735073) (lf 3211553)) (node (lf 990878240020267148) (lf 12027628456416746422278) (lf 1117024664621220008) (lf 11543085063)) (node (lf 96218610196643) (lf 1695943) (lf 9372026984762097385646) (lf 13892943916))) (node (node (node (lf 13221568645) (lf 138553498501216) (lf 13221568645) (lf 13221568645)) (lf 62125695688745) (lf 68725718605909) (lf 140754602934462)) (node (lf 1812111379) (lf 8388976669) (lf 9445746397716005126304) (lf 3178813)) (node (lf 53328528777241) (lf 7969930299079227113608) (lf 7584194667) (lf 1597464)) (node (lf 26391030824968) (lf 123709085556881) (lf 141303419347121) (lf 126456320278586))) (node (node (lf 40134926082057) (lf 132503030849705) (lf 123709890977949) (lf 1157564759124345056)) (node (lf 18143619751945) (lf 17114325179) (lf 7315431461) (lf 3195211)) (node (lf 2886000675) (lf 1794255) (lf 132507057873069) (lf 13087506460)) (node (lf 102815948431523) (lf 46734814781461) (lf 811059) (lf 17046683712))) (node (node (lf 95118293049477) (lf 12349374612) (lf 1826911) (lf 3178765)) (node (lf 18143888236565) (lf 1728707) (lf 1044962122311188646) (lf 3277151)) (node (lf 3020201989) (lf 14027432133) (lf 62129856897071) (lf 109962437656616)) (node (lf 130304007577765) (lf 1777863) (lf 8389615723) (lf 17046683715)))) (node (node (node (node (lf 1597573) (lf 16913129596) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 8255168603) (lf 69827243663455)) (node (lf 5435957257) (lf 12752216218) (lf 53332488618016) (lf 3309863)) (node (lf 6375612447) (lf 1646665) (lf 7449960547) (lf 1695751)) (node (lf 11745419427) (lf 53331750395977) (lf 62129856946225) (lf 131952938975276))) (node (node (node (lf 11074183301) (lf 138553901154406) (lf 11074183301) (lf 11074183301)) (lf 62125695672361) (lf 53332555767837) (lf 141304359002353)) (node (lf 46730922074131) (lf 1564735) (lf 843875) (lf 3326269)) (node (lf 35736342700049) (lf 630851) (lf 7315742765) (lf 14227767320)) (node (lf 8560118009301034123400) (lf 132506252353681) (lf 8892402629997261095088) (lf 139650460008506))) (node (node (lf 110510650499205) (lf 132503030800529) (lf 123709890928845) (lf 3187075)) (node (lf 17593863929864) (lf 4362592305) (lf 59380205125668) (lf 3342667)) (node (lf 11476967587) (lf 1925339) (lf 132507057627309) (lf 116558702215196)) (node (lf 129205167055019) (lf 46734747664404) (lf 1851602) (lf 1695939))) (node (node (lf 918828891648401540) (lf 1564857) (lf 69825364451359) (lf 3244303)) (node (lf 88521223397525) (lf 5704851525) (lf 132506789404873) (lf 3309933)) (node (lf 11611218085) (lf 15906480325) (lf 69826438291503) (lf 123156577386536)) (node (lf 1062946280693907596) (lf 122060287918278) (lf 8523833435) (lf 116561655005256)))) (node (node (node (node (lf 872488965) (lf 126458065109076) (lf 872488965) (lf 872488965)) (lf 16040452263) (lf 14832853147) (lf 572024230805094462)) (node (lf 2951695242168969035784) (lf 4362559517) (lf 123709890896033) (lf 3260715)) (node (lf 18144022470681) (lf 44535120437257) (lf 16040960235) (lf 16912449543)) (node (lf 1384489) (lf 62128917192777) (lf 62129789829168) (lf 12482773050))) (node (node (node (lf 73735) (lf 139654083887216) (lf 73735) (lf 73735)) (lf 35737416572945) (lf 68725718556749) (lf 141304358904033)) (node (lf 46730922074117) (lf 69823350956079) (lf 6913024035) (lf 3178821)) (node (lf 87046200935750735069642768) (lf 876623) (lf 68727060930637) (lf 16643981336)) (node (lf 58826892337187) (lf 5704933395) (lf 1007735) (lf 647232))) (node (node (lf 109962438189188) (lf 1080961229026295952) (lf 123709890863261) (lf 3260675)) (node (lf 10404224882845128286226) (lf 35738289045536) (lf 61029808136231) (lf 3293521)) (node (lf 1017906985415508131) (lf 6241787981) (lf 1080994218401956012) (lf 136349911810076)) (node (lf 1417261) (lf 121510330785941) (lf 2039929) (lf 15033983072))) (node (node (lf 647199) (lf 2039993) (lf 140202833862875) (lf 3227925)) (node (lf 121506572230805) (lf 97926090784102505085681668) (lf 128108608430249) (lf 3309935)) (node (lf 774711505958748292) (lf 15906480269) (lf 132507192090855) (lf 138549740404776)) (node (lf 3288719403) (lf 15101272265) (lf 2072701) (lf 138551887888456)))) (node (node (node (node (lf 4630683653) (lf 139652204838996) (lf 4630683653) (lf 4630683653)) (lf 26941189365801) (lf 1810525) (lf 141304358887615)) (node (lf 11879587985) (lf 8389091357) (lf 141302345375905) (lf 3326257)) (node (lf 53328528793625) (lf 43985364615176) (lf 16040943787) (lf 11543085080)) (node (lf 26391030841380) (lf 101553310987325458780586000) (lf 141303419363561) (lf 12482895930))) (node (node (lf 22541666164741) (lf 91882494582086001678942224) (lf 105181121517887267174711324) (lf 141303956250849)) (node (lf 117108525670533) (lf 11732417495893935505438) (lf 15772442787) (lf 3211591)) (node (lf 15033704604) (lf 1695949) (lf 8389500973) (lf 94568469331996)) (node (lf 10994736874783114616866) (lf 1794259) (lf 1007715) (lf 15435874368))) (node (node (lf 86321394720901) (lf 1378133375235407890) (lf 139103053717661) (lf 3350935)) (node (lf 12483526811) (lf 680003) (lf 531485236082032678) (lf 3195229)) (node (lf 3020202019) (lf 7315497029) (lf 62129856929895) (lf 102265856147496)) (node (lf 7315234853) (lf 990909030104334484) (lf 140754200363192) (lf 16107724912))) (node (node (lf 1695889) (lf 4228341811) (lf 1843297) (lf 3244315)) (node (lf 121506572181645) (lf 918844288368394372) (lf 136904835670185) (lf 3219847)) (node (lf 56628003282983) (lf 647239) (lf 140203907735727) (lf 11543273516)) (node (lf 4228243499) (lf 136903762026697) (lf 68727664902236) (lf 15033172047))))) (node (node (node (node (node (lf 286739) (lf 16643981391) (lf 286739) (lf 286739)) (lf 11879702695) (lf 8255152219) (lf 16980476124)) (node (lf 5435957261) (lf 4501284809600976371738) (lf 53332622934096) (lf 3326241)) (node (lf 990879889489035404) (lf 12027736546106338197510) (lf 1925227) (lf 12482723847)) (node (lf 11342766243) (lf 1827023) (lf 9372022478413690945710) (lf 116559775957036))) (node (node (node (lf 10000375941) (lf 139653010145376) (lf 10000375941) (lf 10000375941)) (lf 62126769446959) (lf 51133398294557) (lf 1153061708313116862)) (node (lf 369322658980069395) (lf 1423172670513840156) (lf 9445746397715736690848) (lf 3195197)) (node (lf 35736342732817) (lf 8560226109437932765320) (lf 68727060930667) (lf 13422362648)) (node (lf 6789194545579406164104) (lf 132506252353737) (lf 141303419314353) (lf 131953878499386))) (node (node (lf 79791760533807327459983364) (lf 97318390276241) (lf 139103053766869) (lf 1157564758855909600)) (node (lf 2147688468) (lf 140200551866543) (lf 7248560196) (lf 3244363)) (node (lf 3422871587) (lf 1925327) (lf 139104127639725) (lf 109961632350236)) (node (lf 129204227498147) (lf 51132995510293) (lf 679987) (lf 13423370312))) (node (node (lf 112710479093893) (lf 1343636) (lf 69825498701915) (lf 3195149)) (node (lf 2214830101) (lf 1859779) (lf 1071984270166769830) (lf 3318163)) (node (lf 95119098552483) (lf 14832771277) (lf 69826572574767) (lf 11274936360)) (node (lf 130303739076749) (lf 1827027) (lf 8389615707) (lf 17047249022)))) (node (node (node (node (lf 1597603) (lf 17046683727) (lf 1597603) (lf 1597603)) (lf 12819226795) (lf 4501428942933745877018) (lf 69827243663423)) (node (lf 3288604689) (lf 104466155389082) (lf 141302345490653) (lf 3326247)) (node (lf 6375858207) (lf 44535120453701) (lf 7449960491) (lf 14227767303)) (node (lf 15503515811) (lf 62127843418185) (lf 62129856716849) (lf 136350985551916))) (node (node (node (lf 13221666949) (lf 139653412798566) (lf 13221666949) (lf 13221666949)) (lf 35737416605713) (lf 68725987057741) (lf 141304359002337)) (node (lf 46731190509587) (lf 35738356244527) (lf 876643) (lf 3277119)) (node (lf 53328528744465) (lf 745549) (lf 8389533805) (lf 15033171992)) (node (lf 8560118009301034107016) (lf 8855378520966094717072) (lf 9445818464107209818288) (lf 548928))) (node (node (lf 110512261177481) (lf 797232803100295312) (lf 139103322218709) (lf 3195139)) (node (lf 1269787) (lf 4362592289) (lf 7248314404) (lf 3178833)) (node (lf 15235063971) (lf 1053962173398220994) (lf 139104127393965) (lf 123155772080156)) (node (lf 129205167022243) (lf 414377900465750036) (lf 8523817079) (lf 14227767363))) (node (node (lf 253969) (lf 1564839) (lf 12913153249393756454942) (lf 3260687)) (node (lf 88521223397517) (lf 5704884293) (lf 132506789404841) (lf 3211631)) (node (lf 95119098552453) (lf 13758931085) (lf 110620845065368920025317422) (lf 126455112319016)) (node (lf 1062944631225090188) (lf 15101272277) (lf 8523833403) (lf 123158724870216)))) (node (node (node (node (lf 2483101701) (lf 131955623329876) (lf 2483101701) (lf 2483101701)) (lf 16040583343) (lf 14967070875) (lf 572024230804963390)) (node (lf 10805715085) (lf 8389140539) (lf 141302345474209) (lf 3309867)) (node (lf 35736342749213) (lf 43985364631620) (lf 15906726115) (lf 17046683655)) (node (lf 26940786663461) (lf 53331750363153) (lf 62129789599792) (lf 12482797626))) (node (node (node (lf 319495) (lf 138555109113976) (lf 319495) (lf 319495)) (lf 62126769446953) (lf 51132995575837) (lf 141304224751857)) (node (lf 46731190509573) (lf 69823350956063) (lf 7181459491) (lf 3195205)) (node (lf 87046201075363972919820304) (lf 876611) (lf 68727060930605) (lf 16912449560)) (node (lf 32438747488291) (lf 12470404363979179180050) (lf 974947) (lf 1695808))) (node (node (lf 1155085) (lf 1080961228892078224) (lf 139103322218653) (lf 3285391)) (node (lf 10404368998033204142098) (lf 1597507) (lf 531485236082262086) (lf 3342673)) (node (lf 1351717) (lf 7315529805) (lf 1135037413930401964) (lf 138548935098396)) (node (lf 3288703013) (lf 990910679573217476) (lf 141303956185305) (lf 15435874371))) (node (node (lf 647215) (lf 16711622825) (lf 17114603743) (lf 3326229)) (node (lf 121506572230797) (lf 117111747322053) (lf 136905372803273) (lf 3342703)) (node (lf 1368103) (lf 8707854109071898083468) (lf 140203907735787) (lf 139649252048936)) (node (lf 3288719399) (lf 16711950553) (lf 8389615725) (lf 139651399532616)))) (node (node (node (node (lf 4630814725) (lf 126458870415456) (lf 4630814725) (lf 4630814725)) (lf 35737416622125) (lf 53332555817045) (lf 141304358756543)) (node (lf 14027071633) (lf 4362444829) (lf 9445746397716005191888) (lf 3227955)) (node (lf 53330676293663) (lf 114912455614661) (lf 15772442795) (lf 12482723864)) (node (lf 216195324652584968) (lf 101553901283135817486237712) (lf 141303419363505) (lf 13893058618))) (node (node (lf 22541666230281) (lf 91882494649641645491191824) (lf 105181121531399715324264476) (lf 9482770506747171700960)) (node (lf 14295474325) (lf 11732696719620923834398) (lf 1053968771877191842) (lf 3227975)) (node (lf 15033704592) (lf 1679555) (lf 7315497005) (lf 102265050841116)) (node (lf 10994736881380318601250) (lf 1744981) (lf 1007699) (lf 16107044928))) (node (node (lf 95117487743109) (lf 12416491669) (lf 139103053652125) (lf 3178761)) (node (lf 14631010459) (lf 811075) (lf 131407143526599) (lf 3277149)) (node (lf 24741763391493) (lf 5167947789) (lf 69826572574827) (lf 11274813480)) (node (lf 3984712917445207425036) (lf 990910679573102740) (lf 140754200232120) (lf 16644595832))) (node (node (lf 1695919) (lf 4228341803) (lf 53332690051153) (lf 3277083)) (node (lf 720662262378037388) (lf 954873085387358340) (lf 1117024664621465768) (lf 196615)) (node (lf 10846892702916925472774) (lf 778319) (lf 140203773485287) (lf 13087637548)) (node (lf 7449468971) (lf 136904298930377) (lf 141304224653533) (lf 15034081376))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42359c70b00210d261a4801085c70b8c00842d785ae0042172c2e500210cfe19f801085c30b8400842e785ce004232dc6b30cb51ab635986ac8d3b1acc34e468f8d661a3a343c6b30d0d1a0635986808cef1acc33b433b8dce0cea03cc6e700f1002637380088d771b9c35d46bf8dce1b5232ac6f30ca919c637c86708d171be434546758df219d235bc6f90d7d0ede37e83b68d4f1bf445e464f8dfa193a351c6fd0db91a8637e86b68d3f1bf435346678dfa199a334c6fb0cd119e637d8678876f1b641db433b8d960cea12ec6a304b919c634f825c8cdb1a8412e40798ce201e2334c66900f1196633680788013196400446558caa002232dc65b001121b6139886c8d870dec36148538e8a214a362c3810d8924b616f892c91930e24464465f806a197a4a0c4fb12811e663cf8798830700dc0c1417f806e05fa0c0c03703010ede16e83b68ae30e042b8439f86f60e7a2b7c3810add15ce1c0857288e30dfc238446f86fe11ba17ac2d905e9012601a8048808f00d4023430780720c1a182c03906090e761bd839c93230b14314420b8712082a1d7c383075d16061c4858088f70e1c23d42fd85c20bf217fc2e105fd160e1c485828b0b0e242c244bf85ce12fa2c3c3890b0d0c2e171830a928b08444a248db81ea236a4c7c563131b12b426c498b86121382357c5090c2519be3378078857b18542ca82250c26165408782390d5e0af2441c46f0676220c370464f8c9e00224c4c2ed0631261e04681a4930b164c2cc855f047222124c1c1c703d52606232862892ff10ac2fe489d813a22724bec477094925ee232861692f30fd424f4977838a0a2a4bac3a909411b1619d856f0d8a1bf43774973882218921b9c37106e607b24b8c4770c5125be31a88b092db1e7c040496b83920a2a4b4c5770c45091e2f185fc84830904123808092cf178c29785fc92cb026c01949638496090c040496181be0a324afc9550791257603c86690df61a0a357c6af00f119be379866e92b7148c2fe495986e21182434c41505190c0617083008f331e64434873e92af15dc2a285ae865300ec19449558b860f14265495387120e142734413882610441f648e58b9e23924a8c2c90101253e2db84c8929b16fc1e4494b869a11824a4c3950b31251e1628624928b14740e8494382ce07140f44941849a013c0d6493f89da138a49ec5e30c2d192e37d864b00111ae637c86b88cc71be4331493b8976173249cc27904d124de1dc83dc8d9b1b3419d493584f21782499c5e10bbe13dc32249318a46181a497c3b907e20f62496c4b3096a2132495c5bf079524a617688fc924f0fdc2ef492582f6136a424c84900f1248e092848c92430fcc1ec466b8cd601e248fc0a9018d247625684d6923702fc131491986ea245e07081029217242c131491580f21b3c37d8668922713f41fc85e0922309cc487c18b04e124360b6890090831f9c420490b805a030a484c0b311d1241e31b8854920b18e44134903872a1232363c6c706752406139826091ff055c13048fd895a131a47dc2ed099d23e60bb819c91ef00ec0d248f58262031a479c42d11d523c62568533099123be26585c3079923b61fc85da91d70bb41e848e9824a239e02280cc91cb174441748e380c6040a470c54f0c111b260c3827082bf057c0d246578676195c36448df80d207c246ec04501911b0e1c8839b0676016436186fb0cc9236622388d891b7105406f42c180f20b04357c66f0de61aba46cc3bb07b9235e23983bd07d923561dd83d6848b091404048d387d60c92105c09d04160202326c64d0d860cea468c4ad0991233e11d88cd87361662465c28d082e18a2464c5150b06085c108828a918f022c04482d48c37142428684c68c33186c2da86188b8316ec2e08616918b205c31d8812842b085410581ac91870204460c1c3117522fe2b18592917b1b1419d48bb85860a2a45cc2930f5522de41282a10f1114462888286916b0b1c04048b38c5e22c623b8624915f071414848ad88ba0ee41ec48a7851a229c14848ab89ee176a429c74f0eae1d6439e862f10a522a60e281ea914f083c04048a582d6099a451c16b04c122861b6836b0c01227e25684ca913b0824040489b87060e14194489982d2098244bc54b0c05225621683d08cf71bf433d48938ef609243df46918dfa1a423e8c7d1002122463cc8010911f18bc3dd46958de61a52446c2750bbd222e1de85cc911312f42e648878aca1574442c079067619ac441c6fd0d89220613a887f87e6177a43ec3b905d20f6a43dc45107b1214e30186050a8e214a43cc45d0c0921de22783d890eb10b4095848890832104130487387721732438c45d0c0d21be1f985e090db062c13884e509ce12e410b858290d7148c301486988aa11141a7486787720fb2432c03b0195197e03c80490cd21bec32f4863817e099a430c06103e119ce360865d80f21974339485f8866122242ec0a904c5215627c885490b7033401d80a283a707c40f6814d03a521661d684a490af09d42ee485584f21772329c00900f2193c37e866a8ca30024329865090a7111c22c834e90a302a4133484f85de2136004833b0ca21be4363484b81b60a42424c6690df61a62423c16d04c1211614481ec908704e4040484182d205c4008483f85da0f221a5c34b002120f61c884310919) (q (ReplayFast.packedGroup 6 0x29e4068815905e31eec31d87be82b3031c2e78a3f0d5e2a4451185ef14ea049429c82b90c2e1854240856d03fe15ac0fd83d10796171c1da89c701ae19f433f86790cae1a94178835f06ba0aac328815903bd14e62e786af1522288c2f78a750cd629ac2e78a910bde29d4511866b0cd21a940928a3f0d5e14e42e183b5019200f43278a7b0d5e0aac47782ef099214b435346838366051411f819c8a7328fc3578a750796172421484810d4e143430940d18a72031c2e78a910bde29d45118a6d0cd21a0c33581370b9e17bc51186af14ea29941d980d1084e2a1c2074985950e11ba29cc539018d1abe16e82d9079914e609285cf14462a442f78a7514da19a43528a3f0cd61abc16e853905551abe51f8a7507960f34214848509020b644c286af0d4d2a663fe863b10052a5e3e2862d0f7d2a56370846e9527035c4e34a918bde2a3e08680c6951b08d409682d49517046c0634a898cde269a543c3b308060f2a542c03f025e032a541ca7f015a02d4540ca6f0c9d29fe51f8a6494e304bc5384a7d8766107c233840e94f705641554a79807e0322086c10b021a185a53bc95d026d29d61c0837f0c2529ce16e82df0b9129c601f823907360252537c25914dd28de2f7846b146d29be0ad84b112aa172229cc22d13e614a429c86a693e716642ca839113e529b62f782b90ace1852532ca6514d7171c12c825b079a0bcc3274a6594d2290c53288ee94d3056c0b1864f076a172426183cc94cf290c2678a6585de1a9a52fc8dd0f65217642e8a5f0ee5298e174803294af1da452b4a61820e229403286e694bf1d743af8a5d84ea0a4c4ff82630eb600b445186e694af003400786e690bb21743d58a57106d296e27b88ec94b30fdc4124a5794aa1f0a4f7c3ff13dd29561498a5393fe29463c88a4f82e629360b587449497098c0a5802d0e892736345818290bb21744e64a498ac6174c3094a47861213a2522c48b0b1e1862521c525148312bc2644a3f8766107c1e54a3d8b2e120c30c4a3b8abe28e62928594946f0aec30b49cd939a181251ac4790c4127364e687c091c703844714a338ac61652518c4ab099127363d489cd1062289c517c54b0c0d27363d48a270f522734516c2950ea92766264819d095605dc27149cd8f522734415873513b202a450288390c5e23d44114a2b80c20142514c069122d27364e688090c0e151c2a789d9134a097c4e584bb031e05542e681e30832040a513c2930f1d217642e8a26935300344d44a278e5a1e8430286390c5618dc3dc8813103a205c09882b3135d289608e80c6939f1edc4e749ab801a26aa511c0350191288615a82b70cb1287e1cf8a1d8c9a1b3a42ec85d0c09286e1fc879a943305842644a17834a055c1328a15815203222c0c5150b0126ce09881230e9d268e09882d490bb217431c862b0c6e268c3d387bf106a0acc13a89ff04c600b44d949c3904204c413a82630152239a4d9c9c31365268e42e89a30f2a18e43d1827504c6281e05488f493830e542cb49a390ba27044d187bd13a209d44ff8263005a281c156827102961bf2509c9310991284623d83ec941f02cc21683ca934709d44f889a3008a1eca4d1c9a304ea27c43d98a0d872a282e176831c9383270442e4a0984ea17824e0ca0304ea08dc4e082ad11f209c24e0c2371381281e2f789ec940b174c2b185ef05661852501c15713fd280611b89da938318dc31c89b305aa0a54098874f04ea270405d826293ff09d413049fd845a14cc4a449fb85da132a4fcc41f08521b3242ec85d0c0927de1c584a493eb0e5c1c689de90bb1c7c31587210e7217bc15986370c5609d44fa88ff10b927d639989ed0e71217613a885d04ea1cc44f889e70e4d27ce2af86a693e30fe44f7c4f10bc127b62e985630c2927ae0b9872493d312b426d49e785da23ba4f2c14f0b9926b600689ac93c7152c30449a5801a26924f0c0790cde1a5c33f81bd01ae0a1a4efc46708d622124eec03f025e03324edc04503492766452810700ca1c2a4ebc1b3096a05224eac7850f1a15244ddc00d1375274e1da83ca93a318ac3e249cf801e003437e49cd9146272c134810703ce181a4e5c0bb0e15272629988fa938f17bc30a828703fe143c03c86f50add271605d81069387228c00849c191461d8a4dfc391110926f631b84eb0bb926ee00786dc93730c2427089b78b960fb24dac5230b3126ce14987890f1a26c609889af846e0b524d6c00f112126ae00786f89353003c3e849a78dca11ba4d2c00f0e15268e31c87ba934308b42cc499f86fa19cc183499d846216624cdc9990e7a0a4c39f4999852a0a7c3bc499789d6176a4cac1610349264e2bf84e08ca71d9c3b0865291a71f4c3fe87110ca522f616b86cb0ca5214e2a881f08fcf234c25047e3894612841d386408fbf078c0f080328fbb0dc41b683dc8fb3173c472818f0de51f56162828a8f9b012c05147cb896217223e3c7fb038a072400687d08f630b841ee477f8386071436a8080869f1d2c429430b870a0c2a183c37d060d0c161be8304860f0b6c183430585b60c12007c00f069d0036006834e80231f7400847638faa00423a2c7e300211c9639280108e171f7c00846fd8f62004237dc7d900211be63a280108de71f9c00846e78ec6004236ec77f00211b663e380108dab1f3400846cb8f96) (ReplayFast.packedGroup 6 0x504196865114412ade0ab879d0f2e1c1c11b819d065a069410082b7007e19ac327814111212ab655687a70c7623d43d14aad956a182c3ce87970e0e17542c482370c8e11f455689af023624c42e785990b2a29ac2af85670cd614e435385ed0c2d2ab655a879d0e0e24c415a82370b321654535856315592ad601f8408955b0adc11b8a210cba1a2c36b839d008a276c55681a282b31eb4317862d0f461e9c38f8237026226bc3cb87070c0e148c2ca8205018e02a405980ad016a099c39f8157020e067402b81e70ef2077c0a2850f0ca21a4c0df40d190ba03440ac87209567038c0614129825212324f9c59913e60e6c3354a05829609c20acc1590e660a4c517871c8dc705ac46f800e82b305642e7860b0e521bfc2ea8589046e191c23e8a0514da0a4c38e82950e321b8c0548107114a099c01487248dc70acc2e785ef05aa043430b8a870a7211bc46386e3156306940d1868b155b050c0c14679950e0f2c178c67d0cf1056639c862f0c5a1c843978733052a1c640ac80a90e42181c133810703ce0a4c38e41598e4208dc14a871903661ca437f8723147e0564303852305e2233c2cc859507220a0400b82030cd61964353868b0aba060a00bc19d002e068a178c1410a460aec133810702ae015c0f3819d0e3a05140ef42bb81761c92140c64f0ca219ac2b086c682b324c40ac41b38562047c4d74159846e166412d83b5079612144d78281014d034642e80d1015202cc05680b502b206cc15d8267155a0a4c1784aad955a18ec3c688a5155f05cc0084aad8f122aae4528a9382e61d8a196c1a5018a0b5215dc0a9057600fc11c894e8577173c53685ef14ea02a41968aad045a17bc3a087af04ce1c24083815700520674447864f0d1219ac0c182bb13d9223e0a086fc865b02a4159823704ce26bc0ab80c5034906ce553888f046e2a7c19681070c0e099c0d981e706ea00a4041806c865b1d3c31787588367181c133852302ae16642ca89db034a06741bd8203006a19ac33480790d9e1bd41ce832d0662193c0bd857282b305642e78a3715262aac54281b2955b1d04133877b020e00a445286fc836702d42e785ef14ea02cc38480ad155a06cc3034a7383f6185210ec045034106ce3d78709015229cc10e81b2955b02cc05486070e820404067810700ae099c0ab85cf0bde29d42918a7303be0a1413f88d1138d2aae305847d0baa16243234aa9883e1222549c5cf0bde29d451b80ad01660acc0988617151a26bc16a846704462a04335867b01ae17bc53a8a810cb21adc03c86f50cd6185405a80ad019601140cc83051526193c16f833709b615ba549c5ef14ea09644e384b509b52a0601a80ca83672a043354159816602a40ac8a970c0e148c539822d0b320e6c0d94a738e82099c3bd81e7020d06ce0598159152602d405680a9036603144a741b3952e181c29185990b2a0e4429187090e821ebc133810702ae015c0f3819d0ef6080c0ef850f036605143668651083e1964509c469091105660548159007e08d44a7c1a50d4b055c1334159815202b405a8a9302b21a94098860704ce148c0ab8a130b6e16f416f8a6f099e19441e382ef05da1b4c141c39f091905660988237153e26bc157828304fa181c29188cf04ce055c0ce80370cd605645398a8282b3055c291894e81a321740688159007e27744478409825a03320acc159154e1024447c88f0f892a9e55288350c76209a552c62f0c5a2082204c237153e1024550c37b0702165a54fc2b1023626ba204c2370812181c291859914d70d541a983d08813288c11b86af1542048c20485c70b7e0ecc1da8a6b055e181c29185950ac207fc36682870d02035a535c237144619a446e8a9e8813048c11b86af07960f3453d8a6b0be6102416786070a46165455281ff04060a1c0d1825904b601143258a9e954b19a41768a9e94d708dc5358aa388761b7c33785610cad2a86511823711ce26bc1578669153f181c3678523073a16620acca93144a0562549c7b514ff04c44d3415991ea0562352c7170c5a1c4a261ca930cd219bc36786e5073e11c424542ab85ca0b9c2e6415982b216e433e8a0f079a0f2c54b84c30556089453f42ab944619a43528a4302c20aaa261ca23147e1abc353866b09862a7611285970b32080c262819c82b328940ac41b38d5a196c0d982aa8a2314442e44a9b8d9a196c3e5c2590f95056647a81589527088c51cc2af05a9269e1bd837f0915056651f86af0f6a2a5c4d3822514fe05643538391085216641ae83d082b305642df8a389513080c2cb4a39844a0f2c51c84c30b2d28e61e682250796080c0ce84c50b32130e24280c682b31b841128a23147e130c1da84710192056401e8a3894ff1584535c9310b2928e651f86af0d9a1abc32d817902b60672261c225144628fc35783cd0cfa29ac53d84c30b92096432886c70ac228e253dc03d003e0692535c25b0b92130e11284c309821652261c2250406130c0ce49a7944628fc357866b134e16fc2f8867d0d4d269e511866b0d5e29fa0acc3910852121a068c5cf0bde29d45118a910d5e034415986170c2a2a3414a8a8702b223d429c856d0ad611bc370867b0d4e19f42e383b5152519f61e5835b079919e632b86df087514e65438a8882b3173c2f78a750c1617542c48a6d0c8e19bc23e89a681a3))) (q (q (ReplayFast.packedGroup 6 0x203440587e10e2a16dc2e8882d0af207fc4128131141608d411186690cb21b3c328815b0a16132a505c2d5055a188a069c0d10e6e2a2c069497d860a136a069c85d01a2206c0d980570e6e1eac405871501a625f42f782b30c2e18542328a0b0446080c51c81a3104a011425283a70fe9282e2f782b30c2e2ad447a853892fb2174068881b0e6e06cc02b88f5104a20ec4be86db87160e9c3fa84d3808a282a261c4750102018448b40d3901a16e42e785d10cfa20ec416857901a6239c098882503ff11dc42c89510c4d034e41d8579156a162440587150c4211dc4128131147e130a02bc7370f5620cc14a8757153e202c3f0871501a602a405680b5020e2a0c02b879100c21cdc05a80ad101a202c3f08715010207cc56d803f03fd015e2e7883b00ae20cc14a8757153e202c3f0871515061e44034806100ca134c4128477094a128c1fa83ae89a708dc54f880b0fc21c545388a3914d21962069c7370f5620cc54f880b0e2a2ad406985cf0bde29b415988f515b9034e39b87ab1066202c3f0871509a623d411b8a6501a60a0601e81630349034e46e8ab5046e0a5454f80d314861b6c0ce40d3846e056c140832f07660f3454e84c50b2a2a8c06981a2850310ec1404a6591ea2ad454f865d1512299453d83b302c62b22544c5bf0be217cc33e86cc94f72ad454f866b0cb223d45328ac71511134e41d8ab5046e2a7c40587e10e2a16d42dc83cd14f623d44128477094a128c1c583f50b2e16643fa8509008a134c0d14ad5824a11be05980c6828706940a181a283672174068881b0f5606cc3e1873708de2b5405480b30eae0404067810700de01cc419880d0baa0ac408d8adf0526086c3c8806100ca020410c8ae91076190c2f786170196119402287f50fc70fd43f14ae9819e02d4056883310161f8438a8635104a06f42df85f10be629a4349c6d30d8e142c21483c8837b02d405687e10e2a29bc32886930da606f42e2850b099614460cd80ca8a170bbc17683c7050506f614381bd0a1612bc28883c5098d086640685bb0b6a173c2e88287107620b40d889510afa064410c4ad590662b9441d863515aa2092572c5cf15212b7e158811b05a911be39b846f15be02a405980ad016a1d5c0838ae50ead2b9e11a822315b52b9640587e10e2a1f0c114823504461e4432c806514d329a43284ae3899606e4177854095bf20cc56a8ade95c308a43c84adf90161c5441286350f8620ec55a82230b9e17bc1598add8a72185a56cc125018d11be419873710161f8438a846f015a02d456c88250c6a1f0c41d85cf0bde0acc54682d50c2a2b6c062820303452b66054873701661d5c08380b5015a2b6454280b5015a202c3f0871515b61f0c51cc13114712b6e32e86590ca212c40ad8a6f099617c42f982ef0d992b6640587e10e2a17443e1813105aa0a4c157879100ca29a4328864f0cb21a2401f8ad78306068a534c1410e8911be419880b0fc21c5456a88250c6a1f0c41d8295156a173c2f782b30c2e18545438539040615ac0ce867908de171c53486e095ab23d43e14ac782b62b1c5344ad380d20dda0d9c0d10f5606cc3c882930f852b462b08594950708b429981610b2a276c0ce81a50992133c101803f0b6e16f4177866b15062a8a0d9c0d103661f0a567c0650e89299632c866b14ca02b405a8a6f0ca1299e5218a670a621a9a566c0ad10992b2e05680c68db71b6c544c3b3159107fe09680ca81a717cc1978045007e0e7436986cf0ca219a412d80d3055e07fc143443b8a62149426286cd0cb60ed405683cc8367034442e87370f56206c11b82950eae17542c486410c16192423e8a9f101a202c3f08715036610ec20083b31592055c13380bb0e8a28a4544800e959317cc19c832f046e276c0ce81a5007a00fc2698597073a1b4c3678669055e05e4196865104b6034c05344d3840601e432c86f50ae61744269817b0b922b1e12d8650954716542cc8203122b24541ce4a8982ae099c05480bb079a1d1426284bd038e16542ad8520887708dc21d8a4313b606740d2803f0db71b6c29886a70da219ac1ce8a888db7165453382030cd510ee11b815702c6056c13380a9156a0a042988525098a19341e886db08750a062ca859914d62a8c4e9828092332034007800d0e8906ce42e85d50b12190432485230b2a156c0d98551068224620d9c5190a2e06cc0b58ac582e60d2a0d9c26701761d140aa826104d625c2068c85d01a21cb430287a10c0e06cc561c78705261ee20d9c1b3103a148c3fc87cf0e1e07542a5881715861ee24d4c7fb13512b0e2e78a6d0bde175415982370c8e0b5454686170b3228ec23e811b0cd21b3c56189db099e0d4c1ce4ac38cde1b9433586910cb217bc0b1815b0ca206f412d828701a611ba0d9c7f90ff61c3c317862d0f72204c40b8237026206cc1498295135e1e1c15682af0c0e148c2a78547119e16642ca866b0722156c351862908ca122421e8401135103460688604958308ac0d24abf939e15243df4121807e04840664abd8a96153c402800f001a004255dc3a709492ae601f81a482b308b411b877a81a3217406881590f292ade0ad84c8955b02ec44841598e3e056455680a9016602b405a82670e7e041c0148ab70f4e02a4133871f0c0e00a40ab879d0f2e1c1c2a4854b00da1de40ba80830452) (ReplayFast.packedGroup 6 0x17f421584250ac1029e0af8137014e1a0c0af469181761f4212dc25b076a1722047c03f011e0692343c20303f60672269c1fb0d89130e25784c6836f089456840a782be17a403780a70a5e130c14b829b053a1efc3a0877b0a5614ec0db840107660f241e582ed01521ecc083810100d2033c4e7840f08ca2aec3dd84670f8a08662bb8620836f1c243da81090d8e06dc10c803f09a602b405a86510286023e04780ca89a700fc1e880cd098a023c0d2421982121ed4366869d0d8e1dec3848885047e0a0410c80a9015a041c3288065111d08663df87b502122b943e2868704321eea0dbc10909a602b405a865104b2056c25881b689a704241e583d1122e171c2e183b5098a19440dbc179036e0522261c15f0bf6029a1e0c6c709621942142c7010e862212053c15f0bd201bc2fe829705360a742158425086a1ed43d7877b0e821eec1e080a70f7e086414287c484331edc10c84c307160e9c26987b2898712944ab82430985086610c84a5074e297a10cc4751452273a053c5e9052e17f421a8425078210ac14e80a680df086403787950e3e1e840af82a3054217dc2fd873f0ef214bc295853b0f4e28bc054810700d2040406780610f4202d405680098d22002212ec6c70d6e0c12004c79d0f2e1c1c3cf865b00121b3412e8401076626b41e4840f098211942e485cf0f5a15dc4a88628945f1de43ce87970e0e0f2c48b83b3076a1b3432d86918282298210cc06f02be1e843ca871f0f3a1e5c38382a305421cfc0ff82190b7a16fc2fc85e50bce131c1e5801d05de2b3210cc71f145e1e9c3ca85fd0856109421a87a30c6a07f63d6879d0f2e1c1c0ff81fd015a02d41e3821883fb07fc2e787790f3a1e5c3838ab5122e23743cd81fd0d9a1a9c32d8a610d2219ac15a86150ab615b4538469182362b2a0fec7790f3a1c1c2578a6114f2144c30a81fd151606ec348866a94f3156c2b48a718f4a29a62768a3894c32ab40838065112128e625d818f09c528be38f8795046e16643ce87970e0e28bc518c5bf0bf217942f383c9079600741a980ad0d9a07fc32d4a2f8bea17542c486490bfa0b74212871f0f2a11f43ce87970e0e158611b8595050207fc2b080ad078e196c30d86cc8ac308dc2ca8599156a23741ce80c70da21b5c08d86a70ac21972037c15f00de04da48bc2f302c623ba3f1c183033d1ac608380650e4904de14b872080df057c03781370d070a5c3dc450b8d3608fa15fc33b0dd904de14b87090f5e1ed43df85e90baa17d414d829d0ef61d0428585fb0a5614ec15f87bb0c6a1f142e78137015202b405a8a6f0202196c06786cd07660f2420782ed08ca1f8c3d9413787960f441d983b505e61b3409b865b007e050c04780cc857f1edc38487af0f6a175423e86430c161a1c05480ad016a041c0808061019e02040f982bf007e04bc24680930286069432d84c50d9a16ee1d983c8857f1a1c05a80ad057e0474244848d08d2032c35380450da20e7a15fc66b15b601e432785bb0d361ac40ad82bf0d060a1a343ca3f13ba23ac35386d10dc20e7c2468487023a11c2285c29d0f5e1ed43df85e90bfa10ac21284350f7618d43e283c1050b0a1453c81378d9a1a1c5728137018d0f063da80ad016a0f1c28542858b9e28bc38487af0f6a245c01f80cd011e050c0d184af0502131c1e085c904b60a1432785130d1215a40c1491795ca173c48b8a2f857228762b58614922f29dc063485d8e221f4c442406f82be0a5c03787b88db7119428e86288d27157c30a46858e9e02ec3b1450b8f5e1c240ff82198432131a053c5e905ba1ed4297850b0bfa109405342dd886a14d42fe41bd86f60dfc243410985ba0b641e440a783fe288c35781bd044a08e453b8109019200f40cd84c9148617142db85c3014e2a6a2f9c6cf0739142e2f4852f0bfa109421a850b0be30dec1c085928a1707fc54080c7015a02d41e384c705be0866257884c83ff12c455b406f8b1217542fa864908fa0a6c3bd829d0bd217d429785fd084a10d4037826702e606360b586fc80df1d043db87090f5e1ed42c480a901761bf40a0816b04c2031c0de821b00de0204064818d0382066c5188154837b0a042cc8595012206f408488dd073a1b4c328825b076a029a0dec13714ee1a142b086a68367288c357888482bf015c3ae885d02be18143ba415f8ed61dd40af875f052628bc3ad415f8ebe1c6c0af80a901661cec53082930eb5057e3b887750e061d9c2ea815f0c16173c2f78a6d05662b94323861708fa14e4463840882bf1ddc31788f50ed903462ae84d680af034402b87c281a700f40af406f80c2041c48b825f06820d34429405790ba034439b881b03661eac406805701a602a4059875703fe01cc03782b102362b7c149821b0f22040408380cf00c2020410c81bd107617bc51b8617104a119436d84a4837b1e4405987570152041c0348101019e086c2c481bd104a1b6c252895708ea24620dec0b5015a202c3f08715037a16f42df85f10be61a4c328815b09960bbc50e850a83ff1cdc05a80ad10161f8438a81ff1076173c1598ae701521cdc4a7c6a5065907fe39b80b5015a202c3f0871503fe2b9c39b80a91472209423b84a5074e1fd4022894e94cb04b432c4a398e6e02d4056880b0fc21c540988a3915b6282e01f80ca83ff1cdc05a80ad0b12)) (q (ReplayFast.packedGroup 6 0x18525bcc5e313d92dde49c8b7582d205c43924b73817605c449c4b71883a18125b7c8250c6e20825b6c8330c5620d25b5c5ad064e2da61b6830096cf206c31b881696cb1e44315879296c71ee4118878696c31efc31b87c296bf1f1431887be96bb18f43df4b5b8ba6263a5acc389070e1882012c33d07060e14012832296af013c0d74b558262239a43bc3ef10ed00960128300835706a404d81aa89bf037c14841ad95ea062c27984df16b22d542cf81ac842b13cc2f08b1315ea062c5ab81ad042a167c0c585d716b312e4138861d0b052c4e0c583e516252d5e27985e107ca2d560c584f312a62c4c27284bb04e20aac10b804b010126ae3a589aa96a713cc2f04b5187720fbc2278a9a969f20242a485431349139e27a84e68427083c1098154930715144c14b4d925617f25a5c3cd1693170c26345c58b8a1322211c42308ce12221e0c4af07812d1e2b184d8968b039c074848c8bb7176c3bc464b8c961ad417a4b438d1619625a0c45f0a92181a59fc5750972262a59cc79f08962ce256ec27315b92cf612488de89cf0c242734add95ba098259dc08b011a166259cc45f13592cde08980c6966b11dc31a862096670234044848a96630fec00445ab849216aa490c3b9124113f627984fd06152cbe32b86e508e12c6e20e8b1a965b04c4595c42b09112ca6295815b109921ee05f887a964f02a40664b258a5e1652591c0ad016a193a590c0ab0ca113c62788794910f02a44434b1f960a131a58ec2b5056e221258dc2e907b92c6627e8b1787fa178258ac5670abe221242fc12510bd2c4e27984e69623187410b82ca89e313c458187aa960f174c2b1891c960b16f42fe43ff89ee0ffa581c27514e12bbe30285a10c0d2b7e1ca848a89e309d42784a1b8b1e21ac2f586148bbb19a433280588baf0f9427244f18bba13c456f87950c6e1e9c3d185d715de122c1ca8a1a95cb17ac5814a0d8d821adc32e8a210ace18622ebc4f107f20fcc3cd87a105da1e743cb870715be1e8c2ee86370f4e18ac3d684f107f21e6c1f987a10f2a1c7c09885d7141a2c141ca846708d62c1c572875d063a165c01d821b044e06bc335815714cd2c1e3ce87970e0e2c141ca846b160d2c3e15a822705a92c1e18b8597044e267a582c3950ace157c4ef8429091928360208a0c89e32b7c3ca85dd0c6e18ac3d687a70f461c1c3ce85e1160a2c1c3cd84f109fa1e943ae8563046e2c3c1cd8596961f174c2b184ad056e19ca584c2370b2d2c1e3ca85dd0c561eb45828adf0f4618dc3d385e1160e1e94279875d16120e542458795059e2c12584c2370c222702583c5dd0c561eb458282ad0c6e1e9c4c6c5630ba609c40bb898c960b17743158adf0f2a18dc2f087ad0f4e1e8c38387970f3a2c143ae84f309fa1e943cd8b070476089c5848b0a961b0ee41eb4b0b8ac627b430c85eb13bd2c261ca8531117d2c1e3cd83950ac6165a582c7950bba18dc3d3823705aa2b7c3d18aef0f292c0e2f68884960319ac34f82a895ff00ec10d81a695fb12e42e64afb888e0f624dfc5ed0c2521ae1cd89be8bbb21ac3d382750bba13ac3d284ad0c06098457cc52302ae132257bc5c309992bce0cd80cc90d721ac3ae879515e608c4333877895e72bcc3cd8adf0f460e542cb879515be1e8c38f813110d61d7413c8af30f362bd43d283950ab6158c3d6862108ca122a57ac4f30bb92bce435875d11db13f44764af18a661652577c1310e3d2bb6223860490d721ac3ca8adf0f462bbc57688ed0f352bbe38f8795046e2b7c3d18aed0f3613c43d285950ab6158c3d68623055a268a576c23712912bae02280ca95bf2b7c57587950f3e114c22b8443135a151c4cd4aeb8c72180a568c639124d176e30186050a8e2b421ffc3ff0bb52ba601782e695a31e7c2238ad095cf18dc42b4ae5846e26c44e082ad0ab6158c3d6862b0c45221e0ab888695bf18e43024add82e205a44484adb84ea098a568c459135929c614b8a70959b13f449a4ac9831a1dea563c3f310cd2aee35e8304849b08341264ab792ee1d12126c15103a109161268244953f09dc493466782da27fa2ecc6670bb20efc071890b921627fa333ca79153d016e02d86670cd519ce26c84d702fa19ca54fcad5104919ce339830495370f5c544c3d9150700bc17e40b1807a02c406641378a5a04da53dc2f50d42198234ec52f0d3a0bb42de84c694f309d44934a7185421de4130817302d62242530c27504c627fc0b5869094bf14f450c4a31898e170c1e44a2f84ea1e244ff826302d61a12514c0b30246239a447c75101761bea443c27504c921762cc859507360e44443469d8a5e25fa0c6c27513fe098c016818c8bf327fc0b9816b002115863fe885c83fb04c4215848d07920d4c1cf4137895e2862053c061020d0026053871f0f421e743cb870702be00242df85f90bca179c2fb83cb00df0f2405680b503fe213a004c0a7026e1e9c0af879505421de4151873f0e3e1e842b087a300de14ac29d85fb001101be053815f0e3e1e8439f87950bfa109421a81fd014e01bc3cf847710b2254431245618f2a0a843bc82a30e7e1c7c098842b091a17f41ab852b001328bc05480ad016a041c080806900c2033c0044137814e057c3ca871f0f421e743cb8707046e14bc2cc8a31014e1c7c3d087950f3a1e5c383815f05ba) (ReplayFast.packedGroup 6 0x33439548f992a605dc1c283830712068c0ce803b02ae07a4431806516d62fcc3f5489b8f6e148c3c281610452234440088f912a513de5e98b79100a0d1c19e84f70aae226c5f6827517d209d40ca807f13fe098c016817502960b2c1384be995de2fa41484bf3808a1caa44dc347067a155c31b819500fe01f41c18389049e16c227bcbd3100a0e141a28389157a2e9427b880109d6138425d89ff02e60b9a27bc52317f2178c0ca8bf30fd613dc1ff87ff113625fc3fd489b870a01f41c183fd0646226c17d805097e70e141c3892917e52fe6408863116b12fde4ff8bf582e605ac36a4bf3958e1fea5f3c345068e0e1c19e83890bd2178c5f389ac97e3055c4684bd397a61da25f7c2a10f092fb63168b5897d7055c4804be991b6098a5e9c90102d224040b886d496f30d1403f834717a62af44ea81d1049a05340a989010ed205842918b7911a220025f3c991102125e62f184d107060e1c28185fd17ba10744bc87fe97a70d1c19e855703c22f4c0e2880d17cb0d141a3833d04ce1edc1518be113552f8e0838be181761b525eec97f0ff62f661a28347067a0a8c43189aa97a720345e887b680a7069c0d484fb00a52f4614b879e96f30e141c484e892f7117c225800e928718e45de48e595d202022b0c279113108265ee80a1838a2f44050856117b20822457c2cf018d1f663bb876f14661dc22b0c9630a9a07b2104cbd1038a1f540508bd70bea2f340b581e903de27fc10d852306e20da432082090ac2205c41488350ba6178c4bf882117c2161608982d48ac3158440e883911ca0b54089810717c202a4413842b169915862f189ed102a20ac47282d512fe044c5f0881e84131ef43e28b790f7d028645781c517a2003c4bb84bd014207b4290896304122f742c240a1838a22bc00784bd02d605545e881e9043602842b08bd70faa063c3e28b7f0f79158605088af001e15143df40a1915e003c2a28bd1038a250c25e85610ee202840b581e90687055410d88f8814322bc4bb81c517a2055c0f4889d001e12f414889430a8a081c05081550ac22f5c5e688170a460ab42fa87d504d617e441a864104d220c42f185cf11b60d0c410897b09491586457800f0a8a2f444a1897717ae15845ee82ad038a1f545e945618ac205ac4ff456197ba22bc0078bd1128625dc5eb8bcd0a8a08dc29181c505220ab425e85f502d607a40aa8207013a028404187d504d6190413488db0ac220e45bf882a8ac308dc00587d905aa16642ca8be10a0e2f8c2f182470c2e159c0868355090a100c2b04be3903a0d0c4134be1894a12a4232893d07ea207441789290fed0d0e2fa847d08560d0c08380a91699081e0f48155040e09525efc04503452f760e284bb031e05ac0aa4bdb919213a2523c515148d2f6615689768b0b1f542c24a3d947a0b525ebc8af17b22f5c5e78ba510652f5e0e28bd117ad2f660e287d5038a2f445ec816b03d127364e68a2097b3086c0b58bd88c9b0bb42f9c64d0be52f6645781c517a207bc2918bcf107616542b1882d0976063c0aa4bd782d607ba47bc8f70145250e120894295f307b457c81e897ab20c4297883697a71dc43bb8b790edd2f4603088c2979f153c2a3800e979b05ac4314bcb8a5e133a5e4c2f708b60f5a5e3c03105c12bd613c8af4978b18ac5e1c60306e218125e0c839104618d4418494b8202041404b806c86870d0c4a548af81b622ba48bc0b5122d274e05689d2977f17b423386130b16121a5dec4570c091b0e36181de9777097426b4bb9838207a24c3c093130d2ede0e78290976b0bb45a54bb388560f425d8c06503e12ebe30b82050c252eb603c86f49757036c1464ba98a320a2a5b3c5430c0522ae40b8b6711552c5e03081ec92bb13dc58b413592ba04d25d3c89916e61d125d2c54d0a8a2462589c0db020915d60e485450aea1482551c0db0835286e1bd8a1a90ef00dc55146798d5e19e212ec2db04b915662798b128aa70ee443b42578aa60d0c2ac425184a201ec12b42bd94ea0af2551caa115452c561bf853890bb2a8442e467986fe19e24fac37f13e928461c08b1490d70dec43548bd8d6622f24efc37f13bd1f9e1fa87e684bb0dfc12e45cb8b962842325c2d90c950a163a4828480af065402b46538e06194a589c27716252cf62a68b3c93af09644eb4025804a226a5cdc27716a5085613b821487ff18f41ff4a7d8bda29f252ac29714a9267e01c899e93ab2af44ea4b5d96ba1eea59fc4ed167d1a4605f8690957b151c55e49938972264a4ddc785137526b63cf89ac934b20244d247a989e21ea232dc811001a2e6a068c3b3076a196c068419382a2064a068c6c10d9a0c140684ba3846e06725d0c637112d2e7e0e48290973b151c3014b9b9022003c3794b9984ee244a1d7c89916e61bca1b2c365075d2e5e1dc881887d70fac1f1832484bb119c12e42218a6608842ca4ae983120b0c1384a1187ae2ba41ec4921958e28441a0841112422a0c1eb48f3816623ca4fdc4ad13f52c4e58985e0972b0e5c099848c97270e5c18e4b918bc6184a5c7c2c50c452e360b481710e892e2e16288b0971309945c3c16902e20b92137c26f0c512e161ed83d906d60bf25c1c16902e20042129c29d0e8106ae0d481ab04a52e0601d83269623062c2718b1104e12dfe2b18b2496fb174c15a8b7b8ada)))) (q (q (ReplayFast.packedGroup 6 0x22d2406c02512c5202601288a6900b00944614801804a21b2040c02501011ffe01288428ff7112c2a3865a8fd703fc083841501c11f264b288608f6f0094434800d055500be1eb802f07b11e7e223845913491e161eb83d911422a0a3b4c2e9126d1d2e016870a8e571114386c3bd154516a604c80508b4f296441b45a58c7a22322bac4b90ae913de31b8752871312241aa848a87072bac1cf437990361d5c22d844912310d1e22e844708b226aa19ec82b09f220a212ac3790919054620e8606804b0954012407d8032197a012c151101a00942c4807d068e0cf413988470aaa181a12ac7b707061e7c12a82930f090e0e3db8383004a08c40a8880d03aa226c15682d5053e1d2c22b87fb0ffd04a61cd8128870b00c417e415182a21eda1c1c2550f090d16139826884ab243403e415180fa0a84486878480fb01f43b4407f81760194082407d870605442fa8195004a16241a2807f00fa0d1c19e87b704aa0a8c14b82a1135626b43c2829117ea0e121c3c20103390e0e1a280e107060a2c03f8347070e05345fa81d0870f1edc012807d032a162403f825502a217d41a280df17de0e16012858900fa0d1c19e877f00ca214a1c1c72b004a06542c4807f00fa0ab414487b704aa009411b8151068a0d1c19e82a105aa1e1409189ab17ea099c07981e886f3107449840e981d2039c244415182a21eda127c52303bd05464068025068a01fc1a3833d046e093c15685a510220acc4d6828d05160de43c281d111360a7c0a689ab04ce03b40a84379855a0d1c1a2833d0b4a204415989ad051a0a2c03e80df0efe2fd405d826682a3009403f83470c0e148c2ca8563100205440e881e317c505461c2838902a60544274424f901a13dc23e824f1012009411b87c906f20d141a38383070e0cf41c485a7132220442e7872b135e044c08d812d024626ac22b84a107ea1fac02281a3028616a430a85950b2e186436ac5eb0bda0d5c44145a9804a1c341bc85630ace2d0c0c145a78f3e203427b824f101200940ca8345068e0e0c1c3833d135e044c14a89ab08ae128459887eb0e56015c500815710c516961c383890c5113de01287ff046e0e1c1c4872b13460ab4314824f004a08dc3ff872b13460ab42c48345068e0cf44088647056626b4146828b0c0a180c44d88db03c2099a165c1ff0305093e3db8bf70f0a13dc127862b17ee06541a3833d004a16242aa807f04ea27fc131802d02ea05340a5827105960a4446d8606849f29e43ff80250f6e08dc1c38389111a0fe43f5872b136204c415689c10c4e20443088ade83cb12c40a44025804a09d40f240258f6e0794012880507060e2412784f90b5a16a412486370f0a13de150880c849f13dc127880c89ef0a843c28345068e0cf415182630b4a26aa127c1e5004a201403f807d07060e2431b85af17ee093a0f2c4f7101a1edc5f784f7101a0cf41a283470f6e0a8c4d58297135a07941368bf504ce25dc5f044f789ee00944028383071216b42d4862d0c761ffc40887b70436169c3cf82b313461caa2d3c4f7004a20141c183890b5a16a431d87ff0f6e086c395813105aa0ab414585a700fe01f41a3824f03a2053448045a7851a009430388db0da913de27b880d0b4e0094402863b0c05169e27b87b711f220144068bed102220343ff8025068a01fc03e8347067a169c3cf8295056626ac5fa826104ce218c139872b027e268c0af821b01fa074a2d3c025100a01f430185a717ea099c0f581f1004e1dfa47cc7b709ee20343ff8025068a0d1c19e8785052626b4303872b0262226c15682d504522f4a44dc07f068e0a2c14681d111b6053413344f7900a13dc3ff87b7004a0d1403e834707060e1c19e82a1052e0a8c3c289ad1356079436a825f01761dfc0f581ef0b4e03f407c84a48dab2fd413341e583ca169605d88a30da913de3db84f70b491fee098872a8b6304cc32e45a590220e1c1c4899117a113de23e87b70bea009440283830712182c32185af10120a843c282490ed213dc542872a89ef0d1c1a2833d054626ac15087850436178c3e4870d09ee0b5415a8bf510c62f743fd853b0a56277c59544f78bc6173c3e4870d06f20b3c098893d0c2a119c2408483048e14ec29589df0d8e2df434382030d6e198c1838163098a068c18b804682df05bc5d841e597ea09a2012cbd30f6e00943c281610b49009627b8bd30f6e201401285a1032a148c1a28abd174a16c40ab815b02c6226c40081e512f2204244dc5b102ae1f24386837909da1fac5ac88110bc617f45ec87fb05da10d421284c316961b1c32880ad0e5516c6468880109da1fac47d87fb17ea2f622d2c523070a0e2411488d11002067450c8177095613a2137c16111a100965e98523100a0d141c3838911362af45d2802510220794400826f12a507963db88d102ae2f9c5ee87ff0c6a2d62012c805068a2f4c44d8abd174a1edc2918347067a178c15189ab03ca23440ab8bdd10c61ffc3fd89290fd60fd401241e5900a0d145e9889b157a2e941c18389100216942d881e514722f922d2c8010a4620141a28bd309ee202444d8abd174a178c3db85cf0bfa0d1c19e82a313562de43e485a511f2088c16682d30c2e18542018b6b0992133c257835b09a52dae4028345157a2e945e985230f92055c0cd88630ff610d436284c3078e) (q (ReplayFast.packedGroup 6 0xa2c0a686ff0e461ca439888d10e4a05cc38e8229026e31240d24b77980a1c9a240c72f0dfe1c8c39485f504ce2ddc20e842d0e3212043938adf0e6213b41848c13075700a45fd8107075604fa240c2ed0902132c2de861696ef1cbc13386ff0e461ca42fa8c050e4e2b7c39884ed167e0c245bb8c1397ca1c925bbc17317f61c741c583a1053e0a4c2468bef0e32304c38f4adf8c1a305251ec72f147a328c216871916ee2b7c38d4b77994a2dda56fc72f147a329c65186ff0e461ca46468ca1046e10a41ca85970ace157c4fc85b115be317c4ef4ca7855a09d4138826304c2052c0168724994b158415d4ca3991a02a451e88eb19431c9c4ff825f005a27c439888d10a661c740b58724993f27c43984c8d95b628f62c4872f0c8e10545b88a3c882b0ab4159871f051a180c3028bc3082a2ea45f74a3d8dfe1c8c6388c8d18e2300c37f872312aa290c1e482ef18ba119c4ef8a11147932761a2871a870f07e41c34a838cba277c36b8a82993714bc3e14c998a6a284264bc20109b132562a789ce99272eac4d44c91810602025b7c2a30e9d15ae2b586c6807b00f40664a3d844e28f2424c60517862122410c5f516de208227bc41d085a13dc302484990d2118a11ec8490479323e2148391091932361e583d10b7e185430b85670abe0bbc4ef4a45961e0b54630846b1489322e5ec8c8981b62fba643c45f08962fba642c63716821814301844b0a862fba641c54f0c0d286e6018a1b0919320662286148cf316fc2f5867895ff033457f82d498ff022c0654c7d883a302a63dc5ed08ce185a1adc35b06c2133a60dc5ed08ce306c30b4c6985f200ca60ec6470a9231a2410c60510422f0c60e48218bea20845b78b6695f70eec57d4c7798ee0ee44898ac708f60d042238a9a95ef2bdc1e44c79815209a263bc4fd0bc131d62998395133931ce1d883ec980711ac6014c4585aa12340fd8c4498b710a430c8c6b13f21b142d88c5a98e304cc16a8c6f81261232636c17104d1304e0898c1298d70e041bf861898d3150c55f4c678d0a2a4c1344c65913e1ef21c9c86b0ade1b1437b83930cb9318e3c882970ef10afe1ab82be9863158c6184c6194222b9430a4c5f84760b5262ec6190c2e17b45084c5b948a0b5262cc16b0df1315e3028bc30c06112c2a189a898ab0f1c1e084ca988b024c03c8a1b0d3608f2454c16b115118362568467113e0bb4177860d0c2a27b46118569188a2eee099822f05a918362f5860d1775314e2fa856311a23114291853f0c0e1b3420e85b1091130de0b18c36802f005c0234c5182e61bea627c17304cd31360b986d8989702142ee4c498a4614fc30386cd110a10742d8808d09193116468889f05de0afe15f8540982b185c30c85bf0bd617b42b68563182a047c6224127846a049c16a45b1823e16c2623c02b05f93116099865d15ca27e42438c4386a60f22609c0db182531060488134987f173413384ab187b055c2654c3b8c0a2f0c301844b1873150c52b467587921b1c00d83b50cea02e261bc2f3099530d610486d897d3019408380ff006610545f44c3385da1e02240c46b08ce0bb42658c050b7a12bc21484810c2a1a9c16a8687046a19aa5c2cb8500620f6a618c4d90b7a2922617c6050c062ea45d84c2d88ca0ab430b4c2b8586020260cc2090555229e22388a6845708ac60c4347868e1d32614c38b09192aa62338aa882cf059c12081a6835f09140d74c2782d205c437e4c2582d205c43e847b185ca1ec2611c61516fa15a44ef4c218b7a183426c4c1f978620842a18c1d88962afa49ac80d03e108362a1893483270a2c138820d0325306e167848898332ccc0d24c1795ca172260ac2d50712122c11a8a1e9827112c0804c1189120e2420f86a6981f056c3284c0d8cb2288411182d487a7111c22c83d315fa1734006800f05cd302e30286070a96191a604c4d305a9301e22f8067020d3016176895f11d5300e08f848898032ebc362861297ff09940b88b8497fb09d450485df09d619123a5c89904c61d2c1304be589762f925fdc02300620c9a456c0bf11592fe645189fd0e392b9e2758ae697ef03041554bf588b22fba5f9c063020d2fbe006800f0e492fb623c862897d30dac23045ab9076174c41644ef89de16aa461c73b11861d6a5f3c7890a8e2afa5f2c18f09c92f8e006872497c316e441f49358896196a1fbc4f307ee24d23fdc6051786180c3ac87fb0f252f7639c85d30e612f662a78bd788be181a4dbc3f509ea0c244db84e497a715fc25c84e897a3151c4d245cb8976172a5e7c62f17792f2608782c09763112c22f89a496f30ab43144b6b8c5a18121bcc3bf068e0de25acc3b907e22f225a1c459088e196a598c3bd08352afe006800f0ec52a8e11689da95070e7c2434a59801e0b824e0c00f001a1bea4bdc3df05f60b824bcc6051786111c4d2496580760c924b1c62f0c6a20ca4a9c7bf0a862afa4a8c6230afa0202482c81308ae1d3247cc82708ae1d62472c6050a8e112c4d448c38896151c52b48b5916a241441d48b58c5618cc41248a788b2273a450c131019522763748470804b00944bd489b804a2392104c0250411028601280a0910700945e7486d804a2f5a122c02504891b8e01286e2801b00940064241804a0902007c025001d214e012889c908700944a84811804a) (ReplayFast.packedGroup 6 0x5160a284f102620b5452e8237062727fc56d8275049e05ac0a7878d0b9a18dc1f085de849f00b415541b58ac224e40b8816d0db9051609889a3180606d46378144836b1c143338ba10e0608dc389414593462b6c4ff802d028a1584155414595b627fc0168131134e2aa40a2875b0ec22e843b88c8f1489051613d85f5044619bc3558ab3055103660548ada80b30364043813115020cc40a282cd083a075415982ad026201640da80a913ba0334042818113362ab42d1875c836b0acc1568131036a098c1398ab90eb906d60c080850195016609889a7083e10a42168059018d005600a85dc80b30adc15a86690cca19ac32e841d05660ab405480b5078601640c087970d9a2b945918263096e09cc2e4875d028e06720c0c28b0c0e06c412741458662021c06c81311502123461181310912184424689a702120ad415b8a210cd61a2c47a80cb016a2c8c0a282290cbe0c544fa8313079206d425b8180828b04c44d382b7056a19ac0848489144223d459180b50166032c33486650cba1b5c3458611091a0e841c6835906ae197c0ef814503390e8608489df00b206d425b81df0a520e7c022831506260f240c0c4d70b8e06040a44331810e04c419880c7083a269c214841f15022872198c08702622a0406c85f5045f04c42378131091a308c09889a7056a0adc1598b0081b3036404381310bea2a0416a822f066207ec14f82310ea50cc65548c6b085a10a43a18a450ea507ee0988aa918d6042424681fb07222912117c08702622aa416a8a8101b20cc414f81d9043e08bc1148743099a10741d0850d948210a44ef8c5a899b162411e43318b12021c0988a8101b217d40fd841d085a302c39e41fb82622aa4635810903f6300c2468c710166225453580cd062a19fa06cc08701b20cc219bc23113450cc6323813115022dc409882d501c617d40fd8229046208f6602870c83f704c42468c03021231c455482d518d608f430a858f188a07ec60686b715d631ac33581090cfe0cc41a98393060a321211ec1090b7e310c608411184e61d2a06cc33715ee10a40438131150206542c480e318d60b5406c823d1776076410f811108d61a0430a84cd194a277a266c50d099a0f1c179865f0199044630b89c70b7a044211ec13105aa31ac20e841f08522a040ca8589191a185c30a846b03f608f446380cd143b02d405683c718161df450e40d9810e04c416a8c6b066e2bdc20f8429150206542c480e3193e2eec14981d9043e036423586811942329616f8110994318542358c6b110a143417684c68d0316f40888ae481b3185c2de80d902230b6426640d98c2e17ac635841f0852038c098888513f21a0456580d90221327e09882d518d610a420e8a81191a185c30a846b193d32362fa8c1118161df257bc087066e301457b4c5381521052611c08d01952bde0988a81032a1624386cc7102620b542468c03155231ac084867f06a629ac1e480b50b7e18540fd865f01950cde2c4808702620cdc16a8aa918462bdc2148c5308ca11ac64687610e061d9c2c480e30bea1c34539cc1114e608f257bcaa90ec21c0c3b3858918061234638867f06a60d5c57b4c23810e04c419b8aa905aa1d8438187670b12038c611842918a611942358ca117761c36149821f0eba1c344424ca185aa1d8438187670bea304430a8c9f83f608f4646c8c70195314e21487610e061d9c30c861703f617ac62986c498470b543b087030ece038c2fa8489091a11941c68c230526087c3ae89f50e1b1c342838b4114ad308e6018c450c2a30462f785eb0bda0aa435686cc943b0f0449884cc938f269c2458617073e17ac60886d08cff0e7c36886cf0d4e19a42f58a1c88ff08a44ca4337810e04c44d38a8101c617d416a8229044608d4646842908fe3284235866f0cba1aac64f82a902622a042c485f50c2a04c44d3846b00f21bd433486eb066e035e30a8131134e11ac337867f0cd62aa44ef8c230a1a096c06b89c704b2328e59180c69943269c2c485f509160e7c36886cf0d3e19a451b82a883a7141c0e9447f810e323409882d50452269c0718ca108fe01145aa83c7063932862fa8ca10c2e17bc1544ca18d5a185c64fc41d0bd6302c3be89f8991b04c416a82350446269c54085891806123433486cf180a0e7c644c35306ae133a642c3d107922c8c2e18924866f0cdc2b7854111a1291616a823b1489183655488d10c1a076424586190a120afa386c44b0e19312603d813e97f3098439782bb190a05ac399871d17f214cc39388d1193d305644c82ba9827308c3984bfb8a921822043c08716ef1c6c56fc27316ea098251ec7190576168e1398898882b09cc13143a192622342043c72f147a1ccc1d085a3055a0acc15b82b50e3e0a2c14680cf082a016e05486ff0e520f441e583b10b9a054c15d87250e32004c09580eb053e12341af808700b5168e1d080a90e5e28f439986ff0e461ca42fa85a3085a1c6415d89e70e4e2b7c39884ed06122f922d1c0a9147e1bfc39187290bea0f441e585bf0b8618546028adf05de132434385090d89120615d871887431cbc51e873309020ab4159871f051a0e8420ac41d085a181c38c85430a9232221d0c72f055a0acc38f82670516053414680cf14fa105415a82b716ee30542768309167e304c5fd83a10b461ede3db8606982b))) (q (q (ReplayFast.packedGroup 6 0x23fe139877480b7182c0008665055a0ad415b8a0311fe27740ab8737051a09cc13380cf05161c6c02d841d1816292e0b0871c89ef04c40ab8267015213dc06646658cca00044eec1570ce9211e1338273099919d650382668ccb10ac00087230e52091c1518c1b098a14ac29d867507a1012e13a804a83f71e3c0fd875489ef066c4d140d798f20f42025c8ff0003182c1df80d704ea182c1df80590002012c3ba80d70cce1e445d3829f0ead06be13084f704c5012e30583bf00b2000406b804b09e20a4c294404b8c160efc02c80010e6e012c09881af085a1d5c1308263005a1d1443686650f2114a613082630f2213de0168a4c835f182c1df805901ae000427b8c050fe9012e156827114960982002c2a10546098c5388261099a00b400140018c160efc294860b077e035c000842b00b204c413a848d000a02345938262800b0a8409885d505661ea4156842b000a20843ad891315d21b243c0808112061b743c68171009613e40d74821908e0984131802d0c1b05ac37340058262182c00284f715d61e0227bc3f912650016130826302d6001415184f6800b09840b58263005a04c44d382b7056a1acc53940018c160efc29482a30c160efc06b85d505420a5c3d4860d04c60984016800300021332001c84711321b72000c13105460a842f18263104200b4054861708d60dfc4ee89a3044629cc0008003000a1c140b588bc90431df40b584f68c1b182c1df827501ad00f605a803c847b0a8c11e87188a53016439b80d70a1b09d4151850d0e3108f61508a7104c608f438e450d84c22b6c15d816b05421c72117cb17100907ee10489ca81af016432180d703f60ab411784ef054209cc36488f50e8a02a4636422f856614340988a810a5208ba29ac90d0f1d14a621585e302620ad415b8a75021214d2117c2b30f2208bc3d5816d085a09cc3ab82690412149e05d87448a1b1cdc38e871f054605b413987190a1309a411ec209057507ee0fd84ef02620a8454087e110162eec16a8aa90462087c0ec823d0c1a143211ec195047913be150873683f706542778131150207ec2f1842b07d3185c233837f02120fa20fdc131150206543f0880b03f610b4214841f1042185c16a8a4508d631fc2ee44ef8e461bfc39b871d0bc610ac4bf8523127a18546388c1b1806156c64c873309de14ec60940d780b2035c28485270a521c3615087748a530a84114813115020ad415b87e1101614a454282b30f56202c3f082b5056e1974386813713f11c361148131055a1234386835706b2077c0d8828a8a532aa44f98c8f034a14a401f88848a4f04c454082b5056e149c3ba87610ece14d6215848d184629ca293c527085a0a8c117c131150208ba293c1311502149c29a4a738856178c5548a41110a297629585fc948314ec2fe45278856178c09882b5056e25fc53a8109155212341ab8527150a1c3615a82b70cba1b5c1c145278a4e21aa29ac13115020ad415b82b310160aa43558a850cdd142615a82b70e521c8c37f87370e36178c215897f059e0b3424683570a5e301429581a5011a2a0a06bc0590c861c3406b82a10eea08a44d140d782622a0428480d7085a0a8c0fd45098eea1d843b385e30856185c23383e881af14d44d1821b046a088c28480d6945f20dc485c2970f51035e0988a8118d6208430a855b01ae0a5c48587a681af04c45408c6b1042185c235866f0d561f840fd82a90852035a284c27b1346088c11a821b02622a0463588210c2a185c2ad846b0cde1aac154850912161f6a284c1311502268c11182350c2e18544bf85090a76277a485c42b12fe148c61485ae9043178c3f081fb0852304229ac131150226c43ba87610ece178c4bf86170a6a119c522470d8e521c8c37f87370e36178c215897f183618546388c0319321424602853b0d0e2a0a1f4cc0319010166043805901c609d4485405980b2021c517874f15b627fc342814d0296053c1f482930f450fa641082910b9a162429980f507d223443038bdb103d021e043870d138f048c237470d80b2021c3868a1d0eda271c11482b7056a22bc3b687110fa61ff405a80ad033a06944aa803f11a607fc25881470a7e305a50ec27311321a1413149c78e221f4c3fe85f50eda08a416a812d023624e44e380c50cf21a0430a49c7834a1db249cc6170b7e17ac2f681a5018a0bc6178892a9097231c58a474b9146319a386c0590f120cdc3d182b300b21e2419b87a30bde24343b680870e22185430b83e105aa04b408d8681834a1a1c0628b1487c317bc30b8789121a1db4388823504460f0c0548a8b16290f0e3c48aab04cd0cde3a7820918162f64342844b04ce2b1455f433193921d920a2c3310eb61cec45183e115b5016602c8087028a0e8414f8adb066e27fc01683c30cff15844838010878704c41e1866584520b522efc23105a90f0e3b8873b0c6e30ea0a2c059028a0e8615682b309e20c4e1458adb13fe00b40a682aa828b021c02c814507420f0c18945dd98d629ca1e1c13105aa08dc1e144f78e8602ec16b43c3866229721d0c41d09e2181431b8607078613dc3c683a10412099c2c7c0bb00210f0e278842d02620f0a266c73b0eb608241f0c0bb0dcd0f0e56d89ff066200b44d7873b18321d6a1d0c4f70f1a07844258abc828b0514198c1b50ac227fc486802d0db9) (ReplayFast.packedGroup 6 0x6544e38679015219941344ae9832a000423e82ad05660ad415b87ab11fe243c416856310161f8438a8ae904e202040bb808309b230c4337866b096a1b945918984986b1cdc16ec2dd08760a8c3a982a1052e1e343d3816d0412163c1a24b27948217f42638425078e1a9c5458a948a1305b41a242dd8a12178c53a8b27127a0b7430a855f0ace304454380a9054210ec60dc19504cb09cc00f8264950f2a2c54381b2982304b462f4b278876142415082cf158b065413980c7003e31e2284c50914970a5c38f450988760a8c15087190e3a09cc0b6850885e317ac2f682f093ef185430b856716290bc62df82f0887710ec4fb883314961dd438a87e110162b143404af38a522bdc0628599162a077449c4681846e0b54096811b0246000423e8a3b0c2a185c2b38b150d02012c0ad8b22958b202c38a82cb856e0ad411b82cf019600fc335869f14421a2c159846f0552058429982cb0339292e4fb8736947728ec2988533182128ee2de8a190b32131c1a98c1093ef27dc61444d3948217f421284d3095e130c26483c715e51436104850c93ef27dc15082a3052e13343ae40a181421e924fbc43b0bc60b7411b8a750c1606d432080011476185c16a8465022614bc1238599083a27da51dc23714760ad411b852f048e2dc40ff8599084a1b343478183034600d40468ac4949306d439a498f8ac608dc2ca859706ae27b45be82b7122a2aac0ab82cf164e099a21dcc1b1496000423e87750e2a1f844058833046e158c48b898f1476165c2ca817d02f60d5c21d85ed0d8e1a9c328804b159510ee1ab89ed14920adc55584c508760ecc20183c89497292c614c2a10f1a0a8c3a9829715661e9a520c4351481292e2f184d10c1614bc52587d9059a27b260dc7370e66158c38d82371649303662c873c953f18e454f463d82460b520dacc0d036913c628b84be836b06d400084f10c7a215260cc2ed1696131c05680b50781012e08d804a974f1a2c0bf41b589e22e9c41982a305421d4c2b0858f03692e9e2788001174e304c1fb882c982709e40ca8004974f199c6098279174e0a845b980029827304c60bc75705421cf2609c56311e20a8c3c844f189e2303653c800097b7266c4708a658c0a299430148e188a6238253cc63914f12e8e30186051786150c56bc44317dd29962a385a7888626aa2d2c5d508fa169c2d248df8a9a0e8c034837705fe00c440688de81431d44050878a89e3000427885dd84ea17722fcc11b14c914a60a18ad689e317e427887750a5200044f7c833046e09d44f787f5008a285a2fcc73709e313c42fc4ab384122aca286c10700ca0042278c50d05460a8414b84f1099b007c266826696e30b6416f84c68a1b14a4286829709e20a84151800116af09d44ff8adb13de055c0168a010e8e30d43c04b4997be1b6258bc1c316031ffc0814af7806a0314535891495e30aec4f58266958b08dc51d8b1c95732eac48c4ab38b1e2abe55782668a5309d42944aab846e2e8c0d2817d122b00fc0228914814302844478c5104cd14a62948aa9800a1dd2294c529105a2a4e1518a7393fe2b6c447816b14e30a843c545298a5220cc2fcc5f905421e32294ca4b07d214a2525c23716fd291616780ca847b08f439b41a989f6091451e8189035128f627d824516ae02024b0c60508862d3c30143cf96920f3a478c23115e1231e0a782e6912b173426f8419052121b60b9816b0e1519c617684cb13ce0f2405b80af084e0f02332c157003e23c45c1460d82d21d1216dc2db05be135a2eec63d124d15ae1a689608a6b1c7c131802d0516053439243e982c223c21f0c73b02e21be200fc01f010f05b40b481710db9007e3ad81730c190006000801f0eda021c19b80e314390cde14f874e810f000400f876d121a1e22025c12d0cd5007e3058001077e012c00f82a1104a0584043405981ea2eda00fc60b0002012c411872f003e06541df878900b2209404389c702ae1d3c19b82670f461a141f0802505aa044c004405980022dbc151805900b70a5c3d1405984121a141048a9304cd012e501860b077e000402c88251606182c00083bf00b22094150860b077e000402c882516de038c3c482090d0a2b6a00fc01f0002012c0b087888097000415987a30e5e007c4e381570e9e08243428266803f000439788af0c1600041df8059104a1cbc48b87d30e221ff4056801f086a109462a401f8c1600041df8059104a1cbc4aa80ad0bc60acc38887fd048e0f2416684c1033a06942e4803f028e19c451040018002055c13380010cca016c00f804b02622a040548c6b0a6a1abc1f445358262075c16a44f78a6a1dca1f4c13115520b5406688c707d210b42148c11148a185c23585dc87d324ac1f4404b8002016c27b801f8002055c00f8c9d00b6007c38d8a3d0dfe00040ab812b085a0a7c1f48c9d015224aa00fc66500b600040ab8267112a1c6415d801f10da1c7a00fc60b0002055c33287370096016c13388950e320aec05485ef146e0a4c30a871d18fa050451f87290e461bfc63883d10796007c1da864f0ca219ac177856a90db21b4525489581521ca439186ff112a04ac2168127003e300c1e58c0d076a303a012c0fd0896009444181c703dd293613488990a4d2776486871c8a4f149c3ab46758c8a215a02dc00102ae0acc02d86750e3d)) (q (ReplayFast.packedGroup 6 0x9ac0c0cc53008f011c51186af030109ae02381450b9e01f460886e507ee000405087030ec21cec22b86070a46060405480ad016a099c266823105aa09ac2b3859484d7044c08d81070ca600a40a086e68303011c2e78c1118d6000423e82f1087501f6372826b07ee05142e780470002028415682b7056a24443b387030e76115c5d58607099a148c5d4823114ae0d441ba807d015202d4133810702ae044c0c08c4b019501f606380c916962ed4096807c84d70fdc0a285cf00020284372860b04d6093e139826104c6226412742cb8a3e054c25f426b8b121cec22b8607099a148c11887d8828b051405081fb82221dca0a2c0a107ee011c2c4860b036a09d42dc85d315a207ec071814513fe2b6c0ab826b13e20cc42798b9b07ca2002135c76f0ac2223a0fdc1fb042a1db4507873a83f71dbc0c9c751121a0a7c3c540a1846e011c0c980a10b9e09ac0fd89a3104507ee13581930142173c2e9882b0c16011c1fb85f5077e07ec3d482cb08ae015c51387ff032221b413389cb097607040aa42cb8142173c305804707ee064c2e9882b04d607ec51687a883f708dc2c481fa84d702842e781930ba620ac30583f7008e16241df82ad05661ea43388647185e2122050c00108fa0b2c02389af18d606541c780a109a209ac29183f70bea181c20e81090d0109ae023811b046e16642ca85670bf22bdc55840a1808e06541c78c6b135e04b408d8123000211f411b83f70142115c22984430ea226ac2b1898f0a0e16542cb86190bda103c1ab817d050902864d7811307ee17d41df8057046e011c0ca838f18d626bc096811b0246000423e83f70bea09ec30385230b2a158c2b387d7014217e43458af283f719c416180810c7a1d5422b87ff0c0e07ec464826b07521fcc332c16114010ea61d4830907ea128446b84e90cca12ec17389a505f201341f5426b84d6063c4e58262814f1ffc053474b846e18f20fdc7550f1e07ec05346e5938e011a338c28b051a1624338875508ae2eac3038ba9119226945ec836906da1e3c126816114021fcc18483f509d20c9425d82e71396008c133467181c628a43f9830907ea235c06f42db801a003c15542cb87ee065402382370bea0e3c55082cb046e011c55082b5056e000423e856305b616542cb898f06ae19c4572815710a22ad236ac29f0f1d064e13a83f715a2175402381b50ba6064c3d482b3052a26c4149874b0f11064e13a8237032a09840ab819315a227c418982ad046e28044d187ee8327064c56882ad1346207a358c52f107e10d460c43f78b120b742e783f7106e242c1fb858905ba173c33ec8370ceb0a8c15086458f1e07ec2d5c86d04cd0fde2c4860b04ea16ac1fb83cf155116ae2c482dd0b9e16ac52a87a88b570fdc023827513e216ac4ff8adb02ae02ec50087f50db20a8410487808b57182c02383f70b5619143ab82a113622d5c5b746458b120a8c2ec89ef0ce916ae1fb8275008e27c411b82ad04e205dc0c785ab15b602ec5a445ab808e0fdc13a89f1055a09c40bb85ab0e8e011452245ab846e0a8c5ef87f487ef162416e85d30c162a4c2d54047808e173c3058bdd0e6a191402385cf0e6a09d41fb80470b9e1cd433cc2750479191610a871a87ef0984131815707ee250c5fc43f784c6098401683bf01850f3e1fb864515e902be1778531079d02360e284de808f00042c4804705ba0efc04680af0e32115c38f85f50cf20a4c4ee46798e3602de0af82370b0902be04682950e3d02362c482dd011a1c6402380b7015d19c61bd8aaa8ccb12e4523456b84121ac20d6c277035900d61bd856a802b00d400a45b5837a2a0a068c5b901a10bc62f182f087270e041c9456b806a245229ac63b17450afe1bd82be810b0fcc63b4015810a00521e0c2df078100260ca8008886f18ec4b0442790f2315a207c5b51841049e1b888c2822f152c5d240e786de311a05bc273182a098a057c00108fa1c6438d8457046e0b5439487230dfe17d430385230b2a16642b38c4114760432046c2dd008e023438d829f13b902360718001046e049c14f82d50e3a039c08b808d088602bc0e484de811b1ca439186ff0c0e148c2a785470b2a16645f78567080229ac6304047816e0acc38f804705ba000416682ad056e0a3423e87190e36115c5d586070a462ea42cc8c8b17de1c741a88161033a06944e4808d10ed0e3e01a80370e0608dc0d14047808e02de15982ad016d0d8e2ca859706ae0e7205bc2730a69011e159871f05ba1c6c167829f0e3a23046488046815f114c56b4047855a0a3406782370e521bfc07182b7056a000423e8a210ad61a2c29487290e461bfc1b186630e521c8c37f80a9016e02bc13380470ca2055c0ff89550a6219c21b1c66f0dca0e3c4c28613081e284421b8a6b01d60d8c2cc440f8766109c20745358a6a09822b5c237055a00042b185950a46181c22984430ad62fba1c7c5bf071d10ee54589f6871f19f457242dd88760b744198c3515d209cc332882d031619e416a811b105a304440587e10e2a000436a86170c32317450685bf0ab619f418384e7018a1fd41c7831a8dab20b440587e108fa11944db87f513da18542ca86d50b2d27b638a8567133e2c5406289888cf3086c118879102da069c134803b1429199621d82dd106630d4574800108fa158c4f6861904e6) (ReplayFast.packedGroup 6 0x1fc35982d703c60ab430a863d0206041408980a905aa1564269463d80c230aa0f1c28f03c62c5a117c0850b9e0b74000822f088a1154322863d0b76075400f82090dce09240f880fd068919161048919149e1d140e4806503dd18f604285cf083a274c084800108aa08241df85e3048e29d431e80f101ee16ec18086b305c6245c5208645127a18542ad85e1098a0bb434386d90a720e9c196821b05a616bc24988650649191604285cf00020b3440681ed03e21dfc0ab83ad11ed18f62dd80850b9e178c53a841d048e06544e981090002115410483bf06021acc1718917148218f449e86150ab6178426282ed0d0e1b6429c83a701520cb410d85af092e124c07f8a2b064918f604285cf122e0b8c20e89d300020adc15a82cd059e032c01d8045007e1b6445e83a7064e056c276819d02f61bea117c20903aa02142e782dd0c7a08bc2dd801f0dce09240f588610efd18f610485bb0e890c860828061101108be04285cf000208bc16682cf018e02a42dd820905c60654170880d014e07b40f5806102ae01444ed86d9074e0fd4192422f8bc602142e780010c2a156c31e8a230ab208bc03f82090df601fc10482e70642194c40686448ca701843bf464585c607ac0ab84e113ce13b436c4321820604e43bf880d03d908be04285cf000216ec04285cf0bc618542ad893d08ca0654406822f01da03cc0f6877f075a028c2d684a10642015231ec0850b9e02a411780008bc306b430d83c10d8e303c265422f8b76203411780a78386029c3bf45bb80ca05cc49a45b78c76278a2d3c63b177915ae1078b008ab302142e785e3127a2df429cc0850b9e178c53a800108fa2ad454585388a6b318c27bc2a1117110de04285cf1446000423e82b30bde0a5c30b882d15162df458a407d80fa1cb21d5c3a709f616b20dac5bd15ca0bbc29f84c6835b10942dd40d98c062f0c30285430b4d01f603e81b5008e14d4399407d8e6e292c03e87190e6e178c04285cf186a06d4150871d04120aec06c82c3101a1ffc040856b00c2107407f895b1089036638c871d041209ec1fb8455035a036417c833e836b02142e780010e59060653a86a7152a300206cc71f0e3a1c6446f83f6810b06d406c8755079e0eac04283f11159036606c818087ff122c1c4839e830306d41e783ab077e182c14f878f18161e7c5cb85cd097a0ffa06cc1b5079e03640da8181046e08c427b4181886e18f40c04437875606d42ac86d4875706d440c804710620f3c0428181086e00042dc85d3105613b41848b3f17ca16dc1d587548b6f10dc507882287572ec44e5826707561c2a2acc1b5055a0acc3d4897707ff2fdc2d543cf836a20dc15181b50542191448543a9860a24920dac085173206d41dc89ff07522b6a198c3b913c906d604283f9079e0cc42fa888d04ea27fc56d863713e200b406181b51156205453083e90f0d06d602381b50ba620a217bc2f714b10f3e04283f90c1616dc1ff808507f2156440d83b9079d0ffe1ff808507f2182c2db43ff810a0fe41ff82a3185217841dc887b0e7608dc13a8b7f13e229ca2f0c08507fe30a402386528bbb00440b5878c8b6f09d449945a584621dc2198c5a50ed5036621b8830810b0214088808501b21fcc0c08773008a208c09888e70152099c0ab886d034a08a43c740d9810a036421b8831008e2e5c40c83ef089e0f5c5a8836d0c0d021606c860b066216dc54f80848b6f0cc406c89070b6d175e5b985610fa116de13c86670ac2098c2db87870d220a7c3a645b7808e06d42e9821510510e8628c829086630e8406c85a506621daa2d2c047036a1dc42e98ae70edd0e8606c85b70c6e22042eb85b7074203640c086370c06150c3028ba10bba16940da45dd884e1e1c14f83468b4b2e842e985dd02622b9c2d282d48bbb2b9c40f45b783020e842eb85b706630fcc1dc85cd13fe0cc45c245b78b6e270c02382371346204a2ebca7901b116de3f680470fe11696114878a810b09dc04240d981b228bc06c867c8ab3011c2d2883289f303043b143cd8966135a18cc37b0915036606c83cd07e60ee43058319079f21ec3ab829f14a50f3606c860b07720fcc15182a104ea0c6413189ff10f60304606433d87ae00bc170431987e60c645fe830a86330fcc1dc8920835f131418c41ad8746153456940d981b2182c0d785d3067a0f3440a81ad079d0f362e98047182620b441981ad89f2062c2ac85d70af606b20d7c5dd01b316dc33c8671030203643ba87f504ea01140d787910452285a06cc2750bc203641518b0304c21d1c1048c4c81b30bb42dc80d9079917862f082a10f011786150878908562f8219ec2790bc22d4c40a8047067917760da8c13103516de2ee8a030b6d1a0610486908b6f19e42db8681185220ca340c047103614bc2644679836a19c640d8653854217e6151878714c21d32279c2b5139910ee22a800c87ef25ac5d58bee817b02f43924181830209d439a43e59106181a0c0c1810e5a0ee4130826307531734198c14f17ed09ae1dc8b84807300e401b84da83031cd452480470c1619e413a8733137a2f720a2c68f0ded028629d84c680fb0a8c39b4047828a01f4372804703020acc56e40478dca01f40a285cf000202841fb85f5077e1cec3ae84570566057c023811301520b541338231003d01f60a286e500fa))))) (q (q (q (ReplayFast.packedGroup 6 0x178c53a853505ba000402e816b01b209244c18799068a078c07c821397721ffa0f1c0850b9e14d40b582dd0492014e0818061001609cc0c3805281b305ac1df875d114a036400480f9036b1ffc4068bb881b31e6425e891714821e5c383841d0f32274c2fe81c713060414262834280bb008414b8aad0a6a313c4484021810a173c0008047004201743a9863b01b101b62a189aa80bb00842fa80850b9e000423e8047177a18ec54c87db0e262acc3c6805d00a31dc4013cb83120100860108c17004202142e782dd004e014440587e10e2a1e4402e8775171a09cc526405d810a173c000847d045205840d2803f00ba0cb416a82f1023624e430a86871629017604282290b9e05840d2803f033a04dc15b82b5059e06d402e84b103fe051c29f85c90766221202ec2b7056a328c33540518542014405480bb09c21b7402e875b003e019e13981a880bb02142e782a109c2178c38288af0c2a15642ad8a690f15014615080850b9e036c000805100ba26ec22a810700ce1b7408980850b9e00041d18265010a173c2f182a114821df43828a75008e1d6c036861505aa04040ab803106ee148c46884d28203004c06380cb015a00ec531810480db1c14166806d02ae00c40ce81a506ee00fc29181ff11a213ca036c0cb0076011401982f90f01019e08982a10efa1c140a080850b9e178c5208a75054209ec1338157003e245c06380ad12aa1954082866d078e172426085fc80bb0144150877d0bc602142e78001008e141c02e86dd00ce0ab414486150ab60404083841d13a617f429185210972099c3c58157003e27ec3c082c3074e01b40404101810a173c02882a1008e00043be805d0dba019c16187fe80cf004c28382a10bc602142e78001051607343ff8081020e020c1d6841d13a617f4033806d0eb609143e6406d810a173c2f18615127a020c0098a410efa1c1453a810518661314026868701462a1c10d832c80cf02142f185cf083a17f44e982a114821df43828a75059e288458e8651035a12c42628181158a1d6a02ec5070b9e178c5208a75039e12f414582ad0c2a156c2908523048e107421281070d4e1ffc37781f304262fc42b7405181b602142e7800101ee03bc02e83a306de018c03382a10dba02142e785e314821df43828a750002099c0b4801f00a2245c3f38c3309c202b4082405d854226ec036805d0102073445d406d8a0e02142e785e30efa29d4000847d0dba01b40e784bd05160ab449e861508ca156c42c85210b42148c51c878b095a2c9a013c0850b9e000423e802710161f8438a810103c602a429382f1176e0f14156861715160b5c22a810302261ffc06681f310950b5e48c8291088a15aa080c2d70201083e0ca81e791fe09a2080c021004e1f8440580850b9e000423e81010152149c07e82f10642018c0f38291041e0202190cbb7157230b419041e7851e072c040410182021dd4306834482031e4404285cf0002065411481e708aa040408982d504ce0ab40ba814d051d079e04285cf000201b409c8101088a2464053cbb70695009e01080270a46091c20e83a10aae0dd408180850b9e029c0004027810a173c01082a105ba009c3ad81e7017609960b8834483cf0a8401080850b9e0b74013875b0bc600040f381e30152138436e8bb7078a0ab430a855b0756214c081844508aa26ea0f3c2a1004202142e782dd004e1d6c2f1800104ca02a436e81e7055a18542ad84e1048a0eaa270cc330f020f442fd8bb486432cc4007426584ca1d6a013c0850b9e000401380bb03c60b5e05d802904cd009e1508705010a173c000802701521b745db832105ae0f1415685590f1612ec10987ff0206111422a800e878b2edc5d5828f001e072c22a8b008643021415087050bc6173c0ab814f02960534477828f18660ab430a85590ab624fc3c542d7804e03f415086dd176e02142e780a90e0a0b5c156893d0ab211943c584bb042602040318b3113750b5e15086dd03cf2edc5d5828f001e072c0318080804f065401341e381fe029e09c8808804f099c0ba814d0521008604285cf05ba00041df81d5014e1d5c0f182d702e62034010873b03ce009c0f481c301020eb43e68113158a1cea0f3c0210e760efc16b8173068900861df82d7101a05cc04285cf0002079c0f481c301020eb419080a900422cdc0514321810602142e7891702e6148c12384250bc6290438087430e920c8430a83c505d20bb4019804d0e8d0f162f080ad16950c8629182cf163a032c261803b05d21f7a16bc6f901862292117c1f100be02020f1c0850b9e029c16e81e302e624d40f3c173004e099a0f1c6f9101a22a20c0c0850b9e178c5208917020a0b3445781a5033a0f1401f85c91442051c3284105835a0f042658b29098d029e04285cf05ba000411785450a9a041405381d5003e211c00241058412149c48c844501b60c82053c54d0a8a148c10480850b9e000402385e3048e10742128435020a036c00686b305c60b9c40681810c2a156c0f180a7015215645da86fb0db213b427040a784120b5c053810715f2044c25784ad181106062a2854d01b62034104800d05ae148c04285cf000211f402382b7059e078c0c08af9098e070c3bf83c70ffe0eb442d4181895e12b40c041e383ce03cc1334105810a148c123841d0bc608242e78001008e) (q (ReplayFast.packedGroup 6 0x55c0ce420f841e084e2698aa5049e1db4145814d0ec6026c3c489450c5214cc50c83e703a712ac2e6407f87360954467407b80a601ec3ab80b3115d01ee03f807b0baa0b3c1668053055a093c3ba81d30b12192423e84770c52156c06585970b2a0d5c28487ab055e0ac401a41d392c620940e983a10a69074e145843b03a6084c4a241d3849e1dd4071862908ca122c1c581530a4e0aac13380230062055c4ed83eb0fe9054e145815307ce173203dc07f055a014c311855b0c4a119445888250fc21c5416782cd077e0b8c12784890916165420e841f0a4614243d5853502be0abc158820b027e025c435807b03a514262ad843b11e21e42171c2ad00a6188c2ad862508f2119445888250fc2202c41985790afa15dc41680811232174404183510912122c20f824f0eea032c022839f0da61b4435b86a7060a0f3203fc053106e0ab403f85090eae0a7c2ec87910cce1dd448482e30fe9142615680e313fe2b6c13a8a050a4d13ce624810689c3188c3028973092f2f0c24b860289a7188c3028bc30c06112c24bc51505b512565ec82da8877026c55b43e39206122423883e3147d10de0ad814314ce03141fcc3b307950f8e06580b50cbd0f163168b4116d6188c4b9857705b50eae0b0819c8743293c107407f904a01fc41b4343827e1faa193c10b018d0be640685ae80a7014c01082f9052e1eb217cc29705f2175402985f5055a0084383879d064e1e8c098842b091a2cb4232810f0c4a18a4324855b0af21e942e884ad09b2080461182c0864f014c15688b108ee18d431487a70ab60b3459243218c6a254217cc05312150b8e1fc8a0885bb18941f1888c85af1154471428981360aaa143c41701bd09960e581cf001e1ffc040845517e50926104824880a70a8415182ad0042014c3c9875912ee0926379809b8176313a029c2ad0516014c23e82a105460b3c2fa83bf01361cf44bb81c303ce2cac23289910c4a19242cd859f045f1be40b9822e83cf27fc56d81730185026e02982a1059e0ab40f382490baa0a2c0e48977175611f42fa81b504ca0034122864901361892132c5d512ee2eac23e85f5077e0b8c402833f05c2018423081070132027c13280cb1656011423286d913221894193859d0c91099600f83450dcd092614581c912ee2eac0da8adb0e1621b44d28065100a0914418869d0fe6013463442458a9a16ea0f3c2ad0516014c16781e704270534107c91f04cd079e14589451322026e2328b2c80d305cc19f405385420a8c15680210516014c41387930eb225dc0e481c317561bcc32d87ff00d1014e15682a3059e0b34029874f08ee22c44c886350ab62c943a9405385160a841518bab00a61e244bb81c9038602043428763157e01840b9826904e61db4065803b008a00cc17c87ee80a70a2c15082a30bea00841df805303861ffc04d847703c7156c4c8405397560a2c0f1805308ee08444c841e3916e11dc31482110ffd061646580de81370a2c2fa8bab00a625dc4028061030a1a143b1810702e625645f4809b10c106165d58977051607244588635164a06120dac0bb055506162c7801108761432029c78900a6162423b86290102040428e894504e226ec005827308aa0e94031825100ab128405183f500a901a622a806913890606016814b0de5045e0a985cc8203147412640d9808a1d1a03fc633116101763188a5a80a71e4c3c4896f0f19013e53a85e31015011e1e084ca8043271c04285cf0002011c010804f0ea61cfc14b87570c762f6a027c021010a173c0008047009e169c3d382930f1a014c05488a5155d014e02380850b9e0004010804f0b4e1e9c149878d121a02142e78001009e115c2fa8021077e2cdc0af404f804214d40278a4f00a6013c02e807f01da083a03fc053004214d404285cf05ba017459e804f049200043d582b30bde185c03f8983123211140ca84650a1202a407981f103d207040a980810106216447f84370b422c4203fc527041d017602980cf0042013c3d585ef056614d404285cf05ba0efc3ba805d0012044c07782d5101a07c40f4852303620a1c28885c480bb021402980210b9e000422280e080a702142e78021009e1eac1598535000201740b6805302261ffc03f82690152149c0c28afe80ff065447f4053804214d404285cf05ba01740b68b3d04920654027800100fe260c48c844500a501fe29381e680bb02142e78021009e14d416e8001077e1dd402e816b00fe00243ff880d038207a407c826680ff05ac2228455022e003c0e381ef01fa099a02ec0850b9e013c01087ab0bde0acc30a855b0a6a0b74000852700ba203403f8445092e125408b85ae80ff01fc3a2405d959e03fa027c0210a6a02142e782dd00020a5c06c810102da092402e804f01de084a027c16d0492142405480f303e207a429181c1176a25b43cd83ad009e028a080c0d9052e008429a80850b9e0b7400083bf0eba04040b58181001203bc0da410180420a5c29a810102e62242080c021052e2ab43ae80d9010a173c2f18a410f2e1c1c53a853505ba00041df81810012044c09c80ef12da090c0f885450a9a26b40808348830302142e78021052e245c06c85e314821e5c3838a750a6a0b74000841d0f3203dc4e985fd0a8a041426081f1098a060410d893d0c2a0cb4343853881b3021401082970b9e) (ReplayFast.packedGroup 6 0x23d406582230856274c0088131135e2cb40cd804512aa07f41e486d30da21b3c17786510cd207fc234852b0d4d000e14b800b000614d401d875d01c60efc053811305a6002420e87990a0e03cc29780c281e7274c3ce87970e0e2d342fe80b5018a16fc2f38143109e0f2201dc16d04e609a40548aad030e059c01d80c8814f000c00582970a6a00441df80a70eba26bc061c7a70c6a038c23b8b35043215f43cc896d02720022053c01102da09cc13480a9155a061c57f40558c92188a005c00b014e22dc02a8267058a1f540a689450c521194098801105aa2cac57082cc80ab281c45b400b80160154053c20905110156061805508aa111405382da81870b143ea8bab04ca25144b8405581760aac162847700c61ffc39588b105160a3431a81cf01e6094416d8081074a0152005c90d0016115422282db014e099c0b881690695029e05d80f5014d002e5c583bf08ee002c03187ff07ce0202031c2c705160844314400b88ee1cac31a800b058e187440887ff00c60b6c20a80bb0556073c25e82570a41018e1d28063020e02ec061400b88ee1cac1458629042214744a2808105b6002c1d280630187095c17f837680d32e1c13340038222049c0618069000600443d4899b05260a545d083890e761d4c4d989ae824f030c034862b0c0a112c4a180e30c062f14001801102221ea4149812717ce04c44d783e3957a27542a1878c8223030c08880698006030c008877300d21d5414f878f03ce1d2c418406981862f3c411813100061dcc0348831002226ba088c62b07c5000e0618111000618ac3018605178a0efc13c856115ea249c278888b08c5000e06181110c5623b4061811104f22dcc2b08261000619fc36c81571391079e316889681870efc0f3883714aa27fc56d87a9005a06d406141e7877e0a8c15082970f520fac0da81e70e7910ee20e8b4c85bb18c416e43eb852e19d43d443af84f20eba190c84306410f9e1fa897487c70b1427043c58716028a1d0c59503fe1594328884d08d219621c4c62f0e7a2f145324313925a13642878148836b0b1414589ff15b605340da42dd858a0b7216bc44512ae2462166c8ff0eea2e3413041d1943a1db20c0c34105ad052e3b88273082a22642c7405384e62102008c02100220ab4029814b052a0c4c3d6414b804200440a54053859e0084008805308de1d62029c02100a6004441d81d1030217fc1df824f0eee0b343d6815f05261e4c60585470a9e026c248865b077a106c1a480ed11490b360088021059a0744029883b0a460ab45d58ba90cb6153c2a4836906da1e4c41a864702c2199413787f7105e0fd418489650349052e156875904ea27fc56d8271029606d20c0c01100420ab41c4827513fe2b6c0c0827087130084156801100a620ec1c48607059e11bc010801100a620ec0e8847d049e1ddc323841d059e0b343f2880f0e2e1d645a0844b0cb60e843d682af0562245c4e980c7019602a4022803f04ce1fdc32c8157167e19440ce817b105d0e8620e880f0e2e0ab413d828d051603d40e682670102055c041819d091208045e443898c0e209c154844308a60a5414f865b0f5a25ac3c942a991f2181a0e8c0210022014c41d83bf055a0aa40e887ad05c70a4c14a87fa85530044010805310762ef412ac9c70eb10746146884901b62f0c3018ba90cb501fe31689e280f70e6c24640698c5a1814301844b169d011e2cb848b0ab62602008c2ad00f60044010805311661384316813d059e0efc127804704f60a5415782b11336057c38087490e861d3c3a9873b083a1224246839b007a274c32e86590ca21ba4063814108e202a4200826700d2118a023c011059e011c237873e808f01ec00882cf03a211bc16789a7055a01ec0bb8021049e0b3402987010e861cec01e807f008e0aa435486ad04aa0b040878acb144a122432880a9078e27e425b827f987a099a12ac73b055a0a34107c205040216540ce852302ae181c46d8266808f093c39d803d0e02323c4d3820f008e0b02107c205040216540ee819c83a30ab445982cf08de1d3a0bbc4e10c5a11bc3a94011855a01ec45982cf059a004413f829304fa0abc15882ad0042093c0e8820f00fe09540bb809b123e22941554177819601145508a810cd61df43c0891f04ce055c0ce8177018e2c8c0bd878b06122f4c53381ff0802148c5eb82da84ab2a84540865d0dd21d843ad83e317b210744fc86070a0e148c16d85950ab62fb2107caa11502093c3b68789007a032c5ec803f008a19a432e86cf0dee0d8c2ad8bed05b6141c2a385730c0e10744e988d302b605ec0f241d1878a1e3404d891f0bba099a008c021055a01ec45982cf059a0f1400887a30f3a1c1c3d3824f0eba00f403f81d1058208141008595033a148c0ab81dd0c0e099c3bc80251559074664787070f3a011e0878acb144a1224054841f078e099c0ab804680230ab45d5807b051622cc16782cd041e0044102820103a216542918607083a117c24486db05b5074612783c504aa1dc2008c2ad00420a2c0088a81134e01fc1608a25021e02a42448267083a053430382ab1752078401484f303a1004615683c50e26200c00880830582043c56580c7015202d413383890912055c0e5c41f078e011a008cbab05160f1409f8081039a072c16d81b5180e004212ac91f04ce))) (q (q (ReplayFast.packedGroup 6 0xe7c36986d10ca21a7c0a48259054d0b8e243848d018a28fc59741798126274c0ce81a502f221343288a3f0da6031414142e18f8604b43dc842b0e121ed43d787c50b9e178c39089d3122e2904109852f042a0414262809305c21a1c1c3861485c310ac2da89df023a2caa049c12f007e123404981a4842b29041768104825b02fc096877b179a085413342d7899e2c6c123412d8f86065405f83b903aa04b429e82cd1636133a166cb0509910aa60c687c0805700ac1b7830085370bec17b4299913e1e2a144c22f0ef5099617082e507ad095e0c182f50d761a3212ac56502fa1372124c2ed0f6508be2a38c94842b05cc37e40f3922e30144f380ad01e5063610a87bf031a296c3d9418d845e1ee417682150f7e215c42a84eb0f7a12b40c6812d099508be4408215831a2d7c5b085e316ba1dec10a87b903cf10ac0f3421593fe06bc56d42138bca2972108c6b90da50836104871c83fb2f344f5886283f7111c5fa41f990c61c620f3c53d0bf907962ae83cc83c716ec39241cf839e0a2a0e8c085039720740018738837300b437e41af805a1bf40b5814d029e1dec05f8741112a0a643ca418791ce1eca0c0c2a50f8505de11683aa82e3184c30c81f915c9054e05580cc829724ec5fb83dd178e099a0a1c0850ef504b63bd811b82c21d7a018c3b90061015611485a48063015405f83dd10c6173401888c6822314d43e1877b05361e5202ac45b10c60ee44f2844908ba0b6c2e6851f00aa1f543a286fd052e224202ac45b089200344318029017e11441dc85cd0a3e1f541a18863006202fc1dc83db07e202fc20a891b10c62b6c22d844908a21174006802915fa173428185170a36147c3ea87eb013a027c13685ad00a9042e08580ca81eb0e045d6857081bb2f644728602801707ec00582751041030e2a2800c816f1124589404b81c6037201ec54f17a1002e005803d0e760a7c3ad403d807a02dc025821504ee2c6418583f307722b1c30f86c917ee2ffa05bc03d1102012e00580030e9a0a7c3c3403d80161b543aa402196ce25e2005c00303f60084315800a8043008400181fb0f0e1d6c13b891a80431c340fd827700222c6405f8b8907e62ffa008c0030542206a005c60508ba175c3b540038006004401080b7104e04c416a804b0042000c05b88270262002c3d6829710760b8c14985d500a61ddc01e86470b121f944078717046a030a05bc0210006002c3d6829710760b8c14a875900220efc23e8457154e014c05b877680970084001800b0f5a0a5c41d82e3052a1d640088839075e03d445a8b6d13621dda005c0030042095400180210016008400180530eee0044114804b1346209a025c0210006012c41d80530eee08a4071880f002211f45de82a9154e148c4d7811b0b321654096826702ae04440d2412d8042000c025883b177a014c3bb847d154e08a407182a90a46166400889af025a046c0548a6b0452199443b83aa82231a1c57b404b8042000c02540f58c6e2d04302820d0c05012e150800b84921e4a001c0f50016266c00181e7009626cc4cd81d50022044414a8753135e059a088c99b03aa00443d389af024d012e4cd862f11c22f6c3028603052a110c2a389ac8017038c07a80030bea00441df8bcf0222044c096813105a6074400587d30ffa015c20e845f08962afc283804b028602a44a7414387960f4405783b30c9a2a72025c9d305a60a0409887110ffa1f4c096811b009610dc4694111802204444d785df018e02a400f8266824f1de4486875c8223000c5e780f50bea004400581270f4e1f6c401871302960a4c08841278c5a2dac301844b0a860f8c1498b3881eb000c162828d09c218bc093812302620b4c4d9800b0426099c07a86851262054c0f18594824f000c0088127028626bc2ef846f02cf1cec486873c8287004400182c502ee049e071824f024e26bc2ef84cc824f0b145d584e10c5a052c16a82290f1a0f8c1048bd912d61eda005caa50c0a307c30140038006002c05387ab052a1d5a053c2a3052e1cfa005c0030016271c3ab400b80220a8c150873d058a23044bb890d0e76002c4d9874f05aa26bc596821b0ea611944c886250b3608ba005c01105460a8439e890d0e762a343a487010e8611f40058753135e08dc08d80a7018a068c0a18b230a5e19ac1018594814f0a8c150873d121a1cec0088753135e08dc54687490e86032446e80a70a5e2d340db8599086a10942f940a7823608dc57b803b8a5e1662005c2c512dd000e00580030f561c543f0880b0a6a0754008803b104a04c40538775135e044616a8a8d007a030e11188f5019602b40cd8199008a255406180f3091212341e4846906a60f041cf84c90da60afc32881b904b20522079c4290395030e334866b0dd6193c12c81ff09622b8c0f240a782da09cc48f82688077002c00187ab0a6a038c00883bf00761dd405389af0226015c20e8455088a24642838011135e04b408d823708fa1c543f0880b03aa11dc06180c5065a050c0d18b230d7a1b44335820302fa16541b18307035d030e4e9871510160f2c49583b10b8e16e42e183b311ba1fd41fa83ed06060c2441684db02fa05ec4f040a79066258c190813904960eb402b818105ad00ee005890d0a69000e005853500220a5c38387970f3a00ec3ae8003151a1e8c09889a3007a) (ReplayFast.packedGroup 6 0x3229cc3ef0a3e05b41d185350882003410c85568a6b0ee454d43a38746113424f451f9006145e0b6880b09770e041bd855287d7202c1bf83810bc612ea18cc30909d9027e251809f093d05b618c83eb02da201c2ae888c87d71ed418c83ef0a3d0c662ac87b482db05b40dec5d109fd05b60b6880f07d60cd4199832b00ee01d4038837f0f6a145c3fc83b900620f9c1428bf704ce2e1439483ef02460c620b6c16d04ce0fac3f4837d06f60c5c17687f907720f9c5fb416d8a6a05b440181570b9e29d42de84c90a46181c301841d037a15d20b6c38106f614e43b3816d0f0614cc2c9453987020dec58487b48977173c30943eb8f6a0e041bd83eb070e0e4c4018b090ecd0fae1f585390ff20fc430583090772219c2cf80c109760aaa2cfcafb07b211ec22743eb8f6a147c1f5880e8b3b139c43943eb87e20c241dc84bb10ce0fac19e8bf708220a6c1ed458f88ee18822c3c44f0c0905c62f881708627001c1894185858a061205bc449016d1606227890488fb11f431f457f88fa190a09fc47d027d118623e84608af711f432344a788fa192209ec47d027911ee23e847a8003129c00044a189420002252c4a50001128e2518000893f127c00044a989520002239c4730001111622280008887110c0004441888200021f7c3ef0001126e24d800087eb0fd40004499893200021d6c3ad0001127624e8000874f0e9c00044918922000223ac475000111de23b8000891f123c00043a387460002226c44d0001115622a800088a7114c00045798c6a0002228c451000104e609c800088af115c000449389260002227c44f000115d631d80008ad718bc000455d8c7200021fdc6330001003e1fd8000801b003c00686ca86970c241a5455994fe1ca218dc0450635155e027880e8aa714bc2c945398a2e1ed229ac0850f6913fe25684fe8a4f1ca43fc80030f69147e3fc851780061ca227fc37d0702135a27ccb63102d13d60e08080800300043dd405b8182313a000c00100b6000427f84f505461d3c27c817310c5143e0bd86bd12f9079625681e513d2135c3638203174d13e627a82090ec513d6000878905421eea266c41d0ed108461a982f504220e721e1c5bd099105560c7815484f309e426640018002208c3dd8085116a220427f433782c22722000c7bb00021e8c27a8337017e0a543a7400189ea209400087890baa0cdc27c897709e60b142238c0a866f0f0c000c001066e00c427a400183aa175441288270b9e000440982930f460cdc43180bf08ba21e443880b7183914361a186208a13076426744d3931a134a281c7d50a030b2c2e644f589ea204a27fc8130f7613d6001872e89e7071410484de89e311ac086848889db0fc41f640cf819e0ab414644eb845a1652268c5cf01090b2e26882ca85331344632414b89a20a62016c14b005913a6268858089cf172c01644e5932e00b2271c9b90059138626884f089bb244401644d3921e00b2266cb5300590f4e1e9802c897f2bf401644bb97ca00b225cc575005912de273802c8963262c016446f93e200b2231cb3f005910de51c802c885f276401643eb932600b21f3c93b005906460c8802c831f063c0164309861200b21e6c57b00590ebe2bf802c875712ec016418b831600b21d2c4d10a010e4e27a802c87131344281438789da00b21b7c4e900590d8e271802c8697139401643438af200b2196c4d1097d0c8625c802c861713442c3430189a213fa17fc4d106150bde21283f883431aac153408b833a022c0d042e3825e1232170c00300f905160a28572850f1894143828c847f10ac10ac52f169901ce216807282e328440b8859483eb111c1f140b7868202dc06d80291295064e2f384210bf904b629b89a08147008c05141198ade1bdc233846b07261b14217848d025e197201ac03501990236060826880e70464244402d8f7a04b404680c10df6168c3de808d0e6208543a880c10df600b440f876f02460a8c4168295053e1e943c5897700e60ab44d78828811b00b440f808d0aa620b20bcc2e9099d02360c987bc805b1ef4016882b08fa05e42e78001102a023441682a30ea202fc0c9c23f14e102360c9876f0f7a05e4305847d005a20ac2e78731000220540468751017e117411f878b04520a4c4d187a5055a18145d586071752191c5a089c0811b00b441581790b9e1ef423e860b00022054071829f052a1e2c3d281f504ce302c0608447011a1bea0c9c7bd02f211f4016882b0b9e000440a82731236064a0bcc82f0f7a05e440a82e100621d4414f81f50f150b860188751053e0a54133878b0f4a2fdc0e287d4805b00b40bc8814805b09d41308263005a0cc437d42838a46133a11fc1f504cd085605f812d825a20520fac17302d61bea0bcc7bd025b000c3984073889e16da037c0730f8604b43dc842b0e121ed43d7872112fe16fc2f285e700de2d32039c7c300e614f43bd40738f8604b43dc842b0e121ed43d780730e42245c2fb89d3042901ce3e1852f0f8614ac0bc853b00e505e609687b902c60bcc3908149816a23ba039c2e10c16075409687b90f86038c38487b50f5e1c8421589d3020a1304262809300e6052411f81a502f20e7c50f86cf147e19a40628a1282f3123408e82e282931a6434d86690d7e047414140738856024c4e9807302f207d40fb81a105c6)) (q (ReplayFast.packedGroup 6 0x9ae27a80bf04d513d61f884f5017e055c43e814a88770f7c21d828a89eb02fc05b83b916b213b625f89ba8287050c0b687868287050c3c8878f04ea246c39e82a30ef5050e2fa814302da1e1c440878e89cf030436e4197832e1652272c44707761e12254c44711a9050e3c7814316c91026190852082f3055c0bc41c187de0ee40e0420d858a2eaa0fcc7330006205a064c00f074e12a205ec71f0e32083405e406f80de1d02020c1f90e5900ee2448091090d00b60648741007601043ab840909ca1cf44cd86050c0e15d42a4854317760b6c15683bb0516140401644e58e82032401d80410eae152c3038409883a2e54227404185421cf402d86f9114a1c64054804108110e6645184e480771d043a983990476139c01d875689cf1d043a9823b0732021430580c90baa139c099857b120610744da860889cf0efc2c087410ea608ec3a989b50c0d03263a082e10e99022606380890191139637c81730119134641d88b509a2014c3bb44d18c6e20d44e8873916aa221c50043ed842607fc2fe85bd098e30dc17783ce86df2e745a18604859b14bc5a54287889e1802122c46b08ce277c298833281bb04e404040d381ba1e1c06982a10f7106d6255836e81a7034c3dc417187d61232069c81b01a603743c3829f0489019e0ab806681a71ee406980dd0f0e05c414987a082e3021440e881902e206d43a6417181c60b1414340d3859a1e8440b80dd0f0e14cc38787cf0f7213e41f6876b0b3216542ad8b8f103a173c03e82110542268c14f88cf02620e4430882b70e9a05c4069848887db09cc1f644bb8b2a081407c43ed984a0982108c53302c208b40d284cf0b322cec00c831504210b3606e8ac2838311dc1f640dd83821e84166881b01ba1d3414a87b8887f074c2644413852e1e82197c341069a1542166c1c10d061e82113c309082507063dc832f103a1c3c3e784d1059a206c0e0860501ba225c2008869083a110c3a68817055a04ac16a822714350cbe4a3832f103607042088604865f1ee4166c2a30507026c3a6422b8a5e0b320e0c81b0c062f0c2a389a881a7100c2f6832f1036107407184d10e1e08a403e81c102c21b7c21f822b0c2e034c4ed83230d72181c17a8282838308a4268870f02c2185c5d781a5056e070401f807c8923205c46286030c0a2f0c2a18490884f15ac25d4245884e1d3204dc20901361f42061c245018616ea25dc5810c0912c6221845305b5124622189a8887705345e34419879a16b220bc41708f5013e1dc8309009e13b21fdc3570a810cae41a8003152e18143018bc30a86196c225844315aa1d6218cc3b90631079617a86b9022d012653d804881130224195400d801a079208cc00d02310fae0068a1e81e700340794313801a0c4a1d0c00d074104160068104879f003442643c1801a2c721c0c00d0d610bc600682f0802b003400a437f801a2b921bec00d07810dee00685b0826b003409a40d1801a034219dc00d16150cd60068672866700344f9432b801a29da191c00d14410c5e00688848583003453341b3801a06ca142c00d067508be006865684330034353420b801a1b32103c00d0cb90706006866e837b00343354079801a01e209fc00d0cd1045e00686c681f7003432c40f9801a0b0204ec0850f8100960b6807f04321d7c05d86fd041205ac05483bf050a027401287c3062e0efc21d8008813b027414280bb0dfa05ac07c82090f2a06f4117832a81f303e414280bb0dfa05ac09c8081038207a410d880d10a6082c10383ab01f618a4248862281f71efc51987c4813b02ec37e816b077a0c8c07d80ed013a11cc20d409d81f20ef409f809d022e07a2195c7c30bd225fa191c75f01761bf40b583bf064600940378316804b0824012832a86470c8c3af432b8bea057a191c0bb0dfa1114104816b00120c5e4ff87c0840f03e409c80810382081a14dc4190b9906f607c81f1037a07ba142c52301761bf40b582850f7e0c5c14d81c7101a1b8a14dc52305350c5e05d86fd02d6222c1d582cb053720340f542858a46326c05d82850df90866486816c80ff05b405d83bf000601f4392873902d6082414d852304321cdc012807f11061ccc4ee807d0e721c6c0af82370226165416a855b055a2fb214dc00301761c9414282190e6d0a160b580250c0d086600180bb0e4a082452541bd813a13d20b6c71d00061dea03bc3a700eb0e1c18483f506450036006852680e309d4237400d801a05b440587b5079e203c15180310e9100360b6880b066a0ccc195807700ea01c400685cf101e00c414282a30f6900361be837b037a1fa400682e9062d06f600681bd0a2e200c27f83f10432139a0dec16d101606f425d880284330c242318413053506f600682e902da202c1bf838106fa0dec27f8b91062e203c3f48387068612c2006c16d101600341bf837b090e10742198749017e24da006c16d10160cd4199832b00ee01d403887b5001a203c01882a3050900360b6800d07d605b440383fb0431003600684e4809f0e1c1d3800f08e60c24231829b0645003600681bd08ee013c407442f82c210ba272c00d02da11dc10cc7b5079e203a027c16d009d06f62e78477101d00361f7800d111a201a006c1bd0a3e0fbc1d18219074e127c22084630019086628f83ef0746139440385390b9e203c10c8343146a) (ReplayFast.packedGroup 6 0x7f438c40bd80b61c9204ac3ed000a025439b807d052e0a8c38f80bd0e320824228805b0f610fb604a84ee87c70eec2e6409580fa02543998575050e150c2a482db07c60fbc27243e380fa113c04a87330aea0a1c2a1854905b60eec1f1800f07ce0cf204ac09500fa0efc1088b76812b01f400283850a8e113c64182db07760254393800f03a60f0204ac07d0776113c1868095151212a204ac07d077e02521f1c07d077e12b41f187330ac623c4002809507810f8e256807d077e15d414385230a86152426382db05d2025425443e182c2227a1e9c8a300090f0622783851906148c2a382db098e0ba425443b785461c820d7c261035e098a1c2c44f0c0d09762e8891c84ab158c1ca83910086095430985bd0bd6135c10c8aba84ab158c1ca839b072211ac19a84b313be097412a42e787560b9a1a4c4fd10dd002e005871a867f0cfc1a4846086f714dc2ca433988422efc0c94315889e2c3423b856b10ce0c3e18f849e85d72ebc01d81bc843f12d40bd8b46816b02d4056837c83bb0bb448b80a10791076e056843506f905fe0b68594828f10ac4e9819307d901d61d384cf11a20ba403a4133921a0012046c1951132023207ac4ad05da0bbc068408d87c2023437c409587de1cb2017c29f005e087c04a816102fa067204ac5d103ba0ba4176802f043e12b41f182d502620a8438d87370e5a1c6422e8384805f077417582ed05b212b42e88039005e135c26c830f062211fc04a868909b612340a382a1087a1b7c117852d11a205740bf40958ba20774256802f09ae0c4423f830f05d60bb416c8039012a1a2c34780f50416051c08f813301f5051e0ed848c81eb14b44688157114210ea04ac5d1095a00e40ee82d905da0bac01784d7061e0254188847f09b203d42e48147076e001c0bf40958d46025410c85e50bd610f42468487023e0dec44e41478816101424340f5828e05fa04ac40d080e121a021c467137d00be0ee82eb05b212b42e8803918ea00bc0b08137045206744ca84d500860c541e9848b023e03d41e08316805f31d42e884ad0072025419c802f023e04cc07a8467078317b41678616805f077463a802f03b20b52017c5d107820ce4256803908061a2c23880f50c22183c244848b080a0c3c2e489e9028e00ba238c5d1095a11a426184890916101c202830f0b92051c4f444038de20c8c2b843c1972a0e5c0edc4030915025663a85d103ba0b6417582a105da12b401c81d9012a086411786ef09b61b7c2b882d5087a0f0204ac1dd05da174417582a103b212b401c852d0ad223440ae81db09961a2437084db05aa130c0de84710129130e08784c30915136e08f81330379132e2b480390d4610f45ca84db023e0dec26544db89120b5408782071139132e07d86e90d1611c424384c3861e00ba04ac397166602520ecc1d903ae23421e0cb950781077625684cb03ba131a224c41f079110ee38d872d0e3202fc1a243b587920ed41d983ce87c7081464b43d3895a00e44f484d70406277c2b880f50dde11a410c42338466233212bc39104ad0e1605f83dd170e218a198c43312450bee17d80c107b50b8e1dc83ef07b108ee0ce801702ae19841338219015228fa041c083047604cc1cd8811008d068e232826a80f704cc03d4017802e068a168c2f5003a0064066426b875e18a20c2c3dd0fba0e14133416d898e130c2568572829f17942f381168143170c1da80a10209052e1f8826a828713c42da856d066904661f78b0c805f135c26d820302fd00163bd802f0f220464002875a8233050c3c0871d005e1e443bd816d02221e1c08c804505461cf4431815713b60b44065411985461cf408c8862805f05b43c383b90e3a05b43c385cd0ef6050c3c0802f029602a405f8bf70e7a053c09188e712021d6a0a5c14b029e099a0a5c2cb0ef605b43c384e1065a0d34303845d0e7a0a5426f8778805f0f9c0178bf707a60f741748c3e828705b43c3843b06621dec0b687870296112421d825f02ae0b8c3ad871d030a1e4c0fa813102860f8c5e388d887c717d41f188710c0e1cf420e84591376141c3be8423091a0afc1dc843e83eb113c007897a828705642c4877b028617542bd89a30c0a21e43018bc3055a111c4cd8ba9137506163ad80310e7a048c0fa89af13320ab43ea828d128a06120fac1f50f1910ee3bd816d0f0e052c224843b07e2139c07183b9067a111c14a877901be09b414644ed97ee099a21dc77b02da1e1c38e84e702461124171875b077213b43c684f5031d07d63168b6b03ea180a0c7c18f075610ea27ac3b9052a1de42e682cb04da0a2a276c9af13320ab41f385cd05960a2a273c8630e79116e2b6817d056a2df4207861888931e1c38e891b0e7a048c48f826288770e1c1a5400584e60012171c2731132139c20a414b8ef61e440a582a30e79052e0b68787006202fc431815702220464156843b017e0ee41f882e307b60ba40a5443b88a2003c21d402f805e116422384ec805f0f9c01786dc85c70fc41ec844904d70c2423d8866823309ac27a8781017e02dc0ab81430efa1c141dc83ef0e3a00c43c985cf05c612fc4dd87dd08b60f7430382e90f22133c5e585e3127a185429581190d0e007a171c1430b9e1df4382889f11a20ba417583dd083a11743c885e3127a185429584f108ce15b418b89f505c5)))) (q (q (q (ReplayFast.packedGroup 6 0xd1c0d1848884ab00943a6836b0e820834012874d04c6098406082ab05ce053444a423982ae2f2a0fbca5f0a7a2c12036c62d0a1a2dac3018bc3082201b20ccc2a70d5a082a0bec4ad186e1f2c53781ff04b205ec0ad83b311de0d744eb83130217150414286ec808717442b18b5b04aa010c0be8597117e08e40cc85250a620cec08583168297052c012874c829709d443f81f70eae1754315814a804b00943a041f7802a0a843a0414b8eb202143a04147838a1be203fc397043a276c0fb807e818f031c16e81310f89031e0a380c7015207c42018266828f0edc0a3853d10760b742c4891f0fee014c3bb832b103a05841dc83f115f60f6c0a5846985d2227a0a3c58900a61ddc16e814710760cac40e826f02c20edc23483bb087d11a63fb8589065620740a582dc876f014c5758776828f014c3bb81610fca1c5c15283c3028e1d642fe881d099e02fc26642dd85ba0edc41d85750b0d0ede3e283b705ba114405f82e285bb207400187c480bb09d42c4818d05ba01742ea808503a225743fb84d110fd0b76150801480bb175416e87a90b12063402e8a54887b000c003405d8b120634318800700ba000c069405d80ba18c443f83b907e613943c2826d08b225a416d443b8e6e000c40d440d8e4e000c3f64405897a071c290434587720f9c21f8bf702ae0d1211ec2ed020900565648015080a08f40698003007500960018718802b17d4202823d01a6000c56d8025002908f613a84050baa08f40e88ac8847b18ac564823d080a000c2fc881a802b005439b40f585e603d20a4c2f30291102e0f588a6880f0f041ee440584ea0f4c15580c102de09a2201c16f05550fde1dd83d503a90fb60b7826687cb016c17582e4878307c41e08266878b07ac1a343c182de0b921dbc2a30eb10ec614e80250e81094e14b8252873305ac5e3436d86da0dc41eb40058782001204dc09b00090be617c800486e71a04002436f990600121b5c39900090d7e1b7800480b7016c00242eb89e60012120c24100090b4e25c800483ab0f94002411183aa044201ec03d00090aee24a800485072e7c002410183aa0402128c5ab000909365ec800484972f34002424395f2001211fc977000906ae0ea81aa82b307540ac423b8f8e001210dc373000908360ea899a8413203400241fb92d600120fcc8c1000907c6452800480c30184002405f80be00120f7c24b000907b612180048393072400241c7838e00120f5c547000907a60ea855480cb019400241c5838a00120bac1d502e907860f7800483bf07b400241cf8a9e00120e6c1eb0009070e0f88004836b151400241b18a9a00120b9c54b000905ae0b5800482df05cc002411f8856257c5d940e5807e2b0206ac8a90009030e0fc87be817b070c00240a583d2001201dc0070e6d00761d984670bda173c309856714fa13c41758a3f089200ec24480fb0cf6007407280a50ca21f2c06a40b98bd61a4a05bc283000902562b588c50ac6207203fc0790a15018e10386d680b301043904007800e1c82026c60b0295008e29989a0800f001c14a8031000e04ac56f871b009a1ccc11b80410e721bfc391871f058a1f5414f800512d625dc41e8083008e0e54011872d10ea11944c8855b0b2a14944d7810f0476080407c4023800a13b40fd81e10c0d001e56f871b009a1ccc11b80410e7200c438c8007055a02dc38f87d5051a016400282510046321c12689310b2a25242ad872707d2286418481b4804700c428c81cf0a3a07343038725057618a4040841d01e203dc133846500460f14243405997b20fda026c0410e7218b405e8719053e00ce44b80048063013401987390c06181401885150b1d01362b587390067025439040318886114c5f74015876e1c62003c71900821ce405b871f00b2001c05e82670e6600540028bd9041a0b144b58bee802b055c020873904620b5408f8b750e361f540d2853311e206c40ef84cf0d0e0d7c00a40078e32010439c800700621cb2003c7370e3202dc38f80590dfe1c8c1df842b18e20a8400282090426006c00382d50226047c019831703e61c940b9806501fe041c06d846101020dc41b587c880671c7c38c82090802064c297873301861c92003c42b0e3202dc38f86ff0542001400d820918e2086c169848d0912001c1d98449032611a417685230a5e0e7c367813f04461c6c0b78724800f010438c80b70e3e0164150800505a610ac00d8c71000e1ce200dc2ef129a2902003c42b0912119424682130e32082439180630102001c475823f07d5001e38c80610e46082c33b842b0dfe006c05c80070e4a0ed40b982e905da00cc0268726803710ac00d801d180a2f2c1f54059817e1cb403f84ef017e1cb40548a3f00fe0aec02087390dfe1c8c05e873304620b5408f8059126221741f383b1079612142cc405980b2321a05ecb6b0c5a2d9c64340b78e3202dc39680bd052601fa05ec719052600144528af0816f1c6402080310e7101061f68737012a01f41df80850baa182c05e81d505260a7c38f8719008221e405f80b710e215ec0f1c5430a920b6a05ec3ed0e6e025404285d500fa182c00280bd0e3e0a5438c845d179a078c2bd860483c7152c0f140bd800a0fb439b8095010a175403e860b017a13cc22386050c0e152c2bd40bd80fa02f400243ed80fa07f615082a3000a) (ReplayFast.packedGroup 6 0x14c069856b0f421c3c0e588cf026208dc4d185990b2a252415882af072204fc10386b50dee0b440b64095816e104a03ec2c500a500d603e82a1006901f601a85f5010a175430580d30c8216242bf809b082500d601a8063849e1daa01ac81b02be1e84069823500c6124410880350b32165c291855b012a181c25881c9081100d640d80630922084401a816f02d60aaa01ac81b02be1e8403e823500c6124410880cf04ce02a41b9800502460b5458782b70069033e298859906aa0d64644815704ce02a41b9800502460b5406780ea80c708d40af87a11036034c30580850baa01f438781310af6268c2c482ad056a0adc146828b04aa018c1a8835306ae3224263816109560a6c11d425581a6123420e860715de148c0b9859b04de10ba031c25502ae099c0548b55156a018a12ac9db034a00fc03142359036034c03e870f046e08a41118235018623140b981310c0e1074601848d027e1b3c2888c890705057e0208085052609ec0af81cb82661daa0afc1950f420acc30585d501a60a5400282550b1208dc2bd81cb0b0a057a12ac7a1052a0014149881b056617bc2e780d30e1e030c46281730262185451b8c7b151a268c111813f040e06f43758151091a1bdc40d80c302e61f3c303824d08960b6c283821907f615bc1a988fc816f0a8c05b409b8186026c002819b0546206a129c57900a5032e1f8838706320c24232848b01960e2c194401d883e0072125c3c107b108e61848324820f041c002406380c60e7a118c47309410836225800483eb082420c808083a311440e841d580f20b8a0e8c2a30009072e22b8451038310ec3e141a388ee014a04ec05d0b1202745e0419f80ba16cc2d783890799066e2ba819b088618120cdc57503360b6c2588bfa833715d45b3417f895e14b426441678ebe000c3b541638886114c4e74159845205643df41558f8201be037875e8297101c0a3c26705d208e205fc0bf0009007e3ba871b003e1d7c00182a30ed6218c002401f803e0516150875e801717540a2800b0ebd05162ea8053010a1d7a09ac1c100a5047e302844301b30a2430140c786922b1a03cc4510009014e3e280790fee014c3bb8739018e000c41a881d1402055c13380a7815202fc473812300090286215811f0792058c05040798f8a072c02987770e72031c41a802500f220ec1518093800a092c048c05b055501e603c8739018e17541af857b001e113c303836f0a4607ac32d83bb09520cf4046c2e911fa0f9a03cc8390f8a074403c8005017e2b6a03cc7c510720a7c00a402f833e2cec1ce4025845a14cc0b088d10b2a004e299816102ee1a1c09b81ff028a060a002c741004a00141508757005e160400986070a46093c137873a805f1c040a58755004a1d04009800500f21d6438c802f0e761d34139808c805f04c401784ad02c2286411483e11346039429f82d10d720c8a03cc0050e820a843ab80790a4614cc3a9862d0c0501e6012874d0e8200140a5875500f2004c0178747095a131c17483f1004a1d341dc83db015223d438c4079800a004c3a080250e9a0a843ab81c107de0c5417f406d8992131c0b2815d0c950016012874d000a1cfc02d836b04da051c1454005800a094c3ab404787760f92002c04700da05cc002406d808e00942c08606808f00943a680470eae01b45fb83f702ce01e4444837880f31d04012874d00da1c640548131019a2fdc023875700261d0c38081d50c0e1004291817311a21d4c0cd89af064e2172036c3c10e82011c38c81310eae00943a680130e861c040b3826702ae234444f852306ba0ba41ee841d06f21224049850708ca180c03687590c5a17343a9851b16f226ba036c45b13bd011e38c80470e82029c00987430e0201b41e082671836140c0ab873b0eb223442f18b7d0a5614ec2fd82190126300c0de406d940e1d02023c741014e00943a68013080210841f287190262122423385030eb100160128047084e00943a6814b002612b42bd83ef0009011e0128603078a1812009c047002500b60b986068027004c012874d00b61be2009c7410026095401682a10ead00b6139873b045200943a68bf704ce055c01682ad00d900b6012874d17ee099c0ab802c80db0b5438c80250e9a2fdc4ed813103ea1d1a016c2730e760834146806d045200943a68bf70e32276c3a381f5082e0c62009c255004a1d343a08753005a011c5fb826704e61cec0ba823102ae0674012801311e214cc011821118ea1a1c0ff8257099d011e1d5802510e61d32016c255005a09cc39d402d8ea60954012874d005a016c03c805b04be2fdc17381c502a900b63a0823702961d54012874d0e021cfc1298757008e0ab4016407983e21be2023c73f0e82094c3ab823702961d54012874d0e02011c016c2d5022605fc0168599071602440d185cf0bde185c0868465090601e409a85810d1a1284294800f01b105fe39f82530e8208dc0a58755004a1d340bf82458b9e29b2016c5250e8208dc0a5875505aa1cfc3a187010346173c2f786150c2e04342c582590e8e00b41228135133e0c6a12cc14b0eaa173c30b8465004a0c643a641a38e8208dc39f8253004a1d340bfc34f13461c62023c757046e00943a6870105660abc15882cf0eb20d3c38c8281008e0e541c8839b00f206f437a86a105ea05fc2918607083a)) (q (ReplayFast.packedGroup 6 0x48e2b1837a8203095413840df80fa0634145810104e1028e0408209033d013e12b804e8067087c0194091824a1222046c23504d9017e1f882fa80ab017c1b883670146070a027c0bd0515010e1f780c6805b247c49740298086023406f8091002202fc16380850baa00b4303818504ce148c1dd804702ae2e1c0f180550a0a0b54089810706ea00a416d82e50a2a234421b402d802200b405f82c7077e066c2c381230782099c5c38293009e1d72091c3dd07b2039c24d8106805b00b400882c7010a175414980418c0e05cc15d8604805b004405f82c7008204c416a83b907ba0ba401680a783ae1422016c08500220b1c2ea85db005a0aea048c0df011a010c04880a7024e048c02c812b15d5048e0cd804102460a544d787a6814f0a7c0534127852a1e6a053c295024d02460468043002202142ea829f00b602dc17e8091014e0aec2278118814f02dc3018aed03d60b6a048c0430022037c048829f016e02142e78589033605cc0958607083a111c17582db17ee141c16982671836055c3b088d1091a31ec15f4091853e023402180df002202440f882eb0082111c0918607135e05cc05387f08123024400840df811a010c1138263055a004413c80df17ee0a7c11f40df84c60ab413c828b051a0044133814d178e236406f427984c60acc3cd82790eb9029e053804084f301040918aea84c7004405f82c70c0e0ee40c24243817e1052118c2c7017e24ba113c01102d304cc139829f04f104fe0b48266811b010c09f8011070a148c227800f044e0a7c1258bf707ee02341eb4227817e099c0bc83de827f004409f804d87e21674113804c827f0044020813107e20ee404bc91f0665013e10887a680870cec3fa82630eea004439b8043001e04fc41983a70772013c25682e7052a0a7c3d585cd03f20b2c040820904860a4404b833317ee236c11882ea8667099c1ed815708d10b9e05f8332827f003c1df8211046e0adc091829505aa1eac156813e856f02fc03c824a827f016c11f874480870d0c04287f50fc21c541f883b905f604fc02182e70b9904fe09887f50e2a20cc06584ad150a0adc15a80850b9e04fc01c86cf0c220ffa1a1c1310fea268c4d788330772144448f83f1019611a41ed433b8022098c3ba8737014e098c3ba8737008a11fc19bca5104cd0cd6073810684c7065400888ff04c622645fb433380f224ba195c0bf11fe098a194c41d048d0c8e02c800306450c9614e87948647091c3e1431b85da058447741d5817e075218ac7bf03361f0a0bbc2ed0a5e1ebc38481ad098e170c1c0872082070184081407580ba1f043d7870902c204343df819b0f8614f447d80750f6504360b085cf01ca245c29989c9045a05dc01183c303fe32241ce88770da604345658650858b173c51b8533045a29b400e8332841b181c10682c5139e0964202830b07da1bf2184c41d05a2124c24780b307960c2463943138616018408341f5827207d2170c07d051501c61a6807085bb09d437e42af83ca131a13ac1c505d6036c148405d802a01743e182e102be09d41528279817e098a0c6c07d00a5031e1dc836d0a6901c606f828280bb0abc170815f00ba0c4c2ae8071061a06341f980c705b90636189855d00e206341ca80150a660b840af805d07e609e43af81590b310bfe25f88a680e31ecc038818d05c2057c1fe8015159a0bfa189c2e11102057a157c2e102be274444042778c0a102c30140c785c2057c13b8acd018e0abc1a084470a690bd616282f48397068c13640d183960342170c2e1002a063456d827513fe06e42b0875f08de0cdc3d9430b81761bf2170c18d002a0b8417fc3e90ebd0b8613a891305c10bd610689ce85c31ecc0c680150a6624a216ec3a514110366302820d01b104f60da82f88277250444d40e381c604ea07fc0e3027901ae071806a81bf038c06f400581fe0012081c103000904e609c800485a3115c00242cf88aa0012164c44500090186030800481fb03f4002406580ca001205dc0bb000903b60768004858f117400242c588be001206dc0db000903c6078800481ef03dc00240ef81de001215dc60b0af50ac6305847c855f182c23d429b8c160c2a140c60b0b05014e314805284db1884029426b8c4a014a130c62700a509661d7805284af0b1c02942558592014a126c57d00a508ee2bb8052846b0d0c029421f8c5a014a107c62b00a503462e180d0840f04241da40899446022201cc0390669006e21a801a83f7174426c41e585b207920e5c5d3043d05b61d9844880930064024402180ba0082008c2e10021057e00887b881bb037400240eb88ea014a04ac09500a502de22c836e813715ac02940838bde173c34382b90c29018e21e8010806b11e4029401180c6030c041803500a61cb404d801080c7018c0418533006a23c40b0801391a2004a041c0830e59025616281fa8107020c00a8818810700d402980951036020c04dc62d01a5020e40d803500a6020c2b580d28107206c061809b016e0ab414581c9010600141268c9281070ab401a8053051a020c13d870f049e1dac11b80cf041e03e2067c10f01d20c9a05bc131135e072a04dc81b0136148c01a805301a615ac09887a10e1e181c20e890300f6122424684650b22162c16a8295055a0ac41578005040e112c36082bb060a0974135409b806a) (ReplayFast.packedGroup 6 0x54010800302be00cc03d829501c61e9a010c0330f7d00560308001002a00140108003026226bc11b838f02be02dc01a80cf052a00e43038523119e12ea01cc2ad083a111c048812905b6119407c8053040a080412c84ad03f500d600280610042000c03d815e804301840008005004201ec0928039083a181c2918289006a012c25688d1098e055c1748267095202a41f8818680970c6401ecaeb0f6500e61dc81250122240c23287b306320fc404b402180c200040af8ad5000a0004030801502be16242ea80d900420c0402582f50bfe00f4283803902ae099c18580fd038e078201cc11d025e174425687af0e120a6407988d105de00e42c68565034a0c5c0628a3e8097075c30385230512234401a83bd02ae106c0768266807b323c38487af122e107417a8903091a274c24485070f660e6c01e815b0a22081c26283a0807b0e2c14c88d105d2162c2c8825d034a0c0c5c04021841a148c14483bd07ce10fc18586a4802b018400281990006057c00a805f007a0084418403d80be220200ac0610332001400a829f033208dc0b089db0006057c1638605041e08c43f9401583320184001815f000a005403d8b970b9a02040498607007a138401a80c90096106a049c0150f3e12f45fb82508103066400a800302be02043038523007a0eec1f38bf7080e05e41334081802a1e7c25f83d5078101ee16380a280c3001c002405f841e087c4184005803e01843e18005053e001403087c3024e0702002c061000a1f0c00081c1017e01ec114816109ee099c4d189db055a1fd4145814d02ea0ee402f407b838202fc19b406180c20a8c00280610006057c150809280c3001400087af00ba0554152829d10be1e54232801702be011c0c6807d012a173411f826b065a08d4253401788660494246821301662424018801b05ee04841f540058e6e1c840fe871b0e42001400081c10226057c21582a1002e030c0848297091a12241c5846501fe1bfc38f812b04ea028403e818d012a0a3403082e904d6166c07880db06ee2f8a002c71b0e42057c00081c1002e0a8414b80c30e3e0a8c095827503de12040024017846e10ac34e852f00360e3c084821312fe064c03d8595029e0864331801704060c5c26d8489021e26ba018c43901390006018809902d20002018c09902be000c018809902be020400182a100f1020604c815f000600040d180790136009c129808704e603ac51e8081081a0eb406b841d08720374252409b8132057c00180010b12021c13980eb0482020404f80dd00c2306c0e180a501760cbc28c872517de09d416780e10205026608080df0132026c0c0413584e606ba04cc0df0202000415287c30336068c0e5826b042e020413981350c02145427481e903160da42528c270132214c0d341358202037c15287c30396110c24b40df83e2040400082730222068c06f411985da14f40d688fb176a28c4263816503b50406099800081d7062408040d785da035a05ac43905da1c8405983d0813b02cc10a404f8a5e0b3405a84c68003000438d8167009e0004075875e802707ac52b40018026000414f81190002027400981350136049a09ac119000202740098587024f038c14a87aa82330004075c2a30025038e03e805b047e0aaa063c38706c50276000815f00060274009409f8006027615180788003004c00087c3013602740af8287089e068c09a83ef02320c3c063409d83361efc04d811f0a66058447d826f0f66068c0e583f504b2058c04f400180261c84000815f01c6094c3df852f013a10740d182e3023202a417488dd0f6623f418c40e380261c84000815f024e068c1f783a301d60b6c220809f8946027c071412780261c84000815f0f7e027420e81a3026a0fbc08c849f013e0c7c1b2409d80261c84000815f0456046c04e80c1053a1bf43ca80c9838a0b82000c439016608543df825303461ebc38481dd0f660fd410a87bf0f5e1c240ee87b3074e2cdc000409d8d4a08aa009c0130e3607540b3404f833e1dd2009c013009e0a8403c800303aa057a009c01303e21f0a009c04f0026075429e815f04de08d404e87b3070e0fd40d184e2813b14f40b088fa802705643df816106f614f4009407980621cda027c04f013a057c03c80a3817e101c1cc8266813b0efc001803103820a5c38f812b00c204e404e8275020e02ec155409d80060efc01881c1052e1c7c16482cf012a0b6a027c1f1013a1f0c0278253027a057c03c80bf0496032409383c1014504f6129813d027202041268184827b04f41df81d6830b068c12a8260827b094c16482cf05b603ae11d81ca819301e412980c9074e003c09c849f010203ac126813d05f206c44e7404f813a1efc027815f00f2052e05f814a809f14bc39087af0e120efc02a841d030a055c0eb81390102013c3ca83b104cd075e0048275062604aa0c2c52f00aa109420e81ff0036245c1df8a4304160f3c35682a704f600240898aca813b07c40eb81e302be027403c80bf0496049c1e0800f0147126409c8185014507c604d82d10c09078e0eb815f00f202fc00a8267080e2f540bc41d78332000c00a8734833f026c2c3419980ba1f02095c04f0101015658f85fd04260bbc2f385e9033100160308107000a036c230821b00aa071419f4127817e0adc03c8407001e0cd2044ca8f0111))) (q (q (ReplayFast.packedGroup 6 0x1dc14d85ac8033003c0af8439000202cc00887090f5e173c0188247018614ac29d891703ba274c1fc83d10f660df410c83cf05d21af41d48076801f0fbc01083ef005a000c0078441089a074414e89cf00e21e52007c02d054600b400787bf003a000c125802304be006402d8047004e07141eb82e907ce12b4263852301aa07840f7806a801f0fbc007402180060ada007c02d0a5e0004194800f005a14bc001802100b6011c01283e704c900b61f7800100521f0c001844f062a003c12580c10dfa0fdc30383e70a460092013c34105d50096000856311a2065c5ad402380b60f4c132400f80060004007824f0ebe00a42978247054610740a54021856e007615183248033016c1324013820e019437e400f8032003c009824f00061d7c15182b68033093c00980510ebe074400183ef07722c34021833d01ce05ac10481c2802b0004008824f0ebd003600881988007000c00a801d077e084400e83bf000200842e780150006009400681f702c20d6c5e581370a6607fc5b883e9045a27f419c81e50432006434487e2803b00540b0800d0006000401085890a660074013872d11f6008a013c0030a660084000801516e208b40b08211004e0672011c001000616242998021001a007400a8025025a07dc0b0835b03fe2dc41f4822d0e5a109416086890da2060c017401d8bc617d42ea897f0562034a00ac001001a000c299801d002a008c123841d054a02fc0a3803480470034001800102be00440bb4015803a0054000800d000614cc01182a10f66091c007841d054a02fc09f897a80470004001858900221ecc0118001001a000c0ec8122802b000400685e3000614cc4bf815f002a25241528247017e107401a82e9014d00760a2800c802b003400185330002178c4bf815f05420a943d980bf048e1074497400d8006003400a8161154627f403c4015800200a43af801d002900960018025000100760008003001a00a43af853317d623ea006c00300020084299800d003a05841168079042206745b88027806e043200ec00100521ecc00080290ebe000c2c4801d004713740c58393069612dc1908217050100760008029000614cc01c88d0801b0034001800107d200a43d787090f66008c026815e801b0004014875f04e600340d7815e801b000c010800100521c243d7801d001a09cc00080290f661ebc00180210b9e162426982ad0172045c35b8305160e0e4c0c584b7184e085c0d540258ace0882011c003045a058400080210a66007400682c503fe04dc267828509d608cc01182f30d2e159c50889df037e01cc36140218002001604281988007000c01080268007009c00182a502be00140ea4003805a009401380030e1204643d9402d804e0a94002802d05ce057a016c005004e17d40008025077e000c03a8167005a09cc0c5813b022100b601283bf00020014001807502ce009c29e806711a1009e0028013800200a418a4005800a004c010c2a10f7d004e002800100521efa002c005054a0084002803b024a000401480130f5e1c2408d875f0162108c013803d024a032c0af4027826e09bc44f853f022e079410e88e902f62c82010c013000200a400ac13502bd004e00083bf00221ebc0028025002600843af401380020efc008802c800b005400985f5000a17540af82430542055200ac0010026178c0f34013800200a43e180390026057c05f82c7004e00541f189530c0d004e00080290f8600ec01c8709002600cc20a875f01e61ecc00a888b08c6254c17a8606802b12ac1908015099100ce054830b0b461d7c18d818f0f65004e01c87090f5e001400085cf095a2344291853f0a5a05244fd8033082a1d7c0728607083a274c009403391a214fc054830b147e0504019403982ae240408d40338e121ebc0bf814911a20f3c291815113a5009e4988032804b01640004013828617b41f583cf090e05ec207400d885214fc0094005800202141544001800200140068025009601243d9802700721c84479815f0a660d1201cc7b3072a14cc0ec8598804f012c006802500921ecc00082a50f86001439088f302be009c10f80388093012c012800d000a000402981810092017c0af83b907e20bfc2ce405f95aa1c82024c30d0f5e1c240ca8721095a14cc09288d102ba131c41e823300be01b4024815280bf03d45074053800a009c13980050096309c0d4404b804a0a7c006403580d20f72019c6a511a100960128005005b09cc20a8901113206e2012c025000a05a40314025801a00140ca802505420cac21d4025800a0034088827300fa1b24613830b04d1005617a893080270bbc518400d82660012005c13f0df900160008005002a01840b3800b001a014410f8024801b1d7c0b3829f0a660b1c05f899d072a24bc3b2400b802a1d7c000806102ce0014098803300f602dc028883d0016181c2238a57012a0a543ae400b8ebe002c3b9803300a2059c09880030ec2148c00988cf08020eec21f81d30b9a055c263826701522fdc06681410756012418885d1001900965768603178630e2009c1cf00250056002800100c200540b08025006a000c0988229053e057c163860513b6087c01687f08073180c5768952806b2a5c3df86030c0a148c4a9826f08220232010c161016623bc177842d121204940908a3f02fe05c200ac061000a) (ReplayFast.packedGroup 5 0x6601782dc802f001c000800d001216242ea8013077e004400187c305762b5406c400d80020efc0064007800e1cdc009c001077e004402e8013032a17d400083bf002200240aa87af002e0162009c3bf0029003e004800101d22d14233898707d50026000800f00220664007815f0002003c00880190006002401080250036091c20e82750025006e0008023001e00443d78021004a0064004827b0036030c001852304ea004c16782c905b60a0c37e80f7041205bc0e140138616004a012c00f0002004400c80230f5e002413d80210036030c0018139004a06c40da82db01b62022012c0030032037400780010022008c3d7800904f6008400d80c303da02f40ef80ef05860a3a00dc0010036178c297824703fe109401640218032000c0048001001e00443e182d104ea07e418580268013000402c8023001e173c48b80110e121ebc00c87950bde009400d802b018600c4004841d059e0b242fe821313a6077416d81050f661304262808308c6008401a8955079e19442e4827d0b8211b404780fa8063000400780110056030c012802300b2173c3ca80030f5e1c241d88019003617bc48b811301ba07cc01887b30066091c0ff8037007212b4263825b078e194454880cd007e03ea01cc191079a031a01bc4ab0d4a1322019c001001e004401187af0e1201642e78917004a006c08980310f66006406e81f30056030c3ca85ef0006148c2958033095a096c08284c5006a0f3c32883b30b9209f42e0846d141603ea01ac0010bde173c0bd87cb14de022c1d98a91036500ce1d3838703e900c611e80ad11cd00ae000800f00221ebc02c87950e12009400d8019000609142978055084a013c1e3802a804b00040078011004601640ca801900060c543e182d100ae047c089849b093a00bc2d480310a462da40128aeb04721eca018c01905a2181a017c16f0176099a016c0030342000c0008695045e12bc2af8513036e06ea015c5cf05e20222011c001001e004400c80030ebe09cc011402781ba004a011c08704d22264185402185ee0f3c10c850e8033003c00080110006006400ec1330ebd00660008059001e057c0088019062a000c3e1811f0166245c00e841d07960f4405782490e121ebc18680d1061100760008059001e057c0088019062a02cc09089170f861c243d785cf0006007413d86070a460a240ff8b4b08020bbc01080b30b9e04541938acb01720f3a010c7090f5e284415e8595044a0dfa00ec00100b2057c0598b3700ad00660018001001e004402c80190ebe021c0af84390bea0c8c14e85230a5e1e540288893016a070c0e687b3005602f40e483a709f6)) (q (ReplayFast.packedGroup 4 0x1d7c21180b10f7e004457584ad00061f0c3df81730012002c0928013002a003c21884c706a6123200ac0070006042c15740138a0e229c30340118006000400481330ebe0164005812515d600240058125002100360008059000600740008009001610cc198824704260d5c006400f8012002c09280010846000c08582bf06c21232006c0090002002c2e78433001a178c001812515b202c42468a81084613c405583cf02b601fc007400b8002001400582df05b2001c0af80bf04fd002e003815f0012000c00085d500160b1c020401181961eca005c00b00260004003815f000602fc1e0826702ae0b5a005c0130002002c008800b000e057c0b4801e80230164000800902622a042fd848908ce004415a82231345002e009852f0a46001c0af8009000601bc44980bf010e002c03281c28027000401487c2802300042e780090bc617f429d84f104262a1418b400d92ce0002003c0090002001c56a8058800f000c00683bf002e004c00080110e121ebc2e78009002a001c48b80190f2a17bc51b801b095a05f412d864f150a06f415c8b7a8037000400685cf00120efc00a801100061ebc00380190f2a28dc2f7801b0f660bb4022816d13122e4c18e8307133e0e3435b82b9022e186c30a401b80020efc0088003002e00bc061818f0df9) (ReplayFast.packedGroup 1 0x400280070f5e000a003c00100160a8c0144003800e057c2ea80090006000400687c3001e162415d8276801f0024000805900160494001800d0266))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h50 h52 h58 h64 h75 h90 h91 h96 h107 h122 h125 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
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
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4123,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u7 Z1146 7),Z2276,(R (R Z3205 u122 122) u125 125)⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R u30 Z1450 30),Z2439,Z3449⟩,⟨(R Z701 u94 94),(R Z1763 u114 114),(R Z2696 u114 114),Z3897⟩,⟨(R Z942 u27 27),(R u37 (R u7 Z1974 7) 37),Z2855,Z4005⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4149,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1186,Z2332,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z370 71),(R u30 Z1515 30),Z2483,Z3559⟩,⟨Z769,Z1864,(R Z2748 u125 125),(R (R Z3945 u76 76) u96 96)⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2049,Z2896,Z4056⟩⟩,⟨⟨Z159,Z1209,Z2356,(R Z3312 u96 96)⟩,⟨(R u90 Z486 90),(R Z1579 u27 27),(R u50 Z2547 50),Z3651⟩,⟨Z811,(R u101 Z1891 101),Z2777,(R Z3965 u96 96)⟩,⟨Z1050,Z2122,(R u57 Z2925 57),(R Z4076 u96 96)⟩⟩,⟨⟨Z287,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2376,Z3352⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u101 (R u65 Z1692 65) 101),(R Z2641 u123 123),Z3752⟩,⟨(R u50 Z877 50),(R u37 Z1913 37),Z2810,Z3985⟩,⟨Z1109,(R u107 (R u75 Z2200 75) 107),(R (R Z3102 u122 122) u123 123),Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4127,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1163 71),(R u37 Z2285 37),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u7 Z339 7),Z1487,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3500⟩,⟨(R u7 Z707 7),(R u107 Z1799 107),(R u37 Z2703 37),(R Z3909 u96 96)⟩,⟨(R u91 Z948 91),(R u101 (R u71 Z2000 71) 101),Z2859,Z4010⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4158,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1193,Z2340,(R (R Z3263 u123 123) u125 125)⟩,⟨Z440,(R u30 (R Z1525 u26 26) 30),Z2487,Z3601⟩,⟨Z773,Z1869,Z2757,(R Z3949 u76 76)⟩,⟨Z1018,Z2055,Z2906,Z4062⟩⟩,⟨⟨Z164,Z1221,Z2362,(R Z3316 u96 96)⟩,⟨(R (R (R (R Z570 u11 11) u28 28) u44 44) u140 140),(R u91 Z1597 91),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3666⟩,⟨(R Z833 u145 145),(R u101 Z1898 101),Z2793,Z3969⟩,⟨Z1058,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4082⟩⟩,⟨⟨Z293,(R (R (R u90 Z1340 90) u94 94) u122 122),Z2386,Z3382⟩,⟨(R u30 Z671 30),Z1712,(R Z2646 u123 123),Z3757⟩,⟨(R u90 Z892 90),(R u101 Z1934 101),Z2817,Z3989⟩,⟨(R Z1123 u94 94),(R u107 (R u75 Z2211 75) 107),(R u57 Z3112 57),Z4103⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4131,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R u71 Z1171 71),(R u101 Z2304 101),Z3231⟩,⟨(R u7 Z343 7),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2471,Z3519⟩,⟨(R (R Z728 u11 11) u143 143),Z1822,(R u37 Z2719 37),Z3925⟩,⟨(R u91 Z961 91),Z2025,Z2875,Z4015⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4162,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1197,Z2344,Z3295⟩,⟨Z451,Z1556,(R u57 (R u50 Z2497 50) 57),Z3611⟩,⟨Z777,(R u37 Z1876 37),(R u50 Z2765 50),(R Z3955 u76 76)⟩,⟨Z1023,Z2064,Z2910,(R Z4066 u96 96)⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R Z1230 u96 96),Z2368,Z3321⟩,⟨Z609,Z1614,Z2594,Z3690⟩,⟨(R u65 Z849 65),Z1905,(R Z2800 u114 114),Z3975⟩,⟨(R Z1072 u69 69),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3001 57),Z4086⟩⟩,⟨⟨(R u7 Z306 7),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R Z2408 u43 43),Z3388⟩,⟨Z682,Z1730,Z2681,Z3821⟩,⟨(R u90 Z904 90),(R u101 Z1939 101),Z2830,Z3995⟩,⟨(R Z1128 u94 94),(R u107 Z2251 107),(R u57 Z3123 57),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4137,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1177,(R u101 Z2320 101),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z365 71),(R u30 Z1508 30),Z2479,Z3545⟩,⟨Z762,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u101 Z2736 101),(R Z3939 u76 76)⟩,⟨Z976,Z2030,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4052⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4166,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1201,Z2348,Z3302⟩,⟨(R Z461 u26 26),Z1568,(R u121 Z2525 121),Z3635⟩,⟨Z799,(R u37 Z1885 37),Z2769,(R Z3959 u76 76)⟩,⟨Z1041,(R u121 (R u107 Z2093 107) 121),(R u57 Z2921 57),(R Z4070 u96 96)⟩⟩,⟨⟨(R Z269 u5 5),(R u57 Z1253 57),Z2372,Z3325⟩,⟨(R Z624 u5 5),(R u37 (R u1 Z1666 1) 37),(R (R Z2616 u52 52) u179 179),Z3699⟩,⟨Z865,(R u37 Z1909 37),(R Z2805 u114 114),Z3979⟩,⟨(R u30 Z1091 30),(R Z2166 u122 122),Z3096,Z4094⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u90 Z1435 90),(R u107 Z2420 107),Z3441⟩,⟨Z689,Z1751,Z2691,Z3854⟩,⟨Z918,Z1958,Z2837,Z4001⟩,⟨(R u7 Z1137 7),(R u107 Z2257 107),(R u30 Z3168 30),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4124,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u7 Z1148 7),(R u37 Z2278 37),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨Z334,(R u30 Z1451 30),Z2444,Z3469⟩,⟨(R Z702 u94 94),Z1765,(R Z2697 u114 114),Z3899⟩,⟨(R Z943 u27 27),(R u101 (R u71 Z1988 71) 101),Z2856,Z4006⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4150,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1187,Z2333,(R (R Z3259 u123 123) u125 125)⟩,⟨Z386,(R u30 Z1516 30),Z2484,Z3560⟩,⟨Z770,Z1865,Z2753,(R Z3946 u76 76)⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2051,Z2899,Z4058⟩⟩,⟨⟨Z160,Z1212,Z2358,(R Z3313 u96 96)⟩,⟨(R (R Z488 u73 73) u76 76),(R u91 Z1590 91),(R u50 Z2551 50),Z3661⟩,⟨(R u1 Z814 1),(R u101 Z1892 101),Z2781,Z3966⟩,⟨Z1051,Z2124,(R u57 Z2926 57),(R Z4077 u96 96)⟩⟩,⟨⟨Z288,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z2377,Z3353⟩,⟨Z652,(R u101 (R u65 Z1698 65) 101),(R Z2642 u123 123),Z3753⟩,⟨(R u50 Z880 50),(R u37 Z1915 37),Z2811,Z3986⟩,⟨Z1112,(R u107 (R u75 Z2203 75) 107),(R u57 Z3106 57),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4128,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1165 71),(R u37 Z2287 37),Z3211⟩,⟨(R u7 Z340 7),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3501⟩,⟨(R u7 Z713 7),(R Z1814 u67 67),(R u37 Z2710 37),Z3912⟩,⟨(R u91 Z952 91),Z2011,Z2862,Z4012⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4159,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1194,Z2341,Z3291⟩,⟨Z441,(R u30 (R Z1526 u26 26) 30),Z2488,Z3602⟩,⟨Z774,(R u37 Z1873 37),(R u50 Z2758 50),(R Z3950 u76 76)⟩,⟨Z1020,Z2056,Z2907,Z4063⟩⟩,⟨⟨Z179,Z1224,Z2365,Z3317⟩,⟨(R (R (R (R Z571 u11 11) u28 28) u44 44) u140 140),(R (R Z1603 u79 79) u96 96),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3668⟩,⟨(R u65 Z840 65),(R u101 Z1899 101),Z2794,Z3970⟩,⟨Z1060,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2942 121),Z4083⟩⟩,⟨⟨(R Z295 u69 69),(R u91 Z1372 91),Z2392,Z3384⟩,⟨(R Z674 u142 142),(R u50 Z1724 50),Z2678,Z3810⟩,⟨(R u90 Z895 90),(R u101 Z1936 101),Z2821,Z3990⟩,⟨(R Z1124 u94 94),(R u107 (R u75 Z2214 75) 107),(R u57 Z3116 57),Z4104⟩⟩⟩,⟨⟨⟨⟨Z35,Z4133,Z35,Z35⟩,(R u71 Z1172 71),(R u101 Z2307 101),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z344 7),(R u30 Z1502 30),Z2473,Z3521⟩,⟨Z758,Z1825,(R Z2722 u181 181),Z3931⟩,⟨(R Z966 u67 67),Z2026,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4016⟩⟩,⟨⟨⟨Z87,Z4163,Z87,Z87⟩,Z1198,Z2345,Z3296⟩,⟨Z453,Z1557,(R u57 Z2499 57),Z3613⟩,⟨Z778,(R u37 Z1879 37),(R u50 Z2766 50),(R Z3956 u76 76)⟩,⟨Z1028,(R u57 Z2070 57),Z2911,(R Z4067 u96 96)⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R Z1232 u96 96),Z2369,Z3322⟩,⟨Z618,(R u30 Z1620 30),Z2607,Z3691⟩,⟨(R u65 Z856 65),(R u37 Z1906 37),(R Z2801 u114 114),Z3976⟩,⟨(R Z1075 u69 69),Z2144,(R u57 Z3010 57),Z4089⟩⟩,⟨⟨(R u7 Z314 7),(R u91 (R u90 Z1422 90) 91),(R u107 Z2409 107),Z3390⟩,⟨Z683,(R u50 Z1732 50),Z2682,Z3823⟩,⟨(R u90 Z907 90),(R u101 Z1940 101),Z2832,Z3996⟩,⟨Z1129,(R u107 Z2252 107),(R u57 Z3124 57),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4138,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1182,(R Z2325 u125 125),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z366 71),(R u30 Z1509 30),Z2480,Z3550⟩,⟨Z764,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 Z2738 101),(R Z3940 u76 76)⟩,⟨Z982,Z2031,Z2887,Z4053⟩⟩,⟨⟨⟨Z141,Z4167,Z141,Z141⟩,Z1202,Z2353,Z3304⟩,⟨(R u90 Z483 90),Z1569,(R u121 Z2529 121),Z3639⟩,⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R u37 (R Z1888 u5 5) 37),(R u50 Z2770 50),Z3960⟩,⟨(R Z1044 u5 5),(R u121 Z2096 121),(R u57 Z2922 57),(R Z4072 u96 96)⟩⟩,⟨⟨(R Z270 u5 5),(R u57 Z1254 57),Z2373,Z3327⟩,⟨Z635,(R u37 (R u1 Z1672 1) 37),(R (R Z2618 u52 52) u179 179),Z3742⟩,⟨(R u50 Z868 50),(R u37 Z1910 37),Z2806,Z3980⟩,⟨(R u30 Z1093 30),(R Z2167 u122 122),(R (R Z3099 u122 122) u123 123),Z4095⟩⟩,⟨⟨(R u71 Z321 71),Z1447,(R Z2432 u79 79),Z3443⟩,⟨Z691,Z1753,Z2692,Z3866⟩,⟨Z921,(R u37 (R u7 Z1962 7) 37),Z2839,(R Z4002 u96 96)⟩,⟨(R u7 Z1139 7),Z2260,(R u30 Z3178 30),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4125,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u7 Z1149 7),(R u37 Z2281 37),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z335 7),(R u30 Z1452 30),Z2450,Z3470⟩,⟨(R Z703 u94 94),(R Z1787 u43 43),(R Z2699 u114 114),Z3901⟩,⟨Z944,(R u101 (R u71 Z1997 71) 101),Z2857,Z4007⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4151,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1189,Z2335,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u1 Z392 1),(R u30 Z1520 30),Z2485,Z3598⟩,⟨Z771,Z1866,(R u50 Z2754 50),(R Z3947 u76 76)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2052,Z2900,Z4060⟩⟩,⟨⟨Z161,Z1215,Z2359,(R Z3314 u96 96)⟩,⟨Z557,(R u91 Z1592 91),(R u50 Z2560 50),Z3663⟩,⟨(R u1 Z823 1),(R u101 Z1895 101),Z2783,Z3967⟩,⟨Z1054,Z2126,(R u57 Z2927 57),(R Z4078 u96 96)⟩⟩,⟨⟨Z290,(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2382,Z3372⟩,⟨Z653,(R u101 (R u65 Z1703 65) 101),(R Z2644 u123 123),Z3754⟩,⟨(R u50 Z883 50),(R u101 Z1932 101),Z2813,Z3987⟩,⟨Z1115,(R u107 (R u75 Z2205 75) 107),(R u57 Z3110 57),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4129,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1167 71),(R u37 Z2290 37),Z3225⟩,⟨(R u7 Z341 7),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3505⟩,⟨(R u7 Z714 7),Z1818,(R u37 Z2712 37),Z3918⟩,⟨(R u91 Z954 91),Z2022,Z2863,Z4013⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4160,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1195,Z2342,Z3292⟩,⟨Z444,Z1553,(R u57 (R u50 Z2490 50) 57),Z3604⟩,⟨Z775,(R u37 Z1874 37),(R u50 Z2760 50),(R Z3951 u76 76)⟩,⟨Z1021,Z2057,Z2908,Z4064⟩⟩,⟨⟨Z180,Z1227,Z2366,Z3318⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u30 Z1608 30),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3670⟩,⟨(R u65 Z843 65),(R u101 Z1901 101),Z2795,Z3971⟩,⟨Z1064,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z4084⟩⟩,⟨⟨(R Z296 u69 69),(R u91 (R u75 Z1373 75) 91),Z2398,Z3385⟩,⟨Z679,(R u50 Z1726 50),Z2679,Z3816⟩,⟨(R u90 Z901 90),(R u101 Z1937 101),Z2824,Z3992⟩,⟨(R Z1126 u94 94),(R (R u107 Z2217 107) u123 123),(R u57 Z3117 57),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4135,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1174 71),(R u101 Z2311 101),(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z360 u136 136),(R u30 Z1503 30),Z2476,Z3522⟩,⟨Z759,Z1831,(R u101 Z2729 101),Z3935⟩,⟨Z970,Z2028,(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4164,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1199,Z2346,Z3298⟩,⟨Z455,Z1562,(R u57 Z2503 57),Z3632⟩,⟨Z780,(R u37 Z1880 37),Z2767,(R Z3957 u76 76)⟩,⟨Z1030,(R u57 Z2074 57),(R u57 Z2919 57),(R Z4068 u96 96)⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),(R Z1233 u96 96),Z2370,Z3323⟩,⟨(R Z620 u5 5),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2613,Z3694⟩,⟨(R Z859 u89 89),(R u37 Z1907 37),(R Z2802 u114 114),Z3977⟩,⟨Z1076,Z2150,Z3052,Z4090⟩⟩,⟨⟨(R u7 Z315 7),(R u91 (R u90 Z1424 90) 91),Z2411,Z3415⟩,⟨Z685,Z1734,Z2683,Z3824⟩,⟨(R Z913 u114 114),(R u101 Z1941 101),Z2833,Z3997⟩,⟨(R u7 Z1132 7),(R u107 Z2254 107),Z3158,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4139,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1183,Z2329,Z3246⟩,⟨(R u71 Z368 71),(R u30 Z1510 30),Z2481,Z3551⟩,⟨Z765,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 Z2742 101),(R Z3941 u76 76)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2033,Z2890,Z4054⟩⟩,⟨⟨Z155,Z1205,Z2354,Z3307⟩,⟨Z484,(R Z1574 u27 27),(R u121 Z2532 121),Z3644⟩,⟨(R (R (R Z807 u76 76) u79 79) u96 96),(R u101 Z1889 101),(R u50 Z2771 50),Z3961⟩,⟨(R Z1046 u5 5),(R u121 (R u107 Z2102 107) 121),(R u57 Z2923 57),(R Z4074 u96 96)⟩⟩,⟨⟨Z284,(R (R Z1256 u26 26) u27 27),Z2374,Z3328⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R u37 (R u1 Z1677 1) 37),(R (R Z2619 u52 52) u179 179),Z3743⟩,⟨(R u50 Z871 50),(R u37 Z1911 37),Z2807,Z3983⟩,⟨(R u30 Z1094 30),(R Z2168 u122 122),(R (R Z3100 u122 122) u123 123),Z4096⟩⟩,⟨⟨(R u71 Z322 71),(R u30 Z1448 30),Z2435,Z3445⟩,⟨Z696,(R Z1761 u114 114),Z2693,Z3868⟩,⟨Z924,(R u37 (R u7 Z1971 7) 37),Z2841,Z4003⟩,⟨(R u7 Z1143 7),Z2263,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4126,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1161 71),(R u37 Z2284 37),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z338 7),(R Z1473 u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3475⟩,⟨(R Z704 u94 94),(R Z1791 u43 43),Z2700,Z3907⟩,⟨(R u91 Z945 91),(R u101 (R u71 Z1999 71) 101),Z2858,Z4008⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4152,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1191,Z2336,(R Z3262 u123 123)⟩,⟨(R (R Z410 u11 11) u137 137),(R u30 (R Z1521 u26 26) 30),Z2486,Z3599⟩,⟨Z772,Z1867,Z2755,(R Z3948 u76 76)⟩,⟨Z1017,Z2054,Z2903,Z4061⟩⟩,⟨⟨Z163,Z1220,Z2361,(R Z3315 u96 96)⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),Z1594,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3665⟩,⟨(R u1 Z825 1),(R u101 Z1896 101),Z2788,Z3968⟩,⟨Z1056,Z2135,(R u57 Z2928 57),Z4080⟩⟩,⟨⟨Z291,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2385,Z3373⟩,⟨(R u30 Z664 30),(R u101 (R u65 Z1704 65) 101),(R Z2645 u123 123),Z3756⟩,⟨Z891,(R u101 Z1933 101),Z2815,Z3988⟩,⟨Z1121,(R u107 (R u75 Z2209 75) 107),(R u57 Z3111 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4130,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1169 71),(R Z2299 u173 173),Z3226⟩,⟨(R u7 Z342 7),(R (R Z1497 u94 94) u125 125),Z2464,Z3506⟩,⟨(R u7 Z725 7),Z1819,(R u37 Z2716 37),Z3921⟩,⟨(R u91 Z958 91),Z2023,Z2869,Z4014⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4161,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1196,Z2343,Z3293⟩,⟨Z447,Z1555,(R u57 (R u50 Z2493 50) 57),Z3610⟩,⟨Z776,(R u37 Z1875 37),(R u50 Z2764 50),(R Z3953 u76 76)⟩,⟨Z1022,Z2060,Z2909,(R Z4065 u96 96)⟩⟩,⟨⟨Z186,(R Z1229 u96 96),Z2367,Z3319⟩,⟨Z599,(R u30 Z1609 30),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3689⟩,⟨(R u65 Z847 65),(R u101 (R Z1904 u69 69) 101),Z2799,Z3973⟩,⟨Z1067,(R (R Z2142 u58 58) u170 170),(R u57 Z3000 57),Z4085⟩⟩,⟨⟨(R u7 Z304 7),(R u91 (R u75 Z1384 75) 91),(R Z2404 u43 43),Z3386⟩,⟨Z680,(R u50 Z1729 50),Z2680,Z3820⟩,⟨Z902,(R u101 Z1938 101),Z2829,Z3994⟩,⟨(R Z1127 u94 94),(R u107 Z2250 107),(R u57 Z3118 57),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4136,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1175 71),(R u101 Z2317 101),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u71 Z362 71),(R u30 Z1504 30),Z2477,Z3524⟩,⟨Z761,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 Z2732 101),Z3937⟩,⟨Z971,Z2029,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4051⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4165,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1200,Z2347,Z3301⟩,⟨Z458,Z1563,(R u57 Z2506 57),Z3633⟩,⟨Z782,(R u37 Z1883 37),Z2768,(R Z3958 u76 76)⟩,⟨Z1034,(R Z2086 u43 43),(R u57 Z2920 57),(R Z4069 u96 96)⟩⟩,⟨⟨Z247,(R Z1234 u96 96),Z2371,Z3324⟩,⟨(R Z621 u5 5),Z1659,(R (R Z2615 u52 52) u179 179),Z3696⟩,⟨Z864,(R u37 Z1908 37),(R Z2804 u114 114),Z3978⟩,⟨(R u30 Z1087 30),(R Z2164 u122 122),Z3095,Z4093⟩⟩,⟨⟨(R u7 Z316 7),(R u91 Z1429 91),(R u107 Z2414 107),Z3420⟩,⟨Z687,Z1749,Z2690,Z3825⟩,⟨Z917,Z1957,Z2834,Z3998⟩,⟨(R u7 Z1135 7),(R u107 Z2255 107),(R u30 Z3167 30),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4148,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1184,Z2330,Z3247⟩,⟨(R u71 Z369 71),(R u30 Z1514 30),Z2482,Z3557⟩,⟨Z768,Z1845,(R u101 Z2745 101),(R Z3944 u76 76)⟩,⟨(R (R Z993 u52 52) u148 148),Z2034,Z2894,Z4055⟩⟩,⟨⟨Z158,Z1206,Z2355,Z3311⟩,⟨(R u90 Z485 90),(R Z1578 u27 27),(R Z2537 u114 114),Z3645⟩,⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R u101 Z1890 101),(R u50 Z2772 50),Z3964⟩,⟨(R Z1049 u5 5),Z2117,(R u57 Z2924 57),(R Z4075 u96 96)⟩⟩,⟨⟨Z285,(R u90 Z1328 90),Z2375,Z3351⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u37 (R u1 Z1678 1) 37),Z2632,Z3746⟩,⟨Z876,(R u37 Z1912 37),Z2808,(R Z3984 u96 96)⟩,⟨(R Z1099 u150 150),(R Z2169 u122 122),(R (R Z3101 u122 122) u123 123),Z4098⟩⟩,⟨⟨(R u71 Z332 71),(R u30 Z1449 30),Z2437,Z3446⟩,⟨(R Z699 u94 94),(R Z1762 u114 114),(R Z2695 u114 114),(R Z3895 u76 76)⟩,⟨(R Z938 u27 27),(R u37 (R u7 Z1973 7) 37),Z2843,Z4004⟩,⟨(R u7 Z1145 7),Z2266,Z3198,Z4119⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296215 ok2296215)
