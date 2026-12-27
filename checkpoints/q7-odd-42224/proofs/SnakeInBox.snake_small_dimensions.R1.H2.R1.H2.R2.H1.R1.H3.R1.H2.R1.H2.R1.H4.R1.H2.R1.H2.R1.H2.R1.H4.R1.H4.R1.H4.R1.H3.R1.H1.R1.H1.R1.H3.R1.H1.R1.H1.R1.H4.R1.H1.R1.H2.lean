import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2488235 : Store4 := (node (node (node (node (node (lf 155653) (lf 59926672416781) (lf 139103322218709) (lf 3490065)) (node (lf 14161191059) (lf 34638307581975) (lf 130307497681093) (lf 3293535)) (node (lf 32437539397651) (lf 9371810785588751483038) (lf 69826438291503) (lf 32437539397651)) (node (lf 6644097059) (lf 15101206673) (lf 17114816747) (lf 6644097059))) (node (node (lf 13221568645) (lf 16040468655) (lf 12913153249393756520478) (lf 3457315)) (node (lf 10537312403) (lf 11585104751532957909034) (lf 1071983720075411622) (lf 3309935)) (node (lf 10478164982626875768844) (lf 46734412128261) (lf 62129722499121) (lf 10478164982626875768844)) (node (lf 11611185315) (lf 12544200348022960848916) (lf 1153060609606910172) (lf 11611185315))) (node (node (lf 1253513) (lf 12953460911) (lf 6510321745) (lf 3408183)) (node (lf 47832447000599) (lf 1135012671697289372) (lf 1941613) (lf 3441021)) (node (lf 14966579351) (lf 15436792007) (lf 1153054011597390000) (lf 14966579351)) (node (lf 12282290339) (lf 6510272597) (lf 141304359002337) (lf 12282290339))) (node (node (lf 3288473609) (lf 1499315) (lf 6778806307) (lf 3178821)) (node (lf 1253401) (lf 69823216672815) (lf 139104127639781) (lf 1572928)) (node (lf 106113677910169) (lf 14027432133) (lf 8523800663) (lf 106113677910169)) (node (lf 1400875) (lf 68725718605909) (lf 3350935) (lf 1400875)))) (node (node (node (lf 1335443) (lf 15906218125) (lf 139103053717709) (lf 3277079)) (node (lf 7748434236364146507923) (lf 93696104730989123407757334) (lf 1062975421309026468) (lf 3514795)) (node (lf 87421711769747) (lf 11806208975238511067168) (lf 140203907735783) (lf 87421711769747)) (node (lf 11476983971) (lf 5839167571) (lf 16846119099) (lf 11476983971))) (node (node (lf 7231862348606289805445) (lf 12819226791) (lf 140202833862871) (lf 3309863)) (node (lf 117108525703317) (lf 12819325083) (lf 7449960547) (lf 3457393)) (node (lf 1302559) (lf 1459221259950268420) (lf 13577312605488510795824) (lf 1302559)) (node (lf 15369347237) (lf 117112082825364) (lf 14093884496544902398014) (lf 15369347237))) (node (node (lf 42334217805837) (lf 11879686289) (lf 123710025113761) (lf 3391803)) (node (lf 100615582834835) (lf 35738356244511) (lf 68726792478765) (lf 3359103)) (node (lf 35736342749213) (lf 114362498449544) (lf 1007699) (lf 35736342749213)) (node (lf 15503646887) (lf 6241869851) (lf 141304224686305) (lf 15503646887))) (node (node (lf 14026940553) (lf 12550856883) (lf 15369789603) (lf 3162443)) (node (lf 3825475609) (lf 106115691372719) (lf 139104396091597) (lf 138552693194836)) (node (lf 123705863938201) (lf 15906480325) (lf 7986667575) (lf 123705863938201)) (node (lf 10994736874783114616866) (lf 68725987057741) (lf 3490053) (lf 10994736874783114616866)))) (node (node (node (lf 1409359877) (lf 4228259887) (lf 9298167940976811278492) (lf 3277083)) (node (lf 46731190509587) (lf 105015642742935) (lf 108203214782563847118798886) (lf 3457381)) (node (lf 981871590655615122) (lf 11806208975238511067168) (lf 140203773485231) (lf 981871590655615122)) (node (lf 8338730055520019054755) (lf 14430150867) (lf 208915598884956) (lf 8338730055520019054755))) (node (node (lf 84122371432581) (lf 35737416622125) (lf 140202699612319) (lf 3326251)) (node (lf 10537312389) (lf 1532061) (lf 15906726115) (lf 3424627)) (node (lf 4228112407) (lf 15369674949) (lf 132507192107185) (lf 4228112407)) (node (lf 15369281669) (lf 103367511432038389123694614) (lf 141304358887647) (lf 15369281669))) (node (node (lf 148437157003280) (lf 16174686353) (lf 1013431976714698912) (lf 3350935)) (node (lf 118209782161559) (lf 69823350956087) (lf 68727060930637) (lf 1245208)) (node (lf 35736342732825) (lf 876635) (lf 2056419) (lf 35736342732825)) (node (lf 11208532105) (lf 14832853203) (lf 3187075) (lf 11208532105))) (node (node (lf 7674638256168252833928) (lf 12550824083) (lf 1053968771944571042) (lf 3178833)) (node (lf 88520954912905) (lf 140200686117023) (lf 9298240007368015970476) (lf 1867876)) (node (lf 123705863905425) (lf 62128917192781) (lf 8389615707) (lf 123705863905425)) (node (lf 837765199746654370) (lf 68725718556701) (lf 3326217) (lf 837765199746654370)))) (node (node (node (lf 4630814725) (lf 7449468967) (lf 69825498701911) (lf 3473693)) (node (lf 46731190509573) (lf 100617260679318) (lf 130857387704518) (lf 3539303)) (node (lf 10477894764999764770828) (lf 12953460897) (lf 1974385) (lf 10477894764999764770828)) (node (lf 1315075282931302404) (lf 14430134419) (lf 16980599005) (lf 1315075282931302404))) (node (node (lf 1122437) (lf 62125695672337) (lf 1144036915530088606) (lf 3522861)) (node (lf 7822122132367603810436) (lf 2072769) (lf 16846282987) (lf 3219847)) (node (lf 10671579287) (lf 1026937276964839556) (lf 1153054011731837104) (lf 10671579287)) (node (lf 56628540203047) (lf 122060220809366) (lf 1153061709118423230) (lf 56628540203047))) (node (node (lf 11678236816) (lf 3691405347) (lf 1153045214430625952) (lf 3473729)) (node (lf 819742003801809042) (lf 34638576148511) (lf 68726792233005) (lf 1409068)) (node (lf 35736342700049) (lf 1925339) (lf 1859763) (lf 35736342700049)) (node (lf 11812520100) (lf 9224371956933029675162) (lf 3252619) (lf 11812520100))) (node (node (lf 1812127763) (lf 34638441930803) (lf 107598382910851810972958756) (lf 3424597)) (node (lf 87971199107208) (lf 140200551866527) (lf 69826572574823) (lf 2064508)) (node (lf 8265006124671624773776) (lf 15101206733) (lf 8255135803) (lf 8265006124671624773776)) (node (lf 26941055131685) (lf 123709890977949) (lf 3244303) (lf 26941055131685))))) (node (node (node (node (lf 141839281831940) (lf 11068532859376786292748) (lf 123709890928797) (lf 3358995)) (node (lf 10403111059) (lf 93694038668630720082395158) (lf 129757741859012) (lf 3318163)) (node (lf 50031738724379) (lf 1581121) (lf 13503521126143666995246) (lf 50031738724379)) (node (lf 87650737709102135901454371) (lf 16174948497) (lf 17114816731) (lf 87650737709102135901454371))) (node (node (lf 11074183301) (lf 11745452199) (lf 123710025195735) (lf 3309861)) (node (lf 14295408787) (lf 11585104751532957909018) (lf 62129454243941) (lf 3342703)) (node (lf 14832345243) (lf 55530505150469) (lf 13577312605488510992464) (lf 14832345243)) (node (lf 15369281699) (lf 121510330671253) (lf 2089087) (lf 15369281699))) (node (node (lf 1155085) (lf 16174686383) (lf 12986944728738600452128) (lf 3473719)) (node (lf 47832446984211) (lf 1564735) (lf 68727060930667) (lf 3473789)) (node (lf 14966841503) (lf 14027382981) (lf 1007735) (lf 14966841503)) (node (lf 15503515811) (lf 5839167513) (lf 141304358904033) (lf 15503515811))) (node (node (lf 82209907429036952849055752) (lf 1532083) (lf 6913024035) (lf 3227973)) (node (lf 2214797335) (lf 69823216672799) (lf 130307900350637) (lf 138551351017536)) (node (lf 123705863954585) (lf 14832771277) (lf 8523800631) (lf 123705863954585)) (node (lf 32438747504683) (lf 68725718605853) (lf 3416479) (lf 32438747504683)))) (node (node (node (lf 10872832132) (lf 8707655931444491223180) (lf 121510330736797) (lf 3424537)) (node (lf 1220629) (lf 93696104730988573316399126) (lf 129757741613220) (lf 3375461)) (node (lf 120407194820755) (lf 1441187619047669808) (lf 132507192058031) (lf 120407194820755)) (node (lf 12013854883) (lf 6107603027) (lf 2072701) (lf 12013854883))) (node (node (lf 1122313) (lf 16040452263) (lf 123710025162911) (lf 3326247)) (node (lf 10268876933) (lf 9224227823600260169882) (lf 7449960491) (lf 3482023)) (node (lf 6375612447) (lf 14295867589) (lf 13577312604388730732592) (lf 6375612447)) (node (lf 1351813) (lf 990909030104334484) (lf 14093884496544365527102) (lf 1351813))) (node (node (lf 9887797121270329483268) (lf 16174686381) (lf 123709890896033) (lf 3440955)) (node (lf 118207768879251) (lf 69823350956091) (lf 68727060930661) (lf 3383707)) (node (lf 35736342749209) (lf 13289160840) (lf 1007667) (lf 35736342749209)) (node (lf 127005875298467) (lf 6376087579) (lf 141304224555201) (lf 127005875298467))) (node (node (lf 11879587985) (lf 12282388643) (lf 15772475619) (lf 3195211)) (node (lf 84626873552489231146975240) (lf 106115691372703) (lf 139104127590605) (lf 1753174)) (node (lf 123705863938193) (lf 15906611405) (lf 2056315) (lf 123705863938193)) (node (lf 10994736881380318601250) (lf 68725987057693) (lf 3547567) (lf 10994736881380318601250)))) (node (node (node (lf 2483101701) (lf 7449485359) (lf 9298154428528259072156) (lf 3326235)) (node (lf 15944596496389) (lf 855784546461073558) (lf 108203214755541699262988326) (lf 3359079)) (node (lf 981886983952629915) (lf 1441187618644951072) (lf 140203773452463) (lf 981886983952629915)) (node (lf 1351717) (lf 14698586323) (lf 1711436586065690716) (lf 1351717))) (node (node (lf 9731907717) (lf 62126769446959) (lf 140202699579551) (lf 3391789)) (node (lf 117108525670533) (lf 2072763) (lf 16846266603) (lf 3252619)) (node (lf 10805829783) (lf 14295801989) (lf 132507191877809) (lf 10805829783)) (node (lf 1368103) (lf 118211661586583) (lf 140204578824383) (lf 1368103))) (node (node (lf 1302673) (lf 132504104607889) (lf 1153045214564941984) (lf 3375425)) (node (lf 100615985488019) (lf 69823350956079) (lf 68727060930605) (lf 125354795368476)) (node (lf 53328528777241) (lf 181426532859980) (lf 2056403) (lf 53328528777241)) (node (lf 11879637129) (lf 16846135515) (lf 3195139) (lf 11879637129))) (node (node (lf 1204243) (lf 1351829) (lf 1876069) (lf 3244369)) (node (lf 720660063086346376) (lf 105015911309487) (lf 9298226494919463764140) (lf 138553766936676)) (node (lf 123708011454617) (lf 62128917192721) (lf 8389615675) (lf 123708011454617)) (node (lf 1053937981860438178) (lf 68725718491165) (lf 3195149) (lf 1053937981860438178)))) (node (node (node (lf 78582687194285503361908741) (lf 91277957943850287122169894) (lf 69825498701855) (lf 3522845)) (node (lf 86321931657363) (lf 104465886920854) (lf 130857387704486) (lf 3359083)) (node (lf 10478164982626875818004) (lf 1153027620231053472) (lf 62129856946257) (lf 10478164982626875818004)) (node (lf 11611185315) (lf 14698569875) (lf 17249050861) (lf 11611185315))) (node (node (lf 10268844169) (lf 62126769446929) (lf 1843297) (lf 3457327)) (node (lf 1237015) (lf 1417373) (lf 16040943787) (lf 3375485)) (node (lf 12819095707) (lf 1630279) (lf 1085498367919390896) (lf 12819095707)) (node (lf 1324087980348203042) (lf 118211594469526) (lf 1153061708313116862) (lf 1324087980348203042))) (node (node (lf 1187857) (lf 3691405331) (lf 1859683) (lf 3506497)) (node (lf 963857191877664914) (lf 69823216705591) (lf 132507057873125) (lf 1490998)) (node (lf 53330676293657) (lf 15705260236) (lf 1728691) (lf 53330676293657)) (node (lf 11141415048) (lf 1810525) (lf 3260675) (lf 11141415048))) (node (node (lf 82814444134824463330082835) (lf 34638441930775) (lf 13134550210374361710628) (lf 3359063)) (node (lf 87971199090824) (lf 140200551833775) (lf 62129856897071) (lf 2080894)) (node (lf 2617548835) (lf 16174948557) (lf 17114833147) (lf 2617548835)) (node (lf 26941055131661) (lf 139103053766869) (lf 3260687) (lf 26941055131661))))) (node (node (node (node (lf 1204357) (lf 11068532859376786243596) (lf 139103322218701) (lf 3211543)) (node (lf 12013723795) (lf 93696104730989123407855654) (lf 129757741858980) (lf 3342687)) (node (lf 10404368998033204142098) (lf 35738356228145) (lf 132507192090855) (lf 10404368998033204142098)) (node (lf 11208532131) (lf 132506252353681) (lf 17114816699) (lf 11208532131))) (node (node (lf 13221666949) (lf 12819226795) (lf 140202833862875) (lf 3211559)) (node (lf 86321931657349) (lf 94905178124557991190806554) (lf 1925227) (lf 3375473)) (node (lf 14832378013) (lf 55531042021381) (lf 13577312605488510992432) (lf 14832378013)) (node (lf 1417381) (lf 120960574963908) (lf 14093884496544902529118) (lf 1417381))) (node (node (lf 24740957921293) (lf 132504104607919) (lf 123710025212113) (lf 3522871)) (node (lf 10256777031044749778962) (lf 35738356244535) (lf 68726792478821) (lf 3506557)) (node (lf 1318945) (lf 13960265924) (lf 974931) (lf 1318945)) (node (lf 12282355879) (lf 6510272537) (lf 141304358904001) (lf 12282355879))) (node (node (lf 10805715081) (lf 1466531) (lf 15504023779) (lf 3342661)) (node (lf 2214797333) (lf 96114251522628260181950494) (lf 139104396091621) (lf 123159530176596)) (node (lf 123708011454623) (lf 15906513101) (lf 7986798679) (lf 123708011454623)) (node (lf 32438613270563) (lf 68725987057749) (lf 3424517) (lf 32438613270563)))) (node (node (node (lf 1089541) (lf 1433647) (lf 139103053717661) (lf 3522841)) (node (lf 15944596496403) (lf 105015642841255) (lf 1892455) (lf 3391845)) (node (lf 120409073901723) (lf 1441187619047669792) (lf 140203907735727) (lf 120409073901723)) (node (lf 15235080355) (lf 5704933395) (lf 1711436586065690716) (lf 15235080355))) (node (node (lf 13745036271621) (lf 16040583343) (lf 140202833862815) (lf 3195179)) (node (lf 117108257235077) (lf 1581243) (lf 109412288176133265261609002) (lf 3359091)) (node (lf 2080595991) (lf 15369609413) (lf 141303419363565) (lf 2080595991)) (node (lf 1876133) (lf 1761367) (lf 14093884494345342271550) (lf 1876133))) (node (node (lf 918828892453707908) (lf 12953460881) (lf 141302345474209) (lf 3522875)) (node (lf 100615985504407) (lf 35738356211759) (lf 62129722662989) (lf 3408255)) (node (lf 53330676293663) (lf 13960265864) (lf 811091) (lf 53330676293663)) (node (lf 1035927981531652258) (lf 6107586587) (lf 141303419248833) (lf 1035927981531652258))) (node (node (lf 14027071633) (lf 12282388627) (lf 15504007331) (lf 3244363)) (node (lf 88520954929301) (lf 140200686117047) (lf 139104127590573) (lf 1835104)) (node (lf 123708011454621) (lf 15906480269) (lf 8523849851) (lf 123708011454621)) (node (lf 102816082649251) (lf 68725718556749) (lf 3178761) (lf 102816082649251)))) (node (node (node (lf 4630585349) (lf 3154468903) (lf 1826911) (lf 3391773)) (node (lf 46731190542357) (lf 104465887019174) (lf 131407143526567) (lf 3408231)) (node (lf 1286173) (lf 17248559295) (lf 1080995317913796782) (lf 1286173)) (node (lf 55528357404707) (lf 14295916691) (lf 208915598770268) (lf 55528357404707))) (node (node (lf 10268778629) (lf 35737416605713) (lf 1008928926708973726) (lf 3440941)) (node (lf 14295474325) (lf 1581229) (lf 15906726059) (lf 3449251)) (node (lf 12819112095) (lf 15369543813) (lf 132507057660081) (lf 12819112095)) (node (lf 56628003266595) (lf 122609976533143) (lf 1153061709118554334) (lf 56628003266595))) (node (node (lf 1433745) (lf 8855301943827497320592) (lf 9445746397716005126304) (lf 3408193)) (node (lf 118209782145171) (lf 69823350956063) (lf 68726792429613) (lf 1277980)) (node (lf 35736342732817) (lf 1794253) (lf 2056371) (lf 35736342732817)) (node (lf 11879620745) (lf 16846151899) (lf 3219847) (lf 11879620745))) (node (node (lf 1812111379) (lf 11946721428) (lf 13134568226422340206660) (lf 3277139)) (node (lf 87971199107220) (lf 140200551866551) (lf 1957999) (lf 1884262)) (node (lf 123708011454609) (lf 1513262256791060496) (lf 8523833435) (lf 123708011454609)) (node (lf 1053944579064422562) (lf 123709890978005) (lf 3162383) (lf 1053944579064422562)))) (node (node (node (lf 10000343173) (lf 11879702695) (lf 69825364451415) (lf 3178785)) (node (lf 10268876947) (lf 35737953558553) (lf 127008761233574) (lf 3211631)) (node (lf 10478164982626875817996) (lf 1613893) (lf 62129856913489) (lf 10478164982626875817996)) (node (lf 1351843) (lf 981902380739747986) (lf 17249050845) (lf 1351843))) (node (node (lf 10268844169) (lf 11216124826914795126800) (lf 6510338129) (lf 3178801)) (node (lf 30238247673875) (lf 2072749) (lf 15772442795) (lf 3391869)) (node (lf 14966579355) (lf 21878194247) (lf 9445818464107209818288) (lf 14966579355)) (node (lf 1324114368627269666) (lf 122060220711062) (lf 1148555359906676926) (lf 1324114368627269666))) (node (node (lf 3288473613) (lf 3959840803) (lf 6913040483) (lf 3522881)) (node (lf 963870386419859607) (lf 69823216705583) (lf 139104396091627) (lf 1523770)) (node (lf 87046200935750735069642768) (lf 1679437) (lf 137454121795762) (lf 87046200935750735069642768)) (node (lf 11812520072) (lf 68725987057755) (lf 3293443) (lf 11812520072))) (node (node (lf 10134659219) (lf 65425170178103) (lf 13134568224772871192612) (lf 3211615)) (node (lf 1269787) (lf 140200551833759) (lf 69826572574767) (lf 1269787)) (node (lf 2885984291) (lf 132506252353741) (lf 16980599019) (lf 2885984291)) (node (lf 59926672416811) (lf 121510733455517) (lf 3293455) (lf 59926672416811))))) (node (node (node (node (lf 1335429) (lf 15906250925) (lf 123709890863261) (lf 3227927)) (node (lf 14161207443) (lf 93696104730989123407855638) (lf 125909249589412) (lf 3490145)) (node (lf 10404369013426501148690) (lf 35738356228129) (lf 140203907735787) (lf 10404369013426501148690)) (node (lf 15235063971) (lf 1728595) (lf 16846250171) (lf 15235063971))) (node (node (lf 13221798021) (lf 16040452267) (lf 123710025195679) (lf 3227943)) (node (lf 10537345173) (lf 12819325099) (lf 7315742763) (lf 3408241)) (node (lf 14832345237) (lf 1459212463857246212) (lf 111225344864161882050265136) (lf 14832345237)) (node (lf 11611185285) (lf 120960574963860) (lf 14093884496544902529086) (lf 11611185285))) (node (node (lf 24740957888517) (lf 12953460909) (lf 123710025212065) (lf 3359035)) (node (lf 87421443301523) (lf 35738356244527) (lf 59930565189677) (lf 3539325)) (node (lf 18144022470681) (lf 114362498449544) (lf 974899) (lf 18144022470681)) (node (lf 15503581351) (lf 6510256153) (lf 141304358772929) (lf 15503581351))) (node (node (lf 11879456905) (lf 1466515) (lf 15772459235) (lf 3342663)) (node (lf 2214797321) (lf 140200686117051) (lf 132507057823949) (lf 1736788)) (node (lf 88521223381137) (lf 14832738501) (lf 7986798647) (lf 88521223381137)) (node (lf 58827831877675) (lf 53332555767837) (lf 3482023) (lf 58827831877675)))) (node (node (node (lf 872488965) (lf 3288719399) (lf 8265136760400524181660) (lf 3195163)) (node (lf 46730922074131) (lf 100617327796375) (lf 108203214782563847118798918) (lf 3424613)) (node (lf 837756402579759250) (lf 1441187619047604256) (lf 140203773485287) (lf 837756402579759250)) (node (lf 15235113123) (lf 12470404365078758055954) (lf 208915598884972) (lf 15235113123))) (node (node (lf 145136608681988) (lf 1450033) (lf 140202699612375) (lf 3309867)) (node (lf 14295441557) (lf 1532077) (lf 16040960235) (lf 3391859)) (node (lf 4228112411) (lf 13758931077) (lf 132507192107217) (lf 4228112411)) (node (lf 15369281669) (lf 5839151127) (lf 115457101795695841518534718) (lf 15369281669))) (node (node (lf 253969) (lf 16174817457) (lf 1153045214564942032) (lf 3277119)) (node (lf 118208171548823) (lf 35738356211743) (lf 62129722662957) (lf 3539327)) (node (lf 18143888220177) (lf 13960249480) (lf 13651140118577370775602) (lf 18143888220177)) (node (lf 11879637157) (lf 14967087323) (lf 1157563658807279808) (lf 11879637157))) (node (node (lf 14027202705) (lf 12550824099) (lf 15772442787) (lf 3342667)) (node (lf 88520954929289) (lf 140200686117039) (lf 130307497500845) (lf 126459138850916)) (node (lf 106113677861009) (lf 1712209) (lf 8389615723) (lf 106113677861009)) (node (lf 129205167022243) (lf 51132995575837) (lf 3211529) (lf 129205167022243)))) (node (node (node (lf 4630618117) (lf 7449468971) (lf 69825498701915) (lf 3440925)) (node (lf 46730922074117) (lf 104465887019158) (lf 127008828350631) (lf 3457383)) (node (lf 18143888236557) (lf 141300197744817) (lf 1144045712696983726) (lf 18143888236557)) (node (lf 55528357404677) (lf 14698602707) (lf 16980599021) (lf 55528357404677))) (node (node (lf 10268778629) (lf 62126769446957) (lf 1144037465621479582) (lf 3457325)) (node (lf 14295408773) (lf 1581213) (lf 16040943843) (lf 3187075)) (node (lf 14966595743) (lf 125908377182341) (lf 1153054011731837136) (lf 14966595743)) (node (lf 56628540137507) (lf 122060220809414) (lf 1153061709118554302) (lf 56628540137507))) (node (node (lf 1433759) (lf 3959873587) (lf 1153045214564843680) (lf 3440961)) (node (lf 118209782210711) (lf 34638576148527) (lf 59930162339885) (lf 125355869110316)) (node (lf 53330676293661) (lf 1925325) (lf 1859795) (lf 53330676293661)) (node (lf 96768164659336) (lf 14967070875) (lf 3227907) (lf 96768164659336))) (node (node (lf 5570207763) (lf 1499191) (lf 13134568226422340206628) (lf 3391829)) (node (lf 84122707067016) (lf 140200551866543) (lf 62129856929895) (lf 1966192)) (node (lf 7084274890716363292816) (lf 1513271052884082704) (lf 8523833403) (lf 7084274890716363292816)) (node (lf 1417261) (lf 139103322218715) (lf 3211535) (lf 1417261)))) (node (node (node (lf 11074084997) (lf 12819243183) (lf 69825364418591) (lf 3359011)) (node (lf 117108257235091) (lf 1531963) (lf 130857387475110) (lf 3285391)) (node (lf 10478164980977407000588) (lf 55531042086981) (lf 62129856716849) (lf 10478164980977407000588)) (node (lf 15369281699) (lf 1744981) (lf 16980484317) (lf 15369281699))) (node (node (lf 1187977) (lf 11879702701) (lf 6510338081) (lf 3359031)) (node (lf 30238650343447) (lf 2072733) (lf 9224444023324234498218) (lf 3416479)) (node (lf 12819095703) (lf 15503909063) (lf 1153054011731607728) (lf 12819095703)) (node (lf 11745419427) (lf 999917328870719638) (lf 141304359002353) (lf 11745419427))) (node (node (lf 2214731785) (lf 3959840787) (lf 7181475939) (lf 3547567)) (node (lf 963870386419851410) (lf 69823216705567) (lf 132507057873069) (lf 116561118134336)) (node (lf 123705863954589) (lf 5436448837) (lf 8523800679) (lf 123705863954589)) (node (lf 11812503688) (lf 53332555816989) (lf 3326211) (lf 11812503688))) (node (node (lf 10403094675) (lf 30239992635415) (lf 13134568226422339960868) (lf 3277151)) (node (lf 32437673631771) (lf 7084410014100092207262) (lf 69826438324327) (lf 32437673631771)) (node (lf 2886000675) (lf 16175079633) (lf 16980599003) (lf 2886000675)) (node (lf 26941055082509) (lf 123709890928845) (lf 3326223) (lf 26941055082509))))))
set_option maxRecDepth 524288 in
private def p2488235 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19be33783528fc70fec1ec461b85320a5c114861a8fc309d42ad83a88fbf01041a5471d853a0b1412b83090e3a1e323eec0bf017a17623edc74b0a551e360608569050d1d5e0e087568d231e3434847d98996163a305c6b50c1518361b483a48bd717ac30645f78bee01423ebc0af074d1f562a983a68fa7014433886b70be91f461bd85408f9f035414c47cd8af61bea3e5c15106191f262a884848f8f034414b47c5807603e2077c0ef03ad1f0e0e0829483eb088c0c481f48e1f1544233870f0b411f0619a84868e331c64305473582c61cd23dfc4650f011eee11b84d30f751ef62b982db0ac61e6e3cd858e8f7715cc16287b98b1e1ede392830a8cf71b2c33d464f82de093418d42e580a20b942fd869f0c9d1ed6232878a8f6706bc19b84868f63108c22747af88460e5c1db47ad819a01623d5c2d106151cee39d86468f53090c02c47a788ce120a129c0ad07510916129824500b119a619486690d6e19822e8c5d10cd20d4a061c287050a030c0dc81b70bb11e9611d87a386e614aa3cfc56d0b1d16b609d810e827b04f41eb84368b5716b42a185aa8eef15dc15047738a1a090c29f4679845608840ee466b8ae60b142c88725061d186635a86788c2b158c16d82868bc708a40ee447987160f841d043bf867e0efa000c02d00021b4220cc46909090a4e3358352847f095c16282a282330bdc17c805880c3170402fc4290b71004e1c883a6802310642d4400f847e0162000c0010176018402f805b00260044007802b001a1e7c05d81190daa1dcc37082b505721b6437c84790de206b43bb81de823302ec36a80f7013a002c05d81190c3218542f18655061e0b0c13d82928f430bd414b429385261b6a30cc6190231000601686d1005602ec00086d50f3f029c07b479d8afa15fc1ad479b8b521e663a386ba830b07740c281de8f2f071402c40a981521b523cac19f03b513b627684848f271afc30a4791898214ea3c3c4e509091de62278459026e05da3b5c1a50496077a372c2fd052d1a2e1b483670b41000601680010da118de2bd85a08c331dd418945e78b0a0aaa2eac33f0775135e2b684c789aa163a23dc72908fd05ce1ca83a8809f0b0c15540018ed603f405d8013002a00ac0068001034a076c0ef824b0dee013c378876901ee0d8404e833b001607040e186db0dea159c22e84a309261a2c23d404f8f0e081c2424001805602ec3bc800d0056003c00a801100b6017c05d80fd02e61e441818061005a013c009800103b6087412a85e708e61b643b984790e8a1da437c8275013a0acc00586dd0386040c37a845d0dca135c26383530cd6175430280c5075a0d041b045e78db21bc43b98787090a130427282050df218dc1f885e70c3204823c8c77903bd1e3e0d681de82e700b40b986d08f1b1aac361417382e61b823c5c331090d1e160e0826b053105ce0158173048e06940ef46e9838a0ba414d4293838209ac14946e3843e186e09a805882e700ac05d800d001e0054008801300b6017c03080fd02e61b6218cc5eb0c3505ce0b983190de11b7e12080588d1b1afc346447989aa0fc43c2820486331de43a281db03be09d404e800b03861b8412786f708f21bd20b9c1ad0ed21e1c24284c1040a18dc2f3861902420c6436f817305720fac37443198eca06b40ef821d07e21b8c12a831901f11b8e12784e50dc51e261c983a686c30d341a5836106711e1e2ab855908d2002c04e80888f0b048431b86ab0c311e0e21483b88f030cfc24e477f88ba1bd2307c6b90c1d18ce35f86328efb028c31a47298e521a3236fc7690dbd1dee0d286d88ef31c1c04e80f68eef090402c816101f118b635c862c884f109c1ec47758e5218523b9c7690dcd1dc61bf834c8edf058402c476d86fe116231ac395011111e622e84cf0946081431a84788ed706cc016802b0da202ec07b809d0e0e076a372c20508fa18d631a868f8d6a1a3a0b9c7690dca1b7c0b980f88ed302bc07b476782e61bb23b2c1ad03b51d8e127853e8ec31b24187475f88de15723aec2db0b5113ee27d84f70eb701441a985f70eb31ae43354757852a0a6409f80da8eab0c741d44753861a1c74143475188060e9a3a7c72506251a1e34486868e9b0e441dd474b8d7a1a9a3a4c7470d491cfe051800a8d931cfc36446458bd619123a3c6cb0d911d16133826500151d0e09c808301b11d061c883b88e7f1b2c329473d87220eda356c54f0b221ab439dc6cb0d751ce604f8395074d1cde1f885908e6b05c402c47338d5a153a2ffc051005e17d435b85ec8bc301442f085fe8e6306240e6472f849e0762396c2a10b1e07f4185472782b61c9a395c72506191ca635f86548e4f0c342c887258caa1af635f86bc8e4706b413a4721870a115238fc39b0ab91a2e34586938d961a4a38ec6530c7f1b2c31f471b830e11c238cc6b50cad1c5e090811b008e040407f85d9800601442e986b90bed175e00185d90bad1c5635586908cbb17ac32e471387f61026204835a8e2302ec14346778d7e19da387c3f7080a0d6a386c05300aa0bfa336c00306a6175c359866c8e1710042d04709870a094429f45df800617842ef416b80a208f42fa86b70c79057e0b5815f00b11c1e0ce81ab00151c160e481dc8e0706e427d84908e030cc41d246ff8dba1b6437b82c5046e0c2a37ec19d0015) (q (ReplayFast.packedGroup 6 0x128c43b852505861a9414a869303661242169c55f05a614042d346e581a61b92451c1af03bd21de2b684cb10ed1d2e25184cb0e95012e18c804a91431b04347847c913f0da419c44d18996134444d489d8d9a1af42c6473f8e7e0e9a44dc4cb08ef117425184769133132c2b688988a3f09b428f48998b1a22562af88948a3f0ba428f8058912f1af426b489589f21aec34984909127095c16d828a8923117425184908a3f034c14b44ad807e077a1b9c3730a3e12b2448c2b305721b7416586e0911f04e406d468984d6072c14c43058ada157c27c879f0e961aec1828688911b008419c488b83b2019c0ed47cf84da1f3a444c1af033e002a443c4e109d60d6a41bc4e909ba0d6a24fc33f093d0e6e2c1883680ff0e6c03f83d8898b15bc262858e8a9b153423a4885849a090417480590537033414d4883819a03e2440c0fb026603da43fc0fb01ee04cc2f9487d83920a52436c50508d6209231ec50508d6126a261c4290b8616d21f4c5090b6a050c2db43dd845e077211ec2cd059e17842f2863d09860f741f4886d0cde08f443dc56f0992163a261c5e50c7a16442ca856f0ae2130c3ad84d9047921e60ad831290ef128c35c487589961e7a268c6910f3d130e26884c2877b10a41db83bd0aa60e6406c813f0b711d4605a8750812f023c04b85d290e702342eb46b98d3e13e435c487189a216523edc7db0b2921be036834690db08cc261875b0ade163a435c01d0046076a434c021004e076a394c729061d219e1c887009053128c41448658f3e0b443954863815e1f82430c34710bf0c7423a485d87760edc0a0885b80fa036242cc0fb00fa037a3ebc3910fad215e1c883a490ab11ac2ae469787f60e9a2d2c5750b49094e199825286e70dcc34b42218a8214dc110851690a7133c292475784ca1d5a417c7cd105d21462a786c0829b0b3c0a6830c8f53051407d4223846e134c18787250b1d0626111818903e517ce12887a88097046c090812f009617cc2fb484f82660362321c37f069d17e62fc864283df07bc0c8484d84d609b4005484b84b2096c2e948498662121c2ab83a88e9f1d3c2ca474b8f3e1d2c29247158e2a1b0c2c748478b1e1d2c2914105854601e415082a3094e0414309c6130cdd211606a83990ba913ee1308274828f03fc0a3811a86e314ac292837306e213ea393c3e50e4d0b6616c82d70bb9210e1cd82670ab91a7634e8502908315cc39b483184ae02fc418483f8a0e16042da483d85b6169a41dc2ed052d04b609682a2907311942424837872e157241ac4f7091d20ce0a5830c90630b6414347d38a4a14ac10c87d306e920be27285a08cc30df422a42e386fe1152170c2e305c217da31cc1570619174633785d10bbe198412e863906510b7e2bb841b05bd20b62bb82dd09fa169a3f1c2cb0d511d2627c855f0b490b7e16f85a88d970cb424146bf8ac21baa35cc7490a491ade16587ca886f10dc1dd46b585a60b542ee46b38aee0b2c00846b1895e1452357c295053204fc355c07d01b510de06b8437076d1aa62bb869e80231584008469f8abe13e42d34187830e1572231c1e508c6060a03dc38d017a01ea050c0b10142002a34dc4ab00a21a84281469786e21d6a317c0030c5e07a224cc33f0932155c1db46898e8e169a2ecc1e30bb11a0e2b182848d03143c24c467587d6055c08d465f870a170c22c44c38466130c3ad46518bc21a12324c4670ab9179e13482f50bcd18ee1b583690755109e1c98589021a0fd4213463988c21cca318c57f0fc518ae32886308c4f194431546138ca2184a2f8c6510be10146341805080071a0c00146218d061a022b2c69f0ac9187e35986268c0f1acc30342938d720a4a2e9c6b90ba517ce35c85f28bcb1adc2f246038cbe18e22a7c6b50a9d006e35a801a8beb1afc2fa46018d7e1922031c68900c5176e34485da84371aac10d45e98d5617a22fec6ab0d5117e63558696895b1b2c25641838d96060a03dc6cb00f5153e358854e8beb1abc2a744ad8d3612b21c7c675071d086e31d821a8307187c0c145e98c42060a03dc60300f5018e300806280a317f402845e58bea01422eec5f900a1006e2f2801a8bb717a400d40038bba000a2b2c5db0005030e2b280c28e07159c38147e387261f8a30ac2570c291d9602087648cfb0bd433e473184461cc23f8c2270fe120ae17685c5063520a627c845d0921209e2148452904b0cfc24c4759867e1f7a2fdc5fb00a119f62c285bc86a710841a987590cf9174e2e980028c9b197c32646478d96191a371c06b0dc5003e124800e904711a40c848218aa2126a40fc0d5052d2076214881b86fe113a399c6cb0e65206601a80f8902f035c14b48158aaa0a52409c4290b79204620f841d0eb5187602885f50d6e1872407c56d0b2119a633483528bf71a7c2fd480d8a1214fa405c1150825137e28384df0a79202619f83b6900f032c1dc48058982122a401c31d01160e823cbc297052a03343cb4801838a0a523ffc53f0a820dac257835a8ffb010407c47fb86ce0d8c1a247f9808203ea174c2eb05d2016236fc24d0dbd12e62dd85b90aaa12e414a81c90a290bf617d82fd00b11fde1bf842908ad1fd601d80fa8fe701040ef47f1897607ca3f7c2510fdb00fc0ee47eb8ada16a2331c6b30cc51fa602081dc8fcf15cc3f2c3eb0b21) (ReplayFast.packedGroup 6 0x1af43bb81fd0b1d10660ac85f68347068c20c48ef8df222de15986dc913b028436a46b38b460c0c1cf86b28f2315b429f854109ea130444e85a68b1b15b432986550e8e1af42d3858d09ea1e42310c4210c4218a2328c651084108a613082750356067438388fb01aa0e643e78089045222da3bac3130eea046a467c2bd0db121ee43d88ce8ed30fc448f46fd871a1cca359c00111de1b422bac575082e16a234bc35d06ed000600086fa8c7713544324321864202641d040c39096030a000c0010dd91816133809d04e910fe1c9869680031b8400089150c0a10fc36d863b0df1196e0d688488c770b4405786eb0f66004447f88fd0d9918263d983a68c0b000448a86db05a210fc15982bf0dd61b5436e81570d661b3c32e8645061e08bc0208769017607740d98666887f0e4449a86fd04ca094c005443d815e1fe2062c63b06b500063738001122a0314370403d814e00f44408058818b0f0437586db0df20f9402082d1101e1aec36387470cba1fac21f830f018a24d438340018dce1b8449b82d1057e1b5415982bd02ae1b7436c83c10dd6010403180c5061e194c31f8000818b08bc0ef40638e0e09cc276400180821bac12b857702ae0b4407086470e8e0a8c3bb82df0b5204040f181e5087a24d438381db0366199c06286050c12174c2fd8047000208d4031865b061d24e63a28274926f245436d4935813a032c02080f69267055c1f5891e89170cd42454931832611da38fc389071a0312138c2710e3d24be1b080270695247e395880e923b0984020892d0df924560208261125a245437ec0af04ea232c37e4167925a0d2c0b38360922b24b448a891f0dd92456068891d0f0a24522c3c1c10f8611a42c382a7032124b604e892b819203da494c5f304a2033430d8882924f08cc3ad48d78de20d2c0b3c16711ad2496056800a92471bc40208167069a0d2c19a800b109a032407c806d0c3512fe23384be92430e0c1a6491f92021baa344c26101a2192c3448916923b034432580f7006f00dc426464b81a203dc07a80650c35153e2a7864a8337066c00781d6923702ac13a4919829205542ee4917813a2456055800a825b1b243594105825a041209ec26d0732035409e808892270724130846d033a161a488c57d10a9072e23681ca921f028c05b800a8d7f1afc37d464f8c9e0162486c0cf0dbd242e0e4888503b9242601a80fa8edf05bc3b7490789ce136c1ad49058b0610bc2da44ed819603da196c713074d06a60d484ec814b0cb4243409b814a026c00540238046077a481c31d1142163a382c5f30e0924061e086e68ebf1d7c1ad41cb839612723cbc05905fa205a3cac2fd0f2d059e0e08794806300c407d403d807a059c07d4819909a00d440c80f70dc6008c0eb48ff87b60fac05483a691fb1af440748fb909a207c00548f98af617042da48218a12208247bc8db11eb0f0c37548219042130a479c50f06b523c61e186e691df1ad4376401f803e2132476c2c30b7919262c086488bbf16042c1835a88130e4419f83b710ba177c2178409074d23ae1cc855c91d30cfc1de48e788d215723d0c2690f4123962c282690ab9238e17e85b90b6e10cc470c50d00b121e611b88788fcb150c3f2413d827a0ee246dc1c9108a0cfc3d7849d08d611b41ad88db0015237e1e386ec91bb0e9401283a680d301a403781dc8e7b21b419f873d0ff60f3c1ad48db865e0de41a248d9804a0d1a46bc335001510de37a86eb0db62314373833f11ae1cf421b83d5079e15741d283a7004a21323dfc6f50dd61efc37848d788da155c19f85d50e7a10dc1e787568d6b0f1c37346238c3e1ad20ccc2690f8d000e001862303312356131872291a71c540c984fa8ec3134c2c744618ec21aa20c1c461030523460d687868d07095c34148cf846a1d6a466c1ad0e5d1c760a8871c8a8f22d4179805885130c2c39284d685070a242a3828291731bc437b84cb0df113be2018450802315b400844e389c613bc1ad48938df61bb42e186f68d070b6c34148358a7e0d9429c480789b6121230ec399100d161e45a829503220894180415d8c3a057225ac2c3058a16e42c286dc8907161c25a82aa811f155c241407b811e01ea0f7c46f03dd1d5e2ab88b88d0300243ab42a584ba0a92231c25d08c501ee12d807a8ccf158c44941ef84de07ba2efc46b0d010a962b981e505490cf61c5838d0bbe199c337833d1069232e05581ab04e9037e44080de91930cc41d448c780a600ec06f80f88a430fd41ff835a86e714841b948c58dce0e4437548c3848e1b62460c24d0a3e22ec00585590f8122fe43b800a849b093425648bd878a1baa3c0c1c9067e1e0424e824d048222f243bc0d507320ee23c0c1c90f0215640e488768f4f0cc43d346f389a61bca45ec55911770ba440b805885e709a40e282f3052922e61d283a7004a01f400540338066077a3ccc7990d51225e44b86cc916f04ec18048b5853204fc14a439d873a1572459c3f907b122c62a1858e8f670e54383855b04e902ce3d983370166119c20583fd06b522be0ec888b04a922b60e282fb05291c5626587151135007e0ec801f03b922ae25b855c834f069c0ef47c384d61f0a059c7b30166155c1d548a980720cd41a448a783920a62452c4d30f3d223e041888e90ef0a540ee803f05d11a962af84f90996))) (q (q (ReplayFast.packedGroup 6 0x1632149c54b050d07a612b857705c61a0a03cc4ad0b0e1464209803d0db61b7412b8577099a194c32a863f0c8e1d1c3c986830c2a0a84151882d0fc6169c0bf80790956040c0de86250c3e18b42e98293123207a402383ef01320482266c4ad0b0e1b6c28c812b007a0af437f43b3863e13341d944ad8a3212b22c6c2bf0da9161e3688519095a161c32987470dba1f8c49b45878a3204ac01e84130616151e11b88ce867b0e2419e454584d2151a19ec5450679022613680888a9b119424344fd807e24820d4c465035112b6159812a88c300ec0eb441981ae0162209c891025704ac37c418190960a1a095c6f7007a04ac0c08299079a1e1a1eec299060d060609582cb0ada00f436e8181060f0ac436a418182a21cdc363865d062608dc0fe412b807a1acc21d8307030204aa1e6c2370f6e2292095c12b0e1e229436c41818ada00f41f88737123e1aec3638155029218fc3a3865d0d3e169c18584fd046e1b4436c85dd0c0e187c49b86db055e1b7430a868304ae1c7c0de81810d590ce60208412860f0b4436886db11fe24dc24680a100820d0449688d6846712c4238417b82961062050c4f9099615b43cf84d10e961aec11d82330d261d1c41485a702f60b4405042e3854205760bf81bc825715b435d86c70e8e19742d387eb06160c3427e812b0476057214cc1510ed106ee39287368143188c0dd403d8d6600f414e86db04c2028414c85c906fe020604081c90fde23f2040c5c906fe09842d1808104ea1c1c18381c5039e0b8a040c2bf073e0984070827302120f3404080b8860b1a2c19c42e38a7e150426e85168103014c1bf85c900fa020414b861b02860b8c20283f70b32167c1ad855d096e14da14cc03d053a1b6c05086b30dee0f7415e86d9046e162c47782bf0daa054410fc2cb08c100761308295053222d403e870705660afc18080b9043e00740eb40a1807a0a7436d86b30b46028437b830508bf06b4084826104ea0c0c2c383c30dd610ac1e688be860b00f405086f7053a1b6c1308305039222d42f981d90e0e0c1e3e788f4860b00f4378829d0db6098437a8305060e069413a43078dea0c1435980a10dee0dfc37c83070db104262f983b5038a0762044c0d3021202221dac5f3095a0162183c56d007a1bd426b86bb0e8e0b4c360868f09aa117414e86db04c209d40c9819d0e0e06ac23e831f064a0c7403987470dea15b418382c30b4e16a427f841510ee0c742b686eb06820e2420e88110692174402d81d10a8e1b72183c29511f607441a08348860b022c359803d01421bdc1bf86f90ada0a7436d830503ee0694125876b055e076401f86dd0576071416586d500b2054439b83f102521aec363858d0e8e0c6418782d3024201740b54305807a028437b86f90ada0a7436d86b30db2135c35d86c70e8e197407483c3079a1bac16a82c30b520c3c20a822f10ee1c1c00581c103b10b563e188fa814300f407086f9053a1b6c13086b308760c140d6827501421bd40e488db0d5d028614e86db04c206b413a808b0ada02842c786bb0d8e1d1c18c87e30d3e1d2416986dd05aa0c1c15782b10db21b541f8811b02420f0c1e580450ca102862b684c109a6068c36c80a1055e0ed2182c03d0df20a7436d86b30de20c141eec8f70de90ed636e86d50e6e0b2c3cc420d835a0ed20ccc2750b2e075a0b3c83706b6018e20285a0807b06640b3803d0da21acc03186b90ec9018e36d86b3073e1bc42a686f9057e1b5415982bd0dba1b642bb825700821ae40ed81dd03261c1c497827300c608bc19d864301ee03ec375820d048602ec1ee83890dee194c32a84cf0cf61ccc31982050762117c024804510211ae602081c703861cd448b80fa8c871cd407d80f50076031c02c4597806a1d122a6c6b30ada010420986d50e6e1b1c32e83dd01f6027448b87070386076a1eec1450e6a0c3c0e383dc89cb090c38381d8882705a405380fa876715341d0403d82ce066436886f50d6600f437b83b3035a010410383410ee10ed62e484e4876700f437b86b30b460e7c1d986f9044301041bf87710b92190c1a082070356227c19c83570441081e020820687670104359803d0de21bdc22e87710ed6190c1a086d9063a135c26a86c10d1e11f40c9820783b6077c10e85f30e6a033e06780f8807b0c0c359839f0a32010435c8765035a077c10e8735039a00f407c800904ca11a40d1848706d2081c12a88c707020d341d983b50aba11442cb83d308251ae636686f90de2128c35c46d385761b6235cc2bd0db208dc26789290d711b362b6869f0d9a1af41828737114a1b4a429c23710a5059e3688167126f098437a81c9052a0a6445a80c9126e126c116805912771c1c445493788da232c00541678da20e7c0b3491582aa24520b3c48d04c223fc02088cb0682059a494c577116d245611a830e91ff0984068864b0f0a245a36bc2610dee010449687071252077a182c4a309960c12369c6d305761b5a3c3c6d90e1f0aec36a44e589ca1c3c3c348fd852a22d42f98059045a14fa46cc3e10b21066616886db05961b7416182690da20a5416182cb0dba066435981c1039207141a087350082220c07d80f900b201f41c088d900151d2e27c874a879b00740128642871b0f341c6810683fb0abc36c40e386160c340fe864101c618520fec56d0c02) (ReplayFast.packedGroup 6 0x1c1c139813c8187000437c80970dda098416182cb10fa1b7437a80c30dee0f1437582d5102e0bcc0d583b4812f025c082803c823f155c23385210e01041619881ad090e2124234890e812f1be4378803d073e15b40008097023e1b6408286db05a20aec36a815110ca0c3426088b90ca60dfc12587470a7613d40bd41058de2047c36c8097007a1be400085a3060609840ac86dd034a0aec13a86d5016e028c35b800b12260834082417b8b46169c2d5855f0ac21afc20a86f5118a20220acc1fd023f025c37c803d0002135c35d8747023e1b6c16885630c760f343f5814502a21bdc20a86d506fe13ba08fc6f909ae1b1c32e8097007a00040ac830d02a2047c36a415984c21be426b86c10d1e1b1c32e84d5012e00f400082c3023e21f436a86f502a21174189822f01ca064c383827308fa0e543aa4097807a1be400085a306060a7436d8261012e1b6415781a504ea02dc051800b12261bd406181058dee092c0724097807a047c18181f705821be4000803d09ae1b0434786c70632197435d874709aa025c14e86db053e0ac436a8151122a0c3c117823101ca064c383827300e60e541d383a907b6148418e84a508fa0414422877e820b168c37586bf0fd6107420f85e10bee183c083811d009219ba072c26104ea076405b80a301c70704005409780020a7436d8261007a1be416182cb10fa066436e86f506820abc22e80c30db21bdc26a84d706fe1dc4360834500721a3c18e832b08fa064c13a81090146109c005835b038207ba01ec0010dce237c373803d012e000407286db053a038c10386d881c700f437c86e7012e000407286db053a0a642b681590dba095c07186530caa18fc32386bd0c2a0a8c407879f07920fb408240e381ca1b6c0ac86dd04ae000414e809701c5056604b800101ca1b6c14e83dc8297068c444848b00150396000801d0dee168c22f4097803a1bdc00085a305a2117c36d403d8dce00f446f8000807b1b9c37886f900020b4c1d68301007a1b6c14e82990daa1b4c2b18001053a00742b6863b09ae0a24118814b02b205ec35d86c70d8217843a3865d0c321a8c2d381e906a20f841c5850308ba1ab412c884b012e0c2a01ec301075a1b9c00e86f706fe1bc400081cb0dea157c22e803d05321b5415886dd0da600f42b6800109ae0a2411886bb0d8e1b0432387470cba18643f5830d03d205ec1f0838b07961ab4152825f01ca174c185c32508f10c06373801d0dee0b0c16582d10dba1b6c13182d5102e06ac08441cb867e21140e58345069a002c197888c85a723d40004221874a0866195835a8427155c236812a841f0dfc27e8778841b15dc32986550e8e1af43f187d90ddd081e37c800105321c3a0f4c56d0e4e0c34185814b02b208c42fd85e10cfe06c4210879a82d71a7c169816a83631364264866e8333066416a86e7035602dc13a4199803a1bdc2d1803d0abe1afc13086f5114e07240aa80d509c9055645381c901aa24ec20c412b91ba1cfa08fc0b50f661d42056c467100d027e04f8924814317cc0c24031815a00c200bc43f0802172441b87d50e15000600b85a30606047c36886e70db602bc2b1800101421be4200860881431b4400b86e7023e1b6c2b182d1015e196c2d18303000202bc3d983a707b615b4378804101f616440a28735089a112c363865d061e08bc05087910ded02862b680a104461bd436c81c7034a066208fc0170da2247437340c38abe0282028c0ab036209d200bc5a3002e157c2b186d10d7e1bd434486da802f0c0409586db002e1be406186b3003a0acc36e8257057a1b6415f86d5125210ec01e811f0ca62454186830b029208c42f080510d0a1a8c31481550d9e191432681e882ab169c2d4850306a212ac25484210eee0e242a7411f84ae18fc32387470d061ddc2d38219095607a428186270d45030e359801d0dee1b442d1839f091a08341104017802e1b7409586db0da21acc18080c3023e095c2b6803d003a1da439b814902aa1aec363863f0c8e1d1c32e86830eee169c3d5820f0d35030e09586db0da21acc18080c3023f0ce436a401782561b6c180829f040e1234183856d0d6610ec01e801d0ed20fc439b814902aa1aec36386c10e8e197418c86190b4e16a43d582130bf601442fb867f0c221a842818351095210841c486ad04b6212c08380990742005c08f42078dea0c1c061c56d0da2007437b86b3007a1da41f887370292055435d86c10c7e1d1c30c85a70b520b4c27f80c30dd624d43838206818717dc1c480c306422042180c2d10db604ae368801d0dad01e625e818f08e10076095858d07de123418083ad003a1b6c2b186b308760b4403c829d06221b7412b85770f96194c31f86470e8e20c4151882d0b52040c31081e887df04ac2c6801d0dea1b6c1688079053a0c4436e87e30d921f2a188c2b302550c0647a8078803b04ac03c80e10b460e7c18183010abe1afc00e86f4860301e409582bf0daa054417182bd0db208dc07085a3073e0c0c01e830106221bac329874707de00760e4801d056608a21f7c6f50d5222da180c3c300f10b8e16588b68257146409585630db61464095855f0b460c0c13086bf0dea07243e78295116a1c1c1718301045a127a171c1c91116151203cc0790ac61b6c36880790abe168c35f86890de901e628c812b00f2)) (q (ReplayFast.packedGroup 6 0xacc36e822904220bfc1ed840507ee04a409f835b094a12bc28786f50ace1bd436d8257085202f447c84f5012a054400680e1077a115c1dc833b06860e1c04786f10946117424786990d2a197433b868d0bea0c241d985790476249a05ec151001a1b6c37c83f1061a057c32986550a96150c2b785710ae618fc3c986bd050e07ec09680bf017a184c083406380c210a447c822d00c60844103406380c610a441f806106b60fdc1cb82a907b1018e2748062810b000437b80850f9a23d4214883f02ce0fdc10640858df200540a8800d010a1b742b9815e810b1bdc21d8001073e03842c283c30dd606641bf820711d2083421482f902321b8c03287ff0a820d3c1e883b903060364042839a8307120444f80070465005e023801682bf06ec186401591be00542c686f90daa0ac436e857300020aec36c815f001a10ec0c1889282bf057c2c686f882bf237c00a80e5001a1b5415882bb0dba1b642b9815f0dee060e074822282bf1b5413088ad02be092420383f906b6060c28387088493114c216865f00b108a60308429104e04d447c822d05fd089e2e088de843f20943754211826a0bfa00ac58d002908362e1881c840f170c3fb418386b60bf42c0818280970bd414a40158096005437c420189ce14da00ac00d0daa0ac436e85730e4e1bb415d86d904c222b41e186d50dd610a43cb80150dee08dc26987b8802b170c00a404b80961be209dc72b0b1d012e36a82b105761b641e1800d0dba15cc39386ed00021b6c3dd88930dee1b5418186eb0852012c09d85830b020d6c203881a827710a409d404b801a15cc39386ed0002224c025817a802b057c390801507f20d6c2c082068277130c283822d05fe057c09d820106b60e5c45942078b6a141c1ad8201880e19820fdc151012a046a006c16b078600320f7c5c108690036000800d0f9a0b0c0f4c3c70dd60184376400d801a1be20e5c4a306e106e6238855c836312ec113851483130634004839c825f0f9c08d404b8b02160c37b86eb0daa012c1ad400d8002003437d404b8b8610a41be8407009502c627186d8809716ec22a850d02bd00560af84070e41003647a82c3031204bc2aa8297115a1f0c00a86dd058e16042c1858b0606106406a82d506b6016c383800d06ba09d404580b1113a0b040a8884107e207dc02586c68313005436e82c50db5060e2e185b90b6e10b4470412f825e05ae00086fa825f005436e82c5058604ba098c1ab09f504be36e857300021b6c09886d502a2025442083f10d8e0c6409083c30086237c37582610876066409781cb0a32069443e88ad0f2e145412484af0976082a098c13111bd00ce13082d50f2e06ac01941318db61b7415d8573000223d4097c6d908760eb402f81cb0332170c27a84d3046e163c36185fd0a4a098414b80d504c221f445686f50a2a128c257814b0de1044644787a0802b00540a88306802b0f1c00081fd002a0394183815907860fc404a811503ee098c161811109a616543638319023603f415581e90f861fc2088c2630df61e8414a81cb025e0aac09c808302220f5c44985b8825f12ec0c440e5853a1b6a00ac30707e202540fe8015062606e43a7865509aa13243c986770d7a04840728737008e152433483a0802b07f41088235060e0fc404a829f000204bc07287370b2a05ac2a48201036204c409085f10c2e182c30c80eb002a0e82097c21107e2025435d86c70d8217ac18c86190236048409781fb03fe011c02485e10bee179417286650c1e212c2f6838d07420ca401780eb0502060c3ee41e98df6072e37688130dd506e61f684d90e9d0666449817b80be1baa0b5c0e510f613642ca4015802a00ba0acc5850df504b61f6887081cb15c446c40c384ba07943bb4081837e064201ec0410ed5007613087c6802f0a1414381b9036e1f72000c01d002e1b6c01e82b30dba095c2bb82bf0daa158c1688001053a0e7c35b86530c7e1d1c30a878d0b5202ec37588c5082a0ee202ec8670e26167c3d34017807a163400b805d01021bb204bc85702560cac3ce875e810300f400e80010b460c0c15988bd04c208a405b80a304e6002c08481c11169017637686f70b4600f42a3800102a209dc00e839f0566017436e821f086d017601e889105660c3c09686dc802f00f400e840100ba1bdc00b85c906fe1db4227813704e6042202ec01d007a10040008151073e01742a382b3061e1b743298577043e1d1c0bd86f509ea084c0e4849a803b1b9c01e80810b1a1b6c0008151003a1bdc2b186b306fe00f42e482d1053a24a415982bd0dba1b6404b83c30dd6039406183090ca61d1c2d784f50a6d03962e488370b3e1ec2040c6e70002237c01e86e7003a1bdc2e48080812f0dfc2e48151082a025c22786550b3e0c24061c22f0a81025e3c9843b012a105422783db080a0fdc1e18147023604841ad8103009212941a94081803a1bdc1bf803d00020984040405d85c600f601e81050de21be400080970dda056c02e86db053a0b4431d89330f0d017607280c30db2098401e8001012e1bb40ad86f90ada168c18182af05761b740d286d50fce09d41f586bb0d8e022c05b80a30e8e197418c812100160c3c0a3805d122605ac37a413d8e7a1bd2072c6f90002025c376815b007a168c26b86bb0d8e1d1c32e80c300220c3c375822f01ca) (ReplayFast.packedGroup 6 0x2c0e087850f8622d405d82c3033600ac00a80ea802f002415e8009002e00bc00686e70df2069437b86db0dd603042b4870f02a200cc186808f0de20314198880480670b14019402f802e1bac02f8009001a1b9c125870f022a0c0c070837f09be20342908341041d005e00486f90db60034017810711721c3c0a88063002e1bb2031c00d017210a425a80c480bb047c3c5402f8db600bc376870f002f005c019c2af0db9005e16287e70e4a18e2004c017001200cc00686e70dd60384340890f0f66017402fc3c50dd90176200812a80670024059800d0dce005c18180e10d020b0417987a1111e243c2f387b303e612f447240098166005c01980090b7e003437383030b3a09844568391074e04ac13981c1115d002636c80b3002e00343738033001201743768261115a1e5c029800d0dce0acc36e86d500be022c21f827502261c1c06a863480bf1bdc43c86590bfa19543c98237001a1b9c1c88151020a1bc4267805f07b61c4c3ba81471222040c0e586f480bf0e442bd855d0c6e084c04b86b11209017613088ad0af610a438588db0d6223e2004c57b11c6094402a85a304c2055400487130b3e141c29c4033801a1b9c1c886d502a21b6418186f9006608dc26983130caa1af42ca83db02560b0417a87c280670c0c37b8261058222b43cb82f504a200ca017c10b0dcd005e08c80b30db21b5402f80630dda22f436d80630dda21e432a868d001a1b9c070839100ba1bc426784090dea128c22e8085002e21e432c85fd099e195c30586550f26194c349863f046e159c251845d0a561c0c3d2802e802f003437388790cb217f426783910caa1e4c32986930c7e08dc0a880bb017e1d342ea833b0dea159c251845d06e2124c3d283df002d0176006805d0dcd0216045885f075100be0a880eb0882048402385ff005e0b3c0c085ee802f0a0413f80170241018e11b82b3001a1b9c20085c10db615ec18186dd04521c74375405f801a1b9c37b86d500c60c0c45e85bf0af6017c1fd8713106e141c41f8539086617ca031c6f70b7e003437386db0af60c0c37680b90e16100403188370dd60e4c21283d902521b7415480850b7504a62b48151058a095c3a9411981661b6436d86d50df2041c378811909aa054400682370f760c4c3a7865507d60fcc1f186330d7a1bb426288b1017219bc047862b059a0b3c2f08045040a080c0ca81ea82331be408386f10db2135405986d502a21b6c37b811907d616543a786c70d8a08bc11a82310cba1a1c0a686390bca0b0c16286710dba161409486f50a1216dc2de83c5025a087a094c6db01661b6437c81070de2046436a84d507d61654363865d0c720b1436e81510e9e08c411a814d0bca19c416186c50d0e08bc00680e1091a0f1413185850dee1bac462855d025204b42de83b90a0e1d0c238818f055504b620a85b108860dbc1bb853b06ba12c427941298dee16e42db8415085e141c221869706b5046637b800d0dce168c18180e10dda224c08c86f50a121c241bf87730ef20164290858107d104662d188930dda1bdc00686e706060384246837f02160d041078771068a0fd41d187ff0072075449c410b8852083441f8520820f003408286e6818b0c3432986550c7e1af445882930b1d02ce15f86d901661be400686e70562098405a86dd04ea1ecc2b98707035a1bc426a81070aa2160c2c0835b0816031422e86f510fa07242d9849a820f022400686e70aba116c06283db0806102c1fe81230b261bb41ad86350d8e056c25b80d50cba0c3421a88ec818b1bc40c98903075502ce15f81070db21b6c37c815b05621b741628573061a195435e80b3098e1bc2059c2c504ae056c18686530c7e1e3437585730c8e0a8c07e800d118a195435e86e701661bdc269859507b6219a059c1ad016a02b405980c50e8a1574234846500161bd431a85670e21041e36d86ed0df21b6415886dd04ae0b1400680b90f761bdc08382870f1a0a0c2b386eb0366208437a41078ae6190431f86010d7a194c39640c58aa2154c2c180c50909036611b88530de6149205cc0bb01821bac4628782801b00340b5408f8ca6195431f86bd050e152c3ec40158e320c32006c8df002a00340478261115a04541cf80e107861bac214879710ee00fc1c0870704ea02e4012834e817b05f4150408f81ca023c37b82270179023e2e188de801b00340728261115a0f0c46f86eb08521e5c43b8381007e1c1c22b806b03bd01861c18540801b003446f40098c6e20bc26e8837072e10bc1ec85b9055216b4004826d08e20e6a02fc637106e24141cb842f0a1a0f642dc82a90b5a042c17f400d80020054030808f0f9a00341e181e90dd60bf419f838108521ebc22785b5080a23ca006c001002a018402f808f0f9a146404a8151001a1bd41e181e90dd60bec17a82fd070210a436e805b0b6a113c27a851507b612942a383090caa19643c9814703f604840808103057a1b6402480470eb619b40f181b50435023e0a8800d0df2057c2b585730dba0f0c17a817a810b14bc227405f8dee23d40308429107e005408a830301c2017c2a9858306b60df422b844f0772035c0bb806b0109017e0308429107e017c471838508ae113c371808506b60e5c1dc82910fdd02161aa87fe80c323d40008015010a02f43e68061085223e411683030db6)))) (q (q (ReplayFast.packedGroup 6 0x1ff201bc09b019a03e4077809b006e00ec0e98258819b03bc0e28037019903be01b88850765033606682910c9d026e0d780ee806f00dc12481c503821dbc07a816f0dd6026c1dd829a81371bec12481b30382071407a80370ede05bc109815f077a0aa414c809f01361be437b86d507e2226449143bd849207040e280f5006e1dbc0b786eb07770f0404f416f81a21f141ce40f58ede05bc3d680f4849309241dac04103ad0a1e15486f6806f00dc14381d701de0a3c07c409f813e1b9a143c037050e1b7a1d9c1d701de00ec12c43ab82e2058c02c43a582e20b94190430b85ca0c2a1d1c23504621772189c2e306150b1e1aa82c70626050c21c436d854e1ce20d7c2410edd01c60d787c0809b01c42a0836d0099099e13388ea873b0ba440088ba873313542ca421b86de146c430420384c206ec45a821a824706ec1014051835a001c01a812300a2076c121819a872f17cc29e425d859a0972169c16505a60c821b1c31106c60c821c6c2bd0b410e2e08081030cd9092e0d281bb04950e160b2817500b10e0e184830c87030b8c1a6437f85ea0c821a2c2a90641081e2f9853e83d30b8c0f581e9068a0c2c1a687fb111907a6154817502ca07a20e5c39103d6081c1db411b8202023408d414f8396053a1a8c39106a10df6009873900650de63ce83790aa21b2a1bcc57f110d0dde00086e086eb0b941a3436780821d9c07c890d06350d7e172817506410d160f5834486bb06b4302420785c60c240f5820704320d121a9c1c303b502b60d680ac83e706b40f9435183d60eda1a1c2e30a81061e0e481c3030d07a602c824503d214fa1a0c767061503b62b980ec80c715dc031402f853a00ba05ac563016904462b1811084030dec100433f8abe1bea0bcc43b02f10ce621d8410865f10ec2074329887610d2190c4570dd90c5e22886ec86271154376431188a61bb2186c44f0dd90c2e22c86ec82e305c4376417582ea1bb20b1c1630dd905960b286ec8613108c376430387ee1bb2180c44d0dd90bee1fa86ec85eb0e1437642f388921bb2172c3810dd90b8e1bf86ec85bb111c37642d5888a1bb2169c42b0dd90b4621686ec859b109437642cb88521bb2163c37d0dd90afe1ff86ec857b101437642bb86f21bb2158c5c30dd90abe20186ec82d305a437642a98b9a1bb2153c4010dd90a962e486ec853f1704376429b8b8e1bb20b6c16d0dd90a662e586ec830f07ac0c342938dbe0c6a0b5c16b0dc10026000800885130d0c1d440ef8ede071407786e8850f0584441428583d62172125c24b03b10a0e06487a0850306740e1872e84ff09940ce8274812f0d7c193809706e9066627a81988167095c059416f82de1fd2109c041042509a6134804a84df0d9c1b1834e84bf11a400540cb83d6032a028c26100a109760c185b4818f030c063425985d20c6a124c31705361b7a012c02501f503ae0dd80ea83db071c02c408184de07b4040423b86d61832119c3910ab901e62468078836312340d84015802a1bd2114c4990de9089e2468232844b229c37a422390fa1bd20d4c1a90de908862a686f4843f244437a421b8e0a1bd210bc7590de9084e48586f4841f1e0437a420d877e1bd2105c8250de9081e43686f4840718f437a41fb90721bd20f9c7b50de907c62ea86f4838f071c37a41c383861bd20f5c33f0de907a628586f483ab144c37a41cd8a1e1bd20e5c5050de9072623686f48377072437a41b9891a1cc20dac48d0a29066e24681cc8333128437a418f89361bd20c3c49d0de9060e28486f48303125c37a417f892a1bd20bec48d0e3505ee246847082ef11ac37a416788ca1bd20afc48d068105562468516829f136c29b414d8d221f62096c5730ec104a61d180fa824700d4451411f8b7e18da08cc2670ef904462bb875c80f7040403d410b829e0482083c0ff054503de13581c108c21e52076c2a30e76163a075c04103b5032e1cc80cb0775037e1f5809c818f15dc151877701fe04042ec4011912e0042062c581115616da05fc0ed00fa213a05cc55708de0882004c0090df502d62bb883c816715cc399409d89a6165204bc6630ce5023e0ab8312811309843914085852a1fbc17e4075854e08940f8406385ba0a8410b85a680bf0d541ac84f280bb031c04e80f28087098440f403381be03da013c0b50c12009c05a87b2804f102c1fe8261016a00cc1ad8043004e09d2019c40b07fa0984324835a804f02d41d4812308160ff4201840d056e098402f802700ba002c1ad8635115a160406a80590aba0d0401984fd0b9e12dc2da405f8bbe061a02ec0890015010e2c08854806710d41ea8359037100be1678832802b072443e85590939002600a82bd0011005e2178630802b002400a8009002e05443874017802e002401786db0df20c0c18686530caa18fc32387930d7a00cc37685cf0496010c0fb82af0dba15cc12b82a3054201d415d86d507d61f940498595050a129c0bf82150c5d010e0d282af0dba15cc12b82a103c20aec36a83eb0242165402184c1041500ce00686e7061a195435e86530c7e069436d85a3087602e444980330dd615a4047805d0de100ce36d83ad055e1b7414181b30ae6095c3ec82870ace1efa017c00900661b6a00bc017002a0022015c1110bcd005600686e704c2069415d82750daa022c05b80a302a2) (q (ReplayFast.packedGroup 6 0x5462bd82a502a2141c2da4169801a1b820a8c4dd0a0e0a94168839709ba0b5408f414d872223220a0c25d0df504f60fc841b06e500ee01d807d118d04e60658335042d04c615786d4825b05b436a412384ca239a064c331015e05cc06440b9817204aa065c1870196002a084c0ab1211027e154809e81f709d405380d4810b02140ee407780ee0e3a033c32500cd026e04d86d8801f003c36c407583ee01d202fc1f700bd00f601e86d881ef06a436c40f583ee13c2075c2090db1038e0fb84f281af07dc12a40d583ee0b02069c1a10db1034611681b480fb03e403e80fa819b0ad436c40c9815e22243f040c58c7e1d1c34185a703660662052c1ad014901ce1718072816f0b6c2d7401185b6004204fc2e3068102260e4855703e204f43ab408786060af41ad4085830a066a03cc2e305620c32039c3ab064101be12b82db0eed01b61f5806e804b0d341b0834b00da0092037c1570e9d01a62e982e080cf117418f833c80a70b6c034404d882e1692022c2390f45010e00a86da807f071c3f44039866602dc1d4402b8c3e1772013c25b0df9007e1548342802f011c0228257018d005600a8017004e007c0e2802b0df6010c1c28039032606940e881ad03561bc401f806709a20c6c37b82e9056e0bd40264039804e007c0e2802b038206cc00a80310da20ae437c826100721bac1ce80530df601bc46086f080df01bc08486f6807300e447840438062010c032c8bd0da1010e0138043007d016e35a86d0808700ac37d80650dba15dc1308027073a016c00a833f003e07040d980310da202140c981a5035a1c1c36c86f100e6010c26b845d09aa0b0c35d86c10e8e118c34782df0fd6169c23e84170a0213fc2ee875b0646175a032c2ad004d00ae00f81c1038a009c00b80310da20bb401580430e0e0bb401c86e7078e01e2015c089010e014c0138017003e0714176807905720ca415682b506b207d401586f710561714032878f00be0182044c02705da005c00f81c500f209840e087970a3e1bac38380391201021e01382ed002e007c0e2807900621b4445e802705da021c02980430e0e0422043c053004e00541768017003e071403c81c100621b4437b80cd0056010c383808580721ad2015c027002a0ae437c8261107600c4355802b0dba15cc46980890de101e614d8385063501be44a8874803f009c00f80c90529007e00b801e80d31e64096406785360aa437d84d10ded012e1e186d0807f0ae437c4027807e00c436886e104c2003437380010df60704487813104ea002c37281a500621b44370800d0dce000437d8027002a06b4383839500960b043d088e5010601e42f3404b872a009c130857b056615740be8359096e044c08c829101aa03140f785bc807f00c436886e100021bec13088ad001a1b9c0138017002a09a445a8059007e075c0d281ad0e0e09cc16087cf072a15ec2ae817d06b212dc1d382a70b3a0ca42da4017802a00c4368822f010e1b84000800d0df61b9c1308069004e021445688b5052a012c36a86f7001e016416182c102a21b64033806f013e1bc426784a3002e09d40c987070f9e057c1a4831d0e5211fa00bc57b04c2012c45a802701461abc487810f0722005c2ae846f0e2602e204fc1ad115d021e018801505721b4404386fb0dbe0904127809f04c220ea04fc2eb01ae050437584b9078a0a6a043c6df049e08bc04380d1013e1bc2068c6f90e961bda04fc2eb013e0a5a043c6f9049e1bdc27c82470db2134c36f82eb045e034c06b813902be021c0e081cf051e002c35286f11152122c1b785290d4e1af41b284f1090604b436e40878df21bdc3a586f1013e22d2034c1c1039e00e648784fa802b00c436881bb00d2146400a86e10002003437d86e7004e098411288b5115a012c01c800f058222bc3838273010e087c19640398dc2000437d826104460bf40dd87ec802b00c40dd820f0dd6032411180150ab6213401c886b10d21b444788289069d032617582e90dbe1fb2034c6f704961bdc0dd8261116a17cc0ec87070f9e01a43708001010a1bea034c6eb0376098445a85f303b206b437882230586080c36c812305d20bb403280690df60ae418a86f90a820044279836b058d00c601886d6813f1564038884c8063098401b86e100021bec3ca803b125a1c1c01880eb006e1b8404f80010df621343ca801d01a2002c06483c101e9034607186f1006e1b8400086fb03820342071c01d075a057c01b86e101c61b7404f839f00021bec4268795007611cc0a680f700de0d1c18e80ef0df215ec18283c1053d0536302800a81c7213401b86e100021bec14180e30095027e01b86e100021bec42687950076076c01b86e100021bec426879500760704005809f125500c601a80370dc2000437d801d075a03ac0af803104c21e540b8802506e9040e0b486d4806300dc37080010df600c41308794806300741d680eb02be00d4480833310de00c2078c04107010346135819f11161e5204cc5d701321c5a011c10301fe1d6a00ec6eb003a03443c2800b029a05bc32580f11259007600e814d0dc61bac0b7864b01e2008a0b7c01d0dd603441468818829b1bac06887fc81eb00ec0b880f8803b007437540ef894611742658573029a11d2066c1b10b7a19f42c081f4813700d40d34037806e1c1c06486e90ede) (ReplayFast.packedGroup 6 0x54200ec17303920742009c0250262004c188400580861b8400286d100130a74004400584ee001400e82a70fae05fa00ec043003a1b8413b86d103ee002200ec005000602bc3d983a7075202a402080c7025203541d58301023d001600e86e10dce003436880b10f9a005400282b30421001600e86e10dce003436880150db602c43e686eb0ad20acc36e8257058a01040028305006601cc05586e10dce003400e86d101620e9405f80790dee1bc41d5805901ae1fe43fe8273017604fc1da81cf036613d414585f9092102ae05887cd03aa08b40e94033808200540e681b505e6071405e4005800a02ac01940bd8756010404e81c70dc60772039c0b10f9a01ca04ec0b10f9a074c0e881cd034d021e00186d080e707540d381c902c6021c188401d8dc21b9c05e86e7017e01cc012861d075a007437086db0df21c1c078800f0082159c081809d0dee224c0b880db042102761f886f108ba135411b84a3013a1f6c35d86c70d821b0c349865d0d1e17f423a80d9063e13d40b781d706760b0c249830f122a05243e940f18aaa056407d4073802a1be40a286f711260b8c03980f1040e057c0c141458dc21bc426a82370dd61b6c1c4810307e20e6435d86c70cf619740208217043605141d5866b061e1b7416181590cf2075a10dc0410a3201f40da88c70e0e015c06b81de842f01042b48415039a06d40a282f30e9e0c3c13d83b106760d320dac04110b21ff205fc0bf0dc105c60b8837e80430b8c0108342817f000c05f411f85ba06d40dd81ce81b700940ac811f01b6074a108c025023e074c116821105fe04fc3fe41038206029c3fc40c7857e031a0d3c1a703920eac02c8087061507160af834680e7015c03940db845a06c402c408f8cae1b040478639046a08f205ac1a1039600dc0b28385038a1ba414a881504da02d401280da804300841864215834e0eaa039c1cd00e5084e0d581d2841f1d9c1a240b9872202e2106c66d071615e4151420985ae0b644398716840700940e940e584c2039400441fd830607420fac1a103960c6a0d7c03f0edd05fe057804106da00ca08fc02503a90086010817f06d60d6c25784b3023e07d2010c02102ff05ac1bb402187a60f3c08f802103a905ae0fc8021895e0dac1ad82fb0dce00840b48531095e01e40b5402186d612bc1ad82fb0dce0f4c03c853100421b440b5c1af0fe50086257835b0a5e14b41e186eb004206641c2816a82d305a43684021895e0d6c2988079035e076411581df02aa0ddc140817f019a038c11088430042002a0d7c1ad01c61dea0d5c1af035601620fcc2e305521d8a0fbc0eb0da107d60ea81d105aa050c1034141806201bc0a0835a816b06840e9404b80961baa037c18902e60d6a031c2db0c8e1d1c031806f018602d40f385d30d3904c60128740822b105405d820c815302a409883a681a3075406881d281ab045406a4179822a05e20f8c115065d07be08a833882270454089410f822a043a092c1250da9049e09386d483db0adc36a40a7814e1b520aac5a302a907a62d1843883af16f437d41d58b6a1bea0e9c5b90df507462db86fa839f16ec37d41cd85a21bea0e5c29b0df507260e686fa838310c437d41bb8a221bea0dac2f70df506c617c86fa835f0bc437d41ab85de1bea0d4c42f0df5069e0ea86fa834b0b9c37d41a185da1bea0ccc50d0df5060e0c186fa8323171437d418b8b7e1bea0c4c5830df505ce2c086fa82df147410d416d831606220aec1cb02dd048e2c482708217059c0384107835a1fca00fc24f003d0186128806081a715f406940ef842a0572075c0e50dc1034e27084be819f0b2408340cb859a1bea063c2fb06b502fe37380bd801a1b42058c29f0df5026e0ef827500421d1201ec0410fe600d636f8161019d00c615886fa805321442c7402585961bea00cc257002e042c063400f8dd6061c0f589170082085c4408025019607b4434400380621b6c01e86f7119e1be400786d3019a07f436a86e10dba0b1412b877b00061bc401480350dce210401e88cf0df207f436e80310db6095c2b980cd0dc20b1435d86470542078436086190c7e1b4c36a800f0dee1dec00186f1005200d437383f1063a0d741bb86fb0ace026c48d8723001605b404581b300320a2a04dc03d119e1be40fe86dd00621b6c12b80cd0dc20b1436986d5001e1bdc00186f10ab201c43a24035815e0cdc49c4029813600f437b88cf0df2003c36986d5019a1b840fe86dd00621b6c162825700061bc43bd82750ab21d14244803501d600a204dc03d0dee233c37c800f0da61b5406686e103fa1b7401886db058a095c00186f10ef6245c2348486803311a43bd83a1070e0ebc375839b024602c43e440038ae6132c07787150fb203b400c86bb0202191c05e8002801f1dec05f8605001602fc48b80350136220400740bf80621b6c13288cf01a6072437c86d30daa07f436e82570ae609d406680af0dc21b9c0b987370d76191c15081e1017d05ce16281fd0db905be15481e882db1d144448823001505ae18483208113022411940c58aae15dc0624151861a0aec1ad413385f61e2208fc51905520ddc4494079857201e205fc1c30321004e09980bf0026037203cc07902d5008e15082a303c6008a03cc16d00f20af408f407982a201e41ad416d906e01e6166830300f1))) (q (q (ReplayFast.packedGroup 6 0x18a017c005000207b43704007800a001c37c40298dee010c01486f9000a0004370824f000a1bc401786e7015e1ecc15686dd00221bac49a83a90e0e026a017c3c10dd601043f981850e0e245c2764029800a001e00082b90dc1001600380050199004e1e386d0800b00a40098005006e00bc00a86d1078e00ca015c25700560a2a019c6e70da20f1437588c506a2061c0d48285075204ac19581ee805f001c009802f0dce02bc019403783da001a019c0410ff2220436f81ae805f004c0208007000a0e7c1e086eb03d624bc01e40138052004c00380050de200bc37b81ed0da202ac0a984a3099e117437c804301be0fac2b982570d761b1c36187150d260c642fe8195032e1c0c08d80450412174c07680ff0bed00be00380ab00521be40038191049e07b400283eb00261b4437884d50ae6164c22e80430ace1aec0598387078e1b9c017818902e60d6c11d87d0805f1bc400280130da200a437c8043000e07b422e856707d613542b985930d7602cc1e386e7070e001c0f68005078a1bac01c87450aba00bc1ab835903de02e2017c17d02f6063439740298572001a009c6f100261bdc25184cf000a001c0f6803708ba1b6c2b382b90df2037c35d86c10d261a3c23b84750326065418e88630dce019c05980aa8027001c0208037049e06440098059010a06140b081990a72089c00381910332073c12788350a721fcc00282b90e0e017c071832902e6099a009c24f0322016418d40078dc2001c05a800500fe1bc40098029099e08dc02186d10df20a74036402982ae1bdc36881690086005437c80e501d61b9c26a807b07d601b405d808f0d8e1b0c11882350dba1a3c32e831902b21f2c01782c30bba17dc019866308ba00a408e812101fa024c04682ab1096175c0f08195036e17a2014c047009207fc193847c8027001c05a807f000a1bc401f84cf00521b9c05787b301aa0ea40ac82630df20c7413a801300f6064c450402980fe00fc11b80050de2133c00380b502ae0e7c02186f900f601b435d86c70d821b0c349865d0d1e17f4187827904fa0b3c01483c1001d00a6267845d0946226c23a8371032a019c2b88028807f010400380b500fe001437b8015007e1b9c057843d06fa22043d980d502f209bc2f980a104a605643f784fd03de01540058181024500fe00286f100fe001c37c84d5016a01ec36383190cba1aec32383eb008601040ab839f007e013c36e815900ba1bdc020887f00ab098c00a80410fe6077404280590e0e06e402a8057055605e404180f2809f15cc3358257058a0a8411f80cf046208d40f2810101320e8a01fc6f907d6005402181570116245c0978265033a061407e80f103b608bc0e181b90cd60c3c02786dc800f001c004c0090da1001e03f8007046e001437884cf016a055c020803f0dce02bc3d9843d123a0df401c88810566010c1d4859d0e261d140bc86dd063a09d438682c50326007418784a308f500fe378839f00860acc36e803f00bb2404007403f846e055c162830f0cb217f432a868d0f26194c349864704ae0f9c267845d08ee128c3818475032a065c4298045063e13dc38b80910419001e03986f7016a001402080070dce02bc21e843f110220dc0308178800f1bdc02080050f9a01cc00a82b3007e02d41cf80bd017e090c2f9805d0336001c182834f06f614cc29a81cf0b4207040f840bf808200543f980850e0e015402b817900f902f6020801500b217cc371813f01f101662f18084807f060c0fe81d50e1a050c2f9803f00b1017602081dd03b617cc383805d026e04d40e940b58b1a01fc00286f10dc21be4021801509aa02d436881f702b602ec18386dc81770b142b9813a816b001405380b50f6610f409283a6816b1b8437c8043014e1b9c1f283070dba01043d4866b045e077c383890109da1baa054c1b1055502260bb81c9031d01fe370808700130024021407b87d61652039c18b0ded00ce04488bc8027116c2ae4005800a0ae437c800503961bc4039807b039e02a405d80130dd6033415684d50dba15cc1e186e7016a1bdc05e8165070a06ec03f803306b501fe0c482fb072604cc03f810f07b102f60e581cf09ea0c6c1b18311064208bc1ed82fb06de164c1ad86c3003a17f42518526802702ec05480e100f61bc40028073002a072c0e985550aa615ac0c4817306b6033426a80130dce0fc42c986c105761a3c1dc83b7016a0b4c42d81eb0dee24c413a4013857e004a05ac24f004102a603d86f1000a01cc02181cb0da21d9c18d88c309aa0d9c37580a9055a1b7405a843d0dcd02d62b9856907120fc42c986bb0166117400e81d303120d8c1ad40a98ece1fe4093831080f7001403981cb06be06aa015c2a10546078c07780ff0055008e26a82570ae602541f885930d761b1c362864700f60c6415082a3028e07940f381e30e2e008c2fb8117063e174c0cb80e70bb501ce00281cd0dbe01cc05a81f480e701cc0708005039a1b7c065802503960374054831b025a0e1416e86eb055a044c1e186e702321c1c0ec81bf121e1ecc09540bb83da0012055c2ad0db902a603980e1039a009406e8005019606940d586eb03da044c1e186e702321c1c1264073839a00140e58073000a07340558025015206aa055c1cb034202d414940a982ea00ec368407385261d9c3684033857e) (ReplayFast.packedGroup 5 0x1141ac8355010e210c07a8032803701c400b801a804f072c0c480cb074a084a00bc37705720ddc0388017004e1b4200bc6db06ee0ab436e82db019a07b400386e70df20fc42b680730982164c35d8647002e1b1c18c8563012a0f0c09086eb01d200a201ec0b100aa0c0c0658311042a075200ec05500260e3200dc073008a004400d83690062072c066824d003a03d2018c18300620b8c01e804d028100760d5801c80e3001c37383c1078e1bac03886d080e7004401f400184be0002038c139000101b6069800080d31c8c0004067829a0002031c9070001018607b800080bf0294000405d91aa000202cc10b0001015e083800080ab0de4000405180a20002027c78b000101360a78000809702b4000404986ba0002023c071000101160b38000807f07ec000403d8402000201bc105000100ce0a58000805f068c000402d919a0002015c8870001008e468800080431d94000401f89c2000200dc487000100660cf8000802713ac0004011835a0002007c27f0015001e0f98000800b0324000c00506ee0334007839f000e00142b680130de200bc3ec86c70c061aec3a386470c7e000437084cf0086158c0088019004e0ab436886dd05b6095c151882d002e030c00d81010dd603040158667047206f41028625032e174a00cc0050ada004c37887d90d821a3c26784f908ba128c38a874b108e11d40cb8239012d0046021800f000e00142b680130de21f6400086e1099e007c15686dd0f7a004420a83510dd5003e01780070dce001400086e10086003c01080270da20064055401b8ada1fac2d3841509ea08a200cc09507e200142b680130de21f6436383190d76191c36082db0032008c00b8197064a00b400d40278ece0104084807d00161c1c1a94021800a158c2b680130de21f6435d874708ba1c543a5869f004e06540cb823900d1003e02186e7000e00142b680130de21f641e0801f078e003c368401f800a158c36185fd0d821a3c35d87470d26004c2b686f1099e13e422e84a311361d2438185250a46013409e40138dee00dc00980330dcd004e00982e3006e0aa400f80e1000a001c2b686f109aa00bc1f8804b0b26057416986bb0abe09143a38043004207e420a82ad09ea02dc36e401f806e1b44009809f02d6007a01bc377000900ce00982a900f2001417181f9003e05ac02f84af06260c3410c816510ae07a2014c1eb0e8e18fc16d81110c2a031408a40138de20014003802f09ae1b1c18c86bb0e8e191c01486d1078a0fac0a980010dc2010c2b18013055a1b7416d811b0aea005c0618121012600cc2b2845d00ee02ca009c029002500ce2b186dd04ae)) (q (ReplayFast.packedGroup 4 0x6a40034023805200c40008022801300ec0044005800a035201ec0a7001100de01b880a800f034400340038006002201cc3ab001100d602b8008806300240288006805b0e94004402980920022013c1b9000d00864658008803b245c004401b8042002200cc0410011005e00280d6801f001c00486f70092014400740098012003600286e080170ddc002c2b90df2001c00581ed001a1d9c0028017019a0ab400e86e702be0fc400d86f709a61b7437585730712164c36086190ff2200c3ef4017801a00140018019002d007600581cb0ece07b4012831106c6009c4054017800e002c37b82870036005c0af401b801607b404f82e30ff6083c1e7880a801b00dc37386d111ea003400581cb004a0d7c0d582030aa2017c037400d801a033400cc00700860ab402986dc801b002c00686f6802f0b8c16982450a8205ac1c18062801b001c025802d03f208ac0aa400b801600343758005120100360058041006a015a005c06500b60e4401c806701460004008804e800f005400386e700160ae4370800d0da201c400580170162007404e803d00560d6c01f81c9003201b403a80608017002c022805e8017005c014835b039201bc00d86e1000e1b9c00686d1008a0164105808902da01240054029802e062400386e700361b8400680710062) (ReplayFast.packedGroup 3 0xa80030062003c28c8001000a000c0058007016200a400d80350066087400b802b019600b2000c0030016001c008802904c60084000805d003a020401c82b30062003c28c803500be00cc00b80f500120b941ac8025006e0c5a003c0150006006428c8031001a00a400d8035000a00cc10e801f0026166c00b800700d60022006c00b000600340ac8263003208dc01881570566017437c808b01be1b1c32e8319061e19d416180fd0556009c00d4019802a003e00186f70062003c0118004801f002c0ac82630dee003c00e802f00c6006c00c80a1004e04340544031807a01a42ac80470e89001e005806f06b6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488235 : (runProg 6 (evenMask 217) (s2488235,get4 s2488235 0) p2488235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h30 h44 h58 h60 h64 h84 h90 h92 h94 h100 h116 h122 h123 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2488235 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1092,Z2367,Z3397⟩,⟨(R u65 Z422 65),Z1358,Z2573,Z3755⟩,⟨Z605,Z1603,Z2824,Z605⟩,⟨(R u1 Z827 1),(R u100 Z2055 100),(R u121 Z3142 121),(R u1 Z827 1)⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1165 71),(R Z2404 u39 39),Z3483⟩,⟨(R u90 Z472 90),(R Z1469 u30 30),(R Z2646 u123 123),Z3824⟩,⟨(R Z678 u30 30),Z1730,Z2875,(R Z678 u30 30)⟩,⟨(R u90 Z895 90),(R Z2142 u58 58),(R Z3205 u122 122),(R u90 Z895 90)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R u84 Z1213 84),(R u44 Z2446 44),Z3574⟩,⟨Z503,(R u94 Z1550 94),Z2753,Z3876⟩,⟨(R u71 Z749 71),(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2911 u116 116),(R u71 Z749 71)⟩,⟨(R u84 Z945 84),(R u44 Z2224 44),Z3293,(R u84 Z945 84)⟩⟩,⟨⟨(R u7 Z340 7),(R u121 (R u90 Z1265 90) 121),(R u57 Z2497 57),Z3632⟩,⟨Z546,Z1571,Z2784,(R (R Z4076 u60 60) u124 124)⟩,⟨Z790,(R u101 Z1932 101),(R u57 Z3011 57),Z790⟩,⟨Z1023,Z2335,Z3328,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u94 Z1122 94),Z2372,Z3427⟩,⟨Z436,Z1366,(R Z2592 u122 122),Z3763⟩,⟨Z626,(R Z1627 u30 30),Z2837,Z626⟩,⟨(R u65 Z849 65),(R u57 Z2067 57),(R u121 Z3150 121),(R u65 Z849 65)⟩⟩,⟨⟨Z87,(R u71 Z1172 71),Z2414,Z3505⟩,⟨Z479,(R u94 Z1476 94),(R u37 Z2712 37),Z3829⟩,⟨Z705,(R (R Z1735 u33 33) u36 36),(R Z2883 u64 64),Z705⟩,⟨(R u84 Z903 84),(R (R Z2167 u108 108) u122 122),(R Z3234 u64 64),(R u84 Z903 84)⟩⟩,⟨⟨Z267,(R u84 Z1220 84),Z2470,Z3591⟩,⟨Z522,Z1556,Z2762,Z3880⟩,⟨Z761,(R (R u100 Z1867 100) u116 116),(R u57 Z2924 57),Z761⟩,⟨(R u84 Z952 84),(R u37 Z2285 37),Z3304,(R u84 Z952 84)⟩⟩,⟨⟨(R u71 Z367 71),(R u121 Z1274 121),(R u121 Z2523 121),Z3661⟩,⟨(R u44 Z565 44),Z1584,Z2793,Z4138⟩,⟨Z797,(R u101 Z1937 101),(R u57 Z3015 57),Z797⟩,⟨(R Z1046 u5 5),Z2343,Z3336,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1137 7),Z2379,Z3446⟩,⟨Z447,Z1384,Z2616,Z3780⟩,⟨(R Z647 u69 69),(R Z1631 u64 64),Z2847,(R Z647 u69 69)⟩,⟨Z859,(R u121 Z2093 121),(R (R (R Z3181 u30 30) u58 58) u64 64),Z859⟩⟩,⟨⟨Z178,Z1184,Z2424,Z3525⟩,⟨(R u90 Z483 90),(R u94 (R u90 Z1532 90) 94),(R u101 Z2732 101),Z3837⟩,⟨(R u7 Z722 7),(R u100 Z1752 100),Z2889,(R u7 Z722 7)⟩,⟨(R u90 Z910 90),Z2196,Z3245,(R u90 Z910 90)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u84 Z1227 84),(R Z2483 u108 108),Z3613⟩,⟨Z529,Z1560,Z2767,(R (R Z3957 u60 60) u124 124)⟩,⟨Z770,(R u37 Z1885 37),(R u121 Z2939 121),Z770⟩,⟨(R u84 Z999 84),(R u101 Z2307 101),Z3318,(R u84 Z999 84)⟩⟩,⟨⟨Z386,(R u121 Z1280 121),(R Z2537 u97 97),Z3689⟩,⟨Z583,Z1589,Z2803,(R (R Z4155 u60 60) u124 124)⟩,⟨Z802,Z2025,(R u57 Z3111 57),Z802⟩,⟨(R Z1070 u69 69),Z2348,Z3359,(R Z1070 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1148 7),Z2388,Z3455⟩,⟨Z458,(R (R Z1391 u92 92) u123 123),(R (R Z2641 u116 116) u123 123),Z3792⟩,⟨(R Z673 u30 30),(R u94 Z1646 94),Z2859,(R Z673 u30 30)⟩,⟨(R (R Z885 u20 20) u26 26),(R u121 Z2106 121),(R u94 Z3194 94),(R (R Z885 u20 20) u26 26)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z1198,(R Z2434 u103 103),Z3534⟩,⟨Z488,(R u94 (R u90 Z1539 90) 94),(R u101 Z2740 101),Z3868⟩,⟨(R u71 Z742 71),(R Z1763 u97 97),(R Z2907 u116 116),(R u71 Z742 71)⟩,⟨Z935,(R (R Z2219 u108 108) u123 123),(R Z3260 u123 123),Z935⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z1250 57),(R Z2487 u108 108),Z3617⟩,⟨(R Z540 u67 67),Z1565,Z2773,(R (R Z4014 u60 60) u124 124)⟩,⟨Z775,(R u101 Z1901 101),(R u121 Z2943 121),Z775⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z2325,Z3322,(R (R (R u84 Z1018 84) u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z1342,Z2564,Z3710⟩,⟨(R (R Z597 u92 92) u108 108),Z1595,Z2811,(R (R Z4165 u60 60) u124 124)⟩,⟨Z808,(R u100 Z2048 100),(R u57 Z3124 57),Z808⟩,⟨Z1077,Z2359,Z3385,Z1077⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1100 u30 30),Z2368,Z3401⟩,⟨(R u65 Z424 65),Z1362,(R (R Z2588 u116 116) u122 122),Z3756⟩,⟨Z609,Z1606,(R Z2829 u39 39),Z609⟩,⟨Z833,(R u100 Z2056 100),(R u121 Z3143 121),Z833⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1167 71),Z2409,Z3495⟩,⟨(R u90 Z476 90),(R Z1470 u30 30),Z2648,Z3825⟩,⟨(R u94 Z688 94),Z1731,(R Z2880 u64 64),(R u94 Z688 94)⟩,⟨(R u90 Z899 90),Z2161,Z3211,(R u90 Z899 90)⟩⟩,⟨⟨Z247,(R u84 Z1215 84),(R Z2459 u64 64),Z3577⟩,⟨Z509,Z1553,Z2755,Z3877⟩,⟨(R u71 Z751 71),(R u100 Z1845 100),(R u57 Z2919 57),(R u71 Z751 71)⟩,⟨(R u84 Z947 84),(R u44 Z2227 44),Z3298,(R u84 Z947 84)⟩⟩,⟨⟨Z360,(R u121 (R u90 Z1268 90) 121),(R u57 Z2503 57),Z3635⟩,⟨(R u44 Z553 44),Z1572,Z2786,Z4077⟩,⟨Z791,(R u101 Z1933 101),(R u57 Z3012 57),Z791⟩,⟨Z1025,Z2339,Z3331,Z1025⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1125,Z2373,Z3434⟩,⟨Z440,Z1367,(R (R Z2593 u116 116) u122 122),Z3775⟩,⟨Z638,(R (R Z1628 u30 30) u64 64),Z2839,Z638⟩,⟨(R u65 Z851 65),(R u57 Z2070 57),Z3158,(R u65 Z851 65)⟩⟩,⟨⟨Z141,(R u71 Z1174 71),Z2415,Z3506⟩,⟨(R u90 Z480 90),Z1499,(R u37 Z2716 37),Z3830⟩,⟨(R u7 Z714 7),(R u100 Z1749 100),(R Z2885 u64 64),(R u7 Z714 7)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z2168 u122 122),(R Z3235 u64 64),(R u90 (R u84 Z904 84) 90)⟩⟩,⟨⟨(R Z270 u5 5),(R u84 Z1221 84),Z2476,Z3593⟩,⟨Z523,Z1557,Z2764,Z3881⟩,⟨Z764,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u57 Z2925 57),Z764⟩,⟨Z958,(R u37 Z2291 37),Z3306,Z958⟩⟩,⟨⟨(R u71 Z368 71),(R u121 Z1276 121),(R u121 Z2525 121),Z3663⟩,⟨Z567,Z1585,Z2796,(R (R Z4144 u60 60) u124 124)⟩,⟨Z799,(R u101 Z1939 101),Z3105,Z799⟩,⟨(R Z1049 u5 5),Z2345,Z3339,(R Z1049 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1139 7),Z2380,Z3449⟩,⟨Z451,(R Z1388 u92 92),Z2618,Z3784⟩,⟨(R Z649 u69 69),(R (R Z1632 u30 30) u64 64),Z2850,(R Z649 u69 69)⟩,⟨Z864,(R u121 Z2096 121),(R (R Z3183 u30 30) u58 58),Z864⟩⟩,⟨⟨(R u84 Z179 84),Z1191,Z2427,Z3528⟩,⟨Z484,(R u94 (R u90 Z1533 90) 94),(R u101 Z2734 101),Z3854⟩,⟨(R u71 Z736 71),(R u100 Z1753 100),Z2895,(R u71 Z736 71)⟩,⟨Z917,Z2211,Z3252,Z917⟩⟩,⟨⟨(R u71 Z320 71),Z1228,(R Z2484 u108 108),Z3614⟩,⟨Z531,Z1562,Z2768,Z3974⟩,⟨Z771,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2940 121),Z771⟩,⟨(R u84 Z1002 84),(R u101 Z2310 101),Z3319,(R u84 Z1002 84)⟩⟩,⟨⟨Z387,(R u94 (R u90 Z1331 90) 94),Z2541,Z3691⟩,⟨(R Z593 u92 92),Z1590,Z2804,Z4156⟩,⟨Z803,Z2031,(R u57 Z3112 57),Z803⟩,⟨(R Z1072 u69 69),Z2349,Z3373,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨Z61,Z1151,Z2392,Z3458⟩,⟨Z467,(R (R Z1392 u92 92) u123 123),(R (R Z2642 u116 116) u123 123),Z3801⟩,⟨(R Z675 u30 30),(R Z1657 u92 92),Z2862,(R Z675 u30 30)⟩,⟨(R u84 Z891 84),(R u121 Z2109 121),(R u94 Z3199 94),(R u84 Z891 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1202,Z2435,Z3540⟩,⟨Z493,(R u94 (R u90 Z1543 90) 94),(R u101 Z2742 101),Z3873⟩,⟨(R u71 Z745 71),Z1765,(R Z2908 u116 116),(R u71 Z745 71)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R Z2220 u108 108) u123 123),(R Z3262 u123 123),(R (R Z938 u3 3) u20 20)⟩⟩,⟨⟨Z334,(R u57 Z1251 57),Z2488,Z3618⟩,⟨(R Z541 u67 67),Z1566,Z2780,(R (R Z4047 u60 60) u124 124)⟩,⟨Z777,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2944 121),Z777⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z2329,Z3323,(R (R (R u84 Z1020 84) u92 92) u116 116)⟩⟩,⟨⟨Z410,Z1347,(R Z2565 u58 58),Z3716⟩,⟨(R (R Z598 u92 92) u108 108),Z1597,Z2813,(R (R Z4166 u60 60) u124 124)⟩,⟨(R u1 Z814 1),(R u100 Z2049 100),(R u121 Z3132 121),(R u1 Z814 1)⟩,⟨Z1079,Z2361,Z3386,Z1079⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1102 u30 30),Z2369,Z3424⟩,⟨(R u65 Z427 65),Z1363,(R (R Z2589 u116 116) u122 122),Z3757⟩,⟨(R Z621 u5 5),Z1611,Z2833,(R Z621 u5 5)⟩,⟨(R u65 Z840 65),Z2057,(R u121 Z3144 121),(R u65 Z840 65)⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1169 71),Z2411,Z3500⟩,⟨Z477,Z1473,Z2700,Z3826⟩,⟨(R u94 Z694 94),Z1732,(R Z2881 u64 64),(R u94 Z694 94)⟩,⟨(R u90 (R u84 Z901 84) 90),(R (R Z2164 u108 108) u122 122),(R Z3232 u64 64),(R u90 (R u84 Z901 84) 90)⟩⟩,⟨⟨Z261,Z1217,Z2463,Z3579⟩,⟨(R Z515 u3 3),Z1554,Z2758,Z3878⟩,⟨Z758,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u57 Z2921 57),Z758⟩,⟨(R u84 Z948 84),(R u44 Z2230 44),Z3299,(R u84 Z948 84)⟩⟩,⟨⟨(R u71 Z365 71),(R u121 (R u90 Z1270 90) 121),(R u121 Z2516 121),Z3641⟩,⟨(R u44 Z559 44),Z1579,Z2790,Z4133⟩,⟨Z794,(R u101 Z1934 101),(R u57 Z3013 57),Z794⟩,⟨Z1028,Z2341,Z3332,Z1028⟩⟩⟩,⟨⟨⟨Z35,Z1129,Z2374,Z3439⟩,⟨Z441,Z1378,Z2594,Z3776⟩,⟨Z641,(R (R Z1629 u30 30) u64 64),Z2841,Z641⟩,⟨(R u65 Z853 65),(R u57 Z2074 57),(R (R Z3179 u58 58) u64 64),(R u65 Z853 65)⟩⟩,⟨⟨Z152,(R u71 Z1175 71),Z2418,Z3519⟩,⟨Z481,(R u94 (R u90 Z1527 90) 94),Z2722,Z3833⟩,⟨(R u7 Z716 7),(R u100 Z1750 100),Z2887,(R u7 Z716 7)⟩,⟨(R u90 (R u84 Z905 84) 90),Z2170,(R Z3236 u64 64),(R u90 (R u84 Z905 84) 90)⟩⟩,⟨⟨(R Z298 u69 69),(R u84 Z1225 84),Z2477,Z3596⟩,⟨Z525,Z1558,Z2765,Z3882⟩,⟨Z768,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u57 Z2926 57),Z768⟩,⟨(R Z969 u67 67),(R u37 Z2294 37),Z3310,(R Z969 u67 67)⟩⟩,⟨⟨(R u71 Z369 71),(R u121 Z1277 121),(R u121 Z2529 121),Z3665⟩,⟨Z573,Z1586,Z2797,(R (R Z4150 u60 60) u124 124)⟩,⟨Z800,(R u101 Z1941 101),(R u57 Z3106 57),Z800⟩,⟨Z1060,Z2346,Z3351,Z1060⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1141 7),Z2382,Z3452⟩,⟨Z453,(R (R Z1389 u92 92) u123 123),Z2633,Z3786⟩,⟨Z652,(R u94 Z1636 94),(R Z2855 u103 103),Z652⟩,⟨Z871,(R u121 Z2100 121),(R (R (R Z3184 u30 30) u58 58) u64 64),Z871⟩⟩,⟨⟨(R u84 Z181 84),Z1196,(R Z2430 u103 103),Z3530⟩,⟨(R u90 Z485 90),(R u94 (R u90 Z1537 90) 94),(R u101 Z2736 101),Z3861⟩,⟨(R u71 Z739 71),(R u100 Z1754 100),Z2901,(R u71 Z739 71)⟩,⟨Z930,Z2214,(R Z3258 u123 123),Z930⟩⟩,⟨⟨(R u71 Z321 71),Z1232,Z2485,Z3615⟩,⟨Z535,Z1563,Z2771,(R (R Z3977 u60 60) u124 124)⟩,⟨Z772,(R u101 Z1891 101),(R u121 Z2941 121),Z772⟩,⟨(R u84 Z1008 84),(R u101 Z2316 101),Z3320,(R u84 Z1008 84)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R u90 Z1338 90) u92 92) u122 122),(R Z2562 u58 58),Z3703⟩,⟨(R (R Z595 u92 92) u108 108),Z1592,Z2806,(R (R Z4159 u60 60) u124 124)⟩,⟨Z804,(R (R Z2033 u36 36) u39 39),(R u57 Z3117 57),Z804⟩,⟨(R Z1075 u69 69),Z2356,Z3382,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1161 71),Z2394,Z3469⟩,⟨(R u90 Z469 90),Z1400,(R (R Z2644 u116 116) u123 123),Z3820⟩,⟨(R Z676 u30 30),Z1712,Z2865,(R Z676 u30 30)⟩,⟨(R u90 (R u84 Z892 84) 90),(R Z2112 u97 97),(R u94 Z3200 94),(R u90 (R u84 Z892 84) 90)⟩⟩,⟨⟨(R u100 Z185 100),(R Z1205 u20 20),(R u44 Z2440 44),Z3545⟩,⟨Z496,(R u94 (R u90 Z1544 90) 94),(R u101 Z2745 101),Z3874⟩,⟨(R u71 Z746 71),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2909,(R u71 Z746 71)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z2221 u108 108) u123 123),(R Z3263 u123 123),(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨(R u7 Z337 7),(R u57 Z1253 57),(R u57 Z2490 57),Z3619⟩,⟨(R Z544 u67 67),Z1568,Z2781,(R (R Z4062 u60 60) u124 124)⟩,⟨Z780,Z1905,(R (R (R u121 Z2945 121) u122 122) u123 123),Z780⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z2332,Z3325,(R (R (R u84 Z1021 84) u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z1348,(R Z2566 u58 58),Z3752⟩,⟨Z599,Z1598,Z2815,Z599⟩,⟨(R u1 Z817 1),Z2051,(R u121 Z3136 121),(R u1 Z817 1)⟩,⟨Z1080,Z2362,Z3388,Z1080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u94 Z1117 94),Z2370,Z3425⟩,⟨(R u65 Z428 65),Z1364,(R (R Z2591 u116 116) u122 122),Z3762⟩,⟨(R Z625 u5 5),Z1612,Z2834,(R Z625 u5 5)⟩,⟨(R u65 Z847 65),Z2064,(R u121 Z3149 121),(R u65 Z847 65)⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1171 71),Z2412,Z3501⟩,⟨(R u90 Z478 90),(R u94 Z1475 94),(R u37 Z2710 37),Z3827⟩,⟨(R u94 Z697 94),(R (R Z1734 u33 33) u36 36),Z2882,(R u94 Z697 94)⟩,⟨(R u84 Z902 84),(R (R Z2166 u108 108) u122 122),(R Z3233 u64 64),(R u84 Z902 84)⟩⟩,⟨⟨Z264,(R u84 Z1219 84),Z2465,Z3589⟩,⟨Z520,Z1555,Z2760,Z3879⟩,⟨Z759,(R (R u100 Z1866 100) u108 108),(R u57 Z2922 57),Z759⟩,⟨(R u84 Z950 84),(R u44 Z2236 44),Z3300,(R u84 Z950 84)⟩⟩,⟨⟨(R u71 Z366 71),(R u121 (R u90 Z1271 90) 121),(R u121 Z2519 121),Z3651⟩,⟨(R u44 Z564 44),Z1583,Z2791,(R (R Z4137 u60 60) u124 124)⟩,⟨Z795,(R u101 Z1936 101),(R u57 Z3014 57),Z795⟩,⟨Z1032,Z2342,Z3335,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u7 Z1135 7),Z2377,Z3443⟩,⟨Z444,Z1381,Z2615,Z3778⟩,⟨(R Z646 u69 69),(R (R Z1630 u30 30) u64 64),Z2843,(R Z646 u69 69)⟩,⟨(R u65 Z856 65),(R Z2086 u33 33),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u65 Z856 65)⟩⟩,⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z1182,Z2420,Z3524⟩,⟨(R u90 Z482 90),(R u94 (R u90 Z1531 90) 94),(R u101 Z2729 101),Z3835⟩,⟨(R u7 Z719 7),(R u100 Z1751 100),Z2888,(R u7 Z719 7)⟩,⟨(R u84 Z906 84),(R u44 Z2174 44),Z3237,(R u84 Z906 84)⟩⟩,⟨⟨(R u7 Z304 7),(R u84 Z1226 84),(R Z2482 u108 108),Z3610⟩,⟨Z526,Z1559,Z2766,Z3886⟩,⟨Z769,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R u57 Z2929 57) u58 58),Z769⟩,⟨(R u84 Z997 84),(R u101 Z2304 101),(R Z3316 u124 124),(R u84 Z997 84)⟩⟩,⟨⟨(R u71 Z370 71),(R u121 Z1279 121),(R u121 Z2532 121),Z3670⟩,⟨Z577,Z1588,Z2798,Z4153⟩,⟨Z801,Z2011,(R u57 Z3110 57),Z801⟩,⟨Z1067,Z2347,Z3352,Z1067⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u7 Z1145 7),Z2385,Z3454⟩,⟨Z455,(R (R Z1390 u92 92) u123 123),Z2636,Z3789⟩,⟨Z654,Z1641,(R Z2858 u103 103),Z654⟩,⟨Z883,(R u121 Z2102 121),(R u94 Z3193 94),Z883⟩⟩,⟨⟨(R u100 Z182 100),Z1197,(R Z2432 u103 103),Z3531⟩,⟨(R u90 Z486 90),(R u94 (R u90 Z1538 90) 94),(R u101 Z2738 101),Z3866⟩,⟨(R u71 Z740 71),Z1758,(R Z2906 u116 116),(R u71 Z740 71)⟩,⟨Z932,(R (R Z2217 u108 108) u123 123),(R Z3259 u123 123),Z932⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1248 57),(R Z2486 u108 108),Z3616⟩,⟨Z538,Z1564,Z2772,Z4011⟩,⟨Z774,(R u101 Z1892 101),(R u121 Z2942 121),Z774⟩,⟨(R (R u84 Z1017 84) u92 92),(R u101 Z2317 101),Z3321,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u1 Z396 1),Z1341,(R Z2563 u58 58),Z3708⟩,⟨(R (R Z596 u92 92) u108 108),Z1594,Z2807,(R (R Z4162 u60 60) u124 124)⟩,⟨Z805,(R (R Z2034 u36 36) u39 39),(R u57 Z3118 57),Z805⟩,⟨Z1076,Z2358,Z3384,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1163 71),Z2401,Z3477⟩,⟨Z470,Z1447,(R (R Z2645 u116 116) u123 123),Z3823⟩,⟨(R Z677 u30 30),Z1729,Z2869,(R Z677 u30 30)⟩,⟨(R u84 Z894 84),Z2117,(R u94 Z3204 94),(R u84 Z894 84)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R u84 Z1209 84),(R u44 Z2442 44),Z3572⟩,⟨Z499,(R u94 (R u90 Z1545 90) 94),Z2748,Z3875⟩,⟨(R u71 Z748 71),(R u100 Z1799 100),(R Z2910 u116 116),(R u71 Z748 71)⟩,⟨(R u84 Z944 84),(R Z2222 u123 123),Z3292,(R u84 Z944 84)⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1254 57),(R u57 Z2493 57),Z3620⟩,⟨(R Z545 u67 67),Z1569,Z2783,Z4070⟩,⟨Z788,(R u37 Z1906 37),(R u57 Z3010 57),Z788⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z2333,Z3327,(R (R (R u84 Z1022 84) u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z1355,(R Z2567 u58 58),Z3754⟩,⟨Z602,Z1600,Z2817,Z602⟩,⟨(R u1 Z823 1),(R u100 Z2054 100),(R u121 Z3137 121),(R u1 Z823 1)⟩,⟨Z1088,Z2366,Z3390,Z1088⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488235 ok2488235)
