import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2481078 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435874311) (lf 57349) (lf 57349)) (lf 99517145063557) (lf 140200551866551) (lf 15906480301)) (node (node (lf 918820095555379332) (lf 12080611380) (lf 918820095555379332) (lf 918820095555379332)) (lf 26941055131685) (lf 1794255) (lf 8523849851)) (node (node (lf 10671546515) (lf 1015887) (lf 10671546515) (lf 10671546515)) (lf 1466419) (lf 6376087579) (lf 3195163)) (node (lf 4228128799) (lf 9224227824150620029098) (lf 1153045214430625952) (lf 3473749))) (node (node (node (lf 1089541) (lf 117658213859356) (lf 1089541) (lf 1089541)) (lf 56628540203047) (lf 11806208975238779502624) (lf 9372022478413690945710)) (node (node (lf 1433759) (lf 12482797626) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 14832738445) (lf 1711436586065559612)) (node (node (lf 10067542152) (lf 126458870415456) (lf 10067542152) (lf 10067542152)) (lf 12550824099) (lf 68725987057749) (lf 3326247)) (node (lf 53330676293663) (lf 35738221977645) (lf 130307497435301) (lf 3260783))) (node (node (node (lf 11074183301) (lf 117659019165736) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 1614019) (lf 140753327751344)) (node (node (lf 14027202705) (lf 117660629778496) (lf 14027202705) (lf 14027202705)) (lf 16040468655) (lf 1843409) (lf 17249067233)) (node (lf 981886983952629915) (lf 1098981675319459988) (lf 1826911) (lf 3375413)) (node (lf 123708011454621) (lf 106115557138605) (lf 1071983720075411622) (lf 3506557))) (node (node (node (lf 11342520453) (lf 123156845821996) (lf 11342520453) (lf 11342520453)) (lf 10994736874783114616866) (lf 114362498449544) (lf 2056419)) (node (node (lf 46731190509573) (lf 15435874371) (lf 46731190509573) (lf 46731190509573)) (lf 106114751783085) (lf 12544200348022960848916) (lf 3482023)) (node (lf 121506572230797) (lf 1107989974220062870) (lf 9371950412022486253726) (lf 3375425)) (node (lf 29139809902627) (lf 69823350956063) (lf 16846266603) (lf 12214919222)))) (node (node (node (node (lf 286739) (lf 17046683655) (lf 286739) (lf 286739)) (lf 125906229502117) (lf 140200551833759) (lf 69826438324327)) (node (node (lf 385041) (lf 12214362166) (lf 385041) (lf 385041)) (lf 90673421238059478307602444) (lf 1053962173398220994) (lf 8523833451)) (node (node (lf 14429708439) (lf 14362001492) (lf 14429708439) (lf 14429708439)) (lf 3557187603) (lf 16846135515) (lf 3391773)) (node (lf 10805829787) (lf 9224227823600260169882) (lf 15772459235) (lf 3244383))) (node (node (node (lf 4630585349) (lf 10469998620) (lf 4630585349) (lf 4630585349)) (lf 100616656707747) (lf 141300197744829) (lf 17248936145)) (node (node (lf 1187857) (lf 12482936890) (lf 1187857) (lf 1187857)) (lf 8707709976289488437388) (lf 778319) (lf 1720444884832075870)) (node (node (lf 32437673631771) (lf 15301836900) (lf 32437673631771) (lf 32437673631771)) (lf 1387141674136125476) (lf 68725987057693) (lf 3162411)) (node (lf 10625756950164884652048) (lf 68723839311917) (lf 1099004218327990436) (lf 3482023))) (node (node (node (lf 1105927) (lf 11275305000) (lf 1105927) (lf 1105927)) (lf 97318121824393) (lf 1613893) (lf 811059)) (node (node (lf 1812127763) (lf 12885917760) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 1728595) (lf 141304291655872)) (node (lf 51129505521691) (lf 1396149973036711974) (lf 105784551419033653416149022) (lf 3506485)) (node (lf 123708011454609) (lf 864795044787683484) (lf 843877) (lf 3408255))) (node (node (node (lf 1187977) (lf 139649520484396) (lf 1187977) (lf 1187977)) (lf 129204361732267) (lf 647245) (lf 1859763)) (node (node (lf 10537312403) (lf 17046683715) (lf 10537312403) (lf 10537312403)) (lf 12953460911) (lf 135804116066455) (lf 3162383)) (node (lf 103914386137229) (lf 34638576050203) (lf 6510321697) (lf 3522881)) (node (lf 55528894308389) (lf 69823216672799) (lf 68726792478765) (lf 12886007872)))) (node (node (node (node (lf 1335429) (lf 98966515908636) (lf 1335429) (lf 1335429)) (lf 8412526040113757855906) (lf 9371810785588751483038) (lf 17114718443)) (node (node (lf 647199) (lf 12214501430) (lf 647199) (lf 647199)) (lf 103915460059301) (lf 100344827939109294114897932) (lf 17114816731)) (node (node (lf 118209782210711) (lf 1015892) (lf 118209782210711) (lf 118209782210711)) (lf 3959840803) (lf 14967070875) (lf 3522845)) (node (lf 12819095707) (lf 35738222026781) (lf 15772442787) (lf 3408225))) (node (node (node (lf 4630683653) (lf 100066832859176) (lf 4630683653) (lf 4630683653)) (lf 127005875314855) (lf 1153027620231151792) (lf 17248919729)) (node (node (lf 3288604689) (lf 126456320278586) (lf 3288604689) (lf 3288604689)) (lf 7449485359) (lf 1827023) (lf 141304358756543)) (node (node (lf 10404368998033204142098) (lf 17046683772) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387141674136010772) (lf 68725718491165) (lf 3375405)) (node (lf 12953329823) (lf 68723570810909) (lf 6913024039) (lf 3252619))) (node (node (node (lf 1122439) (lf 102266124582956) (lf 1122439) (lf 1122439)) (lf 92919873962120) (lf 15369543813) (lf 2056437)) (node (node (lf 14161191059) (lf 688195) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 14698602707) (lf 3219847)) (node (lf 85837127663781805736280084) (lf 105015642841255) (lf 140202833862871) (lf 3424567)) (node (lf 2886000675) (lf 35738356244535) (lf 1925227) (lf 10470088732))) (node (node (node (lf 24740957888517) (lf 13087703092) (lf 24740957888517) (lf 24740957888517)) (lf 102816082649251) (lf 876623) (lf 16443539636)) (node (node (lf 12147990677) (lf 14362001487) (lf 12147990677) (lf 12147990677)) (lf 106114751766673) (lf 1108003719927611542) (lf 3293455)) (node (lf 6936696433977169445004) (lf 94905178124558541550665754) (lf 123710025212065) (lf 3244363)) (node (lf 99517145063587) (lf 140200686117051) (lf 13429788191944845590604) (lf 688135)))) (node (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 35738356260913) (lf 17114718383)) (node (node (lf 1433745) (lf 126456051843126) (lf 1433745) (lf 1433745)) (lf 130303739125901) (lf 14832738501) (lf 1144052309766652090)) (node (node (lf 10805747849) (lf 126458199326806) (lf 10805747849) (lf 10805747849)) (lf 12148170899) (lf 1810525) (lf 3211559)) (node (lf 14966841503) (lf 68723570860085) (lf 7315693605) (lf 3457381))) (node (node (node (lf 13221568645) (lf 13087604776) (lf 13221568645) (lf 13221568645)) (lf 6715398561535624495238) (lf 1153027620096835744) (lf 140753462198448)) (node (node (lf 10805715081) (lf 13087801408) (lf 10805715081) (lf 10805715081)) (lf 7449600047) (lf 15101206733) (lf 9445881521099733975230)) (node (lf 120409073885339) (lf 1098981675319574692) (lf 123160135155916) (lf 3178801)) (node (lf 12953329821) (lf 106115557187741) (lf 131407143297191) (lf 3375485))) (node (node (node (lf 1122313) (lf 11543371820) (lf 1122313) (lf 1122313)) (lf 32438747504683) (lf 8486466157489704943750) (lf 2056439)) (node (node (lf 1220629) (lf 15033172035) (lf 1220629) (lf 1220629)) (lf 35737416605713) (lf 5704933397) (lf 3293443)) (node (lf 88521223397517) (lf 855784546461073558) (lf 140202699612319) (lf 3391803)) (node (lf 11476983971) (lf 35738356211759) (lf 7449960547) (lf 11543830572))) (node (node (node (lf 95118293049477) (lf 117659824472116) (lf 95118293049477) (lf 95118293049477)) (lf 1053937981860438178) (lf 1695949) (lf 16577781975)) (node (node (lf 1237015) (lf 15301640271) (lf 1237015) (lf 1237015)) (lf 12953460905) (lf 794709) (lf 3162391)) (node (lf 8117414157133615890572) (lf 138001528610971) (lf 1013431976714698912) (lf 3211601)) (node (lf 125906229436579) (lf 140200686117039) (lf 15906726061) (lf 15033171975))))) (node (node (node (node (node (lf 155653) (lf 15436144742) (lf 155653) (lf 155653)) (lf 125906229469349) (lf 140200551866543) (lf 130307497500845)) (node (node (lf 918828891648401540) (lf 139650057355316) (lf 918828891648401540) (lf 918828891648401540)) (lf 59926672416811) (lf 1794243) (lf 8389615723)) (node (node (lf 12282159251) (lf 1695868) (lf 12282159251) (lf 12282159251)) (lf 3691421747) (lf 6107586587) (lf 3244315)) (node (lf 6375612447) (lf 9224227824150620029082) (lf 6913040483) (lf 3490133))) (node (node (node (lf 872488965) (lf 123155772080156) (lf 872488965) (lf 872488965)) (lf 88858040197222780681601030) (lf 1441187619047604256) (lf 17248936173)) (node (node (lf 1695903) (lf 13087752250) (lf 1695903) (lf 1695903)) (lf 8707655931444491223180) (lf 15906480269) (lf 14020088513050138345532)) (node (node (lf 10738647176) (lf 15033401440) (lf 10738647176) (lf 10738647176)) (lf 12550824083) (lf 53332555767837) (lf 3408169)) (node (lf 35736342732817) (lf 35738221977629) (lf 1099008066820260036) (lf 3285391))) (node (node (node (lf 13221666949) (lf 123156577386536) (lf 13221666949) (lf 13221666949)) (lf 26940786663461) (lf 1630403) (lf 1007715)) (node (node (lf 7674638256168252833928) (lf 123158187999296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745452199) (lf 15101206673) (lf 17249067201)) (node (lf 981886983952621714) (lf 1499191) (lf 69825498701855) (lf 3391797)) (node (lf 12953329809) (lf 106115557138589) (lf 1108012517094375590) (lf 3539325))) (node (node (node (lf 1122437) (lf 125355869110316) (lf 1122437) (lf 1122437)) (lf 10994736881380318601250) (lf 13289160840) (lf 2056403)) (node (node (lf 46732801187861) (lf 15436636262) (lf 46732801187861) (lf 46732801187861)) (lf 11879702701) (lf 1761367) (lf 3514795)) (node (lf 121508719730843) (lf 9076653868811560468630) (lf 1843297) (lf 3408193)) (node (lf 29140078338083) (lf 69823216705591) (lf 16040943787) (lf 12482723847)))) (node (node (node (node (lf 9518817198302440767492) (lf 17046757502) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565637) (lf 7084410014100092207262) (lf 69826438291503)) (node (node (lf 647185) (lf 13087719478) (lf 647185) (lf 647185)) (lf 97318390292645) (lf 6241755205) (lf 8523833435)) (node (node (lf 14429905047) (lf 15033172052) (lf 14429905047) (lf 14429905047)) (lf 3959873587) (lf 14832853147) (lf 3440925)) (node (lf 10805829783) (lf 1548349) (lf 15369789603) (lf 3277151))) (node (node (node (lf 2483134469) (lf 139648446742556) (lf 2483134469) (lf 2483134469)) (lf 127004935774371) (lf 141300197744817) (lf 17248936113)) (node (node (lf 2214731785) (lf 117660227125306) (lf 2214731785) (lf 2214731785)) (lf 1433647) (lf 909391) (lf 1720444884832075838)) (node (node (lf 32437539397651) (lf 139653278580836) (lf 32437539397651) (lf 32437539397651)) (lf 1387141674136125460) (lf 68725718556749) (lf 3195179)) (node (lf 10625756967207516225552) (lf 68723839311901) (lf 1099008066820014244) (lf 3359091))) (node (node (node (lf 73735) (lf 139649252048936) (lf 73735) (lf 73735)) (lf 792726454291169416) (lf 46734412128261) (lf 679987)) (node (node (lf 10134659219) (lf 139650862661696) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 5839167571) (lf 3162371)) (node (lf 51129237069837) (lf 1396149973036711958) (lf 123710025195735) (lf 3522869)) (node (lf 1335331) (lf 864795044787617948) (lf 6913040425) (lf 3441023))) (node (node (node (lf 11342585993) (lf 100067638165556) (lf 11342585993) (lf 11342585993)) (lf 102815948431523) (lf 745549) (lf 1728691)) (node (node (lf 12147925139) (lf 17047249022) (lf 12147925139) (lf 12147925139)) (lf 106114751766697) (lf 1108007568553951430) (lf 3211535)) (node (lf 121506572181645) (lf 67623924883483) (lf 12986944728738600452128) (lf 3547567)) (node (lf 29140078338053) (lf 106115691405495) (lf 68726792429613) (lf 1597575)))) (node (node (node (node (lf 1597573) (lf 100066027552796) (lf 1597573) (lf 1597573)) (lf 8412526037914533249156) (lf 9371810785588483047582) (lf 16040943791)) (node (node (lf 647215) (lf 117659958689846) (lf 647215) (lf 647215)) (lf 95119232770189) (lf 14027432133) (lf 17114816699)) (node (node (lf 7896026205551422750854) (lf 17046683732) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282405043) (lf 14698569883) (lf 3178785)) (node (lf 14966579355) (lf 68723839311931) (lf 1876069) (lf 3514795))) (node (node (node (lf 4630814725) (lf 102265856147496) (lf 4630814725) (lf 4630814725)) (lf 127005338427555) (lf 1153027620231151776) (lf 15906513073)) (node (node (lf 82209907429036952849055752) (lf 12483264570) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3154468903) (lf 1958095) (lf 140203773386943)) (node (lf 10404369013426501148690) (lf 103915996881045) (lf 105180088500219139439820828) (lf 3391789)) (node (lf 15100813471) (lf 68723570745373) (lf 7449927719) (lf 3449251))) (node (node (node (lf 1237127) (lf 105564659515436) (lf 1237127) (lf 1237127)) (lf 96768366002312) (lf 1026932878448541828) (lf 2007267)) (node (node (lf 10403111059) (lf 1597524) (lf 10403111059) (lf 10403111059)) (lf 35737416622125) (lf 14430134419) (lf 3227907)) (node (lf 85837127663780156267462668) (lf 100617327796375) (lf 123710025162911) (lf 3473719)) (node (lf 6644097059) (lf 35738356244527) (lf 7449976939) (lf 11274616839))) (node (node (node (lf 95117487743109) (lf 12080242740) (lf 95117487743109) (lf 95117487743109)) (lf 129205167055019) (lf 745539) (lf 17114783975)) (node (node (lf 12147925125) (lf 14362992726) (lf 12147925125) (lf 12147925125)) (lf 12953460909) (lf 1108007568553853078) (lf 3326223)) (node (lf 8117414157133615939732) (lf 94905178115550791936065562) (lf 141302345490593) (lf 3260747)) (node (lf 125905424130211) (lf 106115691372719) (lf 13429720636300764741676) (lf 1106004)))) (node (node (node (node (lf 1597587) (lf 10469629980) (lf 1597587) (lf 1597587)) (lf 30239724216359) (lf 11806208975238779502624) (lf 140203773485287)) (node (node (lf 1695889) (lf 12214829110) (lf 1695889) (lf 1695889)) (lf 103915728511141) (lf 15906480325) (lf 68727732019293)) (node (node (lf 87970997764232) (lf 14362312790) (lf 87970997764232) (lf 87970997764232)) (lf 12550856883) (lf 68725987057755) (lf 3227943)) (node (lf 8191210140627843104918) (lf 33539064438813) (lf 6778560549) (lf 3457383))) (node (node (node (lf 10000375941) (lf 11274936360) (lf 10000375941) (lf 10000375941)) (lf 8486285992611741450374) (lf 565315) (lf 130857723101360)) (node (node (lf 14026940553) (lf 12885549120) (lf 14026940553) (lf 14026940553)) (lf 11879702699) (lf 1712333) (lf 9445881521099197104318)) (node (lf 102815008776339) (lf 1098981675319574676) (lf 123160135155868) (lf 3244337)) (node (lf 15100813469) (lf 103916399665325) (lf 135805189808295) (lf 3391869))) (node (node (node (lf 22541129293829) (lf 13892943916) (lf 22541129293829) (lf 22541129293829)) (lf 32438613270563) (lf 14027382981) (lf 2023651)) (node (node (lf 29139004465171) (lf 15033983072) (lf 29139004465171) (lf 29139004465171)) (lf 35737416572945) (lf 6241820741) (lf 3350935)) (node (lf 121506840682651) (lf 1107989974220161190) (lf 140202699579551) (lf 3440955)) (node (lf 12013854883) (lf 35738356211743) (lf 7449960491) (lf 12080021511))) (node (node (node (lf 112710479093893) (lf 123157382692916) (lf 112710479093893) (lf 112710479093893)) (lf 1053944579064430763) (lf 1679555) (lf 16577781943)) (node (node (lf 47832446984211) (lf 15302516836) (lf 47832446984211) (lf 47832446984211)) (lf 11879653521) (lf 1794139) (lf 3211543)) (node (lf 1302559) (lf 102816351084699) (lf 1153045214564941984) (lf 3195219)) (node (lf 99517413531813) (lf 140200686117023) (lf 130307900350637) (lf 15033491552))))) (node (node (node (node (node (lf 286725) (lf 1015815) (lf 286725) (lf 286725)) (lf 125905424130181) (lf 140200551866527) (lf 1067481769849749676)) (node (node (lf 918828892453707908) (lf 102266795671606) (lf 918828892453707908) (lf 918828892453707908)) (lf 59926403964965) (lf 1925315) (lf 8389615707)) (node (node (lf 14429642899) (lf 17046683727) (lf 14429642899) (lf 14429642899)) (lf 3959857203) (lf 14967087323) (lf 3277083)) (node (lf 2080595991) (lf 9224227824150619963546) (lf 7181475939) (lf 3277149))) (node (node (node (lf 1409359877) (lf 125354795368476) (lf 1409359877) (lf 1409359877)) (lf 88859811084653856798556166) (lf 1441187618913386528) (lf 16040960209)) (node (node (lf 1695919) (lf 12482895930) (lf 1695919) (lf 1695919)) (lf 8707709976289488486540) (lf 8707854109071898083468) (lf 1711436585126035516)) (node (node (lf 10738630792) (lf 139653010145376) (lf 10738630792) (lf 10738630792)) (lf 1482805) (lf 68725987057741) (lf 3457321)) (node (lf 53330676293661) (lf 68723839311925) (lf 1099008066820260004) (lf 3309935))) (node (node (node (lf 13221798021) (lf 125355600674856) (lf 13221798021) (lf 13221798021)) (lf 3288670247) (lf 1728707) (lf 1007699)) (node (node (lf 1543675923) (lf 125357211287616) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 1712273) (lf 141304358772929)) (node (lf 1286173) (lf 30239992635415) (lf 69825364451415) (lf 3424565)) (node (lf 15100813457) (lf 106115557073053) (lf 1108016365720617126) (lf 3359103))) (node (node (node (lf 11342520453) (lf 126455380754476) (lf 11342520453) (lf 11342520453)) (lf 96218878664867) (lf 13960265864) (lf 2056371)) (node (node (lf 46732801122309) (lf 1015875) (lf 46732801122309) (lf 46732801122309)) (lf 106114751783081) (lf 5839151127) (lf 3547567)) (node (lf 88521223348365) (lf 1531963) (lf 6510338141) (lf 3440961)) (node (lf 29140078370853) (lf 69823216705583) (lf 9224444023324234498218) (lf 12483354682)))) (node (node (node (node (lf 1106053) (lf 92369446043676) (lf 1106053) (lf 1106053)) (lf 125906229436549) (lf 9371810785588751548590) (lf 13503516619794991923246)) (node (node (lf 385031) (lf 12214460470) (lf 385031) (lf 385031)) (lf 103915728511147) (lf 7315497029) (lf 8523833403)) (node (node (lf 100615985488019) (lf 15301640276) (lf 100615985488019) (lf 100615985488019)) (lf 3691405347) (lf 14967070931) (lf 3473693)) (node (lf 12819112095) (lf 35738222026805) (lf 15772475619) (lf 3318163))) (node (node (node (lf 4630618117) (lf 94569274638376) (lf 4630618117) (lf 4630618117)) (lf 100617059377319) (lf 141300197744801) (lf 16040730801)) (node (node (lf 3288473609) (lf 123157785346106) (lf 3288473609) (lf 3288473609)) (lf 3288719403) (lf 1712335) (lf 1720444884831944766)) (node (node (lf 50031738724379) (lf 15436054630) (lf 50031738724379) (lf 50031738724379)) (lf 1387137825643986964) (lf 51132995575837) (lf 3260715)) (node (lf 10805829789) (lf 33538661785629) (lf 1892455) (lf 3391859))) (node (node (node (lf 188423) (lf 98967589650476) (lf 188423) (lf 188423)) (lf 96768366002340) (lf 15369609413) (lf 1666398938913718322)) (node (node (lf 10403094675) (lf 1597519) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 5704933395) (lf 3187075)) (node (lf 51131384569883) (lf 1396146124410372118) (lf 140202833862875) (lf 3359031)) (node (lf 2617548835) (lf 851282596235411612) (lf 843817) (lf 3473791))) (node (node (node (lf 1384585) (lf 102266661453876) (lf 1384585) (lf 1384585)) (lf 129204227498147) (lf 876621) (lf 9224480056518695862450)) (node (node (lf 99516339626131) (lf 688207) (lf 99516339626131) (lf 99516339626131)) (lf 97318390276241) (lf 999917328870719638) (lf 3244303)) (node (lf 121508719730837) (lf 94902964506261946789871642) (lf 123710025212113) (lf 3162443)) (node (lf 55528894341157) (lf 106115691405487) (lf 59930162339885) (lf 1105999)))) (node (node (node (node (lf 1204359) (lf 102265050841116) (lf 1204359) (lf 1204359)) (lf 8412526040113556504708) (lf 9371806279240076607646) (lf 17114718439)) (node (node (lf 9961593105864873607174) (lf 123157516910646) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739125925) (lf 14832771277) (lf 16846250171)) (node (node (lf 10805764245) (lf 123159664394326) (lf 10805764245) (lf 10805764245)) (lf 12550840499) (lf 16846119067) (lf 3277089)) (node (lf 12819095703) (lf 33539064504365) (lf 7315693667) (lf 3391845))) (node (node (node (lf 10000343173) (lf 105564391079976) (lf 10000343173) (lf 10000343173)) (lf 127005875298467) (lf 9445602264933595480224) (lf 17248690353)) (node (node (lf 10805715085) (lf 139650460008506) (lf 10805715085) (lf 10805715085)) (lf 7449468971) (lf 1712209) (lf 9445881521099734106334)) (node (lf 102815008792731) (lf 134702322458773) (lf 123709890977949) (lf 3440941)) (node (lf 123708011454623) (lf 106115557187765) (lf 13208364209366475784230) (lf 3187075))) (node (node (node (lf 1368199) (lf 11543273516) (lf 1368199) (lf 1368199)) (lf 96768365985928) (lf 1630279) (lf 2007251)) (node (node (lf 14161207443) (lf 14362001475) (lf 14161207443) (lf 14161207443)) (lf 35737416622121) (lf 14698569875) (lf 3252619)) (node (lf 85837127663781805736230924) (lf 105015642742935) (lf 140202833862815) (lf 3522871)) (node (lf 11208532131) (lf 35738356244511) (lf 7315742819) (lf 11275395112))) (node (node (node (lf 95118293082253) (lf 13893009460) (lf 95118293082253) (lf 95118293082253)) (lf 129205167022243) (lf 876635) (lf 17114783959)) (node (node (lf 99516339626117) (lf 15033172047) (lf 99516339626117) (lf 99516339626117)) (lf 11879686289) (lf 712789) (lf 3490065)) (node (lf 8117414157133615939724) (lf 105016045559963) (lf 141302345474257) (lf 3342667)) (node (lf 99517413499043) (lf 106115691372703) (lf 13429788191944845393964) (lf 14362001415)))) (node (node (node (node (lf 1597603) (lf 13892812828) (lf 1597603) (lf 1597603)) (lf 56628540153895) (lf 1441187619047702576) (lf 131407411994799)) (node (node (lf 1302663) (lf 139650191573046) (lf 1302663) (lf 1302663)) (lf 130303739076749) (lf 13758931085) (lf 1711436586065690716)) (node (node (lf 87970997764232) (lf 139652339056726) (lf 87970997764232) (lf 87970997764232)) (lf 12282388643) (lf 68725718605909) (lf 3260711)) (node (lf 1318945) (lf 68723570860077) (lf 13134568224772871192612) (lf 3178861))) (node (node (node (lf 11074117765) (lf 13892911144) (lf 11074117765) (lf 11074117765)) (lf 8486322024707362447494) (lf 680003) (lf 1153052362329948336)) (node (node (lf 11879587985) (lf 13893107776) (lf 11879587985) (lf 11879587985)) (lf 11879702695) (lf 14027432081) (lf 9445881518900173848766)) (node (lf 120409073868947) (lf 1098977826827436180) (lf 121510666272924) (lf 3260721)) (node (lf 106113677893777) (lf 103916399665309) (lf 1108016365720846534) (lf 3416479))) (node (node (node (lf 9731907717) (lf 11543412780) (lf 9731907717) (lf 9731907717)) (lf 58827831877675) (lf 13356277897) (lf 2023635)) (node (node (lf 46732801122323) (lf 15301640259) (lf 46732801122323) (lf 46732801122323)) (lf 11215841098488869093392) (lf 6241820693) (lf 3416479)) (node (lf 103914386186389) (lf 1107989974220161174) (lf 8265145767599913156766) (lf 3522875)) (node (lf 8338730055520019054755) (lf 69823350956087) (lf 16040960235) (lf 12080701492))) (node (node (node (lf 112711552966797) (lf 125356405981236) (lf 112711552966797) (lf 112711552966797)) (lf 1053944579064422562) (lf 1794253) (lf 16577650871)) (node (node (lf 10256632915856606773254) (lf 15435874383) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12953460881) (lf 6376104027) (lf 3227927)) (node (lf 2214846491) (lf 138001260044443) (lf 9445746397716005126304) (lf 3391829)) (node (lf 95119098552453) (lf 105015911309487) (lf 15906676941) (lf 15301640199))))) (node (node (node (node (node (lf 548869) (lf 1106044) (lf 548869) (lf 548869)) (lf 99517413499013) (lf 140200551833775) (lf 1957999)) (node (node (lf 253969) (lf 105565330604086) (lf 253969) (lf 253969)) (lf 90671650296583557193433100) (lf 1925339) (lf 8389615675)) (node (node (lf 12282224791) (lf 17047347326) (lf 12282224791) (lf 12282224791)) (lf 3557187619) (lf 14832853203) (lf 3326235)) (node (lf 6375596059) (lf 9224218816401005428890) (lf 15504023779) (lf 3211615))) (node (node (node (lf 2483101701) (lf 126454307012636) (lf 2483101701) (lf 2483101701)) (lf 96218610196643) (lf 106115691421857) (lf 16040960177)) (node (node (lf 927837191354318982) (lf 13893058618) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709974640019669132) (lf 663631) (lf 2089087)) (node (node (lf 1269787) (lf 126459138850916) (lf 1269787) (lf 1269787)) (lf 11363464594523139899412) (lf 53332555702301) (lf 3522857)) (node (lf 53330676293649) (lf 35738221912093) (lf 1062975421309026468) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 126455112319016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920688686960707141640) (lf 1859779) (lf 1007667)) (node (node (lf 1812111379) (lf 126456722931776) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 15101206673) (lf 17248821441)) (node (lf 18143888236565) (lf 34638307581975) (lf 69825364418591) (lf 3473717)) (node (lf 15101075617) (lf 103915996946589) (lf 9076870067985174806694) (lf 3383707))) (node (node (node (lf 11342585993) (lf 11543740460) (lf 11342585993) (lf 11342585993)) (lf 102816082665643) (lf 13960249480) (lf 1859795)) (node (node (lf 10182981046450943836164) (lf 1597564) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11879702697) (lf 122609976533143) (lf 3383707)) (node (lf 121506840682637) (lf 34638710399003) (lf 6510338081) (lf 3506497)) (node (lf 29139809902597) (lf 69823216705567) (lf 1941613) (lf 12885426183)))) (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (lf 6641602578041397330052) (lf 9371810785588751548574) (lf 16040943847)) (node (node (lf 385055) (lf 13893025846) (lf 385055) (lf 385055)) (lf 97318390292621) (lf 7315628109) (lf 17114816747)) (node (node (lf 118209782145171) (lf 15435874388) (lf 118209782145171) (lf 118209782145171)) (lf 3691405331) (lf 16846151899) (lf 3490077)) (node (lf 14966595743) (lf 35738222026797) (lf 15504007331) (lf 3342687))) (node (node (node (lf 2483200005) (lf 98967321215016) (lf 2483200005) (lf 2483200005)) (lf 127005338443943) (lf 869299194305052832) (lf 17248919761)) (node (node (lf 5435957257) (lf 125356808634426) (lf 5435957257) (lf 5435957257)) (lf 3288719399) (lf 1695943) (lf 1720444884026638398)) (node (node (lf 10404224882845128286226) (lf 139653412798566) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464594523139899412) (lf 68725718556701) (lf 3309867)) (node (lf 106113677910173) (lf 68723570810925) (lf 7449927779) (lf 3424627))) (node (node (node (lf 319495) (lf 100067101294636) (lf 319495) (lf 319495)) (lf 792726454291169416) (lf 13758931077) (lf 2023669)) (node (node (lf 12013707411) (lf 1695939) (lf 12013707411) (lf 12013707411)) (lf 8781505959783715651750) (lf 102157552558725185994768402) (lf 3195139)) (node (lf 85835946946058649289785356) (lf 1396149973036613654) (lf 123710025195679) (lf 3408183)) (node (lf 2885984291) (lf 1564735) (lf 827433) (lf 3539327))) (node (node (node (lf 24740957921293) (lf 105565196386356) (lf 24740957921293) (lf 24740957921293)) (lf 129205167038635) (lf 745551) (lf 16443547829)) (node (node (lf 10537312389) (lf 1695828) (lf 10537312389) (lf 10537312389)) (lf 11879686313) (lf 1108007568553951382) (lf 3260687)) (node (lf 121508719730829) (lf 94905178124558541550665770) (lf 141302345490653) (lf 3195211)) (node (lf 95119098552483) (lf 106115691405471) (lf 68726792233005) (lf 1695879)))) (node (node (node (node (lf 1335431) (lf 105563585773596) (lf 1335431) (lf 1335431)) (lf 8412526040113757855876) (lf 1581121) (lf 16040911023)) (node (node (lf 1302673) (lf 125356540198966) (lf 1302673) (lf 1302673)) (lf 103915460059277) (lf 15906513101) (lf 16846119099)) (node (node (lf 10805764233) (lf 125358687682646) (lf 10805764233) (lf 10805764233)) (lf 12148170915) (lf 9224371956933029675162) (lf 3293473)) (node (lf 14966579351) (lf 33539064504349) (lf 7315693637) (lf 3424613))) (node (node (node (lf 11074084997) (lf 11274838056) (lf 11074084997) (lf 11074084997)) (lf 127005875364007) (lf 1153027620231053472) (lf 140753462198480)) (node (node (lf 11879456909) (lf 12885450816) (lf 11879456909) (lf 11879456909)) (lf 7449468967) (lf 1513262256791076940) (lf 9445881521099734106302)) (node (lf 102814874558611) (lf 846776247694688404) (lf 123709890863261) (lf 3457325)) (node (lf 10805813393) (lf 106115557187757) (lf 127008828350631) (lf 3219847))) (node (node (node (lf 1630343) (lf 13087637548) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 15503909063) (lf 2007219)) (node (node (lf 7748434236364146507923) (lf 14362894422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416605737) (lf 6241820755) (lf 3285391)) (node (lf 88521223397525) (lf 135802505322663) (lf 140202699612375) (lf 3359035)) (node (lf 11476967587) (lf 69823350956091) (lf 7315742763) (lf 11543085063))) (node (node (node (lf 112710479126669) (lf 12080283700) (lf 112710479126669) (lf 112710479126669)) (lf 837765199746654370) (lf 12175328519692063703106) (lf 17114783927)) (node (node (lf 810733704834072708) (lf 15034081376) (lf 810733704834072708) (lf 810733704834072708)) (lf 106114751733905) (lf 794711) (lf 3178773)) (node (lf 8117414155484147122316) (lf 105015911211163) (lf 1153045214564942032) (lf 3490125)) (node (lf 125905692565667) (lf 140200686117047) (lf 15906726117) (lf 14362402902)))) (node (node (node (node (lf 873787397950718084) (lf 10469670940) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540137507) (lf 1441187619047702560) (lf 140203773452463)) (node (node (lf 1433735) (lf 105565599039546) (lf 1433735) (lf 1433735)) (lf 6936768500368374268044) (lf 15906611405) (lf 1711436586065690684)) (node (node (lf 10738647188) (lf 125359358771296) (lf 10738647188) (lf 10738647188)) (lf 12282388627) (lf 68725718605853) (lf 3309863)) (node (lf 35736342749213) (lf 68723570860061) (lf 134706081079493) (lf 3211631))) (node (node (node (lf 13221601413) (lf 11274977320) (lf 13221601413) (lf 13221601413)) (lf 8486322024707295297670) (lf 811075) (lf 140753461969072)) (node (node (lf 14027071633) (lf 12885590080) (lf 14027071633) (lf 14027071633)) (lf 12819243183) (lf 14027432081) (lf 9408965512754617893054)) (node (lf 981871590655615122) (lf 9002857884217955877012) (lf 123160135041180) (lf 3309873)) (node (lf 123705863938193) (lf 103916399599773) (lf 1108016365720846502) (lf 3441021))) (node (node (node (lf 9731907717) (lf 117659287601196) (lf 9731907717) (lf 9731907717)) (lf 10994520702001000833058) (lf 13960265924) (lf 2023603)) (node (node (lf 29139004465157) (lf 15302418532) (lf 29139004465157) (lf 29139004465157)) (lf 97318524526761) (lf 5704818709) (lf 3449251)) (node (lf 103914386186381) (lf 1107986125593821334) (lf 9371954918371161129118) (lf 3350935)) (node (lf 1351717) (lf 69823350956079) (lf 15906726115) (lf 12214255623))) (node (node (node (lf 774704907479523460) (lf 126455917625396) (lf 774704907479523460) (lf 774704907479523460)) (lf 1417261) (lf 1925325) (lf 2056315)) (node (node (lf 10256777031044682629126) (lf 15436734566) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 7084346957107568115856) (lf 6241869851) (lf 3277079)) (node (lf 2214846487) (lf 7010609527555859234970) (lf 1153045214564843680) (lf 3424597)) (node (lf 125905692598437) (lf 105015911309471) (lf 15906676909) (lf 15301927012))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac07981f1003d 0x24d619c833b1267 0x24de48484f71215 0x7a49cc0eb003d) (w 0x75c13c8485890a 0x24f611882529277 0x24fe0f88201003d 0x250634786910911)) (q (w 0x250e1df83770549 0xb7437487b50e71 0x1ef43a14945812a 0x2526343869e928f) (w 0x14f24a5c6df0e89 0x253e302894d890e 0x11dc36987b10ee1 0x1b943b449518016))) (q (q (w 0x254e181832a8ed3 0x1b4a4aac7a90f31 0x1baa369c00b0daa 0x2c04a86cf0f6e) (w 0x1c4095812912af 0x1d320a8c15502a2 0x256e3b089598f8e 0x1354336495d8692)) (q (w 0x25863de87ba92bf 0x1ef43b149638ec6 0x259e4b1841e92cb 0xaa415281d704f9) (w 0x25ae182832a92d3 0x1efa4b6c6e30f05 0x19c129496f9296 0x8242d2497185f6)))) (q (q (q (w 0xa0c20e49738bfe 0x9324bac36f0d3e 0x76411f497785f2 0xebc0f6832892f3) (w 0x25f603a80c292f7 0x1bca4bfc1e50651 0xaa236dc0950db6 0x6c421b46f380ea)) (q (w 0x1eac326498185f2 0x26160e280a69307 0x1ee24c3c52f0d41 0x1a843d589898f8e) (w 0x1b943a5498b8c9a 0x14dc29a8488931b 0x26463e38760931f 0x1f2c4c9c7b30ea1))) (q (q (w 0x265e2c385be932b 0x1aa24ccc31f003d 0xc5c00f499b8a82 0x1f124cfc319133b) (w 0x1b943aa49a18f8e 0x26464c887c48eab 0x1dba4d1c3dd083d 0x25423b86eb0f6e)) (q (w 0x269e1f186ac934b 0x1c7237cc7b50df1 0x3f411186ff0f46 0x88e00280030002) (w 0x123c27f85d708ed 0x1c2c39a81550512 0xeb419387450dbe 0x4cc12e84769353))))) (q (q (q (q (w 0x22c04380070006 0x98a4d5c76f0e02 0x19324d6c475025a 0xbe431f49af8b62) (w 0x26ce10182509363 0x1eac4d784e5099d 0x14b414487310dce 0x8c0038003091e)) (q (w 0x88c1a280ad004e 0x133e043808900b6 0x139648689b3107d 0x20bc398c2f904a5) (w 0x71c42149af90de 0x80c49449b5906a 0x26bc09189b504a2 0x13944d749b781f2))) (q (q (w 0x26ee2d986aa9373 0x26e24dbc219136d 0x17b42f789b709f2 0x1d8c39b841b0512) (w 0x1c2438686dd0dc2 0x8c02c84cf02aa 0x2b40558027004a 0x16c11183470432)) (q (w 0xdac1cd80870112 0x26a44d681331356 0x1dbc3bd871d044a 0x1b4436b87010e56) (w 0xc00086fb0dfe 0x940118007000a 0x2b4055808b004e 0x22402d8223068a)))) (q (q (q (w 0x13d44dc436b810e 0x71c09144cf8bda 0x1c7648588bf0bdb 0x1c340aa85270a5a) (w 0x133c14487370dc2 0x5542478288899f 0x1dee38487330a4f 0x1b7c38587350a4d)) (q (w 0x106c26783270e8a 0x133e3bd86dd0ec6 0x98c38287a30e59 0x11b4267839b0266) (w 0x164002800308d6 0x21c01380250046 0x2b4055805b0112 0x23140e3891e88d7))) (q (q (w 0x20fc39888be88db 0x48a293c4f5099f 0x26d4091446d88da 0x26a623689b30e5b) (w 0x1cd43cbc7b30f2d 0x149a4dbc2890b3a 0xc1b580ff00b2 0x16c0008219010e)) (q (w 0x26f629785f09373 0x26fe260845908c9 0x1b1c4e0c4c10b01 0x271626084649387) (w 0x21d43ee89bf10f5 0x17c429484e510e2 0x17c64de85ad09c6 0x7a4dec4cb0c99)))))) (q (q (q (q (q (w 0x17242f849bf91a6 0x1c6436682250f3a 0x26ac23b86d10eda 0xa2419384ff0bae) (w 0x1c24399874302aa 0x26e420d87630dba 0x8c02c8007000a 0x2ac0458027004a)) (q (w 0xdac07f846b015a 0xd1c1a280010006 0x21c044805b0446 0x26aa235c0f90432) (w 0x224002872b135a 0x16c02c84ce8be3 0x11ac1d384f50432 0xc000836b01fe))) (q (q (w 0x3ac4ce436b810e 0x7ec431446b8672 0x7fc42644cf9366 0x1c22267c4cf10fa) (w 0x55420d896592ca 0x1642678250933b 0xd02267c36b0432 0x20e441a83c108d6)) (q (w 0x14bc424446b8faa 0x26741d588489357 0x824235899d9356 0x20b4422882f0cde) (w 0x940118021099e 0x88c1a380ad0156 0xdac043808900b6 0x133c2728876899f)))) (q (q (q (w 0x133e02d821900b2 0x942272c7b70e55 0x13e423649ad80b2 0x29c0d881229373) (w 0x94c4e4c2e5138f 0x7fc42987d910b6 0x2a402c89ad1372 0xe8c20d49ad81f2)) (q (w 0x1b743b189ad1373 0x9c012832d0e86 0xd1c10c80ad0156 0x22402d8223068a) (w 0x26b6267836b010e 0x272e48681ff10b9 0x251c3b149cd84a2 0xe8c4dc8327139f))) (q (q (w 0x1644d689cc9373 0x93a4d6c36b0432 0xec442449cd83fe 0x1b7c38589ab02aa) (w 0x26b441f832d0e8a 0x9c0128023099e 0x16c11183450156 0x92a267c0870112)) (q (w 0x26ae42d87d91392 0x26b649f80eb0241 0x213442b87d91356 0x6cc46149ab90a6) (w 0xbac12949c98246 0x26ac12881fb10de 0x98427287189357 0x42c18585044a))))) (q (q (q (q (w 0x14b42fa44e5800a 0x132c4de84e10d36 0x1b443ce86fb01fe 0x984394872b0d9a) (w 0x1e643c1859d0bae 0x1b9c37086e30f56 0x43a087470e92 0x9401480050006)) (q (w 0x21c1118345004e 0x1616044805b09ca 0x17d636886fb01fd 0x97c270872b0996) (w 0x1e0420d8391029a 0x1e6436e86e10ec6 0x1400180010f2a 0x2b405580250052))) (q (q (w 0x22402d8223068e 0x8920a6c36b010e 0x1cac36887190b92 0x97e2ce85d704c2) (w 0xcb44d5814d829a 0x16400280010b0a 0x2a401380250052 0x88c1a2821901f2)) (q (w 0xdac26784e5010e 0x21da2c2c08900b6 0xbac125869b83f6 0x214a366c85d117e) (w 0x97a394c2ef05f2 0xcb43a386e10f32 0x1400086cd04bf 0x9c012802900b2)))) (q (q (q (w 0x22402d84e50432 0x217434d82508d9b 0x1642c286cd1372 0x2b40558027004a) (w 0x88c1a283470432 0x16c1b584cf010e 0x7ec12545858112 0x24e419b469b85d6)) (q (w 0x11ac329865703ba 0x20d41e087d51072 0xcec32a80d688d7 0x7d400f831901d6) (w 0x1f5441c83c108d6 0x97c417446b906a 0x84002800108d6 0x3e401380250052))) (q (q (w 0x21c11183450432 0x20b404484e504ae 0x53441f425f80b6 0x9c01480050002) (w 0x97c02d808909ca 0x49c1b584cf0b0a 0x97e3d98734829b 0x35c26985271181)) (q (w 0x1fa449f831901d6 0xdae12982f91172 0x11ae18c80eb0675 0xdae4d7836b04a1) (w 0xc9c143825f0e89 0x1ef4399425f875a 0xe9c20d82870ec6 0x271a12fc25f06d6))))))) (q (q (q (q (q (q (w 0xbac17287d910b6 0x227c1cb815486d7 0x33c461837f0a46 0x48c09081b3031a) (w 0xa6c00f80a7117e 0x214c0f7828b05be 0xdac45c88bd0fd2 0x231a067c25104a6)) (q (w 0x1c2c067429b8b92 0x26ac19687450dbe 0xd1c1a2814d04be 0x2241118021015a) (w 0x3e40938219010e 0x9c054805b0156 0x33e02c8023004a 0x215c3ec89ad1099))) (q (q (w 0xdae129825105de 0xdaa20dc67509dd 0x26e410c80f900b2 0x16c1118347068a) (w 0x2ac05680870112 0x97c0678025004e 0x9c012802300b2 0x49c07c80ad0156)) (q (w 0x88c1a283470432 0x534043808900b6 0x1cdc3d4870c819f 0x13e441f414d82aa) (w 0x19021a2c72d04bf 0xd121b5c4c10d8e 0x133e02d80f900b2 0x162c00f80eb01ad)))) (q (q (q (w 0x20fa272c6670cd2 0x124c2294523933a 0x133a293c46508c6 0x88c1a380cf0a46) (w 0x22404380250046 0x33e05680ab00b6 0x11b4111c4f91219 0x133e17c88c8868f)) (q (w 0x133a291c3170671 0x133e10182550a5e 0x133c38e85291221 0x1cdc370870d02aa) (w 0x267c19c838b0512 0x19bc27285a50bce 0x133e4d9820300aa 0x161622084470b51))) (q (q (w 0x133e3378203099e 0x17ac297814d0511 0xda41a4414d8766 0x17ac46443698616) (w 0xbe44638583136e 0x3ac1c5801f0456 0x94412a833d0672 0x9522c1c9ad133e)) (q (w 0xcd406b46cd85f2 0x232219ac655127e 0xcd436688bf029a 0xcd6093899f0b06) (w 0xcd402a87310fd1 0xcd609384cf068e 0xcd4469814d11cd 0xcd609384cf068e))))) (q (q (q (q (w 0x8521a3c1f10671 0x85612a825303aa 0x1c1407e83690265 0x1dcc36886d70df6) (w 0x123c2eb84770be2 0x554144828709fe 0x1b7c3a6870b0e6a 0xcc43a087450dce)) (q (w 0x1c0018001075a 0x21c01380250046 0x33c05680ab0116 0x33e27c8876800f) (w 0x133e2f6836990f6 0x21ba2c1c7bd0f29 0xcd400384cf899e 0xa401180590042))) (q (q (w 0x2b40558027004a 0x13e442e400781f2 0x1b362f68861066b 0x214a373c2e5014d) (w 0x3e402c80070d9a 0x1b963728710800f 0x1c4625684af08c9 0x29a398c6e10e8d)) (q (w 0x1cd609181b10e22 0x29a3c0c3f306b1 0x1e6615f8795831a 0xfcc4cec65f06c1) (w 0x26ae11687818f02 0x29a4d6c3ef014d 0x7ec1b449af844e 0x26de2f682eb04aa)))) (q (q (q (w 0xa7c15084a30101 0x24842e4846c8947 0x94c2f6822f09f2 0x12bc229846088db) (w 0x26e623c88cf095a 0x1cd24dec3030691 0x15412a81ff08da 0x243a236c2eb04a6)) (q (w 0x110c23149d18b92 0x275600f89d38882 0x272c39a822f13a1 0x954129805508da) (w 0x164236c2eb04fe 0x1cd600380f90152 0x128c19b81d91271 0x1a6c0fd83c1133e))) (q (q (w 0xc0c19644a385d6 0x24e639482548d37 0x24e24e5c2270495 0x275e13f886f03f6) (w 0x272214dc22f0535 0xa6c12949c989f2 0x23144e480a705be 0x22f413f893903fe)) (q (w 0xd7a14dc8bf0fd2 0x272a4e4c229063a 0xa6a4ecc1ef05be 0x2a402c80070e6a) (w 0x19641c1400781f2 0x274c49f473586ba 0x15412a812101d6 0x237c49949db84a6)))))) (q (q (q (q (q (w 0x1914350493390fa 0x1a1c35049dd89c2 0x29c15e825093bf 0x48c09081b31266) (w 0x23ec48684f9123e 0x63434b83889267 0xf2c25780a70912 0x113431985f708ca)) (q (w 0x24d42d485a503b2 0x80c4cf84e5003e 0x48c4d982bd0cde 0x16144cf833d01d6) (w 0x24cc272c66f0406 0x161620b814513b6 0x130431d85a108cd 0xb9c12982550596))) (q (q (w 0x48c0d98633814e 0x21f443b84f910f6 0x164010858510ea 0x1c09380f90152) (w 0x24ce2e489208b0b 0x24cc4e8c4f913a1 0x29a499c01f0456 0x94411389330366)) (q (w 0x3ac4e9893f003e 0x164c4dc81230242 0x26e62e4887e9267 0x17c42fac4f70be9) (w 0x1b74399877b050e 0x443d84250ec6 0x9c01280230006 0xe9c05680ab010e)))) (q (q (q (w 0x1cce17380a68be3 0x85443a85f10366 0x1614499884d0b26 0x8402c80a901f2) (w 0x3e402c8123000e 0x1a042f5869e8b0b 0x1b743b184248be3 0x7ec17782548ef7)) (q (w 0x29c0d9887a9267 0x95443b82df09f2 0x26e24edc87503fe 0x29c16f8253045e) (w 0x21dc27c887b0366 0x48c4ed887d10ea 0x115c33c84f09373 0x27861d5888093b7))) (q (q (w 0x26e24f1c6930711 0x2a402c85851266 0x26cc293458581f2 0x15402b87dd1373) (w 0x16401085850fd6 0x119425786328b0b 0x259421246338982 0xcc43bd874293cb)) (q (w 0x2ac01280270e87 0x1c05685850746 0x16161188250800f 0x1dee33b840906b9) (w 0xcc24f3c5e70c75 0x1ef438449e9939e 0x10944b281548e13 0x21244b2c3ab0a5e))))) (q (q (q (q (w 0x2ac0568007107e 0x27ae011802500b6 0xd124f6c5870b45 0x1c07c805913d6) (w 0x7cc128400780b6 0x27ae16280a6868b 0x27be1918321003d 0x9524f8c1bb0245)) (q (w 0x219a4f9c2ef03fe 0x94a4fac3a1074a 0x29c11389f785ce 0x48c07481ad003e) (w 0x1fcc40f89f98242 0x1f744fc881093f7 0x27fe11680a693fb 0xd72500c1b9117d))) (q (q (w 0x75412a4a0387d6 0xfec0534a0584a6 0xe344284a0787f2 0x13d407f4a098742) (w 0x4bc38086d10df6 0x43a1838d1417 0x21c01380250006 0x27ec00380ad0156)) (q (w 0x3e400380a90042 0x27f402c871113a6 0x2a401089d30e22 0x27ee07c8059000e) (w 0x4c428184ff09c1 0x3fc37d86d10e02 0xa4001800109ea 0xa60038087004a)))) (q (q (q (w 0x282a281c3a51221 0xc000842307a2 0xa43be86dd0ec6 0x1c05680ab010e) (w 0x4bc36a870293fb 0xcb407e83050dfa 0x9400180010d36 0xcb60038087004e)) (q (w 0x1b5640f8a010245 0x1d2437187830052 0x1c07c8059065a 0x205c2f688228e07) (w 0x282e0dc81229403 0x27ec381886f1022 0x1c0e00380f900b2 0x15ae28084ff0ad5))) (q (q (w 0x15ac09885f50e01 0x20522b5c0030002 0xd9c40983cf0e6a 0x10944fe84230716) (w 0x21c02c856b1402 0x3e405780ad0156 0x1e443b18007024e 0x207c014877d0dba)) (q (w 0x1c0c40c87d1133e 0x482057c021000e 0x1c0c057856b81e2 0x4ba057c0f900b2) (w 0x1094211870106ce 0x1b7437d87630da2 0xa44fe877d01fa 0x2ac04380030002)))))))) (q (q (q (q (q (q (q (w 0x98a097c007015a 0x98e14382890bae 0x1b8c3c18029107d 0x16c057832d0e92) (w 0xea42f586a48053 0x2bc097883e8513 0x6e408d412f80b6 0x20bc09780f1106a)) (q (w 0x1c057880d0052 0x1e07c805b00b2 0x1c2a014c9e5029d 0x53c19380af9296) (w 0x8b41fe8358825f 0xa7a196c0a7064f 0x7c13882df03de 0x6b40b280e9014e))) (q (q (w 0xd721b3c1230242 0x2bc19844238802 0x29a057c3a3029e 0x278401445f585be) (w 0x6344f540af815e 0x7a381c383070e 0x62406680a713b2 0x48c09087030e6b)) (q (w 0xe94414477d93de 0x2be05788110e86 0x271a3c8c1890e05 0x229c442889f1356) (w 0x1df41db829a938f 0xa1c12b838893c3 0x221c4278427050f 0xffc1438852884f)))) (q (q (q (w 0x109c19380a70362 0x62419642878e06 0xa1e4f08287109e 0x214a193c46d0535) (w 0xc9c196c84f1406 0x1c444e982870cb2 0x1cac4e382630246 0xc0418286fb0da2)) (q (w 0x1cdc34d832f01fa 0x1c3436f86e10e8a 0xc000814f0e16 0x2bc0448087000a) (w 0x2ac05680f9000e 0x8c01280270152 0xdfa000c02100b2 0x6c4053826707da))) (q (q (w 0x4844f787351192 0x26b2001c86713a6 0xbac217800587da 0x240c00188670536) (w 0xe5c1d883ad1166 0x1c05780010716 0x2a405580ad01f2 0x1640118025004e)) (q (w 0xe5c09740018042 0xfac1ac4003860a 0x1a6c19787e10602 0x53c38586df0e8a) (w 0xe00187e500aa 0x1fa400183b1100d 0x3e400380af0002 0x9401380ab015a))))) (q (q (q (q (w 0x3e426740018046 0x9c41c0400380b2 0x29c06683ed003e 0x48c09081b10e06) (w 0x4001408793de 0x2ac0568007015e 0x60118025004e 0x3e450084f90da9)) (q (w 0x8c057800100b2 0x2b40558027004a 0xb7c14f4001800e 0x7c05381ef04ca) (w 0xe2c45188a71412 0xd9c4334003871a 0x59400189d30e22 0x48c09081ad01d2))) (q (q (w 0x201c1d083a50716 0x1222001c743074a 0x6ec08e40898272 0x3361358386815f) (w 0x3e400189f106d1 0x9c05480ab015a 0x40108059004a 0x3f609a80a68007)) (q (w 0x1ae2097c31d1331 0x27e20b2c5510cea 0x8409181b9117a 0x16405480f913a6) (w 0x99627c88c284c7 0xa1e42983af1191 0xa6e2018405014d 0x1fa2193c8e7003d)))) (q (q (q (w 0x3e402c82631416 0x92a000c0010006 0x208a001c22705ce 0xc05381b309f2) (w 0xa440c893f003e 0x8c09080eb0246 0x2b405580a9004a 0x3e40008711000e)) (q (w 0x207a131c02100b2 0x9401182630052 0xa600380ad0156 0x1fac02a80571371) (w 0x16400080210052 0x22cc3be88668053 0x239c4cf89350ca2 0xe2c1d383910756))) (q (q (w 0x203c3be881484c7 0x194441483a90726 0x98c40c899f126a 0xeac40342638716) (w 0x1c4401482630fa2 0x3e400080a90042 0x19dc1ae402980b2 0x248c1d4886084c7)) (q (w 0x1642b5802886cf 0x7a014c00101f2 0x3ac053893f0006 0x48c09087110366) (w 0x89c4d4400393a6 0x1b3449180a7029a 0x280446189b70362 0x7c3888123064a)))))) (q (q (q (q (q (w 0x13e44e9812101d6 0xed404340038006 0x1a8433f86871152 0x1b8c48887c10a52) (w 0x234c38e814f0e1e 0xc45f881f11de 0x13e42f687fa8007 0xc043c7e90fe6)) (q (w 0x214c1d988c88007 0x158c2f68a0113ae 0xecc491414d864a 0x280446189b70d9a) (w 0x24420a6c14d064a 0x234c25186cd0766 0x53427c88bf103e 0x53e27c87fa829b))) (q (q (w 0xe00180870299 0x6e40dd8265117d 0xa400180f10236 0x8c02c80210002) (w 0x16c0548027004a 0x1c07c80ad0156 0xe14c81748003 0xdc2003c3fd0701)) (q (w 0x11da010c30b07a2 0x162c2d240278ede 0x21e16482528053 0x10da0a6c2e5085e) (w 0x99c07e42998d8e 0x1e133800681fb 0x29c09a83ff0705 0x154c0534007800e)))) (q (q (q (w 0xe5e32386a086d3 0x1cb44f889651019 0x212441f84f91086 0x8c02c80f90002) (w 0x2b4055805b004a 0x8e1f1834a8003 0x1b8c3df878313b9 0x963a287490dbe)) (q (w 0x1efc02dc7b30efd 0x191c32586a109c2 0x94a056c025065e 0x230a213c2cb0582) (w 0x18fa236c1b90376 0x1ab2251c61905ce 0x1a341b744cf8c8e 0x276c33385c28ad7))) (q (q (w 0x1ecc3df469b88ae 0x1b46340869e8d9b 0x1b0441486811055 0x88410f89568dab) (w 0x3ee1a5834901f6 0x87e182838d0651 0xb0605e82c1014d 0x29a36fc45709e5)) (q (w 0xba405346e3898a 0x198435b46fb85fa 0x185411885be8e17 0x1c3e27c881e8e1b) (w 0x17dc38ec5890b45 0x36432f80d68e5b 0x141428580ad09de 0x414414853d075e))))) (q (q (q (q (w 0x7fc00f8811101e 0x16940ef81f30406 0x112440c881f0fa2 0x1b42338451089a) (w 0x2b628c88230982 0xebc18180250655 0x204c06c80eb1022 0x13bc32f867d01ae)) (q (w 0x268c40b4735820a 0xebc08e819d038e 0x139239bc81101ee 0x1cdc50285ed05f6) (w 0x1a743dd86dd0ec6 0x19d4409882b0d02 0x1cd400f84ef0cfa 0x114440f8449101e))) (q (q (w 0x2064260806d08ce 0x76c12844e58fa2 0x7c27284e90cda 0x1414284850b0e6a) (w 0x1684414853d101e 0x146405685e70bfe 0x119440c881f0fa2 0x119c228844d0892)) (q (w 0x2b641184c100da 0x6cc0e289af049d 0x152c2bb85790c62 0x7cc2d285f70912) (w 0x13a60e2863289cb 0x13043e885790366 0x1ccc320463380da 0x15ce0918573038a)))) (q (q (q (w 0x154c2a584890bee 0x139400f81050c66 0x207440c87d1015a 0x1b42338451089a) (w 0x13ba056c8230982 0x7c24481050a96 0x139632d858b0b12 0x1ee2274c06d09d1)) (q (w 0xf74350834b12b2 0x14644158817074a 0x15e436086c70daa 0x204c18184e90afe) (w 0x13bc07c810b0212 0x15ca274c4c10fa2 0x2044274855309ce 0x193c337859f1052))) (q (q (w 0x20743e884e5015a 0x114422684651032 0x208c260806d08ce 0x17dc0f985a4815b) (w 0x13442698489003e 0x114405686550cce 0x1f440368467089a 0x1734406881d1032)) (q (w 0x208c26085c9104a 0x139627a881e815b 0x2b641380ad1042 0x1072274c9890ead) (w 0x41c053457387ba 0x152c26884ea8b3f 0x173c036880c8c67 0x16f236ac44d104a))))))) (q (q (q (q (q (q (w 0x122436ec60f0b1a 0x117c23286330daa 0x208422b86790982 0x207440c80ad09ca) (w 0x139638780ad9046 0x1b5610581f7003d 0x39c36587b50ded 0x2f405340e78016)) (q (w 0x81412846cb831e 0xed418a83388def 0x10da39ac66f0e1f 0xca239bc1c305ee) (w 0x4410b4743875e 0x190c34f42118422 0x1df627a8918842f 0x19ec33e8783921e))) (q (q (w 0xcdc32b83408f77 0xd0610e8348866f 0x161c33c84570b85 0x1f96085835e8fa3) (w 0x25fa3f5c1b31309 0x16a21cac395060a 0x1b542d3481988a2 0x1f415448a38bfe)) (q (w 0x11dc36b8772914f 0xe3c20e46d78f0a 0x1e16114835a8ee7 0x5e2469c10b13b5) (w 0x42c1ae48e780fa 0x198432885a4926b 0x259608584f0927f 0xd7a3b8c77108ed)))) (q (q (q (w 0x82419f4985821e 0x266610183389313 0x1c924cfc23106b5 0x64c0a146e18dc2) (w 0x26a637580949347 0x29a4d6c3c10671 0x12224d7c2f105c2 0x1c924dbc6950d2e)) (q (w 0xe644b547258e62 0x25ae18187428e63 0x12224ccc66f1331 0x115c31985bd0b1a) (w 0x271e03684629373 0x275e07780e9003d 0x1b40dc8125140a 0x27861e1833693bb))) (q (q (w 0x35a4f2c39913bd 0x15c42af49eb89a6 0x1e522b8c18f0a0a 0x1e561af835d0592) (w 0xcaa4fcc3030699 0xd8a4fdc305071a 0xeec19f49fd8432 0x256c20f4a01862a)) (q (w 0x1dd63ba847692b7 0x282e46583a51261 0x1a1c506c5290d41 0x13cc268855e941f) (w 0x18542de4a1189e2 0x1b42334a138ce6 0x285e0368252942b 0x286603a81b702f1))))) (q (q (q (q (w 0x16fa50dc6810d59 0xd541294a1d8c2a 0x288630b85be943f 0x288e3278653045e) (w 0xa7a512c26b03b9 0x9e2513c1ef04d6 0x1b412a4a298bc6 0x1d1436686a09457)) (q (w 0x28be17c8436945b 0x284a518c5cd1081 0x28b41954a338b0e 0x28de2e68920946b) (w 0x18dc17c86151086 0x19437b4a398c82 0x1ae4282855c8def 0xd84332810b020e))) (q (q (w 0x46a51dc67706b6 0xc6c12483cd02da 0x6c41ae84370866 0x28ec11680a7020e) (w 0x9261fb86770e6e 0x14ee29f847d0a75 0x14fe29d81b9145d 0xdbc351828512d5)) (q (w 0x1f1c3ad87bf0e82 0xd2c3a8874d0f66 0x10e40b6811b01f2 0x29c34382f700ce) (w 0xfc41fc83fb115a 0x2254181853f079e 0x9fc28c83250492 0x1b0c47b87fb075e)))) (q (q (q (w 0x265a124c53b0372 0x17ac339891f0c2a 0xd0435182191242 0x1ecc3a687bf0692) (w 0xe543a087450f8e 0x22b444a830b0d0e 0xebc1e783f107ee 0x250424c85a28a7f)) (q (w 0x1cde35b86610ca2 0x28da3a8c62d1471 0x236c3a887370ce6 0x17ac48f88f7086e) (w 0x1ecc3df86a30bce 0x22b434383950e8a 0x1b0c1d784330772 0x210c29f853b0372))) (q (q (w 0x16f2124c5190492 0x924461453f8b0e 0x8bc30f85be8493 0x11ec24185388e6f) (w 0x16ac32985a688f7 0x12cc256863e8b57 0x29c03381248ea3 0x1d4421b83fb07f2)) (q (w 0x46a517c6c305f2 0x5b4517805300a2 0x28be36182f90872 0x15fa124c4f90491) (w 0x253251bc4c10aa2 0x1fac2bf494d88fe 0x13d446085510946 0x13043f488bd0d82)))))) (q (q (q (q (q (w 0x196435d4a398492 0x19c06146bb8d7a 0xfc451783cc8d7b 0xbe40e384370872) (w 0x9fc19286c11472 0x4240534a2f8492 0x28ee08581229473 0x13bc0e2866b0f29)) (q (w 0x1b42a8810b0246 0x22f433b84f51182 0x10240534a3d8fd2 0xbdc3734a3f880e) (w 0x17ac2d188c485ef 0x1d143d987bf0d46 0x227c24c849f072a 0x194433f86931282))) (q (q (w 0x22e41d785190cc2 0x1b9e5178835117a 0x1544517c4f51181 0xb343f54a418d72) (w 0x154435c857f0d6a 0x13d446084c10cea 0x290e36087e9117a 0x1192373c2490dce)) (q (w 0x155437d805100ae 0x29160e386c50afe 0x15fa523c6c50c7e 0x71c3628a470962) (w 0x110c22f4a478982 0x127c2448a498882 0x29142bf86410a0a 0x291c25986110982)))) (q (q (q (w 0x2032522c6c5038e 0x25fa523c839131e 0x29143734a4b8606 0xfcc05342498492) (w 0x3bc09246e787ea 0x266e303899a948b 0x115c2c385bd09e6 0x125422f4a4d8cf2)) (q (w 0x28e42794a4f8932 0x12242b684c30c3a 0x18cc52784651372 0x48a30ec67908ae) (w 0x141427549b980da 0x293c29c8a398a0e 0x1aaa528c67908ae 0x14ea529c3cf0c0e))) (q (q (w 0x210252ac1b9038e 0xba417e87d506d2 0x27721b4c4b105f2 0x11ec3fd884305f2) (w 0x1774244447b8a76 0x277631f8641093e 0x200c52bc5530df5 0x28b252cc4b11232)) (q (w 0x24741988a2d8d02 0x293c056845701c6 0x13d427c85190a6e 0x1ffc52b8916815b) (w 0x122430786370bee 0x13d44ee8a59015a 0x141425884c10d8e 0xda40f285cf0b9a))))) (q (q (q (q (w 0x12c42828a4913ba 0xebc36384c10afe 0x173423d40ad89ea 0x245452883699242) (w 0x295427c84f5015a 0x11ee081811a815b 0xd741ad810713fd 0x126424f85a693ff)) (q (w 0x230408584ee8b4f 0x16bc32684c90996 0x295e35686ab0a82 0x42c27785710245) (w 0x22f426484cb1182 0x36427044c980da 0x285409084c90892 0x2304260810b0cfa))) (q (q (w 0x146427c84f51186 0x1efc3d9877f00da 0x232c1d786810d42 0x132612480ad0a32) (w 0x231c2b8c10b1499 0x173c2e688c1118a 0x1f14264883509ea 0x1a0435087b90f8e)) (q (w 0x2b44658519075e 0x16c41a644c98492 0x2bc30e80f9118e 0x2304036864d102e) (w 0x36426c80e31186 0xcac27c84f5106a 0x1324443830312fe 0x1dac3a687ab0e96)))) (q (q (q (w 0x1a843dc87c30f8e 0x22f43f488cb0d02 0xebc12480ad1172 0x7fc51540ad8a32) (w 0x172439488c50493 0x2304036861d118e 0x22e427c84f51186 0x2b442987e9117a)) (q (w 0x136608284ee8993 0x1e40b089ef070d 0x187634a84888b63 0x7c328826d0bc9) (w 0x228c36a84510b4a 0xa2c2f2474d8bfe 0x16fc32786590b4a 0xb8c3a680190472))) (q (q (w 0x1224260860f0c76 0x1d362c385ff0a72 0x18ec2df82e30471 0x8e43e88a2e8eff) (w 0x7dc327877f0c2e 0x126424a85a70b46 0x2b442985ff0fd2 0x23142e688c70b0e)) (q (w 0x169e26488350b9e 0x230433c845709d5 0x1d34283850509ea 0x1fa445e88b90b4e) (w 0x173c46285cd118e 0x2b442984c9106a 0x29c17084348b4f 0x17e431e474d940e))))))))) (q (q (q (q (q (q (q (q (w 0x7042bf477f8c22 0x207626084b1103a 0x2074451c1450a79 0x25a240ec4790902) (w 0x185431f49698942 0x296e1f8843494b3 0x13d442f4a5d876e 0x154c37d89dc94bf)) (q (w 0x217c52a857f0a0a 0x215c3ec885b09ea 0x114a530c4c10d8e 0x29244ee44538882) (w 0x29542bf850513bb 0x292617984c10d8e 0x2922531c6010c79 0x20763638a61103a))) (q (q (w 0x25f2524c07502e1 0x120429c497d898a 0x142c1c14a6188f2 0x1e44f74a658a12) (w 0x29962858a6502e2 0x279207ec0fd0549 0x13d448a46cd8d9a 0xda2534c4f914cf)) (q (w 0x20745348a5109f2 0x207627c886086d3 0xdfe1c2866506fd 0xe1630a870b1425) (w 0x5c2377c7a30ddd 0xdfc135828f13ae 0x32c07b470b826a 0x1d403985ed024a)))) (q (q (q (w 0x295426180690186 0x11e4240853c8bdb 0x1b7e33c86de8903 0x13ca528c6810d41) (w 0x1cc2276c4ed0cba 0x1dac3a584e501c6 0x15fa279c9e50f86 0x13b2535c4b1095a)) (q (w 0x28d2536c1090aa6 0x169a51ac3b101c6 0x16aa1b4c0ad06d2 0x1c4a2d3c5ff03fe) (w 0x472537c6e90f6a 0x29bc04a4a7181b2 0x1b0c30a863894df 0x29d610c825294e7))) (q (q (w 0x197c1908a290d6d 0x1bec09a837f0706 0xfc41dc82e90d86 0xefc2d843f18d26) (w 0x263c1378695054a 0x151c2a289a48b63 0x1dfe263877e94ef 0xfc61dc83f114b5)) (q (w 0x231a52dc5ff0b55 0x9ac00f4a7988ae 0x48c03486e694f7 0x29a4085846d085e) (w 0x9941e28a6109f2 0x9940a782f306d2 0x1b043bf8a3e829f 0x95c0ef82a08eff))))) (q (q (q (q (w 0x1d5c3a5836f0652 0x1ee43e187c70ed6 0xc14343839913ca 0x22e428c85b1113e) (w 0xa8a530c7e9117a 0xdbc194825703be 0x1f1c3b587570e96 0x227c3dc87c3060a)) (q (w 0xe2c1df816f0d42 0x1dfc4658a610d02 0x263c3f485190bf2 0xda41e788bd1172) (w 0x15b431e477f829e 0x29c083819b0ade 0x1d40b082690bc6 0x77c15482a10376))) (q (q (w 0x227c1cc83050652 0x263c2fc87e90b62 0x1ada0b0c8bd1172 0x9a64a0819b8c22) (w 0x227c2b7c6cd0e89 0x1fa428c85b102c2 0x22f445c898f0bf2 0x16c6260863a82c3)) (q (w 0xca40ef82a30bc6 0x27943e1876b0e96 0xefc0b7889f060a 0x14642fc81610716) (w 0x22f445c898f06d2 0xe020b0c77f029e 0xc6c366c69504de 0xc6c1df86cc8eff)))) (q (q (q (w 0x18e42ba863a8d9b 0x19dc36082688aeb 0x1b409242699196 0x13b452b8a7894c3) (w 0x23043d587c50cfa 0xc143dc84f50f8e 0x654340889f13ca 0x29c46583ff0332)) (q (w 0x22f41b48519147e 0xafc17a83cf0fd2 0x231a53cc16114af 0x13d42e688c1149a) (w 0x2314083826914fb 0x1f143a5832903d2 0x1ee43e187c70ed6 0xb8c41a89e5014e))) (q (q (w 0x2b428c872905ea 0xc140b087e90a6e 0x1b3444f83990d0e 0x22f445c898f14f2) (w 0x10e20b0c369029e 0x9a60e083c50d8e 0x9a2366c10b09d9 0x53e0a7816105e6)) (q (w 0x30c2ba829d04a9 0x17fc4624161898e 0x20d2134c5cf0b62 0x1aac30382690992) (w 0x1a843dc87c70f8a 0x146420088cb0d02 0x205c1d8853b06d2 0xda2134c3cf029e)))))) (q (q (q (q (q (w 0x13260a7853b147a 0x227c18286871469 0x53c40b851904d2 0x15d6056872884d3) (w 0x582134ca5704d1 0x19c04c893d0c42 0x48c08588c082c3 0x19f451745b189ea)) (q (w 0x25342648160931f 0xda40a7853b0902 0x46c01d829e82c3 0x92c116835304fa) (w 0x4bc1e481fd00c2 0x5844ff831b063a 0x22e4240894d064a 0x53c4c782690fd2))) (q (q (w 0x7f4125416186d2 0x27fc1b0812f022e 0x5843f581c5045a 0x1fa445c84810a76) (w 0xda40a7898f04d2 0x4be3608a40822f 0x25041e4849f12d1 0x173c46241618d26)) (q (w 0x1f1c08587c514fa 0x1a8427a87b91182 0x186431e427d8d02 0x25040b08495093e) (w 0x14ec19286c1025e 0x9a445c8481129a 0x232c1b4814f131e 0x53c40b83b104fa)))) (q (q (q (w 0x45c41a851906d2 0x45a0b0c575022f 0x12542bf435385ea 0x1fac05389410aaa) (w 0x22e417186c1025e 0x9f446583530fd2 0x120429d8161106a 0x205c1d8898f04d2)) (q (w 0x45c28c8369029e 0x14407b811a822f 0x4be00a8053001a 0x120429d85ed0dcd) (w 0xa641928a55025e 0xa92097c53b14aa 0x1ae20b0c49f0942 0x4ba134c5090a0a))) (q (q (w 0x4441ae412f85e6 0x4bc08b41118cfa 0x98208bc369029e 0x1c0439581310012) (w 0x140404a86eb0f6e 0x286c2ed82b5030e 0x1f142b583710d56 0x27943dc87c70eae)) (q (w 0x2a434083050732 0xfac373886910a2 0x21643eb83cf07ee 0x47a004c85b0fb2) (w 0x295437d812f820e 0x10cc0b687d910b6 0x5140048a55086e 0x1b1c40e40098a32))))) (q (q (q (q (w 0xec04240098012 0x19c35e81250942 0xfac27988508077 0x19f4085832c829f) (w 0xf3452f831b0686 0x53c1928a550866 0xda408b88530012 0x14ec3638519015a)) (q (w 0xda408b88530012 0x11b44e04009815a 0x1e8c38a40ad9186 0x13e405641178e7a) (w 0xddc14f40ad8012 0x11b20a7c3bf02ea 0x13042bc416d89f2 0x1dbc3db879e8533))) (q (q (w 0x275a196c4770c1a 0x139c05380af13b2 0xa644be84650332 0x15e21a9c06d0982) (w 0xd86358829b0986 0xb2446387d11189 0x20d420985cd0b9e 0xd8414c83530332)) (q (w 0x22e400484f51182 0x230c05687e9117a 0x10321a9c52108da 0x1b041b0c40f0142) (w 0x2b429088c306a6 0x1ee44f3869c86a7 0x104c3e282cd0f8e 0xa642a081990d5a)))) (q (q (q (w 0x2446586810982 0x2b413286c1079e 0xa6c364426586a6 0x22f413281bb036e) (w 0xa62132c0ad0fd2 0x1ac427c88c308da 0x24056826506c2 0x9962638580815b)) (q (w 0x1e44f789b7070d 0x6440ba807d051e 0x29a1a9c3bf031a 0x22f445c835305ea) (w 0x15ea1a9c2bf0fd2 0x66427c88c30d82 0xd4c1b0840b031a 0x2b605682bf0012))) (q (q (w 0x35a1a9c06912f9 0x4d4074810109aa 0x27bc053801f0912 0x1e4133826b04de) (w 0xefc15482a1114e 0xd8634a83808203 0xefc15480750201 0x4e4001837e8203)) (q (w 0xefc30085f90912 0xe0409c861c8007 0x29ea1b4c9ef06fe 0x286415280e901de) (w 0x5d21e4c3bf00ea 0xda207ec3bf01fa 0x3f403e80790526 0xc1df81010792))))))) (q (q (q (q (q (q (w 0x22f445c80090007 0x279207ec16d0fd2 0x1d2c3dc873109ba 0x1f3c3e2876b0f8e) (w 0x154446583e31436 0x13d446082990a82 0x11b427c88c30012 0x3f4080c89f09f2)) (q (w 0xbd417180a681fb 0x22e41df870b02db 0x103645e87e901fa 0x1f4147807906d1) (w 0x6b40b64369877e 0x22f43f480fd081a 0x10363e3898281fb 0x402207c62d0d75))) (q (q (w 0x2b644380ad01fa 0x5d407ec13502d9 0x230c52188ca8203 0x28d427c867f0d02) (w 0x2b440b83030a5e 0x17e404440ad910e 0x1d41e481750c02 0xc1fe83ff014e)) (q (w 0x1b42d84003877e 0x1544465827d106a 0x13d446188c10532 0xec4297800909f2) (w 0x240018089902e 0x2b43f488bd1172 0x71408587948007 0x13e427a88c31182)))) (q (q (q (w 0xc6c3f488bd131e 0x17ca001c003015a 0x11dc3b687b50f3a 0x1a7c2ea85950793) (w 0x1ecc3d587bf0c9a 0x1cc43a087450f8e 0x147429584dd09ae 0x1a1c18288bb116e)) (q (w 0x36408f44778732 0x1dac085874b0e62 0x279427a87c31182 0x227c056827f08ee) (w 0x14bc27944818006 0x132627c846d102e 0xe001889f0902 0x5b2240c6010549))) (q (q (w 0x2b43f488bd07fe 0x10240b645018006 0x15ec31a85788813 0xafc00484110332) (w 0x2b43f488bd0812 0x13e446185010006 0x14062c581dc8813 0x102400183690201)) (q (w 0xefc45c88bd0fd2 0x1b044e041018012 0x1b441a827d1196 0x1d2c39880d9015e) (w 0x1f0c460876b0216 0x2423b86a109ea 0x13e446183990d0e 0x40444f80ad04fe))))) (q (q (q (q (w 0xd6a044c0ad0112 0x1c1fe82bd0cb2 0x227c053831b077e 0x1fa445e84c9035a) (w 0xc04480bd015a 0x2f605e8798815f 0x1fac08582bd06c5 0x227c46188c10636)) (q (w 0x2f427984f909ea 0x14bc4c788bd0fd2 0x2b404480af102e 0x18bc21c40038006) (w 0x173c48f40898d7a 0x2b646d88430daa 0x13e405686c704c9 0x5d407489430112))) (q (q (w 0x1403a8a19029e 0x1f1c3ab4089878a 0x1cc41b88741015f 0x22b418186870732) (w 0x1b142bd4101912a 0x50c28884f90202 0x5d406c80e9024e 0x25c03a8a19082a)) (q (w 0x2241e783c50132 0x996036814c829f 0x99405381951371 0xa82132c3c5029e) (w 0x1d5c056836f04ae 0x1d040b987c701d2 0xc0c0808731024e 0x2b64568399112a)))) (q (q (q (w 0xdc4080c76b0eb9 0x9f64f281270f86 0xe6406c84dd02e6 0x1ecc3df869e86d3) (w 0x1cc405687450bce 0xc0c340839906d2 0x13e444a8925115a 0x281c04483cf078a)) (q (w 0x240018265029e 0x22600180091386 0x10ba056c26d0541 0x22600183c50112) (w 0xf1421783530dcd 0x23da044c0030112 0x12b425884f90af2 0xa82044c0090112))) (q (q (w 0x2a0a7c2570bce 0x8bc16742658d9e 0xb3e3618a5c84db 0xb3c27c89c31249) (w 0x28d21b4c0030012 0x1bbc04a44098a5e 0x10244e1882288ef 0x132627c86810606)) (q (w 0x2252290c457138d 0xda427c84c91386 0xda604480030012 0xedc1b483eb085d) (w 0x115c2de43698006 0x270c45644c98cf2 0x13e4272852f09e6 0xc004808906d2)))))) (q (q (q (q (q (w 0x2261638a288007 0x11621b4c4b30c41 0x12c42ae44598886 0x1576258856089e7) (w 0x24da2afc4b10abd 0x15411f456194d2 0x8e602a8238847f 0x8f211dc0550475)) (q (w 0xb0c4bc423d80aa 0x44e02981128aeb 0xb022d8c4b10d95 0x19bc4b942c18966) (w 0x3fe02680fe8bab 0x1522253c4a7096d 0x12ac30644b78952 0x89602782248a93))) (q (q (w 0x8a2f6c06d1365 0x71c4e140238616 0x183633987368be7 0xb3a30ec83d148d) (w 0x19e434d42cf85e6 0x149e4e985268c43 0xcb2051c0a30f21 0xc6c003432d8956)) (q (w 0x18b63a889dc800f 0x2992167c2cf07e1 0xe6c0a843f18906 0x2e36c800a82a3) (w 0x25231ac6ed0129 0x1bc404a469b8dd2 0x2ce37a80b2812b 0x1932248c7770921)))) (q (q (q (w 0x1ebc32646bd8f5a 0x1b2e3d4879a8c9b 0x1242059c7930165 0x1ef43ac44918f26) (w 0x1af63de86bc8d9f 0x1c9a326c7b30c99 0x1ed434d46d58ed6 0x9963db82648d37)) (q (w 0x1bf2013c7b7004d 0x1ec438d46d98f62 0x1bae3d187a08dd3 0x2a376c78d0e2d) (w 0x1e3404a400b8f1a 0x1bbe3af8706812b 0x7a378c75f0e41 0x110400f4447888e))) (q (q (w 0x1116222801e8883 0x7a221c443003d 0x233400f44838906 0x1bf6467801e8deb) (w 0x7a380c857003d 0x23ac00f47079072 0x1c5646f801e8e17 0x7a38bc8e3003d)) (q (w 0x21c400f471b91ae 0x1c9e45c801e8e43 0x7a395c88b003d 0x6c244401f91b6) (w 0x4e00984888037 0x1bf200ec01d0911 0x12bc22c44898fde 0x15d602a857488b3))))) (q (q (q (q (w 0x1bd2221c0570885 0x1f6438046f58fda 0x1c063ea87068dfb 0x1c52383c80b0e15) (w 0x200c38b470b8ffe 0x1c5e3fb871a8e2b 0x1c8238dc7f3137d 0x1fa439347218fba)) (q (w 0x1cae3f0872a8e4f 0x7a193c807064d 0x274051401f8ff6 0x1e1df80068147) (w 0xfc2167c6c3059d 0x4c10943f1877e 0xa7c2fc85ff003a 0xfc0404213854a))) (q (q (w 0x1d1600d871a8e7b 0x23bc135826f0026 0x1d4609e84828e97 0x17062e0865b0b89) (w 0xe1a3abc3030695 0x4d41bf47598642 0xb841788005014e 0xffc1bf42e1876e)) (q (w 0x1d441c1475d826a 0xc24369475f8d2e 0x1314061476b860e 0xc84241476d80d2) (w 0x10044f1476f8646 0x13dc47947778636 0x1e4634b85168f1b 0x1d5c19589470e9d)))) (q (q (q (w 0x1e3447b47938606 0x9ac1b0801c8f1b 0x1e66175842e86c3 0x17923cdc0f914e1) (w 0x1bca3cec61b0b1a 0x3e408f479f877e 0xa7a3d0c219069a 0x255a3d1c3bf00ea)) (q (w 0x210a3d4c83b106e 0x16f23d5c91f0b9e 0x21423d6c6730c36 0x20523d7c391074e) (w 0x1ebe3d7880f071e 0x1d1212cc25912ad 0x26843554745803a 0x1dce16b87728f63))) (q (q (w 0x16f43d9c66709d5 0x7437e47b588ae 0x1cbc13047b78036 0x9862ed800b8016) (w 0x1344269801d0889 0x1cbe27684ef00ae 0x1ef618c80ed0675 0x176c04a87a50a91)) (q (w 0x1d8c4a3897e8f8b 0x1f664ca86aa8f8f 0x7400d80130e4d 0x6c00987208fd3) (w 0x4c3db47f3803a 0x1fde164823a8f6f 0x74009801b0e55 0x21d43f9480b911e)))))))) (q (q (q (q (q (q (q (w 0xf7c1f086348fe7 0x20e64e7841e903b 0x20e242bc9cf0839 0x1fa241cc9fb07ae) (w 0x4c3a247e9917a 0x21c64e783288e8b 0x107243ac44d0b45 0x264420f488b8ec6)) (q (w 0x7400d87009173 0xe3441c48cd8026 0x233e10383369073 0x233246bc6070b7d) (w 0x10fc20648cd907a 0x12a4354443d887a 0x60c35648db8956 0x1e1c25b48df8302))) (q (q (w 0xb541e9841c91c7 0x1114223866c91d7 0x2506189833a926f 0x107a3b9c3d70ee5) (w 0x25a61c88957834a 0x1dc24b9c3cf13f9 0x23bc3a249798ed6 0x4c00d83268e8b)) (q (w 0x24a24bec903003a 0x134433649838cde 0x23743fe89a4931f 0x161c2d2499191f2) (w 0x26de18c872a9367 0x208c07680f5003d 0x98e1fb8262937f 0x24aa299c6d70a65)))) (q (q (q (w 0x21ba36bc91f0d82 0x9924e0c3930732 0x8244d649c383c2 0x8d42df49ad8cde) (w 0x10724e3c67b0b1e 0xa16ac2d507be 0x1a3c35a49d385e6 0x5f41b849d78c22)) (q (w 0x1a1c1cf898682fb 0x3d4076871a93b3 0x1524375878a93bb 0x5f420f46eb896e) (w 0x150450d417d87aa 0xbc617886f293c7 0x19bc2ff82091365 0x209c07687148de7))) (q (q (w 0x27f622b8a3293df 0x2452514c9151242 0x116c31b4a3588ae 0xf1c076833e947b) (w 0x43c26989da9483 0x209c07a89ee9487 0x291e10686fc93df 0xcdc18c83170412)) (q (w 0xf144114a558676 0x1bbc3ba4a5790c2 0xdbc1b885d70262 0x1bbe2c585d48263) (w 0x8e252ec20914b5 0xf0421c4a5f8596 0x12fc5314a6585e6 0xc3c13244bf85ea))))) (q (q (q (q (w 0xc7c2204a63861a 0x9d40ee4a71863a 0x29ee189835e94f3 0xd6c1ae82370b3d) (w 0x191c355459f8dce 0x29fe260846694fb 0xce2501c31b1405 0x2a060fd83150776)) (q (w 0x2a0e18183dd0695 0x9e2399c2fb0e65 0x4dc1c14a8583b2 0xb0c5424a878646) (w 0x2a2625d84a4950b 0x1a7a545c65509d5 0xe4c4364a8d92c6 0x68420f4a8f874a))) (q (q (w 0x80c19b41a187b6 0x2a4e2c385c29523 0x269254ac4990b55 0x44a344c6890d16) (w 0x442345c1250196 0x13c4508866b0332 0x1264229411189da 0x2a6622e811c952f)) (q (w 0xc7433d823506c5 0x2a761d4841c9537 0x2a7e36883dd12cd 0x2a86333865b12c9) (w 0x2a8e01c804504a1 0x2a9601a804104a1 0x6841ec81a71349 0xca20d3c41d084a)))) (q (q (q (w 0x1a82121c3490486 0x2aa628d8aa78d0a 0x86430387d91379 0x10723ecc5c30b7a) (w 0x1da44c687550486 0x26541a742438606 0xb2411c4aab8d56 0xe1450985c50b1e)) (q (w 0xe2c19c43858c2a 0x21442f588ae8b8b 0xd3653a834c955b 0x1a144d285ef05b9) (w 0x1ce435086a50d06 0x17a434f4a758d36 0x1dd416e8aaf8d06 0x1ce453a851b0a4a))) (q (q (w 0xf641ed86db0d36 0x1a6e18183288a37 0x19cc35a81990d6d 0x296437187398c2a) (w 0x1f4452f84c88dc7 0x12840414a758b0e 0x22c2250c17302e2 0x6bc0534ab18b92)) (q (w 0x2ace3e888aa835f 0x2ad6307858d0b7d 0x2ade307858d0991 0xcaa0d7c1bd035d) (w 0x1ba431a4ab981b6 0x4840c587329577 0x2af61188253024a 0x2afe092818b0241)))))) (q (q (q (q (q (w 0x2712560c1070245 0x13d44558ac388ae 0x1b445484f9115a 0x2b142e78832958b) (w 0xfe435b4ab19562 0x19ec2cf4ac58c3e 0x147e28f8aa68b3f 0x20c2553c6731589)) (q (w 0xdc2562c84f03ca 0x7e42914ac78736 0x19d44c745238cde 0xb240ee498f8d22) (w 0x1a5c4be4ac9858a 0xd664ce83589597 0x8140f984430b85 0xc7c4c2499d8b0e))) (q (q (w 0x28363408a0c930b 0x2b361d883a31191 0x114a567c31d0885 0xd40914ad18072) (w 0x8d41af4ad3823e 0x1ac12a4ad5863a 0x436086835c95af 0x12b42578ad108bd)) (q (w 0xf1c19b447988f2 0x94c502823e95b3 0x2b7630c86b695b7 0x250213cc2c504f1) (w 0x126c2294adf8786 0xcee1de833a88a7 0x1c1a1a3c317068d 0x952570c1f10402)))) (q (q (q (w 0x1aaa032c065040a 0x13aa571c3df0c16 0x266e22b84c91336 0xd7a572c1e30da5) (w 0xc743c24ae78462 0x2ba60fe82548f0b 0x2bae126803704a5 0x2bb618c80ed0679)) (q (w 0x2bbe029805506bd 0xcbe1d781ed065d 0x2bc634984010d6d 0x2bce1af819506b5) (w 0x2bd61df813702ed 0x2bde2c7822b0b7d 0x16a415e8587047d 0xd4552804304aa))) (q (q (w 0x19ac2754af98022 0x196c32785a495f7 0x1d7c13c838695fb 0xc8c00c800f090e) (w 0x56c09f413d827a 0xa541c180c3094a 0x11401b82910516 0x1c1a039c073001e)) (q (w 0x9e6483801d0036 0x26f2148c96f0d49 0x37c4e1429592b6 0xe1a3afc32b0652) (w 0x2afc089495b84de 0x3cc100833c8227 0x95415e823e9387 0x2c06133838095ff))))) (q (q (q (q (w 0x9e2581c1d90475 0x1c1a13cc9070026 0x5e40b98079026e 0x7dc0564b05877e) (w 0x116602b8458815b 0x2b2a24ec49d0e79 0x216c3db473d8d2a 0x1eb62c687ac8f6f)) (q (w 0x26123cec68f0f39 0x25c05149858cfa 0xbc61e282f08147 0x21d2565c5fd10e9) (w 0xc6452048758b0e 0x29e61908a789483 0x259252ac66f14a9 0x11e438849658cfa))) (q (q (w 0x4f634b813c88f3 0x283a056c5fb0159 0x2bbc3ca4a0f873e 0xd8619083608f2b) (w 0xe123d4c7d30f51 0x12a453b43858ce6 0x266e33c899a94ef 0x29e220cc4190a35)) (q (w 0x5409e451b8b22 0x29e6033811a827b 0x17923c8c1390f21 0x2c1e13785f90c1e) (w 0x25f2584c19302e1 0x235a585c6010bf2 0x7bc51248d78432 0xd02512c3210b1e)))) (q (q (q (w 0x29bc0d44b0d899e 0x17f42fb897c961f 0x79c0f086d29623 0x79e078833a83c3) (w 0x24dc24284830d31 0x77416284108677 0x225a34ccaf306b6 0x1362589c92b07ba)) (q (w 0x13e444844d989a6 0x2c5e09c8382962b 0x17dc2d24b198d2e 0x1d6634a87589637) (w 0x66a58ec5cd1131 0xae4354419b8d1e 0xc5c4db42b98d5a 0x2c7e03c82a8936f))) (q (q (w 0xcba590c1f9067d 0x1efc2f8432f860a 0x125c31c4b239296 0xfb41bf4b258c7e) (w 0x5d403a874c964f 0x1dbc066474d878a 0x3361df81390d2e 0xcaa594c0df0ed5)) (q (w 0xe5e4a38961072e 0x72595c3e30691 0x18041094b2d8c06 0x6440534213854a) (w 0x742c887591592 0x7bc51387a300fa 0x4406683bf0642 0x1792597c26b002e))))))) (q (q (q (q (q (w 0x104c56482cd053a 0x1d6434a8191000e 0x74002829b0b22 0xefc190807d00ea) (w 0x9ac00b8011019a 0x16462fd8b2c853b 0x3340b68b2f0425 0x64414e80170022)) (q (w 0x9ac1df8381070e 0x16441534b2d8642 0x173c4934b2f83ee 0x289c17685f49663) (w 0x8ac51245f5802e 0x1f414e8360944b 0x5c00880cd077e 0xd861d28886853b))) (q (q (w 0x24a207ec0fd06fd 0x2cce4248a278b9e 0xa7459782a703de 0x5c00880cd04d6) (w 0x440668b0b077e 0x19241a44b0b802e 0x2cde24f8174966b 0xa7414f81f50425)) (q (w 0x33413582e1144a 0x2ce61df80170022 0x20fc59dc5cf1219 0x20fc004882e967b) (w 0xe9442b8330967f 0x2d0600488be90af 0x5c40ba80d910ae 0xa9c1e780bd03be)))) (q (q (q (w 0x7409a860106fe 0x84c34a82d102da 0x4406683bf165a 0x2c2c14e826b002e) (w 0x215e59c8a25064a 0x7259cc0f1066d 0x5c00880cd0bf2 0x2d0c0b682a49687)) (q (w 0xa7400e8759026a 0x5c00880cd04d6 0xaf411e4759877e 0xe941cb888a847b) (w 0x21fc2e5887c9117 0x172c463488b9116 0x146406c888b118a 0x2cb41bc817502e2))) (q (q (w 0x9ac14e8b2f03ea 0x2c2c1df8011019a 0x5c05e82d1079e 0x222e30082a686f3) (w 0xefc135829d06f2 0xa7424043798eb2 0x2cb63ac83bf04d6 0x5c596837901f9)) (q (w 0x120207ec26b077e 0xdfc09a837982da 0xefc00b826b053a 0x9ac2404b2d8eb2) (w 0x2d164e789529687 0x36441783a5083a 0x4d4153817103ea 0x20d4418816d0c02))))) (q (q (q (q (w 0x2d0c05e82d1079e 0x9ac585875901fa 0x5c59683bf053a 0xa9c09a8b3681fb) (w 0x2f407e81ef0bea 0x9ac14e8b2d1686 0x3f63ac83bf002e 0xa7407e82e10901)) (q (w 0x1d641df801704d6 0x3f43ae837881fb 0x5c135829d0eb2 0x7d444540fd877e) (w 0x21f42e7882e8903 0xa7459784810beb 0x5c00880cd04d6 0x215c5128759077e))) (q (q (w 0x258c2f840cd81fa 0x128214ec3a9153a 0x5c00880a7026a 0x258c3684481819a) (w 0x1b412744a18ae6 0x1d7603687108eb3 0x1f6242bc20312ed 0xf741a4488b8b0e)) (q (w 0xb644d24b0b8606 0x20f63ae883c965b 0x29aa597c3a50da1 0x16f433c878d038e) (w 0x12cc2e688ff0b0e 0x19e43c64a6b895e 0x12bc25985870b7a 0x2cde2e688fe8f1b)))) (q (q (w 0x1e3653586c70f1a 0x29ae2578a33166d 0x223c47f867b0a7d 0x29ac48384a10b9a) (w 0x1e3445e82d70752 0x12cc2ff885b1206 0x14fe41e85e7095e 0x20f429f85cf11f5)) (q (w 0x1e3613f86048a7f 0x2caa41ec0f115bd 0x7ec19b485b8616 0x22f60fe8b1e911f) (w 0x171a47dc21d069d 0x82450045c78f66 0x7dc24447b38cde 0x4898416))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(1,435807185773713844138603446325),(2,7600927858112328761478),(3,619032286222306828269533659270),(4,995364242830393397),(5,2150098839976533167854894152990724),(9,1053962173398220933),(13,1053962173398220947),(14,1053962173398220963),(15,1008895386771816544),(16,94905178138069340432818202),(17,1396185707433091094),(18,93394131665626430660116500),(19,14499618272979467206722),(20,1099008066819752099),(29,547232368000786668223638765713),(45,3449173),(50,125905893924997),(57,22838394147670992534588661047346903572227323732101),(67,860284297596444808),(68,131403183644834),(74,14942214005766452543494),(81,9224218816401005355167),(86,8671001142324062691491),(87,3383611),(89,129660245848911147956273160),(94,927846538478362758),(102,927844339186688157),(103,12080390196),(115,207993875130472236912331505668),(125,3456755716564354659121853755961995210138894340),(126,8486430118245580431517),(127,1252047977422446610),(128,3547451),(134,9076653868811560411283),(136,628947897159989211547750031510),(137,7896026201702930727048),(139,2498849),(151,100616052662420),(152,234973840395912376422046390803157348393671558875545618),(158,986391685037916307),(166,7121289985400442716296),(167,6936768500367971164203),(168,25942680003081725013854013281011702741382419578886),(176,8154384221869138354346),(178,9445881521098324631742),(182,927838841628508294),(190,792376530320781445275872280607),(205,1153061708850094270),(208,11806353092076122857503),(211,3568263527607189239452275158109090302256349190),(215,7600927848764735201414),(240,119988322805682997972582406),(243,1098981125563760797),(264,1026919682631073957),(265,4422075381718404871576519452197004),(266,68915413338628502156542084),(267,1711436585126092860),(271,1387144423317872676),(273,15301640289),(274,10847144907794660253730),(284,819750800968704162),(285,1035923583082487970),(286,1035927981732987047),(287,1035927981531652258),(289,130868618329269356340879401),(292,125905893957801),(300,106179065807071620372715647736749119029252),(303,11275083816),(304,2251510887994791519974630409420804),(305,1148524020133937302),(306,14499438098204019703812),(308,9445881518899032973502),(310,71939609518613187676946601),(316,1144042962843959422),(318,3144083010451462239192467322085426),(323,864785690750591029),(324,14020088501504192290861),(328,1391681011582730300),(330,19647332235249081842450464),(332,123709958095008),(333,9408767324131020636294),(334,38388006913682204338290733),(348,1720444884831944751),(352,1076457628526428294),(359,77076621928288521381191814),(362,11806488200064943906857),(368,510089633756252594936701231238),(376,8707732492637753811089),(379,7600927850414539522182),(403,89070240825468),(406,33551602663466231138893870),(407,93091900251240875354857492),(410,11543519276),(411,103366241058964),(413,5152341179578190681795455718834308),(416,11437445230550093021225),(418,1031417234541797512),(419,1098981675319500963),(422,93698245035230814309597206),(425,792728652911714449),(428,104465886920854),(432,7084369448160220069941),(435,1008900880973963325),(436,1144045712696983726),(437,129757473153200),(444,510093260570586910923062083718),(447,855787295844155546),(450,9445881510651151958184),(458,1387141124380270633),(459,15385147558008749203476),(484,269902968788186869195566759980),(504,4482954797575102453441908524089478),(516,4612235504314728464413),(518,1860053722890649650),(519,9445881505704087896241),(524,4237311745022750506392440503135045280143114246),(525,1148539965200285846),(529,9408947465916824043670),(531,131403384955016),(542,227057338966066),(544,887298196832829572),(545,109412279795844),(546,950348591616016516),(547,1022406185653944452),(553,130307430326404),(556,15436792007),(565,134153036538003),(566,88521222914112),(571,14794640053176776130566),(572,1867983),(573,824246702672339080),(576,4178641900330717678412771406020752),(577,986377388634980484),(578,1058434982672908420),(580,1031438125732503698),(584,129661279064764051601522700),(590,108312365498509),(592,38388006945207401595723824),(593,1153061706299465897),(595,184724396580940),(603,12913153249393756520478),(607,1153052360249286801),(612,130857387704535),(615,1720444882952634419),(620,135254830145683),(626,1277980),(628,3121467),(630,122060220711062),(633,1008928926708973726),(640,8449410519962276364451),(641,46183850942517),(653,1058448727910678691),(655,1711436583984922653),(656,127008023019689),(657,125906699329699),(659,125357614235780),(665,2150173130585465956269840052797468),(669,15034196124),(671,1941711),(676,1648378493627318318),(686,1144036915530088606),(687,1144037465621479582),(688,1835222),(693,94905362591999278646181930),(695,1391681010508718133),(696,115460939200401664447078522),(697,11806488200064943972400),(698,126456052408487),(705,3416421),(706,1040432130579267720),(712,8744788135113588580515),(719,69823067010598548517552262),(723,125907236135081),(725,129757741613220),(728,1004400035360940166),(736,130857387475110),(738,1098977826827436093),(739,74357719596932354134294694),(746,125909249466541),(758,125906229469350),(760,14020097521898190503981),(761,15101296833),(762,125356406538292),(774,1148544913740521641),(782,8634089657919538003996),(784,127008022773910),(790,1153043015273152688),(793,1108009218089869510),(794,14610172612439680614406),(806,1896082519909613618),(836,2576170576490284032236265043787782),(837,7896026206651404181640),(844,42207978898540510334966603661945634979),(845,1387141674270367780),(861,1153061708313116862),(862,1878068121400131634),(869,3481959),(870,122060220711095),(871,3416379),(872,1711437685778645052),(873,14647012050793696116740),(874,3547433),(875,1157550457016320096),(876,3252503),(877,15089787958356128956422),(878,135255702692038),(879,127008492937366),(880,3481897),(881,633902378359527614988447760518),(882,3547421),(883,7600927858112060326022),(884,3252519),(885,2251609940124814520603068091187230),(886,3318049),(887,125906229502115),(888,3350823),(889,127008962420909),(890,89070240825423),(891,125905424138373),(892,3186967),(893,927847637989965958),(894,774708206148550700),(896,756693807639068712),(897,5071112489035516588560464538108038),(899,1144003375592931454),(900,3416349),(901,1026909785281298532),(902,9408947490108965576873),(903,1098984424501321892),(904,1695880),(906,1035916984536039526),(907,963859390498111574),(909,89070240825428),(910,1099008067222937796),(912,810737003167514676),(914,2531625),(915,864780198695960640),(916,97318120980524),(917,819744202422255670),(918,134156191047876),(919,609137229680177306967404101764),(920,1387177408666705940),(921,927838841360072838),(922,1031430430090764452),(923,9408947490108965511337),(924,1153061709118496927),(926,138002401026172),(929,11363757328498919055396),(930,128657491853396),(933,8043699253277296517204),(934,348491517332046833216551567320004326277254),(936,8080516166485946712196),(938,3547447),(939,1396149973036736534),(940,96768366002340),(942,1695913),(943,65304572438518137999434587650488680454),(948,3547457),(949,14647012061241271173124),(950,96767761850508),(951,986391134744920196),(952,14610298737421724516418),(953,11806488200064876781609),(954,15053020595190753755202),(955,1148520721598988442),(957,1148518522240098454),(958,126458199326805),(959,8670825501939333521581),(960,869295345141858454),(961,15436791910),(962,1107989974220087459),(966,1067481769849749549),(968,8191345281055680061597),(969,2287666511357753344020),(970,74356538789114661729124496),(971,3449189),(972,7121298999746791547040),(973,87970057216021),(974,1148547663124029610),(975,71333523232275341860118673),(976,11437733514808555659314),(977,56523776100114064710279313),(980,415961757322706005379592093700),(981,125359359328352),(982,140203505017030),(983,837764099160416317),(984,1860056473280561214),(985,1031427131153162388),(986,1108016365720813783),(987,1053962173263740972),(989,16577388646),(990,1098981675319402643),(994,274853519207653858794623074310),(995,11843079940439588315177),(1000,127008962699430),(1004,4990044759108075060881991611637813),(1010,1108003718115508390),(1012,1053962173263904832),(1013,1013423177534283910),(1017,1053962173263806516),(1019,1035932928931324066),(1029,1053962173263822902),(1036,1099004218327728261),(1038,119688341966159519812812806),(1052,4685765761137155244052),(1054,1098984424232886429),(1067,1031430429688012966),(1069,1396185707433091110),(1080,1445688469291941924),(1082,1099008066954502349),(1093,4990044760014769425592963492667445),(1095,846776247359185044),(1105,121510666272797),(1107,71334187369106840803901597),(1116,1724914395572043808),(1118,71333560125763489614766213),(1126,1053962173263708200),(1127,846776247359012997),(1129,127008023134391),(1131,1108012517093662759),(1133,210015244730447),(1135,1720444884831445023),(1137,14462679751585358856222),(1139,66498484090646673965162644),(1141,11806208974139200757801),(1149,11437445230550092947478),(1177,99517413531784),(1178,1108003718585311410),(1179,619044377583409274917980520580),(1180,761198506106421292),(1181,52594619603403980974112900),(1182,1040432131049070728),(1183,138004548853924),(1184,1098981675453816980),(1185,584365431650461100515561529484),(1186,193133457167108237248782532614),(1187,3416373),(1188,1711436585125773371),(1189,3449141),(1190,15772393628),(1191,8744783633163094425756),(1192,2150158270771006118228631549427716),(1193,1387141674270367764),(1194,3481957),(1195,11806353092076257116189),(1196,3383607),(1197,75566534542408513138040986),(1198,1445689568937787430),(1199,75566940623001157109170323),(1200,3416445),(1201,3121473),(1202,118211594469559),(1203,1715907196317302816),(1204,11806353092076257107997),(1205,11363757329598632009764),(1206,3514709),(1207,3121461),(1208,11342758033),(1209,9076622340863509913639),(1210,517282373208643998530327267998798855946285),(1211,106114214838436),(1212,2150158270771006118239079124484100),(1213,11363757354887399489581),(1214,128657491853436),(1215,11363464594523139973161),(1216,1153027620230996127),(1217,134702322122852),(1218,118209782268051),(1219,14020088513048594579485),(1220,73752924452054386326478996),(1221,37783433309914493360767026),(1222,3547445),(1223,9408938480160462266546),(1224,564532698138107373520033136656),(1225,3449143),(1226,3137847),(1227,1108016365720871078),(1228,1031427680909017257),(1229,115460939186890867376906362),(1230,74357461333478982599090322),(1231,9076838520244908998825),(1232,3383679),(1233,1004422576154566802),(1234,2150158270771006118235229424582662),(1235,14093884496543291498551),(1236,14462598659850004201478),(1237,869295345141883030),(1238,1031430429688086701),(1239,7600927850414807957638),(1240,1153052360450777257),(1241,1099008066954502308),(1242,756693254527254568),(1243,819754649997312054),(1244,11342708886),(1245,14093884496543895502887),(1246,1396149973036736550),(1247,8264956585624875040796),(1248,864790092890742843),(1249,1098977826827477125),(1250,15101116552),(1251,130857387352227),(1252,1107986124989816982),(1253,6494042136800291741832),(1254,8449401514412490408072),(1255,2629941),(1256,15435866209),(1257,477897147109416773485173669941),(1258,729663413110751364),(1259,1153061708850094302),(1260,1711436583582261277),(1261,127008023134358),(1262,815240603533221972),(1263,1711436584052031547),(1264,869294244891959444),(1265,1720497661725876286),(1266,1711436584052023349),(1267,130855843790957),(1268,1445688469291827220),(1269,7932901677101242024083),(1270,1099008066954502340),(1271,8486317514509389709340),(1272,123705595445384),(1273,125905692598408),(1274,94562362564661),(1275,96218610188424),(1276,1396146124611698710),(1277,1387144423317872660),(1278,140203236565207),(1279,609128766018704253262182350982),(1280,9002853380617992962196),(1281,1107991623756079254),(1282,96768365977736),(1283,9408767325230800699526),(1284,837764093053476917),(1285,1144019866924589109),(1286,14020097521897922068509),(1287,1711436584387567645),(1288,628947897159989211547749826710),(1289,140203236540614),(1290,13960249513),(1291,11812544678),(1292,8117414164280441471121),(1293,1720444885033271358),(1294,1148553160413692070),(1295,7047480491657223397512),(1296,1108012517094187174),(1297,134705677983913),(1298,1040434329870999715),(1299,15301836841),(1300,9408870925058687369302),(1301,11812544676),(1302,1391682112235208764),(1303,117660629770304),(1304,117659019305046),(1305,140203236565190),(1306,1040454672580345942),(1307,1153061707440644256),(1308,1108007019066613958),(1309,118209782218888),(1310,1153052362329874629),(1311,9408767324130752200838),(1312,9002826354621578190995),(1313,127008022913171),(1314,87971467427973),(1315,69217681669002059599462444),(1316,56825896815999337094086801),(1317,11363464595622852927529),(1318,115460939200401662232486010),(1319,14832738502),(1320,1711437685778513980),(1321,1720506462113882234),(1322,1031427680908771372),(1323,8265010643660253265948),(1324,1153061707843240112),(1325,125907236135076),(1326,125907236200621),(1327,1076460377775333538),(1328,11342708884),(1329,14499438109751106387972),(1330,1153027619627049120),(1331,123159664394325),(1332,15034138709),(1334,123709488152735),(1335,10662569380665836568582),(1336,887309743919513732),(1337,1148547662855282864),(1338,8523427204578195865762),(1339,2576128491667288936085706539925510),(1340,761196308023378065),(1341,1107986125795147926),(1342,1720444884026376243),(1343,15101100168),(1344,1098981125563719849),(1345,11437553318590417379350),(1346,128654404575399),(1347,9224227824150619857043),(1348,1062970472097415308),(1349,1108020213407473862),(1350,1445724208050831420),(1351,837768495126552637),(1352,1031427680908943508),(1353,1108012517295702182),(1354,1062975420973555876),(1355,125359158239364),(1356,896324638480711828),(1357,1040435979809480854),(1358,11806479192865823391789),(1359,38388006945207401595723808),(1360,124808999780535),(1361,108313238093957),(1362,92919873839237),(1363,9445881521098727104687),(1364,1711436584387829820),(1365,38387896273748508990029846),(1366,8412553061708635938874),(1367,1711436585058664493),(1368,12483076154),(1369,8523427188634202849338),(1370,135255702692006),(1371,15772475607),(1372,11363464594523139842067),(1373,10883930309550351187974),(1374,69823066965554853649121414),(1375,10671521928),(1376,100616052662408),(1377,127008694263944),(1378,6715389554328785559589),(1379,777463219196379063835288641562),(1380,8338788606713825362083),(1381,134155788370125),(1382,105557210341405),(1383,896316943174353028),(1384,125358017388681),(1385,10738647173),(1386,1108012514208407702),(1387,96768365985937),(1388,815246651317002388),(1389,8486322025807276744840),(1390,9445881521099733713071),(1392,9371761233896812986494),(1393,14093884496543895527471),(1394,982944340424173133789904551940),(1395,9076838516396282683542),(1396,792728653515522181),(1397,96768366002309),(1398,1098977825887854739),(1399,135252212596871),(1400,9445881518900173562039),(1401,1107986125593821343),(1402,66497819940297229112336524),(1403,1108016365720379555),(1404,73752924425026190552768645),(1405,1108007568553853107),(1406,135805525598372),(1407,69519950003884165076107400),(1408,75564874335441879278411949),(1409,1035923583283822759),(1410,5152276789468475225108085965226110),(1411,9224430509775969018029),(1412,67404551139950653372268684),(1413,11437553318590417379366),(1414,945879886450987580949023612969),(1415,237708063293524588113074192390),(1416,130307497607292),(1417,9371972910221762240575),(1418,12214607926),(1419,75565944255605904046964893),(1420,8080529691580627828893),(1421,1099007517064446116),(1422,126456051449897),(1424,73752924452054386326397076),(1425,11400659863431434174509),(1426,140753461944496),(1427,7121289991997915218074),(1428,119988322805688494993874950),(1430,144294678971646624732516993322805295824902),(1431,14020097521898660306997),(1432,126459138850857),(1433,15302197372),(1434,1396170314471628838),(1436,103366241058973),(1437,15301509161),(1438,15302197332),(1439,8154271620879914369064),(1440,995401079154278453),(1442,1445688469426184212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481078,get4 s2481078 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481078 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d247fc3a312ad 0x40c1af49038cfa 0x23dc27c88ee920f 0x255e2448afc91ef) (w 0x1692535c3130679 0x12242c589571516 0x13b4082844105fe 0x1c4422f80630eba)) (q (w 0x23bc23c84f511e6 0x12bc052809b0962 0x18dc363863b0fde 0x23dc25984ad0a7e) (w 0x2964d08a1a8137 0x278223cc1d90471 0x3cc19b448981e2 0x12be5948330895b))) (q (q (w 0x2622258c1b9085d 0x14c435244b38cde 0x1c460dc87988a7f 0x1d7633e831b1269) (w 0xe3c3ccc3d10839 0x23be1c6841e8fdf 0x23ba479c31b06bd 0x21c421248ef87ae)) (q (w 0x23de2ff886690e3 0x1e4249ac4c108bd 0x262629a895789a2 0x27862c68695160d) (w 0x19b2516ca2d0651 0x304129450f8a1e 0xe9440b40bb8176 0x119a40bcacd1052)))) (q (q (q (w 0x17e02f844f097a 0x5e2143c9f5050d 0x1f414f81610082 0x21a41d7893082c3) (w 0x6640ca84ee897b 0xd861b0889a832b 0x2a2e49683a5118d 0x12053c09b014d)) (q (w 0x26c00340058136 0x1c0e04d8702800f 0x1bea3f5c09b0fd5 0x26c50846fb8136) (w 0x1e5604d87949423 0x27fa0b6c09b02d9 0x26c16749ff8136 0x281e04d8a06859f))) (q (q (w 0x28fa14dc09b0535 0x26c05e4a3f8136 0x1b9e04d86e6817b 0xb8200ec09b0039) (w 0x26c39742e18136 0x26be04d89ae8e5f 0x4a00dc09b0035 0x26c39940138136)) (q (w 0x167e04d859e8e67 0x2af20d7c09b035d 0x26c0884abd8136 0x1b8e04d86e28223) (w 0x84a3a6c09b0e99 0x26c2c842138136 0xbde04d82f68b23 0x3f21bcc09b06f1))))) (q (q (q (q (w 0x26c06640fd8136 0x26e04d8480819b 0xd62240c323003d 0x19b2566c05300aa) (w 0x27f44844adf8636 0x185431b49fd921e 0x18dc02b82c0960f 0x108a58fc45f0c82)) (q (w 0xdc23044238636 0x114443a84970b52 0x134426984450e8a 0x1f4402a84570b0e) (w 0x4c00e801e9653 0x7438b4b2b8036 0x29a59bc0130036 0xc7c5674b43846e))) (q (q (w 0x2d1e2ab8790959f 0x2a4a5a4c22d014d 0x2b3a5a5c231159e 0x19a411885c315d6) (w 0x22fc1c688a895d7 0x140e28188be969b 0x1c525a7c38d1165 0x23225a8c015001a)) (q (w 0xe9444f4b4f969e 0x27061928b4f1382 0x91a5a7c96114a1 0x18ea4b9c41d12e6) (w 0x1041254b5388a6 0x1845698121017a 0x2a9405e811a96ab 0x8c41ac835f15d6)))) (q (q (q (w 0x13cc35f4aa580c2 0x2d660db812496af 0x2d625adc069014d 0x41c0534b5980d2) (w 0x28fc1ad835d046e 0x8a41a24b5d95de 0x2bbc51f89fe868b 0x2d7e11a85c295df)) (q (w 0x30631b80c10c71 0xd4e17a81b706a5 0x2d8626081c50afd 0x725b1c7331279) (w 0xfc43c84b65889a 0x1e46137879c87e3 0x4c00d801d0e15 0x2d9e06380e68f3b))) (q (q (w 0x29a5b4c1b7014d 0x47c092810900ce 0x2db622685a896d7 0x1ad24abc55712ad) (w 0x280a5b7c6910aae 0x6c40534b718216 0x1a4c5434b738386 0x1a442ab86be96eb)) (q (w 0x1dee083877a96ef 0x296220dc6630835 0x8c41ac4b79898a 0x2a4c567835e96f7) (w 0x1a549c231154a 0x8dc3c0400786a6 0xe9448d478196e6 0x6dc08e4aa59182)))))) (q (q (q (q (q (w 0x29c02f801296fb 0x8dc11a855b088a 0x1b7c3d684d100aa 0x115c4698a430fa2) (w 0x42c36f405f8216 0x1de03b81788f5b 0x1bde11886f71695 0x2d7a5a5c13701ad)) (q (w 0x7c434c4b5f8b1e 0x1a6611883130b1e 0xd8a5bfc3a30661 0x2e0633d823707fa) (w 0x79410f89cf0ee5 0x3a4077871a9707 0x3a40778716970b 0x3a40778326970f))) (q (q (w 0xae419686a89713 0x2a3c4e088809717 0x21b41c7884c951f 0xe944244a099412) (w 0xea44264b8d905e 0x2b524fac9f51102 0x174c5c54ad58cf6 0x12be2578328971f)) (q (w 0x244a5c8c00d0e2d 0x7842574b9389f2 0x67c0d1863483c3 0x2e5e16d881c972b) (w 0x10925ccc0ef0e41 0x68c36d4b9b85ae 0x2e6c3ba819f173b 0x2e7e1d5851f155e)))) (q (q (q (w 0x2e8607580f30e4d 0xd8c1c082c30475 0xe8416b841c9747 0xd8c0ec8380974b) (w 0x18c431780c283b3 0x4dc52480a68c5f 0x1445ad4a49802a 0x2e9e16c842496b7)) (q (w 0x10720ecc1d91745 0x5f458783d70162 0xc141c688ef11d6 0x2ac58748eb8d1a) (w 0x107c16d8b0e8157 0xb0c5814ba3883a 0x17fc0b682a89607 0x2bc3b488ea9753))) (q (q (w 0x29ea475c7b90f86 0x7e400f47f78fee 0x2d241ac4a7b841a 0x6b45b44b49959a) (w 0x2df60338b7c96d3 0x1c5a5d5c0f30679 0x1c6a5d6c1f10402 0x7a5d7c1f10402)) (q (w 0x2c3a5d8c0ef01d2 0x107c20e80b105a6 0x7c4100801e9767 0xb7c17680a6976b) (w 0x2e6a5dbc1ef0496 0x1cf43814bb98742 0x19ac56789649777 0x2efe2b3841e977b))))) (q (q (q (q (w 0x1dac57185430c69 0xcc40158647099e 0x1c244a381550656 0x1d843b180a91342) (w 0xffc1fe841f014e 0xae1d181a5079e 0x21120aac31b03b1 0x173441741d98b92)) (q (w 0x1c262e688348a87 0x48408f80b90f29 0x2f0633e810b0173 0x20fa567c063159d) (w 0x2f1627c8bc38b9a 0x21025e3c4f71211 0x13dc43c4bc989ee 0x2f0456781209797))) (q (q (w 0x2b3e33e810b0222 0x2e5420f8b970849 0xc2455c4b9785aa 0xe8c5cb81e183c2) (w 0x2f362e688429573 0x13e44874bcf978a 0x2f4e1dd886697a3 0x2adc32a8b5f1651)) (q (w 0x19f459e89db08ae 0x13e45e7810b17a2 0x27a45d24b298ac2 0x2ae24f4c3a103ca) (w 0x22fa55cc769131a 0x95c0ee4bd589f2 0x2f66079844297af 0x10c2314bdb81d6)))) (q (q (q (w 0x2a6c2228063023a 0x28442768199031e 0x290c22b88d30216 0x242c33d87fb14d2) (w 0x28465948bcf1242 0x1192088c10b0221 0x16242f24a9b898a 0x2f3e075801e9653)) (q (w 0x2f7608180e90241 0x27c56688f30821 0x2760298055013a 0x4444e480ef0885) (w 0x19204fc10b159e 0x2ef411684ef0b62 0x48c1ae83590cd6 0x1e522d8c06d0216))) (q (q (w 0x29c40818123017e 0x1194231845113aa 0x27a479c06d068a 0x110a04fcacf01d2) (w 0x26145bd89c916aa 0x8c433d810b0222 0x19ec4ce8584930b 0xac2d8499d8462)) (q (w 0x14a441c82231152 0x23b440f891113a2 0x13e443b87f111a2 0x1b4091819d17a2) (w 0x2b3c04f809d01b2 0x1584508867d0216 0x2744c285608057 0xae508802b0cf6))))))) (q (q (q (q (q (q (w 0x2f5204fc67d013d 0x77c12a402b8056 0x107c3b189470662 0x22b43ae83cf017a) (w 0x1b4091819d1072 0x242c2b080e30216 0x208a4c2c3a30ff6 0x27e2b08985013e)) (q (w 0x28424c2c5c9123d 0xac43d88c3013e 0x41c3ca8ac08057 0x48204fc73305f6) (w 0x2f624e8c0eb0206 0x42c56781111392 0x149c10082548223 0x11644798313013e))) (q (q (w 0xac4e8809d0222 0x154220409f9422 0x149c2f6834508a2 0x270c088c9d108c6) (w 0x27c327867d08b2 0x27e508802b0626 0x8c404e8af316c5 0xc4c508809f0cf6)) (q (w 0xae508806d0056 0x27e01584f91249 0x244a508c1ed0661 0x39a015c02b013e) (w 0x2d2a04fc3070612 0xf5c4424acf89a6 0x8343954b4b87ba 0x8340fc870097b3)))) (q (q (q (w 0x25644d08b0c97bf 0x21441c98866961b 0xe3c1d488b297c3 0x297a5f1cbe1071f) (w 0x297e2e185bd03aa 0x2e925f2c2d71539 0x2b3a3e3c3a10f8e 0x90a567c323020a)) (q (w 0x7e45ec4243874a 0x134027834e974b 0x13e4b38a50809b 0x13a5ecc0e312a5) (w 0xe9c20e404f8756 0x3a45674be785ae 0x2bee32f8afa959f 0xc545678ba5067d))) (q (q (w 0xac58a4ba581e2 0x150430385c697d3 0x86432384cf0d56 0x133e33c834f0696) (w 0x1a0433c84571115 0x13e443b8911121e 0x2cf22e3c5cd07ba 0x97c5f485c709f2)) (q (w 0x222e15b83488b8f 0x1c522e3c5c70ac1 0x133a5f5c1f9041a 0x133e22b86df01f2) (w 0x133a5f6c5cd121d 0x2172267c9a112b2 0x1f3c3b48be50de6 0x2f925f7c3dd1436))))) (q (q (q (q (w 0x1bcc267885d0ec2 0x24445f7854107ba 0x2fa427c8bed167a 0x2f1a2e3c25f0b8e) (w 0x171e2e38be989f2 0xe8c0718b45083d 0xac453e8348968b 0x171c5ea4a7d855e)) (q (w 0x4dc4ad801a8b8f 0xc540f34bed8646 0x90c3e78a1a83cf 0xc8c4af4bef87ba) (w 0x216c4ca86ac92bf 0x3cc4674bf18d1a 0x2fce0c8813e919f 0x103458582210d11))) (q (q (w 0x11a110c30312b2 0x133407f468980c6 0x11442d544cd8996 0x2fde27b891a97eb) (w 0x2fe60d28529009d 0x2fee0d283ab083d 0x2fce1c08bf3070d 0x174c5fec5cf0791)) (q (w 0x1b4427e86ab0a56 0x1f0c3e787c70d42 0x90c18183a517de 0x133a121c68107ba) (w 0x1d844d08a1b0a82 0x1bcc4304bff87ba 0x24841ee8bff17ca 0x158449188430b9a)))) (q (q (q (w 0x242c491824310f6 0x1eac47a88d91086 0x171c461802b112a 0x300632186aa8b8f) (w 0x1caa601c6d901fd 0x1aba602c20503e6 0x1c82255c4ab0952 0x8140f9886d159e)) (q (w 0x2ebc25646af8406 0x2ebe1a3846b0e36 0x1c6a603c06d0239 0x3343904c0983e6) (w 0x3c42724c0b959e 0x2ce2607c337181b 0xb4431f4b3983f6 0x304e18184089823))) (q (q (w 0x26843b48bbf1435 0x29a5dfc7b90f86 0x2d660788b59157e 0x15942b488b91435) (w 0x1a041ee8bbf0d42 0x21dc59c885c9173 0x22e41c583a50752 0xf744888bf9103e)) (q (w 0xac27c8891117e 0x63c2af48b98b8e 0x2c8e591897a9673 0x2efe18c80eb0679) (w 0x223c1b34bf9803e 0x2654541488f8716 0x107c5d9817f11be 0x26ec585499587ba)))))) (q (q (q (q (q (w 0x30561ee89591342 0x254c60bc4dd14a1 0x248260cc7410f72 0x286c2a084cf182a) (w 0xf741d28c191342 0x3c441144cf8d02 0x223e49183ab111e 0x268449089bb069d)) (q (w 0x107c3b08bff12b2 0x494090819d01f2 0x26ee34083dd01e2 0x15cc00f82d11409) (w 0x4943b480eb01e6 0x13c528819d0f86 0x223c4dd88230a5e 0x158403684cf10f6))) (q (q (w 0x133e491890b07ba 0x268458588d70d55 0x3ea447c3dd12b2 0x38427040fb94c6) (w 0x133c2e348d78896 0x22e4461802b112a 0x133e3408c148057 0x1c1a023c44f008d)) (q (w 0xcda2e3c0eb01e6 0x249245cc0f3041a 0x24aa015c02b1726 0x2cb40d349bb8b9e) (w 0xa420d3c1a1155e 0x2b62148c97b0bd6 0x16242d24ad981e2 0xcac28e897897ff)))) (q (q (q (w 0x13a1cbc947072e 0x2abc1cb404f8a5e 0x2abc596439792c2 0x10ec2ce88dc92f3) (w 0x3d4380443f887e 0x203441680cd01da 0x306e22b8892965b 0x279a60ec0f5064d)) (q (w 0x43c27749e78c0e 0x17fc320410f89a6 0x2ea61058ba8983f 0x175407a80ed088d) (w 0x1752610c0cd0f66 0x2aaa611c4b30cd2 0xaa555c2af0562 0x20a2612c6a7082e))) (q (q (w 0x2bb419b8347183a 0x7e401443479052 0x15ac141869e8053 0x2bb634086cf12c2) (w 0x40c235864f06b9 0x19ec4cf4c1d8626 0x21043c28716933f 0x2f7a3c2c35d0216)) (q (w 0x14743504bdf8406 0x261e1d58986984f 0x218c56cc1fb15b1 0x11644e24c29904a) (w 0x30b607984449857 0x1112210c2d90841 0x2744e480f301d6 0x19f40858bc112ca))))) (q (q (q (q (w 0x68c2104c2f8626 0x27245ed4421874e 0x19f40858bc1185e 0x1b40884bdb8626) (w 0x163c4e189368223 0x2d6a618c6530cc2 0x1fac08f8125020e 0x116403689c49867)) (q (w 0x309461bcbdb186b 0x2e6261cc4170d4e 0x1fac0914b9981d2 0x48c11687ea9877) (w 0x30fe0848122987b 0x95415e87330fd6 0x2a8a620c06d04a2 0x19e43da4aa395fe))) (q (q (w 0x6ec07881248f6b 0x310e0368abc95ff 0x31163998ad7014d 0x1ccc622822d0499) (w 0x2ae43e18986988f 0x18c5224c498d02 0x20840668b86948b 0x23c446a87f51892)) (q (w 0x60c5d14b8790f2 0x1eca5d1c2d5083e 0x312e41380fd13de 0x2fb65f686950035) (w 0x2fb2626c5350a6e 0x1f403a87030d2e 0x313457a8173189f 0x28041038715026e)))) (q (q (q (w 0x3f607e8b5113de 0x25f2500c0330ed5 0x2a1a58bc73d162e 0x8641234b518d2e) (w 0x4dc626817298a3 0x1e409b872098a7 0x3156066817902e6 0x8925f7cbef1119)) (q (w 0x31661b78c5783a2 0x26843b48ba31435 0x2c3a5d1c7b90f86 0x3f443241838306) (w 0x12ca07ec315104e 0xf1c377866913de 0x2e42259c8270baa 0x82461086ef1482))) (q (q (w 0x2fba4f7c82110be 0x17406144a98952 0x290627d84b680bb 0x2aa3f2c67d0fc9) (w 0x1e4380404b8096 0x8c448c40ab82f2 0x2fbe0368afe9723 0x224c1de866f1749)) (q (w 0x203a5d2c81310d6 0x30a433781e71502 0x2f8456c88149503 0x205620b8393151e) (w 0x2f8607980eb064d 0x7ec5e98a25066e 0x28041954a2590ce 0x68c2124a01895e)))))))) (q (q (q (q (q (q (q (w 0x374184832a97a7 0x92e033824a81bb 0x11e24dbc313136d 0x19ec5af44798586) (w 0x108e33b842296bf 0x2dda5b7c67516dd 0xc6c5c04b778cea 0x2a3e20b8a8e9703)) (q (w 0x43a014c66f0051 0x3c45cc410f8cfa 0x29e60e18a789733 0x2fb237bc65f0ded) (w 0xefc6264bed877e 0x2bae32f8aea989b 0x2eda5aec67b16b9 0x345d44bb7802e))) (q (q (w 0x314e1df8c529753 0x2c1257cc20515f1 0x345aa4b05819a 0x1a6633d869896ab) (w 0xa42524c3bf1491 0xf8c5f84291875e 0x31561df8c5497e3 0x16c240ac3ab1029)) (q (w 0x196c61845b18cfa 0x27be33789ee8cb7 0x1ca500c43b1401 0x13407d4073812e) (w 0x69e1d481a681f7 0x2dc24bcc3a912f1 0x19dc5774b718cfa 0x2a4e33d8a9295df)))) (q (q (q (w 0x1ca40ac3a91029 0xebc1cb407388fa 0x25e61698978872f 0x107c20e80b10305) (w 0x21e43d6887e8307 0x1a340c186ac9863 0x316e25588011162 0x317607183a312a5)) (q (w 0xc2c3468c5910b5 0x237c323834a98b3 0x31865878c5f82fe 0x2ace4588ab3115d) (w 0x240c1ad8b911081 0x19ec5734b918636 0x318e085891a95cf 0x132c07d88d714ed))) (q (q (w 0xb40a940fb9352 0x298c09980e109c2 0x12dc265898b061e 0x1e942a484750bb2) (w 0x2544d4878b0e0a 0x1ab42b982b108ee 0x1da4372805b0d56 0x1ee43e187bf1342)) (q (w 0x14bc4c3819f0346 0x30942b183ab009e 0x3ec07f402d8d02 0x2e5c18786090db2) (w 0xd0447d86ab15c6 0x2684586876900b6 0x1ee43e187bf12b2 0x14bc4c3819f0346))))) (q (q (q (q (w 0x38634083ab009e 0x1aac2b982af0f89 0x26843b4885b0ad6 0x1ee43e18959015e) (w 0x13c4c3819f0346 0x3841c9830b0d02 0x152437887a681c3 0x1aac15b85db18b2)) (q (w 0x2bc4d0885b0ad6 0x1e5207dc30b12b2 0x1932099c0d70cba 0x1c7c266822503a6) (w 0x25623b80950dfe 0x17244228bdb122d 0x54e353841709ea 0x30ea0e9cc351081))) (q (q (w 0x2741fe83ff16b6 0x74c085867d1206 0x105c23ac31309ea 0x132e2d68c250d4e) (w 0x133619c86ef0795 0x3ac0798bdf0676 0x74c33e8bc1013a 0x105c0a984f50cde)) (q (w 0x16b41898c250d4e 0x7620a9c4cb028a 0x30942d686a7186e 0x47a0e9c5cd082e) (w 0xcf45ef81d98206 0x309440680f10376 0x442265c66f0626 0x132c5ed89c308b2)))) (q (q (q (w 0xc4c35381d30cde 0x173420b81530b5a 0x290c56a8c2c8223 0x42c0a9cbc111a6) (w 0x74e1898927122e 0x240c265c3cf17cd 0x30ca2ecc91910ca 0x8d411b871701e6)) (q (w 0xf3c1ae835b0206 0x15c4189885f17ce 0x105c04e83130bb2 0x3ac38a45718d4e) (w 0x2974377833d08a2 0x19bc2b886f30412 0x1da404e85cf03a6 0x1f0c27a87bb1342))) (q (q (w 0x1a9c20b89870f72 0x15c63408313184a 0x173c3ff84f503a5 0x19bc0f384e483a7) (w 0x40c0fc833a83cf 0x47c04e833d00c6 0x1eec07881bb15fe 0x19bc189841709ca)) (q (w 0x1a9c2b881d303ce 0x54c48d41e7984a 0x201c18984f518c6 0x3cc106833c82a7) (w 0x79c0a9892c8677 0x79e61c884682a7 0x110c38b8c2f0e01 0xf3c3558607138e)))))) (q (q (q (q (q (w 0x1a9c07580f30f0a 0x310c42045718626 0x2740f385711782 0x1ee427a87bb1342) (w 0xc4c3538417130e 0x2eb462345718d02 0x2f0408181071082 0x13d407881bb023e)) (q (w 0x2522ecc31309ca 0x26f45418c5f055e 0x1efc05889591342 0x2cbc2508a9f0f72) (w 0xc0c1ee8681074a 0x1aac15b8182812b 0x26843b289bd0d5a 0x10243a0894b12b2))) (q (q (w 0xe941ee83030d36 0x114453f42b78d02 0x267c615460980c6 0x1162326c06d0eba) (w 0x1b44e285851882 0x2c41578c608b0b 0x1f242b9841f137a 0x1b661d287630e9e)) (q (w 0x2d7c377c0450881 0x1bc62c389b30b46 0x252c3b28be70791 0x123c2e9877103c2) (w 0x2cbc350851f0d56 0xe9455c87c30f9e 0x287c09141e18d02 0x1ccc3f580a700ce)))) (q (q (q (w 0x2e521fec3ff07fa 0x2634571841f095e 0x1ee43e189a10ed2 0xb6e16d8bd2895f) (w 0x281237fc1b31581 0x1e6c4a947058e66 0x1e162c48b1a8e3f 0x1e9638a80cd10c9)) (q (w 0x1f1606689dd0f65 0x1dd246bc9ef10f1 0x14ca2f4c5ef0bd2 0x1b445288aaf091e) (w 0x262e2fe85aa91f7 0x20b24eec0970ab9 0x254a50fc80d078e 0x273c5dc4a5d81b2))) (q (q (w 0x3345f6872a939f 0x2fb438a4a63909e 0x1cba53bc865019a 0x19242ce472f8a96) (w 0x2a7e18989029507 0x19ec5c84aff9156 0xf3c57f891903a6 0x267c41941d387ae)) (q (w 0x3345cc8c548cf7 0x2bfe42688110376 0x236c01388e31715 0x22041d58afe91c7) (w 0x2bfe4fa827f151e 0xcc432484df0b39 0x1efc4c6879712f6 0x17ac2f881ed0f86))))) (q (q (q (q (w 0xcc42cd84e08c93 0x1efc325898d00b6 0x74a2cdc4090f86 0xf3c54f811109ea) (w 0x13d460d89c483a7 0x173c44c883100da 0x1b44994b0d8b92 0xf740e98b0c9637)) (q (w 0x2cf44cf890e972f 0x22a444883150b92 0xf741eb83cf172e 0x2e6618d864c972f) (w 0x2eb6324886d0bea 0x19345e9c5cf1091 0x2eb45edc8b30636 0x166a5d6c3d7079e))) (q (q (w 0x1a044c3852f01c6 0x5d409a855c8b37 0x2334331807d11a6 0xefc58c80070532) (w 0x20b440689e10376 0x17242e788470faa 0xc6c32685f50b36 0x285a5f3c3cf0d4e)) (q (w 0x22c4419823105de 0x2f9c42885c90b9e 0xf3c5d68bdb07ae 0x2eb61ee8b0d07ae) (w 0x224418d864d1679 0xf3c5d68bdb9152 0x2eb65cb83dd07ae 0x33458b8b8911cd)))) (q (q (q (w 0x205c3bf831b0376 0x2bfc4fa83a506c2 0x2e5c5d6838b151e 0xd861ee83cf082e) (w 0x11920a9c11102a5 0x154c22b8b8116b6 0x13d448b477f8216 0x1734493877f102f)) (q (w 0xf5c45783dd112e 0x20940dd8299108a 0x21140a9887d1892 0x22bc18d84c10c9a) (w 0x23e4494890d112e 0xf3c1b087fd11ba 0x18721b0c3dd07ae 0x2e342cd8841156e))) (q (q (w 0x173c2fa84f5108e 0x2f4c18d864d0b92 0xf3c18d864d03a6 0x79a0e9cc2506c2) (w 0xc4c0a981110cf6 0x2ac20f3c3d7079e 0x245a0e9c3d703a6 0x74c45784f50eba)) (q (w 0x2c320e9c3d7079e 0x1a9c0e98b1307ba 0xf3c6128bdb184a 0x1eb20e9c3dd07ae) (w 0x1b456143618efe 0xff44cf467b9126 0x15c44038849125a 0x1eb618d81530222))))))) (q (q (q (q (q (q (w 0x1ab42a085c91861 0x239e27a87b91342 0x1eb44408681130e 0x21241fe864c961b) (w 0xe8c2cd88070b9e 0x270a326c31b161a 0x40c20883271446 0x2b9c4cf8699020e)) (q (w 0x4442b8892d1092 0x1a9c20b831302a6 0x1a0447389d88223 0x446088888110da) (w 0x173c63189b91091 0x166c41c819d09ea 0x44455889c101c6 0x14f2088c4170c9a))) (q (q (w 0x13bc31d84d1093e 0x181c2a082d10532 0x130435586ad083a 0x26843b4867d0216) (w 0x13d43dc87c3122e 0xeac0278987033a 0x51408889290d02 0x2e42088c1d3184a)) (q (w 0x1dfc366441187fa 0x211c42084570982 0x15c404e84108ae3 0x17242e784f50f76) (w 0xb7408b81a88823 0x1a9c20b8410822f 0x1f542ec4411984a 0x139c4f84571905e)))) (q (q (q (w 0x30c443c806d138a 0x1eec2b8809d0bb2 0x13942e485cf09ea 0x166e61286a7082e) (w 0x115c3108a6d1685 0x20b442083530216 0x110a326c7d5108e 0x29fc5ee8705008a)) (q (w 0x1b42c286ff08ca 0x1932022c09d0982 0x1eec02288490c92 0x13942e485cf09ea) (w 0x10442cd89c10d4e 0x1160888c25082e 0x309443e81530bb1 0x104602287ff0222))) (q (q (w 0x2d7c49b844f0025 0x19ac33184d1126a 0x2adc4698a4308ae 0x26e4422444f8cfa) (w 0x42c22789270b9a 0xc9433884f5122e 0x1ffc41281bb0822 0x1166128111008a)) (q (w 0x4464698655089d 0xb2208c0e316fd 0x261c3dc85c901f6 0x261a227c6810756) (w 0x19ec44c45858d02 0x309441885c909ea 0x25122cdc0450b9e 0x107c0d1819f14fa))))) (q (q (q (q (w 0x1766255804d083a 0x113c3c58473096d 0x1342558a1b08ee 0x13d43dc89591342) (w 0x8045a9444f8b0a 0x94c12a8a7f0b72 0x2204260806d138a 0x67c2278849125a)) (q (w 0x107420f82d105a6 0x10861d385630842 0x13d40368ac31235 0x19364248473925a) (w 0x19c63b189610b0a 0xe9c21086490c99 0xac43d844218ce2 0x1a042c2844f0f72))) (q (q (w 0x192627a891a889f 0x68c0cf844f0c99 0x19c42b1841d083e 0x24b45128880889f) (w 0xeac1d188b31092 0x1724210844f0722 0x1342558c608843 0xb4c3dc89591342)) (q (w 0x107420f80b10be2 0x237c1588116889f 0xd3a08bc0b10d56 0x1bb411281a902fe) (w 0xb7439d873f0dd2 0x1be438942dd8162 0x23c55581a901fe 0x1af4186830f05ba)))) (q (q (q (w 0x294436884d70b2a 0x1f3c3e4875512c2 0x107c058844f022e 0x13d42e48681083a) (w 0x150428c829881ff 0x26844b08a1b14a2 0x6ec07f87610ec6 0x11ca07fc56309ca)) (q (w 0x3fc08bc8490b92 0x2fbc499880e81ff 0x27843f941a980da 0x2bfc43f85350a6e) (w 0x20540d48811109a 0x2aa0d4c3a50752 0x6ec066861d18a6 0x20cc40689e1165a))) (q (q (w 0x6a4417882d108e 0xea41c983a50b92 0x108408b80ff0716 0x166c0e985cf184a) (w 0x26843b285d88157 0x3fe3a0894b12b2 0x45e43f845710f1 0x25644d087690bb1)) (q (w 0x7c4082870a8353 0x1b462081230402 0x67427a887d122e 0x1ffc340804f1826) (w 0xb2100c8451252 0x1ff449485cd01c2 0x309410088f911ba 0x2ac022889703a6)))))) (q (q (q (q (q (w 0x26844f1829881c3 0x2e8c35087610a32 0x1a042b183a917ca 0x1f42e8879c8403) (w 0x5e41e489170a96 0x147429584f50532 0x2e8c350869f0a32 0x218c34088dd0ac6)) (q (w 0x23e441281bb0402 0x14dc3ce42dd8ffa 0x1c2c03c81790a6a 0x22bc06689e118a6) (w 0x218c1e382dd0726 0x90c43e80f10402 0x20940dd81d31252 0x17344938c2501c2))) (q (q (w 0x23e4022889711ba 0x3062100c0ab0ffa 0x249c5f7887d099e 0x245c03689c508ae) (w 0x21f216ec82509ea 0xb741d483a51852 0x38410088451252 0x309402280ab112e)) (q (w 0x253a055cb3b008b 0x29fc31d82990936 0x130403682d1033a 0x1504303829d083e) (w 0x26843b48a1b0d56 0x9fc2f887b90f86 0x3864888681121a 0x2174100cb1b107d)))) (q (q (q (w 0x16dc44787b8853b 0x16641278b2f0b76 0x224407f869b03be 0x243c03689c5127a) (w 0xbbc14e88770b92 0x1a041d580e110ba 0x20fc0a2890d1222 0x3fe081871a81c3)) (q (w 0x1eec04e86ff16c5 0x309405580e0813b 0x2eca070c04503a6 0x1da450d8183011e) (w 0x17c43dc87c31342 0x23b40e98c250ac6 0x2444070890d0fe2 0x1b404e408f808a))) (q (q (w 0x1b4204ec5c9121e 0x251c4b0869b0b32 0x21dc04e88910db2 0x105c047885d15b2) (w 0x74c61285630d4e 0x207c48687f111da 0x2444055883f01c2 0x2b6442e408f808a)) (q (w 0x23c28183a910ee 0x38440f84171222 0x23e02280ab107e 0x262a04ecb95174d) (w 0x7ac1cb40ab889a 0x29442f784dd0662 0x1d0a070c9610da2 0x74e369876b03c6))))) (q (q (q (q (w 0xcc214ec98d01c1 0x74c072c0e503d6 0xc363e488de85bb 0x1f3c36889e70d55) (w 0x18ea187c6810f86 0x7439986070bee 0x15042a585530d52 0xe040b18388869f)) (q (w 0x14d400e869504ea 0xa743e441638642 0x58c2bc834f0f9e 0x22244498acf0e56) (w 0x271422680571732 0x1304304806d14fe 0x16c214ec1bb0d02 0xe5e44288ab159a))) (q (q (w 0xa74409875d1041 0x23c61284f5072e 0xa761ee83d7079e 0xf3c3ef8b990fc5) (w 0x280404e881c872f 0x1da44c6805b09c2 0x10243e187bf0c96 0xa74297858501c6)) (q (w 0xf5c1ee839707be 0x23c204ec681184a 0x22343ae829d89ea 0x13d423a8878872f) (w 0x105c18d875d133e 0x10861e782410d4e 0x80c27a8c411125 0x27421087e110d6)))) (q (q (q (w 0xf3c0478c25072e 0x274436439787ba 0xe5c44281e7114a 0x22ca04ec3dd07ae) (w 0xe5e1e7889b1732 0x27cc57e806713fd 0x2e62210cacd03fe 0x154c09f444f879e)) (q (w 0x121c4a683890532 0x15d400c8321019a 0x1fac11f836908b2 0x27144e682cb0b72) (w 0x1304036893f0c76 0x4fe17781ff0bfe 0x1a9c22787e1109e 0xe5c04e83cf011e))) (q (q (w 0x113e61283d707ba 0x108452d806114e1 0x17fc0ff8acd13e6 0x274227888510a2) (w 0xf3c1eb83dd072e 0x271204ec08f184a 0x2e6403683fd00ae 0x204c2578584872f)) (q (w 0x80c602886b159e 0x22243ef868103be 0x224c22b88991882 0x271402b83fd89ea) (w 0x179c57e442180da 0x25460c888f03be 0x13945f78879056e 0x23542d68587005a))))))))) (q (q (q (q (q (q (q (q (w 0x30942b184590fea 0x13d43408241011e 0x2564a380e0805b 0x10f44ac804d0db2) (w 0x1a0460983031832 0x181c59a85b481c3 0x18ec3aa86cb0432 0x1f3c3e685f70a36)) (q (w 0x154c1a7801d0e66 0x1c840b182990a96 0x2fbc56786af10fe 0x182426083650376) (w 0x58e0368a7f089a 0x1b6c29e878f1481 0x10742a082d30532 0x1da402682b79436))) (q (q (w 0x6740d189591342 0x13c0cf87b90f86 0x58c272804d8b0a 0x1084016845701c2) (w 0x2714226845500ae 0xd94340806d14fe 0x274047839709ea 0x13920b1cc250ac6)) (q (w 0x30642c2887317de 0x22343e489a112c2 0xff41a7c68111b6 0xe5c03689c500ae) (w 0x2d3a1fecc25011e 0x2ecc14c87630a32 0x2b24209817b0aa6 0x1f6c39083210b16)))) (q (q (q (w 0x6ec5f78acf0d5e 0x1824353841709ca 0xd9403689c5005a 0xe5c1a783fd01c2) (w 0x10866128563011e 0xff421081450099 0x13d40368a7f089a 0xe5c2b1834f02c6)) (q (w 0x136612808f013a 0x275412981031879 0x1bfc1a280570e66 0x58e304806d138a) (w 0x2eca1cbc08f184a 0x10241fec41f11be 0x25418287630f92 0x80c62044218d02))) (q (q (w 0x224c210886b089f 0x23c3ef8889110a 0x271402b834f09ea 0x30942b1839700da) (w 0x16cc4ae81828843 0x1a0450d86ab15c6 0x1da4576841c88e7 0xc2c23987cf0f92)) (q (w 0x13945f7886d022e 0x1e2c52044758ac6 0x1da415b44af8a7a 0x1f0c0ce81a31342) (w 0x1614027819f0f72 0x271427a8475028a 0x23c0368a7f089a 0xd3c026842101c2))))) (q (q (q (q (w 0x30942b1809d072e 0x1fd422787da856f 0x15c21080e1056e 0x134047806d138a) (w 0xe5c2b1834f09ea 0x1db2026cc25013a 0x29c1c4838102be 0x93c11385750826)) (q (w 0x10745d982d102f6 0xc8403686a7082e 0x251c38f875681c3 0x3843b0876312b2) (w 0x6ec56789d503e6 0x240404e85631052 0x1cf43048807100a 0x115c0478a7f089a))) (q (q (w 0xe5c44d84f51236 0x309403689c5009a 0x1384296822081c3 0x30544b686430c8a) (w 0x1d043a481a3033e 0x3840718bd9168a 0x20144728901013a 0x115c4968a7f0892)) (q (w 0xe5c44d84f51236 0x134612806d138a 0x57e227888081c3 0x309427a891b01c2) (w 0x3860268807011e 0x1d043b08bd91329 0x115c496815f182a 0x271444d84f51236)))) (q (q (q (w 0x30942b1806d02c6 0x201c4028901011e 0x13407088b30d1a 0x33404b8080809b) (w 0x15d411f84130546 0x4fc22b824f0592 0x224c2ff81ff05de 0x11340b18609109e)) (q (w 0x1b44e2805714fe 0x29dc2a0898881c3 0x13944d08c151436 0x4fe3408c131832) (w 0x2a042728c0b1099 0x1f0a0afc08f0b26 0x57c2c287b90352 0x3840168457027e))) (q (q (w 0x904353841706ca 0x11344e28609009a 0xd3c27a806d14fe 0x30940478163013a) (w 0x2c41568b0e805b 0x107c0be856b0812 0x1da40808305083a 0xbbc58d830f10d6)) (q (w 0x1a043ef8885109e 0x3ec10c8ab281c3 0x30644ac8c151616 0x4fe27a86810482) (w 0xc3c10c87550691 0x7fc177830b049e 0x217a0afc84d10da 0x57c58d82031882)))))) (q (q (q (q (q (w 0xd3c01680e1027e 0x58c4e2805709ea 0x30942b184c100da 0x13404e808f0b26) (w 0x1f2c60085b4805b 0x24b43a989930d96 0x181c2dc84551616 0x271444d88810432)) (q (w 0x58c58d89cd0c76 0x219c17784c100da 0x274026802d11ee 0x2a62016c08f184a) (w 0x5541c4896502ba 0x16942d586510caa 0x19f408583631606 0x1cbc466404d8636))) (q (q (w 0x75402685fd0bee 0x2b3c1b187010b16 0x6ec085867d0222 0x18243ea880d1082) (w 0x2884053404d8636 0x91c02981070432 0x2c3c02580a912e6 0x1eec48c8bb90b0e)) (q (w 0x2542e687630e46 0x30942b187f511aa 0x13d41ef83e1011e 0x25ca029c1e505ae) (w 0x1d8c3918bb90096 0xcc204ec1e505ae 0x2744a38961182e 0x794029810b0cfa)))) (q (q (q (w 0x30942b1831b009a 0xf841e7808f005a 0x1f42029c4f507be 0x2ee444c804b18a2) (w 0xb5c3b187230b9a 0x22244188893012a 0x158c0298ac50fbe 0x9fc016808f184a)) (q (w 0x13d41ef83e107ba 0x1ea40d18ba680a7 0x263419881e503d6 0x1f0c18383090ed2) (w 0x1a042c2840901c6 0x23f2070c3df07c2 0x223447881110b9a 0x14a09fc7ed1076))) (q (q (w 0xf7427a813f01c2 0x21fa029cc25005a 0x21e4070c1110b9a 0x5760a981558fba) (w 0x3094047802d009a 0xf740478ba5079e 0x1eb40aa882e82bf 0x2b2c319880a82ab)) (q (w 0x161c33c8457156e 0x224c2e6866f1132 0x57c0aa883110d6 0x309401684f500a6) (w 0x272029c3dd011e 0x22ac3dd810b177a 0x312427a80950b9a 0x1f8c45088a510da))))) (q (q (q (q (w 0x14c5a581e71066 0x158c1eb83e107be 0x30940478609005a 0x1d8c3e483fc80a7) (w 0x1a043e98837012a 0x1d8c26e8b4e812b 0x38204ecbe513d2 0x5742b840e18fba)) (q (w 0x2f7c19f415d89ea 0x3c4567866f062a 0x20344178841077a 0x14640dd829882c7) (w 0x286c52884e50a82 0x1d843b189a112c2 0x58e0b1817b97ca 0x18ec23b849f095d))) (q (q (w 0xac416887d30532 0x10745f285410c0e 0x1da42558a1b0d56 0x1f0c0ce81a31342) (w 0x1614027819f0f72 0x13043408563028a 0x27441d8094809f 0x2ecc576830c812b)) (q (w 0x276340841d083e 0x1d844d0847301f5 0x20c4419830b013a 0x5ec340883b0fa6) (w 0x13c04a816302ba 0x30942b1805309ea 0x20ca027c08f005a 0x1c5a026c831009a)))) (q (q (q (w 0x2e1c0dd80cd18a6 0x1e92029c85f1042 0x25627285cd159e 0x24d4088844d14c5) (w 0x1f4422b80550c66 0x14c27280950cf2 0x22c204ec3dd0c12 0xd8c02a81110b9a)) (q (w 0x22ac5de810b0cfa 0x13d4026809d1696 0x30940478609005a 0xf741eb83cf009e) (w 0x1f5c624404d864a 0x10ec0ef8a5b105a 0x16c27084110892 0x1efc325813f131a))) (q (q (w 0x102407184f50f86 0x3094026852f0b0a 0x13c0478681005a 0x79c436404d87ba) (w 0x57a02dc3d71696 0x276026805b09ea 0x20c443586f31639 0x27427a8155109e)) (q (w 0x30941ee804d00b6 0x136027808f005a 0x16e56780cd0e01 0x27ec2a080a50e81) (w 0x27628c84dd0532 0x286c20e82ad0305 0x2bc4d087690ad6 0x27452887b90f86))))))) (q (q (q (q (q (q (w 0x210402d8833060a 0x203441681bb09ea 0x16e2b1883b0fa6 0xd8453a80cd109d) (w 0x130401684e5012a 0x3094027808f0c12 0x12a421e8242814b 0x1a041a183031832)) (q (w 0x13d4052805282ab 0x13c02d8155064a 0x134016808f0c12 0x1540884053984a) (w 0x22ac4428ab31162 0x13942e681bb013a 0x309427a808f0b26 0x17340888c5a80ab))) (q (q (w 0x12404687df0fea 0x1f0c5d189a10ed2 0x14c02a8a510f72 0x158c02d8155027e) (w 0x13c0478609005a 0x126612804d09ea 0x287c029c0f11845 0x156406882f105a)) (q (w 0x29b4232823316b5 0x1f4422b805b94ea 0x235c0528343012a 0x309427a86090982) (w 0xb4027804900aa 0x54c43c408d811e 0x54c07040959126 0x14e1e38052813b)))) (q (q (q (w 0x274427881310d6 0x2560478c25012a 0x14e42f805310f1 0x21fc08b805b0fa1) (w 0xa453a88b080b7 0x1b4412285e710b6 0x1da43aa8961083a 0x2761a187cf0f92)) (q (w 0x181c3da84b310c9 0x27450d86ab0a82 0x13942e6805300b6 0x15404680950686) (w 0x1304340802d0092 0x13427a804f011e 0x1ed44324049984a 0x17fc416885f0b9a))) (q (q (w 0x150430382d10c76 0x1da450d86ab083a 0x16143dc87c31342 0x13c02684f50092) (w 0xb40478c250982 0x2d9449a40498d02 0x2adc0888a750c66 0x1734496867908ae)) (q (w 0x2124403808f184a 0x13d448d802d0092 0x1ecc416402d8092 0x212440683a901e2) (w 0x1261c583151332 0xe2c1018815068d 0xe4c419404d8cde 0x126024804d1092))))) (q (q (q (q (w 0x5cc03e80751775 0x313c629404d82ee 0xc5400a80ed15ea 0x14e34a895a809f) (w 0x15aa02ac22703b9 0x240202dc31104b6 0x309a046c8db0d02 0x17bc35240958d0a)) (q (w 0x2962f18a84813b 0x2692070c52b0139 0xcfa088c8d50fea 0x23c40884117841a) (w 0x4fe04a89508223 0x54e0c9851109e5 0x55641485371245 0x57645683d11129))) (q (q (w 0x13a0afc5fd0c6d 0x28da027c137189a 0x156435c41638d82 0x1ae035846082f7) (w 0x6a618183051109 0x29c51f861f0d6d 0x2ec31f41e78cee 0x1a9205dc6150e66)) (q (w 0x193c277422192c6 0xa6c56e42438caa 0x260c440425b814e 0x249c337887e8533) (w 0xade286855c8563 0xc1e268855709dd 0x100c1c082c70d7d 0x5dc05a8172858f)))) (q (q (q (w 0x90e2a8824282ef 0x3d607a80ed0e0d 0x1b3c4b0876112e9 0x1a1c1d4874f12b2) (w 0xc360f9824c8613 0xc464f2896f0e61 0xf44507896317f5 0xd3e3088744868f)) (q (w 0x2a721b0c5fb17fd 0x28fa1b1c3d905a6 0xc4c1ad439792e2 0x7145b9802a87bf) (w 0xff6101825487c3 0x2ab2208c6910a2d 0x108635086a50d0e 0x2324429839d113d))) (q (q (w 0x6c0a1443b97c6 0x11120a1c6910d1e 0x48221ec20d03f2 0xe455141138226) (w 0x113e33b870c8073 0xe0a22ac229176d 0x181214bc389052e 0x6a230c47d090e)) (q (w 0x2872239c6030bf6 0xad435544758ce6 0xe0215ac3e506de 0xe5c1ad43e584ea) (w 0x2a0c19443978cee 0x1f0c3df898d0f2e 0x2c9a23bc5eb0be2 0x12a61df81af04ce)))))) (q (q (q (q (q (w 0x12ae13782e10549 0xf9c1b881870d59 0x195c1f68b00830f 0x8645eb43e78ca2) (w 0x4043aa834906de 0x60402544af8616 0x133e34a866c8967 0xe0a270c4c50c7d)) (q (w 0xa6c12d86b90326 0xe0c146838884b7 0x77c0f68938851b 0x146e30a8af08a2f) (w 0x982296c2191379 0x15ac35580c5039a 0xbc1f1802310b6 0x31c0054023856a))) (q (q (w 0xdc435585db039e 0x2e15a802f0ad6 0x9620e7c1c30871 0xdc42b581290256) (w 0x70c00241298d1a 0x13c212cc4390862 0x267a130c4d3020a 0x14444d1455995d6)) (q (w 0x18cc2ab802a8ae3 0x1dc22c2c4d109d6 0x165655780e1012a 0x4fa2cdc06d04a1) (w 0x42408e413f81ba 0x17dc2fe80128b63 0x16de2f988c68b6b 0x16ee1df84a902e9)))) (q (q (q (w 0x13a61b884e90d3d 0x24bc27a81631231 0xe4c0dd85d9805a 0x91455d8c568bb7) (w 0xdbc0be82af0162 0x4043cc841f0692 0xf4418587690eaa 0x2c3c28f89788bf7)) (q (w 0x2c40bf8569128a 0x1e6420f82af048a 0xe4c34f86a1091e 0xc2c1a4834b0d0e) (w 0x129c059460987a2 0x1de40008225048a 0xd1c0a4814b0e32 0x4c44a88027134a))) (q (q (w 0x13fc15981d10bae 0xdc41b781850192 0x18243b08767015e 0xf44185834b0692) (w 0x1f0c34f86a1091e 0x634383930bf6 0x175c2b481490a65 0xdc41b7841f09fe)) (q (w 0x1d3c4ac86cf0ec2 0x1a8434f848f0002 0xf4418585fb0f86 0x209a059c6870726) (w 0x1f0c49089870bb6 0x1a1c05985fb09f2 0x23f447088010726 0xcdc07987148293))))) (q (q (q (q (w 0xc7c5be8aee8297 0x92c57741d18206 0x1092112c31d0452 0x1c52122c1a50746) (w 0xd720f8c9c303e2 0xc4c00c81030fee 0x2fac59888468497 0x19bc5f585c48567)) (q (w 0xc4c4878045005a 0x243a022c92f118e 0x19bc235838b005a 0x23c022892f118e) (w 0x1c52022c92f118e 0x25c0338bbf08aa 0xc4c57789c303f6 0x16440144455808a))) (q (q (w 0x13d42c58919131e 0x2cc45f58bab0e2a 0xc4c22a88470496 0x115648780450cee) (w 0x11ac19c81f10565 0x11541e541f18626 0x2a7c3be41f183e2 0x243c02281f10802)) (q (w 0x13d45e0891883e3 0x243c18981f101e2 0xace075847a83e3 0x7c43c1810b0485) (w 0x1165e88921008a 0x70c08580690245 0x200c18989030dce 0x173c4234045808a)))) (q (q (q (w 0x116022878283e3 0x52e5f585230295 0x1b1c121c4f91241 0x10c222ac433121e) (w 0x71c121447b85d2 0x52a22ac90f08aa 0xc9449382b108d6 0x1b40a68ada8297)) (q (w 0x1154215842d008a 0x7c20a6c14b03e2 0x90c0e3843905f2 0x52e0a5890f029a) (w 0x173c07d87b90be1 0x10da07dc68707c6 0x15fc2638a07081e 0x141429e414d8d8e))) (q (q (w 0x13042f98a4f0afe 0x1b1c0e3814b0786 0x138c22c8bd11242 0x5362a8814c83e3) (w 0x1aac12e812d0dd5 0x61c15a8ac71436 0x1a1c05789a10ad6 0x1ee44ec890e8487)) (q (w 0x53449783e30486 0x24840e381f11232 0x209c1c5880317a2 0xc2c1e088650786) (w 0x22c449680451132 0x269a0a5c14b076a 0x524496414d8d1a 0x231c02288991162)))))))) (q (q (q (q (q (q (q (w 0xa6c0b240458296 0x13d42ec8919038a 0x1b0402286931006 0x231c487802d125e) (w 0x5265e889210296 0x7c60a588c70756 0x96c26382f500b9 0x1c5449780790d82)) (q (w 0x13c3278651011e 0x219407e8c4b019a 0xef40dd81490752 0x2f4449081f1104e) (w 0xc540a588c71006 0xdca022c92d008a 0x564152404f860a 0x1760d784a904ce))) (q (q (w 0x12c207ec2290619 0x120a4c3b907d6 0x52e219843905fa 0x6f40d7800508f5) (w 0xca20f8c3b90296 0x12a212dc3050732 0x74c2ca415782ae 0xac60dc8a60854b)) (q (w 0x2dca005c68d0015 0x1b40858a3b1356 0x5945b0829a856b 0x24bc27a89190aa2) (w 0x2484401890f005a 0x21fc20b8a8b17a2 0x24bc34986c1008a 0x2f44490890f005a)))) (q (q (q (w 0x11443f84171516 0xbd60f6847682cb 0x105c54585d9121d 0x24840dd804510fe) (w 0x1024487430d97a2 0x21fc182830d104e 0x5944588687008a 0x3741524165925a)) (q (w 0x2f442db8920854b 0x594022887f0012 0x782022c90f125a 0x27143fd41658b9e) (w 0x1c6c02b805109f2 0x3600b800d002a 0x5635c86290d7d 0x2ca200bc5f70c6d))) (q (q (w 0x24f402240518bee 0x7862d6836880af 0x112186c5ad08b1 0x163402243698b0e) (w 0x103e30a804486e7 0x11222ac5bd0089 0x16fc02244598b86 0x11ee2e0804488ef)) (q (w 0x8ea11fc5ad047d 0x16b42ba423b8b5a 0x12c633c8044894f 0x112263c6730089) (w 0x163c02242318462 0x161e30780448aeb 0x1122c6c61b0089 0x115c022458f8c2e))))) (q (q (q (q (w 0x8d611a804488af 0x112115c22b0089 0x8bc02245918b72 0x8de11b8044845f) (w 0x112119c2330089 0x1f4402245b793b6 0x16f631080448b73 0x1122dfca130089)) (q (w 0x296402245c1949a 0x171630680448b87 0x112136c26d0089 0x29cc02245d9938e) (w 0x17ce4d980448bb7 0x112306c8750089 0x167c022460f946a 0x185651980448b3f))) (q (q (w 0x11230bc7390089 0x2adc022461b956a 0x187e55e80448c3b 0x112310ca750089) (w 0x13240224385870a 0x18ce37180448993 0x112322c7d90089 0x2a9c022464b8de6)) (q (w 0x19c646980448c9b 0x112339c99b0089 0x1b7c022467993c2 0x8f62d6823c8cf7) (w 0x11234cca930089 0x2c1c02245218a42 0x1af64f680448d5f 0x112365c7810089)))) (q (q (q (w 0x2d8c02246cd96f6 0x1b7e5bc80448db3 0x112371c7910089 0x265c02246e98dee) (w 0x17e02f80448dd7 0x112376cb5d0089 0x297c02246f395aa 0x1be64ce80448def)) (q (w 0x11237fc99f0089 0x2bdc022465b8cb6 0x1bc637880448e0b 0x112386c7b50089) (w 0x79c02246dd8dba 0x2ee05d804483cf 0x11201cc5ad0071 0x113c022447588ea))) (q (q (w 0x15662ac8044889f 0x112389c7370089 0x16b412540458a36 0x18641fc86ba8497) (w 0x1ae262806a8a37 0xdf41bd8073014d 0x584154894304ce 0x1e409a815b135e)) (q (w 0x341df8495093e 0x2ef40858ad280e7 0x10cc0ca82f682b7 0x34335865f0872) (w 0x4a61cd8128832b 0x24ea11cc2bd0471 0x34053437b801a 0x160068004814f)))))) (q (q (q (q (q (w 0x1faa1bec00d0e05 0x3437d439b801a 0xb0600682c08b5b 0x27fa0b6c00d02d9) (w 0x3416746fb801a 0x1c0e0068a06859f 0x28fa14dc00d0535 0x3405e4715801a)) (q (w 0x1b9e00686e6817b 0xb82001c00d0005 0x3422242e1801a 0x12160068484888b) (w 0x120a38cc00d13a9 0x342234483801a 0x11060068440888f 0x1dba38fc00d135d))) (q (q (w 0x343a84723801a 0x1cbe00687328e57 0x6ba2cfc00d0b3d 0x3430f41af801a) (w 0x18ce00686328c3f 0xbda399c00d0e99 0x341bc42f7801a 0x1a66006869886f3)) (q (w 0x1b62365c00d0d95 0x345b546d9801a 0x1ce60068b728e6f 0x1a1f8c00d07e1) (w 0x344794007801a 0x1cf60068b588e77 0x196a39fc00d1841 0x34623465b801a)))) (q (q (q (w 0x1bc600686f08e93 0x1323a6c00d1889 0x340f3404d801a 0x2ee00680ba83cf) (w 0x1bba12cc00d04b1 0x341cb46ef801a 0x1d460068b68872f 0x10f2254c00d0951)) (q (w 0x34255443d801a 0xf8600683e08957 0x1722ddc00d0b75 0x340a5405d801a) (w 0x7c600681f08297 0xad20abc00d02ad 0x344e942b5801a 0x29c051842e801b))) (q (q (w 0x3345f940a3800a 0x152217c01904d6 0xd6a02ac32104e2 0x8d42ec827194a6) (w 0x1d9e08380a68ea7 0xd62240c3210901 0x2dc4456476b820e 0x10e417e86e68edf)) (q (w 0xeb450847798866 0x156403386e68efb 0x10c41f987388eff 0x141c147818ef2) (w 0xafc38a840a8707 0x18e406081990536 0x1d72060c6b70d6a 0xc1444a88ad0802))))) (q (q (q (q (w 0x67c20f42bf8606 0x5ec053463987aa 0x103c35a417b8e06 0xcee189833a8ebb) (w 0x98208bc0f3022d 0x6c42d6478388ae 0x7a3c0c7810f17 0x25223c7c3170632)) (q (w 0x4d42dd47918732 0xa3e170871f051e 0x6f41dc8bb102f1 0x208c0028075019a) (w 0x1ea6001890a8f4b 0x6f420b89bf10f6 0x208c0668923000a 0x7f410382128f5b))) (q (q (w 0xddc285801f0f46 0x1e943d681711492 0xfb41dc80cd00ea 0x208c00281bd07de) (w 0x1dd42f4853e837b 0x5fc36d8bb30a3e 0x107c1b18aaf0162 0x242a103c3af083a)) (q (w 0x23643fc82a5854a 0x142e49183af11ea 0x1e8e263840f0d6d 0xc0c3a181eb0a15) (w 0x28aa285c92310c2 0x1e960ef874385f2 0x1d3c4a389610a15 0x13f4247832c8a17)))) (q (q (q (w 0x1aac5578a510da2 0x1eb61d786811436 0x1eac3d8c36908e9 0x26843df87ad124a) (w 0xd0410d87411296 0xebc46c88431496 0x864181892310c2 0x285a10dc50b137a)) (q (w 0x81c461834185f2 0x25ac4a587650f7e 0x86447a88d90ff2 0x142c1a589bd0436) (w 0x81e49188610606 0x1ece4de821912ed 0x1d8c4a389610549 0xebc47a88d90ff2))) (q (q (w 0xb443ac42a59246 0x1ecc46182a5083a 0x86c10381df03d6 0xebc28589bd0432) (w 0x111a103c92310c2 0x254471421b8b16 0x1a041f48aaf01c2 0x236427a8a29124a)) (q (w 0x252c3df87411342 0x173449183af1496 0x1eac43082071216 0x2e7421242a58482) (w 0x230c1ed83d912f2 0x136c36187750a66 0x24942ce87a30916 0xa4433f86430d0a))))))) (q (q (q (q (q (w 0x1fe4557869f1646 0x1d1c4aa88f511b2 0x17244a587bf0eca 0x17ac0f6830312f6) (w 0x247c49183af079e 0x15821edc861040e 0x125423343e98ce6 0x5bc58c44478932)) (q (w 0x1d44228876d0902 0x18ac0848467014e 0x9a418380150c32 0x111c29c850516ee) (w 0x57401586930cea 0x248c004853b082e 0x57200ac90b079e 0x1344461802b168e))) (q (q (w 0xac45028bb082df 0x5be036816f05f2 0x2f64071852f0049 0xd0c491816f1046) (w 0x131413980a684d3 0x1cbc461863b02ba 0x1adc2f2855b0d86 0x19d4308868f0d7e)) (q (w 0x2b3c00f4481879e 0x22b46098a051046 0xac1f1868105f2 0x17dc2c48481124a) (w 0x114422682691656 0x1b41a189230892 0x136459c81228917 0x814327801f020a)))) (q (q (q (w 0x16ac38e848103e6 0x12ec59585f70b12 0x1ae2240c06d08ce 0x2ddc2ab86910c52) (w 0x1efc52889250cea 0x208c26d8bd91296 0x119c240816f04d2 0x158403680150916)) (q (w 0xd0c49183af1216 0xf6c4308207079e 0x156200ac2a51086 0x8c417c89710dce) (w 0x81e13a848482df 0x225433b873b1799 0x172448f830d002a 0x1a1c204882284d3))) (q (q (w 0x48448588ad1762 0x1b415f89c90846 0x19dc49185cd1086 0x5444a82690216) (w 0x115c55085be84d3 0x12c2f78b9e84eb 0x1efc1238b9b0f22 0xf4c1ea86e10eca)) (q (w 0xe543e387471296 0xb5c0f283af060a 0x225413a85608097 0x1b62134c269002a) (w 0x42c2b0427580da 0x3f4032801e854b 0x158215fcbcd05ee 0x1b2c2cf80691476))))) (w 0xc7c134802b054a 0xf562e68015112a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6287856492972325566014228819009542),(1,53199119357137852752724021),(2,106115691405456),(3,1126002723462160541),(4,995364242830393397),(5,4259869748675034944385513616801067344997818374),(6,58337054090500026745225269),(9,128657491853445),(10,1008900880973881397),(11,1153052362263011536),(13,128657491853459),(14,128657491853475),(15,1008895386771816544),(16,94905178138069340432818202),(17,285875021662148324810427388638745753214757267080126470),(18,93394131665626430660116500),(19,14499618272979467206722),(20,129757741490339),(21,17047486656),(22,69824693149756),(28,59546311992061824982884455),(29,547232368000786668223638765713),(34,9445881518896750977126),(35,7563903741933061734533),(36,8449423973029750571036),(37,170157135778610027539399635918723584671750),(38,4462595634781988683334969405374588),(39,94905178115550792137392154),(40,1126030764498788522),(41,8670816494189718904986),(42,8338770590665645785251),(43,824255500174557286),(45,94905362591999278646140963),(46,584366036150313937223810293917),(47,1148543813490761830),(50,125905893924997),(53,108864805871761),(57,547231461933678811951114969221),(59,66498484090639526938181777),(67,860284297596444808),(68,131403183644834),(70,25636626511),(71,15301861441),(74,1711436583985127484),(77,465521978473571079637641101456),(78,14020088496555383291949),(79,207993875831552098353216012292),(81,619028357250304586020698833040),(82,131403183644839),(83,11678236816),(85,15369609380),(86,8671001142324062691491),(87,3383611),(89,2535553765614793221825510685204486),(92,1107986125593690260),(93,77380661056013466147627110),(94,12819243169),(96,77380661420849021799203008),(102,102815948365981),(103,12080390196),(110,1387155418501259283),(112,14020088492707092594733),(114,11363577188362316259333),(115,207993875130472236912331505668),(122,9371761230047985442942),(125,314474552673940234574508777517),(126,1031424931794329763),(127,824247802385170516),(128,3547451),(134,9076653868811560411283),(135,122060220588179),(136,529870376669163829950157144080),(137,963870385748721800),(139,9003042535651170205829),(148,28683385836118142332270315980964047803659843584004),(151,100616052662420),(152,234973840395912376422046390803157348393671558875545618),(153,453139857517967260161749966992),(158,986391685037916307),(159,34714098371528315478912651073175307223134724210692),(161,9408969993261010895003),(164,869297544702066845),(165,1153027620096925856),(166,1720444882952609847),(167,6936768500367971164203),(168,25942680003081725013854013281011702741382419578886),(169,123160269340827),(170,995408225913012252),(171,7121285480700766822549),(173,118209782374560),(174,8264979114614571147327),(175,1153052361860186317),(176,507612242114560930430376452229),(177,140202833797280),(178,21104029927424591744049876652955770886),(182,11879686302),(183,106115154387046),(187,8117414155484147122321),(189,633902378359595176130824749200),(190,792376530320781445275872280607),(193,53171067177950769392573704594652364806),(195,945881095376892745279219318815),(202,77379185424586056477778080),(205,1153061708850094270),(208,11806353092076122857503),(211,34714232175998011382568290275386300969195655241734),(212,102266795630643),(215,106114550341789),(222,554655475318145275068488089628),(231,1153027620096835729),(232,9408663729242949976211),(233,8052879221495280024446808461721604),(236,100616052572307),(240,1144045712696524903),(243,77380661420814381813465190),(248,140750441898141),(256,99517412835368),(259,1058448728246075524),(264,1026919682631073957),(265,539798683283568282616250826892),(266,68915413338628502156542084),(267,1711436585126092860),(269,125909316288644),(271,1387144423317872676),(272,1445724207111176252),(273,15301640289),(274,9408663733092046110883),(277,92919941062758),(279,96218610196582),(280,100616656707686),(281,96218475946086),(282,100616522457190),(283,100617059360870),(284,819752450236145826),(285,783718705347706983),(286,819752450236145767),(287,819750800901554279),(289,4605276767710225993095929937688930790211428381),(290,11806353092075653038109),(292,125905893957801),(293,9076622342513986003047),(300,1153027620096925872),(301,1387177408666705956),(303,11275083816),(304,135254360244371),(305,1148524020133937302),(306,14499438098204019703812),(308,1148541061825298485),(310,71938096822548198619160678),(312,945860547770304753549825794170),(314,100616656633958),(316,1144042962843959422),(318,3144083010451462239192467322085426),(323,105564659490869),(324,14020088501504192290861),(326,75564874330933331781591194),(327,8117436689976502100125),(328,4612140932570844381229),(330,19647332235249081842450464),(331,75564874330933331513000077),(332,134698496720948),(333,140200551866512),(334,14361993295),(338,15033884823),(344,106114214764692),(345,824258248349737096),(346,118210453495977),(347,1144036915261628574),(348,1720444884831944751),(351,567044244959870043192495497312),(352,131403519107230),(355,631424986976067841270991962287),(359,1148524020402225309),(362,11806488200064943906857),(365,11806208974137992650769),(366,65969186582495076837594343561932980230),(368,7121285482900595490973),(376,8707732492637753811089),(378,38388006913683853471555629),(379,106114751733918),(387,1148553159608295574),(388,93998594453823910320685101),(390,14362927207),(391,130571663156617975836426300),(392,563000534916046868),(403,89070240825468),(406,33551602663466231138893870),(407,93091900251240875354857492),(410,11543519276),(411,103366241058964),(413,1099004215442186373),(416,12953395366),(418,1031424931324518536),(419,4612122903329330618397),(422,93698245035230814309597206),(423,1148549311250399316),(425,11611119761),(428,104465886920854),(432,1099007517064011940),(433,11806479192865353621549),(435,1008900880973963325),(436,15369789542),(437,129757473153200),(441,15772442726),(444,7564011842070027419788),(445,6420241650806150021252),(446,75564800543957035869487248),(447,855787295844155546),(449,75564985015906321535549584),(450,9445881492508136243302),(455,102258943959085),(458,1387141124380270633),(459,1148518522240180390),(461,15100919969),(484,269902968788186869195566759980),(490,8264916044978334375977),(495,1107989974220185766),(496,139649654988945),(498,75566534551416262752616611),(499,9039773894212406599853),(500,115460754710440176677503078),(504,4503237213223493965460985716383892),(510,1031423832282701960),(516,4612235504314728464413),(518,1860053722890649650),(519,17114718310),(520,9408839397670125191322),(524,4237311745022750506392440503135045280143114246),(525,1148555908588691606),(528,114856365416451480232886332),(529,140200283398294),(531,131403384955016),(535,75565907353110007013286051),(541,105565599924285),(542,1031440325292630162),(543,1603406818917769252),(544,108312768168068),(545,109412279795844),(546,116009349562500),(547,14832738440),(551,1148542162075721830),(553,130307430326404),(554,1108016365385072742),(555,14430036070),(556,1108009766435995750),(560,130307430506668),(565,134153036538003),(566,88521222914112),(569,1067479020399337619),(570,140202900504678),(571,1108016365384810598),(572,100067035119783),(573,130855172620390),(577,120407396073604),(580,106115020128413),(584,129661279064764051601522700),(590,108312365498509),(592,38388006945207401595723824),(593,1153061706299465897),(595,100067035111527),(596,7121285480700766822554),(597,584378730055891841214181515404),(598,103366241058949),(599,71949049537185222856821988149455970359),(600,16577650790),(601,29017097646578666389602313),(603,12913153249393756520478),(606,1144008871808311349),(607,1153052360249286801),(611,17114783846),(612,130857052069990),(613,11806776430440088936477),(614,4949474977864302633156053547901084),(615,74357940975877835846017202),(620,135254830145683),(624,140753461706897),(626,1277980),(628,309521886043619291002078380058),(630,122060220711062),(633,1008928926708973726),(640,8449410519962276364451),(641,105558753910837),(647,74357940935343790536409266),(651,6235612041992783437861),(653,1153061707239137455),(655,1711436583984922653),(656,118210654707814),(657,125906699329699),(659,125357614235780),(662,1396207697866973237),(665,2150173130585465956269840052797468),(669,15034196124),(671,14020088505351476314141),(673,98967321632820),(676,1648378493627318318),(686,1144036915530088606),(687,1144037465621479582),(688,1835222),(693,94905362591999278646181930),(695,1391681010508718133),(696,122608030015634),(697,11806488200064943972400),(698,15235047526),(705,3416421),(706,1108005919286411456),(707,16040943718),(710,140203773485158),(711,16040452198),(712,131404995551334),(714,980563363678953434772801028141),(717,11342758052),(719,869295345343004774),(723,125907236135081),(725,129757741613220),(726,12953460894),(728,968361891486400648),(730,130307497607301),(731,118211594076262),(732,125908511146086),(733,66498041364285305107202188),(734,118208641286246),(736,115460865350339236939645030),(737,1153061706299474022),(738,1148542161538850918),(739,1144013822027276414),(746,125909249466541),(748,130854165962854),(749,1148547660305006694),(756,123315045777652445849600045),(758,125906229469350),(760,14020097521898190503981),(761,1099008066819752038),(762,125356406538292),(765,8782585446581245311371742926004230),(772,63144820938417278664254574895078760454),(774,1099008066820087910),(775,1008915724783845462),(778,140203102093414),(779,1153061709117907046),(781,135255702159462),(782,15772344422),(783,824251650474573926),(784,8449577159745693040742),(790,1153043015273152688),(791,9482693894969058492552),(793,9445881521095035961446),(794,14610172612439680614406),(796,11806208974139200626717),(802,4990032371242582009589378387992629),(804,14362312789),(805,125906229502054),(806,9445881521096176820326),(813,8375637058864567959654),(824,118211594346598),(828,129205167038566),(829,122060220317798),(836,882795696851353733),(837,7896026206651404181640),(844,1031424931324412006),(845,1387141674270367780),(855,1153061708178784358),(861,1153061708313116862),(862,1099008066820014182),(869,869295344202203238),(870,855784545856962662),(871,3416379),(872,1711437685778645052),(873,14647012050793696116740),(874,3547433),(875,1157550457016320096),(877,15089787958356128956422),(878,135255702421606),(879,1153061704151736422),(881,9408902456309097799782),(882,3547421),(883,106115691372688),(884,1031424931995656294),(885,1108016365586137190),(886,1148518522239975526),(887,108312969625746),(888,73753182891128349166551142),(889,100616253915238),(890,89070240825423),(891,74357276726433804014887014),(892,8449433037409314996326),(893,9076653868811560493200),(894,774708206148550700),(895,855784546461098086),(896,756693807639068712),(897,140200686117008),(898,1108016361559580774),(899,1144003375592931454),(900,105564391399488),(901,1026909785281298532),(902,130856783634534),(903,1098984424501321892),(904,7121298999746791547037),(905,9408947487356763840614),(906,140200551833744),(907,963859390498111574),(908,89070240858244),(909,89070240825428),(911,106114751766686),(912,810737003167514676),(913,120409074065540),(914,2531625),(915,864780198695960640),(916,97318120980524),(917,986391133604241540),(918,134156191047876),(919,11879653534),(920,1387177408666705940),(921,5192928274452904473698458448142490),(922,1031430430090764452),(923,968369588738982036),(924,12953436321),(925,1108011415703576745),(926,99517480542344),(927,1031427131153162397),(929,12953395364),(930,128657491853396),(932,100616656683166),(933,8043699253277296517204),(934,95668854358174),(936,11678261405),(937,945860545704246891047264665702),(938,3547447),(939,1396149973036736534),(942,9445881521099733975142),(943,65304572438518137999434587650488680454),(947,100616992120976),(948,3547457),(949,104465886920863),(950,96767761850508),(951,8265109725056917569594),(952,14610298737421724516418),(953,11806488200064876781609),(954,15053020595190753755202),(955,1148520721598988442),(956,1153027620096893088),(957,140200014921887),(958,11363649242107526488084),(959,7121267467952061489254),(960,1153027620096893089),(961,135254359826534),(962,134156191047844),(965,12953460897),(966,1067481769849749549),(967,1008905834346872928),(968,1711436585125765173),(969,2287666511357753344020),(970,9076622340864248823952),(971,3449189),(972,11806208974139200823344),(973,87970057216021),(974,1053967671761666148),(975,71333523232275341860118673),(976,11437733514808555659314),(977,1153061709118160998),(978,12953395237),(980,554650336719207501008298573877),(981,125359359328352),(982,63478344428853673239700496770534850605),(983,837764099160416317),(984,140203101831270),(987,1053962173263740972),(989,16577388646),(990,1098981675319402643),(994,8449451058406706356308),(995,2398355981899552628777),(1010,118209782366374),(1012,1053962173263904832),(1015,11806208973589176516653),(1017,1053962173263806516),(1035,125358687682645),(1036,1099004218327728261),(1054,1098984424232886429),(1067,1031430429688012966),(1069,1396185707433091110),(1080,19647258416744840498020384),(1093,11437481259347111985199),(1105,121510666272797),(1107,71334187369106840803901597),(1116,125906699329669),(1118,71333560125763489614766213),(1127,103366241132677),(1135,1720444884831445023),(1141,63307059402984346203805621696369754118),(1143,11806488200064876847136),(1149,517250301749798462151743692890155155562524),(1151,11806353092076257058845),(1153,118210252169394),(1155,1107986125593821331),(1184,1098981675453816980),(1186,193133457167108237248782532614),(1187,3416373),(1188,1711436585125773371),(1189,3449141),(1193,1387141674270367764),(1194,3481957),(1195,9408830389920846012573),(1196,3383607),(1199,75566940623001157109244051),(1200,3416445),(1202,118211594469559),(1203,1715907196317302816),(1204,11806353092076257107997),(1205,11363757329598632009764),(1208,11342758033),(1212,517249968732870609721648218416342255255558),(1214,128657491853436),(1215,11363464594523139973161),(1216,1153027620230996127),(1218,125359358795872),(1222,3547445),(1223,9408938480160462266546),(1224,564532698138107373520033136656),(1225,3449143),(1228,1031427680909017257),(1232,3383679),(1236,14462598659850004201478),(1238,1031430429688086701),(1240,1153052360450777257),(1242,756693254527254568),(1243,99517815881782),(1244,11342708886),(1245,139653278580777),(1246,1396149973036736550),(1248,105565599014965),(1249,1098977826827477125),(1252,1107986124989816982),(1253,6494042136800291741832),(1254,8449401514412490408072),(1255,11400380600668360351776),(1256,100617461850248),(1259,1153061708850094302),(1260,1711436583582261277),(1262,1144036915530088593),(1263,1711436584052031547),(1266,1711436584052023349),(1269,7932901677101242024083),(1271,69218899221673709832339484),(1273,125905692598408),(1274,98967589756989),(1275,96218610188424),(1276,1396146124611698710),(1277,1387144423317872660),(1278,1148543805906665556),(1281,1107991623756079254),(1282,96768365977736),(1284,837768498280669245),(1285,1144019866924589109),(1286,14020097521897922068509),(1290,13960249513),(1291,11812544678),(1292,8117414164280441471121),(1293,1720444885033271358),(1299,15301836841),(1300,9408870925058687369302),(1301,11812544676),(1302,38388006873147058308923428),(1303,117660629770304),(1304,117659019305046),(1308,1108007019066613958),(1309,118209782218888),(1310,1153052362329874629),(1314,10738704517),(1315,69217681669002059599462444),(1319,14832738502),(1320,1711437685778513980),(1322,1031427680908771372),(1323,8265010643660253265948),(1326,1387190602873364533),(1328,11342708884),(1330,1153027619627049120),(1331,123159664394325),(1332,15034138709),(1333,1098978926540390548),(1335,10662569380665836568582),(1340,869287646882594961),(1341,8449617691592382103648),(1343,15101100168),(1346,128654404575399),(1347,9224227824150619857043),(1348,1062970472097415308),(1350,1445724208050831420),(1351,102266661511229),(1352,1031427680908943508),(1354,1062975420973555876),(1355,125359158239364),(1357,13288743048),(1358,11806479192865823391789),(1359,118210252169397),(1362,963875879145414709),(1364,1711436584387829820),(1365,38387896057571878182969366),(1367,1711436585058664493),(1372,8782597818727640525625098340900870),(1375,10671521928),(1376,100616052662408),(1381,134155788370125),(1383,118210050629779),(1384,125358017388681),(1385,10738647173),(1387,96768365985937),(1388,99517413531805),(1391,75566940623001156505264311),(1392,9371761233896812986494),(1393,14093884496543895527471),(1394,982944340424173133789904551940),(1396,792728653515522181),(1399,1148518522240180368),(1401,1107986125593821343),(1404,9003042532351829778565),(1405,122060220711091),(1406,135805525598372),(1410,628940037776913478527738871934),(1412,67404551139950653372268684),(1415,237708063293524588113074192390),(1416,130307497607292),(1418,12214607926),(1420,8080529691580627828893),(1421,12148121769),(1423,9445795929613713809566),(1424,73752924452054386326397076),(1426,140753461944496),(1431,14020097521898660306997),(1433,15302197372),(1435,1053962173935091798),(1438,15302197332),(1439,8154271620879914369064),(1440,995401079154278453),(1444,7010586999660775391376),(1446,864793388674162741),(1448,8080529691580627656851),(1450,860280448701612165),(1451,5172633493308538213648956292317342),(1453,11678236809),(1459,207993875130472240211067715588),(1462,1099004218328064164),(1463,1153061708313092311),(1464,118210453528759),(1466,9408695264887715373203),(1467,1148548761561784510),(1473,4685765761137155350569),(1474,89070979162196),(1476,89070979162236),(1477,7748194942241065255946335701008450),(1479,63473212966840317992277348378045153346),(1481,17046683745),(1482,119686534126683053747314694),(1485,11806208974138261184544),(1488,864790645130305600),(1492,8449455557607280443525),(1495,1098981675319500884),(1496,1008895387510153312),(1497,53171067135856878937267547814341345286),(1498,8264956589474239889504),(1502,118209782374532),(1503,134152566636691),(1504,118209782366356),(1505,11275133012),(1506,11275133025),(1507,14362091604),(1508,117659019255848),(1509,117659824562228),(1510,123156577443936),(1511,8264956585624875335776),(1514,12885696576),(1516,11363577188362450542621),(1519,1031423831544315944),(1520,99516675170428),(1521,102266124640317),(1522,11806479192865823367209),(1524,1753185),(1526,8043699253277296402579),(1528,572008833682432038),(1530,129757741351045),(1531,14362312801),(1532,73752739953079104916455520),(1533,11806479210458210877469),(1534,269902968419197943425664385065),(1537,1787976333079535634),(1539,92919471194260),(1540,8449369984815508521044),(1542,12147925020),(1543,103366241058844),(1544,140753461968945),(1545,4612235504314862706717),(1546,124826276897700968265080885),(1550,855787295575810195),(1551,1153047412648313005),(1554,15033425985),(1567,118208238706824),(1582,11363577191111229612061),(1583,115463853326514027334213663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481078 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5442182b50ac1 0x5413488950056 0x29a4188876e856b 0xf56491852f01c6) (w 0x29a44d085cd0b81 0x52445683950e82 0x248c34083d51046 0x2b4c00f4149854a)) (q (w 0xad415f86cb0de6 0x9a444a802b054a 0x1c9419842b5802a 0x47c02c80d9048e) (w 0x242c0a482d10246 0x6c449183af03ca 0xad41fa83590432 0xac4308925054a))) (q (q (w 0x16600a889504d2 0x164421806d1581 0x9a401582b50362 0xcba02cc015112a) (w 0x1b9c4568a7901b2 0x1eec366898d1406 0x1eac2f885c90f86 0xac1528059123e)) (q (w 0x5444a8269124a 0x564308923075e 0x1bcc5698bcf023d 0x172400a887b0d96) (w 0x2a7c2b04059923e 0x6aa0a4c01510f6 0x182c0a888df14de 0x1f0c4d086e50d56)))) (q (q (q (w 0x1bcc29789d90f72 0x3ac00f890b0396 0x23d446c87f901b2 0x5443d868110c2) (w 0x1a408d41519246 0x22b439c80a902a2 0xf3c1f583f30dce 0x20f419d88230292)) (q (w 0x249420b80590cde 0x5443d831304c6 0x121c5ab4059854a 0x247a052ca85014a) (w 0x90411d85cb0052 0x2b5a0a4c01510f6 0x29c0a48843176a 0x188c3158619081e))) (q (q (w 0x1ddc0a986b90d7e 0x2a7c0818107014a 0x21ec34984230802 0x46a0a4c677002a) (w 0x3ac1e581518ea2 0x1a400f846b0206 0x8d43d5866f0676 0x21ec18986ed046e)) (q (w 0x17340a48059002a 0x80c5fc41499086 0x8a44c2866f0676 0x5443d81490462) (w 0x524152835e8293 0x5443d83130cee 0x242a02cc0590056 0x16e20a4c9230a5e))))) (q (q (q (q (w 0x210c2b087ab0b9a 0x1cd430786f682a7 0x173445684b106d2 0x1a843dc895910b6) (w 0xac2b084e30292 0x210c49189250d02 0x5443d8059112a 0x29ea0a9c1530432)) (q (w 0x6ae1e184890f7a 0x6ac41183b302a5 0x21ec01588611246 0x1eaa0a9c7ab002a) (w 0x5443d81530cde 0x1a042e483e882a7 0x247c2f887b91342 0x249432986550cde))) (q (q (w 0x248c1d9801510f6 0x80c3a141ab90c2 0x5443d802b04c7 0xa964c2826982a6) (w 0xc5445683e30485 0xecc00a887b0602 0x149a121c8611246 0x270c036845704d2)) (q (w 0x1a843dc82a50486 0x16444a84e30292 0x5443d89250d02 0x218449183b302a6) (w 0xac20a4c5610356 0x524411815301e2 0x52600a887b0056 0x208c461846d059d)))) (q (q (q (w 0xe741d98367115a 0x54e0a488611246 0xda420784c90ac1 0x52442185cd0f56) (w 0x90e2d686328357 0x190410680b700fd 0x113425d85ab1512 0x1a9449142698bfa)) (q (w 0x5741858308854b 0x12241de88c3115a 0xcdc152852f1046 0x16444a892310c2) (w 0x258400a887b02a6 0x190c2ce415d8e9e 0x160c491869f09b6 0x77c352874f12c2))) (q (q (w 0x54c491890b02ba 0x9620aec74f12c2 0x1cbc1a642a5876a 0x1b40908abf01f2) (w 0xac6491869f0c8e 0x1e0c06980a50711 0x95412983cf176a 0x2afc0ce872f083e)) (q (w 0x1a4c18a8121024a 0x131c00088ad00da 0xac43e187690b92 0x23d446c87f91186) (w 0x52402c88951246 0x5443d81ab02a6 0x260405340a582ba 0x94c36f822f0e06)))))) (q (q (q (q (q (w 0x172403686c305f2 0x2960a481ab014a 0xe439786310c2d 0x1842d485a504aa) (w 0x19a433283170f1e 0x1643378203067a 0x5443d81ab0292 0x247c2f580a48073)) (q (w 0xe643089230072 0x1b412885c90455 0x3ac00f81ab176a 0x5443d803901e6) (w 0x744c78a6680b3 0x1e3c0a48acb0f0a 0x162c53d866f1216 0x3ac00f8059123e))) (q (q (w 0x5443d803901e6 0x15d41158474802b 0x166348866c8073 0x241a052c98d043d) (w 0xbbc51540d3863e 0x1cc20a4c0150243 0x1d3c350894709ba 0x17ec00080b30f86)) (q (w 0x1e0c2b040b38d0e 0x7f400f85c9098e 0x105c015801503de 0x2dd200fc91f0292) (w 0x5261df879f0536 0x541778249003d 0x5dc1be8172803f 0x5c428c827c82a7)))) (q (q (q (w 0xc141cc868702f2 0x2bc4d0802282bb 0xc4451687b912b2 0xc141cc868713ca) (w 0xa840ef825a8047 0x179c3ad82c51296 0x6442748371014e 0x8c28c8173024e)) (q (w 0x1c0c3738925112a 0x23643fc815d00ea 0xf3c00a83c504fe 0xc1449183990d0e) (w 0xdbc0a787908047 0x1d044a580af0f7e 0x3645d8873103de 0x1a1c1cc83050046))) (q (q (w 0x21ec1e781bd115a 0x248c2368ad90e22 0x230c1e2814505d6 0x1ea2011c015003e) (w 0x7c461801505d6 0x1b44f941279246 0x53e00a85c9123e 0x99c0a7858f04d9)) (q (w 0xbac12c8739085a 0x7c4618015076e 0x25c3a64127824e 0x1c3c32883e70146) (w 0x49c43d81fb062a 0x230c00a83b705d6 0x2c6c00a401f803e 0xc14204890a8147))))) (q (q (q (q (w 0x22b434380a310f6 0x8c4118923003e 0x8e348817a803f 0x29a02bc77f00ad) (w 0x1eaa051c2ed05be 0x2dc42e6802b00be 0x13d41888915115a 0x248c297801f1086)) (q (w 0x12345fe405f81c6 0x9435280950d06 0x9fc47a88d91826 0x14bc00f8843002a) (w 0x2f644a587bf01c6 0x248c1d8805f112a 0x192c3d5405f9216 0x210c00a85cd012b))) (q (q (w 0x17e02f887b003e 0xac61281b90019 0x242c00a8923124a 0x2f32015c05f1046) (w 0x7c04a4127803e 0x15c435a4095802a 0x286425f80e90286 0x10d41fd87030e66)) (q (w 0x131c20786c3059e 0x25443d802b0012 0x105c1798a570372 0x242c00a827f1246) (w 0x56093805f1046 0x28a2015c3a50165 0x249400f87ab09ea 0x49c00a88c3184a)))) (q (q (q (w 0xa2c17040159216 0x17e25d86ae803f 0x1b04251839b02c5 0xe9448040958982) (w 0x28aa059c8ed005a 0x22ec17c836b0b42 0xc3404a89050166 0x1b42608a7f08ca)) (q (w 0x2ce27c88ec812b 0x173441d8095002a 0x2542e488f8812b 0x12c422b8458812b) (w 0x50e01688ec824f 0x520a7c49f1529 0x1b1400a415d8382 0x5de363801482c7))) (q (q (w 0x520bcc1bf0029 0x1b0400a417b8376 0x6ee25c80148357 0x520dec5370029) (w 0x153400a41bf8aa2 0x7be2a780148383 0x52136c5550029 0x15b400a427d8aa6)) (q (w 0xac626080148517 0x5215ac4c30029 0x14d400a41c7838e 0xb162a58014857f) (w 0x520dac1b50029 0x72400a41b38366 0x7160e280148393 0x52167c5810029))))))) (q (q (q (q (q (q (w 0x15ec00a42df8aee 0xc262be801485c3 0x52188c5790029 0x158c29d40158afe) (w 0xd362b184f2865f 0x1b221afc5630abd 0x2641f043678ac6 0xdf6361851a86d7)) (q (w 0x18e20afc4bb02bd 0x25c05d43918722 0x6060c08c5e8177 0xbd20c3c68d030d) (w 0x105c00642f5875e 0xe560e382ce801b 0x29c2d6858f0c7d 0xb3c0c781c90737))) (q (q (w 0x124c009418f85be 0x19021eac46508c6 0x6fc4eb43db8562 0xc5c37a43e18cea) (w 0x3cc37a43e78632 0x23b427c817687d3 0x229439f881a87e7 0xe4c1d5887310b2)) (q (w 0x50c04783a50752 0xfcc45d8901120a 0xfce47684f90356 0x2d6c23284f90569) (w 0x23b433d8109014e 0xad4232440988ae 0x108e13e80a716b6 0x132416584090166)))) (q (q (q (w 0x102622b85b906d2 0xa72216c203177d 0x117a204c8ed0812 0x116622b84358562) (w 0x442236c45708bd 0x22c27a84f908b2 0x11bc23480930122 0xb02240c8ed08e2)) (q (w 0xb3c31b864104fa 0x2b4424c849b05be 0x115c158848108ca 0x22c27a84f90222) (w 0x11bc23480930122 0x10241f988ed08e2 0xb0608a833c8223 0xb04204c2b10029))) (q (q (w 0x25443983f30caa 0xb0657d84ed0222 0x146419f811505c1 0x179c34f869d0716) (w 0x25842e4899115fa 0x2414340808d0f92 0xb04275864f0cea 0x11a404980910116)) (q (w 0xfcc480847108de 0x13b4088809510e6 0x80c4c8411595f6 0x22c2e685c91076) (w 0x11bc23480930122 0x44404a887308e2 0x17340884115822a 0x2f044e483e88583))))) (q (q (q (q (w 0x21cc33e83130216 0x521f4c111012a 0x20ea240c2b50392 0x43e08782c107d2) (w 0x48c21b810905ed 0xfa61f9806d038e 0x5741e181951331 0x27642e4881b1322)) (q (w 0x229404687c912c2 0xfa43818005120a 0x22c24082c11076 0x11bc23480930122) (w 0xfcc476890108e2 0x656088809510e6 0x50c04783ab0091 0x44404a88731202))) (q (q (w 0x116c29e82de8287 0x162c4c785a9089a 0xaf411f873d062e 0x19bc10185ed04aa) (w 0x1b4087811507e6 0x44404a88731076 0x65445d8143120a 0x4562e48110821f)) (q (w 0x4544c882c1021d 0x11a404980910116 0x206a087c47108de 0xf9c4ec89990786) (w 0xbdc3878065114a 0x2404160883b0406 0x17244c8866f11da 0x24c234846f0122)))) (q (q (q (w 0x25443984710116 0xb040a1408b8222 0x1f244b0808b1176 0x9f40df8905011a) (w 0x2cc476829d021e 0x144c28a866c8117 0x246286850e811b 0x12049c1ef0621)) (q (w 0x1e043bc409580ea 0x27ec5c1800a8167 0xc145a6821f07ae 0x1fc446888a9107e) (w 0x8c4375400b90ee 0x3c00c820e821f 0x4460ea823a801f 0x1dc208ac08b0c69))) (q (q (w 0x22c4d441438116 0x83e04586da832b 0x9a11dc08b0ee9 0x22c29940278116) (w 0xb0604583c8853b 0x1062098c08b0261 0x22c58743c98116 0xfa60458b9487cf)) (q (w 0x2ae21f9c08b11d5 0x22c5d944198116 0x69e04581a688d3 0x25e2237c08b1289) (w 0x22c0c144718116 0x59604581648307 0x17a2240c08b11f5 0x22c25944858116)))))) (q (q (q (q (q (w 0x4a604581288913 0x4fa245c08b0b29 0x22c000413f8116 0x12e045804a8003) (w 0xaa246c08b0c11 0x2e0c42e402b8116 0xb443b88a9107e 0x1b4c08a408b9412)) (q (w 0x12ce05b863a8927 0x1d7225cc4f713f9 0x161c00b44bb898e 0x7240da839a802f) (w 0x293c568439b82ee 0xe6c23682cf08ca 0x1db2260c2b108ae 0x6cc0494085810a))) (q (q (w 0x8cc00e8b5b1472 0x16e43108465089a 0x1874258845708da 0x13d448942338562) (w 0x8cc26dc91d0987 0x2e4c12085cf1256 0x1b9c48144dd8b9a 0x48c0ad84e980d2)) (q (w 0x108a0adc10b038e 0x16e422b84ed046e 0x13d448e84238216 0x13744dd85cd1226) (w 0x27bc45544ed9726 0x108c11944f390f2 0x71c0bb82ce8a17 0xb2286c8c10012)))) (q (q (q (w 0x141459b450f874a 0x144e00b82cf002a 0xe941d5839309e5 0x145601684f38752) (w 0x19bc56581c70a25 0x2304286817710f2 0xda427684f50a2a 0x9042e6850b0562)) (q (w 0x21dc0d48a2c8a1b 0x21741ae83b30712 0x18c0ef800f06f6 0x195c32786510cde) (w 0x6640cb8193103e 0x111c0a782f305d2 0x18b42ae81bd1596 0x5428c85050e8a))) (q (q (w 0x71c0bb8017059e 0x53e28582b106d2 0x22c007837b0711 0x1f405081990326) (w 0x6f418884a50aba 0x22e23e86510cae 0x157403f8193052d 0x22a428c8311094a)) (q (w 0x1f0c1e783d714a2 0x22c40f841902ca 0x16ac233803700d2 0x90423e85fd089a) (w 0xc943f888d10562 0x1aa203fc6510cae 0x14641888541171e 0x1b4428f8a51091e))))) (q (q (q (q (w 0x1a0420c87c30f9e 0x13ec4ee82fe8117 0x18ec5c58007046e 0x174c44888a908ee) (w 0x1aa41ee83d70c0e 0x193c45f88d10d5a 0x6a62f385410ca2 0xbfc027828d1151)) (q (w 0x6640c9863b04ae 0x161c2f280a1012e 0x13ec27f87450aba 0x5b42c7863a809f) (w 0xd4c3a28093014e 0x120414e885d0ba2 0x6a43e78101009e 0x1a0436885e7091e))) (q (q (w 0x195c40f850311a2 0x13e15883110ca2 0xb5c5cd8489048d 0x1c10c885d03ca) (w 0xf74303889108ee 0x22a435682b90d52 0xfcc4d087690daa 0x1fc42e687b90f86)) (q (w 0x1e328864f103e 0x1504003804f14a1 0x22c34082410622 0x23443f888bf0a06) (w 0x13e27685cd0562 0xbfc21280a907cd 0x9cc3a582d505a2 0x1da445485470c76)))) (q (q (q (w 0x1c2c385f70bca 0x29443a287c307e6 0x1fc0278519057e 0x24241b486810ca2) (w 0x140c045881f0a16 0x23443f8814f117e 0x9042e684ed0562 0x75c37740078a1a)) (q (w 0x179433c800f009f 0x1e1439685f70d2a 0x2b7a007c3690b0e 0x1ab41ee88910f76) (w 0x24c18882b70a82 0x3c3a282bf0d2e 0x1064005881f02f6 0x22fc3f888d1064a))) (q (q (w 0x17341208b3d06d2 0x26343dc89a1015e 0x1d4c07f400b8f86 0xc543dd833b06ba) (w 0x15cc45483cf1122 0x217416b877317ca 0x2b2c00588770c96 0x142c1b482b10d02)) (q (w 0x22fc12085cd167a 0x1f0c3b487b91342 0x11dc11b88908017 0x29c0b2858f07ba) (w 0x6cc0bd81c5103e 0x1fc446886a7000e 0x244432785cd06d2 0x90459e866f10ee)))))))) (q (q (q (q (q (q (q (w 0x4241af4007917e 0x115c2db858509d6 0x195400384f71212 0x1e2e686a70c9e) (w 0x115c25885850e89 0x1fe27b89090c3a 0x22e34a86970e89 0xda40038acb00fd)) (q (w 0x1fe2e68241167a 0xea443b864b10b9 0x2c52840ff874a 0x1fc48880ff0d4e) (w 0x17341208b3d000e 0x11744e84165917e 0x176400786dd0dde 0xf5c44888a90f76))) (q (q (w 0x1cb43c2858707ba 0x71415580a68353 0x1514188832d0366 0x268435586ad0a82) (w 0x123c0d4841d0ec2 0x59428c800b0da2 0x17dc484863b05a2 0x1a9c2e8861d0b0e)) (q (w 0x244407f868111a2 0x2cf4003807f0562 0x59645f85cd0482 0x9fc15581c505fd) (w 0x1504160832d0622 0x268435586ad0ba6 0x6a6168841d0ec2 0x21dc1a98419103d)))) (q (q (q (w 0x217404985d5014e 0x1da420f8be5033a 0x6a431d830f0b1e 0x1a042e787f111a2) (w 0x179c0b2874509f6 0x294428c86d1091e 0x22fc07f86a70016 0x2b2c03f82b11222)) (q (w 0x90459e8369000e 0x135402740938b9a 0x1a5c046866d0712 0x224445487bb0636) (w 0x24c1e783dd07ae 0x1b442f385a50b46 0x244407f86a70016 0x5943a288bf00fe))) (q (q (w 0x2cf41b480071596 0x54a003c5cd0482 0xb02005c6970272 0x43a027c48f0ba6) (w 0x14a4516407f8f76 0x85c2ce408d8762 0x1d1c4a589550f7e 0x17f43a240938d36)) (q (w 0x70406080ff8bee 0x43e26384bb081e 0x1acc0a9c72f0c7d 0x71400a416584da) (w 0x20fa0d4c2b1014e 0x5b4397885d0f8e 0x1c5418f86fa83af 0x95403080670e36))))) (q (q (q (q (w 0x1ae210bc677044a 0x1d12123c675037e 0x1ad44eb84bf0d22 0x95e35d86770e2a) (w 0xa3630085f90e89 0x2a1c1c082070e89 0xf8c45483b91632 0x148c38d4207879e)) (q (w 0xc541da846b022e 0xaae15a8014852f 0x243215bc2b108c9 0x105c00342b98b92) (w 0x6d40e480a685ab 0xc3e0b6863c85ff 0x28e218fc007107d 0x85a196c4b108ae))) (q (q (w 0x206438d437b85de 0x19bc3348319062e 0x17343258b3c8773 0x147a100c2010482) (w 0x172416043e7873e 0xf9c35085d7091e 0x1d8c057896106de 0xf4418586870ec2)) (q (w 0xfce24c853c8583 0x304348868f0e89 0x252202fc40f00be 0xbe43164419873a) (w 0x1176189877a888f 0x11f60da827d0029 0xe7440f81f11151 0x171431941f18766)))) (q (q (q (w 0x2c9430285df0bc2 0x3ec489840f0bb6 0x15c15288911152 0x21740f88b3d05f2) (w 0x244415c890d0402 0x114c0798abe80af 0xac431f84670e5e 0x126c30240fb80da)) (q (w 0x3ec5e385210c3a 0x103c2638b3d00be 0x15c45f808f1226 0x1af202bc2b90402) (w 0x3ee2078615147a 0x1a4430b864d0485 0x2b2c07d85f70e8a 0x3ee02b83690cde))) (q (q (w 0x2162f985fd0109 0x1c6c0818b5b0235 0x70c04281f90666 0xcec04c809705fa) (w 0xc4c2cf80b3107a 0x21610080570cde 0x244c48484f7029d 0x21448880fb0c42)) (q (w 0x90e02b81f90406 0x1b4418b84af0f85 0x1144489871b07c6 0x80442e81f101f6) (w 0x244414b88a90d0e 0xda42d480851122 0x90c2f985e7177e 0x12ea042c0570cde)))))) (q (q (q (q (q (w 0x8ac38d40fb8382 0x80c40c859b177e 0x43a0f8c3690cde 0x244c4fe869109ee) (w 0x19bc2f980ff000e 0x15c0f8883f010a 0x3fc26a8058821f 0xda433784c700be)) (q (w 0x7e438d8319010a 0x16602b810f041a 0x20fc02c80071225 0x16602b808503e2) (w 0x1c6c25082291121 0x28ac4e18bbf05a2 0x80c1dc866f0bda 0x1642f385cd107e))) (q (q (w 0x80442e89110752 0x1c6a02fc057117e 0x20fc1018bf5177e 0xa402c866f0b9a) (w 0x15c131805f00ae 0x16202fc0591786 0x89c38d40858b9a 0x19bc0328739177e)) (q (w 0x20fc42b82f90406 0x1d32042c057010a 0xbe421b83f907f6 0x244c0428bc30406) (w 0x21602b805900be 0x1d3415881b30029 0x3fc02a84f70382 0x270c38d80290b16)))) (q (q (q (w 0x2efc02f8913062a 0x43e02b866f0406 0x3c40f8c3b90679 0x80c5d7810f0796) (w 0x19bc10085cd107e 0x43e042805700b2 0x263c2c581170e55 0x644205831506ea)) (q (w 0x155c30c84110d72 0x19bc3488b6f09a2 0x19d41a1808500ae 0x17c489810f1212) (w 0x3020c8c145065e 0x22a43498269069e 0x21445f8201068e 0x244c08789090cea))) (q (q (w 0x514197891100be 0x21602b819101fe 0x19bc41f820303e1 0x16402b85cd01e2) (w 0x1692042c085103e 0x134426980ff087a 0x2c7a060c66f0cce 0x64607f87450932)) (q (w 0x6445b786190351 0xac400a82df0316 0x6fc4eb80c109de 0x242404280570cea) (w 0x21602f8913021e 0x1d22060c1bd0e89 0x173441f820308ba 0x224402f891300b2))))) (q (q (q (q (w 0x1c6a02bc057010a 0x148c337846b1172 0x78c1bd885c80b3 0x6543af8265107e) (w 0x17e0ef87f111a2 0x109441f82d11455 0x224402f81a305b6 0xf5c1e883d31226)) (q (w 0x77c1c8838d060a 0x27ec06d821f005e 0x3fa02fc05710ee 0xac41ed80150382) (w 0x2162e4890d05a2 0x2b8c1f48ae508dd 0x1a341b886cf0f92 0x51c042891305aa))) (q (q (w 0x107420f819d0162 0xbc06d805f12d2 0x1fc4468821f13f6 0x21dc1c8838d060a) (w 0x141407f405f80ae 0xac41ed8015059e 0x11c2042c19d034a 0x24444f283e70a62)) (q (w 0x21420f83d308de 0xe343f888d105a2 0x22a41c8805710ee 0x244c136872e81ff) (w 0xf5c0ce8085002a 0x91420e84250562 0x43e02b8877071a 0xf440ff82171121)))) (q (q (q (w 0x23bc20f885d1226 0xb4407f808505b2 0x172441f890d021e 0x17c4a587bf0b9a) (w 0x15c43b88a9071a 0x28ac55f872e80bf 0x77c06c883f00da 0x251c10f89fb0b9a)) (q (w 0x21dc454805f0ec6 0x1e6c4fd405f80ae 0x1d8c4ac89470eae 0x22441e887990ec2) (w 0xe343a8806d1582 0xb9c168805710ee 0x41c08d40858e5e 0x78c5b3836c81ff))) (q (q (w 0x43e01783050502 0x17fc4f2856907b5 0x1074087885d1222 0x1b3c4b0876113f6) (w 0xa543a78959128e 0x85c10c8891137a 0x1fc446881df049e 0x1b402b8877071a)) (q (w 0x93c2968890821f 0x4945c281f3044a 0x25643b2841f033a 0x43c10f87411296) (w 0x207c02b8877071a 0x2e140e8410f80da 0x85c1a282050e36 0x207c08783d11122))))))) (q (q (q (q (q (q (w 0x40c0a8410f80da 0x94c38d8b85045a 0x60a08dc34500ca 0x3e45f88aab0ace) (w 0x674127811d0432 0x107420f81df01b2 0x1d043b0821f13f6 0x1a3408d8891182a)) (q (w 0x1b4087891307ae 0x15c43b838d0fe2 0x20fc15c881f010a 0x17e2e6805f1152) (w 0x11ba042c26d061d 0x1e4405882ad0506 0x1074477856b02fa 0x1f243b4810112c2))) (q (q (w 0x1a1c1c683050f9e 0x1fc047410187ae 0x224408086ab0c0e 0x1c1eb883f0056) (w 0x21dc20b87f111a2 0x406488868700ae 0x8c433480bb0dd9 0x43e41f80bb889e)) (q (w 0x75c42e828d0c79 0x79c1e782b50f8e 0x15c43b86170f46 0x21412b411b881e) (w 0x1ec459e4085851a 0x1fc4468804b0432 0x6ec3a2404b8482 0x70408d80850d1e)))) (q (q (q (w 0x43c025885d04ae 0x244c207802b1122 0x1fc446889110202 0x12e02b8877060a) (w 0x12c05d84b91679 0x23440158910810b 0x2ee02b88770fe2 0x21605d80851121)) (q (w 0x148411584510e35 0x2ee1b481270f06 0x2424047883f0962 0x21448984f7000e) (w 0x1be2025c4170096 0x12a042c6990206 0x244a025c8a900be 0x90459e80070f62))) (q (q (w 0x21743e288a880bf 0xeac1d48393103e 0x3bc07487068203 0x46e397824e821f) (w 0x6ca06ec0dd05b9 0x1cbc084812309f2 0x51e489806d07fa 0xcc20a8c66f0859)) (q (w 0x8fa018c0330062 0x19419d825105ce 0x80c337801100c2 0x60e27a891c8067) (w 0x27da0a3c913028e 0x3ac55f4191845e 0x166c1298ae10e5e 0xdac053419580da))))) (q (q (q (q (w 0x8ac2e38abf024a 0x24ac2e48191032a 0x1e520a3c06d028e 0x64651d810b06d6) (w 0x29920cac2b108cd 0x2448941a382ee 0x16ec07a88831262 0x33446583b702e2)) (q (w 0x1c1c0b0827881eb 0x3d41bb81370272 0x6bc1f7871f076e 0x232c002807507da) (w 0x17e425541d1819a 0xac42248a1483af 0x190c294859d03cf 0x25543df869f0d4a))) (q (q (w 0x173c42587471296 0x1b430f41f18762 0xcc418180d9113a 0x173c42581f10652) (w 0x920f8c3b10b92 0x38c29783310b2e 0x164431d42018762 0x7b42f581f0842f)) (q (w 0x212c0ef8120843f 0x48649881f103d2 0x4842cc82011225 0x486498821f10d2) (w 0x7a6158817b059d 0x9bc3838b5104f1 0x229c15482a100f2 0x1cc38341f1819a)))) (q (q (q (w 0x3d2039c0cd026e 0xedc00f805d082e 0x4e40398278803f 0xdfc149801e80bb) (w 0x105c0e8805d076e 0x1417981f0803f 0x7e1db801f05e2 0x12a420b816b01e9)) (q (w 0x2540b8407380ba 0x141c282807307e2 0x12a400f849f04f2 0x9e200fc3b700ba) (w 0x56409c826706f2 0x2c142548189035e 0x29a02ec01f076e 0xaa413384970186))) (q (q (w 0x1c1c0208161006a 0x1f40ba8137026a 0x1c8c1c14035819a 0x4e42dd807500f2) (w 0x55c01a82790d2e 0xedc00f828f00ba 0x1c1c03c81d6803f 0x7c23f848717da)) (q (w 0x29a00fc3b7019a 0xd619183830276 0x12f445a801f1055 0x10da00fc3990762) (w 0x27d202ec177038e 0x81440c40498092 0x256158863680e7 0xac416740f58bfe)))))) (q (q (q (q (q (w 0x55e15a80048277 0x5662ba822b024d 0x45616c82d30229 0x91a0b0c1c50555) (w 0x5d60df81610e2a 0x3764b080dd0915 0x6be0e281b3014d 0xb3a094c05b0251)) (q (w 0xfd43b5403b8076 0x29c186806a83a3 0x8b439c812283af 0x42c37781d683e3) (w 0x8a40f88103020e 0x75e3a1816f045a 0x75c0e882f704a5 0x1e1413d41d180da))) (q (q (w 0x2bcc1ac864f07fe 0xaec39782ef020e 0x8a40f9850101fa 0x18457440fd863a) (w 0x1c5c18e8aee83af 0x24220f8c06100ce 0x26641c58201805a 0x23c18981d11182)) (q (w 0x87e0e888c1123a 0x802112c593011d 0x247410f8879154a 0x1cea10fc1d11182) (w 0x19dc0368085061a 0xc342314227843e 0x1b410f8669089e 0x1ac18682308457)))) (q (q (q (w 0x87c1158aef072e 0x245c2e4823080d7 0x1bbc128422b844e 0x19dc11580d303e2) (w 0x9d2035c06b043e 0x8a410f867715e6 0x245c2e4806b063a 0x1cc111406b844e)) (q (w 0x240c32b8669177a 0x42c36685c900d6 0x7145a441f180d6 0x2ef42778ad304fa) (w 0x42c481866b03e2 0x1e520f8c06b0cfa 0x2b4c5aa81c506a2 0x1ac0f8867d0216))) (q (q (w 0x89e0e28122843f 0x1e544dc422980ce 0x42c10f8bbd0452 0x26e210fc06b0cfa) (w 0x2ef2115c06b0216 0x1ac085835116aa 0x10412a422d83e2 0x2f0408c81f1017a)) (q (w 0x90e035822d0456 0x64435886b30c7d 0x2f44e4844309b2 0x2fc5e0811903e2) (w 0x8ac33e810b0f2a 0x2fe121806b045a 0x2fc4b282610889 0x19f408589c90486))))) (q (q (q (q (w 0xb4441406b80d6 0x13dc03540bf90ee 0x7c603682b68233 0x49401d816b059d) (w 0xee0e280670186 0x19a41ac87130ecd 0x8c43dd8aef0e2a 0x25c0c4813282d7)) (q (w 0x41c18980eb023e 0x754266808e8267 0x2b4c08f844501e2 0x2bcc32a8133082e) (w 0xd741ff80970f2a 0x47e08383130cba 0x2b4c22285cd0469 0x2bcc3ca811f1096))) (q (q (w 0x41c04b83130cba 0x60a08fc13308ba 0xd5c0cc810709de 0x60a08fc45d023e) (w 0x1174189811f0fca 0xd742e687ba823f 0x212c0838313023e 0x4443dd411f88ba)) (q (w 0x244a088c35906ba 0x4ba08fc45d023e 0x1ebc016412f831a 0x3c4199820900b2) (w 0xb418f4133811e 0x4cc0c1c3390716 0x47c1898417025e 0x19bc047412f87fe)))) (q (q (q (w 0x4bc08881828267 0xc4c20b811f0266 0x2e2088c1070142 0x2d6c11340b98626) (w 0x47e1aa82c9014e 0x212a097c3131781 0x173423a413389da 0x5dc17f84368307)) (q (w 0x1bc18581288313 0xdcc267406f80e2 0x13d40ad885e80e3 0x1f94088811e8253) (w 0x217c08fc06b1206 0x56e189885309ea 0x56a0c6c1ab0f45 0x56e42e884d09f2))) (q (q (w 0x49a0eac1f9148d 0x170a113c2350aea 0x1a4c0c6422b8356 0x6fc20d8174845b) (w 0x13d40d5885f0216 0xe94016886909f2 0x219c429815b10ba 0x5d60bb83da82b7)) (q (w 0x29a0dac1b50b59 0x13e4094418b8316 0x10c2094c85d02b6 0x56e0bb8433036a) (w 0x16a20dac5cd1059 0x6fc00a424386d2 0x21a40d582b110be 0x217401684f909ea))))))))) (q (q (q (q (q (q (q (q (w 0xd945f1841f033a 0x946094884f07a2 0x4c212ac1ab0811 0x32416084ff091e) (w 0xdc434f86a1030a 0x2bc34383930002 0x25641a5876312c2 0x61e8830b0ec2)) (q (w 0x219a05ec0bd0029 0x21543eb82510002 0x222a064c129109e 0x58414d412987b2) (w 0x7040c2c2470263 0x13d4434885f0356 0x3244288697005a 0x3c419f425190ba))) (q (q (w 0x203c18a866f03aa 0xe2c1d589f5027a 0x94443380c910a2 0x6ac1f041d5866a) (w 0x2b3c08b86fc84a3 0x203c18a866f0052 0xb41c583ab13ea 0x21442fb825110d2)) (q (w 0x13d442f83350192 0x6d212bc86710ba 0x1134233846d00da 0x75415882570f6e) (w 0x217427a885f066a 0x75618681f0836b 0x95e42f84f510b9 0x1a4c0d581bf0309)))) (q (q (q (w 0x217427c802d10d2 0x203c1d580c910a2 0x1da0c2c25710ce 0x2243db809b037a) (w 0x2c6435f83810bc6 0xb1c0c2817b01e2 0x27d418a84f9037e 0x13d442f86750716)) (q (w 0x217404788690d26 0x1de0648851036a 0x1dc14d81ab02c1 0x23c42f8869037e) (w 0x214442e84f509f2 0xc4203bc1b50192 0x217a044c2cf0d62 0x21743db84f504a2))) (q (q (w 0xad404482bf037a 0x214414d833502f2 0x91a044c1850192 0x1a4c27a885f0356) (w 0x217404480c910a2 0xb442e4089866a 0x1de044886900ee 0x22628881930699)) (q (w 0x542d682c50c59 0x5dc158847d059e 0x13e40e384f510be 0x1de03b885310ba) (w 0xf9204dc22f142d 0x1062064c6950642 0x4c435c41798bd6 0x6160b682128263))))) (q (q (q (q (w 0x1da0c9c3b700ed 0x6f43f941b585e6 0x1a4c14d86be8427 0xc2c1f1856a84a3) (w 0x69c292809c84af 0x13d443b409d86c6 0x1c3420780be834f 0x128c0d7426590f2)) (q (w 0x13e40d582b1002a 0x17344178877017e 0x6bc00a426584ca 0x2fc27c81be84d3) (w 0xea443c826510ee 0x300c08a40bf90de 0x2fe0d380be84cb 0x147c242853f0475))) (q (q (w 0xea45578469041e 0x9c20d3ca9d05b2 0x1fc3dd82310dd2 0x9c637486fe8477) (w 0x8fa0aac15512f9 0x7fc03b423f940a 0x115c207847a83ff 0x1da13ac7b1122e)) (q (w 0x8642dc42838baa 0x15bc12d428d843a 0xa3e2dc891a84b7 0x74009801b0885) (w 0x7de0fb80768527 0x11ac35e86ef0be5 0x23214bc66f0052 0xac41ca408d8606)))) (q (q (q (w 0xa9617e863a8537 0xaa62e78457122d 0xa3448484f90a19 0x87410c85cf04ea) (w 0x806279820084eb 0x18c146ca9b014d 0x15d42c7870b0212 0x49c23d82610b7a)) (q (w 0x173c48b82a90962 0x49c13a828e824f 0x1a093c21d0432 0x141400a426189ea) (w 0xac41cd829b04eb 0x49c27a8910851f 0x55615f81548557 0xd0c26e42b79052))) (q (q (w 0x8741b4821908ea 0xaee27a81268573 0x90427b82b9029e 0x86423a82ab024e) (w 0x17a093c21d06d2 0x87410c81270576 0x90415d8b3c80bf 0x13d459e405f80be)) (q (w 0x53e1588268824f 0x206210ec5ff00ed 0x82403b4269841a 0xaae25f80768413) (w 0xae6337820316d9 0x2bc4c987b90919 0xab423742bb8eb6 0x2c415d836f02fa)))))) (q (q (q (q (q (w 0x1a1c000841f0f32 0x5f618583d10726 0x2f60df80bd048d 0x2c82123c2b10735) (w 0x22e419342ad862e 0x15c43b42c18a46 0x71c0d1807680af 0xf0c0788b08858f)) (q (w 0x1a41f985ad0106 0x14143168a4f00c6 0xa6c00a846508be 0x71c0d181770562) (w 0x48c065812481e3 0x7e00f8a0a8197 0x48e443806b1069 0x1ac4208b711065))) (q (q (w 0xa7e14f80768347 0x50a133c26700ed 0x39c0e9851d0a56 0x97414280c70d46) (w 0xcac343836f06e2 0x31e19481e303d6 0x1da073c6690cb5 0xf1c03b41438782)) (q (w 0x78e1df807683a7 0x1da0f5c3c500ed 0xbbc03b41fb83f6 0xb4e1768076850b) (w 0x1da105c20b00ed 0x7f403b41f583ea 0xb561dd807683fb 0x1da16dc60100ed)))) (q (q (q (w 0x9fc1e642dd8bf2 0xbbe13f83ca85db 0x842150c2a100ed 0x180c03b421184fe) (w 0x1f603e807685e3 0x1da151c2a300ed 0x9fc13d42a7854e 0x9de13f827684f7)) (q (w 0x1da041c27f0105 0x9ac03b42eb85d6 0x1e603c807684d7 0x1da137c26f00ed) (w 0x1d403b42e385c6 0x85613f821480eb 0x1da179c9cd00ed 0x5b403b42ff9432))) (q (q (w 0xe001807682db 0x1da182c9ad00ed 0x9fc09e430f94ca 0x2b60568076827b) (w 0x1da066c0cd00ed 0x9fc143431f86a6 0xcae5f68076850f 0x1da197c27f13e9)) (q (w 0x2c6c03b43339752 0xcf645e8076866b 0x1da029c05300ed 0x169c03b404d809a) (w 0xd461b08076868b 0x1da1a9c27f0875 0x11cc03b4355983e 0xd6613f842086af))))) (q (q (q (q (w 0x1da1b0c27f08c1 0x3403b43658c96 0xdae33c8076801b 0x1da1b6c6e300ed) (w 0x28c03b41498292 0xdce21780768147 0x1da1bac8cf00ed 0x9fc02440f581ea)) (q (w 0xee13f803a8093 0x1da0ebc1d700ed 0x92403b4185830a 0x9260218a9680ef) (w 0x1f7c3f381d10fa5 0x8fe11f825284ff 0x58423281bf0619 0x9b40a7437780d2))) (q (q (w 0x1e2c12c4379814e 0xbf4002437b8866 0x9661da837b04b2 0x52e00281c90295) (w 0xa6a0a3c1470265 0xc4c08f437b82ee 0x1aac1e78188823f 0x62634086070b1e)) (q (w 0xdfe07980610249 0x5ae118897102d5 0x1b40ac87830e31 0x1de175807682b3) (w 0x17ca011c0230a79 0x13f40274231843a 0x1b4434086ab1436 0x5dc0a5815a809f)))) (q (q (q (w 0xbae1cf89de8297 0x4ea0aec15d09c9 0x19bc1564383848e 0x2274261821e855b) (w 0x227210fc4ed1096 0x87c276884b0232 0x56625881588233 0x922063c961018d)) (q (w 0x65c186811d002e 0x18b413c872f04fa 0x5416784990a0a 0x1b40f882b1032a) (w 0xb2c127421f9726 0x6541ed863f0b42 0x272a1c6c06d0562 0xe34495439583e6))) (q (q (w 0x6bc272872f0242 0x2e4c10f817b0366 0x1482090c1471106 0x115c26d41b388a2) (w 0x87e5c981f10b92 0x317429781e70049 0x220c08c801f01c6 0x5dc4658931028e)) (q (w 0x3220f3cb930242 0x104c13c80c302d2 0xb1402a872f014e 0x123418888b504fa) (w 0x25643b287bf0a32 0x162c3a0894b004a 0x364087895303e6 0x24741a188e91012))))))) (q (q (q (q (q (q (w 0x13940bd82b109ea 0x654226844903ce 0x87c495891300da 0x4840bb88cb0232) (w 0x220c498801f1726 0x38409f4025828e 0x1d3c4a3896101ca 0x93c18f85d10f42)) (q (w 0x72c0f980a704f2 0xc443838395057e 0x42427381050e5e 0x11342288025023a) (w 0x7c4158819502f6 0x79c48e84e500da 0x23a4404891309ea 0x7c5c981190606))) (q (q (w 0x24ac0a388831262 0x139200fc133043e 0x5ec272402583d6 0x326274819080ab) (w 0xf52070c0e30ef9 0x12c422b81590b0a 0x7a071c06d0c3a 0x67c0d340e581f6)) (q (w 0x25843b08363083e 0x3ee1d5874f12b2 0x164c2de81271081 0x1392087c0f90b92) (w 0x7c0cf81ab03d2 0xa242f881a70a32 0x107c1b187d3106e 0xac411541198752)))) (q (q (q (w 0x15242e8878c8243 0x18ec18887a7093e 0x6043038541041e 0x7c34086ab1436) (w 0x26842e482b10242 0xb4408c87b912b2 0x107c54e819d0162 0xea42c987d306c6)) (q (w 0x86408741199092 0x1a7c32383490696 0x1d843b1895912c2 0x20c408c83a90bd6) (w 0x8b4419410f9092 0xf3c1ee83d1003e 0x43e2e48831021e 0x66c3c6849f059d))) (q (q (w 0x109454e819d079e 0x1da40d588490752 0x20cc16881790f86 0x6ac02286af0242) (w 0x1eec4248225003e 0x164c2e482b1021e 0xad40dd8022821f 0x6fc00a82e106fa)) (q (w 0x2102011c1630cea 0xf0c011811989ea 0x49e2d6805c8047 0x12d422585ef0921) (w 0x1e1c00a86d3004e 0x5dc27a84b70f12 0x9742a0812d0256 0x61c037837100b6))))) (q (q (q (q (w 0xc2c1f18257029a 0x1f0434387d3106e 0x29443dc89a1015e 0x19f406440278a5e) (w 0x9c41881190626 0x26d40118849003e 0xf0c27281430716 0x13e441a83b51066)) (q (w 0x47c0be88308047 0x20dc16a883309f2 0x8c27a88410fa6 0x6fc0d58130804f) (w 0x1a4c420867509f2 0x105c424802705de 0x8c1c5802d003e 0x952013c14509ea))) (q (q (w 0x139427c81bf02f6 0x7c27a8841004e 0x20fc1c58023005a 0x9e30987508047) (w 0x16d402dc5c90445 0x199433485e5090e 0x1d44139817b004e 0x19a4117847680df)) (q (w 0x19a423b40c98cbe 0x23c00f41198cbe 0x4b632f819b023f 0xd9c12884c90699) (w 0x121c32f8669025a 0x16d408c82c917aa 0x9cc01385e500de 0x6e43328669090e)))) (q (q (q (w 0x6dc3a8817b035a 0x78c1338184804f 0x844031804680df 0xc54009807b00de) (w 0x1d440d6802701de 0x255c0318112808f 0xc6c0778323008e 0x12643444047823e)) (q (w 0x141403780130422 0x1864128804702ce 0x1d4407783150cbe 0x47c0d681b7004e) (w 0x11e05f8880804f 0x25fa03dc2f10e89 0x11c12f80bf939e 0x1e41994113865e))) (q (q (w 0xc04013811303c6 0x6b40dc819d062a 0x6e40bd8bd502f6 0x19a432b8073004f) (w 0x16c2c780c88227 0x9c3a8817b0226 0x28c0fe829e804f 0x2322051c18500b7)) (q (w 0x2912064c86f1682 0x5140aa4027804e 0x46615f82128227 0xc8401384f90e35) (w 0x6fc57d411f8646 0x1c6c22184f50e2e 0xc841918027023e 0x240bb81e8825b)))))) (q (q (q (q (q (w 0xc54390871b082e 0xc84013811f064e 0x143c393411f8646 0x4b400f8327023e) (w 0xc8c01387210e36 0x22fa013c3150642 0x2a3208fc8c109ea 0x2fe05f84250c8e)) (q (w 0xde206ec94701b9 0x48431f83770c32 0x22fa096c1ab0562 0x71c21c404b8096) (w 0x17242e688448263 0x4fe04788c48267 0x53a0a3c1af0e6d 0x8dc0c5414d84fa))) (q (q (w 0x94a0aac35b06ba 0x7c4036863f0b22 0xed40a541678562 0x13442da86f08297) (w 0x1e0c33884450caa 0x5e63dd8457044e 0x173c20b813f0b9a 0x80448d417b803e)) (q (w 0x173c0bd8181922e 0x173c0c0417b803e 0x1c27c82328303 0x6042e684170482) (w 0x105c09f801f02f6 0x982003c01f0b9e 0x1e00f8007082e 0x1c2a0bdc5cf0445)))) (q (q (q (w 0x130440b41818206 0x23140bd8177167a 0x173c2e680070482 0xa3c14980f082f7) (w 0x5c1b4866f1596 0x1734078c1770562 0x116c23d418582f6 0x61e17482c30c76)) (q (w 0xd20c5c4c50549 0x17940c38277076a 0x8e201ac5870316 0x18ec21585ad021a) (w 0x186c36e845b002e 0x6c2c380350cb2 0xa435e84410632 0x2b2c13482830482))) (q (q (w 0x1d1201ac3690cde 0x2b2c01a85f709f2 0x2f1a01ac3690cde 0x13e402b86230992) (w 0x2442086c369064a 0x1884484418789f2 0xd720c5c34309ee 0x1eec14b81030852)) (q (w 0x13e402b818b1122 0x43401484830632 0x19bc0c28269006a 0x5ec1b48241064a) (w 0x5e448440358b9a 0x9040c5889109ee 0x6161138bc6821b 0x13940c981e50119))))) (q (q (q (q (w 0x2ac04582070702 0x76c1e783e31152 0x16e432286f708f2 0x13dc48484b108ae) (w 0x43400881851122 0x1a041b4824110ee 0x5ec2e684f9003e 0x57a045c187006a)) (q (w 0x141435487450c0e 0x1ee400a89a10a82 0x1a04158851914a2 0x91c1d882cf1222) (w 0x24440bb82b1002e 0x6160bb8382821b 0x13940c282bf0181 0xac40bb8017021a))) (q (q (w 0x116432440c190ee 0xac400b811307e6 0x91c158827502ee 0x6140bb85cd0012) (w 0xd404580c1000e 0x43600f85cd02f6 0x5c2fe828f0fe5 0xdea0c2c1770562)) (q (w 0x15040a741198232 0x29443dc89a10d52 0x464272852f0766 0x18dc0da82e90c0e) (w 0x2204340818507b6 0x4341588177002e 0x173401a808b0182 0x28ba01ac17b003e)))) (q (q (q (w 0x22e45f82410a16 0x1c01a88bf09f2 0x216a003c17b0b9a 0x130201ac05f0eaa) (w 0x714092405f82ee 0xb2411f40c180d2 0xbe41a0806d02ce 0xa6a086c13f02ee)) (q (w 0x5dc486808f0012 0x243427c8119827e 0x13d4486417b9252 0x1b5c1c282a9030b) (w 0x1a9c1a182410b9a 0xdea0c5c223000e 0x5dc09841918012 0x6fc00f413185f2))) (q (q (w 0x66e0d5801e8327 0x1c6c01486311455 0x21dc101815100ae 0x19431885f2833f) (w 0x19bc101819f0066 0x124a0cfc87700ae 0xbc0bf82af039a 0x1d5c4de80b1018a)) (q (w 0x15cc20f89530d36 0xf743b4898d0eaa 0x4a42d987ac805f 0xf743558303137a) (w 0x3ec14e40b18d02 0x174c27e80b10aca 0x1aac50d848f009e 0x1f0c3e78b2f0d42)))))))) (q (q (q (q (q (q (w 0xbe34083dd005e 0x1f3c27b81d50475 0x26e2027c06b09c6 0x674032871b0206) (w 0x3f420e841f05a2 0xbc448804f0ed2 0x1fc44688593033e 0x1a043538007107e)) (q (w 0x13dc0f8404f9222 0xf3c13880b1861a 0x224403584e3009e 0x244446887f1005e) (w 0x1c41f819f0b26 0x40443b402f8d4e 0x23c488802f074a 0x3e406c8792805f))) (q (q (w 0x4840718bc6809f 0xbc00f8417050a 0x29c2ad8250818b 0x172406240fb8cea) (w 0x27c19440c5921a 0x31459e409f8662 0x5ac27180b0818b 0x2c6017801f00d6)) (q (w 0x38c0368bc70329 0x105c0f680930892 0x243448885eb0752 0x24e0588891018a) (w 0x2f1c3c180e70991 0x24c43b80570356 0xbc00f84c7081e 0x24e59e890d0b92)))) (q (q (q (w 0x1d12062c1ab0095 0x194434786911596 0x24c1b4802f003e 0x7c27189fc81cf) (w 0x472080c093005e 0xc8c03880d501a2 0xac0d788a900da 0x23443f88911178e)) (q (w 0x1fc44885c50202 0x131c2c687050e36 0xda4039802f003e 0xd4403d402b8126) (w 0xdb43a240718be6 0x7dc38d83570c1a 0x3a038c0710416 0x3e04983250056))) (q (q (w 0xda403980390e35 0x12ec5e381aa8057 0x1d1408087230122 0xda40738acb001e) (w 0xbc00f84c70126 0x12ec31782508073 0x702039c40f098e 0x2fc0ce8073178e)) (q (w 0x168c01b803d0bce 0xb5c01c84510486 0x1d144af802b107e 0x2b2c07384c7001e) (w 0x404281891106d2 0x105c017801f0126 0x7dc4af86ee801f 0x87411880710d7a))))) (q (q (q (q (w 0xbc00f84c7001e 0x3e04980e706d2 0x12c015c4f70355 0x105c0808909001e) (w 0x6aa007c02f003e 0xbc00f80378972 0x3e00780570126 0x11201cc3bd09c9)) (q (w 0x1f1a015c4c70056 0x2f1c181818d079e 0x103c264802b1122 0xda4017801f13fa) (w 0x3c337887701ce 0x59425d400f8126 0xae0d5818d0562 0x25644a38a5d0f41))) (q (q (w 0xf618187610ec6 0x7c0738bc70055 0x2ec007883f005e 0x7c263800f107e) (w 0x12a007c093005e 0x7c20b800f006e 0x3d2007c093005e 0x27f420784f70356)) (q (w 0x3c049802f003e 0x7c20b80c4801f 0x1734007402b805e 0x1160f184e4806f) (w 0xc32025c037107d 0x7c4158812d017a 0xac349800f0356 0xae025802f003e)))) (q (q (q (w 0x452025c0b10095 0x129c151407195ca 0x1b424e82f300e7 0x11bc10e83450152) (w 0x36c06f81df00e2 0x254c34d82d107b2 0x263412288ff0342 0x20fc1d180930ed2)) (q (w 0x224443b84e50b9a 0x2344007802b0096 0xf421240718fe2 0x244405480b50792) (w 0x129c14a82a30102 0xbcc0558bf50432 0x24c0ff821d050a 0x20fc03687c30746))) (q (q (w 0x21dc27281a50b9a 0x3c03887f111a2 0xf6015804b1122 0x156c07d862b0d71) (w 0xb9c39782fb080a 0x1d1203dc6750d26 0x2442028cb7700a2 0xb643b288ff0792)) (q (w 0x77c34d88711296 0x242401e807b1456 0x20fc03887c309ee 0x13940d283a30b9a) (w 0xac00788d10fe2 0x21dc181802f003e 0x302201ec04b1122 0x2b3c01b883f040a)))))) (q (q (q (q (w 0xac5e3803d0126 0x144183834e80e3 0x26f44fc83cf01f2 0x2aa404e40518cea) (w 0x1d3c4ac89610ec2 0x1404030871a80ff 0x1460288219049e 0x224402884a70499)) (q (w 0x24a028c07b0d26 0x2b3c03f80510156 0x23443f88bc7004e 0xac007802f003e) (w 0xdc41f84170a06 0x1c402588911222 0x1460498877007a 0x78c0a4833d0e35))) (q (q (w 0x14410e8285019a 0x7c01b883f00e2 0xbe01e8093005e 0xc942e6819f107d) (w 0xbe0078093005e 0x173441f819f0125 0x29201bc325001e 0x12341b787c30502)) (q (w 0xf4418582bb0fde 0x251c063403d8d0e 0xf43b08763015e 0x24441a3817d00fe) (w 0xf4401b8877169a 0xbc45485cd0616 0x3c015804b1122 0x3e20b87f111a2)))) (q (w 0x6c461f402b89f2 0x1e4051402f85ee 0x14c1958135064e 0xc9423f848704de) (w 0xe941d080cd0716 0x27041d184e5004e 0x37882e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,794795286588340077791671582726),(1,53198639584143957704482860),(2,106115691405456),(3,2080809),(4,995364242830393397),(5,66499000599488435621961876),(6,7121163857117447626796),(7,688193),(9,128657491853445),(10,1153043564357484640),(11,1153050712592744550),(13,128657491853459),(14,128657491853475),(15,2080894),(16,94905178138069340432818202),(17,103915996905512),(18,106115556016156),(19,12550824093),(20,129757741490339),(21,794689),(22,69824693149756),(23,968380034636390536),(24,1387146622408237061),(25,1031423831812644967),(26,1950128461599662121),(27,129196978839605),(28,103916399665180),(29,77378927093597383235993645),(30,435612939779102526912097436995129646096390),(34,103916398542876),(35,105565196288045),(36,8448901553272878596124),(38,4462595634781988611275725697155116),(39,5571587780693650235445),(41,8670816494189718749228),(42,10805313564),(43,17180557364),(44,125906699329620),(45,56825786176067840299278380),(46,106115624206432),(47,1026938925493305440),(50,125905893924997),(53,12282306646),(55,4422028337578875884419033611730988),(57,584362711161498060632718368812),(58,86321394720812),(59,125907034775596),(60,86321126219820),(62,112710479093804),(65,918813498284212269),(66,1031424931324297318),(67,860284297596444808),(68,122609909063777),(69,8449473532968965767209),(70,38388006895662307666591773),(71,15301861441),(74,140753462198368),(77,96768768680038),(79,6247190151800804306102736316841988),(83,11678236816),(86,8671001142324062609452),(87,3383611),(89,140750441906359),(92,1107986125795016852),(96,9933299808),(100,121508921245760),(101,10738622600),(102,102815277228076),(103,12080390196),(105,135252212498579),(110,1032479774832113869522515369990),(112,11363649259700249534493),(113,118210386272358),(114,9445858986051112845408),(120,1031430429687464032),(126,125906363687075),(127,824246703410544776),(134,68915819194018069444591712),(135,6198560925109694341160),(136,824258248886706241),(137,1053963819376672864),(139,9003042535651170205829),(140,8412287323490419998773),(141,761199607497867400),(143,14362869824),(145,864738411750539304),(147,106115624058976),(151,118209782390932),(152,106115489931360),(153,15302197351),(157,140752253616224),(158,986391685037711405),(159,125357211508836),(161,106115557138476),(163,968369588738883680),(165,106115422920800),(166,1153039713785077856),(167,140752387948640),(168,125906229469331),(169,1153052360450580638),(170,74355948493304303023423590),(171,941358437811839072),(172,118208842465382),(173,106115624304736),(174,106113677393948),(175,140753462141133),(176,140752387711072),(177,141304358510688),(179,1153018272972324960),(182,11879563308),(183,106115154387046),(186,129755325530208),(187,17248559200),(188,125908511285350),(189,125352849211445),(190,309504959495711182305943158790),(192,8412539545413940707428),(193,140202900504617),(194,15301640279),(195,1015905),(196,945858430452988419929801539680),(197,125351036903465),(199,9445723872019474071648),(200,7121006215187571146805),(201,122609975935072),(202,13154451552),(205,17248010336),(209,869295339168284712),(212,1153043562075766880),(215,11678261344),(217,1031442523510317158),(218,12953460780),(222,121509793472608),(227,12953329760),(228,106113677795424),(231,1153027620096835729),(232,12953510057),(233,103915996815404),(235,96768365731884),(236,100616052572307),(240,1144045712696524903),(247,122610244640864),(248,13288939616),(250,99516876611628),(251,125905155678252),(253,99517145063468),(255,125905424130092),(260,125906229436460),(261,125905155432492),(266,68915413338626850674475053),(267,8707800060926620917862),(269,125909316288644),(270,15906676780),(272,1445724207111176252),(273,15301640289),(276,92918800064608),(280,1099004214166470700),(282,100616522457190),(283,100617059360870),(286,819752450236145767),(287,6715407572033548124263),(291,106113677443168),(292,125359158239381),(293,9076622342513986003047),(300,140750441898165),(301,563000534916046884),(303,11275083816),(305,125907034874025),(306,212945333609637742707724140550),(307,102816082649132),(308,1099004218327867525),(309,102815814148140),(310,140202699120736),(314,9445728381667422503008),(317,1053944579064422445),(318,122609976205408),(319,35187996295175),(321,125909249466412),(322,11879653420),(323,105557210341421),(325,122610379268192),(326,108863329386632),(327,1153041914082934880),(328,4612140932570844381229),(329,128657491853511),(332,134698496720948),(336,8707709976289287110700),(337,8707655929794820931628),(339,8707709972990349377580),(341,1153052360249057324),(342,1031427680908894356),(344,1712224),(345,824258248349737096),(346,14026940512),(347,1053963817161850908),(348,1031448573240582313),(351,121510732996704),(352,1031427680908755068),(355,106115019571244),(359,1153042464845856864),(361,97318121644076),(362,103916399665196),(365,15906480172),(366,15906725932),(367,1153043565163184224),(369,11879702572),(373,1711436584052023325),(374,851282596235280429),(375,864795044787486765),(378,4686036000205548462125),(383,8117414155483744444460),(386,1031430429688086572),(388,9445732885816805687392),(390,14362927207),(391,1153027619626942508),(392,999920077515260000),(403,89070240825468),(406,121510733471846),(407,98960409075757),(410,12148088876),(411,103366241058964),(413,1099004215442186373),(416,12953395366),(418,125907236102188),(425,105565599014957),(426,1153047412648312876),(428,114856365416425639494778925),(431,1144036915529629793),(432,130307430506541),(434,125906228920364),(436,15369789542),(437,129205166456876),(441,75565907353110007013204012),(442,103366240804908),(445,14765531232),(447,99517145022597),(449,1153042463838748768),(455,102258943959085),(456,1441187618846138397),(458,8449401515512002011272),(493,140753327489120),(495,1107989974220185766),(516,140752387833952),(518,1860053722890649650),(519,17114718310),(529,1031442524449587296),(531,131403384955016),(538,13289160800),(543,1603406818917769252),(544,108312768168068),(545,109412279795844),(547,9445728381117666959529),(554,1108016365385072742),(555,14430036070),(565,134153036538003),(574,9445701354021337686112),(595,100067035111527),(598,103366241058949),(600,16577650790),(601,1071986467646087309),(611,17114783846),(612,130857052069990),(613,11806776430440088936477),(624,140753461706897),(626,1277980),(640,8449410519962276364451),(645,1031442523442954336),(651,6235612041992783437861),(657,125906699329699),(673,98967321632820),(686,1144036915530088606),(707,16040943718),(711,16040452198),(719,869295345343004774),(725,129757741613220),(726,12953460894),(728,968361891486400648),(730,130307497607301),(731,118211594076262),(732,125908511146086),(748,130854165962854),(760,14020097521898190503981),(761,1099008066819752038),(762,125356406538292),(782,15772344422),(784,8449577159745693040742),(790,1153043015273152688),(804,14362312789),(837,7896026206651404181640),(861,1153061708313116862),(875,1157550457016320096),(889,100616253915238),(891,74357276726433804014887014),(896,756693807639068712),(900,105564391399488),(901,1026909785281298532),(908,89070240858244),(909,89070240825428),(912,810737003167514676),(915,864780198695960640),(916,97318120980524),(919,11879653534),(924,12953436321),(930,128657491853396),(937,945860545704246891047264665702),(948,3547457),(962,134156191047844),(965,12953460897),(966,1067481769849749549),(971,3449189),(972,11806208974139200823344),(974,1053967671761666148),(976,11437733514808555659314),(978,12953395237),(989,16577388646),(1010,118209782366374),(1012,1053962173263904832),(1017,1053962173263806516),(1105,121510666272797),(1184,1098981675453816980),(1189,3449141),(1193,1387141674270367764),(1196,3383607),(1203,1715907196317302816),(1204,11806353092076257107997),(1205,11363757329598632009764),(1214,128657491853436),(1222,3547445),(1228,1031427680909017257),(1232,3383679),(1240,1153052360450777257),(1243,99517815881782),(1244,11342708886),(1248,105565599014965),(1269,7932901677101242024083),(1281,1107991623756079254),(1282,96768365977736),(1286,14020097521897922068509),(1293,1720444885033271358),(1299,15301836841),(1301,11812544676),(1302,38388006873147058308923428),(1303,117660629770304),(1304,117659019305046),(1319,14832738502),(1320,1711437685778513980),(1322,1031427680908771372),(1328,11342708884),(1333,1098978926540390548),(1351,102266661511229),(1352,1031427680908943508),(1359,118210252169397),(1404,9003042532351829778565),(1416,130307497607292),(1418,12214607926),(1426,140753461944496),(1433,15302197372),(1438,15302197332),(1439,8154271620879914369064),(1453,11678236809),(1476,89070979162236),(1488,864790645130305600),(1506,11275133025),(1507,14362091604),(1508,117659019255848),(1509,117659824562228),(1514,12885696576),(1519,1031423831544315944),(1520,99516675170428),(1522,11806479192865823367209),(1524,1753185),(1531,14362312801),(1533,11806479210458210877469),(1539,92919471194260),(1542,12147925020),(1543,103366241058844),(1544,140753461968945),(1545,4612235504314862706717),(1550,855787295575810195)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481078 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x4d403e806f014d 0x2c17f804d12fa 0x2e01380cd1712 0x2c025c02b0225) (w 0xe941d0838b064a 0x105c4e083a309ca 0x12544be400b806e 0xb4c0b880c30272)) (q (w 0x1d403382ff036e 0x16a028c0cd1712 0xc9c053807904ce 0x16e0668137026a) (w 0x14402d804b0099 0x2e2401380370016 0xe2c20b89c1019a 0xe8c27283a50742))) (q (q (w 0x9e00788be8017 0xcea01bc02d001d 0xa141aa404b8cde 0x1463378116809b) (w 0x5d2003c183000d 0x80c515405b85f2 0x1be1b4826880cf 0x43a038c32106e5)) (q (w 0x1eec0aa40758b9e 0x1ee0bb828e80f3 0x1d4a03fc3af01b9 0x1241184081863a) (w 0x246349801e8093 0x7a049c677003d 0x1a3c00f409d8cea 0x296348801e8147)))) (q (q (q (w 0x7a054c4c7003d 0x100400f40ab8d86 0x2d6359801e8163 0x7a05dc40f003d) (w 0xfdc00f40bd8c32 0x30e203801e817f 0x7a062c3f9003d 0x101400f40c787f6)) (q (w 0x346201801e819b 0x7a06ac163003d 0x1aec00f40db84da 0x37e35b801e81bb) (w 0x7a073c6b9003d 0x1a9c2ae401f8d6a 0x3e635381e081eb 0x105207dc6a706bd))) (q (q (w 0x4dc27241018d4e 0x44e09c84e4821f 0x139203ec07d09c9 0x3a427240ed81da) (w 0x4561e184e481d3 0x139208bc1b909c9 0x5a42724121836e 0x3be07784e48253)) (q (w 0x1392096c2bf09c9 0x74c2724135837a 0x4e60b984e4826f 0x5020a4c17109c9) (w 0x51407b4141828a 0x5560a282ec81ef 0x22a0a2c14505dd 0x2f406f408b8b9a))))) (q (q (q (q (w 0x3bc074872682c7 0x5a633081dc82cb 0x18e03180ef0249 0x3ea029c10f00a5) (w 0xe1a077c4f1032e 0x11413580710226 0x3ee27c802680e3 0x22e2e788c50116)) (q (w 0x44e135816900e1 0x11520b4c17b10f9 0x294051816b8526 0x53a0b8c0a90cc2) (w 0x10e417485ad0332 0x56c0bb815d02e7 0x4540b9815a82eb 0x24c00f4173838e))) (q (q (w 0x2a40b5417b8336 0x5ae0cd817101ca 0x37c145819902a5 0x6520bfc0a9003e) (w 0x60e0368a610492 0x63615881771361 0x31606380c5014d 0x65e0ae81150871)) (q (w 0x67e101878d03f5 0x18b20d0c5cd1091 0x188c0d2c0150a0a 0x9320d3c6250c4e) (w 0x6bc0d341ab833e 0x163c0d58132834f 0x177424f81a70596 0x2ea0d3c21d0c4e)))) (q (q (q (w 0x67c51541ab8b9a 0x53a0cfc6270bba 0x141431181ad817a 0x20d20d8c49f1146) (w 0x6842e683b3005a 0x6de1d38036805b 0xb42c781af0349 0x189431386230362)) (q (w 0xb624f81a7033e 0x188c01680550349 0x228a016c6250c4e 0xb40cb81c704ea) (w 0x127c31286270c46 0xb6311832500ae 0x23c01b83a70439 0x5d608a8174833f))) (q (q (w 0x6d407883611146 0xb424f82b10c7e 0x27400f41a582ee 0x274275401f8326) (w 0x117a0d3c2930326 0xa4c00e801b0882 0x127c0d8c5f70b6a 0xa4c21a41b98562)) (q (w 0x7400d80130882 0x30c06f4013893e 0x62c44b401b8126 0xc340f881328317) (w 0x1d603a88348377 0x66c0dd817f108a 0xea41108be482ff 0xf3c2e78929118a)))))) (q (q (q (q (q (w 0x179c28c80a901be 0x17340cd82dd0bc2 0x5fe16e85e102fe 0x16b406280db01b9) (w 0x4c31f817f05fa 0x4e0dc82b10336 0x5fe06e80db0b59 0x28406dc0db029d)) (q (w 0xc340f88a308373 0x3740b080c48377 0x6f6009819b0a0a 0x6ec0de84f5004d) (w 0x66c009850901ca 0x29405181a68027 0x127c009801f0cc6 0x66c31640138336))) (q (q (w 0x28e00986270562 0x2f40518505029d 0xda009c19b0026 0x54c41a40a38756) (w 0x324196802d0b9a 0x4c27a80a31182 0x71c0a780a1025a 0x28628282b1002a)) (q (w 0x2324052c1c70811 0x4c096819f0a0a 0x2840528026834f 0x20d2050c505034e) (w 0x17242e6813f00ce 0x32427a88c1065a 0x2840bb8631004e 0x286009812d033e)))) (q (q (q (w 0x1fa446085c90c39 0xac40d8808f027e 0x21e2052c02709ea 0x9f427a8009034a) (w 0x542d68b3d0266 0xac431681b1088e 0x29420b817702ba 0x4c050849f1146)) (q (w 0x22e0458834814b 0x289a01dc2b50075 0x17740c688491622 0x29424f80a112fa) (w 0x69e04788c8834b 0x4c0508b11034a 0x5dc04a40a1814a 0x66c04a41a59192))) (q (q (w 0x23c0d241b18142 0x6962c980a10362 0x23c464805f0c91 0x164c48881a50176) (w 0x6c60c98014834b 0x69642485cd0349 0x18f428280f50169 0x16a05ac0a1002a)) (q (w 0x11ac16040f58142 0xe2c00582991102 0x6ee04780370b26 0x1ce20dec10f0271) (w 0x6cc0ac409b8136 0x6fe13383808367 0x70605d80ab01bd 0x71617e80ab086d))))) (q (q (q (q (w 0x72e19183210e41 0x2ec06281710381 0x5dc00a41718152 0xaac05341cd838e) (w 0x24406881be83a7 0x75609b8c0e837f 0x66c15880bb1821 0x427c85cd083a)) (q (w 0x1ff41c9817d07a2 0x18fa000c89711ba 0x90409982b10176 0x3340e941db8336) (w 0xdac07280df0f3a 0x66c04880bb0152 0xb540df85cd09f2 0x3c00088af062a))) (q (q (w 0x620b813f1252 0x600083351089 0x7d438581030171 0x4fc0498c0d03aa) (w 0x39620b800106ea 0x1f0c0bd876917f5 0x22bc0a082eb0a22 0xf3c05880bb01ae)) (q (w 0x40c12586510caa 0x1c2c075846b183a 0xc4c0fd81f50222 0x41ba813f0126) (w 0x24a4072852f082e 0x173437940d7801e 0x245c035810b108a 0xcdc075870b09ea)))) (q (q (q (w 0x4007837501ae 0x6bc15a81b081af 0x30c4b480a70336 0x13d448b8a9f079e) (w 0x1f0c3b483350222 0xb5429788af05d6 0x4fc00080d7026e 0x64948417001e)) (q (w 0x1c2c27c805506fd 0x35e00783170632 0x35c072c18b1089 0x30c03c40d78626) (w 0x60203cc121014e 0x2d6a05cc0b900c6 0x34e06982b3046e 0x2ec2ec80790171))) (q (q (w 0x44406b8c0d0266 0xda05cc8450316 0x449480d78752 0x42c04980b88217) (w 0x298205cc8450316 0x2e460684f900aa 0x2c41ae40b9801e 0x3340d440938126)) (q (w 0x1b5c00f80e7059a 0x13d448b809d0326 0x4fc007809109f2 0x4ac13240b1882e) (w 0x843cc83910696 0xe9c1e8830b09ea 0x132c42240218d0e 0x225c48b806b153e))))))) (q (q (q (q (q (q (w 0x2bc3e187690042 0xe9c1ac87b912b2 0x24a405888af0a5e 0x1ff400080b9001e) (w 0x5fa000c00f09ea 0x3e2e681db0176 0x37406f809d0111 0xbf427040218122)) (q (w 0x314111800e8113 0x231405581ab0112 0x88c02e400f8002 0x3c42282f90113) (w 0xea057c001118a 0x3140e1830f0446 0x3c42282f9015e 0x3e00088c50156))) (q (q (w 0x245c54f8035112d 0x211450687c309ee 0xee0c28916806b 0xe2c08a8035029a) (w 0x3c12c8433115e 0xba439c82f90b5a 0x5da01ac001118a 0x446280350446)) (q (w 0xd600088c50112 0x231411185cd00bd 0xb3a01dc03b0002 0x744086405f816a) (w 0xd4007803b108a 0x600088c50446 0x24a2007c5ad039d 0xc8403840018002)))) (q (q (q (w 0x177c2ee84c8806b 0x64c0cd84088077 0x88c02a84f5122e 0x40b44071921a) (w 0x36c0b6407180e2 0x1984003408985c6 0xb3c0d782bd0036 0xac405d8095014a)) (q (w 0x39436b813303b6 0x63a003c8451252 0x6e1588095014a 0x49c0aa81071405) (w 0x6b400f40af8166 0x304c48b867f0326 0x21f4494807109ea 0x29416f40718002))) (q (q (w 0x1b5c038890c814b 0x6140354071912e 0xdea003c071000e 0x464003406b8306) (w 0x6000887d1252 0x2ac2708b2502e1 0x61118000800f 0x1c604880d102c5)) (q (w 0x29e16680cd014d 0x372058c5cf0001 0x2d60a780bd0186 0x2d205cc4f510f1) (w 0x2d627a88410326 0xac40dc816d0c7d 0x40cd85c90176 0x2f40588074817b))))) (q (q (q (q (w 0x303453040bd8002 0x29c07340c380aa 0x64c04e8091003e 0x2ec0dc8152803f) (w 0x7ec0ea40918562 0xac405283da814f 0x1b434589b8814b 0x66c2e48090819b)) (q (w 0x24205ec001017a 0x64c02f40918336 0x31c06282b502c2 0x31c2d681c701aa) (w 0x3460d2837a80bf 0xdea02fc05f0179 0x6e409340db8a32 0x17e02f80bd01aa))) (q (q (w 0x8a205ec1c90199 0x17a027c147009e 0x38c46040cd81f6 0x14e191805281ab) (w 0x2043c087047d 0x3c06240dd8b92 0x1e2c219400f818e 0x2242007c00f0862)) (q (w 0x1a062c83f03a2 0x2a40e080c70b5a 0x2a606680dd0176 0x1c26482f91791) (w 0x17c05486610176 0x2c5202fc0cd01ba 0xa4412d81a30606 0x2a60f6852909ee)))) (q (q (q (w 0x17e00085cf00bd 0x298439c82e50135 0x3cc0ac89088137 0x2ac00740c78136) (w 0x2bc1f58154801f 0x2be0bb87bb0166 0x59a059c1a700bd 0x2324424817705f2)) (q (w 0x17c04780dd030e 0x137c01340cd8162 0x26340f682f50662 0xebc02f85f10f86) (w 0x137c04f40df8002 0x263417a83310062 0x1efc3cb843f0f86 0x7b41d7805f0be2))) (q (q (w 0x105c13f80010bd6 0x1f0c4c6896b01be 0x173c0f683af0be2 0xc6066800100be) (w 0x1ec223409f819e 0xac4023817706f6 0x33600085c90bea 0x28aa018c09f0062)) (q (w 0xbe404d82150082 0x173c424804180da 0x26e05980010b92 0x173c27c80a9004d) (w 0x26e018809b0002 0x11c2e480410be9 0x2f2020c09b0002 0xfbc00283ed009e)))))) (q (q (q (q (q (w 0x226c0aa805d079e 0xeb40e8813105f2 0x23c46480311666 0x9a002c04100be) (w 0x17c43e1898d01c2 0x13e02f8001075a 0x62402e81570c7d 0x17609882f902aa)) (q (w 0x13c0bb80af1062 0x1f0c4d0898d12d6 0x17242f885cf0f72 0x7b4020805f000a) (w 0x33401883ad0002 0x172406340058082 0x2cf4013800109ee 0xdea018c00509f2))) (q (q (w 0x232400080d101ea 0x17c0188041811e 0xc240cc8100809f 0x5bc21b802d0b1e) (w 0xac4123818d00b6 0xb60a582f902ee 0x9c0478457145d 0x37402f803103e2)) (q (w 0x26c2e780748137 0x29203ac0010062 0x63430386a90a82 0x17c43dc89a10d02) (w 0x5dc17c81970766 0x1d4000804f00be 0x8a04dc031000a 0x181c0ad801b0b96)))) (q (q (q (w 0x150450d86a9079e 0x71c34082b1002a 0xecc2f887b91342 0x26c03a817702e6) (w 0x13c02f8031000a 0x8d41ef40058002 0x1f9411a8ba0802b 0x13aa00dc313025e)) (q (w 0x45c065403181de 0x145c502871b011a 0x23c000806d03ae 0x9c00281b500be) (w 0x13c19a8876809f 0x9c41f8187018a 0x1aa027c00509f2 0x1419a406b838e))) (q (q (w 0x13d40914075906a 0x232404dc6811826 0x9c058807510de 0x212203ac05f011e) (w 0x20ba04fc07500d6 0x71c002800d00d6 0x42e78075013e 0x3603a8005058e)) (q (w 0x3441f806b00e9 0xb1a006c0010b9e 0x29c41a406b800a 0x23c035800d000a) (w 0x5dc21c406b80be 0x5740028025036a 0x10402f4075801a 0x1ca402a80028083))))) (q (q (q (q (w 0x21bc41a800d000a 0x104035808f00ea 0xe00085cf00be 0x9c00280250261) (w 0x173c001883f001a 0x173c02740038002 0xd94000c0030002 0x1622680008007)) (q (w 0x2006c66f0001 0x87400040258406 0x13e14180008083 0x202fc5ab0001) (w 0x17f4000406b8b4a 0x23e228800080eb 0x204fc1f90001 0x7cc00040a5841a))) (q (q (w 0x2a62d48000814f 0x2058c9990001 0x2be400040b39522 0x31e2918000817b) (w 0x2056c0ad0001 0xa400040cd9622 0x3465ef80008053 0x206ec3450001)) (q (w 0x295400040df82be 0x136026800081c3 0x2071c5f30001 0x16e400040e58a02) (w 0x3be310800081cf 0x2079c3690001 0x144000404b8096 0x196032800080a3)))) (q (q (q (w 0x2042c0850001 0x54400040f58a16 0x5e00b80008203 0x2083c4230001) (w 0xcc000405980b2 0x12602480008067 0x2033c0670001 0x1bc00040fd81fa)) (q (w 0x42e182800080df 0x2086c1f70001 0x82400041198572 0x1de03b80008243) (w 0x2091c1ff0001 0xe5400041278416 0x4be15680008257 0x2098c7850001))) (q (q (w 0x5e400040f181e2 0x4de0d980008267 0x209fc21b0001 0x1bdc071400184c6) (w 0x50625880f308ae 0xb2c0848b5b0519 0x132422b80e70b6e 0x39e5f484d101e6)) (q (w 0x115c0a086550061 0xc607384b1026e 0x13e401d80750e89 0xc65f480e70062) (w 0xee006802501c5 0x11ac38080d10959 0x1d60068023018e 0x1c06f82fd02e1)))))))) (q (q (q (q (q (q (q (w 0x17a003c0bb0156 0xc40034005800a 0xc6405e84408063 0x3405880b3018e) (w 0xcdc05283268163 0x42c1ba89b6814b 0xc407d40b38286 0xe0a02dc05b0063)) (q (w 0xc402d81770142 0xa1410b824e80b7 0x10403682b103e2 0xda05ec0470246) (w 0x4dc08f400b8016 0xc402d80bd0016 0x246018809100b7 0x190205eca8f006d))) (q (q (w 0x5dc15881b50082 0x1fca073c03101c7 0x1ec00b8109826a 0x1ee0bb837b0562) (w 0x36c516410b8062 0x224441f830303ca 0x36e20b8191075e 0xdec1588017056d)) (q (w 0x39c08580db02ee 0x42206dc0910062 0x3d405c4109825a 0x22a09bc0270217) (w 0x36c09b81418016 0x252048c0910062 0x11c05d819b0082 0x243a24007800e)))) (q (q (q (w 0x36e0968135056e 0x66c09d80130129 0xc404880550176 0x28c073886e8027) (w 0x26840bb805c8123 0x2441d98a510f72 0x21bc43b852f0062 0x17600988810146)) (q (w 0xc402e810b10ed 0x63a003c031000e 0x20fc0f28a2d0a32 0x38c0bb83031826) (w 0xac400583b10116 0x240c7405d8d02 0x5dc158805d1122 0x1922004c00b0116))) (q (q (w 0x16c004891101ea 0x1e00380130062 0xac406f801702d5 0x2607980bb0336) (w 0x2c2003c031000e 0xc40614013822a 0x5dc02b405b800e 0x35202ec325004e)) (q (w 0x28c02e84f5005a 0x16e003803100b6 0x4c4648049006d 0x9407980a90482) (w 0x67c4644013801a 0xec02d8013005a 0x6f2009c0070062 0xc003402d81da))))) (q (q (q (q (w 0xdc03787268077 0xcfc18a831906a6 0x2302024c00d025e 0xdc02dc4f501ea) (w 0x5d460680490716 0xc4003801300ba 0x3bc46040498076 0x12404f80d709ea)) (q (w 0xc402e81750076 0x1a01dc013000e 0x9a024c03101e2 0xec051804900b6) (w 0x12ca009c0130062 0xadc0418587056a 0xb40a480cd026a 0x144193810f027a))) (q (q (w 0x303402a8315025e 0xe2c02781b7071e 0x4c07888c9006e 0x1e003803101e6) (w 0x11ac0638be10149 0x1c0044013801a 0x49c02f40078062 0x33c03d402d811e)) (q (w 0x1c0998bc68063 0x5c06d403b89f2 0x105c0bb813b0562 0x5e018803b022e) (w 0x1c01d80af01c5 0x41c05c4017802e 0x212018c02701f6 0x504018403b80da)))) (q (q (q (w 0xc6003803b002e 0x12644080a310dd 0xc4045802b0011 0x5e00380170076) (w 0x2f54393805503b1 0xe2c08a809f006e 0x12c606894114d6 0xc60038017001a)) (q (w 0x2ec22a80d30885 0x3cc5ea811100f2 0x12c01883130f76 0x454535809f0076) (w 0x340038c0d1282 0x260188009002e 0x16438d84290029 0x12c19287bb00ae))) (q (q (w 0x26840408718802b 0x5429786a10f72 0x12c3dd806901a6 0xc4c2cf81c3012e) (w 0xd0c05983b30d02 0x7742f1827a802b 0xc9c04f82350bb2 0x12c3dd80f301a6)) (q (w 0x25c04c83430166 0xed4189859f0386 0x2fc0e240138026 0x167c0e18013002a) (w 0x6c51740138626 0x5600980a3004e 0x4c00a81bb1191 0x11ac0688338802b)))))) (q (q (q (q (q (w 0x51200dc00d0046 0x34081846b0126 0x110c22a40318626 0x1eec07980bb0bb2) (w 0x4c02580030062 0x1c00b8009002a 0x12003c5430007 0x1102002c12305b6)) (q (w 0x104014805f005a 0x3a409240098242 0xbe40328a050e36 0x173441f811700da) (w 0x173400140138006 0x4e27c8012802b 0x2cfa00bc5cd00e9 0xac40bb812d088e))) (q (q (w 0x4c2e6841706f6 0xbe450240298006 0x1b403180cb0e32 0xa018c01302ba) (w 0xa4018803b8342 0x232009c01302ea 0x13e443b80c50f4a 0x1c411f40298482)) (q (w 0x3c17c80ab02aa 0x274018c00303a2 0x4c03680770052 0xa45e280028053) (w 0x1b401780668053 0x61c0018029002e 0x2f2c6098bc68053 0x841c4402f8d02)))) (q (q (q (w 0x197c32c8155084e 0x3c2538087047e 0xd0417c80ab0062 0x1dc0368029005e) (w 0x97c58a80030026 0xa45e4400f802a 0x3e00a800f03a2 0x3c00080170005)) (q (w 0x40148bf68003 0x2842d683da8003 0xdec158817708fa 0x1414451400f8002) (w 0xdec1588a4f039a 0x3c18680010026 0x3e01380018006 0x1cc127401389f2))) (q (q (w 0xc0918061007e 0x3e4036812a802f 0xc42010c003090e 0xe2c27380370192) (w 0xc340d780ad023a 0x140f8812b003a 0x18ec0cd802100da 0x5c22082b1009a)) (q (w 0x10414280dd0026 0x1c02002c0030002 0x8600180178b9a 0x84013c0410059) (w 0x40454021800a 0x44c11e82a08053 0x28c0e5826b008a 0xa40dd800b017a))))) (q (q (q (q (w 0xc08680110082 0x20d40d580948023 0xb6000819b0082 0xc84072823d07b5) (w 0x20dc0be883304d6 0x10442488310fa6 0x4c016819b021a 0x8400885cd0006)) (q (w 0x1102002c003000a 0xa1406e80fd03ae 0xc00287090023 0x4400b40218002) (w 0x160138003000a 0x1a54153807d0039 0x9ac01a838b0d2e 0x2c05e80370092))) (q (q (w 0xf6a00bc001021a 0x9e0cd80410112 0x4c0108005002e 0x23c0ca40058082) (w 0x1e8408d401780c2 0x15403685b10e9e 0x22dc04d811f00fe 0x90444383030fce)) (q (w 0xc32010c001001e 0xac40f882df0326 0x84016c0030336 0x1400b8727014e) (w 0x22c007800109f2 0x1402380c91192 0x5c38c40218002 0x2841ed402f80da)))) (q (q (q (w 0x66c0dc802d0e5e 0x20ca018c00b005b 0x304420803d003e 0x1fc27a87630e9e) (w 0x5441887d3106e 0xc40d0800f0016 0x84015800b0336 0xc0028047050e)) (q (w 0x6bc07f40218002 0x18403282e70e5e 0x1c2400080fd0e4e 0xc00080210026) (w 0xcbc01b802c806b 0x5405a403f8056 0xdc01f800f0336 0xd4015803f865e))) (q (q (w 0xa8a002c0050042 0x129c07b82a10252 0xa1406e824d0086 0x8600180410246) (w 0x135c35485af0819 0xc443408a510a82 0x1efc02a82b1005a 0x1d044a580f71342)) (q (w 0x841438953002e 0x2324064800501b2 0x21bc44383030026 0xa4000800f0006) (w 0x4c07e802e802f 0x5e000808b002e 0x160028021000d 0x14010c00b004d))))))) (q (q (q (q (w 0x53a002c0170056 0x64c04e883300e2 0x1d8c3a78841007a 0x1f4c41b807f09ea) (w 0xdc0cd80151062 0x11c01881a1001e 0xac002802f865e 0x160008003002e)) (q (w 0x840028011000d 0x1401f80170056 0x301a002c0170056 0x47c02a8165020a) (w 0x90443780190136 0x14016800f0002 0x22c00088c90026 0x42409c40078002))) (q (q (w 0x43c029805501d2 0x2c05e8049008a 0x1c01580270002 0xac0178005800a) (w 0x2e0008003000e 0xac005803f0009 0x14bc0074005800e 0x2e27a800e800f)) (q (w 0xa000c00106a5 0xcd400240038066 0x2407580e0801f 0x3c00280150046) (w 0x740f7814e8013 0x110400982e70e5e 0x2a403381190c62 0x4c4001813f00d6)))) (q (q (q (w 0x140068101004a 0x20a006c0290007 0x4d43168149016e 0xac409d813d021e) (w 0x14400480150e02 0x303401c812f062a 0x4c0cd8055000a 0x34001800901ae)) (q (w 0x246c08289ea801f 0x3c193810f0016 0xc5401c8051025e 0x2102007c005181a) (w 0xc00582b10362 0x54008c0370336 0x4006801300aa 0x7a000c009001e))) (q (q (w 0x2c420819302c2 0x340db80130336 0x2e00180090002 0xf44175819d12cd) (w 0x20c400588330022 0x4c0038009074e 0x60018001001a 0x5400083130035)) (w 0xc01d8003000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h56 h58 h59 h60 h64 h76 h92 h100 h106 h108 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u52 := (R (R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64) u188 188)
  have u44 := (R (R (R u60 (R (R (R Z3075 u28 28) u58 58) u59 59) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s2481078 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3929,(R u1 Z3 1),(R u1 Z3 1)⟩,Z904,Z1592,(R u120 Z2795 120)⟩,⟨⟨(R Z295 u69 69),(R Z4032 u126 126),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1077,(R u101 Z1895 101),(R u57 Z3106 57)⟩,⟨⟨(R u76 Z520 76),(R Z4128 u126 126),(R u76 Z520 76),(R u76 Z520 76)⟩,Z1235,(R u37 Z2291 37),Z3443⟩,⟨(R u7 Z713 7),Z1495,(R Z2487 u108 108),Z3712⟩⟩,⟨⟨⟨Z35,Z3972,Z35,Z35⟩,Z935,(R Z1630 u64 64),Z2858⟩,⟨⟨(R u71 Z330 71),Z4051,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1124,(R u101 Z1940 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R (R u76 Z596 76) u92 92) u108 108),Z4148,(R (R (R u76 Z596 76) u92 92) u108 108),(R (R (R u76 Z596 76) u92 92) u108 108)⟩,(R u121 Z1279 121),Z2341,Z3506⟩,⟨Z768,Z1511,Z2586,Z3822⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3991,(R u65 Z69 65),(R u65 Z69 65)⟩,Z970,(R u101 (R u65 Z1692 65) 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u71 Z370 71),Z4071,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1165 71),(R u120 (R u100 Z2054 100) 120),(R u120 Z3298 120)⟩,⟨(R Z649 u69 69),(R Z1340 u92 92),Z2382,Z3563⟩,⟨Z800,Z1537,(R Z2643 u116 116),Z3878⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4010,(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1046 u5 5),(R (R u100 Z1867 100) u116 116),(R u121 Z2939 121)⟩,⟨⟨Z458,Z4093,Z458,Z458⟩,Z1210,(R Z2142 u58 58),Z3335⟩,⟨Z687,(R Z1392 u92 92),Z2434,Z3614⟩,⟨Z866,Z1563,(R u101 Z2734 101),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3937,(R u1 Z15 1),(R u1 Z15 1)⟩,Z908,Z1598,Z2817⟩,⟨⟨(R u7 Z305 7),Z4036,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1102,(R u101 (R Z1904 u69 69) 101),(R u57 Z3116 57)⟩,⟨⟨(R u76 Z526 76),(R Z4132 u106 106),(R u76 Z526 76),(R u76 Z526 76)⟩,(R u57 Z1245 57),(R u101 Z2310 101),Z3452⟩,⟨(R u71 Z733 71),Z1499,(R u121 Z2519 121),Z3753⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3978 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,Z945,Z1636,(R u120 Z2893 120)⟩,⟨⟨Z334,(R Z4056 u106 106),Z334,Z334⟩,Z1128,(R u37 (R u7 Z1973 7) 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z602,(R Z4156 u126 126),Z602,Z602⟩,(R (R Z1310 u28 28) u58 58),Z2345,Z3517⟩,⟨(R Z780 u12 12),Z1515,(R Z2591 u116 116),Z3830⟩⟩,⟨⟨⟨Z88,(R Z3997 u126 126),Z88,Z88⟩,Z1002,Z1712,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z398 1),(R Z4077 u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1172 71),Z2064,(R (R Z3313 u124 124) u126 126)⟩,⟨Z656,(R (R Z1363 u28 28) u59 59),Z2404,Z3569⟩,⟨Z804,(R Z1549 u126 126),(R u60 (R u52 Z2649 52) 60),Z3882⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4016,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1053,(R u37 Z1873 37),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z467 76),Z4101,(R u76 Z467 76),(R u76 Z467 76)⟩,(R u120 Z1217 120),Z2216,Z3382⟩,⟨Z695,Z1461,(R u44 Z2448 44),Z3619⟩,⟨Z879,Z1572,Z2762,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3962,(R u65 Z22 65),(R u65 Z22 65)⟩,Z912,Z1603,(R u120 Z2834 120)⟩,⟨⟨(R u7 Z315 7),(R Z4041 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1107,Z1931,(R u121 Z3143 121)⟩,⟨⟨Z538,(R (R Z4138 u106 106) u126 126),Z538,Z538⟩,(R u57 Z1253 57),(R u101 Z2317 101),Z3458⟩,⟨(R u71 Z745 71),Z1503,(R u121 Z2532 121),Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3982,(R u1 Z44 1),(R u1 Z44 1)⟩,Z952,(R Z1654 u92 92),(R u120 Z2900 120)⟩,⟨⟨(R u7 Z342 7),Z4060,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1999 71) 101),Z3247⟩,⟨⟨(R Z621 u5 5),(R Z4167 u126 126),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1314 u28 28) u58 58),Z2349,Z3527⟩,⟨(R u76 Z790 76),Z1519,(R u52 Z2598 52),Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4001,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1020 u92 92) u116 116),(R u100 Z1754 100),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z422 65),(R Z4085 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1182,(R u121 Z2102 121),Z3320⟩,⟨Z675,Z1378,Z2414,Z3575⟩,⟨(R u1 Z823 1),Z1554,Z2700,Z3898⟩⟩,⟨⟨⟨Z264,Z4021,Z264,Z264⟩,Z1060,(R u37 Z1880 37),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨(R u76 Z478 76),Z4116,(R u76 Z478 76),(R u76 Z478 76)⟩,Z1222,(R Z2220 u108 108),Z3388⟩,⟨Z699,Z1470,Z2465,Z3665⟩,⟨Z892,Z1583,(R Z2774 u56 56),(R Z3921 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3967,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,Z1608,(R u120 Z2841 120)⟩,⟨⟨(R u71 Z321 71),Z4045,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1112,(R u101 Z1936 101),(R Z3155 u126 126)⟩,⟨⟨(R u76 Z583 76),Z4142,(R u76 Z583 76),(R u76 Z583 76)⟩,(R u121 Z1271 121),Z2329,Z3500⟩,⟨(R u71 Z751 71),Z1507,(R u52 Z2554 52),Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3986,(R u65 Z65 65),(R u65 Z65 65)⟩,Z964,(R Z1658 u92 92),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R u71 Z365 71),Z4066,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1149 7),(R u100 Z2048 100),Z3260⟩,⟨Z635,(R Z1336 u92 92),(R (R Z2376 u106 106) u126 126),Z3545⟩,⟨(R u76 Z796 76),Z1529,Z2639,Z3873⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,Z1025,Z1817,(R u121 Z2935 121)⟩,⟨⟨Z440,Z4089,Z440,Z440⟩,Z1196,(R u44 Z2121 44),Z3325⟩,⟨Z680,(R Z1388 u92 92),Z2424,Z3591⟩,⟨(R u65 Z849 65),Z1558,(R u37 Z2712 37),Z3902⟩⟩,⟨⟨⟨Z290,Z4026,Z290,Z290⟩,(R Z1072 u69 69),(R u101 Z1889 101),(R u121 Z3039 121)⟩,⟨⟨Z493,Z4120,Z493,Z493⟩,(R u120 Z1226 120),(R u60 (R u44 Z2235 44) 60),Z3422⟩,⟨Z704,Z1489,(R Z2483 u108 108),Z3690⟩,⟨Z899,Z1588,(R u120 Z2783 120),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3930,(R u1 Z5 1),(R u1 Z5 1)⟩,Z905,Z1594,Z2798⟩,⟨⟨(R Z296 u69 69),Z4033,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1080,(R u101 Z1898 101),(R u57 Z3110 57)⟩,⟨⟨(R u76 Z522 76),(R Z4129 u126 126),(R u76 Z522 76),(R u76 Z522 76)⟩,(R u57 Z1239 57),(R u37 Z2294 37),Z3445⟩,⟨(R u7 Z714 7),Z1496,(R u57 Z2490 57),Z3713⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3973,(R u1 Z36 1),(R u1 Z36 1)⟩,Z938,(R (R Z1631 u28 28) u64 64),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z331 71),Z4052,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1125,(R u101 Z1941 101),(R Z3183 u58 58)⟩,⟨⟨(R (R (R u76 Z597 76) u92 92) u108 108),(R Z4151 u126 126),(R (R (R u76 Z597 76) u92 92) u108 108),(R (R (R u76 Z597 76) u92 92) u108 108)⟩,(R u121 Z1280 121),Z2342,Z3509⟩,⟨Z772,Z1512,(R Z2588 u116 116),Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3992,(R u65 Z70 65),(R u65 Z70 65)⟩,Z971,(R u101 (R u65 Z1698 65) 101),(R u57 Z2923 57)⟩,⟨⟨Z386,Z4072,Z386,Z386⟩,(R u71 Z1167 71),(R u100 Z2055 100),(R u120 Z3299 120)⟩,⟨(R Z651 u69 69),Z1341,Z2392,Z3564⟩,⟨(R u76 Z801 76),Z1538,(R Z2644 u116 116),Z3879⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4011,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R Z1049 u5 5),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z2940 121)⟩,⟨⟨Z459,Z4094,Z459,Z459⟩,(R u120 Z1212 120),Z2170,Z3337⟩,⟨Z688,Z1393,Z2435,Z3615⟩,⟨Z869,Z1566,(R u101 Z2742 101),Z3907⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3938,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z909,Z1600,Z2824⟩,⟨⟨(R u7 Z306 7),Z4037,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1103,(R u37 Z1910 37),(R u57 Z3117 57)⟩,⟨⟨(R u76 Z529 76),(R Z4133 u106 106),(R u76 Z529 76),(R u76 Z529 76)⟩,(R u57 Z1248 57),(R u101 Z2311 101),Z3454⟩,⟨(R u71 Z736 71),Z1500,(R u121 Z2523 121),Z3754⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3979,(R u1 Z41 1),(R u1 Z41 1)⟩,Z947,Z1641,(R u120 Z2894 120)⟩,⟨⟨(R u7 Z339 7),Z4057,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1129,(R u37 (R u7 Z1974 7) 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z605,Z4157,Z605,Z605⟩,(R (R Z1311 u28 28) u58 58),Z2346,Z3519⟩,⟨(R Z783 u12 12),Z1516,(R Z2593 u116 116),Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3998,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1017 u92 92),Z1730,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z415 65),Z4078,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1174 71),(R u57 Z2067 57),Z3317⟩,⟨Z661,(R (R Z1364 u28 28) u59 59),Z2409,Z3570⟩,⟨Z811,(R Z1550 u126 126),(R u52 Z2651 52),Z3883⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4017,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1054,(R u37 Z1875 37),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z469 76),Z4102,(R u76 Z469 76),(R u76 Z469 76)⟩,Z1219,(R Z2217 u108 108),Z3384⟩,⟨Z696,Z1467,(R Z2459 u64 64),Z3620⟩,⟨Z881,Z1580,Z2771,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3963,(R u65 Z23 65),(R u65 Z23 65)⟩,Z914,Z1604,(R u120 Z2836 120)⟩,⟨⟨(R u7 Z316 7),Z4042,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1108,(R u101 Z1932 101),(R u121 Z3144 121)⟩,⟨⟨Z545,(R Z4139 u106 106),Z545,Z545⟩,(R u121 Z1265 121),(R u101 Z2320 101),Z3469⟩,⟨(R u71 Z746 71),Z1504,Z2541,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3983,(R u1 Z45 1),(R u1 Z45 1)⟩,Z956,(R Z1655 u92 92),(R u120 Z2901 120)⟩,⟨⟨Z360,(R Z4063 u126 126),Z360,Z360⟩,(R u7 Z1141 7),(R u101 (R u71 Z2000 71) 101),Z3257⟩,⟨(R Z625 u5 5),Z1331,Z2351,Z3528⟩,⟨(R u76 Z791 76),Z1520,(R u52 Z2601 52),Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4002,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1021 u92 92) u116 116),(R Z1763 u106 106),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z424 65),(R Z4086 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1184,(R u121 Z2106 121),Z3321⟩,⟨Z677,Z1381,Z2415,Z3577⟩,⟨(R u1 Z827 1),Z1555,(R u37 Z2703 37),Z3899⟩⟩,⟨⟨⟨Z285,Z4023,Z285,Z285⟩,Z1064,(R u37 Z1882 37),(R u121 Z3036 121)⟩,⟨⟨(R u76 Z480 76),Z4117,(R u76 Z480 76),(R u76 Z480 76)⟩,(R u120 Z1223 120),(R Z2221 u108 108),Z3390⟩,⟨Z701,Z1472,Z2471,Z3666⟩,⟨Z894,Z1584,(R Z2776 u56 56),(R Z3922 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3969,(R u65 Z32 65),(R u65 Z32 65)⟩,Z922,(R Z1627 u28 28),Z2843⟩,⟨⟨(R u71 Z322 71),(R Z4048 u126 126),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1113,(R u101 Z1937 101),Z3166⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4145 u126 126),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,(R u121 Z1274 121),Z2332,Z3501⟩,⟨Z754,Z1508,(R u52 Z2557 52),Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3988,(R u65 Z66 65),(R u65 Z66 65)⟩,Z966,(R u37 (R u1 Z1666 1) 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u71 Z367 71),Z4068,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1158 71),(R u120 (R u100 Z2049 100) 120),Z3261⟩,⟨Z637,(R Z1337 u92 92),(R (R Z2378 u106 106) u126 126),Z3547⟩,⟨(R u76 Z797 76),Z1531,Z2640,Z3874⟩⟩,⟨⟨⟨Z153,Z4007,Z153,Z153⟩,Z1028,(R u100 Z1845 100),(R u121 Z2936 121)⟩,⟨⟨Z446,Z4090,Z446,Z446⟩,Z1199,(R u44 Z2128 44),Z3328⟩,⟨Z682,(R Z1389 u92 92),Z2427,Z3593⟩,⟨(R u65 Z851 65),Z1559,(R u37 Z2716 37),Z3903⟩⟩,⟨⟨⟨Z291,Z4027,Z291,Z291⟩,(R Z1073 u69 69),(R u101 Z1890 101),(R u121 Z3040 121)⟩,⟨⟨Z509,Z4121,Z509,Z509⟩,(R u120 Z1227 120),Z2276,Z3424⟩,⟨Z705,Z1490,(R Z2484 u108 108),Z3699⟩,⟨Z901,Z1589,Z2786,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3935 u126 126),(R u1 Z6 1),(R u1 Z6 1)⟩,Z906,Z1595,(R Z2804 u126 126)⟩,⟨⟨(R Z298 u69 69),Z4034,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1083,(R u101 Z1899 101),(R u57 Z3111 57)⟩,⟨⟨(R u76 Z523 76),Z4130,(R u76 Z523 76),(R u76 Z523 76)⟩,(R u57 Z1242 57),(R u101 Z2304 101),Z3446⟩,⟨(R u7 Z716 7),Z1497,(R u57 Z2493 57),Z3746⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3974,(R u1 Z37 1),(R u1 Z37 1)⟩,Z940,(R (R Z1632 u28 28) u64 64),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z332 71),Z4054,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1126,Z1957,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R (R u76 Z598 76) u92 92) u108 108),Z4152,(R (R (R u76 Z598 76) u92 92) u108 108),(R (R (R u76 Z598 76) u92 92) u108 108)⟩,Z1288,Z2343,Z3512⟩,⟨Z774,Z1513,(R Z2589 u116 116),Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3993,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u52 Z977 52),(R u101 (R u65 Z1703 65) 101),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z389 1),Z4073,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1169 71),(R u120 (R u100 Z2056 100) 120),Z3300⟩,⟨Z652,Z1355,Z2394,Z3566⟩,⟨(R u76 Z802 76),Z1540,(R Z2645 u116 116),Z3880⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4012,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1050,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z2941 121)⟩,⟨⟨Z460,(R Z4099 u126 126),Z460,Z460⟩,Z1213,(R u44 Z2174 44),Z3339⟩,⟨Z689,Z1447,(R u44 Z2436 44),Z3616⟩,⟨Z875,Z1568,Z2748,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3960,(R u65 Z19 65),(R u65 Z19 65)⟩,Z910,Z1601,(R Z2829 u56 56)⟩,⟨⟨(R u7 Z312 7),Z4039,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1104,(R u37 Z1911 37),(R u57 Z3118 57)⟩,⟨⟨Z531,(R Z4134 u106 106),Z531,Z531⟩,(R u57 Z1250 57),(R u101 Z2313 101),Z3455⟩,⟨(R u71 Z739 71),Z1501,(R u121 Z2525 121),Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3980,(R u1 Z42 1),(R u1 Z42 1)⟩,Z948,Z1642,(R u120 Z2895 120)⟩,⟨⟨(R u7 Z340 7),Z4058,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1132 7),(R u101 (R u71 Z1988 71) 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z609,(R Z4160 u126 126),Z609,Z609⟩,(R (R Z1312 u28 28) u58 58),Z2347,Z3522⟩,⟨(R u76 Z785 76),Z1517,Z2594,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3999,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1018 u92 92) u116 116),(R u100 Z1750 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z418 65),Z4083,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1175 71),(R u57 Z2074 57),Z3318⟩,⟨Z662,(R (R Z1365 u28 28) u59 59),Z2411,Z3572⟩,⟨(R u1 Z814 1),(R Z1551 u126 126),(R u60 (R u52 Z2656 52) 60),Z3884⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4018,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1056,(R u37 Z1876 37),(R u121 Z2945 121)⟩,⟨⟨Z472,(R Z4114 u106 106),Z472,Z472⟩,Z1220,(R Z2218 u108 108),Z3385⟩,⟨Z697,Z1468,Z2463,Z3661⟩,⟨Z882,Z1581,Z2772,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3964,(R u65 Z25 65),(R u65 Z25 65)⟩,Z915,Z1605,(R u120 Z2837 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4043,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1109,(R u101 Z1933 101),(R u121 Z3149 121)⟩,⟨⟨(R u76 Z573 76),Z4140,(R u76 Z573 76),(R u76 Z573 76)⟩,(R u121 Z1268 121),(R u101 Z2322 101),Z3472⟩,⟨(R u71 Z748 71),Z1505,(R u52 Z2542 52),Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3984,(R u65 Z63 65),(R u65 Z63 65)⟩,Z958,Z1656,(R u120 Z2905 120)⟩,⟨⟨(R u71 Z362 71),Z4064,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1145 7),Z2011,Z3258⟩,⟨Z628,Z1334,Z2359,Z3530⟩,⟨Z794,Z1527,(R Z2620 u59 59),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4003,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1022 u92 92) u116 116),Z1765,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z428 65),Z4087,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1187,(R u121 Z2109 121),Z3322⟩,⟨Z678,Z1384,Z2418,Z3579⟩,⟨(R u65 Z840 65),Z1556,(R u37 Z2706 37),Z3900⟩⟩,⟨⟨⟨Z287,Z4024,Z287,Z287⟩,Z1067,(R u37 Z1885 37),(R u121 Z3037 121)⟩,⟨⟨Z483,Z4118,Z483,Z483⟩,(R u120 Z1224 120),(R u60 (R u44 Z2226 44) 60),Z3397⟩,⟨Z702,Z1476,Z2475,Z3670⟩,⟨Z895,Z1585,(R Z2777 u56 56),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3970,(R u65 Z33 65),(R u65 Z33 65)⟩,Z926,(R (R Z1628 u28 28) u64 64),Z2845⟩,⟨⟨(R u71 Z327 71),Z4049,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1121,(R u101 Z1938 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4146,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,(R u121 Z1276 121),Z2335,Z3503⟩,⟨Z758,Z1509,(R Z2566 u58 58),Z3810⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3989,(R u65 Z67 65),(R u65 Z67 65)⟩,Z968,(R u37 (R u1 Z1677 1) 37),(R u120 Z2909 120)⟩,⟨⟨(R u71 Z368 71),Z4069,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1161 71),(R u100 Z2050 100),Z3262⟩,⟨Z644,(R Z1338 u92 92),(R (R Z2380 u106 106) u126 126),Z3548⟩,⟨Z798,Z1532,(R Z2641 u116 116),Z3875⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4008 u106 106),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1032,(R u100 Z1848 100),(R u121 Z2937 121)⟩,⟨⟨Z450,Z4091,Z450,Z450⟩,(R Z1205 u56 56),(R u44 Z2130 44),Z3331⟩,⟨Z684,(R Z1390 u92 92),Z2430,Z3596⟩,⟨Z859,Z1560,(R u101 Z2729 101),Z3904⟩⟩,⟨⟨⟨Z293,Z4028,Z293,Z293⟩,(R Z1075 u69 69),(R u101 Z1891 101),(R u121 Z3041 121)⟩,⟨⟨(R Z514 u12 12),Z4122,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u120 Z1228 120),(R u37 Z2278 37),Z3425⟩,⟨(R u7 Z707 7),Z1493,Z2485,Z3708⟩,⟨Z902,Z1590,(R u120 Z2791 120),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3936 u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,Z907,Z1597,Z2806⟩,⟨⟨(R u7 Z304 7),Z4035,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1097,(R u101 Z1901 101),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z525 76),Z4131,(R u76 Z525 76),(R u76 Z525 76)⟩,(R u57 Z1244 57),(R u101 Z2307 101),Z3449⟩,⟨(R u7 Z720 7),Z1498,(R u121 Z2516 121),Z3752⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3975,(R u1 Z38 1),(R u1 Z38 1)⟩,Z944,Z1635,(R u120 Z2889 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4055,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1127,(R u37 (R u7 Z1962 7) 37),Z3211⟩,⟨⟨Z599,Z4153,Z599,Z599⟩,(R Z1309 u28 28),Z2344,Z3515⟩,⟨Z778,Z1514,(R Z2590 u116 116),Z3825⟩⟩,⟨⟨⟨Z87,Z3994,Z87,Z87⟩,(R Z991 u28 28),(R u101 (R u65 Z1704 65) 101),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z392 1),Z4074,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1171 71),(R u120 Z2057 120),(R u120 Z3310 120)⟩,⟨Z653,Z1358,Z2401,Z3568⟩,⟨(R u76 Z803 76),Z1543,Z2646,Z3881⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4015 u126 126),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1051,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z2942 121)⟩,⟨⟨(R Z462 u12 12),(R Z4100 u126 126),(R Z462 u12 12),(R Z462 u12 12)⟩,(R u120 Z1215 120),Z2214,Z3341⟩,⟨Z693,Z1450,(R u44 Z2442 44),Z3618⟩,⟨Z878,Z1569,Z2753,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3961,(R u65 Z21 65),(R u65 Z21 65)⟩,Z911,Z1602,(R u120 Z2833 120)⟩,⟨⟨(R u7 Z314 7),Z4040,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1105,(R u37 Z1913 37),(R u121 Z3142 121)⟩,⟨⟨Z535,(R Z4135 u106 106),Z535,Z535⟩,(R u57 Z1251 57),(R u101 Z2316 101),Z3456⟩,⟨(R u71 Z740 71),Z1502,(R u121 Z2529 121),Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3981,(R u1 Z43 1),(R u1 Z43 1)⟩,Z950,(R Z1653 u92 92),(R u120 Z2899 120)⟩,⟨⟨(R u7 Z341 7),Z4059,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1135 7),(R u101 (R u71 Z1997 71) 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z620 u5 5),Z4161,(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1313 u58 58),Z2348,Z3524⟩,⟨Z787,Z1518,(R u52 Z2595 52),Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4000,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1019 u116 116),(R u100 Z1751 100),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z421 65),Z4084,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1177,Z2086,Z3319⟩,⟨Z673,(R (R Z1366 u28 28) u59 59),Z2412,Z3574⟩,⟨(R u1 Z817 1),Z1553,(R u60 (R u52 Z2662 52) 60),Z3886⟩⟩,⟨⟨⟨Z261,Z4019,Z261,Z261⟩,Z1058,(R u37 Z1879 37),(R u121 Z2981 121)⟩,⟨⟨(R u76 Z477 76),(R Z4115 u106 106),(R u76 Z477 76),(R u76 Z477 76)⟩,(R u120 Z1221 120),(R Z2219 u108 108),Z3386⟩,⟨Z698,Z1469,Z2464,Z3663⟩,⟨Z891,Z1582,Z2773,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3965,(R u65 Z26 65),(R u65 Z26 65)⟩,Z916,Z1606,(R u120 Z2839 120)⟩,⟨⟨(R u71 Z320 71),Z4044,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1110,(R u101 Z1934 101),(R u121 Z3150 121)⟩,⟨⟨(R u76 Z577 76),Z4141,(R u76 Z577 76),(R u76 Z577 76)⟩,(R u121 Z1270 121),Z2325,Z3473⟩,⟨(R u71 Z749 71),Z1506,(R u52 Z2553 52),Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3985,(R u65 Z64 65),(R u65 Z64 65)⟩,Z961,(R Z1657 u92 92),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R u71 Z363 71),Z4065,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1148 7),(R (R Z2032 u36 36) u56 56),Z3259⟩,⟨Z631,(R Z1335 u92 92),Z2370,Z3531⟩,⟨(R u76 Z795 76),Z1528,Z2636,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4004,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,(R u100 Z1799 100),(R u121 Z2934 121)⟩,⟨⟨Z436,Z4088,Z436,Z436⟩,Z1193,(R u44 Z2118 44),Z3324⟩,⟨Z679,Z1385,Z2420,Z3589⟩,⟨(R u65 Z843 65),Z1557,(R u37 Z2710 37),Z3901⟩⟩,⟨⟨⟨Z288,(R Z4025 u106 106),Z288,Z288⟩,(R Z1070 u69 69),(R u37 (R Z1888 u5 5) 37),(R u121 Z3038 121)⟩,⟨⟨(R Z491 u106 106),Z4119,(R Z491 u106 106),(R Z491 u106 106)⟩,Z1225,(R u60 (R u44 Z2229 44) 60),Z3412⟩,⟨Z703,Z1487,(R Z2482 u108 108),Z3677⟩,⟨Z897,Z1586,(R u120 Z2780 120),Z3924⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3971 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z932,(R (R Z1629 u28 28) u64 64),Z2850⟩,⟨⟨(R u71 Z328 71),Z4050,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1123,(R u101 Z1939 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R (R u76 Z595 76) u92 92) u108 108),Z4147,(R (R (R u76 Z595 76) u92 92) u108 108),(R (R (R u76 Z595 76) u92 92) u108 108)⟩,(R u121 Z1277 121),Z2339,Z3505⟩,⟨Z761,Z1510,Z2584,Z3820⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3990 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,Z969,(R u37 (R u1 Z1678 1) 37),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u71 Z369 71),(R Z4070 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1163 71),(R u120 Z2053 120),Z3263⟩,⟨(R Z647 u69 69),Z1339,(R (R Z2381 u106 106) u126 126),Z3550⟩,⟨Z799,Z1534,(R Z2642 u116 116),Z3876⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4009,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1044 u5 5),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u121 Z2938 121)⟩,⟨⟨Z457,Z4092,Z457,Z457⟩,Z1209,(R u44 Z2132 44),Z3333⟩,⟨Z686,(R Z1391 u92 92),Z2432,Z3613⟩,⟨Z864,Z1562,(R u101 Z2732 101),Z3905⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4029,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1076,(R u101 Z1892 101),Z3105⟩,⟨⟨(R Z515 u12 12),Z4123,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1229,(R u37 Z2285 37),Z3427⟩,⟨(R u7 Z710 7),Z1494,(R Z2486 u108 108),Z3710⟩,⟨Z903,Z1591,(R u120 Z2792 120),Z3928⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
