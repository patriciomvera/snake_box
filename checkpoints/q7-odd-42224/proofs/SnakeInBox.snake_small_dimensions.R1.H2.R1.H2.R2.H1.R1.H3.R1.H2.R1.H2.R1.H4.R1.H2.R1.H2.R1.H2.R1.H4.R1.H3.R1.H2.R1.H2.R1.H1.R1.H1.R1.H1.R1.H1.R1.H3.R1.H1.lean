import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2331741 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16912449615) (lf 286739) (lf 286739)) (lf 129204227498147) (lf 68725718605909) (lf 3195163)) (node (lf 1695889) (lf 9076653869361651925158) (lf 59930162520133) (lf 3482023)) (node (lf 100615985504407) (lf 55531042021381) (lf 139104127590573) (lf 100065759117336)) (node (lf 2885984291) (lf 1712335) (lf 1007723) (lf 13893009460))) (node (node (node (lf 4630683653) (lf 138555109113976) (lf 4630683653) (lf 4630683653)) (lf 16040452267) (lf 139103053766869) (lf 3408183)) (node (lf 12013707411) (lf 1116994424628740248) (lf 1062977070777794724) (lf 3391869)) (node (lf 84122707067016) (lf 15503794375) (lf 1007735) (lf 100066027552796)) (node (lf 1315106069256880132) (lf 1794259) (lf 139105067180253) (lf 15436529718))) (node (node (lf 581639) (lf 12148170915) (lf 6510338139) (lf 3408201)) (node (lf 46731190509573) (lf 103916399665325) (lf 128108608659657) (lf 1376391)) (node (lf 981886983952621714) (lf 745539) (lf 2056403) (lf 12483625018)) (node (lf 125906229436549) (lf 990909030104334484) (lf 17249009888) (lf 1695811))) (node (node (lf 110512261243017) (lf 846777897163571364) (lf 141302345474257) (lf 3490133)) (node (lf 117110136316053) (lf 105015575691422) (lf 15906726059) (lf 14227767303)) (node (lf 10671579287) (lf 7315628109) (lf 2039929) (lf 1597612)) (node (lf 8486322024707295297670) (lf 66526426767385) (lf 3178761) (lf 116561655005256)))) (node (node (node (node (lf 1335429) (lf 15436775508) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 68725987057749) (lf 3309861)) (node (lf 1695903) (lf 9076653868811560468630) (lf 59930162274341) (lf 3539315)) (node (lf 12282224791) (lf 125908377215173) (lf 1135037413930401964) (lf 109961363914776)) (node (lf 6644097059) (lf 1712209) (lf 16980599003) (lf 15436513332))) (node (node (lf 13221568645) (lf 1071961176664260774) (lf 139103322218709) (lf 3522871)) (node (lf 1220629) (lf 1414197357163462698) (lf 9076870068535266394310) (lf 3539325)) (node (lf 101165338624136) (lf 99135754491495030974873608) (lf 1007715) (lf 109961632350236)) (node (lf 99517413499043) (lf 51132995624981) (lf 1153060609606910140) (lf 13087752250))) (node (node (lf 1630343) (lf 12282388627) (lf 15101321375) (lf 3539273)) (node (lf 83418980732527781374738436) (lf 139100906021037) (lf 128108608430249) (lf 12080701492)) (node (lf 6241361947) (lf 1794253) (lf 1728691) (lf 1376335)) (node (lf 1368103) (lf 135254830104726) (lf 3252619) (lf 15033172035))) (node (node (lf 147336437276676) (lf 846777897163456660) (lf 1859683) (lf 3318163)) (node (lf 117110136283269) (lf 811075) (lf 1941613) (lf 15301640199)) (node (lf 14966579351) (lf 15906513101) (lf 1693419988264484952) (lf 14228488276)) (node (lf 128105521160357) (lf 6241869851) (lf 3211535) (lf 136352864600136)))) (node (node (node (node (lf 1335443) (lf 15436873824) (lf 1335443) (lf 1335443)) (lf 130303739076749) (lf 51132995575837) (lf 3309867)) (node (lf 114358941221000) (lf 101717107875993) (lf 13134568224772871192612) (lf 3424633)) (node (lf 5972893719) (lf 117111747289221) (lf 131407344681134) (lf 123155503644696)) (node (lf 11476983971) (lf 123709085524113) (lf 1135045110511911098) (lf 12214362166))) (node (node (lf 11074183301) (lf 3557187619) (lf 139103322218653) (lf 3522875)) (node (lf 46731190509587) (lf 105015911211163) (lf 9076870068535266164902) (lf 3441023)) (node (lf 10404368998033204142098) (lf 128107132035271) (lf 811059) (lf 123155772080156)) (node (lf 95119098552453) (lf 12544200349672429731860) (lf 1720442135784570974) (lf 116560715481146))) (node (node (lf 84122371432581) (lf 169328347856932) (lf 6510338137) (lf 3342667)) (node (lf 99516339626131) (lf 139100905971869) (lf 136904835670185) (lf 12483354682)) (node (lf 990895282651873428) (lf 1794243) (lf 8121147447) (lf 15302197348)) (node (lf 127004935774371) (lf 53332287332425) (lf 3318163) (lf 1884227))) (node (node (lf 112711552966797) (lf 1396180759362289686) (lf 15772459235) (lf 3514795)) (node (lf 7822230220957683957892) (lf 1859779) (lf 8389501029) (lf 16643981319)) (node (lf 794655) (lf 15906611405) (lf 140754200477880) (lf 16644407416)) (node (lf 8560118005452542083208) (lf 14832853147) (lf 3326223) (lf 15033172047)))) (node (node (node (node (lf 1089541) (lf 136354743648356) (lf 1089541) (lf 1089541)) (lf 8707709974640019669132) (lf 105181121531399715726917660) (lf 3473717)) (node (lf 5570207763) (lf 136901614280873) (lf 1062977070778040484) (lf 3539321)) (node (lf 101715094462613) (lf 8412634141899923931268) (lf 909393) (lf 138548666662936)) (node (lf 1351717) (lf 5704933395) (lf 208915598884956) (lf 13893025846))) (node (node (lf 1105927) (lf 3691405331) (lf 139103053652125) (lf 3227973)) (node (lf 29138736029701) (lf 9224227824150620029082) (lf 7047258185) (lf 10201653272)) (node (lf 120409073885339) (lf 1044949476249747592) (lf 2023651) (lf 138548935098396)) (node (lf 125905424130181) (lf 121510330671253) (lf 210014640652382) (lf 136351925076026))) (node (node (lf 110511187370117) (lf 169328347742228) (lf 12986944728738600517712) (lf 3375445)) (node (lf 99516339658901) (lf 105015911309471) (lf 7315742763) (lf 647175)) (node (lf 253979) (lf 1679437) (lf 16712130743) (lf 12081004596)) (node (lf 127005875298467) (lf 66526426865689) (lf 3449251) (lf 16912449603))) (node (node (lf 148439304486918) (lf 105015777091751) (lf 15772442787) (lf 3285391)) (node (lf 10256524826167014998022) (lf 55531042054213) (lf 139104127639781) (lf 85772107743256)) (node (lf 794649) (lf 663631) (lf 1024123) (lf 12080144436)) (node (lf 163834346430498) (lf 9224371956933029675162) (lf 3227927) (lf 1884239))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16913129596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 51133398294557) (lf 3277083)) (node (lf 1302663) (lf 9076653869361651925142) (lf 59930162520101) (lf 3359091)) (node (lf 10671562903) (lf 97926090784102505085681668) (lf 130307497500845) (lf 102264782405656)) (node (lf 3422855203) (lf 1695943) (lf 1007707) (lf 116560312827956))) (node (node (lf 4630814725) (lf 12819226791) (lf 121510733455517) (lf 3424567)) (node (lf 10403111059) (lf 1116994424628641944) (lf 128108608643271) (lf 3416479)) (node (lf 101165338640532) (lf 8486430125394151096454) (lf 974947) (lf 102265050841116)) (node (lf 95119098552483) (lf 1728659) (lf 141304224653533) (lf 136351656640566))) (node (node (lf 1122439) (lf 12148170899) (lf 6510338079) (lf 3424585)) (node (lf 46732801187861) (lf 103916399665309) (lf 128108608659625) (lf 1409031)) (node (lf 1286173) (lf 12175328519692063703106) (lf 2056371) (lf 1376323)) (node (lf 8412526040113757855906) (lf 120960574849172) (lf 3162371) (lf 1695939))) (node (node (lf 6198790635083801870468) (lf 846777897163571348) (lf 123709958095056) (lf 3539285)) (node (lf 99516339626117) (lf 565315) (lf 16040943843) (lf 14228185172)) (node (lf 12819095707) (lf 100344827939109294114897932) (lf 1693419988264484952) (lf 13423181896)) (node (lf 101716168335525) (lf 1794139) (lf 3211529) (lf 123158724870216)))) (node (node (node (node (lf 1597573) (lf 136353669906516) (lf 1597573) (lf 1597573)) (lf 1053944579064422562) (lf 53332555767837) (lf 3227943)) (node (lf 1695919) (lf 101717107974313) (lf 13134568226422340206660) (lf 3252619)) (node (lf 6715326495144419672198) (lf 117111478853765) (lf 1957999) (lf 10201194520)) (node (lf 11208532131) (lf 6510223437) (lf 16980598971) (lf 136351522422836))) (node (node (lf 10000375941) (lf 1466419) (lf 123709890928797) (lf 3359035)) (node (lf 29138736029715) (lf 1414197357163462682) (lf 9076870068535266394278) (lf 3359103)) (node (lf 1269787) (lf 99135754527523827993837576) (lf 1007699) (lf 10469629980)) (node (lf 125905692565667) (lf 46734814781461) (lf 1153060609606779068) (lf 109963645616186))) (node (node (lf 1122313) (lf 12550824099) (lf 1008928926708908190) (lf 3195211)) (node (lf 86321931657363) (lf 139100906021021) (lf 136904835899593) (lf 12214255623)) (node (lf 51129237069845) (lf 1925325) (lf 1126035161941164210) (lf 1695912)) (node (lf 161630826807302) (lf 135254024700054) (lf 3260675) (lf 15033983072))) (node (node (lf 95118293082253) (lf 1499191) (lf 7181475939) (lf 3342687)) (node (lf 6641530511650192507012) (lf 1614019) (lf 7315742821) (lf 15301927012)) (node (lf 14966841503) (lf 14832738501) (lf 206716307046488) (lf 15033794656)) (node (lf 828755251310133384) (lf 6376087579) (lf 3244303) (lf 138551887888456)))) (node (node (node (node (lf 1597587) (lf 136354475212896) (lf 1597587) (lf 1597587)) (lf 846771849111306380) (lf 68725718556701) (lf 3375413)) (node (lf 1204243) (lf 136901614297257) (lf 13134568226422339960868) (lf 3449251)) (node (lf 1677893641) (lf 125908377182341) (lf 7449976937) (lf 125354526933016)) (node (lf 15235080355) (lf 941365585509941392) (lf 2072701) (lf 13087719478))) (node (node (lf 13221666949) (lf 3557187603) (lf 139103053717709) (lf 3350935)) (node (lf 46732801122323) (lf 138001528610971) (lf 9076870067985174806694) (lf 3506559)) (node (lf 102815008792731) (lf 128106595147913) (lf 679987) (lf 125354795368476)) (node (lf 125905692598437) (lf 12544182333624451366932) (lf 210014909153390) (lf 123157785346106))) (node (node (lf 92918464454789) (lf 169328347856916) (lf 6510338129) (lf 3440973)) (node (lf 117108525670547) (lf 139100905906333) (lf 1049465172316979368) (lf 1105987)) (node (lf 990895282651873420) (lf 1925315) (lf 974903) (lf 1884328)) (node (lf 100617059377319) (lf 66526963769429) (lf 3326211) (lf 1884355))) (node (node (lf 918820095555379332) (lf 11437512780695877238806) (lf 15369789603) (lf 3391845)) (node (lf 1237015) (lf 1613893) (lf 7315693645) (lf 16644104312)) (node (lf 237593) (lf 14832738445) (lf 136905708339384) (lf 16912842876)) (node (lf 1044936279962468488) (lf 14967070931) (lf 3178773) (lf 15034081376)))) (node (node (node (node (lf 2483101701) (lf 138553766936676) (lf 2483101701) (lf 2483101701)) (lf 1062952877763625100) (lf 123709890978005) (lf 3506485)) (node (lf 1812127763) (lf 136901614280857) (lf 8707908163813707907236) (lf 3187075)) (node (lf 101715094462601) (lf 8412670172895966150788) (lf 893033) (lf 11275567132)) (node (lf 55528894275619) (lf 1745107) (lf 208915598770268) (lf 116560447045686))) (node (node (lf 73735) (lf 3959840803) (lf 9298167940976811344076) (lf 3211591)) (node (lf 46730922074117) (lf 9224227824150619963546) (lf 66527500738633) (lf 10469212167)) (node (lf 120409073901723) (lf 647245) (lf 2023635) (lf 1409192)) (node (lf 99517413499013) (lf 120960574963908) (lf 141304224751841) (lf 138550948364346))) (node (node (lf 110512261111941) (lf 103915996995749) (lf 123710025212113) (lf 3391829)) (node (lf 117108525703317) (lf 105015844192430) (lf 7449960491) (lf 1695751)) (node (lf 253975) (lf 5436448837) (lf 2023655) (lf 12215222326)) (node (lf 127005875364007) (lf 66526963769417) (lf 3514795) (lf 16913031292))) (node (node (lf 1187975) (lf 101717107859607) (lf 1876069) (lf 3375473)) (node (lf 10256632915856606773254) (lf 46734143692805) (lf 130307900350637) (lf 11275534360)) (node (lf 1297089471254331416) (lf 647239) (lf 8389615723) (lf 13087703092)) (node (lf 96218878664867) (lf 1810525) (lf 3277079) (lf 1884367))))) (node (node (node (node (node (lf 1106053) (lf 123159530176596) (lf 1106053) (lf 1106053)) (lf 102816082649251) (lf 68725718605853) (lf 3178785)) (node (lf 1433735) (lf 9076626847213796245654) (lf 55531981545509) (lf 3391859)) (node (lf 12282175639) (lf 117111747322053) (lf 139104127393965) (lf 10201096216)) (node (lf 6644080675) (lf 1827023) (lf 1007675) (lf 123157382692916))) (node (node (lf 10000343173) (lf 16040452263) (lf 139103053766813) (lf 3473719)) (node (lf 14161240211) (lf 1116994424494424216) (lf 128108608413863) (lf 3441021)) (node (lf 828746454143238280) (lf 1646665) (lf 974931) (lf 10469531676)) (node (lf 99517145063587) (lf 14698569875) (lf 141304224653501) (lf 138550679928886))) (node (node (lf 1237127) (lf 12550856883) (lf 12913153249393756454942) (lf 3457353)) (node (lf 46732801122309) (lf 139100906021045) (lf 136904835915977) (lf 1409159)) (node (lf 1946378261) (lf 1695949) (lf 1859795) (lf 1597608)) (node (lf 8412490009117514285188) (lf 135254830104774) (lf 3195139) (lf 14227767363))) (node (node (lf 7379382255801213173892) (lf 828761849185206420) (lf 140752589668572) (lf 3277149)) (node (lf 117108525670533) (lf 581699) (lf 16040943787) (lf 15033171975)) (node (lf 14966579355) (lf 14027432133) (lf 206716307161192) (lf 1409103)) (node (lf 101716168335497) (lf 6376104027) (lf 3178765) (lf 125357748158536)))) (node (node (node (node (lf 1204359) (lf 138552693194836) (lf 1204359) (lf 1204359)) (lf 95119232770189) (lf 68725987057693) (lf 3309863)) (node (lf 927837191354318982) (lf 101717107974297) (lf 13134568226422340206628) (lf 3375481)) (node (lf 1253401) (lf 125907571875973) (lf 909419) (lf 13892780056)) (node (lf 11476967587) (lf 6510223433) (lf 16846250171) (lf 138550545711156))) (node (node (lf 11074117765) (lf 3691421747) (lf 139103322218701) (lf 3391803)) (node (lf 46730922074131) (lf 11585104749883086422042) (lf 8781695141208057757862) (lf 3383707)) (node (lf 32437539397651) (lf 99135754527527676485861384) (lf 1007667) (lf 13892812828)) (node (lf 125906229436579) (lf 51133264076821) (lf 1139548160517701820) (lf 12482895930))) (node (node (lf 40133852209157) (lf 12550824083) (lf 1843297) (lf 3244363)) (node (lf 99516071190675) (lf 103915996946589) (lf 136904835899561) (lf 12214919222)) (node (lf 121506572230805) (lf 1794255) (lf 2023543) (lf 14228455508)) (node (lf 96218610196643) (lf 135254830006422) (lf 3285391) (lf 15301640259))) (node (node (lf 112710479126669) (lf 1396146124410372118) (lf 6778806307) (lf 3408225)) (node (lf 7822122132367603810436) (lf 1630403) (lf 8389501035) (lf 1884167)) (node (lf 253981) (lf 15906480325) (lf 140754200477928) (lf 15302230116)) (node (lf 1044936279962468516) (lf 14967087323) (lf 3260687) (lf 14227767375)))) (node (node (node (node (lf 1597603) (lf 138553498501216) (lf 1597603) (lf 1597603)) (lf 1062952877763674276) (lf 68725718491165) (lf 3391797)) (node (lf 1543675923) (lf 136901614297241) (lf 130307766132933) (lf 3473785)) (node (lf 5972893717) (lf 8412670172896167502018) (lf 909421) (lf 15436283928)) (node (lf 15235113123) (lf 1728595) (lf 1711436586065690716) (lf 109963377180726))) (node (node (lf 13221798021) (lf 3959873587) (lf 121510330736797) (lf 3547567)) (node (lf 29139004497941) (lf 7010609527555859234970) (lf 1908841) (lf 3539327)) (node (lf 102814874558611) (lf 1044949476249747652) (lf 13651140118577370775602) (lf 15436316700)) (node (lf 99517145063557) (lf 12544200348022960848916) (lf 210014909153374) (lf 125356808634426))) (node (node (lf 110510650499205) (lf 1387137825643986964) (lf 6510321753) (lf 3457357)) (node (lf 117110136283283) (lf 1135011022429913260) (lf 1117020815994978472) (lf 1597575)) (node (lf 8117414155484147122316) (lf 1925339) (lf 16712130791) (lf 16644374648)) (node (lf 127005338443943) (lf 66526426865737) (lf 3350935) (lf 16643981379))) (node (node (lf 918828891648401540) (lf 1396180759362191382) (lf 15772475619) (lf 3424613)) (node (lf 30238247673875) (lf 46734412161093) (lf 8389501005) (lf 16912449543)) (node (lf 6509797401) (lf 15906480269) (lf 140754200363192) (lf 100067638165556)) (node (lf 1044936279962452104) (lf 16846151899) (lf 3277077) (lf 15301640271)))) (node (node (node (node (lf 2483134469) (lf 16644882552) (lf 2483134469) (lf 2483134469)) (lf 11745452199) (lf 139103322218715) (lf 3522869)) (node (lf 10134659219) (lf 136901614182553) (lf 1044961022799544484) (lf 3219847)) (node (lf 101715094446217) (lf 1630279) (lf 893009) (lf 11544002588)) (node (lf 55528894275589) (lf 14698586323) (lf 141304224768237) (lf 123157516910646))) (node (node (lf 188423) (lf 12282405043) (lf 9298167940976811278492) (lf 3342663)) (node (lf 46732801155093) (lf 9224218816401005428890) (lf 8121032777) (lf 10470088732)) (node (lf 120409073868947) (lf 745551) (lf 2023603) (lf 12080971828)) (node (lf 125906229502117) (lf 120960574963860) (lf 17249042680) (lf 13423370312))) (node (node (lf 92919001391241) (lf 103916265447573) (lf 141302345490653) (lf 3424597)) (node (lf 99516071190661) (lf 105015844192414) (lf 16040960235) (lf 1105999)) (node (lf 778271) (lf 6241755205) (lf 16577781943) (lf 12483657786)) (node (lf 6715398561535624495238) (lf 53332287234073) (lf 3547567) (lf 13422420040))) (node (node (lf 1302673) (lf 105015642742935) (lf 59930430972003) (lf 3441009)) (node (lf 100615582834835) (lf 55530236715013) (lf 139104127639725) (lf 11543969816)) (node (lf 1335331) (lf 778319) (lf 8389615707) (lf 109963242962996)) (node (lf 102816082665643) (lf 53332555817045) (lf 3293463) (lf 16643981391))))) (node (node (node (node (node (lf 1204357) (lf 125358553464916) (lf 1204357) (lf 1204357)) (lf 129205167022243) (lf 53332555767885) (lf 3178789)) (node (lf 1433759) (lf 9076653869361651826838) (lf 59930430971941) (lf 3424627)) (node (lf 12282159251) (lf 112713432342661) (lf 1067481769849749676) (lf 13087473688)) (node (lf 2886000675) (lf 1958095) (lf 16980599019) (lf 125356405981236))) (node (node (lf 11074084997) (lf 16040583343) (lf 123709890928845) (lf 3506487)) (node (lf 7748434236364146507923) (lf 1531963) (lf 127008828350631) (lf 3473789)) (node (lf 101165338640520) (lf 99135754527527676485877828) (lf 974899) (lf 13087506460)) (node (lf 125905424130211) (lf 1744981) (lf 1153060609606910172) (lf 12482797626))) (node (node (lf 1368199) (lf 12282388643) (lf 15101321435) (lf 3490121)) (node (lf 83417800140907063963435012) (lf 103916399599773) (lf 136904835915945) (lf 12080021511)) (node (lf 1946378253) (lf 1679555) (lf 1859763) (lf 13423149128)) (node (lf 8412526040113757855876) (lf 122059885166742) (lf 3227907) (lf 14228676692))) (node (node (lf 7379454313395251101828) (lf 846776247694688404) (lf 140752589652176) (lf 3293535)) (node (lf 117110136348821) (lf 680003) (lf 9224444023324234498218) (lf 15033491552)) (node (lf 12819095703) (lf 14832771277) (lf 206716307161176) (lf 1695916)) (node (lf 128104447402121) (lf 6241869907) (lf 3162383) (lf 15436677192)))) (node (node (node (node (lf 1335431) (lf 125359358771296) (lf 1335431) (lf 1335431)) (lf 130303739125901) (lf 68725718556749) (lf 3195179)) (node (lf 14026940553) (lf 136901614297269) (lf 13134550210374361710628) (lf 3408249)) (node (lf 1677910037) (lf 125908377247941) (lf 131407411994799) (lf 116558433779736)) (node (lf 15235063971) (lf 123709085556937) (lf 16846119099) (lf 102266795671606))) (node (node (lf 13221601413) (lf 3959857203) (lf 123709890863261) (lf 3440955)) (node (lf 29139004465171) (lf 105016045559979) (lf 9076843046387410583718) (lf 3408255)) (node (lf 50031738724379) (lf 128106595147973) (lf 811091) (lf 116558702215196)) (node (lf 99517413531813) (lf 12544200349672429731908) (lf 1153060608667254972) (lf 13893058618))) (node (node (lf 1188963496369373188) (lf 1482805) (lf 6510338141) (lf 3260747)) (node (lf 117108257235091) (lf 139100905971885) (lf 128108474212521) (lf 12482723847)) (node (lf 846763051944411276) (lf 1925327) (lf 991351) (lf 15033761888)) (node (lf 100616656707747) (lf 1108007568218308758) (lf 3293443) (lf 15302418532))) (node (node (lf 95118293049477) (lf 1396180759362289702) (lf 15504023779) (lf 3490145)) (node (lf 7822230218758660702340) (lf 1728707) (lf 68726792478821) (lf 1884295)) (node (lf 253977) (lf 13758931085) (lf 1153058410315186360) (lf 1884332)) (node (lf 1044928033423917192) (lf 14832853203) (lf 3293455) (lf 14228774996)))) (node (node (node (node (lf 873787397950718084) (lf 15436906596) (lf 873787397950718084) (lf 873787397950718084)) (lf 1062952877763674252) (lf 105180088500219139439820828) (lf 3424565)) (node (lf 1812111379) (lf 101716973658265) (lf 1062977070778040516) (lf 3506553)) (node (lf 10330573011789929414664) (lf 7822338331541218279556) (lf 909417) (lf 136349643374616)) (node (lf 8338730055520019054755) (lf 6107603027) (lf 208915598884972) (lf 12214460470))) (node (node (lf 7231862348606289805445) (lf 3691405347) (lf 139103053717661) (lf 3178821)) (node (lf 46731190542357) (lf 9224227824150620029098) (lf 8121032805) (lf 10200743943)) (node (lf 120407060603027) (lf 1044945627757707400) (lf 2056439) (lf 136349911810076)) (node (lf 125906229469349) (lf 12544200349672429617172) (lf 210014909087838) (lf 15436562490))) (node (node (lf 92919001325701) (lf 1387137825643986964) (lf 6510288977) (lf 3490125)) (node (lf 86321931657349) (lf 105015911309487) (lf 7449976939) (lf 13422878792)) (node (lf 990895282651824268) (lf 1053962173398220994) (lf 2040055) (lf 16912810108)) (node (lf 127005875314855) (lf 48933972287513) (lf 3416479) (lf 16644595832))) (node (node (lf 647199) (lf 101717107957927) (lf 15504007331) (lf 3457381)) (node (lf 30238650343447) (lf 55530505183301) (lf 68726792429645) (lf 16912539772)) (node (lf 794653) (lf 1695823) (lf 2056315) (lf 102266661453876)) (node (lf 1400875) (lf 14967070875) (lf 3211543) (lf 15302516836)))) (node (node (node (node (lf 2483200005) (lf 16913318012) (lf 2483200005) (lf 2483200005)) (lf 12819226795) (lf 123709890977949) (lf 3359031)) (node (lf 10403094675) (lf 833265998702641304) (lf 1062975421309026468) (lf 3375485)) (node (lf 828746454143238280) (lf 1468216364241534982) (lf 1657385143260479568) (lf 98966515908636)) (node (lf 1315079680977813508) (lf 14295916691) (lf 141304224768221) (lf 125356540198966))) (node (node (lf 319495) (lf 12550840499) (lf 1826911) (lf 3375433)) (node (lf 29139004465157) (lf 9224227823600260169882) (lf 136904835916005) (lf 1376263)) (node (lf 981871590655615122) (lf 876623) (lf 2056419) (lf 12215189558)) (node (lf 125905692565637) (lf 117112082825364) (lf 17249042656) (lf 647235))) (node (node (lf 110511187435657) (lf 101716973625493) (lf 141302345490641) (lf 3473749)) (node (lf 117108257235077) (lf 105015844126878) (lf 15906726115) (lf 1695879)) (node (lf 6375596055) (lf 7315497029) (lf 2023607) (lf 1409091)) (node (lf 8486285992611741450374) (lf 66526963769369) (lf 3383707) (lf 13893173320))) (node (node (lf 1433745) (lf 7010591510958326464662) (lf 57731139264549) (lf 3457393)) (node (lf 10268893331) (lf 55531042086981) (lf 139104127590605) (lf 98966247473176)) (node (lf 2617548835) (lf 909391) (lf 8389615675) (lf 12080242740)) (node (lf 102815948431523) (lf 68725987057755) (lf 3522841) (lf 16644694136))))))
set_option maxRecDepth 524288 in
private def p2331741 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa0408088e29367041409146178af2185a4d8c4bd0fcd26be28585b2935b075c4a58712935702a412945f388de12a202dc05b0be526a629385251319269e30b8252934b15e42a785d78bae16624d1c0f307911b46368808c8c2f185c48ec91d0b312686079843f0791267e0d181ff042526760ff8196933704d40a849998af216d24cbc06b02ad265634d85c3000518e634586389327075c03081f28cfb1a44349867c93230f2c1e683a10895263e14c8268931b094c4c5c85b076126262b3868f0d46196c06188b71055261e1cd83c08ca315fc2068598868719441a14985853215ca4c1c23f0582099a4c0c5bf0ae109ce116827292ff10841fc46a188560f0a2ebc5d70d4124de25b84f1126e15aa4bec3bf12f7152413349798a8a12ca4bbc2650a920efa4bac409076125ce29583b092e308b4128496f81ee03d42e448b78a660ec233bc48b116e19da2ffc4f10b2d17762ee85fe8bd317a403c496d81ce098a4b5c54108ce0d941dd4969898a15b24b3c07104310da6282895286cf0da41b385ae92cb06f41334963820e0a12326c64d0685258608283ca92bf0f4417c83b692bb06cc24c495b820a0a441414959817a0eca415c82b0acd255e0e7828092ab0c3c24f464f8cca17361a185cd0c9d254e038821a92a30b24101821883e324940dc81f1093212741b68029062d253e0828284929b0f842b5494b88de156c19084c1095d25262aa84c5123120ae4158252928f130c0f64945807a00fc1394943891a14a42cb494188b624fe415825092671084499493d88520f0a0e3c0bd04b1070e0e18009038d24ee04f83f1027d24e625b84f10ac624de41685968be706e40f840c9800603242e1869b0be524d618783ba92670e741e0493188de0c24260849c88b7248422d84bd0e5124960dc83130939116e49089250cc21cc422d8734925f111c1d083c488b7156c19084b50e5a1c9c35e84b70e661c6c23784af03a2075422d872f07b21be40308339066e0e44186808d002e11241d183c488b70e6c42f83090776116c19a492d873a0eea495c1a7093124a62388496924b248425a84b7097a1ccc38d87350e5211bc49285670a9a1544390832103ae12ba492c4bd0e521cd41e983df0e5e249437c492781be0efa492c39b096a1c9c35e83210ab622fc07f8059002e11dc25781d10e35016602c830b066d248e18283ba9243153c2b2491f845e094248ec6930d49246e26e8511044e088415b4919864222fc2a284ae82cb05941fb844a8b7302f41eb82530a660eca2dbc5b90a4216da48bc585055122e6293852d0b6919862a785668bb308940f942578bb2095c29685330b320ed432ec6a50bb71a4c32e45d98c2e186c2ec85db0d4a198445c49158aa609c2489c395079124462968598921f240c046890d82660b6415c490383fa240a485c309092d192e3258342921308d4155490789d224162bc859692070b5c15b49018346065a47fc3d30acd177e2ef862b055523f62e085aa91f7161415548f983fe0af247bc0db11eb10dc479c39b077923c617082b88d57177c35585b48aeb0a74268857491df036c09048ed8a8a0ef2475c0d104c523a626888c491cf21ac34f48e583e6062c0fa48e383a60232470c85b0765237e2ac857291bb07fc10a48db9056159246cc46f092d235e16788d58352099a469c1bd11a3140424c48cf8352231a2ebc5d70d1e159a466c36d06d6169a465c1d703e123260d788c7859e0982462c2991145230e2dd88c18aae15b245fc3210ab60f2a45ec0cf073e0efa45dc57f0b3122e61da852b0b3122de34086a6916b0c2424e48b3839e091c14248b1802e22be17582ed066d22b6109821506ea01ca143c53d050d22ae1c08383067119ce35186729153069413048a784820982452c4c50ea517f61ce83bc8ba317442fe48a38aae15ca18dc339066e0d9418d488b8a8a11cc44583be9143131c3f3489f8bb21a442b2489d864212ba2fbc5f70d3a180244dc243019a098a336c66d0cb5226628085a8912f033c09248958d3a183a449c5430b591f1e3e3801691230a7414b878a911f16ec2ba488d8dc61fbc046488b819e005a33ac6930ce91ea63d486d1002d222614d82970ea9221e14785590ae122162aa84bf0ad9220e14c84cd0ae9220623c854a90ff059409f487d8aae15c243dc079068617a434e864a90f310ac1de4877886e16aa43ac429077919be338866e90e71a84336c6a30cd921c61cd83ca8cf721ac33d486f8486035413146298bba18a2436c4cd093121ae35686aa90d3162c2a548678d261a420b0c46f098612aa051c1610146042a432c4370b59218e35886238d26188a430c5dd0c39217e1cd83c490bb13a42cb46838a6a166434186ad0d3d216e425861a90b3033c1cf83bc90af104c2cc48558bbe0e54429c6830a69214607382668be318f42eac0790baa17c2427c06b0119213641986a49097176c3304849845e094a423c21b042e063410548458d461a82421c2950ae1187e356861e8b93000c03c85c50d3a17a22e3c0030b92171a420c48d107f186441ec6810ced20ee116825290731a8c32d483780060d0c2e3868b0c9920d621485a69067176430b48318afe165a417c5970aca20b635086a30d1d20ae34786158d461852414c2f9075d0d4e1a98016904f0c241dd4825896e205a411c4b70f3d) (q (ReplayFast.packedGroup 6 0x16d42db82ab02de14944d4850d07d217a41d982f50c9522965338559114a15b2533c5bb14cb05e43a74a6389d611ac2464a61872e0ff41d84a5f8b0e13e42d64a5d8aba2072362c00b0d8928660058a18807700f401d8116821304241e54a5b8ce6190252cc83912bd28ee3c08a3a94af05e452ac1730e61294e3cc80150016004c34441098212294622583c4949f11bc25f8498949b004400480ec8997132c2b94a4b8a7e1504257827b079529261478572948f0a3c522c23d04c1290e25484af044a1442520c32108de252c25482250a22077426e818b093128fe1fe8407068528762628572942f12fc45146118016285a301c7ff14522872098c0790bda184430181f902620ab2220c441088621ea4bcc979079d289e0058a26947b0e641d84a3b802a004c00586869473218c2d94a3781c603443454a35817a094a4f1c2ab04a604ac4f14a33848206a41304a31802e23ae12188ea945f028c1e44a2d800618440fc4a2b853e21f2514c5ab0b5e161c2c48505001525a62aa8968944f004c00a86708bef04c42fb80f8944b10fc2858a23864212a4510c5450789287e0b283c8943b16ac2d785870b12141450b4a1b802a004c3494a19802a004c3404913887e244a362c0150d89285e00a80130d1517c61bd85f105c928562a98a138b0a16d2508c49d09320db418b4a0f81e607244a44a0d8aa609ba505c7490e861722504c2c700d6084a503c541077928163e487f10dca1722501c4ed10f528062bc868d0d1e21ac42289990b3205741f289ff888a27f62ea866a939f08b434686990c3e21843a2825301e6273a4fdc24503fe068c0e781970a720a14140810105ae02344fcc05d03d527de0ff82dd002927d61c8809093e7005c1ef869293e308b43a282530c2a18824f7c58f07f125fe3ca83e10e01243e2c7813d088e0fe23edc7db0e220f843f147db87be0f6c38447d7878e0f242ad83228fa711c42a547cf849a092c1a847cb846208cc2e347c786e20db41e047c38b1e1b5415c42b582660b6415a47bd89e21d423c9c59b0b2e101420a857b0c991c1e383877b84960af23b0c541077d1d1611682708e4f08b413747078b1e0d4436a86e3849a0af2256c4ad0a7212c236ac13d06a11b16009869c8d7b0bac1e0460783fa07fc18f808c89ef26542e386070c9a13dc0d046a3858e243a00bc6e7002d1a6e37b869a8d271ae4349468b8de61a2a344c6cd0d111a1e36486868d3b1b8c3e346858dde1a12340c6bd0d0119fe375867e8cf31b0433c46718d8a19c2334c6d70cd118ce2c4897e86af1b7c1ab42ed80920bb2191c38306450c7e36f863285cb0dec172831e86af1b541ab4015802a0d5a005c00b06ad004e0098356802f1f2c00b469b8fb6005a349c707002d1a2e3eb80168d131e4c00b46878ef6005a342c7d3002d1a0639380168cff1f3c00b46798e8a005a338c761002d19a63de80168c671f0c00b435186a2005a176c2ed002d0bbe1778016868f0d1c00b42eb85d6005a178c2f1002d174e31985d280f319a403c40038cd2000a333c6690ccd172e33c85ca8c171a2c30545f98d1617e2325c69d0c95171634e85c48bcf1a6c2f346558d261952321c6930c85194e35186528c5b1a8c31645eb8ce217aa323c6710c8d17be34085ee8caf1a0433f46458d02191229ac6890a69195634385348ca71a1429a43638ca60d8a2f7c65506c517ae32b836280f317bc03c45e78bce01e22e7c5eb00f1000e2e780028b97172c00145d38ba6000a4b7c4dd0a21238e14888e2923700f44b741f1801607c2487c245121d22be1c3891a91170bc4445431b915e0c6a4b5c42712d524662ad89188937130c24d49ed8aae0f224bfc39d12fd254627e89509207091448148d78482235a48ac2351229072e01f81ca888b0df4222430385c60c0a027c03b009d0c7e020831e81f700f407d40f9807a03e2467c241119d0c5e175831680cf010c03340638086018a032c04300c90e4e1c083928217011408541df808e077a0eec04703b9078602381e088970e14225431585d60c5218cc2eb063114461c3851086470bb4191493b829a24ea0b2c38502c9028e02280a293c30e141c089e093d7156c19084a893d317ec2f6c5ed00f1272620989c88453075411445c58b8a000a4f3c05303d5279631686a30d5d278e054815093c3118c3f946ad8a1608a231ac2f9064d18c631a86308c571ab431549df8a6212324eec1070505170e00181a10b861a6c30346ab887e1aaa4edc53104a9214e356885293b307fc15b42dd8b1a0ada100c201032d0b6e16e808705b524761e48545095522de4cc869190d61a32307c6910af22472300c69d0c02183c098800103f1196e2af81090505187634c868f0c6a1a8c30e865b06e722dc129411f86e20dcc10b40f1801a0114002804301e2047a4ebc105078d1b463d786d093ab09142c68203056d274e25d856893a30eac1d746058c0a01e24e7c0a9024127361ea83d30fc518162f3869b0c09272e0d984a09393030c4d343cd820611241e3c3c70a760f324e3c5790b3127162ad8321079917b633c85ec857713a410d42b58576150c15a49c387a60f6438849c1833207ba4dfc863133126f6035814e937718d4116861d04a526e605e86f8936f01bc0d88218875714bc1d5848e936b03fc1e4449b836611bc24d48e38506) (ReplayFast.packedGroup 6 0x1a6434788610ce62114128848316312d560cd819d0f9617140578252968b066c2e34b19968a165a584c9ed12421ee2582c32115912c0e43089de93db27b45b28b5516061e3c58287bb0d9e1e9c3d68b090eee08b451a8613106621ac3528b190af2154c5b3c5150b652c662cd840f08022cea584c5570e820a6458449ed96ce27b458c4b09961215ca5a1c69f120927b6581878f0aa61ec43d9874116aa2c143dd82990eee08b41cd8b4313e2094c079861313da21ac5534b698a22019603f806496cf05e45aa4a0389ea280a5b2c16f16a92d061298b410b3128762aa8a1c8f53090412187a896c72c7c22e83bc96c30e6c2ab8ae910e22c7c0b483bd07da112a5afc0e710f12d76339848a815b02b405d85c496b7100443d497b859a039c4bd88789473154c25784a90392142c51c872696b3155c58d4a5b8916296c1934b57899a15ca5aac7030e820a7458485730aaa1eda5a9c53b077d2d461ff8b4f8afa16625a6c5990b2e0d841ff864c969715e43108623108a1ac42cc844f13312d2641c83ae968f13c42494b458a52122a5a1c0a9016a21e439148438ab2210a5a0c0a9167f0fec1de4b3d84b2094405c87ca93bf17a42e785c50f9602ac129498b93be09422b7c2930add0dce05e898b0d521a9443085db06e5262e05e89110b3228d4295898a9673066412c44ed89da2ce259dca0310f62ce62bd8596966f143443d420b836201bc10d821309c2082a59ac4c709612cce11382de96630d241a584770b22152a58dc4d10ae52c0e2ac8b03163615ca592cb250eb92cbe1cd882691cf13c4473890490e716544398458965b0f24142822302d60b7a595c5790bfd2ca62a2853912c12c9e179848a964b06ac0df87a89647091c2ae81d905112c862d6853f09312c7e1e583c502d202740854b1d90d626ba58dc2930e812c1658c8741160a1ecc14e81790e05196e1e383cb132215240b5865a862f293c18b84968cdb101c17a838b0cda0eba58bc581162d2c662ab8b030ae52c5e2c1887a962b11042f882f7064d2c4e06c8262962311d42a54b0f81be0efc0148124961b10841de49278616249a18bc035062d15be2aa84c70add2c2e2c484210b552c2626387b6960f0e6c1dd4b0591862c0e3db84c70e812c062dd887c95ff214c3094afd817a27c257dc29b10f92be621485bb0b552bbe2df888492ef09944bb824304822bba57bc46f095d2bd6079843f0fad2bce2a483bc95e3161c2a54aef86260baa576c6550d492bae268898495d3155c42f4ae785322b6a56fc21d15bd2b960ce825493b3092c4ec4ae3849a04d415c4ae18aa6030c4f84adf8322082256ec5850f752b6e0d7823f0582098256cc615107216e246dc8db04a52b5e2a48ad58856036c1de4ad387760ef4568c03306312b3e3b0836b140d2b3605a8252959708f414682849593157c0828870958f081c0cb4ac5848e09241754ac3846e08e42e24ac181c2260a55fc309093a15141df467b8cf6147a112c83d0d4e165a0eec555095e12a411281dc957b07043384abb8aae132a55cc71d11d619c2555c73501c62aaa55bc72101c61a22524c55914912ad608383a3117d2ace16680d104cd2ac6147823d04c92abe20989a4955b0f4c20485d695571cd4068868495530e641d94aa7887e2662348c6910b692a9607180d10d3908ee11d846d0ca505660ac82aa81ef08d407b82709547193423685c695431aec392887a953f157423b81d909552a7612186929537135c43d4a99830a214a327c3e10fc1105e3278416952f1cc406880e3002d2a5620784f50b292a4e1bc837d08b12a461218688951f0b9c17183ae928b251436548d386f20dfc28f43678fea1f34374887a826f1d041b386fb0e9a1d5c09b88d30e821cf411780bd07b229d2469c4b5096e1d443a9846f11a61cea53ac54f105524262c48a68826f1d3437d81370eae0f642b5869910c229bc39e89090b5e16ac2c3858914d2141439d4909859e1cea09bc74d0df60f642b5869910c21d5c537873d121202a405b871b026e1cea484c3d90ad61a3c41c868d10d61afc3a485610a9e161448485c10b6a113453d49098d1a21ac2a78a7483f3136c0fc464b8b0a2422233ca6308ce13cc32545bd8ac216f2546c4f309d612241a185d3073202b41d94a8b9006005400580130d352a2628589ea8d8b1fbc3624a1b8b12161c386800b14352a1e2c3858914752a163e5864c94371c342c385891435254e0d48953002910662e684189507034407186929503299c11a879094ff099c134823d054529f616782d10e39199617782f10a950e2e1c5840708b117361d8835d076510662e68665083129ee53989fe94f30b9c17183b29483156c2608a4094ef14042d64a758b0a29aa539c39707ca0ec2538c44d0b8129be05e884894db16140af85b494d705742da45b186fe0df42d84a6785ce0ba44294a2b8b0a221e22185b488cf298c24982ff0c950d9e3ab8755110e299c37d8a2b02f205cc3a7871b05a216ac2c3858914d20d9c2334a698e9629a2533ca670df504de168874b02a2055c46b807100de19e4121813704ce004c10885870b59229628584aa910f1d0437d8a67114a221c39e48a58e9a229437d4a69801600540098678914b299c3a186bf0e9222943a381790e9e119421f83d7017a212430d884b0c2621ac315822f0b0a))) (q (ReplayFast.packedGroup 6 0x7fc007800911f20b1c5c78967077610d40a6877b0029259e0ff82c700120c641b6836f042d20fe0ff800f001223e416389d903e2162c56784350152039c1dd82f306da0c3c4b3819903461d5c39e87470ea212e45a3883f04b12f4e182843507752f462d483710b55224e4498266979f1854422891104a52f3605f87ca97970b4c28085890b5923e616381390b1e1f3c47c434b817a2b941a58254956f09a41308241156d2f260de89da978f081c3bd4bc58272054a548c2411521177e09585de8ef716343bd41fd83fa084a5e1c58f02720ae216ec4e105b926d61d189b497830334161899a81f717b42fd80fa8c0b059c1408197043e0b7a2c8c66506a60d442c8417b8c0a05ea4cec24b08ee068c4ce4bbf8736217c58f8169171e001c0854bbd8aa61d12452c1c9114927be09c89ee862f155418b49fb801e27ea09ec00d02792ace23c8ab297470e0c1c384ac94f70df453d42f785c60bda59bc37f166d19b61e8866c92a70b344a9444186fa1102550c54517450d7e171835e841700241054a4b8e562a82084c55f021127ee14889fa9417157c52549f78d7e282a0f8c24b13ed016e02d81f091bf0a4c46f44e5898613925ddc5510ac92b361178acc827b163c09e4b3585262d924b0c55f12c12b1e2aa8b349567092c56345f184862aca020c0410be1243e1d1890e8e5b157c3964aa581ce2a92541c0d91505289e3b38a268c231ffc3084aa38b1a2a8a3d4c23f0f510c8e02483228f7327b43dc49f580d627d25a4c0dd036a0992320cb490c812ee610182bc976f023c0314bb58a7a0a641324bb386120efa032c06503dd2ec627e85a8838b07141334b27964e0eea5d7c4e90b352eb620d842700292eae17e819d091d2b5629d8ad497530e6c4054b7785a613f42d747c382d60fcc225413d827a0934008800706aa1f0c5bb82bc974f14e424c4b1584921a2a57bc0e50d1519ee33d85b693cf06c44f3405b899e016a494c24704921a1a439c4cf12511a9e2618af6891312e41c683dd0af213c42ca88730d4a1a9c22186430cae147c2868b148697066c244431788de12a4521834b09ba0c5a0e9c24503a60b5c1404ba588ee0bc25d1c3bb077a00cc04e82f0974315241e24b9f8ab2228c1cd84cd098e0c8c5748109173b0d241f68ad2973713c43cf84e9149e06cc3ad4b9988ee07442554b9782c60b7a5cac2c7026a05525a6c4ef16990bde17b82fd106d059e142816705012e4e1cf8b910a9209925c8c1a5036a0bba5c7c3bf077a0dac18c4b8d808a011c1424b8b848603441324b8983da009c0f94957848e255a5c3c39f013a0f025c2c4e9092d258e0eb84ab12c60a025c1c1770df12a764c78263034a06d454e48a9848222a25c0c0e316f92dfe2c5823f058a0ae25bec1b5131d2dee1fd85aa96f30ef41dd80d505d52dde10f820896eb010c02381f2910f154c44385e896e70b341344b71855206042e44b6f81b60f0a5b6c24703b20a125b5c123004a049a599c00903bd286612382ec92c70a140b38b328e5b09244b144e588de06e40d382ed095d0afe3968a18814b09142aa846f097e12bc52184a903b2163426e84e50a96293c24b82bf014a00d41774b658aaa0a1e263857284ff0a1c13f46918a9e1a443304b4f873610a45694b298ffe13e427f86108963156c264832109612a8e2c5858f15152a3610f8223032d229e0d688a6874b0e9404f83f893b70b3442844ef8af613bc2cb49cf927e15aa4cac3b3131314bc245448989122a341cb83b291970e3422c463b88d62a8a31bc405169d12061dd83bd05e602a44ed848e86bf265431b8302865320b448240af8f6e1d0424080af099227b43dc83290a9a15443c7832103ae2ca42574329815e018426483290f62030c1af82530c2a1a3c4f68b090f71178e1e9840b13110ca619489ed0f7206643a087b7015e13240b9870300c2232c3c785e30c76273c2b248cb8522232a584c4b70ac92a260e481ee86530ca4544863b93da12dc3dc45e393da1ee42a88b050f1d0d7e116878f0522075c0f94329815e0c9419489ed0f721b3c3d3825104b208c411980bf132a18dc25b8527074e27b43dc85650d1e19cc247848d06be0c0a057c32913da1ee43d584bb015e178c1ea83db0f621ecc544825104b2149c05485650d1e19cc422848f05e618ea544c6150d1e2c222f1c0af13da1ee43d584bb0652178c34c868f10c219cc1288259091e02a406182f30f62178c34788450c7605dc3d9463b87860fec21489110f75178e4f6856b0f71121630585ce88fb145424540af833a066c4f687b90f5612ec36787a70f5a11f405785c502da17a223ecb090d32218436787a704a61f2c23e448182e61c0a23ec6cf0f5a0e260b685ce865327b43dc86cf0f4e14c4291846d071211f43d584bb0aca1a6434b88610c8e094c12880af016a02fc24285c50c76178c02782e585ca0ca223ec7b708fa13243a0447d87121edc291853108d227b43dc84b70aca1a6434a88610cae09442418a890a3d0e264f687b9096e0e243db85230a6227b43dc85650d32218412980b50e061d0423e87ab09920184190833888fb11f43dd89ed0f7214c429185650d32218412980c30f6202a41c687b308ff10a4479447d8a5227b43dc847f0b2e11f42408b6488ff148c29886a90d4a2184433825108fe15925b2c5311612) (q (ReplayFast.packedGroup 6 0x1a344358253030614b4298847d0b650c7e04087fa83c31a64430868d0c3e30320c1c69910c21a3443587c10db60ddc12982590a5a060c11980230b8e29ac2e7419f8e960e0c1c381d70502151c25940818e960e0c1c3855b08de130c25440738ece27843a580810ffe2d2c3cc80730fee13c41c1838715ce1ebc2bf85970d3e187c60d4003800618240cf408196961e6403987f709e212dc2a8882f0a5a15ec2be8b1880e71d9c4a187ff00e61ebc608851b03c101ce040868f108a1d2c4f081b71306241c039408192861ffc040854d070107864a187ff010215342bf882c81031d2c04084cd130a2782040c7ff063e30443d787ff063e1d2c4f081b703c21d9c03984e917bd01ce160874b0dbe022404083450436085450686070be201ca608cb4b0f322eec34788450d1a18ac2a887c10db60ddc2bf823502b220bc608859883c32d2c3cc89e10f821b6c1bb8c150f5e15fc11a8c1d0fee07843ff831f0aa22eec417868d0d1e13d42f9c62b108a0aac0ac859907d22cea18fc383070e12d42f987fa83c31d2c0db84cd053209942a382410486078402d831e983b30543d7857f16961e643a58383070e13c42cb869f0d4a187c4338c170ffe306e3fd8ac7183307244fa4c158af2305258cc4f116961e643e086db06ee12dc60b868d0d1e187c339884504e22c642cd815b06ba21ea60ac9e1182a1fdc5f48766905b165c4168380982b27845a587990e9613c42cb86a510ce305c3ff82991829305e25b8bba982b27843a58adb0ecd304e2a7882e98230aac1f48a0293c327843c04ba38e96075c2638ba293c327843cc8b4b8e962d2c27887f70ff6075c607c4c317452d2e3a58383070e1fec0eb8ba3158e12d45ef87fe93c315e45a58c0f0b320fec4f04c0f8aa61a7c354861f10c230364b88c0d10752d2e2a98b4b0e8a03cc1c18385078d0e063a58565096a12f41c087de981b007c3e086db06ee1d14393809502b6302e0bf85c89813038c0aac06f02a9301e17f848a980b0664601c2f30925300627a84150b35139e1c18385070e139a5e6cbcd04b12fb606c8bec97ff01bc06b815697fb162c2d649d787060e144eb4bfb87f6271a5fcc1ad03822fde1cf82ee9287250c3fd4bf581ba09a25f7cbef07892fce17c84f1075e19742ca4bf185a22c4a5f7c38301120e145f74943897e250a2e9c5d309e60d0a5f7c3c70746042a5f6c23d051a098a104c23f011602241a782b70572082449d818d04cd2fae162826291570e0c1c288aa97d306f44c14be7944212ca5eec40d134928360d8802b043527d611a8a0c92f30e0c1c2855b10bd22ae2af885e907f0184455438187060e0445580610e1a159c1ec883e83c30e0c04583870a8e08f412084a903c1250e1c183870aaa17ca47cc22d141921b62378a38907f1fbc18483348ef70a2c130450f82a6055c09a80e3063d139e2ad8978866310e4212801484eb09d419842b588e60ad2198c7fb06610fbe2dd84310b550cc6048876e856b069c436427588ee26742aa81d1098e2e8c2558b6505261dcc12bc55508ee092c2c5854b0596162c12588af04ad074e0b381d30119095e23b824b0a8216b41f78439002a081c3bd84e70a1e0adc09982e0842713144f541f1853222a2048c1f103fe0b1c1098bdd0122095a136c9211039084e0d48212829b0364134411f84ea149c136411d907219cc4ca41198c3220cc41e86a5128502464ce8091058e003c00488f903fe07c441f899f0e7e26740be87bd045a15e42a989050d3e1aa430f886b10c22ef4535883b04a2025400f89f6812307fc0f882c7042e15740ec8477133e164c0a6800f001223e4048811f17ce00542c684dd0d462a7c2598119066627d208cc24b058e003c00488f903fe07c441f899d03b205344cf859301222f9c08f80150b1a1a8c10b84dd153e046415a811d0e9a02f437d42b583fe092c23b81d9032e06a412bc99d0e7904764ce82c7001e002447c81ff03e220fc048824b08ee07640cb814d133e0fec0cc87510e9a1d1c17c82568233046456784d48233017c4fa4091858e003c00488f903fe092c23b81d9032e06a44ce81f1042e157415a814d107e00440a9815701de046416b82b3011a22bc54f84b3129e0a5408e84d50662024208cc55d03b22c8c08c828097cf047c21d4be58d4a14c433a848c963b2c743094be38a62148c1374be18c262f5630f886b177a26842da432f865e12ca567c559052a253a4cfc2c7001e002447c81ff03e2267c10b89670ead05360f88bdd133a05320f8c00f001223e4163807117aa07c24cec1d113390536163800f001223e40ff883f159e05343aa8be10ead24fe5dd822d127d2f863a887bd096e2f7e194892097bb003c00488f9058e2f7c0f8807117b92f7e5ea82c717bb267c3a94bdb903213c441048778b1621da41fc1ab107e08625ecc5bf0ad925560d5850312a905361cd814c97af12e43a8483f89f620fa5eac1ff001e002447c82c7049601c4035801508f21dec2c681630d460b8454682270422139a567c00f001223e4163858b086e16b44b3c50509fa0052427c1a913b520fe2818014829b003c00488f9049605345e9801508f216342ab854a829b07fc007800911f20b1c125883f029a06ac2398a8d12ce0c3c00a84fb0ef608640b1884e92cf11cc0d583bb093e10d427d8014829b) (ReplayFast.packedGroup 6 0xf5c05e85250a42149c3d787b914de184c30d89a90c56212c1fd82ab12b2020409582f31032130c46c8b29088e0e842c483f88f5f153c02a87550aa61e8c23e854d103a1e6413b87e907ae149429382450b1628d430d884b12b202041798819098611bc46c854b07422ca213bc1d709922ad4190892f095e11d423b861104ee1a2a2cfc5c116f511f62a780550eaa154c3d1880b17521e6421486490b3e11fc2a6859308fa20740eb85210a4e1ebc3dc88490c2605cc31587370552034c0fb87710d16091c23b89008f5f10a41dd83250a9a09142c5854b08de2d3c1b685ad05921dc23ccc54f00aa1b7e0bc88128db70b2c43b4649877600cc1de459f815202d447a87368a1f1084219861089d70eec1de88cd15a11226275887a84f713940f640558aa6149c02a827b0f421cfc3cd84c70912230c3d28a3510661a945cd89048913154c324827b80aa153413d875310121ebc1498489069a207c2788527120a213451a448984f605e4408427b8a9a05d41c78055166a1d3413d8055166a1d3405e854d02ea0e3c3a387fb0eae1f7c3a8844988de112213dc74707ae149429385bb110a1d4436f808082eb2cd453240558aa61484293827b07f601540ba842908561e94244872082eb1b6c02ac27b0736153402a832502ea1d4c191829315d221f41f6845d021105d613d83fb0a42149c59a8175085210ac3ab871b091302d44d34175966a153402a827b0a1e0fec3a487430d7e1d3c2448757086e05d438d450f87361f7c2b688df0b7e1d44210859f0b4611bc0848a4f11b2152c024850e84f7154c293854d11e602a413d87a10e7e131c2b686db0b761e945cd87ee8db7154c324c1790f3909ee47980a90a4e1534324827b0ea61ebc149887d0b761fdc40f427b8c921534086855311e61e6419280a904f611ec36d87fb8a4e1ffc26387fa8db70e6c1dd85bb0db51ffe293854d0ada237c2dd87fb8eae1fde27887ef84a62134482427b8c9223cc1cd83bb006602a4293854d0fbe228c2b688df0b761d443ab846f04f6094c41986a5120a13a4527873b03560bb406987c182e61c6a324c54d021a154c4798799064a19243a98323052621c40228b9e8c93154c479839b077600cc2a6810d0f320c943f7847b06320d240848049158a0c7425c82f30152148c3e084c709461d3c2a583dd071a0c9c52d86490f7a21843ab858b10921d023f9c2c917f91fbe3e087df898e12fc3a847c191be29923ccc39b00aa1e843ca8321163d01563e086070f32228c2b688df00aa1d1a3e0c7530fce0a4c58d47998c0e228c46f87990e8d1ebe3a9881705262d5a303c4c7098a1d1a23ec821074e2ea43d1881d0fd211f421486070775185e30b82508f330224190827a8f03161c2c4861084f721c413d84ae8ecf111c20f874b874227ba386c603085a107430884e38b0e2ec2224c5250a4e02f451a83d70c3620cc42586a5076624141798b84871f131446084c50ae6015655a838f098a01521c7c073064224bc26284ad129212bc271804508ee0bc40058277860e0e3c19a405580e60c845058ab5008e076413b81db04f619944e2844908be023402a8338814b0c8450b894b04f20292104c0a9017a082236fc66310c228d218bc4bf062d1b6e5a7896b1199181e23f8033156a0c84182868b125e1844123847715e1143e01a8ac488fb20743d18ba910161fa445f83210112011442f810907ea0fb41c3c54b07760ef40198ac4870b20743f4894b10310e0e18483c28703202c39b843710410d3e4068739086a108c5454345886e108421982be841323cc406419f848a0a12044c4770a8a0c8445f885f021201141f68aa081030be44ac407380e602043ff85530ff62e8c3cc40818a9e01ce03987ff011212dc3fd80810fed022603987ff033e1fbc04482090e1a0f642b1420980e61ffc0cf87ef011208243ef83d50ac5082603987ff01121d2c41f84cf0fee305c4eb8798833f25e43fd4183897a2532045c4c70aaa0a742b940738e96155c039829d0ae6131c3fd407380e6200c04585bb0fe605e4386408b8aae1d2c1c1838510fa0a4c5f740898e960e0c1c3868d0c3e060c3ff819f0f5e1fec5d18ac703921e6403983451546200c3a5808b01120b8447c878105322b9c1628607041216b21a6c5bb0ae1067e0c187ff0d1a187c3a58383070e1fec5d18ac718321e620c1c1830f020e040cf8799069a1ebc346861f08f90d360cf807310061d2c1a6808b01120d14551823f058a16b41a781af13060b8415b82b913b2083c04f850f027d0d3e0398803058a08fc1a2834f0a0e01cc1a28aa3011602241a782e1056e2b7c3fd8c0f0e95181e0398803058a08fc3a5834f068a2b6c303419f80e6200c3a5834f068a0a2c11e88c9033e1ebc55182c50b5a181e13081b70a0d067e3a5828b054e067a273c2d117d90e061c08766833f022c04482df0ff615740cf438183061e04346861f07060e1c1c08547045614f411e879904de072425987fa8703060c3c0874b00e6200c1c087af0d1a187c464828b0f3211f611a827104de03cc0e484e70ff50e063b3807310060b141a28aa3047e1d2c045808915b606bc1458983127623c20f0c5c10b51060e0c181e111561e621bbc0c310910c7e2af824512b5060e3f781e10f320c7c3fb8183017a275c3864183896e1a64347867310c2)))) (q (q (ReplayFast.packedGroup 6 0x2ace34c88610e3e1c8c39286bb0e56287e4248ab3123d23c62e088f08fdf0b043b942b987a61982028c051136501b63e182b880cf0fec4794051859609142c5890d0b26157c0828a1f00ce1fbc61b8049011a048402882ed164620b403642838abe04141cd8087165a0a0a0c9c58b048a157c082839b033e2e34332819310d12cce16282608cab10dc1698a070b5901ce1a2872e80cf157c033865500e5167e165858b0b3e16d4227861c80e70b2c0394a198d1a21ac22885b48cab0b6416b805f024118be32a862e810f152450c896080cf04142af832312c21fbc1e38549010e01f43e1812105122ccc0334c358b0a16ca611c1a5036a005a607c1a5036a1a72559c01f045e1614346862b18460aaa35ec2ef0d79167e295859f076126f63c485e30e6926be2c58c0e80e7162c122807283bf1cbc5ee880c80e701cc0ef42798b160b2c47e42078a6e23f2039c2cb0b160adc103807311f9017e021805e8387003409a89bd0119063e2c289ae80db0b2c2c5890d001e157c13c82d7011a063c5598c3500e604e40368156831f0b2c2c581c3031e152c1d08c5702ae297c036c06d0029315e165858b188201ca10ec42502a1077e14482b7043a077a627c55d03ae313a62ac1bb002d311e0bb8c470e5d314e0bb868098a315fc5564c4f820a2b2a0a2c22f0b0a21240a282aa989b035c34341f38522075c03084c903e5312e1648a7697fb14145fe4c498bc6311e61f8738979b2f341284c4582ee1c6a5b6c55d16d9310e2e085ae93a30be4339883913a2257a620c4f903c130fe2bc8aac8567033406e868a83b704cc2ae8245171a1a8c04682b303b60a0261ec0cb01ae1a6a61dc0cb01ae1a7261cc157006e10e418a4c378aba076c16b8288986b01cc0a84c338b822262618c4fd03c130be0d281b50d1530b613281b5171d30ae1478980943f09241d18107143e029a614c28b03ae08f423b81a50c0910ee454826308760982588c5871621252623b8948984f039c47a4b1981aa03a43324b0f826a029a2a3c10515922c3c176405b8a8e075c02d8b18984b0a1c1284c23812e0a1a60ac00b002a3052610c4fb093d01562a78054887700c4345436b86d610ea60fc313037e127a60ec3070c2123460d988d09837140c27d8610982b004c3494c11824604a4081805d0119303e16485a897df035c065868a975b0a445d64b71884e1842567c49f0a0613ec308841b125925260ec84ae8cef19dc4a4438f8fa60c3a143c17116e1017e02f808c80ab0e3c02a85530f4501566068055159e15345f7829d050d30362a987a097df154c39f4acf8aa61c021c7c0550a9a0e3c5678717052220740eb8105175b0a145b5899080b7130c02d4acf975a049e59a810505262d6446f832312c2152456781e7024d19de17c867697db041432d8bd38ae62efe26384d106452eb602a82930e2a131c2a68572871f0e3c3aa4abb8c56245a269cb070b0e1624187438f8ea62eb42698abb177e2ec42a6838f142e148c3ab874d0e8e1d443de82f9097219dc4a44bb1820a2ec44514abb89a616ec5d6887c89a72eb402a854d15762f4c38a81050ae6196c26983338666049a5e9cbad0a9a2efc252c1050ae6196c2528acf16d628625dfc0550df52ec61cd8ac9161e129450c8ace95772eb402a8a170a9a1c540828abb0646196a43bc39b10ed2eb602a82950df527764c889dd0d15193e1ec864e907f106c41f4a2189920c8451084ae95ef034c57b4a53884a10e45294ba3884a10e43084b9f8a0a18425c2c4e9093206cc3b84b7b898611bc4928b190a952d2e2198ac6963712f425b87e49633075c50c86a6962b0e9c1a2834e95e3066448f489d85960ae2044c08911392b7e1cd8bd29433092450c483f884e20fc005801305da217a568c30f160d0e1e214839b070d2b1e009800b002a005a187c313061e2a2e1ab8a5b802600541754a29802600540058684941711cc2a549fb861e140c25049e18152045a4ebc30b05d5046608c8250935310a459749a7813a03aa4cfc30b078526461238b1492f313a40cc849e92cf0c2c07283c292b70b4c53b4953808a01241e541e583ca0ce24a4c5210bfd09fe022804704fd250e40284310e5d24ee2d584fd084a1b12483c4fd14d1238e17988e2920311bc0d9849c81030f5c04048f185a62262471c3fb078522ae1cd8bbf0795125624a85a690f71514274849890ef0b4c21b85ad0c920eec2828318866310ac597407380e60cc212bc07304ad074e03981d2812301cc048484180e6259a41fc073175920b6039899e8cb701cc32d480380e6254a005c0730015004e03980128fff01cc51447fb80e627ea00ac07300291fde03988e28fdf01cc4c846a380e61a8a046c07301191e6642082508a4f11bc24c431186220f0a23ec437068a080c38e444993ce1a2a13bc0250785015602a854f0a9a1d5440e85530f461e6413b87e908fa208429285270fde0f5c51a861b1096020440c84c308911fbe2a7805508fa20843cc86f10faa1ff4290852710162ea43fb82530c2620cc3f7862b0d4a1ee40b789c7120a0d8415482ab09b20fa443d47f7815202d443c87368fdf154c2a787a3048a208440e854d10661a944e3890507f60eec5ed87af88de0c3c2a5858d0b1e184213dc4c304f511f623e80550a9e15343aa881d0aa61e8c3cc82770fd2) (q (ReplayFast.packedGroup 6 0x43400e8757004e15c439e4027881215e439f85990d3e1a9430f886b0bb62ef44cc817108a228f200ec71b00a201b400e843f0aae26d4034873d05a2009a034c43f0aae26d4228844f08a6046c3a6875300d2188431286151072191439d8257063a0a1c25c8634850f1d443ef846f134614044f68af10931095e19285570e9a0c5c1e28751072a20a2034c73f045a155c35f87430e922ef447c80f303920f1c1e4831d0a8a0e540ee875100d2095c35a86af13da218431888390b0a247c4e883af00460a1a0eec4b905f21904193411b8e8e1d4c3038a41143a0c8408d89c4831f2cdc58b85b280d3155c39f87510fbe095c255818f13d90076036871b003a1cf406c829b05a209a44758263048219e40dd873a803b01b438d80510e7e1d3435f87430e921d4c0b881dd07a2115422b87471482283c3a886210c4619cc35885b5091214a427982ff06c6179c24885e5003a01a20eec7530d7e1d0c0ee8ba10c4e188c33786b1071612262db85b50b062cda0eec6bf0e861d241c6866d0d6a1acc337838b11961cec1fd83fd091218a40ee81c911f1122659b84b9091219ea0eec2d30aaa1d443ef846f0a02297c5e584ab092e29a4288836f03b919b62da852b0cda2c5a5d0c7470ea6283e5de8a0f11f10e661cc80f8947b1afc3a485cf0bf203e44e8c0b31479218e0b1813e8ae30a6c29e42218b0a27d443185b4842f085c2b8402781b20a6c1108269025209045d0802705d9088606c829b04c5085e14d878883bb088410b411b878a046c2a2831b001207724d1c0910c960bb212bc4bf08de155c2c582cb0e4e268c0e484ab04ae22bc1768497006a293a4c6c2d105a61d620a7c58b0596032c1268135057a080c0a7815100e2109400948dd849a04d45dc80128c97162c1658a77084a10e403781bf12a2002a29ec557130111661cc898c80db05dc036407d847e14044b2807d06b7033406e867880fb06a446e406d80da1c6a03ac07d00e901b64e88c7d0e9a1d54632875507a6159c346861f0d1e319c3a1874901b20d6c3a8806d087e14f413381990ea62f9c22c406d87a6159c346886b0c3e1a3c3a187490b6a22e42bb858504e21d04079823f04ce06643a9806d08b31d1c25d8be286b71d541e985670d2e19bc34788390d1a21ac315861f18ce1afc3a1874901b20d6c21f845917da099c29ec53d1345116606c8243074603fc63d80a70e8204ac325435b8b6a15dc29585810b0623f41fd8459075e0d6c1a1cc7906852f9e435861f17cd268e1158549134609c256ec99915ba1a425f3c321138a047e079811e93a327443a68c650ea9274663e87490e861afc3a687550e7a0ae4346868f143e187c3a08bbd0596162c0798c4113a21d1c036875293a31d4463d875507a61cec04889d101ae19e208fc55b023e09c40e4852d117216cc21f850b17cd01b64e288bf02ca1524036415581ae055263ec0510e7d2e8629e8ba098f7032c2fa4b4b88422d2a0a5c14b075d31e60b885d498ef00f401f811e98eb04cc0a84c738a8623f2638c57711f931be18783c098db162c47e402f805e0c624e8c0910eaa12ec2c582cb0bea19e403788fd07f610e421289d114d206644a845f5849a17d2587c23f17d517d607f8b0e818f172c2fa80c6843b04e410e4c6b847e21a2634c501135d319e1688c65987e1d5a5f1c2f90ce6124c4e8848f06c20ff4235846d17c6193430581ca86eb055c2d6837500e930e612082430a9214f43d482ed0b0a0f3c21f869087e301bc61c436b80de055c0a7803707e20daa630c76d05f21d8a62dc5850d21315e3d1879b187e1e92620c8fd087210946208a6897db07040d68678961f0e8c5874b23971e00d41df49bd803e05fc0644547847a0a4432d89bd12ad01462a38c5700a1196e03080570086038413281a5036e2fdc5c740518abe0144148865b00c2316a4abc0e1024a09945a48045034a2e4417583be8cb7157c02882910a8e26f414881051366196c4598b22855f073c4ab84730c0a0abc0cb49bd819a03f4092454780a2151c148855917d9151e02889bd0a8d31761918ac88a8f151c4084c4989e220ba559c0db0522048a0efcc4903bd151e0288547137b075c2ae8291020a196c39688b316d60bb22a3c55f00a20a44630810518ba01844598547137a207244bcab30cc1151e082839b112e151a630c051052231740308c61052204144d9865b1166035c1764c63808a011c041808504fe067c16f4c6181fa032c0924c5f943e0ae262ec0510522316e191865a8f3314b429487988b230b040dd81a9171e0e7c2c84c59873a2b4a252c2c90eb10cce06d865480a3014414a83330ab21292199c559052a15cc0828c5906660c8a62cc559052a196e082865a80a301443a74c57851a157408289b30cb62db461bc0cd16470374176459f851a04144d98b6d056501463aa80510ea6167c14680cd01ba2c8a2cfc0510b3e1d5c61f8c368b3f01442cf8c378e9a036c6224b2d873621a22cfc73d0d7e1d0c3a4805101520f4c15c85e30d1a1a3c50f871b10d620e42cf874096471574082865b16da0bb2582c1770e3d26f64de8808956705dc55940678d321592028c051051a26ca028c75300a20ae42b3874d07b62c143a340518e7a1afc3a187490d1e211450f874100a21d5c61f89c700ce1d32028c0511889287e34c8861143d) (ReplayFast.packedGroup 6 0x155c14e8573177e055408180451432164c41689b505de0d4452841558b160f2c1e3854902ca1f0c44e40c78972122a01bc01d018e102c00e80c7101605f41ed87e100c226043f687c50dc204343c181770e5e00dc1658154806f031c4058783003a05f41ed87e100c226043f687c50dc20434397803702ab1ec418a8a1f0c262eec48f84b5033211445448220806f031c405817d07b61f8400e8c7b0ed201842c9882d0d3a30ec0d8806f006e254418386c5027210940aa417d818e2604405801d02fa102e5f682d1075305dc397417d8fda1f1437085930f06159c3468a1f0c3e1ec45de817701e61cbc63d8769105a1a7461d80570241031e4c080c7003a05f41678771003a05f4167824f0bed05f614b810d174a0f4c330868d0d1e187c41c817d04e208e4079840b052e226c4548ba70d0206d45f1423987a61984346886b0c3e31dc3478839110d05f61158b131771031e4c0810d018e05f43c586c707a61984346868f02e205dc30f886b10721c7c16587770b0a08d4348844f046d05f60638981021a05f41e98177075105f60be82d30592225c103c1770e6d05f60be877107fa101c20586610d1a05c4227861f10d61a4463b8ab70b0a160458b8a4b05961e9a0becbf10ee1031e4c0810d02fa1e2c1e986610d1a21ac31780c707f6102c103871f17961e1c11c844f117108e61e986610d1a21ac30f87790d8e09c40798a3f0b0211ac348891310a5031e3c583d30cc21a3c41c868d10d6187c3bc86c70c761e1c443823902ee031a443c171046d18ee5e58b04846f27a413840c78a6608dc1d883af0602031a317c78b0bef0f4c5d0417d981e26040bb817d07531dc41e887e90e6e1bc43ea87fd045a007408688f115ea20643dc83150c2625c441d8bf502e2066c05985c8862b1614116861f0c5621ac5de82ab145616d404d83eb0bed05f6607898102ee1cdc37887d50ffa08b400e877111e220640be83fb080e0ff4443861317ea0c543dc8849075202cc2c2863b0c5e0fc218ac8f10b262bd4416814f0d16015c0d880d700de00dc5fe8314910f081c00e88f110321bc43ea87fd045a187c3158bbd10b6221c470863b18e22152470c0c5060223845fa488791e2206404d888715ea23ec3dc488781661fa417c8aa90cc621844248c6d0f71216e1ca852b17a92156116885517a905f640c877102ee1cdc37887d50ffa08b442d8c1d0c2619644e88171110e18840be862d15ea0fc43dc4887947a2ef21f8c585184905f631186b113a208b440c885b0ee205dc39b86f30de21f543fe87e905f2257c1d780a9072a14ac2da843f0fae03fc1f8868b02fa171444343f180ae06c41f84a3d8de21ff40868a3c983b187c5de810d1872307242dc0c506022fd442d83b6987308b422c4c1d82b61bc43fe8a3c88b302cc22c4a3f956e31e451f4c0f87a62604330868d021a2fc41fd820711fa15042bb8bd497eb03145724bf187a61984346886b156e187c5de8c770d1e20e44e8815b14792fb614b88a911361a746078bf497d7164c416814f0d0d2f2e1698501188610e45438c32974b22a4159826904c6090c6174ba1803a04345d28b05179603cc5d0829711522f8c0da8c3904c603346294be384c209a406e8c3897970ae434788390d1a187c48a827117720b140bb872297730a5c1158b490a6622a413180a9019a0ec42058680974b2e940798759174f0b4406c8297162609a40da8c38974b0ae4346861f04e208ac3ac829717e12c4e14b8b1297430b140bb87231742113c62d4ba185721a34435861f18ee1a3c41c815b13d32adc5d083b113d20e625d0cab7012a28f2554c0b31551172e2e585fb02b603e257ac2d300c2164c416814f0d1606c403789511746055409c80d7183a00da478c50105a6310c5d1858711e12ade1bf837d0b6d2a460d881ee94a705c451ec9e901f1270634686990c3e218447c89710392270210ec2cb0439286614e8557074603fc2b98bbf07952606028801d13020a742ab8573098e1e824dac29d00ae035c09449a383662e9a4c0c0510f3600744c08775052e05dc414498180a21e8c3cb87910d96164c00e85e305721c843ad8a1f05a61e3c416814f0d1206c406b806f12a2294c0ab491d8eea0a5c46481af059e2fd454848cb852e0b1411f88a917d62d24066868890531c8441482d111d6218e0d281b50d1120a639082d111d62ada3efc64510211ace2fc80f88ae31cc454b88eb18aa09a200ec01d0e9d0d8e23c849080db2bd42da401d988a01b41b1801d01b61d5c2bc80510e7e0e6c2ab88f307f615c439e8bd50cf71a7c2cc466d82ee1c82322c555130119063ec857914cd11f6164858b0a920e741cf863508fa080c2d68505057d18d615b88630579189e5138a5f0ed918961b685068bcb090417544f388ee1246125886886c70d8c00e8051073601b439f87550eae1cf407083bd07f6271c4d2869f07b6187c4358747023e1d4a22bc61f10d609c457a8998823f22fc190811e88a706ec1a9438b80fe0b821b1c051003a0e6c036873f0eaa1d5c2bc82870ace15943a983db096a156c3a38953064222fc02c8a3901fe2e92143c57914322694227869084af0f6c3a3411b877a0efc1fd8309134a0f6c3ca406d803a23dc62240698b8226ba013c6210d5e1d1439385b301e60724285891c803b05dc028874d00da))) (q (q (ReplayFast.packedGroup 6 0x23921e8c0d902510eb64e683ad10d6266421f8be710210eb6309869f10760eb44e3434f902a15e437287f1021a159c557831b8d1a081e435812d94d605ea05fc037003a02fc3c28237025902fe096801d040e02fa0f0c16d024902fe02880370f3a04b400e8813017e01841e889c103c22eea10bc1a303df07440f741e187e212d40308309102224c446c81b9034e13e400b8b4b019e2e1c09040bf806e204c028879d0fc602fc47b812c817f1cc425e822d177624fc34686990c3e21843a288f904a602540bf816d017e2812096c037003a04b414e8b65102104b601b880500a2007440981e10f0a0a5c09683d100c20d3c10b831b025a0dae1908810842f018414b81b703e908566118268825b08543d989cd0259085614b821683c300dc402881300a21e7400e822d042a0f440f0873101862b8412980f30c26187c47c81c906d5078601b881300a21e7400e821500c20f444e081e107e3305c40743d1899220420f0c4cf0ed60b4c46885010a7e07821b5c9191021085602880370f3a08b440286e50fe204344e685670d1a187c10a434f836a015c0fa42879136005a10bc2c5047e22a444d8b49002d04b63ce85670d1a21ac315861f0dca1fc40868585046a24540798a6d174e1cc41558389025a1aca10ac7451056056c061817a83bf0e74586417d89fa0b2408dc203042900de01b801d046e046a0aac1b712ed046e08d801d02fa0a7429e411b82fa046c3c681550f15046e01b839b00a205f400e811b045a077c41086f302ee1cdc10b861f08ae2ef403080f311dd085e2bc822d0c261a7c5a041df87360a1c0bb83a7021a085c1b588010dea1f6408683a703be036c1cd8adf077a249c1df834f0612206c1e887bb143e305a1e8c5f515461a6c12584790a96156c40f428782ee0e9c08681df01b6085c1ed87eb08a22cfc4e34217845a159c415868d0d320a1c30f864110c21bd447c82171779046e3d287a302360dae2288455138d046e2bc839b17ba1c8406d811b12721e7a0bec17d006e007411bc0e1073608dc1df4307852e196c4ab42b984ca06dc6164237852e038409481230086015c32d80ff0bc905f60be8b0511ee00da0bec037003a05f4103c29d02cb05941cd855716b22ba44388b5702d2112c1a4842115a505f601b88f7040e00dc47b817d074e04340bb81df845a1aec392845b12821a3434c861f10c223e45de81df107501a627e8068842f25c40efc095137905f6028803711ee19b2092c5e90b9e2d545e64037824a00dc00e817d10160a74322880882fb20340aac579050e198422884550b31049600e817d006e102c0be8037024a05520c2c5bf1105055600e829d0aae15cc26385bf042d049601b812502fa077c1168051021a06140aa85790812271c22c869f0c3e21ac5de89450b62294a0aac01d053a155c0ef817700a21ce43b982c702aa15ca0efc0510f4a1e541e8836a82fb049401b805102fa077c1e9878b0ee20b3410341df82fa04340ef823718ad077e41087a50f1a0ae4346817710d61ce416187bb15ba08d4227823882fb04340ef83d302f9077e0ef8c3f02fb1e8c1f8820702ee05f20efc8210f4a178c0ef83f102fb0b1c1834125824a00dc0be818587a200740c28409138e114634f886b08a226620c2c40b0fd505f60c2801d006e04940be846b046f0434010c409138e05c435285db151e1a7c4358ab70c3e31dc11b85e90a662b0c4ba8021075d061601b812508d6043411681770aea15e420489c708b2155c30b869f0d4a187c320885b10aa176c63b8bbd12ea061406285ca8aeb00dc092801d08d6102c14e855716ae206c39c88010dea1f64116810d0fd60be43b9857513da0c54309865912e22fd40b88aa9033617222bacc7b105a30f434d80570bed11ae028801d08d60f44205879488d7014400e87a506d6102e2df857486d7014400e8409138e1a7c35285db10d60a742ab8b570f3e1e5417c83af072a2a9c2ab829d17a60f120bec29d0f1a07c40be889b0d35049601b801d00a20492110c9d9057a2a340b182e0824b05dc62b810d024a0f4c1e888210e6e1fa420480610ee2053411683070c2e08840cc836a824b315c086812510421cdc20483f1029a08b418386170442066402b836b81ae0daa092cc57021a0ae4346868f0c3e21ac41c8c7707e2188c2058297035e11ac1348061015204944ba84090a66221a311c10d188e0c1c110805701ae17de0d8836a824b1ce406c8269024a06940da80ff0d35053644887370f1606bc0a6446b881606bc13480a9019a036406e86810e721cdc394845b114e10243478a590e65102e3c68c3f0f150c1e1838579081230fc2cc87b9062a1a7a1f8c773187e1dc2183c8210fb21bd44008c5f0f75088663d80910d3630fc34541e796ca20220b2cbbf1145040e430863107e100de0bb801d006e0a744c0810316ca01440b2873505a21e220b2c29d0aae15cc0aa82cb0e690556116829d021a0552081c037003a0a7408181f1113605f40b28c5282fb03745be4165853a226c0f880d91702263c0d78670820705dc00e8037053a2d943c48981045a00dc00e829d00a204342ab85730206055616d89ed0b0a0c543098849015204a4091804303ce03cc60887450c42188c31686b1055216cc0fb86ac8207007401b829d0aae15cc2638735053a155c2b984c70ede) (ReplayFast.packedGroup 6 0x21143e486e50fe215e40b789a50b2e100450141f1874e031401087850e9e1dac00e8711053207c40b9857085eb0b3452b42398c3e21ac4fa88a50b6504c626d83eb0261008600e83a7018a19140bc83ab05ea00840cc83a7018a007438c8717075e08e42b7826707f631ca11cc01d07561c5c17a871913861bec0bb86f90ace1a3443580a9076e0a2c380823907f609e43818585089e16d211cc5670d1e20e41d8853304710eae17a801d02f21c6437d83ab1705110609c8a68881308fc59942f5874e031400e864502f2102400e844105ea0074311c2990df511560488a8313050bd60bc82f488a31dc422a873685eb0bd4204801d08831c5c4e189a485eb164c29e4021874e0314220866d00420bd414c86ac85eb0e9c17a853d088103ee01e80fa804310242bc83a7088200740bc866f0b32114401086228d5b0bd43ab466f803a1bea336c01d0c8b05e437f45cd8746041c1e44455812228da220c01d05ea1152203c2c304d10bd617a8173062a101c220873105a217340f88299170228c22e6c4070e9d110e21c8442862b101c22082f5062a0b4452a431585ea05cc18a4425884a114e53d85b4884b14ac2e68b16883310644b94315880e204c17a801d1386198434788390d1a21ac30f86e508821dac18a879d04461ecc2c280f7122a16d40878a7a844708fc1114315880e11043b5862f0e9d088e39886e70b16024447e85e3152e10941338ac711ba114a053c23d04ca06d40d28c2f13ba041c1d1872d014e088c5cb40d18c8a1cec39f871b119e034418a46458c8a20a232dc1f70559192e38d873b0122034606880e381c619e2322c645053207c4523862f00622ae2322c1f10532263c13181b5035e090c338463b956e063a31cc23d0516098a317c23d05162322301c1730e6d138e30184e3174518b628c85b28aeb2cd43c44441818a1e14203c17905e90ff6212874a876f0b444548a82875f0b445c143ab85a20edc1d542f5818a0bd400e87110dfe0ebc37d8b83076f0b440f88a82875f031417a801d0dfe1bec2ba83ab85322a7218ac23d051e098a17ac01d0e221bfc35b87050b821c5c47f89c30d1a21ac2ba82f507f6101c1fe85ab0aee0c5217ac71711fe1a3c41c868d10d61bfc35b87050aea0eac53083b1076e14ac2d983150a161c5417f82f50e261c2423786fb099227aa1d5c71711fe05c4347867310721a3443586b70e0a02a43168713096e0eac53183af05fe1104244462d8e2e1bfc37d81b70add15d616786fc8adf1bec37f826904ce0a2c11582390e01016e237805b12c5110e27f85ac862b16cc18a85b4818b03142ba43d18c2a2f3c12984011509031606283d1003a110c0bc801d088602f42df88150af21d3c2b7879d1076184c419886b0d4a18762d98515120915be2b7881088871c2c38286b70e221c642bc8409138e1a7c354861f10d621842da84430e2a1bec59a8701107600dc4b845c9966a2022062c0c50aeb201400e85c886072cd43cd420f8c720c0a062c01d018a1c44107876b05a6295a107c01d018a1c4437287f114ae083c3d98a6f0b0a08bc309816f0c5621ac15585b507d627fa107c1430ed61cc42c585e30dce15d4212813908b2083c2d645758e9e162c04886e7158e23742ba81b106a515d62c580910dce2b1c46e895100de0d4a08dc4fd0235083e037820f0e0d11662128bc4818b05e4062431588862cda081c29316b1031630e801d018a0b4c5c140c58c3a0f4400e84590e0605dc37c81430aea066437d862d0e26066c0628849062a184a062c6b70e0a1c2c06280b30b8e040c35a8a2b0b9d040e11781028c5b14042668499164211c421c8425182915d648f8613062a1bea22cc01d1706007430e86fb08b215d2311c5f70e01187600e86fc8bef2cd438a43158e2a0c5459a87008beb2cd437d45e588e212622f1c4390b9714142d645758b16164c41685ad0a0a13f460a813902a601bc10786e30d2511ae2c58593105a29dc3258439084a237434943d1803a0f44387840b82f220121e8c3d1003a115438887f10f921b944098815017a270c415857906e6159c2998401081e1a3434c868f10d6218441c884504b2256448280230f96102c326445582f21c5c61f871887e315740eb816087a30f4400e86df0e2d0f4600e83d10e22201405e89c30ace1a644308a6f0f6618742ba8a5687a300741e885670d1e20e41f8845508d6172400e85e302f21be42b3801d0e16287c3818575859615d2235c01d07a2159c23585c90bc626e430e446b803a11ac2e4c1790e1d11ae00e83d10ace187405e83f10d1e20e422a86970cde2a4c37d8a1f0e060b2c2c5846b0df915d61fd8c6c88d7116447e41c38386055c037869288b3164c416858b0872109446e8c150d2613f410189b688ab0b9c17187c512b21c12205c4d70b650fc60bc86b687a30f7c4e1870e875b03645b940958a82163c2c68c6e806f007c3a28095006d02fe18480bf12610d3e184897d017f2fe41df405181be222a01bcc0b0e4d007600e8037069e014411b878480a30d3c01b80bf102a01443ce801d075a20441e8868d0d3e2eec28d890487a308b4373861f0e8a03cc1cd88bf08ad0d3e00e803700a21e7405f834f075b204c14e87de869f2054402834f139a01841d68785052e0f443988413138e1a940948867019a03745dd8017096a)) (q (ReplayFast.packedGroup 6 0x1f343fa8787023a02f440b8b350f3e079641d88330d4a1b8a08ec0a50e260a743364113814a00842b781130dea1f64400878d103e15542638b350f4a0474294852b0b02160c1a587eb12d228740f2845f0c8616da22fc43f138a03cc57e41e58a160c8451184b108be07921a5c22d017a0f5c17c84b90102238432c86630cbe187c430883d04e2095424580f50336174a08ec0a5098e155408e87eb0696190e35a8629141d0d2e2d98a250b6904761168555017a20043ec86f507ae0be425c86430b6a10fc08e80270c2a20e41a5411d8aaa0474013464385f20f5c05e86b50d5e218441c867301022654299834a822715bc05287df0526044a303c16f0bd1044e2788579120a1a7c35486a510d6218432186750b6216cc4cc85170a3210fc0b787e10226181c41480bd038e20ec0ce819b0d96277a414c77517ce1df23efc56f09e215e405289050d3e1aa4352886b10c2190c2d885b31332145c28c815d0226181c50e8b350efa1e541168a348c0f1bb43e88789038e06740cd89de8adf0294010844d0ade0a7414987190d6e1c2c37f87010af213c4116890513921f0a2b7c0a50ade1f7a2f7c86103c115be0528b650af213c4482869f10d616c435285db014a008422686ed0f121f0c20989c9018614cc11683b50f420be408187e68007000c05282990bde19b405282990fbe27b42c280a5053205cc2ff869f0d4a187c43586430b66142c28b85190ade06bc089860709a228740f68103039227d43d04607835e0a643f387290aaa131c5cc82cd17162e04334411387ae0be43038113065917be573876d15ce0a642f78a1d0edd17be14c85ef0fbf2d9440f45ef847e2b9c14c85790ec608961eb8224800702942f789ed014a0a64001866d96ca205a001c585014a0a641278021089a23a45b287e7103e1fe437687d109e2241400187c28bdf2b9c14c856f96ca1dba112c66d03320892052c021014a15bc2dd88850ea515be01080a50ade04342dd8593074e1f7c0b981378e3610c409b456f804202942dd86fb10861cfc3a887490e861afc41489ed10561cf43a989690e8e0be439d85ef0e3610c41698b770b5615bc48445ef846a1614061816d1092184c30c862b10d60aac2d9812f028e05240c785150a3217ba415c021014a16ec57d48298b761f7e39d87078b160b244d7856f09fa16ac20e8a68838b15cc20440078a0e138411f82bd0c6a001c008809f0389192e27f8a268adf10b428285ae883f107460a440f85a616ba180c71b0e760b34180864b01ee107c5ca80710d650296052875683b705bc2e740e3858e076a052c5790ea615bc08686bf0e861d24071873d017a20a425f846f142e1c1c14f840f0802029427689050c9a13a452781990fbe2cf2052c6a9014a218453789ec90531d243a186bf0f7a1d4448286a910c228d40e3816f046206744ef40a588de12fc35486a510c2176c0e38199093a0bcc2dc8747014a011c4a540e382e6038c50b828f0e7e20a42748a4f037a1cea414c46f097e15e42aa85970d3e187c435873b0b6606f42858301095630644f640e382e61c6c3a486bf0af21ef43a885970d3e1a9430f862b10d619d42d9851702de038c03c828f0c1a1cfc049830113da27d411a87f78552124e0c381ca86031cec32589828127066407b848d0926024c236830113ed1fbe63b86ca8fc30b8c174848a8adf1d242bc87530042113435f86fb0ade1d143e1890509d21ef45278a1703320a5439f89710fbf184c4358b668f871a7c43589990e9705740bd47458af2030c20989c910ae14cc11882330d521a940b688610bb609641da802313ed15be2bc85550ac21cf414d856f142e1d4439e87430d7e038c001871a8e4f02440ab815100de04d434347078b321aa435288610bb6096412981990a66127417983b48dcf008c3e546e38af22a542cc84ed02de2d6a217c13502a2107e20f842f0d6723742c680128d5b25c43a2883b07a3056c01b40e38e760b3447580f704c209a412080e286e71cd40de82cd04d2229c55542fb87ae0dcc20780bd15b20bec42284ed07a110ee2178156804b08f4142809d185e10ec16880ed004a07aa337c1cf03d9191625c86448cdb12e413286458152181a112c4b90449181e27882f90b2e1a942ed8675132914be3a387510f7a2f5c17c82250b2e06643528ab10bb619d40548994800712e427882f910ae104c35282250bb619d4245852f08da0ed406080b10005052e24589950a6214bc0a582aa8b3f26241da4573913603da2b8c55716ad0b5616a815683b7265c0ed81508247032c6264101837606a4345405f824604a4080805e8adf1d54303857286b704144d98b6d06b5113e2ac8b568763167c40e422585f213c41128b46875f157c08289b3075e22cc61b43af8abe04144d9896118c622cc06e80cd05dd0536166814c87571ccc3b681af07590c563ab86790b16063415b41b58e3606d4340427f84fe1fdc02e812885eb0b143f74223896e1db20f8c391011903de07b81af034a06d433840f78e7606ec0d486788043008400e8711074e03143c280f705ea1daa07bc0210e9e0e9c0628785003a1c443e486e50ed607c440989c30ace1a34347861f10d620e41d58815062a18bc0b9879d04461ecc2c2891513ea03dc2da80f502fe000c00f8a7a875700840f88813003a270c38885670d1e) (ReplayFast.packedGroup 6 0x7c412987510a660ed653b83fb0769071614681c4884b0b2439d43398df6000c38b870b0d6e05b437e85cf067218bc37f441f97fe1a22200c2450b161be438a843b0e2610c41658ae303ae157445784e516410f3631384430ed90ece3998a770e390eb62c584b70e361d44218889d0596110c52f8440816702cc1c2c23304a5075636680210aca12d425e88230f4207543ca43398d6e1c2c37d87050186159434c868f10c220e412981f1024a14cc20c83b285f710b420f41f1979a1b9c129404b8006008422680f50dea1f644008821038e0f642b3868d0d1e21ac41c804b017a05cc052c40102de114a025c0f5038e1e3402587a50dea1f64400800310420f642b3868d0c3e029405d81e483d70e5c22241e58c0e043c5618270814b0f64010844d02de159c34788390d1a21ac212404b814a03d40e3800310420f642b386990bba08f4145881f03ae157414280f302e61ce43b981af059a07ac134804b13c1071e07a80a5038e1e3438c8003104220043ec86f50042207c0f287a503e20bd634686990c3e218435641f18dee159460b84b5097a206c3f581d580c2252c190833903aa0f340f841e5903e1c6414881d7020a1cb45b68b6b0d35071e05280f50e320a5c00188210dee00840e383d50fd6018440f84c906420ce41e68391011a17640ea84ac838f071c3d28719052e000c41088010dea159c346868f0c3e1dcc0d783ad0e7205b41c485f90c160792159c5830889079638c881f03ca1eec2c2891513ea08d41cc81cb0312194a0f2c773035e0a5c17a899d04d20374066869a838f0ebc38c40f58af220ac07a80030faa1bc43fe82b3017a071c0f287a2838f000c37887fd01ea1f54159881d0af202940eb855d038e24142788bdb02c2142c2d986af05f60e120e3c0030d3e21ac4cc815d038d0ace00187fd0de203d42bc80a50042113428987a3045a27243e1890517b60acc40e451380061c5c3b880f5014a0084226829107e224145ed81b3103a075c4a343f18ffa1bc43ea85790d3e1aa43e1886b0bde16cc40c881d0a160fc2228c4c30a4d10ee38a83f10e250ace261846f1709071e3fe86f10faa1aa435288610bb628d40e382b3033a008c2dc8384856708c44ef40f581ea0acc1ec81318ace1a3c42285790d1a21ac2d9865d0a26241207ac2b302e6029400187d50de21ff43c587710e6e06bc166843b0f7211443d1823502de04c430f862b01ea27d40c3891682631a7c37140f5846a15e430f862b10d624541558917133216cc07a813088a30a2c522443b80061dc43c582b302e602940d7845113050ade0488bc3056e2b8c101868b0c2201bc21d42b38af2029400182b30b6220ae32e88298e8a146e28d85968e8b1a7c43586838a2e16ca32ec5790aca1a3443585b30a2a20ba22ac1af08a9070e63a81c28b631c5c0a6c7710e6e05343c542b38af2000c20988570d3e1a940b6861f10d6219c2d885b30a2e159413686f10f161c5c3b885cf0bf2182c1d787a305661ee448a89f5046a0e640e581890d050ace0d78297058226741598268875f0a5c1d7452b8d6e0c7c367441987aa1c544d68708814b02943ab44018b02160c2958418814b19740018021089a1afc3a187490eaa1d1405286a50f86219c1ec8566814b15e448289c7152a100459d851b014a29aa32ec7570af2000c32e810d0d7e1d0c3aa873d07b22abc2b3871b0d1a1a3c4358839108a2a5439d82cd105606f453f80a90b6a29cc414482b8af2000c3aa83d912721d4232ec57900061d5439e86fb0ea6197441585670c3b1a34347886b108a1872415c3d50e8e29041adc28d06b519762bc87510f7a117e25b882e86e7055c109c06f0d15029644f86b08103157c4a74003814a000c26680211186084c05280030102207c59a87a50aaa0dcc05e84cd08be20ec3f586130c360f5c42d884b12b20bcc4808772842702041b980bd000602942bc882b042608b441d89f10c2620cc01e886b0c821a942d886e2842713343d0846f173624143548861146a071c2998199149e19741eb87951296084c0ea896e905702942278002905316cc0b78b3686e70294010800301020dcc14c878d0f121334226882903661d62414c46f0efe1b1c527849d09d20db4482869f02de21ac3ac85d5133213ec3358a3b07c611121b9ca170f1205cc1b9876e8103000c05280810e3220a440f408180420294001882b010208b4266844d0af2272442a8a1708de0a7435b870b0f86241437e84e912b92156266844d0ff21bb438a87c3053a24145ab876f09d2268a415c44f0f421c04414c29d142d113e149844e8cbb126424e84e905e6241432e89588fbf16ec44146638a0613ec51d45d38932284428184fb0015020626685d31145000e04088170042000c33180a48cbf184c41d40818cbe000c05280210102230c26888a08103008405287df1052155c4618bbf098e02043d04829804202942dd88c310fa131c14e87148fbf16ec3ef43958bde1cd2040c2f915b2188405e883b177a186c079884b07960e5404047df852621f232fc0030042029432f87890cc7131c461465f804216ec0528659853221f2321c4d1111d174e14e82990dfd15be5f0883a88bf02f441d86130c3e283a1a5c57909e2241434f886b0b621aa437687d1023b17bc3e141138dfe022c3c4400380060294089881b0dd2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0c39d85e900fa1d4460b84b70d1e19cc3a980b30332024c23385150b0616ca059c23f1306033406e867903fe11dc11040b18006012c220809f0b16013c01087010d6e1c1437f86fb0dfa08fc0d7826702fa02a417d8a770b5a1c4c2748505182e12dc60a868d0d1e0f8c43588390ce6104431d409f8eaa1c5c252878a80bf130c058405b8f7212d425b87b701621ed2027c0c100be027c02d8291009e0084226804b0006046c05984b5097a06840c781b311a207d4237814a8167000c010844d009e017c060811b013e016c148804b0aca1a3434c862b10d62184092812d08620b4c05981f3028e161411789e2828f2adc0018021089a046c36787ab0e960f5445c8a75015226ca059cab70dda02cc3db412d956e1aec0598722824b2adc3ae86c30165046e3dc86f10ffa0522078c4b5096e0492060c05f00b6013c04f8021089a012c001814d01e21ac4433845b1242139c25a81a101821d62078cab7028e18bc3bb86c701671614096405f8096013c0598123049e0084001809f00b6017c2c58245052211341d3811b0aca1a3434c886b10c203c42188453038a240c0cf8ab70dda1bbc3a5808d117226ac4cb41c585221dbc0cfc55d03ae253a078c1230b160914148871d063e03c439a899d12060b64046855d03ae279c14280fd0d01048e16582c90e3902ce010804b013e013c2c581c50eb2110438f86c901221a8c2188123132d017e2c585930e6e10c4165805f0ee1016e02d804f0042113405987490d7e1d040a4c17b0e96161411785b5025f27940ac40b3809e027c025873d09ce1c6a02dc04f0096000c01082450b1602cc3aa84b7097a0eb438d86c10ea61d443a382d905ae10c4165855d08de023452f84430a960e4453483f308c5013e04f819f0522013c0978149096a12f40d0818f036607d402d814b80c226c20a4c29112421a6443081490186212405787b500b61eda0a4c9210d1a21ac3478673107218ac02581470c5e1ddc2c285b30b6a1e242858515087e15740eb81610f0e05241ea82f902950526250877c828f1d64627876e825f012c027816d033e000c3dc86f10faa1dc42c2862f0f1608bc0618253103a184c30d855d03ae18ac43582ab0b66052409781470a16145428c8b3702c217ac17f8818833f027c027815d0096067c3a086130c2a1614435868f0b66145c2b2419f8e821cec0cf83770e79067e146823d059e15cc463415d80061d5204fc021089a000c38b815d013e067c2b38565096e106437d419f8e06161438586b70635027e025819f013e1bea0cfc3390095057600187170096008402786f908620b2c0ae84b5096e1bec200843b0e260b5c52f851082bb012c02786f905960084218858b00061c5c22686fb1242057434686990dfe21ac43086fd120602440cf40278aa6009a12dc1bd04b50abe0d382ae80b7157402d43878abe0e1a0e9c24503a5164614a8bb0804f156c013425b84b616422cfc05517a914ce2a98be6856f0b1c15b42af848e0aba295c2470c0909fe148827e80b7130c02d407d859201f2293c2c70e4d034653e80d08a3b157461445138aba2dea0e9cb8d03a5138e02a89f0838b0b140e2442f858e10ba235c2d308d512b616984e287570a5c1d544a5852e2e92250c55b144111b616985e288b30b2c22c4453848a2432224c2c70d65109614b8b48876f130c48043b5859a30221b7c47312a90cb60228aa082470364091430d8abe1732172c429169507c62ae894883870904427402f86de00ba0cfc6fd0df21c2c35b817b038629ac054852d04a5057614583b7161d02ce027804b0042000c37d87550aca1a6435f868d10d62adc347867310c2162c22687430e361cec0bd843109ce0b2c53b8a6b02ba1cf43a8852d0a5216042c185b7016609445fa85150336171c24582ff0c99017e379882d0d462fbc4cb404f809e012c001802100be027c0cf811b897a0a4425a858b16ea063c16487fb034229dc28081b3085a1074250811b0016004c17541a1852212d441289931635063e148876f13261d8a092c78701831e24058c46f11a1027e25a80030e2e12dc38a871308de234437e405f896a162c00180210eaa12dc25e87530ea21d1c2ae846f0e760b2453b85011132236424c845d061a06ac2e68678809f012c19c84250522050c2c582a7000600841d3819f0aca1a3434c868f0d2e21ac43088390ce6191c55b816d009e093c06180f104b2094c0cc852d0b66142c28a851900be0b24481809f0a561bb416c81d713f2023204fc8610186094c118853304b205b403c85d50712182431e809f0342006c0588023076902c63e6881703e207cc17287e4813f1f842f7405f8d861d7c3b7812503ae15740b0876c809f1594346886b156e1a5c323868f0ce60a442c58441038a1de436387590bce17a448185e1013e02a406080b100be1714027877d07aa063c3c38a77036610b420e811b1475063e23682f909161474196409f8b16240c36485650d1e19cc41c868d10d60a440a18245031e10b420e8a3b0406304415e809f0c69063e2c58a770f0e16b43638779156e13a428284fd14760f8c0c7841188220bfc2cf4441858a12920cfc771103a1fec3798291048a075c2ae819f03a603f42244425809610942c580030eaa159434686990d1e21ac4308839156e1afc3a1873b0712071439e80c30bde) (q (ReplayFast.packedGroup 6 0x16e000854f07b2159c346886b156e1a3c41c8021089a01042c980a4804b0104000810d004a016c3d187550aa60084053855b01661cdc16884310ee21c34068859d09fa14143088447074228bc1fc40d1835e0b442d688930b0e16244018a368183076c30f862b025902ce0b98000814f009402d881c813706bc4c1405b800615342a98c0d0e7e131c4c240258002016c0208755051604341d3855f103a075c0128b0f014d016e135804100021564147834d14ae050c068404b801600543324041809601542a9854f00b6012c2a78553008230343d1873f00f3131c46240418096153c29285230a421534000823d0082208440e875503ae0a2c396828102ce30bc03c851d05be1a2c113816109622e2440c8bdb0fd212d433b40798516075c0f684c3099220643f483d717e6104c39b8645080d0106025852100020a3c0208b350eae28743a383d7142e14ba020c28f047a012c2908001103e1d4c5ac87e7044a113c40b40018002154c2a78079013600042a78553008230343d1829b16ca1cfa020c09b0002153c02083b08163026c000854f0aa601542a680b10f1620743d181051596075c3aa40b18002153c2a98079013600042a985230a420a6c02087a5181a285c50e879f0f2a13c425c82f9091619d435285fe8083010404dc0010a9e154c38080938e2a17d438b407980aa016e3c58775009f15d439e404180822cd41ad4041824e1d4a000c0010082013c010844d0096000c0588431018201e404f80f1013602cc08d8093045a016c2c2812101f21ad4309863113c5016e02d875c82431614341411b8042000404d8003009611340278041013e248434680f990d62adc30f8c7701b3030c0bd40b39626036414b824301ee09a204dc00300960084226804f0082000404f86cb0f2e02cc04d878e81e3000c0258021089a013c0208001013e1cfc078868d0ace305c1ea87510e8e29043a940f18e82161435f8749040d027e05880c10236027a03cc04b00061c5c37d86fd00f212dc38a805f0e2501e60008703009e1c04001871712421a3430f886b13ea2454536807881830b4c3b2875d0d861d6c11a858502f604bc09240b18e561cdc35d845b0e46026e3468585040d000607c80210006012c02080b10b16030421882cb000212d425b84bd01e204cc165858b0ede1db43b183cd00c2087409e80d70ce2069c0f74001809603041658021086203e40a48003009e0104058858b12421a34347861f10d619cc63b8ab701362ef447c80f3039203c40a5814f012229dc090867f0002057c2da85b70a52142c28a848b0d0a0be4258866882970724490868d0c3e2ef4347867310d6052c0af85b50b6e14a428585150ede156c258816118c2122c3b6414b92421a3430f8bbd10d62adc63b800081e30b2c39d814f01222ffc33c409b859603c404d823f1625048602b80d70241026e16584310b261cf411f80d901362f040ab8267005a0c52060c0210006012c02080b10e361c7406084b70e6a017c39940c182920084001804b008202c422d868d0c3e1c6c07c812301821c7c47c8bbd0e3a162c0a583b30e6610b420e81b302fa0afa0a5c1c908b61a3c339868d10d61c6c35d872b0002057c2da85b70a52142c28a8735091612c417c872881f3010437c86fb02920084001804b01621bf42358713182e12dc346868f0c3e21ac33984550dfe2ef447c81c900f2057c2da85b70a52142c28a8715091612c417c870880f31c2c35b800180f217b430685fb0396000407c41498042012c02780410e421c0421882cb0eb6053c048841e81631c5c39b84310ee20b2c0584133829e024453b8bff0cfd03c638f875908622fac06b85268187056c535852d04e102c60a7809117de0dca04dc2cb0b1608fc06c85ad02ae099c0a8802d042204cc1c5837480fb08d42c28915019a29b430685d10556026c07c404180fa010402580c30e821eb43ae80f100b602c43bb40c382da030c03e82350b0a051c34685650a2e16cc35a86290c62245415580cd013618342e880f8828f187c315886b18ee2adc1c4812d8c160332078c7030e821d7414b81af059e232413480dd0f51033611a85850fee27d2061c07d0082013c02587970e0202cc3c7868d0b0a21ac2d985170e7e1d6c058891c80fb000c025877100fa1e2c167809e8167013c0664041809e0104061816d00fa02cc35a86b110c2219c41d80cd8e02075439f40b38186013c010844d156e02c428b85b70b6614b42c182530c26187c222894513f902c6061804f0096248434c886110761d6c3c886cb0e7e1e842f7805f0f3d01f60b680c3009e0084226804b00061e8c37887fd0ee208b4570883b071217a42ea86130c3221842fc860b0cd6187c435883d073223e403e85170b6e0acc2d9407d8eaa1ff43ea881d0396017c0bf81891032119c2c185348083013c025800302da110404f80b100821ac44338565096e01f4060809381e21d6203ec73d0e7601f43a84041809611040108093016603043ac80f10ef22484346868f0c3e19cc63b878900be1e1c02085b50b6e12242948515180d0106490868d0c3e31dc22680cd0082160c3164041887e1134490868d0c3e31dc3c480cd072e100c02085330efa0f540ee40cd956e27fa060c23f052e109456d889b115219c2059c8cb0ee9024e55b804b0882162c39f873d0d7e) (ReplayFast.packedGroup 6 0x52e02f881c826f162c62540f981161fa440c802901161e2c07e87a300ae015438b801d089a12e407c809f8f72247c3098147013d03e602b858b0052022c3c580fd0f46044c02a8717003a10a422687fd0de225c430986190c3e20f447c80f90ee20e24164860b0b5a13a40e58189091903f602b812d029a022c38b811300521e2c02a801d085202cc148828301161c5c08980290f16015400e842910b202cc14881928167037c4cf405d862604da02bc02901161e2c02a8717003a11343fe86f10faa20842bc80570f4608b44b886170c2620cc30a886b0d4a02cc2d9890502da18dc20a8a9a80af015c045882100521e2c08980550e2e0074226812d00ba0c2426783f1120a1dc427489ca80bb022c0a540578052022c3c5811300aa1c5c00e844d0ffa1bc4096814f0e6e015c3d189710c2a02ca02bc78b00aa007421580db078623b456b8ad505222acc13f812901fa09f402b805d0d16074c29581a7034600bc16a414f811620842bc80290f1601543fe86f10faa05343d1822d12e2185c3098833080a105430f886b0d4a2ef44cc85b3120a057c54d414d822604b404581490e2d052e41080290f161c5c02a801d089a2f6c1f8890482932b242af81050646075c5d6413781be0f0a096c08b0ea904763d78322806b00d4175411381160366000880a8167015431086af01b1022e059808b02260a742b84113811604b401480b30e7a015400e81130e7e1d4c44285bb02361d5a089c559052a132c50b8c5c815b15042c6858f061e0eea045c11d005202cc096811300aa0074056829d0116207c099c5bb0852190c099834c815b00a4059812d0226047402a801d015a1d5c39f85bb08521cec38387b90b0a04dc054883b08ca1aac3094137885216ec0ef893d140e23344838834815b015400e88430b7602b208ec0b3023a022c40b80290166044c02a801d023a022c226834a823b00a4059812d0226047440b859102361e7a08ec0290166044c02a801d089a1d2435f87430f7a241408e86a8826714ec29b84ea8227044c39e412d816604b402a80031012022c3a6412d805204960008782816700a437f86fb01661c6409684cd00aa000c38781250aae230c2b68b6102660c8c02f86fc82672cbc18484330842168c4398c14825b00a405987190df61bfc02a80030e1e049438a84c70aaa15b42dd871116c20c84380870b0e0a1adc096812f886e2e0a096c39b00aa23cc583864901520c642b783590b02160c1a14127824a0e6c23f855711862efc58f41258ab20a4c1a68164824308b42bc86130d3e25c45a08905033221ea08dc557023502ce37f805500061c3c05987010e2a155408dc5790736046c2cf83fb0cf5046e2bc8055073623cc087c0a90add024e06980e50d2500a6014809311121c5a080c2cf0202099a077c8410b5902f64cd80bb886a108c22440938536188a014c0bb000200a440580e10de61d540aa80e10de6046c3aa40298176024c05e802901de00742a98c0d01161cfa077c0e101de1bdc3ab8b930242043a014c0e10052285c3a9812196ae06dc5da40298052038404586ef02372e4c087c12900c2015c5c7402981c2164c36087530aaa287439d802901a103be1a6853b10e900a62a483bf00522e3a068c26304b60992014c029025102f600081e70e9902ee38b86fb16ca1c52049c001012602ec40585470ea902ee000809300b617243a640b38bee1bea056c591103d029e07480d50d2501ae2ac8a5c80b703844d9404187362c8a000c00100d602f4020817300b5010603580550006010400087b90de21ff45378585045e184c0b9816f0c5621ac48b82ab0b6616d41f586070a1a1802035c041004a00043bc877f0d8e1ddc2c2806b0a9e0f642b380210d1a1a3c22687890c3e21ac2d985b502e6142c02d873d02de043c30385d5122a02b433587750aba075c0b0878703d608ea035c0250f16000c2a987890eea2cd4012873c808300940208001016601ac2a7802100b602a405e871f0862149c3ac40a58aba075c144406b800201ac02a80250082162c059871f0f160b2c1f781790f0901ae05980250082000408683a70042000c39b815d0ee210c4165858b012201ac05380a50d15029e126813515c60af410f820305c2054c217816b00e20e9430840a5859606c4037817d0436141422c861080d710c416586f30b161a8c052806b02a6055c09a82b101de00c450440a5859609145e1858b15c6024415b89d50d162e7c506402580820004012854f07b2159c346861f0166029c02d80a914fa18e43f780250a9e00041ec85670d1a029402080a70166016c0548a7d0c7203c405d886b156e18ac30f802103ca0342078c7a70b0a2a02068c63905b61c843c7875b086216140d785f111ae16cc3d082670d12142c11583b5041608a4095865a814f02cc05280250a9e000401080410b2604341d38136814b00942a7800107b2159c34786730d1a187c020823f058a02cc052805b01522c3c133828b033206dc06887ef014d034617182e90f9a12dc24740a7814a010401280b300b6000405d854f07b2159c346886b0c3e00840548ab7021e029c1388ac30c0d029e587828b058a08fc13388630e4204d4218815080b7153c00083d90ace1a3c41c86990bba00ec53c805a814b00942a780b30082008435f874300b602a438d821d0601))) (q (ReplayFast.packedGroup 6 0x1ee411781791026048443c81cf048e11cc054819704a607dc55d8612823b013c01481490002202c2af8245023a1b7a0c2c173005105fe02781490abe044c01481b7051608f41308265055e28dc301417b847a2f220bac361082d057604882c702ae10bc109411d8736047402b858d0fa504761cd8b07023a05720a4c04f00521b7c027881910421fa43fe86f10faa00a4000880b02921e2c5d4816a829305bc2788149120a06740cd8b030d5105ae5af86028227013c3aa41098586214207ac0f5104101962ab8bd8809f0194084804f0aae207c25f8bd88213019437b804f00520434000880d0212133446f839b0aae059c191846f124a05cc39c877302420ad45cc821709f62da2084c75700cb0194089804f00520434084816b16c10426084816b95de0c8a0adc77d07ba1e12084c5590736254c4388ae90212041c1f683f5160e19241758ac5141505562c7830e80cb044c0278029021a05540ad84cd11be05ac2aa846f124a05cc1cd811b12a61c8409082b503a22e640d384dd00ca14420b5c04f0226056c26688df0052043419181678736155c5748b631181056e0aa824f0226013c014810d02ce1ee40b5829f02b505ae0b98753097e01542bc86c10e3610ac1cd88f3024202a454f8b1d1091059e089804f005204340aa824f02ce0a7c50b811b0f41059e2ac82450ea611bc442839b0a961634056845d107d0576056839b125e1f4c56841558226013c0148155099a0574364878902e61c7c3ac842b036627ec1db8a4f09f60c3c1ce84470242118c10b808f0725057614c857082ab044c0278029021a05740aa81730e361cec0de897a82bf154c11c415d8e7a013c147815b942e1d4a0aac29f142e1e22089c11302aa015406241558226013c0358001030a1e0a089c04f005205543dc811300aa08bc001874d099a113c3cd8769101206cc2378317149e174c02484e90742115c5a1415582260154001814f099a05cc39787690366202423787670ba5053e02a814780061d32089c06b099a0004462878281fb02445528be880fb00043cd404f8052009c03e8757009e043407e8557022503f6149853c809f01f43ab804f1036009c01480fd033a066c0a787b90eae051c3d287d9100205cc39c842b02aa184c30f891b177905561048848829f01f4013877300521bdc0b98739085602441cd80f881fb00a407e87b90b0a247c30981470f4a0e6c2ab859e81fb1bdc0b98739073609d409040f981f20ef2060c0e502ad01f60278027023601f43cf8751166a205a03ec0270aae0e6c4a9804f0052046c086807d01820c8c39f8bbf0ada16fc39f8bbf0af2015427889050d3e21ac0b985b30e42142c5cc812080fb009c01480fd00fa05d419140fd804e013c2ab857900aa00a447385b5087e2ba41918b350e7603f43e0414d908a2caa0a5c2f3160d052627884b9120a2f9408c407981a6039400b404f804e00a4086804f0f1a0524060832300f21d5a036c86b0c3e1614036891482931d5c0a3cb35103d013e02787870ea20a64336411382260302096c64916f10486215887901f30eec32480d305d5013e0138029021a013c2ab80c101f22994089cbbf17b103e608680c10646155c1cd895301f22d9414c84f10d8e1de43bf877d0eea241425c85530d3e1a9422b86750c0e14c456182fd091503e639e8b5f0f81034611f82c312d9013e01380d101f2013a068c113166a1cf4147823d0ab20e6c4a9873b01a203a406a867901ee11dc0ec8a47058214aa089c75306460a4c46f8ae910fa12d421f845d09e22c1c48282f30d3e1a9443586750916148c4cc40fd8736254c2158879160e192406982eb06322b140488b3081f3156461540c18aae22aa03ec39b15d22e740844027805201f402a80030dc21fb43e2880d100e1d3440484c7166a1e6c013883b12e202ac05c819b0b8e076a013c57900aa184c30a886b154e009a03ec06b00fa154c0008303101101f603e806a813f0004404407d8052000c3c186e10fda2034403857900fa1e6c3b48ae70f7217fc060869e80fb000c2e4406b80021d3202ec0911549015e20d8b708053022c38b80290f16015400e811300ba015c214885901661a2c3aa80610ee22074264821680af017402b819901161c5c014878b00aa0074089844d0de61ff437887d510421d54028809f1031014618484cf116a014455f405d811601f402e87550296022c3b8405d822601f402b81990052022c3c580550e2e007409680fd01f21ee4096802901161e2c410811300fa1c5c02a801d089a1ff4378805d08e601ac3d1881d098604845c28905028e1f0a035c08b00ae066438b8291039e01ac29540f9825a022c014878b022601f402b819900aa1c5c00e80f901fb106c213861108e22074261849918361dc207cc07d025a022c38b811300ba053c3b8405d80ba2164345407d81161c5c014878b00aa007408987fd0de21f5440c87550ee203e421480fd06661cdc3f987b902921e8c2f786b5029a187c315807c829b184c0f040fd8a0a13f462c861081f3022c014878b10321c5c02a801d089a1ff437887d51042027e5ed89050d52218402a81e10f85015e014808b0f1603f43d1805700aa1c5c00e844d013e022c014878b029a1dc438b811300aa007402b842910b203e4059868b025a053e4ce881c829b04b404580570ee2) (q (ReplayFast.packedGroup 6 0x32404cc4830131074e21b840e839f0f844e941c789e2071a0e6c5af0b56162442041cb80aa2c220e3c055096e1e6441741c58b1616aa0d0c58d0c69067e21483ba817b034c05e4193897605061f089ce80eb0f7c5ee402d82a2055c0a0802d00e9062649881ad03820bb20a0c39f073a05020bac57f0aca20bc346868f0c56211415482ab0b3213641f48174830b15fc2b2868d0be61a3a08fc86b0c3e0e6c08f411587362d7a088c111022a138a04cc09910a505fe169846d127616a205ec2c7017905ae27d85e482cf13c4403416591762134424415d886a108c563415b833a2d120a7c22d045e1e3a0a5c23d035e1dea031c26700c6098a0a4c3570026012a0a3c3f710fd04ce0e68196824f16340a440e3972a01c422440b181221a12027c0010ed200a438781270e5e1d3402781330f0602c421888070f8a1b843f6844d0a9e12dc2b2868d0d320bd443588610f360a443a585b51172161412987b10152038c404413385a22fb2093c0010e1e049c3a688070f8a1b843f6876902661e0c014854f00cf12dc2f7806682670b3c5f64127900e2034092c0290227153c0804107801a001434940b18052153c00e80210e1d013e014854f009e00a42a780b1101a04062bc80d9896e3122027c1c7100d00a60018057004e044c01484330a1e10a43c08c310ee100a602b80270226000c0278029160e0c143c088fc8053044c00180d90f46015c01383a7009e041c2d680290f1608b43b884fd0a0a18440ef80a904a60404309402980ae044c013804f0006041c2d680290ee213f42828611073a05aa080c61f10d620742a98ba9023d036601380570006013c06c89a90ee2044c08084330f0230ca089c00300ae1dc40898028821f157c3e94101809e009c59780d980ae000c0c2873701b21dc42e084ac81b3015c2c98027074e000c0c283810e6e013c08381010f16015408785ad0ee2036423684fd0f7218442c2822f03be02a442486130c5621ac15585b5025610fc319411b89e60482087c05700060b4c3b84101809e000c02b8027020e164c1d3818507021cdc11e82d101ce2d7c42885ad0d4223b429d839f060a0c2c080868b0a0e062c26e881d065e2a7a083c4290a82248c3c041038b160b142d640578052000c02b86de80c706bc1514057809e000c013806300ae0c2437980290ee22b3c0df81ab0d1605cc1cf81210e6d015e2a2847100ae209a07ac309099e06dc24e8abf0a7214fc0834063800600a440c882100c61e2c3b8802702e61cdc06c87b90052000c3fe86f10c0e225408740d98856024457b815c80c7000c01380290ee21d540d7897b0c05009e06c8003805205e4014804f021a018c0018103004e049c1b58b6080cb0c843c44027809e018c01384d100c9009e027806309a2000c2ab810315d600a4086816706421e843c4811b103d000e0318557009e2bac26880030002230c0bf400380c6155c0278aeb09a2049402a8003101a15e4013810301ea1e6a08ec0b51075041e2398b18811f19241dd83051515018e0148a65009e00a4086808f0ea6155c1cd8953098a25a419088bf00c6059c0f8810713ad023e047814f0249023e0278029021a023c3a984c5064229240b3408f8002013c40484c514921e6c2a9814680c70cdc19a808f00c6118413b41198a8a11dc096410f845e15e402a84f10bfe1a7c3a2862b10d6046448b85b3033607e207ac809064221b2062c1730e6901a6034871f058e1d62034c2c305821c72027c029018a1b7c02780f5023a0314214877100d2134c53b4069818a013c07a811d08fe02a41cd84290776043c3c580690f7208bc2c28029005e05cc12987370c26177c0a94069809e03d408e80c5021e00a4086858b026601a43b841338b160e6c214847f0b5a0eec324836d169e2ca4223890f07fa03aa08ec04f005203143b8811385a6180a034c8fd00d2143a087c029018a1b7c02780c50de600a4086810f0002202c5d48429025a0eec0898a5f09a611cc1878387088e18cc05187d682270314087804f0002202c5d4842907761bcc0968b4f005e0db43b881a90435043e062804f059e1dc207ac0d9018b013c014810d023a0314093816505262d8419180f500be05e43b540f580520434027811d018a049c0b2829316c20c7408985570736254c07a87b90b0a04cc0bc805507361e7452a810f11e904ce1cd87870efa056c3c2877509720e342a9806d02e618fc38f8327086e052a07ac0f514ad044e062811d009e0a640b282990fbe04ca062c11d009e062408985530006031446184c71011062601481890002102a0c7c0010ed1062608e82991602013a0a4c4e1057904760278029023a00043a68a650b76230c2148b0709a6125208ec029009e29942dd811d0e7a015400181490e9904762ab834d0b760474147874d0e7e154c001417f8f060154062414987362d3c214896b09d504761cd847f169e10a41dd825d06da16ba062c0c50f05044e2ab812500aa0314001834d05261e6a07ac39b12a6162c21b8877059603e42d68b07092211e4312404f8052013c379882102261e8c07a878b02e6000439b880b17521b7c116855310f2115c054865e81eb013c08987a30aa603d44058ba9005205e40b9881316be1cda084c23f0211044e02781490de600a4089817f0f161dc40d9800110162ea40c28737023a) (ReplayFast.packedGroup 6 0x15f42bd80ab0916166c1ae8836818b000c40e80f500c61e2412e8811103e031438a40f5813e018c3c480550fa21bb40d4868d0d3218ac435886101ea1edc117884903ef035c48f40f5813e06a434c825d102210a403187890ff21f44376876f026e205c1ca825d102210a43f9850509fa28a416480f5027106a603187890006207402a85650ace1c54001881d03ee209206bc585012d032e16988648043015401040b18196035c05840f581ca034c058407f87be29d203ac0a901be09644458833092e1a945d74063813e01d440880630edd01d610987a1000620742a8825a80c7018c03a881f043e2b0421488590351018e07a821f00ea207c2c582c5000608fc10980630002202410e842901d2035412f8103026e1a14282821b13b207fc0b182e100fe22b207ac025022a202203ac003103a084c3d08551043e08fc3fc87d10dde1bb400088090ea601d40f38565104a03d44d840758002202403a8811022a1cd20f3c68f108a079a03ac76f043e0b0422682130006207411f82690e2a018c03a82270e6909a610987a10006207411dc5510039087e10f802883a717040e9421f8f6e09a4408809f04261e8411d881f04de089c10f873484df084c3d0823b04dd09a60bb844d04261e843db855104d2008440442698e6a084c3d0823b184e207a10ec86f035228cc10e826884eb03a4134421d81d21a12109c09f0426089c070821d0e69084e10987150a8e1d4a109c25d1022084c137c47f103d098e2748c028427000c40e826307c21f9c1cd83bf0612084a131c003103a098608f866084bb000c40e854f04b7113400e81790e2908ee3fc86ed045308a411cc57f02b21a62114c57f0aa215940ac86a90afe146a0acc2350aa218a4318826f055205642428492806f08d434686990c3e18ac430815912e200dc129422781ce027a112c57f0576165a0d4c1bb03521a12060c06f018108864dd8698843f11fc070821d82e61c5210dc24115460b1408182bd178e07fc28342138226205a108c371092d082e184843716dd082652f83131266002a103c6ef13621d4c41281b300a107e611780550afe20bc27a818483ef0f7c1f0881113521f9a062c0c50002202402a811f0ace0f8419887e6818f13c406340ab81560e120fac055125e007207fc3a301fe0f2a0f5c22f02a3015446d413982720542044c0890e29025e00f8917055616cc26d8181012e28b20f3cc0102d90796185830514b507761ab80150016004c17582ef077505260ef83bd0a7605220aac24111a9046e2c681548113022437d410b81221bf2044c02903c200642a781dd0aca1a64430810b0112157435c839b08fe02a40f2811502361bfc424870283cb07840858019085200a41cd8649011211fc2a781dd0aca1a64430868d10d615740f2801108ee124428e80ea83cb02a40f0839b0d722de434986ff061a10fc45c825283bb078400c810b0852022401486fb03ca1c240fa84bb03ba1c4a0f2c42903c9042e01480190a9e1c642bc81e70dfe042c1fd85990d4a219c0f5856483eb1c2425d839b0a261c4a085c02903ea042c01481e103ea079637d84b50d7207bc0f241f58e3200a40f9c54f0cb9079e2bc8089005207842a7811f0aca12d40f385b30d5e21144e383fb0df607cc14581d703da035407b41e7805207842a7811f0aca12d42bc80890a162a7c05381f307f6079a0f9c6b9077a1bec1458b92823f15e4014854f0c3902260148019089a153c38586b70112047c5008718823f1ae4014854f0e02047c0f0801901121a341cd806d0e06156c38587050d6e11fc27980a705ea1bfa08fc70100520784044868d0a9e047a097c55b0736152c120812c81131c04014854f0aca022437f812f03c21ae40f980bf126206b405341f3821600a2044c0290a9e02242b241ef88de24c44138925034e2fda097cc170e25022600c80290ab60224190810b897a1c22044c1e107361c04014854f10e22c7c42f80f308fe10fc5de89bf0e310066014854f03c204bc37f81ef00321c040448565096a156c1cd8871163e217c0b4844b02160fb40ef8011065a1c642bc8a38811300a42a7870b0e0a1adc17a40198032078437d84c903ae02220f7c321003104be00c81e10d72156c1cd8321117e217c0b4844b07ea0fb409681190482152a04ccc270df10066014856100321bfc09780990e321bf416788fd143614146214099825e078400c86ff00521f6c0f786fd0e22103437c80e7059a070c06480990d2504be01487db0e220fec09781ef934a00a2097c1e1025e1c6200cc0290fb607840f786f900320fec21b89a50e31006601481e10e221c1435b870b0fb6198450f870303de1be42a781f300321c4c37e80bd01221a4c0498313130d07ce01485610e221c1435b870b0fb6198450f870303de1be413c871883df05dc38840898aba02220f5c1e100aa0fec21487190af2079e3a2859883cb12dc38941e180021c3a0eec3d509a61c3a001c561000505b631b816d1675075625b8b46819301bc0ab40998df21ae41fd81c3073e04b200cc68f108a1a64430868d0e221c2c38286b701921bf438180990a5a24445568b4d081a1c3c3e586f90032024405e869281331adc382868f108a1a3434c88610e160944129819d033615e45a685970132171a064c055045e15fc628891f109219442cb819d0336)))) (q (q (ReplayFast.packedGroup 6 0x1e61848120802f005c3a7405b851a016a037c10703ae2c7a010c22d00aa159449f81510d1a187c1e88270802f005c01085610115008640980170e22008402a85510f0a0ebc3ce40218536005e3b580030002204c4028a5500f2203c0378199034606bc0d880170f0a02f43d98021045e064c11d87e2817b1dac04880bd002d00863ce802100aa1fc43e486e50f6615fc08880370acd01be03c880f14aa00840018813000220143b587f10f921b9425b80c7064a03fc3c282cd00de052c5dd879c81ff12dc278800100aa072c0e3882f0d321a3c0ce819b0a5221843398845091602ac0d4835d06bd031e001881300f2203c25b8a5500420004402810d0fe21b943f187db129a1a6434788610ce621140378785038e02ac2768937033614a42be82f7018d01be34788450ed60084166810913b61ecc07f806f044901e652a81430002201400188130ed600843f887c9036601e43f181f9097a1e140bd810913b61e743d9822b0aa205d203cc76b03660c24267849d02d61514239815d00f20f020fcc001100a204c3b581f90f66024416380bd00f2005c0378313040605744c34203840613ec10c41f980421f8c25e87f10f921b940fc4207847a0a2c13241b98af220ba0d3c115040d008e25b8565105e1a3c2948673108a122c246859b18021e4c0118413041d0146184806100a2069c0dc88bd04f9070e25e8bde8313003c2a540ff8482090c00b40dd8312035405f402180421d3a064c1d701fd00860108785102a032406e82cf0ed503760108785052e22a444d80dd0429032640a80210f0a0004402876b059e06bc14380e7038610dc2f880c9002d0a1e52b871081bb00843c280dd050d023e172808e83a7051c2af82470a950086010874e80cf0b2c43240218042000c40a80670e621dac14e80670e62074c3b5429d85a610dc27e8505158e162447e40679026019c02f876a80cf015437287c90fe2019c407429b803a1c42010c0211009081607088f28267092c102813280eb0e6c083854a800b001403a4063800a018a097c005025d079600281e4806b001401a404b800a012a07cc00501f101b6002806c8233001408c4051800a0142096c005025902fe00280be853300141a74295800a2e4a149c00517210a3e0028ac48513001436a4285800a1f3a141c00505d50a0600282f084ff00141a8427d800a22c20eec00505dd0486002888a811b00140464097800a0034349834706a20d4c0f7801d03ba025a006c029001a09f4330400d800a000434e81210d0e043417789f316be0032090c12104fe00a2090c029049e000434e810d024227ca13fc05504fa159a0d4c4ef015624442cc859b04a206a42be819b09ed09f613e869b000a09fc34380010d3a26941fd86bd154a003213fc0050af21a3c422869910c2000434e82f105d6241427489a507f61af405482590332127c49b867e83bb113417281dc84fb05cc002859300021a741758353162a2c1a090c00505d60bbc09080eb077d067e002869305d60bbc1ec89f3033e1a720f7c54f0051018e0f7806284f7114403140198032018a097c12f00c506260c4806282bf057c03141198232018a052c0a500c5017e02f8062817f02fc0314217842e018a13ccb1100c505860b0806284ef144c03141f183e2018a137c27b00c509b64ce806284d712c4031426989ca018a12fca4300c5097646c806284b725a4031423b956a018a113c49b00c5087e4988062843b251c03142079296018a0e8c1d100c507660ec806283af0c84031414788ee018a08ac1d700c5041e2ad8062818b130c03140b18992018a04fc4c100c502162598062810712ac031407b895e018a024c4a900c5011625180628087129c031403988ea018a007c46f00c5001601480b10aa2010c00286c90ace1b4c36e803905e900360b98680800b001403d80850106003c446800d022a012402283c7028e10fc02180b104d61a4417085790b0a1bdc5bf86d0801f0e9c04f4005818a003c0838005001a05e400b41ff837a11c461041a981722b92062c23b0161011e11681508087010c0248045018a1bba021c0430dee02c42a88049001e0014022800d0d3a07fc2b281a9078d010e04f80430d3221840588047043a1b5c1f086b908fe02a40708206843b011410dc39b042722fc031420790761b22023c0b10aa2003c002800d003a27ca021c07b010a020c05885510aca07fc4468049008e1b0402186d709761bbc375855b0d4d010e25a804900860cdc18484b70dd507fe25a8047008a0f5436b891900c503162ad887081630214041807b0092011405880c4835310fc45b40c5800221c444640b18abe1b3204fc00f000a003404bc0010d39014e0298a9080c7025c3b7825d1022031403182c701620244217868500de055c215809e80c7018c3b740f581be0c42031c09f01ea207c01480630f121cd406280550ff21f44376820703ce159207ac09f012e1dbc164858b018a097440880630f1201543fc87d10dda10a442c80290fe62be453b84fd0a0a2094514826d073a0bd432487a10ea61fec34240978f6e03140318789013e00a42c2876f045e01543e886ed040e15940f5868d0d3218ac4358861012e247a062c0630f12000c40e871500aa1fe43e886ed01ea207c0628817104a072c0e384f10d321a3c0ce819b105e218433988450a52) (q (ReplayFast.packedGroup 6 0xe20afc0cf02ca048403f80290eda057c1f08b2f0ec5057e3ae822f005201543af86c30ace057c53a416580fe1d7401480550ebe1b0c1ef82af0acd033e03f8773019e1d8c3ae82df0eda0c241cd8b2f077e0fec054816485bf00a4154c75f0d8603fa067c0290eba15fc02a83e10ace1d7c361801e80ff00a43af800105521d8c067877300fe1bf41f0854f0af21984346868f10d621144d2890506c205cc4cc85b302f20f9426b825a80830104084407f800201fc3b440cf80021da43ac873b019e29f40b982db81021bf20a5c5410b0e16240f2814b144d0aa600087690eb201fc15442d98e3a29f442842a985521cea16ac1ad15790aa614582a9040e037407b42a98dfa03a406a800d00f702c403d426588e60aa2114c121017a0462067c28b11520b5431c407f80b61d6201cc1d30abe050c067871d024210cc2108a27007209e4114822b049209143ac86710eba00a402a807f077e0c2c18987630eda0f6c25d85630d32218456686fd0383020439d407f805202a406f807f0df9033e0e981430e3a0ef43248671019e05cc37e4143886e03e2034c1d704260b6442f40418082093c0a1806901ce099411f81ad038219c41cf83bf0236041c1c7404185b6039c02042db820e093c0a1806901ce09941cd81d70426217c16d8169042a05ea16dc0e7077a0e7c07b42d982d2085216ac86f01d219c2168c4f90c950ade210892c8557238c2ca42918c92269c1de410594fa1ce201ac10b024200d41e140878a6214a415540818522021c08a8080810f04141488b6b010d0ac62c281ef0d1a21ac15782b10b69051634c88610d1a18ac0a2403380660a3a0eec03900e907461cf81dc80f7051c0e8807a8393072425a850b020e0ada085c12110b1024e38186f90216024a104c0e904110b2e00784988253018409442c594e216aa161c6a510ce116a15bc00f010509ce02a82728553133c45a41f998d204dc0fbca71024107b6008812c830306dc184800f093905fe09085a682cf056c0ed401f845e1a3434c862b10c20aa448f8849015606040ed801f0b8d057e34686990c5621ac43081f681fb08d42c280cd055618341f586670889009e3b4802709d2057c40682cf01f9057e01384e902ce06f413d874c804f00a4013817f02be2f7c406417f896e1d3440381af04f5057e167802701fb16a42d785870b121b140c984390751009e013880d0a0a13f4362858902fe1cbc16785ab02ee07e2013c2b7004e1e6c07e874d037a0a2c08a81ec81fb03143a64027804e202c07e87b10afe15440af84b5105d057e15b80fd020e1ec42bf85970d3e003c0af40278ac2009a15fc1d709a90ade40380fd0f6215fc01481ef08bd03f616080fd101a0adc2c485ab02fe0ea40fc40fd81fa201c01484b7057d03f616080fd0e5e1d345f681730e1d0afe014816717bd0ade160880d0b160ada15dc1e7182d0ade40685a917a213f436240778abe01da15ac1f90326012211ec39d0352209a114c23d0abe152a097c43f00af041c1cd805682330464097403180620094000874d03661da200cc0190451008600c802081ff006407f40238032008a0acc01902b1079e00c81e68473006411c4037803200da0b6c01902d9061600c8184856700642f741db8032076a158c0190e9503ee00c80fa855f006450f429f80320e2214ec01905ed0a6e00c89de84b7006420b41f18032173a0b0c0191405057600c891a81bb04543964077822a0582035c4bd0e8d00c6018802500d500c601285890b0e000436284ff04f5009603b85870b120c3c29f849f0062009406e8014806316242c385410062002c0a5c4330781009601280dd8866134a012c5890b0e009203bc5a109a5012600980150016025a012c013012d0066024801900ee16f4012407780ee057401240bf87362b4a045c09f011501de03b87f5096e12e43fe825b0fb901de25a80770efe022c3ee84bd0e9219643fe408b81ba0c2410f80bf066e0cd40db81c101c22eda03bc33f067a0cec03b800301161ff43ee829b029612dc3a48367043e06cc3b2414b86fe0de40a581f08537022c3ee801910020cfc19e833b00ee13a42788367051b027c007890a83e3000c3fe80550ac9015e0eb83c4804b015c00cc02500321f7401484bb02bb153c0ae4025867e0cec19e807706ce1d2402f87648033009400c877e804b041c01280b10e9105760ae8564804b00943f681d707360f2c42f816905361c2c14680e901aa01bc0f8800c851b077c14683bc8537038447981df051b08540904287824216aa011c4f100450996211813884bf154c61a42278242250a112c44d08790856226844a802f118c00b420f88ca005a101c447002d07e620e80168353106c00b419d884e005a0c9c42d002d05ee215801682eb10c400b41218852005a00cc74902420062031c0b100c50486090808b0fba02c4024842900c50576346886b156d052e33e851e82431fd400187fd0f7e0cec03b86d906fa015425b89210d1a21ac24440bd8a82161c2c4808e80f7041c0eb807a8117000c3fe84bd0116005c3a480550aca1a5c34a86470cae234c2748765017a1fb406387f509e2200421487f30f5a07ac054847e818f06cc13d40bd86f60de41ea832705e60be411387f48117113400c404980021fb200ec04904be137412e401980aa007400c8179002d) (ReplayFast.packedGroup 6 0xb60008769165e0c24023802d033a289c03188730e75018e1fd80070ee600a4011875b0aa21d7c36184e90b361aa40f388610aca052c067821e808f00b4003802900021da403183db07be1d8c37e830907362cbc49383bf00f2011c06d84b504220892031c0010ed2018c3b18067014a05e437e40678052008c3ad80070ee615442b3868f108a1d7c36183fb02e2166c2eb857d02c1018e03183fb000e1dcc0008769061200a4011875b0aa2159c34788450d32218401680190eba1d7c36181e70e3a10d45138471021e25c44bc859a80c700045978768805b0d541a48029000e008c3ad85510a1200b42b284b5097a003c3b1890b031d00b6003811f0ee5001e000876900321d742c580290ac2008c03380070eb2110401680630b5a297c16884ff013a04f4104876305aa19c420482650545018e01686fd02f20482016c0190eba001c3ac823f0882038401682670e3a06b40bb8034800f001c011875b00521d7c3618021096a12f400787630e76242c2d1806280cf1da400380230eb600a43af86c30eda305c34c80670b4603dc283809d0ec603443ac82b315be1c72068c769000e019c2d180f70a0e0db400c875d00521584011823f01fe1c7416c8b6f01ce03441e082a3073e0a4a07fc769000e019c2d180f70a0e0db407f410388d201d207fc1730dfa03841e140f78e76019c00380230eb600a43b68c170d3200643ae875f0d8603dc3ac82b30e3a03fc2a4824b028503fe361875f00461d6c014876d182e1a6400c875d000e019c07b875905661c7426f85a30b4a1a3c3398861096e0b740938163165a00643ae80230a760b842408143033204ca07bc3550b46169411f82dd024e058c07f81ed027e03dc08440ff873e0a4c428813e80cf008c3ad80290eda305c34c800700321d742c585610ebe1b0c033871d05661d640fb8102800f00643ae858b000e05fc36d81770e39001e00c875d0db61c74011875b00521d7c36180070ec601fc25e856b0d32218407f811d05661bf43b680a508420b4207fc0190eba1b6c38e858b088205dc143400780321d7436d871d0b16008c3ad80290ebe1b0c07f82d10eda305c34c82b30eb2110411f8bd1144e001c27084dd03420354437826703c609aa07fc34906aa10841ce88270a0d03162bf82350aa220bc27a8184809b038414b81288033008c3ad8029009a1dcc3618018809b008c3ad80290ebe1b0c02681770e3a063c21b80c5004205e437e80a50ec6082c11140c5984e1d62016c75901ce263421b83a7005901360268121031d013602685410002161c2c48769013a023c3b1404d80021cec3b480c5009a1d8c000876901fe04643ac414b805212dc045876c81ff00043b4802900461d6c3af86c3004212dc031876c818b00043b485850052008c3ad875f0d8603143ac80210a2e056435a825e818b1cec53e81730dfa03840858af3060d01360268a5f01fd00b60528763005a0314133402d8ed2043c3ac80e702ba1dcc21b814b0b5a0f0c1de836d005905763b4875901ce0a643b68199021e1d7401480230eb615442bf84f116121a3c339884505560752087c0410eb103164be824104860c2c338404d813a1dcc026876d09e202743b980230eb600a405286fd0aa201343b68329039d0276011875b0052029437e8551009a1db40e7869910c2043c3ae80c50b1602742d6410f809a03fe05286fd00461d6c01485510eda073c346839b064a01b2026cb07009a0c3a067c19912e21d62026c10700990316220811d0245013603f80a50dfa0bcc189839d009a03143ae811b03110316011875b005201fc330868d10d6187c48a89a1142901361158543050a1d74011875b0b0a00a42a8875f018a1a3434b861f0c5621ac323827113ea16cc2da80f3039210fc1fc83cf02560c74156832b030e01340ae40c5830600a2052c8f3015203843ac80230eb600a403f8551097a08842b4407f80fe0294014839b07c21bf41de804780461d6c01480a901c2011c3ac40a5897a00a203fc02907b60fec0908773097a00a4307892080ef00c40c44069873601a201cc2471415008e014807f00aa1b0c0e086fd00ee1db401187630976073c34c868f10c219cc42280390ee613bc05585ff038e13c4294857d03360a74245403983821bf403b80010ed200e4122858b014a019c21b81dd013b141c1b68b06804701fc04e8773038200043b480390dfa01dc3b68023005202942c580670d861d7c27484b700aa159c34786730d3221840558167131502960b9871c813b0c9403b876d03821bf401482a900fd008e03b876d038200043b486fd007200a403f824f07be0e6c2af8023013a080c4f782910791008e01483e107be01543af817b02421c740118772813b027401481c10dfa157c000876907360f8403b876d007201fc3af86c301fe072c3b9869906c603e4159871c813b0704000876900521bf41cd83e10ec60f7c03b876d00fe1d7c361808f01fe1dca03bc0010ed20e6c01c824500ee1634087407780721cec04e82d70a2201da04ec0010ed200e4122873b019e14fc29b858f0236289c0628115014a097424e87c7013a09a2067c0010ed209dc39d4039831e1cec16d80cf00fe1d7401480550ebe1b0c0b2815f0072159c34c8861123e066c02a85670d3205bc430822f14ea02e414d403980520f843b1839b017a))) (q (q (ReplayFast.packedGroup 6 0x4660ce8934814304641cd88f30c92028403a41c984a602d605480b503770254479401d813e041c0eb801c837305ec0d7c17300d101ee25b8b1b00f61d4205bc0b7016a1e0a0c9c0030f15060602a85530ee905b609f81ba829b039c03440bb8176266a0a5c0e103be006209dc3fb081a0f0c06dc0db00d10456600816c821f05ec048812701f203040e8410582fe002a079c031021d02560bd806880e7064c0e74069812a1ccc034871f00061cdc22d869910c2045448f8723020e1a3c33980010e5e03cc39c81af00e612dc0828255015204ec5388226827706cc13183c0820b08ac2988279091a2c5427481b281e7025409d8732812b01a438f80030e6e116c34c8861022a247c391810701e61a3c42280010e5e003c082873904a20964115852d122202a42cb83fb012a13a42a581cd03a1045608a814b00061cdc034871f08b61a3c42287250d7603a439189050e72041425b8732829712d40cc84e9090e0b2c3994115822a000c39b80690e3e116c39286bb02961c84122814c829701a438f80030e6e1c9435d802080e70574000806d00e6071208ac71b00d21c7c08a873300061cdc083845b0e4a1aec09d814b029b03a4391414b80021cbc39c81af00061cdc22d868f0ce609e4434834508d206cc2748b268277000c39b845b029a1a3a08ac0030e6e01a438f8055018e017c27481b90e710416000872f00060722079c71b00d2000c39b871f08b61c9435d80e903821c8a074c08701ab161400f406980061cdc034845b0d1a187c000872f0e360a2c3908551014e1c8c11a827101e60e6c1098066814f026c0e0808c80d301a438d408d81c20354074800d014d01a6000872f00d2000c39b808d0e660414278814b0e460b0c418410580021cbc0828068811b00043978069020a06dc000872f011a01a400187370e4a1aec0a58723043a031408a8720811b000439780030e6e12d425b84bd0e660604394405382760a24029808c806f015401b41a1848603540d041e780022032005c0150015078e1858121077507860448129093d055600088068267055409982668017004c00581dd801a1a4a039c17f00e504ce09981d080970db41b883ba800f012c00340fd81fa001a067c0cf000d075633180068137026c003405d80ba001a0e7c5cb000d073660f800681c7038c00341c983f2001a065c0cb000d031e063800680a7014c00341c7842e001a0e0c26d000d03060608006837f0da400340ef81de001a058c0b1000d05560aa8006837b073400341bb83fa001a05dc0bb000d05ae0b58006826f04dc00341b598d2001a0d9c7f3000d017e02f8006836311b4003417d82fa001a0d7c47d000d06b631780068357195400340918122001a0d1cbe9000d06864b2800683370dbc003418f8ffe001a0c4c951000d061e46b8006830b0834003418383f6001a0bfc4fd000d05d627d800682e30b4c0034165908e001a0b1c219000d01c6038800682c3140c003415f8a0a001a0aec2c9000d052e1608006827f06c4003413d8346001a099c1bb000d04c60df8006825706bc0034127858e001a064c2cd000d02c623c820080a3133c028407987be1c041e9879b07b61e5439f8059820e03240eb8061016201ec02c827c809706f4070830900f21d840ff8b530096127a07ec0e1059e235c01a8266813300cc37f40798a8a249c03c4093804e1e0a044c1bd000d011e35b870503c20224049871901fa1c0c09386ff013205dc02341278052021c33040fd81261c6402380290ac2078453886db1705024e0498028808f00a40238719012702241304047800e011c2c5870303de15dc014808900621c4c0f080bd0e1212ec2b1868d10d61c1435b80870dfe16d4315861f14d61bec31780fd0e01021e0a282b0808f078409080890052021c38981270dfe19840038137008e024a093c0870e26049c094c501000d049e0f080f702130b3c0034087811207bc01484b70ac6001c04382cf05a60b2437f80938df205143814087800e00a425b80930e0602240f780290ac61a3431581e101ee13f409085cb009221ac2c285b5087e18cc095868f0ce6021c084409383c2001c07b84fd0242172c02482a703be024c04481ef005212dc2b1869903c21adc38286fb04da029c15986fe823b15e46098028821f29dc0034109824203dc2e584e909fa012424582f3056d03fe130802881ef04842d640dd800619843c540d181ca034c33f40cf812205ec060867f01a6038a042c085057e020a050c0a101d502960d5800680972ecc1c18549073e0e741b8804a813b051c140408f8366001a032c78709761df2019c10d00061e2c1ef83d907c21e0c3be809d020e01940908b0711e602f41cd83c510e22c7c10182910066023c4408142813b000c3c5878d0a9e0f7c1ec878307c21df40b9871f02f62cbc3c3809d09e206e204ec003096e1e2a03fc0dd022a09ba00ec00f003901b64d7800680d322a443781b504ea1a02033c39b00d9011e018817512b5010605481508073157c01c402d8b1600c43da40238afa0ffc2eb4019820e01a2003c02900461d6c0008769000e00b43b680190eba1d7c36180410eb212dc01040078d86008c3ad8029005a1db400387730ebe0aec38e402d80021da4011875b005a1d8c01480070ee6154403f8130805b00043b48047005a1c74031c17b165d) (ReplayFast.packedGroup 6 0x4840148751004a011c347867302e615840a68a7f078612dc602400b80220094023802b00e615042c385890016079421983c102e60532039c025008e00a4084802b0ac205cc02782c4806f08a40154025805600940908204804b052c01540118eae0044014854f00e61594346886b0c56187c37a802b00f60a5c07080810f4a00dc0f8860b019a1eec11f802480f700ac008871902f205cc04a814d07360f04017806501410046008802a809b06943374011802201340a6871902f206ea039c029096e206a008c173009a1c62004c0290ac2043415282a1001a00240e087768013000400f800d021a00a42a7856103b20024008809d0abe091c153858500e60a9401980dd0d1a047c435878d0b6605cc2858083073601d40f48279150e065c0c1806302be010c0b240738002007c0bc817300e305340dd406f832a06340c8860480d3036c04a83bc807300e42fe4067909a20ea025c39b009602fa02bc39b0436015c037816903be0852032c0c900d1018e0b8806880a70394034404f886e01a2022c0d300d1010e03880688083154c033403f940e052201bc5530185009614a82b8803b010c014401b80ca064a00bc3e1002d00360148179003a01542b3801b0002007c006817300d200940bd86f50fb200fc06a87ba804b000400f810d004a00ea00dc17902e6000400f801d00aa159c34c88610d1e211401b801b039213b429689110b2e13d412d401d8002007c00e800d82e601a4000801f021a00340bc804f045e014c0b8803b008a02f42c480491636057c02081aa80a7044c37a87d901aa072a027c17300d2000400f800d022605e40bd804f0f7600fe0938091007e02ec060869a809f00340bc8001003e043401d804f017a1b3c3d38b1b0f56072c03981410d1e14c411882330ce62eac2e381da801b05e4029800d1035014e000801f021a00ec05e802d0fca0f84080400d82e601a4000801f02f600343da81270122034405d80c10cfd013e000801f021a162c01dc02900a6011c03184e9073a013c25b81cb0d1a1a64347861f10c21774339898b0fc201cc01e81d300f600ec05481de80f710841ce83e1002e0adc324823b050501ce0e5869910c202ac0b3404f8052014c210804700c604a41ce81af03be03440398171009e1ed2039c0a903d62c6c0e9806e80c7032c0d7405380a6009c034405d8866073a029c0cb03620412027c0910272034c072827e808b161c0bf8865005500fe07280d30d3500f601e803f04e61b2a021c54f142500ae000801f803e00a42a7865d0052007c2bc854f1051009e0b98046803f009c014856114e2018c027801f0f6201ec3c1874d013601740868a4d101a06b4095817d02ba162c03982b50d8a041c10183a118d60e941fc80ed014600ac1e7816d008a010c029407b804e018c02780290ac2201c3e286e1049e29c403d8069016e02d203dc80d003e1ec43a68063009e201c01481cb0d32218403d80930dc21f1403e815d037e1b1409c80a9016b00a40e5869910c2076c055815b04b1024e0ae804f0b16066409e813f012e09340498069026a0af40c281528127093c05b825880fb05742c5817f0b5901ee1278063009e007c3d880b51019009e031804f0052201c00f87b1101a009c04981cb0d32218403d807d016b0ad4113817d016e2ce203ec80d003e1ec40ae81c480f7018c0bc804e80c71d34406801f0f6200a42b081b5026e023c0be8a710569007e406801f0e9a017c027401f901a00a42c2854f0f8a1b843a6805f100e12dc2b2868d003e187c315878303b606b430580cd00f900de00087c502261f3401b801d87c2005c184801c806f06bc00087c502f201542b3868d006e043c3d3403780aa15fc1178a6680472bb42cb401b8002008c2be805501b200dc03185d70ace1a3400d807b01721a6443083e7068205bc0ed829b167a1f2c54c401b868215f402a80d9006e018c2b3869910c202ac2ee8a7504b220ec01d82310b86006c08b816f01f501ee05a86e080c705cc034802307c2005c000806302221d340d3879a806f008c01b81ae804701541ef8022806f055401b87b5019e0f8c0aa8b1b02f6259c03d80d101c619fa067c3e300aa1594347884516a218dc0348127019d00de0d7800d82aa003401b879e801b015437487cd005203a42b2817900f62c6c0bd823b12ce0032080c6e90f9a03e601480e90cc100de2bf80550dd21f3401b81110ace00a2042c147020e04f40c5808481d70ef4579813281cf0e740d483bc8143055c0344039884601a200bc3df0c9e06e4086864f00720434080864f021a005c01cc09901ce06ba00bc0a10fd603e4327839b07be005c3f2847300720eec05a811b0f5608bc4248151106612d4352883109d224ac3a34017849e03e40048011021a005c327847b06320f0c05480eb03961a64430884901221eaa07cc64f073603e40d740a1802e0434327839b07be048405f88f30c920eec01880a10f2a157c1478039071e067c10183a481430f7c327810d002e048405f8119073602840968111013102860188121021a11cc05041198062193c086839b0286309c04c8039020304444bf40178c9e0e6c1ef819d02020eec1b2801681cf039c479410187be153c21f864f073604640ce81010fd62c6c02585650d1a21ac50981b30f5504061ef854f0c9e0e6c08c81010fc9)) (q (ReplayFast.packedGroup 6 0x4ec0cc806100ee07440028056800f1de4003400b80161f543c8854f0e861f642bc82e905ce000411b8779045a1904011861309d225c40cc80448003000c000400d873a074401a81d900c202c400a400180021c1400680010e0a00943bc4001800200dc023800d0023003c0048031003200d412381d900c202c400881d28033003c038806d0012157c0e886870492014200bc249051e091400e8af10065000600c8705002e00043ec400980e201b4004807a803300dc0238001801e00c40008074801301c40188109001216b414183b9030d005e00c87050faa1e442a882e905ce15e400b819900421de41168aff12e100860958742802f15e43c885510082005c2b3868f108a1d0c42e80448033164c005c007005200643d286f50016008200cc037000e00e400c802d003200a40208795097a2f7c274806f0e7d006601f822d001e009c00c804901ce13a40548067120900fe01f8028807300a401c807901fd00e601b8007045a009c0bb80db0052003c01c8019007f12d40f94037800e0034023402d80e61cfa013c19900c201dc0e8861707f6216414183ba8033009c01f8036800f000c0038019005a1d5c2af828b00a500b602d8047005a00a2004c1a1001101ee0f0800880ef04c40044073811e0022038c1290011017e02f800880df031c004406d839a0022032c1b500110186052800880bb03cc004405797660022029c07f0011014603b8008809b0a34004403180620022025c23d001101261658008808b09ec004400f801e0022021c09f0011010610f8008800b0014004403f82d6002201dc0ad001100de1878008806b066c0044033964a0022017c1750011009e24e8008803f0584004401d893e002200dc30900110066003878d0032020439e40198132006a003c01d000e1e3438c82370ead001e0048019003a011c07081a3000e08dc39f802700e200a435f801f0e81009e014854f023e095c2b34019803a1bfc01380190efa1cf40048193018e13a40e14027801205dc06d873d00720754063401d803a1e34012c1730049007600e8028804b05340868065004e009200ec01d005b047c00486610116005a013c009036e00041334025801202240a6806514fd0076019801b823e037200cc009047a0a3404581d4801300640928008803300643c3800d0e26006c3cf80810ea1006e00c8787005600a400687130f9a1ba40108b1b00b21d4200cc75102560064032801b0756099c000871280331d4409581550006206400485930dd200743da80250032081c07081730e25009600e87b50ea20554004800310321f3437484b5004a007c3cf402582560a2c103804d0119007e2bf811502b21aa200ec751014e055200dc14d02a900461ce8a3a80030044000801f02f206e200cc81b0f9a03143cf40118022090c1208001003e04340ee85490c9100460b980190b26000400f804f00c6004200cc00d006603743c6801900361ddc00e89290ee9007636382390325006e126824b0d0d0066000801f0a9205cc0bc80950c9100460798008801712f43f58757096e206c00580510055002e25e87eb0eae12dc40d871903ce003410f81b70f190026005800910361e34006871900521bd43ec801100421e94009c0810ead004625b80288013002c00880290a9e004c00d85650d1a21ac01585610032013c00e87770b0a16cc031850b004a00b42d68a710a86150429b8a87004e01a40218053008a011c3438009008202143ba806f02c5009600c802b009e012a00ec02b0032013c2c58123009616b200cc0290026006c0158561003229c4090801d0b16057402b805d18b2012200ec0290a9e1594346862b0c3e1b1c3bb8173053e011c39e860b010203343ba40198052153c2b2868d10d600943bb801d02ee10fc090820e802700a42b0802b0032004c37487cd0fca0f6c07c87b514e20092009c019002600aa016c5a90b5e2c2c2c384330091004e014854f0ac22c24538802500da013c03181bd0b56063c2d78b0b0b0e025c0af8012804b05740124019801a011c014854f0056048458d8565003200b4017806d0b160182017c121006e1504034402d80560034023810b0242025c06f80f507862bcc01a803f005e015c0c4806d00c50066014854f16361594015800d008e042c09086e90f9a0084043879f0f6a00b4122815d00c2015c02e809701be00fa008c029001600ac0088121017a006401d800d008e042c059809700c3153c0ae81b301de13a40ef82b701520bcc03081c10ea1018625b856502a21a3c2988b5c80770064014802b017a04842a78787096e1594347867302ba06cc02b805d09d201241ce82b703c60bcc142810309150066014802b017a04842a780190dd21f343c387b5007603a408580b30aca025c25a875100c2071a00cc0290a9e12dc2b2868d10d60062036c145015d00de06d806303be03ba00cc0bd073600643bb803b015e01a2008c01102f2011a00cc12f00390046005802b00b21cf400c81d7020e07d2005c011001600ac0a68a7d009e03aa013c04f140e03da005c00b002205dc084802b006e015c024805d0a8603f401340578b0e05fc07b4037805604841a48c58804b162c02e806d161605fc024400b8022002c01b802b004a016402b40258056151c0238179006d002e00880290a9e1d440058b09005602f408480f709d2) (ReplayFast.packedGroup 3 0x2b00060004007807100da00142af8007132200340284007800a0004008805f00e2013403580550aca002400380188013013c031805c800b003c000800900be01c402681810052001c03580050e79001e0008071006205740328a7101ed00160a785650d1a03c430f803d0d322184435862b0e82247c06b81508003000400580130002002c02d800703de00a42af800f000a0054040806b023a13a42b2806d0d321a3c4308845002e2fec006854b007601a400cc1450e8100560008059009a012c00f802f14d1001601480010016016c0f78005010201ac32e4005800e000400d80430082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2331741 : (runProg 6 (evenMask 217) (s2331741,get4 s2331741 0) p2331741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h43 h51 h56 h58 h63 h107 h108 h122 h160
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u160 := negOk (f:=f) (i:=160) (fun eq => h160 ((endpointIff z 31 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have u24 := (R (R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64) u160 160)
  have u16 := (R (R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64) u160 160)
  have u8 := (R u24 (R u16 (R u7 Z342 7) 16) 24)
  have u80 := (R u16 Z758 16)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have good : Claims4 f s2331741 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4128,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1056,Z2335,Z3443⟩,⟨(R u71 Z322 71),Z1389,Z2547,Z3830⟩,⟨Z525,Z1732,Z2797,Z3943⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z1988 71) 101),(R u63 (R u57 Z3116 57) 63),Z4024⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4165,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1171 71),Z2361,Z3574⟩,⟨(R u65 Z421 65),(R Z1443 u96 96),(R Z2593 u122 122),Z3874⟩,⟨(R (R Z594 u80 80) u108 108),(R u107 Z1799 107),(R u57 Z2919 57),Z3963⟩,⟨(R (R Z887 u20 20) u22 22),(R u121 (R u107 Z2102 107) 121),Z3192,(R Z4045 u51 51)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z1270 121),(R u63 Z2385 63),Z3653⟩,⟨Z458,Z1531,Z2676,(R Z3900 u20 20)⟩,⟨(R Z651 u69 69),(R u37 Z1882 37),(R u121 Z2940 121),(R Z3983 u20 20)⟩,⟨Z910,(R Z2168 u122 122),(R (R (R Z3315 u96 96) u120 120) u127 127),Z4082⟩⟩,⟨⟨Z187,(R Z1336 u122 122),Z2475,Z3713⟩,⟨Z482,(R (R Z1604 u96 96) u127 127),(R u101 Z2736 101),Z3921⟩,⟨(R u71 Z742 71),(R u37 Z1913 37),Z3052,(R Z4004 u22 22)⟩,⟨Z969,Z2243,Z3351,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4135 u51 51),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1072 u69 69),Z2341,Z3495⟩,⟨(R u71 Z331 71),Z1393,Z2560,Z3841⟩,⟨(R u107 Z538 107),Z1752,(R Z2803 u120 120),Z3948⟩,⟨(R u1 Z827 1),Z2011,(R u121 Z3137 121),(R Z4029 u51 51)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1177 u88 88),Z2367,Z3579⟩,⟨Z440,(R (R Z1469 u30 30) u31 31),Z2641,Z3879⟩,⟨(R (R Z598 u80 80) u108 108),Z1841,(R u57 Z2923 57),Z3968⟩,⟨Z895,Z2124,(R Z3206 u122 122),Z4052⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z1277 121),(R u107 Z2415 107),Z3660⟩,⟨Z462,Z1535,Z2683,Z3904⟩,⟨(R u16 Z656 16),(R u101 Z1891 101),(R u121 Z2944 121),(R Z3988 u20 20)⟩,⟨Z917,(R (R u107 Z2219 107) u108 108),Z3322,Z4089⟩⟩,⟨⟨(R (R (R Z268 u5 5) u8 8) u22 22),(R Z1340 u122 122),Z2488,Z3756⟩,⟨Z486,(R u37 (R u1 Z1678 1) 37),Z2753,Z3927⟩,⟨(R u71 Z749 71),(R u101 Z1934 101),(R (R Z3076 u28 28) u58 58),(R Z4008 u22 22)⟩,⟨Z1011,(R u37 Z2285 37),Z3384,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4148 u51 51),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1121,Z2347,Z3524⟩,⟨(R (R Z386 u80 80) u88 88),Z1428,(R Z2566 u58 58),Z3860⟩,⟨(R u16 Z553 16),Z1756,(R (R Z2856 u120 120) u127 127),Z3953⟩,⟨(R u65 Z849 65),Z2055,(R Z3155 u127 127),Z4036⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1244 57),Z2371,Z3596⟩,⟨Z447,Z1487,Z2645,Z3883⟩,⟨(R Z621 u5 5),Z1850,(R u57 Z2927 57),Z3973⟩,⟨Z902,(R Z2140 u58 58),(R (R u63 Z3232 63) u64 64),Z4056⟩⟩,⟨⟨Z178,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u16 Z2442 16),Z3670⟩,⟨Z472,Z1545,Z2693,Z3908⟩,⟨(R Z701 u80 80),(R u101 Z1898 101),(R u57 Z3003 57),(R Z3993 u20 20)⟩,⟨Z947,Z2234,Z3326,(R Z4093 u51 51)⟩⟩,⟨⟨Z293,(R (R Z1364 u28 28) u31 31),(R u121 Z2519 121),Z3763⟩,⟨Z491,(R u101 (R u65 Z1704 65) 101),(R u56 Z2764 56),Z3933⟩,⟨(R u32 (R u16 Z768 16) 32),(R u101 Z1939 101),(R (R Z3101 u108 108) u122 122),(R Z4014 u22 22)⟩,⟨Z1020,(R u101 Z2311 101),Z3390,Z4118⟩⟩⟩,⟨⟨⟨⟨Z35,Z4155,Z35,Z35⟩,Z1127,Z2353,Z3568⟩,⟨(R u1 Z396 1),Z1435,(R Z2589 u122 122),Z3864⟩,⟨Z575,Z1761,(R u56 (R u24 Z2869 24) 56),Z3958⟩,⟨Z864,(R u57 Z2074 57),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4040⟩⟩,⟨⟨Z88,(R u57 Z1251 57),Z2375,Z3635⟩,⟨Z454,Z1496,(R u56 Z2659 56),Z3896⟩,⟨Z635,(R Z1869 u108 108),(R u121 Z2936 121),Z3978⟩,⟨Z906,Z2161,(R (R u63 (R Z3236 u31 31) 63) u64 64),Z4062⟩⟩,⟨⟨Z182,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2456 u64 64),Z3707⟩,⟨Z478,Z1591,(R u37 Z2710 37),Z3917⟩,⟨(R u16 (R u7 Z707 7) 16),Z1905,(R u121 Z3029 121),(R Z3999 u22 22)⟩,⟨Z958,Z2239,Z3333,Z4099⟩⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u8 8) u23 23),Z1372,(R u121 Z2532 121),Z3823⟩,⟨(R Z515 u43 43),Z1726,Z2784,Z3939⟩,⟨(R u32 (R u16 Z777 16) 32),(R u37 (R u7 Z1962 7) 37),(R u63 (R u57 Z3106 57) 63),Z4020⟩,⟨(R (R (R Z1046 u5 5) u22 22) u23 23),Z2325,Z3425,(R Z4122 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4129,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1058,Z2336,Z3446⟩,⟨(R u71 Z327 71),Z1390,Z2548,Z3833⟩,⟨(R u107 Z526 107),Z1734,Z2798,Z3944⟩,⟨(R u1 Z819 1),(R u101 (R u71 Z1997 71) 101),(R u63 (R u57 Z3117 57) 63),Z4025⟩⟩,⟨⟨(R u1 Z45 1),(R u71 Z1172 71),Z2362,Z3575⟩,⟨(R u65 Z424 65),(R Z1445 u96 96),Z2623,Z3875⟩,⟨(R (R Z595 u80 80) u108 108),Z1814,(R u57 Z2920 57),Z3964⟩,⟨Z891,(R u121 (R u107 Z2106 107) 121),Z3198,Z4047⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1271 121),(R u63 Z2392 63),Z3654⟩,⟨Z459,Z1532,Z2677,(R Z3901 u22 22)⟩,⟨Z652,(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),(R Z3985 u20 20)⟩,⟨Z912,(R (R Z2169 u108 108) u122 122),Z3317,Z4084⟩⟩,⟨⟨Z188,(R Z1337 u122 122),(R (R Z2483 u80 80) u108 108),Z3715⟩,⟨Z483,(R u37 (R u1 Z1666 1) 37),(R u101 Z2738 101),Z3922⟩,⟨(R u71 Z745 71),Z1931,(R (R Z3073 u58 58) u64 64),(R Z4005 u22 22)⟩,⟨Z998,Z2276,Z3352,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4137,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1075 u69 69),Z2342,Z3501⟩,⟨(R u71 Z332 71),Z1422,(R Z2562 u58 58),Z3854⟩,⟨Z540,Z1753,Z2806,Z3949⟩,⟨(R u65 Z840 65),(R u56 Z2025 56),(R u121 Z3138 121),Z4031⟩⟩,⟨⟨(R u65 Z66 65),Z1235,Z2368,Z3589⟩,⟨Z443,(R (R Z1470 u30 30) u31 31),Z2642,Z3880⟩,⟨Z599,Z1842,(R u57 Z2924 57),Z3969⟩,⟨Z897,Z2126,(R Z3207 u122 122),Z4053⟩⟩,⟨⟨Z141,(R u121 Z1279 121),(R Z2432 u127 127),Z3663⟩,⟨Z467,Z1536,Z2687,Z3905⟩,⟨Z659,(R u101 Z1892 101),(R (R u121 Z2945 121) u122 122),(R Z3989 u20 20)⟩,⟨(R (R (R Z940 u20 20) u23 23) u51 51),(R (R u107 Z2220 107) u108 108),Z3323,Z4090⟩⟩,⟨⟨Z287,Z1341,(R u57 Z2493 57),Z3757⟩,⟨Z487,(R u101 (R u65 Z1692 65) 101),(R u56 Z2754 56),Z3928⟩,⟨(R u71 Z751 71),(R u101 Z1936 101),(R (R (R Z3078 u28 28) u58 58) u64 64),(R Z4010 u22 22)⟩,⟨(R Z1017 u88 88),(R u37 Z2291 37),Z3385,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4150,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1123 u88 88),Z2348,Z3563⟩,⟨Z387,Z1429,(R Z2567 u58 58),Z3861⟩,⟨(R u16 Z557 16),Z1758,(R u56 Z2860 56),Z3954⟩,⟨(R u65 Z853 65),(R Z2060 u120 120),Z3158,Z4037⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1245 57),Z2372,Z3613⟩,⟨Z450,Z1489,Z2646,Z3885⟩,⟨Z628,Z1854,(R u57 Z2928 57),Z3974⟩,⟨Z903,(R Z2141 u58 58),(R (R u63 (R Z3233 u31 31) 63) u64 64),Z4058⟩⟩,⟨⟨Z179,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u16 Z2444 16),Z3674⟩,⟨Z473,Z1546,(R Z2696 u120 120),Z3913⟩,⟨(R Z702 u80 80),(R u101 Z1899 101),(R u63 (R u57 Z3012 57) 63),(R (R Z3994 u20 20) u51 51)⟩,⟨Z948,Z2235,Z3327,(R Z4094 u51 51)⟩⟩,⟨⟨(R Z295 u69 69),(R Z1365 u28 28),(R u121 Z2523 121),Z3776⟩,⟨Z493,Z1712,(R u56 Z2765 56),Z3934⟩,⟨(R u32 (R u16 Z770 16) 32),(R u101 Z1940 101),(R (R Z3102 u108 108) u122 122),(R Z4015 u22 22)⟩,⟨(R Z1021 u88 88),(R u101 Z2313 101),Z3412,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4156,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1128 u88 88),Z2356,Z3569⟩,⟨(R u1 Z398 1),Z1436,Z2590,Z3866⟩,⟨Z580,Z1763,(R u56 (R u24 Z2872 24) 56),(R Z3960 u20 20)⟩,⟨Z873,(R u121 (R u107 Z2093 107) 121),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4041⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z1253 57),Z2376,Z3644⟩,⟨Z455,Z1497,Z2661,Z3897⟩,⟨Z641,(R u37 Z1873 37),(R u121 Z2937 121),(R (R Z3980 u20 20) u22 22)⟩,⟨Z907,(R (R Z2164 u108 108) u122 122),Z3302,Z4063⟩⟩,⟨⟨Z183,Z1319,Z2463,Z3708⟩,⟨Z479,(R (R Z1601 u96 96) u127 127),(R u37 Z2716 37),Z3918⟩,⟨(R u16 (R u7 Z710 7) 16),(R u37 Z1906 37),(R u121 (R u107 Z3039 107) 121),(R Z4000 u22 22)⟩,⟨Z961,Z2240,Z3337,Z4100⟩⟩,⟨⟨(R u71 Z319 71),Z1375,Z2541,Z3826⟩,⟨(R Z519 u43 43),Z1727,Z2786,(R Z3940 u20 20)⟩,⟨(R u16 (R Z780 u8 8) 16),(R u37 (R u7 Z1971 7) 37),(R u57 Z3110 57),Z4021⟩,⟨Z1050,Z2329,Z3427,(R Z4123 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4133,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1060,Z2339,Z3469⟩,⟨(R u71 Z328 71),Z1391,Z2551,Z3835⟩,⟨(R u107 Z529 107),Z1749,Z2799,Z3946⟩,⟨(R u1 Z821 1),(R u101 (R u71 Z1999 71) 101),(R u63 (R u57 Z3118 57) 63),Z4027⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z1174 71),Z2365,Z3577⟩,⟨(R u65 Z431 65),(R Z1446 u96 96),Z2630,Z3876⟩,⟨(R Z596 u108 108),Z1818,(R u57 Z2921 57),Z3966⟩,⟨Z892,(R u121 Z2109 121),Z3199,Z4048⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1274 121),(R Z2404 u43 43),Z3656⟩,⟨Z460,Z1533,Z2681,(R Z3902 u22 22)⟩,⟨(R u16 Z653 16),(R u101 Z1889 101),(R u121 Z2942 121),(R Z3986 u20 20)⟩,⟨Z913,(R (R u107 Z2217 107) u108 108),Z3319,Z4085⟩⟩,⟨⟨Z189,(R Z1338 u122 122),(R (R Z2484 u80 80) u108 108),Z3746⟩,⟨Z484,(R u37 (R u1 Z1672 1) 37),(R u101 Z2742 101),Z3925⟩,⟨(R u71 Z746 71),(R u101 Z1932 101),(R (R (R Z3074 u28 28) u58 58) u64 64),(R Z4006 u22 22)⟩,⟨Z1004,(R u37 Z2278 37),Z3372,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4138,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1108,Z2345,Z3505⟩,⟨(R u71 (R Z333 u69 69) 71),Z1423,(R Z2563 u58 58),Z3858⟩,⟨Z546,Z1754,(R u63 (R u56 Z2808 56) 63),Z3950⟩,⟨(R u65 Z843 65),(R u56 Z2028 56),(R u121 Z3149 121),Z4032⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1239 57),Z2369,Z3591⟩,⟨Z444,(R Z1473 u31 31),Z2643,Z3881⟩,⟨Z605,Z1844,(R u57 Z2925 57),Z3970⟩,⟨Z899,Z2130,(R Z3209 u122 122),Z4054⟩⟩,⟨⟨Z156,(R u121 Z1280 121),Z2435,Z3665⟩,⟨Z469,Z1543,Z2688,Z3906⟩,⟨Z685,(R u101 Z1895 101),Z2999,(R Z3990 u20 20)⟩,⟨Z944,(R (R u107 Z2221 107) u108 108),Z3324,Z4091⟩⟩,⟨⟨Z288,(R (R Z1362 u28 28) u31 31),(R u57 Z2497 57),Z3759⟩,⟨Z488,(R u101 (R u65 Z1698 65) 101),(R u56 Z2755 56),(R Z3929 u51 51)⟩,⟨(R u32 (R u16 Z761 16) 32),(R u101 Z1937 101),(R (R Z3099 u108 108) u122 122),(R Z4011 u22 22)⟩,⟨(R Z1018 u88 88),(R u101 Z2304 101),Z3386,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4151,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1124 u88 88),Z2349,Z3564⟩,⟨(R u1 Z389 1),Z1430,Z2579,Z3862⟩,⟨(R u16 Z559 16),Z1759,(R u56 (R u24 Z2863 24) 56),(R Z3955 u51 51)⟩,⟨(R u65 Z856 65),Z2064,(R (R Z3179 u58 58) u64 64),Z4038⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1248 57),Z2373,Z3620⟩,⟨Z452,Z1494,Z2647,Z3886⟩,⟨Z631,(R Z1865 u108 108),(R (R u57 Z2929 57) u58 58),(R Z3975 u51 51)⟩,⟨Z904,(R Z2142 u58 58),(R (R u63 (R Z3234 u31 31) 63) u64 64),Z4059⟩⟩,⟨⟨Z180,(R (R Z1312 u28 28) u58 58),(R u16 Z2448 16),Z3675⟩,⟨Z476,(R Z1548 u96 96),(R Z2699 u120 120),Z3914⟩,⟨Z703,(R u101 Z1901 101),(R u121 Z3027 121),(R Z3996 u20 20)⟩,⟨Z950,Z2237,Z3328,Z4097⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1366 u28 28) u31 31),(R u121 Z2525 121),Z3778⟩,⟨Z496,Z1723,(R u56 Z2767 56),Z3935⟩,⟨(R u16 Z771 16),(R u101 Z1941 101),(R (R Z3104 u108 108) u122 122),Z4017⟩,⟨(R Z1022 u88 88),(R u101 Z2316 101),Z3417,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4159 u51 51),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1167 71),Z2358,Z3570⟩,⟨(R u65 Z415 65),Z1440,(R Z2591 u122 122),Z3868⟩,⟨Z586,Z1765,(R u56 (R u24 Z2875 24) 56),(R Z3961 u22 22)⟩,⟨Z884,(R u121 Z2096 121),Z3186,Z4043⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z1265 121),Z2379,Z3651⟩,⟨Z456,Z1498,(R u56 Z2664 56),Z3898⟩,⟨Z644,(R u37 Z1879 37),(R u121 Z2938 121),(R Z3981 u20 20)⟩,⟨Z908,(R (R Z2166 u108 108) u122 122),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4080⟩⟩,⟨⟨Z184,Z1326,Z2464,Z3710⟩,⟨Z480,(R (R Z1602 u96 96) u127 127),(R u101 Z2729 101),Z3919⟩,⟨(R u16 (R u7 Z714 7) 16),(R u37 Z1910 37),(R u121 Z3040 121),(R Z4001 u22 22)⟩,⟨Z964,Z2241,Z3339,Z4103⟩⟩,⟨⟨(R u71 Z320 71),Z1384,Z2542,Z3828⟩,⟨Z522,Z1728,Z2788,(R Z3941 u22 22)⟩,⟨Z811,(R u37 (R u7 Z1973 7) 37),(R u57 Z3111 57),Z4022⟩,⟨Z1051,Z2330,Z3428,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4134,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1067,Z2340,Z3488⟩,⟨(R u71 Z330 71),Z1392,Z2554,Z3837⟩,⟨(R u107 Z535 107),Z1751,(R Z2802 u120 120),Z3947⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z2000 71) 101),(R u121 Z3136 121),Z4028⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1175 71),Z2366,Z3578⟩,⟨Z436,Z1447,Z2636,Z3877⟩,⟨(R (R Z597 u80 80) u108 108),Z1839,(R u57 Z2922 57),Z3967⟩,⟨Z894,Z2117,(R Z3205 u122 122),Z4051⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z1276 121),(R u107 Z2409 107),Z3658⟩,⟨Z461,Z1534,Z2682,Z3903⟩,⟨(R u16 Z654 16),(R u101 Z1890 101),(R u121 Z2943 121),(R Z3987 u20 20)⟩,⟨Z916,(R (R u107 Z2218 107) u108 108),Z3321,Z4086⟩⟩,⟨⟨Z190,(R Z1339 u122 122),(R (R Z2487 u80 80) u108 108),Z3755⟩,⟨Z485,(R u37 (R u1 Z1677 1) 37),Z2748,Z3926⟩,⟨(R u71 Z748 71),(R u101 Z1933 101),(R (R (R Z3075 u28 28) u58 58) u64 64),(R Z4007 u22 22)⟩,⟨Z1006,(R u37 Z2281 37),Z3382,(R Z4109 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4147,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1112,Z2346,Z3519⟩,⟨(R u71 Z367 71),Z1424,(R Z2565 u58 58),Z3859⟩,⟨(R u16 Z547 16),Z1755,Z2845,Z3951⟩,⟨(R u65 Z847 65),Z2048,(R u121 Z3150 121),Z4034⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1242 57),Z2370,Z3593⟩,⟨Z446,Z1475,Z2644,Z3882⟩,⟨Z609,Z1847,(R u57 Z2926 57),Z3971⟩,⟨Z901,(R Z2138 u58 58),(R Z3210 u122 122),Z4055⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z1288,(R u16 Z2439 16),Z3666⟩,⟨Z470,Z1544,Z2689,Z3907⟩,⟨(R Z699 u80 80),(R u101 Z1896 101),(R u63 (R u57 Z3000 57) 63),(R Z3992 u20 20)⟩,⟨Z945,(R u107 Z2222 107),Z3325,Z4092⟩⟩,⟨⟨Z290,(R (R Z1363 u28 28) u31 31),(R u121 Z2516 121),Z3762⟩,⟨Z490,(R u101 (R u65 Z1703 65) 101),Z2758,(R Z3930 u51 51)⟩,⟨(R u32 (R u16 Z764 16) 32),(R u101 Z1938 101),(R Z3100 u122 122),(R (R Z4012 u22 22) u51 51)⟩,⟨(R Z1019 u88 88),(R u101 Z2307 101),Z3388,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4153 u51 51),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1126 u88 88),Z2351,Z3566⟩,⟨(R u1 Z392 1),Z1434,(R Z2588 u122 122),Z3863⟩,⟨(R Z570 u28 28),Z1760,(R u56 (R u24 Z2866 24) 56),Z3957⟩,⟨Z859,(R u57 Z2070 57),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4039⟩⟩,⟨⟨Z87,(R u57 Z1250 57),Z2374,Z3632⟩,⟨Z453,Z1495,(R u56 Z2658 56),Z3895⟩,⟨Z632,(R Z1868 u108 108),(R u121 Z2935 121),Z3977⟩,⟨Z905,(R Z2143 u58 58),(R (R u63 (R Z3235 u31 31) 63) u64 64),(R Z4060 u51 51)⟩⟩,⟨⟨Z181,(R (R Z1313 u30 30) u58 58),(R u16 Z2453 16),Z3677⟩,⟨Z477,Z1590,(R u37 Z2703 37),Z3916⟩,⟨(R Z704 u80 80),(R u101 (R Z1904 u69 69) 101),(R u121 (R u107 Z3028 107) 121),(R Z3997 u20 20)⟩,⟨Z952,Z2238,Z3331,Z4098⟩⟩,⟨⟨(R u7 Z315 7),Z1369,(R u121 Z2529 121),Z3780⟩,⟨Z499,Z1724,Z2770,Z3936⟩,⟨(R u32 (R u16 Z774 16) 32),Z1958,Z3105,Z4018⟩,⟨Z1023,(R u101 Z2317 101),Z3424,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4160 u51 51),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1169 71),Z2359,Z3572⟩,⟨(R u65 Z418 65),(R Z1441 u96 96),(R Z2592 u122 122),Z3873⟩,⟨(R Z593 u80 80),(R (R Z1791 u43 43) u51 51),(R (R u56 Z2880 56) u64 64),Z3962⟩,⟨(R (R Z885 u20 20) u22 22),(R u121 Z2100 121),Z3187,Z4044⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z1268 121),Z2382,Z3652⟩,⟨Z457,Z1499,Z2675,(R Z3899 u20 20)⟩,⟨(R Z647 u69 69),(R u37 Z1880 37),(R u121 Z2939 121),(R Z3982 u20 20)⟩,⟨Z909,(R (R Z2167 u108 108) u122 122),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4081⟩⟩,⟨⟨Z185,Z1328,Z2469,Z3712⟩,⟨Z481,(R (R Z1603 u96 96) u127 127),(R u101 Z2732 101),Z3920⟩,⟨(R u7 Z723 7),(R u37 Z1911 37),(R u121 (R u107 Z3041 107) 121),(R Z4003 u22 22)⟩,⟨Z966,Z2242,Z3341,Z4104⟩⟩,⟨⟨(R u71 Z321 71),Z1388,Z2545,Z3829⟩,⟨(R u107 Z523 107),Z1729,Z2796,Z3942⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1974 7) 37),(R u57 Z3112 57),Z4023⟩,⟨Z1054,Z2332,Z3439,Z4127⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2331741 ok2331741)
