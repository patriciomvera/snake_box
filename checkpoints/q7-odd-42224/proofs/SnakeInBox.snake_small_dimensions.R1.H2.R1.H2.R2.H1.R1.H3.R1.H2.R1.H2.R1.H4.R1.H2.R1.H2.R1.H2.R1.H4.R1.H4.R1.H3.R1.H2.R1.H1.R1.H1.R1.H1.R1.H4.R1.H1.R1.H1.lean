import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2451869 : Store4 := (node (node (node (node (node (lf 155653) (lf 97318121824393) (lf 7315628109) (lf 17114833147)) (node (lf 10805715081) (lf 35737416605737) (lf 139103322218715) (lf 3277083)) (node (lf 1269787) (lf 1531963) (lf 1099004218327990436) (lf 3359079)) (node (lf 123705863938201) (lf 106115691405495) (lf 140203773485231) (lf 138550948364346))) (node (node (lf 78582687194285503361908741) (lf 102815948431523) (lf 1843409) (lf 1139548161054703804)) (node (lf 1220629) (lf 11879686289) (lf 140202833862875) (lf 3457325)) (node (lf 85835946946058649289785356) (lf 1548349) (lf 7047274597) (lf 3441021)) (node (lf 12013854883) (lf 7084410014100092207262) (lf 1007667) (lf 138553498501216))) (node (node (lf 84122371432581) (lf 103915728511147) (lf 9076798001593970114710) (lf 1148555359906676926)) (node (lf 10256777031044749778962) (lf 12550824099) (lf 12986944728738600452128) (lf 3277119)) (node (lf 6375612447) (lf 68723839311901) (lf 68726792429645) (lf 94568469331996)) (node (lf 95119098552453) (lf 869299194305118368) (lf 1859763) (lf 95119098552453))) (node (node (lf 918820095555379332) (lf 7449468967) (lf 14967087323) (lf 3490053)) (node (lf 48930482233367) (lf 11437512784544503480342) (lf 15504023779) (lf 3457357)) (node (lf 35736342749209) (lf 1564735) (lf 15906480301) (lf 139649252048936)) (node (lf 100617059377319) (lf 14027382981) (lf 16577781975) (lf 100617059377319)))) (node (node (node (lf 1335429) (lf 6789194545579406164104) (lf 15906513101) (lf 17114816747)) (node (lf 14027071633) (lf 11215841098488869093392) (lf 123709890863261) (lf 3473693)) (node (lf 10404369013426501148690) (lf 94905178124558541550665754) (lf 108203214782563847118798918) (lf 3244399)) (node (lf 106113677861009) (lf 106115691372719) (lf 16040960177) (lf 125357211287616))) (node (node (lf 13221568645) (lf 129205167022243) (lf 1522266157846519826) (lf 1139544861982818492)) (node (lf 1677893637) (lf 12953460881) (lf 140202833862815) (lf 3424565)) (node (lf 88521223348365) (lf 68723839311931) (lf 1925227) (lf 3359103)) (node (lf 3020202019) (lf 1581121) (lf 2056437) (lf 3020202019))) (node (node (lf 11342520453) (lf 8707709976289488486564) (lf 6510288921) (lf 3187075)) (node (lf 100615985504407) (lf 169328817618980) (lf 123710025179345) (lf 3440961)) (node (lf 12819112095) (lf 68723570745373) (lf 13429720636300764741676) (lf 1277980)) (node (lf 774711505958748292) (lf 1613893) (lf 2023543) (lf 774711505958748292))) (node (node (lf 148437157003280) (lf 12819243183) (lf 14967070931) (lf 3211535)) (node (lf 10330573011789929414664) (lf 7010591510958326464662) (lf 15504007331) (lf 3277149)) (node (lf 53330676293661) (lf 69823350956091) (lf 139104127393965) (lf 1409068)) (node (lf 127005875298467) (lf 114362498449544) (lf 966760) (lf 127005875298467)))) (node (node (node (lf 872488965) (lf 828759099802173576) (lf 15906611405) (lf 16846119099)) (node (lf 1812111379) (lf 106114751783081) (lf 1008927827197264028) (lf 3260711)) (node (lf 102815008776339) (lf 105015911276699) (lf 135805726941383) (lf 3424627)) (node (lf 8264866511433774596240) (lf 140200686117023) (lf 130857723101360) (lf 1867876))) (node (node (lf 11074183301) (lf 1053944578930204834) (lf 1761367) (lf 14093884496544902398014)) (node (lf 86321931657349) (lf 483379) (lf 1144037465621479582) (lf 3359031)) (node (lf 8117414157133615939732) (lf 33539064438813) (lf 16040960235) (lf 3539327)) (node (lf 2751766533) (lf 1441187619047702560) (lf 2056439) (lf 2751766533))) (node (node (lf 11342651529) (lf 8707709976289488437388) (lf 15101272217) (lf 3252619)) (node (lf 118208171532435) (lf 169328817504276) (lf 1013431976714764496) (lf 3178821)) (node (lf 14966579355) (lf 103916399599773) (lf 139104127639781) (lf 102265856147496)) (node (lf 1368103) (lf 13758931077) (lf 974903) (lf 1368103))) (node (node (lf 11678236816) (lf 16040452267) (lf 9224371956933029675162) (lf 3490065)) (node (lf 119309428072601) (lf 9076653869361651826838) (lf 59930430971941) (lf 3342687)) (node (lf 88521357631641) (lf 69823350956079) (lf 1648378493627318318) (lf 105565330604086)) (node (lf 1035927981531652258) (lf 745549) (lf 2056315) (lf 1035927981531652258)))) (node (node (node (lf 2483134469) (lf 10994736874783114616866) (lf 1712333) (lf 14020088513050138345532)) (node (lf 14161191059) (lf 97318390276241) (lf 69825364451415) (lf 3195179)) (node (lf 18143888236565) (lf 9224227824150620029082) (lf 1108016365720846502) (lf 3219847)) (node (lf 2886000675) (lf 140200551866543) (lf 1007735) (lf 125358687682646))) (node (node (lf 1122313) (lf 26941055082509) (lf 8191327264458147414166) (lf 140203773386943)) (node (lf 30238247673875) (lf 3691405331) (lf 53332690018385) (lf 3522871)) (node (lf 1302559) (lf 4362575901) (lf 9224444023324234498218) (lf 105563317338136)) (node (lf 6778298373) (lf 106115557171361) (lf 2056419) (lf 6778298373))) (node (node (lf 95118293049477) (lf 7449485359) (lf 6241869907) (lf 3350935)) (node (lf 963870386419859607) (lf 65424633159703) (lf 1013431976446263456) (lf 3195211)) (node (lf 8191210140627843104918) (lf 139101174472861) (lf 15906676941) (lf 123156577386536)) (node (lf 10847144907794660253730) (lf 1630279) (lf 7986667575) (lf 10847144907794660253730))) (node (node (lf 3288473609) (lf 8781505959783715651750) (lf 68725987057741) (lf 3408153)) (node (lf 7969822190145161576596) (lf 101717107875993) (lf 125909316706469) (lf 3391845)) (node (lf 123705863954585) (lf 69823216705591) (lf 17114718439) (lf 138550679928886)) (node (lf 10920688686960707141640) (lf 1794253) (lf 8389615675) (lf 10920688686960707141640))))) (node (node (node (node (lf 286725) (lf 101716168335497) (lf 100344827939109294114897932) (lf 16980599019)) (node (lf 11879456905) (lf 26941055115281) (lf 123709890977949) (lf 3326235)) (node (lf 50031738724379) (lf 34638576050203) (lf 1099008066820014244) (lf 3457383)) (node (lf 106113677893777) (lf 106115691405487) (lf 140203773452463) (lf 1572928))) (node (node (lf 9463472261) (lf 129205167038635) (lf 15101206673) (lf 1139548161054572732)) (node (lf 1677893651) (lf 106114751733905) (lf 123710025195679) (lf 3178801)) (node (lf 85837127663781805736230924) (lf 4362575931) (lf 57731273498665) (lf 3473789)) (node (lf 8338730055520019054755) (lf 9371810785588751483038) (lf 811059) (lf 138553766936676))) (node (node (lf 9731907717) (lf 103915460059277) (lf 1777753) (lf 1148553160883421374)) (node (lf 10256777044239291965458) (lf 12550824083) (lf 123710025212121) (lf 3350935)) (node (lf 2080595991) (lf 4094009373) (lf 68726792429613) (lf 100066027552796)) (node (lf 125905692598437) (lf 869299194305052832) (lf 1728691) (lf 125905692598437))) (node (node (lf 918828892453707908) (lf 7449600047) (lf 14832853203) (lf 3547567)) (node (lf 48930482233365) (lf 101717107957927) (lf 15772459235) (lf 3211601)) (node (lf 53330676293663) (lf 35738356244535) (lf 139104127590605) (lf 100067101294636)) (node (lf 127005338443943) (lf 14564237449) (lf 16577781943) (lf 127005338443943)))) (node (node (node (lf 1335443) (lf 828759099802173604) (lf 14832738501) (lf 17114816731)) (node (lf 14027202705) (lf 97318524526761) (lf 139103322218653) (lf 3178785)) (node (lf 102815008792731) (lf 94905178115550791936065562) (lf 108203214782563847118798886) (lf 3285391)) (node (lf 123705863905425) (lf 106115691372703) (lf 16040730801) (lf 138551351017536))) (node (node (lf 10000375941) (lf 837765199746654370) (lf 14698602707) (lf 2089087)) (node (lf 1946329093) (lf 7084346957107568115856) (lf 140202699612375) (lf 3473717)) (node (lf 121506840682637) (lf 4094124077) (lf 7449976939) (lf 3383707)) (node (lf 6778298403) (lf 35738356260913) (lf 2007267) (lf 6778298403))) (node (node (lf 92919001391241) (lf 8707655931444491223180) (lf 15101272279) (lf 3195139)) (node (lf 118208171548823) (lf 169328817618964) (lf 123710025113761) (lf 3506497)) (node (lf 14966595743) (lf 106115557187757) (lf 15906726117) (lf 117658213859356)) (node (lf 1026915284316102818) (lf 178125984538628) (lf 1040503) (lf 1026915284316102818))) (node (node (lf 1302673) (lf 16040468655) (lf 14967070875) (lf 3244303)) (node (lf 101715631349911) (lf 9076653869361651925158) (lf 15772442787) (lf 3211615)) (node (lf 35736342700049) (lf 35738356211759) (lf 9298226494919463764140) (lf 125355869110316)) (node (lf 127005875364007) (lf 118760544960648) (lf 966744) (lf 127005875364007)))) (node (node (node (lf 1409359877) (lf 828759099802157192) (lf 8707854109071898083468) (lf 2072701)) (node (lf 1812127763) (lf 11879702697) (lf 1135028616763637916) (lf 3408169)) (node (lf 120409073868947) (lf 102816351084699) (lf 131407143297191) (lf 3252619)) (node (lf 8265006124671624773776) (lf 105015911309487) (lf 130857723101360) (lf 1884262))) (node (node (lf 13221666949) (lf 1417261) (lf 122610110881943) (lf 14093884496544365527102)) (node (lf 83572884127876) (lf 417827) (lf 1144036915530088606) (lf 3408183)) (node (lf 8117414157133615939724) (lf 68723570860077) (lf 15906726115) (lf 92369177608216)) (node (lf 6778331173) (lf 1441187619047604256) (lf 2023651) (lf 6778331173))) (node (node (lf 756688309946753156) (lf 1433647) (lf 123159866687640) (lf 3285391)) (node (lf 118209782145171) (lf 1499191) (lf 8302034753247350751392) (lf 3342661)) (node (lf 12819095703) (lf 139100906021037) (lf 130307900350637) (lf 105564391079976)) (node (lf 56628003282983) (lf 15369543813) (lf 8523800679) (lf 56628003282983))) (node (node (lf 1187857) (lf 12819226791) (lf 1810525) (lf 3178773)) (node (lf 119309428007049) (lf 9076653868811560468630) (lf 13134568226422340206628) (lf 3490145)) (node (lf 106113677910173) (lf 69823350956063) (lf 16040943847) (lf 1490998)) (node (lf 1384489) (lf 876621) (lf 8523849851) (lf 1384489)))) (node (node (node (lf 2483200005) (lf 10994736881380318601250) (lf 14027432081) (lf 1711436585126035516)) (node (lf 10403111059) (lf 11879686313) (lf 69825364418591) (lf 3260715)) (node (lf 51129505521691) (lf 9224227824150619963546) (lf 1071983720075411622) (lf 3375485)) (node (lf 11208532131) (lf 140200551866527) (lf 974947) (lf 126458199326806))) (node (node (lf 13745036271621) (lf 59926672416805) (lf 9076798002144061571222) (lf 1148555360443678942)) (node (lf 30238650343447) (lf 12550856883) (lf 53332690018337) (lf 3359035)) (node (lf 2214846491) (lf 8389140541) (lf 1941613) (lf 1245208)) (node (lf 95119098552483) (lf 106115557105825) (lf 2056403) (lf 95119098552483))) (node (node (lf 112710479093893) (lf 3154468903) (lf 6241869851) (lf 3416479)) (node (lf 963870386419851410) (lf 11437512784544503578662) (lf 1013430876934635680) (lf 3244363)) (node (lf 1318945) (lf 139100905906333) (lf 15906676909) (lf 125355600674856)) (node (lf 96218610196643) (lf 21878194247) (lf 17114783975) (lf 96218610196643))) (node (node (lf 3288604689) (lf 1450033) (lf 68725987057693) (lf 3490073)) (node (lf 7969822186296669536392) (lf 106115288604825) (lf 1099008066820260036) (lf 3424613)) (node (lf 123708011454623) (lf 69823216705583) (lf 16040911023) (lf 105565599039546)) (node (lf 10920940892388331929636) (lf 1925325) (lf 8523833451) (lf 10920940892388331929636))))) (node (node (node (node (lf 141839281831940) (lf 101716705222821) (lf 14027432133) (lf 16980599003)) (node (lf 14026940553) (lf 35737416605713) (lf 139103053766813) (lf 3391773)) (node (lf 10404224882845128286226) (lf 94902964506261946789871642) (lf 1892455) (lf 3178861)) (node (lf 123705863938193) (lf 106115691405471) (lf 1144045712696983726) (lf 117660629778496))) (node (node (lf 10000343173) (lf 102816082649251) (lf 1712273) (lf 1139548160517701820)) (node (lf 1946329107) (lf 12953460905) (lf 140202833862871) (lf 3375413)) (node (lf 88521223397525) (lf 35738222026797) (lf 7047274537) (lf 3506557)) (node (lf 1351717) (lf 9371810785588483047582) (lf 13651140118577370775602) (lf 139653412798566))) (node (node (lf 92919001325701) (lf 130303739076749) (lf 6510288983) (lf 9408965512754617893054)) (node (lf 100615582834835) (lf 3422855189) (lf 123710025212113) (lf 3375425)) (node (lf 10805829787) (lf 8389107757) (lf 68726792233005) (lf 102265050841116)) (node (lf 125905424130181) (lf 869299194036617376) (lf 9224480056518695862450) (lf 125905424130181))) (node (node (lf 253969) (lf 11879702699) (lf 16846135515) (lf 3383707)) (node (lf 10330320810210796666888) (lf 105015777091735) (lf 15369789603) (lf 3227987)) (node (lf 35736342732825) (lf 35738356244527) (lf 139104127590573) (lf 102266124582956)) (node (lf 127005875314855) (lf 118761216065732) (lf 16577650871) (lf 127005875314855)))) (node (node (node (lf 10872832132) (lf 792726454291169416) (lf 15906480325) (lf 17114816699)) (node (lf 7674638256168252833928) (lf 106114751783085) (lf 139103053652125) (lf 3211559)) (node (lf 102814874558611) (lf 105016045559987) (lf 131407143526599) (lf 3482023)) (node (lf 123708011454617) (lf 140200686117047) (lf 15973843152) (lf 1753174))) (node (node (lf 11074117765) (lf 1053937981860438178) (lf 14430134419) (lf 14093884496544902529118)) (node (lf 10182728842672787832836) (lf 1466419) (lf 122610245099679) (lf 3506485)) (node (lf 6936696433977169445004) (lf 4094124061) (lf 7315742763) (lf 3408255)) (node (lf 3020234789) (lf 11806208975238779502624) (lf 2007251) (lf 3020234789))) (node (node (lf 10268844169) (lf 8707709976289488486540) (lf 123709622509721) (lf 3219847)) (node (lf 118209782161559) (lf 169328146415636) (lf 123709890961569) (lf 3522881)) (node (lf 10671579287) (lf 106115557187741) (lf 16980484331) (lf 138548935098396)) (node (lf 1026915284114751620) (lf 178127595151364) (lf 974951) (lf 1026915284114751620))) (node (node (lf 1433745) (lf 11745452199) (lf 14698569883) (lf 3260687)) (node (lf 101715094462601) (lf 9076653869361651925142) (lf 1876069) (lf 3244383)) (node (lf 53330676293649) (lf 35738356211743) (lf 1957999) (lf 138550008840236)) (node (lf 819750800968704162) (lf 118761216065672) (lf 7919698008) (lf 819750800968704162)))) (node (node (node (lf 2483101701) (lf 1400875) (lf 184724396580940) (lf 1711436586065690684)) (node (lf 10134659219) (lf 12953460911) (lf 1826911) (lf 3457321)) (node (lf 981871590655615122) (lf 7010609527555859234970) (lf 135805189808295) (lf 3449251)) (node (lf 2617548835) (lf 105015911309471) (lf 15973613744) (lf 2064508))) (node (node (lf 13221798021) (lf 26941055131685) (lf 122609976533143) (lf 14093884494345342271550)) (node (lf 85771907383428) (lf 417811) (lf 1843297) (lf 3424567)) (node (lf 8117414155484147122316) (lf 68723570860061) (lf 16846266603) (lf 94568200896536)) (node (lf 3020201989) (lf 1441187618913386528) (lf 2023635) (lf 3020201989))) (node (node (lf 86321394720901) (lf 3288719403) (lf 1794139) (lf 3293443)) (node (lf 118209782210711) (lf 30239992635415) (lf 1013431976714764448) (lf 3342663)) (node (lf 14966579351) (lf 139100906021021) (lf 139104127639725) (lf 1376296)) (node (lf 56628540153895) (lf 125907840311429) (lf 8523800631) (lf 56628540153895))) (node (node (lf 3288473613) (lf 16040452263) (lf 68725987057755) (lf 3211543)) (node (lf 6789122479188201341064) (lf 106115288719529) (lf 13134550210374361710628) (lf 3514795)) (node (lf 123705863954589) (lf 34638576148527) (lf 17114718443) (lf 117659958689846)) (node (lf 57727649128487) (lf 876635) (lf 8389615723) (lf 57727649128487)))) (node (node (node (lf 4630683653) (lf 96218878664867) (lf 15101206733) (lf 139105067180221)) (node (lf 14161207443) (lf 106114751766673) (lf 12913153249393756520478) (lf 3309867)) (node (lf 51129237069845) (lf 9224218816401005428890) (lf 1108012517094375590) (lf 3391869)) (node (lf 11476967587) (lf 140200551833775) (lf 974899) (lf 138552827412566))) (node (node (lf 22541129293829) (lf 90671650296583557193433100) (lf 9076770979996205891734) (lf 1148555360443678910)) (node (lf 47832447000599) (lf 12282388643) (lf 53332555800609) (lf 3391803)) (node (lf 2214846487) (lf 35738221912093) (lf 68726792478821) (lf 117657945423896)) (node (lf 125905424130211) (lf 7121298999747529801888) (lf 2056371) (lf 125905424130211))) (node (node (lf 112711552966797) (lf 7449468971) (lf 6376087635) (lf 3449251)) (node (lf 1253401) (lf 11437512784544503578646) (lf 6913040483) (lf 3260747)) (node (lf 18144022470681) (lf 864795044787617948) (lf 16980484301) (lf 126455112319016)) (node (lf 100616656707747) (lf 15503909063) (lf 17114783959) (lf 100616656707747))) (node (node (lf 82209907429036952849055752) (lf 35737416622125) (lf 68725718491165) (lf 3522841)) (node (lf 7969822190145161576584) (lf 105565532897448) (lf 1099008066820260004) (lf 3457381)) (node (lf 88521223381137) (lf 69823216705567) (lf 17114718383) (lf 1523770)) (node (lf 10920940892388331913224) (lf 1925339) (lf 8523833435) (lf 10920940892388331913224))))) (node (node (node (node (lf 1204357) (lf 97318121808009) (lf 14832771277) (lf 16980598971)) (node (lf 11879587985) (lf 35737416572945) (lf 139103322218701) (lf 3440925)) (node (lf 10404368998033204142098) (lf 94905178124558541550665770) (lf 61029942616103) (lf 3211631)) (node (lf 123708011454621) (lf 140200686117051) (lf 16040960209) (lf 123158187999296))) (node (node (lf 11074084997) (lf 129205167055019) (lf 15101206673) (lf 9335178535360133824700)) (node (lf 1946361877) (lf 11879653521) (lf 123710025162911) (lf 3391797)) (node (lf 121506572230805) (lf 35738222026781) (lf 7047258153) (lf 3539325)) (node (lf 2751766563) (lf 9371806279240076607646) (lf 2023669) (lf 139654889193596))) (node (node (lf 10268778629) (lf 6936768500368374268044) (lf 5973401625) (lf 3162371)) (node (lf 118207768879251) (lf 1387141673934684180) (lf 123710025212065) (lf 3408193)) (node (lf 10805829783) (lf 8389107741) (lf 13429788191944845590604) (lf 105563585773596)) (node (lf 125905692565637) (lf 869298094524989600) (lf 16980549861) (lf 125905692565637))) (node (node (lf 385041) (lf 11879702695) (lf 14832853147) (lf 3162383)) (node (lf 10330573015638421454868) (lf 105015642841255) (lf 15772475619) (lf 3342675)) (node (lf 35736342732817) (lf 35738356244511) (lf 130307497500845) (lf 105564659515436)) (node (lf 127005338427555) (lf 972891882010476680) (lf 7919698008) (lf 127005338427555)))) (node (node (node (lf 1089541) (lf 828755251310133384) (lf 13758931085) (lf 16846250171)) (node (lf 1543675923) (lf 11879702701) (lf 1135030266232520908) (lf 3227943)) (node (lf 120409073885339) (lf 103916399648923) (lf 127008828350631) (lf 3359091)) (node (lf 123708011454609) (lf 140200686117039) (lf 15973843120) (lf 1835104))) (node (node (lf 13221601413) (lf 1053944579064430763) (lf 14698569875) (lf 14093884496544902529086)) (node (lf 86321931657363) (lf 450611) (lf 140202699579551) (lf 3522869)) (node (lf 8117288054694580748428) (lf 8389107771) (lf 7449960491) (lf 3441023)) (node (lf 55528357437477) (lf 1441187619047702576) (lf 2007219) (lf 55528357437477))) (node (node (lf 11342585993) (lf 8707709974640019669132) (lf 14564384921) (lf 3227907)) (node (lf 100615985488019) (lf 1387141673934684180) (lf 123709890896033) (lf 3547567)) (node (lf 12819095707) (lf 139101174472891) (lf 15906726061) (lf 100066832859176)) (node (lf 1026915284316102788) (lf 15369609413) (lf 974935) (lf 1026915284316102788))) (node (node (lf 1433759) (lf 12819226795) (lf 16846119067) (lf 3326223)) (node (lf 88520954912905) (lf 9076626847213796245654) (lf 57731139264549) (lf 3318163)) (node (lf 87046200935750735069642768) (lf 69823350956087) (lf 69826438291503) (lf 102266795671606)) (node (lf 1035923583082487970) (lf 118761216049288) (lf 852056) (lf 1035923583082487970)))) (node (node (node (lf 4630585349) (lf 58827831877675) (lf 15101206733) (lf 1711436586065559612)) (node (lf 10403094675) (lf 106114751766697) (lf 69825498701855) (lf 3522857)) (node (lf 1286173) (lf 9224227824150620029098) (lf 1108016365720846534) (lf 3187075)) (node (lf 2885984291) (lf 140200551866551) (lf 15839396016) (lf 2080894))) (node (node (lf 7231862348606289805445) (lf 59926672416811) (lf 9076798002144061571270) (lf 115457101795695841518534718)) (node (lf 1237015) (lf 3959873587) (lf 53332690051161) (lf 3473719)) (node (lf 8117414157133615890572) (lf 4362575917) (lf 16040943787) (lf 100065759117336)) (node (lf 6778363941) (lf 106115557171377) (lf 2023603) (lf 6778363941))) (node (node (lf 95118293082253) (lf 3288719399) (lf 6376104027) (lf 3326211)) (node (lf 819742003801809042) (lf 34638307581975) (lf 1013431976714698912) (lf 3162443)) (node (lf 14966841503) (lf 139101174472877) (lf 16980484325) (lf 117659019165736)) (node (lf 10846928735012546469922) (lf 125358017388676) (lf 7986798647) (lf 10846928735012546469922))) (node (node (lf 2214731785) (lf 16040583343) (lf 68725718605853) (lf 3277079)) (node (lf 7969714099905612644488) (lf 106115288719513) (lf 13134568224772871192612) (lf 3375461)) (node (lf 106113677910169) (lf 34638576148511) (lf 16040943791) (lf 125356540198966)) (node (lf 57727649128485) (lf 181426532859980) (lf 8389615707) (lf 57727649128485)))) (node (node (node (lf 4630814725) (lf 102816082665643) (lf 14027432081) (lf 1139548161054703836)) (node (lf 7748434236364146507923) (lf 12953460909) (lf 123710025195735) (lf 3440941)) (node (lf 51129237069837) (lf 9224227823600260169882) (lf 1108016365720617126) (lf 3416479)) (node (lf 11476983971) (lf 140200551833759) (lf 1007715) (lf 139652339056726))) (node (node (lf 22541666230281) (lf 90673421238059478307602444) (lf 9076798002144061472918) (lf 1148555360443547838)) (node (lf 10256632915856673923090) (lf 12282388627) (lf 53332287299617) (lf 3522875)) (node (lf 4228128799) (lf 68723839311917) (lf 68726792478765) (lf 125354526933016)) (node (lf 125905692565667) (lf 869299194305118384) (lf 1859795) (lf 125905692565667))) (node (node (lf 774704907479523460) (lf 4228243495) (lf 6376087579) (lf 3482023)) (node (lf 48929945346069) (lf 11437512780695877238806) (lf 7181475939) (lf 3342667)) (node (lf 35736342749213) (lf 1135011022429847708) (lf 16980484269) (lf 138549740404776)) (node (lf 127004935774371) (lf 15436792007) (lf 17114783927) (lf 127004935774371))) (node (node (lf 10805715085) (lf 35737416622121) (lf 12839366271999406604316) (lf 3195163)) (node (lf 7969822190145161560200) (lf 101717040758936) (lf 1062975421309026468) (lf 3539301)) (node (lf 106113677893785) (lf 96114251527134608856825886) (lf 140203773485287) (lf 117660227125306)) (node (lf 97318121824421) (lf 15705260236) (lf 8523833403) (lf 97318121824421))))))
set_option maxRecDepth 524288 in
private def p2451869 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ec41d86b1828a025c038800d051606ec358483b86320c740a4883a847b0ce4090823d05a1214e1aa8622847f03f407d8171025202bc038800d044a0a2c0dd8246847b1ef43434101807a04043aa421b847a08fc296821a90a3180c427c60507fd0406080803b0e75040e2e882c6820304040818825816e00e44268801104a1d22426c44f100a21162e7878c904b211407e48238916060433fc42108a2136a082c5d10bd5040641286a70cb61b1c081810100f201dc01d8065002a004c000881f07660c8419d832306c2041433f864d0cea02fc06085d1086217ac3a487950efa1ea430383190916208a3b2c33706461d92425c38f072201c2424c2110336084a423c38105d921160bf8782908707840384825820600ec03280150026000416882cd06460abc412810490830cdc19d876c907f0a6c0e18212907b0b0c160800c907709bc0384839837a083a41bc4a5087d040e01e81030ea920d627084fa8d0b1c7c34248338a761642418c55709f920be206840b0c3d20b60f2820e8a8f157c14d85468207040c19c807900ee0054009881f85a2207c353482b8c02187a414c5790c79209e228878e904b0b6405f48238b5e188a410c3dd0bc210f240fc65b0d8e0ed240ec5f30a86185240dc29300e120662e887b8901317e430b41038076040c39d48038e1a1c8a081c1030f05076e0dd828b03b6083239cc1dd057a0bba37dc73904251ac60ed82088d3f17442f44217855e0b32081c103042e02dc03b8073002a004c00b801100720eb227ac38d0bbe18f21d6c2fb10060a5c119821304221bec27a880900e2110c22781770f1a173c1d6877303ca1e4c332c5210bcd0eb615782cd0d4a1aa4332865d0d621a1c16d83ad06c20d5c1de44f58d3e078c3b98793055e137429082cd0f8e13d240bc5d1102b0abc16d48138b9a17b21d6c78f075a1e52408c38500e1203e2db82f0901b09a4405c14900e1202607e86f982ee01c234fc29103c20842081c1030ed11a06148807086071c7c37c41098b9e17aa081c21700f201dc01d8065002a004c008800106860b4435286a90cca197435886870d3e048c11f823d08b6100429683f702061b7432686530cea1a0405f80c10212176415b830305b5085e10b82d4875b0d1c23d812285ab00f43aa4217842e004c00a807700f20194033803b007a075c16b82d50759151e2108596842f00ec10b873a858f11142f54217807200440098015007600f40e8806500ce075c03c82d5042e0b1c2a3880185f61e0a3ffc3dd0a39151e39c821089bf0a5c3b442d98cea1c6433f42c786860b1c11e86a90e2a1a7a10bc067007a085c2a380650076075c16a8067007a0b6400a8013002e000c16686ab0cbe1bf426f473985360a943b344df89ea13dc29682190d321934346852103b10b6600184dd09be076410c82d90d19151e01e85470ea91cd62e385650c41151e009801500ee01e40328067007600f40eb82d705aa0eb410b81d10072151c39a873f0e720a5c324c1c30419151e009801500ee01e40328067007600f40eb82d705aa0eb410b81d1007219221d6c3390a8e0eb23acc7b70d8d192632486fb8f2219de0e187688c93083410782fb05361d9a1d6c33907590b6638c8698842f0d0c16c410380ce000c34c8103042d0b660328067007600f40eb82d705aa01e403b801500260b641d685478d8e196c35382c6866310841f642d980ca019c01d803d03ae0b54000880101820cc416c807900ee00540098017002200e400182c70cee1aa435586d70db2197432f86490c9a1a1c34f86fd0e0a1a34091823f03b214b42a384dd0a4213d22a3c43103a21cec28284730a8e11ec37d87590ffe20143c3c42109b51bee40286fb05f61e1c403c42107be0fb237dc6fb0421201622185ea8df70a943c1469b8e2a1bea198c07900ee019c032801500260044001800107e20fcc40283310212086c340870b0d35201616386a90cba1a1c34f8123080208fa401c451031a03f2400c06500ce00ec01e81d705aa01e403b80150026004433a864d0db219da3ffc753031a1d62348c2a50b29040e1fa81030435085e36c867f00ca0004084821707ed19de1a182c70d521974343869f024608fc200845b0a5a0fda0ebc003000202fc0eb86770e161a423f8c06907ee19a438c86d88f970dbc3e583ae8de71bd437947298fe21ca235cc6630d711ff639587288ff7053404d80d68ff3125431647f7857e00323fac4e10a311fce39786b58e2a1ad23f8c72b0d891abe33186ae8cf31a9c38f86788fdf062c038470f8e1e16923f6c2a502ee0f1236ac05704a119be36a865980d2196433747eb835a0b223f4c05701191f9e1a287e5836e0b22088c11100191f8e0cf81f08fc30c1c30a8237075d1f7e0d982c88fbb0ac430c82cb0fb71ef439047d985620b2a3ebc3b10fab1b1c38ec71f0e391f4e21384d68fa317343dc47cf888617b23e6c42f0b891c0639587008f970b6c3e4c6c50ca31cac358464f800a194432747c78d561f1638686fc8f870abc16546cd8cc61b323e0c00507ee193c38986da8ad715ac1fe84928f7f1b2415782c90f7b197435447bb8bf2185232bc0050cb2195a3dcc5210bd11ede38f86a68f6b01a414486670e2e1a8a3d9c6090f63182c1ff47af830a05d403847ad83ca08423d5c19d00191ea63c684450f1d) (ReplayFast.packedGroup 6 0x1692214c6e508511986373842888071b84201407d8ce201f2034c66700d1195633580688043198401040058caa0012421c2f910850f9e01183e6842f175410b40038576000a3f6c2fb0fd920462ed88848aab1554408423d8a4208f23f1c26d0fc5049e138887c812f049c04b48598bc20f7428b480d87ba2162112c005044a19d2395c2b5056606c4327464b8c960012382c5270d3d1afe36786be8daf149c2f446bb8e561aea2a4c0871019139627281a287ef0fdc36b87170e0a1522456c4a50842112c268470f8e561c3a147c2a1051e01c2455c221062d1fa630783168e0f01343f446d987ee15c436c87190e0d005622880149153102c20884fe914f179406a82ec914b15f42c948a388861a9a450c05101fd1aa615d83510c1e088c18b421b84361aa2345c1a10b8916d62da80688cdb028407b45b58cce1c5c345443f8ab6070c27f4439887216d421f437f8be6185a16ac5e105a90c6e1bf866d00d10c5618d85bd06291dae0d9876a913f1044247421b8436202244ec5cf0ba21dd23f4c4250fd1226e2b08592913315e42ca4493822e124a44bc2fb078d22562e885270bd9224e063843a90870bb417580c9108522460f082ea90ff17cc43f488f8b2a165c208853107fd22361b0856d0c5d222e2318461086d1e962e587a49113014407e48878816101c1f247f98ada1fe241bc38b071201c2340c5dd106d190e15186808c830e741cf80708a07190c2d8864089ff140c2d584fe910b078c441c5830a311d960248764910313844374011802217ac165859910ff1aa410d861690fb14dc116487b8b8e071427e48798b4e16ac0f1857b0a3121de153804f042121d62f986308c8f1c5c323800490e7014410848718b9e0b1a437c5db0af2145a436c5b10b4e157430f486b8bf211ec30b46df8dbe0fda434c7c90761219e29d861a86071374291870b060613ca432c2b106460b2a431c2af05bd218619682ca90170bbc176827310152026197880890bf0ca43dd485d8b42168c30c885b8dfa13ca42cc05107d5215e15786c08fb30cbc3ec4803853a0a3403846fd90061bf233ec6010f2d198e331867c8cd319a4034485589ba142234ac4430bdd197e32f869490a3079417546db8db60fda349c16507610c0e1818692909f033421e484d819a0bb23d2c5cd0f4920ee2dc85a909f920a606682f905d91ba61e784fa8dbb0a942cb4325864a0eba329c6e907ee194c36e482580ba094233dc6f50cf520061e985008cbb1aa4355865d0cbe1c8437e86190b3e13ca195c32b100120461a98223049d200615887ea8fdf05e43f747ff819a0bba3fbc4e10bc21ffa2ebc5d703aa0b6a3e5c5d10bcd1f1e2f187928f4f13cc3b6c59f0c291c2e29181d503f5085e15783370f95073e10b8621081621420e5c1cb0012073a360c3450591025e04b8467022919b6336870b0d811d960e2820e8ce7052c0438070815b001405686470e2e19ca3a5c0cb08751d162bc85db0b2a0ef41c884a90c851d0e2ba86b08e8317342f546b18a9a1632353c5cb0bd51a862b984e70a2d1a6624f8689885610da343c0c900e1196e1b783ae8c9b141c31746358a96138c27d46338af2079428c46298c0220a2312c00b01690f9e015802f01ee10d41f343bd85520a5403843ad884a01c216ac3dd087d0b3e2e585e884d7021c1358070852f03341ee843c847f0ac419182c8847b137427942258e32192a10ec5f30c29086e38a8720842f0444311854d0aba213a0edc15108d612c20ebc6350b3218ca094c5ff060d04962ce85a10c6104863e382c8822318942d486288077168430b400180020b52001c00300e2042c1ca83188007087c00140018076000439d410987ba1102009c6d907ed000e1c98316800300040018012817f0e641cd807080730a941de40158842134a009c1171049003e25285dd0c7d000e00080b700f201dc0398015002600e4007800280cf0af43fb4003909a207c19b833b0642000c17c8065017e01c4033883d0ef21d8c303821f063a04340ed800c817f042c0b880f7015e02fc3bc87630c0e20f4006810184420c7205fc2170d4e196c363883d07660d841b7803d0631019e10b86a70cb61b1c41e83b306c20dbc01e831706320894086800c80cb0c8c3be403d8c0e18343d34003903e213400140118b3a17aa001c33706760c8407e80fb02e202bc0948003107a03f407d8125047e1db4303883a80070c843b2800d00e206ec10e828b048d00063a4800f00720044009801500e601dc03c80b702020424400800f00720044009801500e601dc03c80b7020204240008321065a0d1c1a1877d00061da43c18297077a005e1c188108007000c3b3817700e20e0c14883be8007000c228883d002e05dc038821f07060c5c3038794802f064c3c5860710b1000e07d883d10aa1ac4303878b02ee01c410f83830629000600780390022005c009801500e601dc03c80b70202042401e803b00ce0194001800102421a1c344865d0cbe1aa43508217059e02fc0eb82b10cea193434c821b0f060eb43b4410982120be411e8743042e1a9c32d86c7103e0c8419d8323066e1d343a287410c0e20f442b80710e960c5c18c8221022121660a2883a90af087c18b874b86c20eca084c23d103e0c8419d8323066e1d343a287410c0e2154221844f02121d2a42ac83d01fa)) (q (ReplayFast.packedGroup 6 0x7b249ec5591277152c1ff48dd85ee0bb22dac4a5089a13520b7c5b502dd14262ea85088d2f158434b47038446153c2b985388b7f043c38143ab8b7e237214bc5e5052d01a61d580688ff317843fc45d98bb21e7a04dc60f01350a4617a829090370d4440d471385821c4a14bc44f052d21ae19a886a90c30ac443041138c22044a351c5dd0d4524e62e388308dd3138437449378ab21ba249ac55711f11c5630487148e2f139c38b47638c1e1d8a361c40f0d8509be13782770a7122fe22888be90d3118425948159202036a329c2cb059202ac32946fd90d2205230cc6fd0c311b863ed861a845b055c23484b08227044c161800b000e0ff4370822d063922ae0f285e31155237e1c082bb05d50a4614888df106d24ce2a88620914f20dc453807092630aec0f0839305d524be1ac848d02210a461df83c1052205ca496c4e903be1462495c2ef02a60baa48ac597122a1652494c60d072e18f2493c0550259249610580270421248e0e08212924306a432747f987ba21643fc84368adf174c1b8856f0c5d0126024891f838a084a48ec33f1039246e20683d6845b09bc1164919871e245e2be863c819f0afc41b80cf00e124562988584819f033c176491380a2084a488c04f04250456250860b0c7d009607c802501f900a601483d68107082c041820e81370ff429b831d01360452487c0a70e7524361a383390f1521760e2880f837a0032174c80f05d1147e2f083dd0a3d1d8e30883fe834709bc13981a285e31d8c0d6874e85470bec1518291106e01c406482f08cbb06dc32e885d0d81004623d8347014e112400848eb889217aa43ec85b10391b462ed890c88ef11dc47546478b9e17a2314c5e310f90eb630085f70bb618a41de838f07590f2e32386d1079524362c1838f0c7920b617c882c9217074410649098b9e241e22385ea920b0be406480fc92070be43d6490181fe051c07d468f8d1e195247fc5db0c51166e2cd86d689df0b2427785e891fb029416548fb8356193a47cc4e10b8e13ea0c1c48d0aba189a0b9c18302e523de2b984e710b123d62b984e70a3105ce0b9807091e713843fb837710b1231e2e388c6875b22642fb83ac91e3171c31148ef82fe225a340c3dd019a1a02351c4a50c7517de2bc85db0c76055c31e44758b9a14942f4436d855e0b22144c29b0b1d01a61b5836d0cb201a435185f708ea11e436f82890beb17d429f86148bef01a435186170c3617d42fb87f10a8a0a22170c62f0fe60b8234ec5d50a3a145c0e8856d0d3a2052476c47511d717dc30b48e9875e0ed40b1836b02da1fc2473c15501b5239616882c901521bba395c2d10e560b2a427c0250062083a2d9c5bf0b66213a471c33f075d238620583d68bfb03fc04a80da8bf717ec2fe87f08fbf0abc3ef48df83060a8c1e348c78aae18840e785b909f522ae270851c8b4b1694390416386da058c1d848478832104a166c1b90599206e337800d058222aa337c2c3021a0c62285c2a710351426157836f05b90f6e15d884683a7142c28481d30cde0f6a45fc42107dd2186053886091371684317487d85ee20dc3d2c2eb05da07ac343479f888e17b220fc2a1083e226a2c0c5810c791c8e34185430f8a1c8c30a46838a8621f21bbc27503d9041e18383090a5a041c34186de81a7034c216882086eb0ddc1ba86548e8b231c29285270e761e443c984e10f4a1e3c21087450f3e201426d4745884215e43a288bf0ab6163246ec5ad09f51e9622486a70f2e21bc1ee88450bd51e7e2e485cb0b9e1e943cf84e10842112c1ee85170d320f942b988d9879e0ffa45fc8d9117e15642a584a107fd236e2b6862c91b3176c27085790a3216342c7842704ce0aaa46bc3dd110123562bb859282770d9c1d8813b0611234e2ba86090c7509fe13f8371075d23462f184e903d21462329c1a70c9511fe329847e919f138427e48cb91961d52084c5e10211232e4658794919b05ac32a48cb918e149c29287910f26171c462855709c2232630186050dd20ffa463c73b0bde110c22487878f0e1e3a462c5c70aae187a461c5270bdd07f614181fc918315741ff48bf8842135a45ec327117705a41d8432586d20c9245cc27f06ca0eba375c6eb0939030e11280c2916f04fc0a08630916b17fc24b88b491630c8c45847298e520ec245ac37d0c6122c64328369116122ce3ac83ae8ed706b43b548b18eb20ec2333c6670d5522be1b883730ca921f60d784f28fd3053c0ab84708abf0d5c2af81108d3b1fcc31742198d8e1edc3f54005800a1a7410c42d9820e0b64060471f87ba145c2df8436864b0a0419247198baa0b6a38bc5db0afe145a101c1d105be02dc07b820301f11b561a886d48e2b15fc27385388cdb02dc336471384421fa41ff47118b520c62386c2af0dca0b2c3db86b28e07184423846f5809a109404646ef85660ad432746e18c221b8418c429d82160e5418a428d86960a3414e801700e2042c18a46e785820c72372c2af05b9146e28d85b30a3d1b86089800c8d9f088c1ff46c3805e018235ec24d0d2f153c1ff43e7889e0f9a001c35100051a0e3618682800b1bbc00244298e2610a2347c7130d1d004e38c80128c971c6432540698e2e01a2338c6cf0d2d169638a85a48cd71c7c35e407d8dea01f2010c6f50041100e38684028ccf1c3438145a58e22) (ReplayFast.packedGroup 6 0x1d5c0b9873d12c21e141d581730b9e1cf401e875705f225842e4898d01921c1c02587ac8b331d3c22783dd00a2203438b83ed080a0ffc255868885df033422780fc8087010c17744eb83ca1d94033441b807a1d521d5c361072e1dfc19181e505f201444168211034a09ec459823e81a705cc01e873303ca173c39e889f12c100f601e81f312c2034c368889c81a70eac01e89610b920e340698844875700f40f989610b9e05cc368873c85e30d5c39a40d3819a2374021c5c3052d00f6422803d11ae113c01e844302e6230c39f403d81a6264c4b085d10b9616642ce85c908362114252803d00860bc43bc877703660b243de857912d21c844c186090c2e0ffc239897485e325843408844808717242e585d112c2264c20d80d3108a00f40f980430ef213ac17883dd07561a640d144eb92c216642ce85c905921ef439086150a760eae25283dd0d3210dc38b88d90755010e4b08043108900f627580cd0079106e069899312c21724300841b094a18ec2bf85830fde26442da441b81a6184c4b98960807b00f420d40d381a6264c2e8877312c20f742d9886e81a7235c2e787990f52230a021c0cd07ba0a5c06987f705aa1c5c21581eb03d212bc006807100860ffa20dc77b0e8e106c1cb881b000602c4020817d01ed235e42288d712c1264e0b9873a9323121c24083fe931f0a84001498d85f20794174498b8552165a151c1e50546084242dc85b0c29262630584ab0c89261e306866e8df3062437c4985819a0f6a4c1c60b095618ea4adc4ab12b5260607c80ff0196012c038497f82fa01c2441c09101591c56111871491030d4c31047ad8a161eb2383c1e512f601c42e0888285430a840be870681171634045858e87c322042ab893507c225aa4bec1e90a3925ee32088429073077441c497980da064a3d2c6410f4925de0268070909f011417c81e505d20bbc3ae884f0a9203d24b8c045004a03ec2a4803104111e061cb800e8ef71e04197833b0ef51e063c0878a8b771e54197877c82e717343c985bb0b9e25840b981e5113e1e322ddc5d10ee500f62dc85a90b761804306803d0f160cbc3bd478186461e02492c78306761e5244fc5790a3d019603287828f37121424683fe85230d6414847618b9a173c3cd475d83ca249403344f585d616f44b841f786aa0c620b9c5cb02e61d840fb85cf0eae1734368875c82e707dc4b085d109ea25842e68173108a1e4c25285790a0513d61c6877282e717442e785cd03ee03744b084f50b521804304860b0f1e1e343c987730f2a0ffc22480110e9217bc1d287f70dd207ac44f81730e8913d64b085d10b9a07dc3c984f50ee510261ee84e1085610b400683ff07a61ba42048501004e0fa24b8c89d09eb15e427a46d187ba15e436841f783ee1d524b4c5790d4507de3c1896112d207dc4b8833b088617342cc8845094a108426884d908e6056c30b87270d9a0ed413d889991321e4a0fbc1f70f0525d620b84d092e7173c2e685c90f3a1e6c300857908421ac431d896b094223020fbc96912c225cc19d85990b3a108442284a50896134426c847302b6185c39386cd0d5e07dc1da410182020b224b9c96912c225c63ca85cd0b92180442284a512df18ec4b6c5790f2509ae2cb826b0b1925ae2bc858c92d31e3c224896112d20e942f749698b9e17344b3c79311ae1e320fbc2c903ee17ba01ec33b064613ac3c0803d12cb0aec2e249638aba10642c649618b961e5a4afc48507fd24362bc85188ecf1e543b487490c020d6c39a44eb89d61de220dc8410f160d143b3404380860f4420d83ee8e8f24343a6833b0e8d25761e883e4810b0214045821090ff21fc164470389ce183c381495b885616fa4aac36906460ec24a9c363075d20a62f282bb105104d602c8134929b11f430d493192a60b4245dc19f03d92136292869e8f4f03141774719835a0b42389c5e510991c1619c88ba8dcf127431646bd8382253233cc1ad10ad159e15b895489e7169c31043158676087216fc2850fe10ae6157836f0e310a36270869c82430484279423d847a1aaa05cc2b901720b7a127c92b126201c2110c33f11c61f5440e414f8eb21f0a080c6ab0f7a1f1439087a680af0a340dd8057044200240808351029e1af4307827b051e0ffc0858561062a093c1b08549034a04b40508783067622cc16843a58eaa0a762938790851b0d44004810104420a3402b86bc849b19e407341bb8012040434b8351001204041108057074a093c12681bb0dce1d7c147829d0acd1b9e303814e8acf1e8c38287788aa7149c16744eb86761dc202bc00902020d4402e80570e250e960df81a3049d053e160822106a20c5c18e814f00ae00240808245851e1af20d1c5530acd015e110800902020d44160805d00ae0ffc00b80bf09d61b9c307814f00060e940d18277048a14e235ec24d0ac21af22b3c56707fd25660538165103d255e31084110c4525561bc871880771edc38e803b0595254e05586ee82030d440878611107a04024a8c5950812163a11ec7c50479253e2a68110929b0164128494b8c62098c31649498706089c18b46e78c1e1b9a4a3c54b09f9091e10f8246928b18440878318928712144a0c54d07fd24fe2a68620912710b444948e588921a9a0d8c33b11c9069e0d881a70c9d1b462ed851b0a2e16e427484f50da2))) (q (q (ReplayFast.packedGroup 6 0x1b6c2d987bd0d92167c1fb472f89c2233c27d80d30e5300d400645e3867600f436386b30e5a196c1d8881700f6095c2f1445188a20be4028882905b2201a38fc55d1281178e0b7813d116e168416e414187620ebc03d8140847309f411c42a38bc60a8a291c5cd0a45159e2ea85668e1b178c427424f8576093a37ec5df12f5189e2f2862684730cfc11c4135867e04d2024c03d0091049601e812485470bd415145e7807a1bf2291c5230bcd159e1bc856682730d1409c46e586722562370c1f30e891b4e01e870c8da300f42f5410f86a2043a35bc5e30f491ad6227880c83770d6c0dd4675809e2202326c6010c4507de30381f68c4f0bdc4c245fb807a1b921d5c5c7075515a62ee89888aab17744c140d38bc6034a2a8c26d117508260258208851b171c14642b5856a0b2a06ac0d500e114260b383b4897f17943ff4141828205ba246c1611199100e0cc81d8879b20bc1eb42e18a16244403842df8bc21c7a16cc5e310a1064e31583a90325094612b825905c1071e0e38250857315b4419428d891a0a32138c2710b090a362b186268477181c42942398bea0b7a0edc60706aa0a320ddc48d0ad2189a0c9c0190e7623943c7418388921cea0b6c4f10bd104e63f385430dc104d60b185f505be23a201bc3d1006d006600c879680930dbc32887fd057218bc0e88048824b0dbc32887fd0c9a0ae200cc0190f1d021e271855110f5006600c80870ee61e0c3ca833b0be60dbc35381250c2e12dc25e872910e9049638d87270ffa1b3440d8874810f04942f58051088a1e0c368836f114603740438749026a0c841aa816d0ef9021e1b780dd022e05a419c87050dfa1b1436381d10ca21edc284836d0f8602dc04781a50036065405080f70c96083433a8087018204e40c94135824a17ac02884450f061b441b780dd0e9204d43be806502db0b6435286c5047e25544a981a5097609ec4858566826b17ac3d487830da20dbc4518125013e060c05b86e50d661adc32886b50f6e1b1439781350ed20cdc0b6836d02c60ec41d781b5036e08ec11c84bb097a12fc13e86310cb217ec36983cd080504d60288613037600341ea81c100b200dc2aa83d107fe043e08784850269060e04f860703b61e4c3e887910b8e23c42ab8183090a0ffc271893910f6203a27cc7d10f21117e290885485b30c8c2ff82af06de194435d87fd0a120c2445a86310126117c16c428b86aa13e2123c28b048d1dde0b4834107611c1e1e984fe8d0b011c01b45678bfe159c3f9863087670b0c3e6428d8c46255c4a18620824b04943c1422d84ae096444d82da82db05b414283b2824b08b4092426184c20b6a116c755045a1b4416a847506de1e543c985f30bc20f74146422d8eaa006423a8793045a0b561d285e8845b171c34241db85aa20840ed85c3045904d605881348da300643b9468587ba178427084091061027e057809e8b3f0a0419e83ae813f0b0c063809e84330cdc10c86d08acb0a0447144f9821e1c1a204c51d0a2e066c1bb43ab8aca1cfa04fc42d013d0e8e29085ee815b0acc15a80ac803300643cb4043836e0b4200cc78f0f0610240218018809315b428c40198746211420482f9100a179406686850756028402880fd02b61e4c3a4879509f211ec45887910efa006402443a388120e8c021c84503ca178c02143a38746171c27c879087570be434280af07550e8e1d185e502490e8e1d184f98f721e4a1d1c409100a167c1d183df1166014417c883907da0fac1e9800d00ce031407e808910150e8e17c88050d0a1e4417c8051019a03f402484f90745012617c8051019a03f417682e90b86019c0f0843b0ce6012227cc2f900a2033407e82bb0c0e20a440585490112012410983ef016a13e404c85c48b3f102417c880500a2167c3bb83ab116721c43cc43ab85f20334342873907551dde17c80510b3e20e400680b112021dda2cfc0c5015e03ea090c5a10b3e048244fc4e30a71220621283ec8b931b3435785c8881321144168805019a1e4c2f485e5074a20841ee88f70b5a034c204422d845a0c6239ec10b0e79172619c85c90b6716cc15a88fc8b9309fc2da83b10b920ed2342c0cd01021a1407d468389ba148c341486f90e21d5a422c7a90d4d20b623a87548d0b011c033439390e21e32092c7a90bd502062f280cd01f603e4040880a824711143534019867205a41b0839507260ec403886c50d8e01cc3fe86850f6e048c16582d10032168409286ef0ade125c32a481b89760ec23f7c3370d01106e20d8954874705244bc83a28ef70ec41d7807b04fa05ba3bbc50b00911d96025817d01e91d1e0b8897e8e2f1c6c39386bb0d9a1c5a128c55b051e094239fc60711011cf60b8812c8e6b01dc0b747178bfe0ac41918955117204ec0b7836900f60eba383c48502611b4619b8281075d1a261a084770bea1a0436f815f02ce1962340c2810769172614388ae8b6b057c0b386548b67069c49882c88b3b01640064599891a016c09b44f592961b64316441b8eb208fa1eac0af075702c40064173835a05ca192c3d5006d05ce11f87590649034e274897c807b17343c9803d12c217440b985c901a622742cc8736813f043404f40d3883607941d585c901a6010e06682f900850eae01e89610b9e05cc2e4873d0eae0be40f283ab071a13d21d5c5cf007a) (ReplayFast.packedGroup 6 0x4243c946e98ff21e4a14bc2970f25147e28f87928d3b1a743c946e390b21e4a34cc8f30f251a3e47b87928d1b23d43c9462991fe1e4a30cc9350f2517de2fb8792875b0eb43c945e18c521e4a2edc6e90f25167e46787928b0b23443c9457f90f21e4a2bdc8110f2515ce3fb87928a5f20843c941e783ce1e4a0f5c1eb0f25078e0f187928a27144c3c941df83be1e4a0f4c1e90f250f761ee87928a5b15ec3c9451d8afe1e4a28dc5730f251436286879289d313a43c941e583ca1e4a28ac5150f2514662ed87928a2f17843c945118a0a1f8a0f7c50503dd07c628281f08a1f146c3c944e78a321e4a270c51d0f25105628b8792880714443c943df8a1e1e4a1bdc4e70f250c2e2708792860f14141ef42dd8a96227a11ec2af0fca06dc11e42db8a961632166c0a90599096e2a9859e844306dc1bd420984ee16120b6c0a7007a05b416840058bfe00120fbc05105f6084a0fac2b1065e0b220d9c3c103660f1a0ecc01700e2042c0fb41b38552005a0d3c1b3068a150c293810083330d64477415d807a08842f44143808a247a08fc1dd0ddd046e158830a820f1ed40d3865481cf0fa407983e4817702ec0ae80e6812705a419c83b480fb0be415e81dd04121bf2009c2f9018a0afc3b286fc800317e41948363056e17442f485eb08061c9c30b86150802000435986510cd61b1418483070762116c29684bd023611fa000c5f9065217442f484030e4e185430b84010bd60d8c15b82dd05b6038436286cb0d760c2418381430126116c12d81990a5a041c3e080130fe21ddc08d811f0d1a1b8c00081d903ea105403e40e186c60adc2e882db05ba17e419486150c2e10044a983b104ae07d403d80e1027a12f43da816f08ee08e2201c363056e174436686b90d7e254c1d882db060e04ec12b807b03ea1a3c20141b18f7e06c215ac5730b1d028e05182b4841f0144107442d807a05b200cc03d085610dc34c84ab0031103e017840f07ad09763ae82d8818f10b4063843c81230244341419783120f1a048c5430c31001612e801b02520c24317852f032e024400245818c1216023d2c0bd0f491f5e0e888168243111c2f74101820204842d1885a8fab17e438745798af224a237dc1a5036e1bea120c31904820c7a3e9c06d084a24523c0c4250b291d3630785c484431a9438d8221059104fe09f8734867b05a419e83b486f7150c40e87270e421abc34d87ef059109761bd830704ba18ba36bc03d0dad1a8e2ed890c8c6700f42f44243863e090c18c440d8bbe18ca07dc81501f5053e0c586f90031037e06f80e101c61b4a06fc7c90762037c0a74105888e04120c9c193036a06c21cfc36b04fa238a1cec4490da1003e007811592121e32007c00f0f2a00f408a88eb0f1d0cc62ac8596822b1a8c3be84a50bbe0374469874d121e1d2408a839d073e0cc40384115894a234c08a840d07fd1d363a687d8801f1e543b985d1084e1e3c0078563920e1e32007c7690ee60abc2e8833f001e1df42fc83630fae158c16e83b101c21b42198c18506621f543e946a38c1a1e022b1c6c70e3a1d3430b442788920412007c60d0ee61744252800f0d460d841cc839b00e20a9c21385630e9205941d886c70e3a17ac22184d10ede11cc43347d589060ffa126c24d0f851dde1b1886b0faa1dda3ecc8090fb61f62377c1bd0415064e37782cb0146064a3ebc5f9067e1acc328866b0e3a1b143f0441d883a1f0a3e4c3b10f9217ea3dfc1b911f510ee21584ab08751ebe235812c88d311a425947a180e202fc48b461b8faa186a042c5790a1602142ca476f884a165a2c1c5df00e219042c1863c8e9b11cc45646c1855e0ac43b7467f82920e82027c04f07d1178e2ac858c8ad71f5c30a45638f5e1f4c24183310a8f15d41ff4509905e158c47c44f18a4a17b2228c74d09121e8220ec0bd04991036252841d0912140c26b857d0f5d0cc63d784890fa50ae62a2861a845b17cc3938731043a0ae431741938c9e1bbc0d486c080930f3c3f940158e7600543a480491046064a024c3a9124a1e5440d8755002a1e4439d8451032612d42e585e900921dcc2f187b70e3a0db4110c4f1043901262f485eb0a421e4c0288048802b1cec228819310360ce400a87550442151c3b442218f2200543aa85cb036e17a42f585210f260144024867f0f7e1dca024c44305f214243d640158eaa045c3c885cb0f2a17cc1a080150ed20a6c2f485eb0a42110c3c980510662240c3b9822d06da0694278820d062a145428780490e3500563ca85f30f22172c119881d0e361c9c3fe86cd10ea18bc24a856d04420ec4210805104f6056c45f8591002a10342b5481b8aa61e4233fc421075e0ec413d815b0cfe1204447422d8d4a1ef432887fd0d9208b2407c233108108b62e583af0762059c0af822d0f69203617c888888a30d841b787730e760da43be81930b9611420c9c5cb032511462f482bb08a20e92375c0130dd613d23f7c5a309ed1d663ac87ee900f02843e147ff80d612ca3fdc4410ff611c23f9c55909fd1f3610e837f0bea100423f47a98a8a14fc36f4745836e1d120d3c33b034d1cae0b280a71161069e0d881a701461caa3d2c0a70da51d162a1887c89c7138c4a345b38a162122284c17912090a1e14385088b3f17cc19d803d0b921c9c39883150c2e11dc31784010a56)) (q (ReplayFast.packedGroup 6 0x5ce24083fe827f04fc29281f3074a0c2c01389370d4e21c4221878d0d1e0f7428b801907fd009e292862b0b4e16b4013813f0d4e21c4221878d07ba14bc00c8437019612c209fc62b023721ec39d40278f0607cc1d285c70f2a169c292830b0c5621ec39d802702f206040c5874900e2096c296836f09ce07ac3b9400583e614941d281e70616209c21085f3126e1c9c357871b0ffa1aec29281f3074a0c2c3c185cb0b9200143a4818100160ffc241861108de134c23484950c620dbc3b987c712c9002e185851b09c618d42a5860f0a721bbc005805d833a1ca2013c1f30a4a209c3cb85cb084210e43c18613124a01743a481e70f1a0c2c2f9887b0b52009c08d847309060dfc1ff87270e2e04fc28d854b0a721b343be849b0b22089c367827f04f60aac1da807302dd046e3cb85cb0a4a209c21087830c26249402e85f310f607cc2698495027e046c1bf413f8b52169c3a485250b961c6c39387170ffa1b34338877d0c62252c316836f0ada1dcc273898f03a21da40d682810d0204fc0fc411b904e108426985a90b5e1d2430989250be6087429d840102e61cc435f811b0f9a11fc3b4852905420ffc2378071051e14b42c8411b88aa116c1ff84b30a3614e4037806b02ae05442c882150556046c120877c82e714ec24a85a90b4e1e0c318862d06de0da42b6852b0ee61df4273859109ea263c0f584550ffe0aaa02ec5f30b921c9c398821d08ee0dfc200847309a61254316852b09e9009e2d485af0842209c0f983f90ab20f3c27f83ef004e013402e87490b92096c393836106d20dfc3be847309a6104c259805f02a2090a02ec3f90b5216bc24484d3082612cc02e815702a205cc00587ab063d10e60f3882708420c2c0c682db09b61364239846107fe223c2598489126e20a4454829f02ae05540a887490b5e169c2d48047034a002c3d5876911ba0d2418f86c110fd079e0f38827019a15cc1ee843903d621620f3c82708421a3c28b83dd10b615cc34c83ed079e079c1ff8977111605e4237488588d612c243ec42108960f743f9885b09b60fb4443802890f721ec36847f3831e05ec3f9487b88861124223887b0f1a11d428b83dd08421a3c42d83cf07fe10ac24f843690f707cc3cb83a5059d0b6e28d82da90f314644b7487790e2259a327c64f0ca905ce3be875502e61da2439c41709b521ae2ab85b90b8e2322005c007001607223f8c1e50f591e3e0ad84da80cb243c3a440058b961df43aa82b100ca08fc1b4886502e60012251c78f0fe111be25184d288db11b423785c490cf108c0c784d890b70f7422583e490b3113c253807112ee108c1f642018b2a0804287484b8846212a42ac4d501121342429c4870221204621084d0880b10842cb43eb87da0fac20283fe8feb134426d814b031e1fce03883bd0a5a16522eac827031a136a110c345044109462ea8250810b01ac042478f85ee1fca193c3270fe9178e2278810896b10642f1414f80da053a229c4b508a5064625a8190892312d4248448f896a123a258c4b50961136626c878e89a7134c3c744d789ae1e3a26ac4d50f1d1346268878e89b7136c3c7418b83161e3a0c7c18f0f1d05d60ba878e82f305e43c7417b82f61e3a24fc49f0f1d120e241878e890312043c744cd899a1e3a0c6c18d0f1d1136226878e8897112c3c744c989921e3a267c4cf0f1d132e265878e8847108c3c7442188421e3a263c4c70f1d1316262878e894f129c3c744a989521e3a251c4a30f1d1286250878e894b12943c7448989121e3a243c4870f1d105e20b878e830306043c74185830a1e3a245c48b0f1d130e261878e830f061c3c746b18a361ac2428c2a50785213e28b83dd09c1208e1528822908b060c2f5484188321c3208ec11d061120d61a886d5017e261a3eac27503e11e9e15f87a681c317ac07085e88e8b1f1c46f4735856e1f52391c74701e91a261a2852109ba1d122cdc59b0e450a8e02882a286cf0a040d6834505620cac10c86ab0f7a0d941b3865f0d921c840fc86810f761cd42a2868890670d142a181b70a420402418c5bd11b920be114800c84bb079417a82a510ee20dc12e48298816101c1f7423d868a150c11e482385f621ca410c30b0d45206e1a2803d0be621d431785f506fe087422b84010db1205628c896d0c791eee19787ba8fe71fcc0bbc177077920461ee80c68ff3155c2cf47f78c060dec28d8538865b0ac419682c88feb0d9c0af83b0874325b4045c63d0c76163c0458157017e09a432083a081af035c0a3c153028e0f0a3f9c7f1077e0e2437c40438686010a3f8c2f707820f1c15488368fdf171c49947e581920ba2107c2f903ca083a175c88d05d5099e13381ec8e330d0c38c47e388861b42027c425009d1f8605387d3868e1f0a282c57d071e140a104c50504111e4e28287d284e3141413842b5856a1e4a2bcc5790f251f6e442879284bb09743c9440d881a1e4a351c6a30f25021604287928b07160c3c945098a121e4a350c6a10f250b7e16f87928e5f1cbc3c947d9925a1e4a16cc2d90f251efe4558792881310243c946b78d6e1e4a3b0c5050ec11eb63fa879289d713ac3c947158e2a1e4a3bbc7ad0f251d964c687928ebb20d43c9470d92d61e4a1f0c3e10f25034e06987928d6b1ad43c947038e1a1e4a151c2a30f251bbe38187928213) (ReplayFast.packedGroup 6 0x1e54300808b02321c7a042c07d007a02142f48877074904662aa839280fb0ac408c879502521e5c4b680010ee604ec0b381e70ed20a84250814100fa1824100c41707fd079e0f9803d06ce074441082d482cf046409487970f2a00043b9813b03e600f436885e9088e259c1d2407d8d2e01f4150414192da17dc40a858306c2108c10c827f0ed21a5c2c9413b8a320ea401e8755081a02142dc873b0742134c34b800e810b10340f282f90b82021435b412982321e542fc83a9007a046c1b4875500021dcc094862f0ada079c10a82010ed104a61b485f906460ac4398872d0d9a1afc38e83af12aa04a409d87bb00f6095411b87b482330ea430981190f2e0d6c092c05d023b108435841198a3225b4300863b09421c7c2e4407d89520a3a009c47502321df401e875500261ee43c840138e92047400980dd0da2060c202893d090611ba009c749023a0c8c01e873b00a2004c3cb83690bfe01f43b98633024a17ac35286c5088608fc43283af07620694050815b041a03dc0e880b70ace094425d814080fb0be441c8143042200341ea81e1018a1c8a009c73b00a21d2403e83630ee60a0417c8839038a00341ea801280fb1cec0288749064600f40b3823f0d4a1ef432886c9076217ac0ad8443046a0f540de807d041a1f5c3b9423581fe03dc17c80b70bf61dca0b3c73b00a20c8c01e81a5041a0a040e88773102e179c35986510f6e19ac38e86c510ca0ebc2f581670ed21d9c2ad8809097a10120b3c01b056208d40d48883060904763f1850b052609ec0b3811d0da1059e191874700a224143b9836312a61b1436386510f6e17ec3368864823b1cec0c18447084205d4308878c82331df419183a9056200f408b81190d8a1b1c35d87b70e3a08fc43285e908ea17ac0d280a1121e14843aa84430f2201440b3829b0a160d7448088c705f21e543b985f910120d8c08e416780a20c8c0b38913041a0be40e8877306c6179a08cc77d064600f408c87bd0e4217a423a85eb0a421d542218791050e09ec11c8167050a25541d887690f2e0d8c2ad81c30ee610141408182850f0c8c04983af076a10841b4815b02ce13643cb84a90a1508e63be8327022e0c8c1d4827b02ce0ec41b287b504660d74463879510120cd423e823882cf056c0b48421080a136426d8461127904661938323056208fc432801b014a059c45e83af0762056c03d8119050e1e5c23485ff061219ac396856f0b6a24843da42878fa21e4413d8865121e1084413840509b2128449e416790ca0294487823f00360694193832305620da41b183650f2e1dcc3258167050e0ed43aa827b05f2244a325c1a50cd2194c325875503521da414d82808d2704fc39d4185830a01c2340c48907fd19c621086310f1919be250887884031e442e58015123a17cc2f4871b074a1ff447286a70842110c223878d07ba216c1f68201005215b4443862d092a134231ac87d027d18c60bd8611894e1362307c2a5111d05ce0b986030c0a1c7c42983fe8b9325b442087b301150cd619a847688b71e0c194836908b5171628b83dd1115167622584d08a530d0434944ff8b9621d2147c28f0b2513d60bd818f00e1134e305896d10f21554250849b858e1e32237c46f0da10d6e3ca8499002a0d6c38f86a708df110c22384490f1a106e210849f09a10d6e3ca8499002a04441ad87490e5611bc3be835386a61da21adc499002a1e441aa835b0efa1da436881b7073a110c20d84210f1d126643588c488df08cc08b83a902220c841ae8607118a1e4400a81b702ca029c1ce881f04f61012236c36f01bd11a61d4811a88b717cc2e587830e361c9c3fe86cd0c5e0ec41d785e9116e01ec12c80050f6905ce310862312ae15340b941d9869e15344a78621092216bc4a481d8887310841f6442f884613621fbc36106f21df41a689450cde0c5c41783fe85bf0d340c383c2857f17e43ee42ab88861362150c5030bbe190431d88d3083e1ec2144c5dd094a18fa140c5df00fa0be410980450096003432082bf108509fe147850b0ed208643aa425b895218e4129c50b0b29090e1b686ab0f7a1f14390876d09ed09061a3847b10fd08563e387f0821b015c0988137021a16720f3c03d0bd2079c00a87910ada14841d2829b0d4e2394221844708421e342c882df0d1e158424f83fe83cf0ea42b6803d0ab617a400282890ea90676200852b07ed04fe223878c82370014167405d8902009e24383fe800b18ac08d852503e60e941858027126e079c1ff8783027e10840ce8795067618ac002821d0a7613f427d821506c20dbc1b487730efa1f1c15d861108da171418f842f00b9085629281f3074a0c2c0138937027e10840ce87950f060cec315800506fe11cc10e84010a76209c0f383ff08aa17cc29385cb042a1644116852d0d9a0ec42b2815b0ed211bc03882a10b921d2210ac27b075e1b143fe862f0c6214ac24a83f70db2134c119825303160aaa0f3c7830a4a07cc1d2830b004e24dc09f8421033a1e5419d85f30b9618ac294868f0a36152c3c6859104f6079c23981f90e76209c002821d080208541d786c50ffa18bc31884950932134c36c81790316094c038421586d2002c3be41f98c5621ea0f3c7830a4a07cc1d2830b004e24dc09f8421033a1e5419d862b06fe1a9c00284470e75067643588c50d62)))) (q (q (q (ReplayFast.packedGroup 6 0x16f42d7810f03760ffa095c5bd0b6e1e82016c02d005e140201bc037044e16bc3cd823a806f05fc3c1817102b60ab401b812b03fa01640e3412b901e1d543ac87ea81f71dcc3aa836f043100de269817102fa089c3a380b10b6e15f414f80370256118410f83ff0396102c342403789a60aec0bf82fd030202c4161803712b6011c07d844310e20c2201bc74702e2089c05883ff00b6087c0e58047006d087e0fe821f0465134e06e80150f2d091e2db85c103c6139a0e0c1fd00b20702113c74702fa16dc1138797017e16020e0c1c1048d089e3a382270b7a1704269853907fa05fc06e893d09bf00543c144d38aee1d1a25fc84f0ead0e561f283ed072a00a21cfc3bd02010d0627683a485c3108444c415f86821acc328871d0d8a0e7c1d8852902be0b821f5c66f0f2d006622780510d1e145c1ee801907d5013e0278070897b136c43484d8866f0cdc1a1802b0e9112ee01e82c700f9061e0c3874884b314842118898836706cc12c419d843a17cc31784ff08ae0672083c161020d05be0b781930ca911f618d859e8387137c0e1418b8b9617cc2b6852d0c5e0d840c5447985361012237c5af0e210cc620b833085bf0ef416f43ef87de07f44a283fe86a30abc3b941b3802e063c0d94193867e064a131c35107fd0236131808c88d701c425481f688d3013412f83ed094a0c1a178c4a107fd0bae1758210806b01ac3b7804f006a246a019c03311c1091617887688387070c3b44233848a1da20ffc1ff0ed105d61198174805708cc015428f851e1da2086c10d0ed108d611a876888bf20d43b444518e2a1da20d1c1a30ed1003e119800e848f091c3b4443f887e1da221cc6bd0ed10eae1d58768837706ec3b4410f821e1da20e3c1c70ed1015e02b8768885f08cc3b5441f90061da2207c55f0ed1103636a8768824f08cc09343ef8d521da21eac8250ed10f3641f87688007000c3b443ad8c921da2031c23300c5088e111876880b301643b441c98466072202fc23300bd08ae119822a8497092c3b441cb8466072a118c23304610926124876886bf08cc1af43a18a9e1da21a8c5610ed107060e0876885330a643b4429b85361da20fec3510ed100fe01f81fc80ef01dc352865102810bc643582f0843f087c3b440fd80fa1d5c3138750812b03f404a80fe872b0f441e6436785fe0f121b2c7d10af10d8e21087f286bb18c41de85968573199c15c435b854a10121abc05d069710843a142d5894a0a2422582d4866b107c3b44327894a21e2191c2a70846164218dc55b0ed10c263cc8775112a1d5a15cc5cd08bd07de21082b88387070c0fb42e989060ba2182c88100e10bbe21085d4848318842d3868c84370abc12041bf837e1da20fac21b03e90bae42481f085d30ffc243845085b313ac16c42e7842a1f1c0f284eb05d50b864718285067e17d43bd865908ee1ea44a686de857305e426c4135873e04d423c82b8853f183405f864485230a7c3b4426986961da20ccc73f0ed10616134863c82eb049c115826d09cd05ce1ab8768826721843be4043814e010a059c175030900ae3c180b30055044e3e784da81670d6446384f880570d64463802b0ee6128c148873b074a17bc224863480570eb43cb8359118e0b4c31983a5054a066439d88e5054a06641d683590916061c0b9842110a210142bf84d70e3e055c23583a7026204cc089802b01650a363c681030ee509964358265051a257c16bc6030fdd09861b5826085ab152426c42a388421362145c28b016220f2150c5d1100a03fa0a8c151110906260c482a9011909fe1de83c284cb21ac4784263881e0fba12cc3c1077e05ec1de424f8a0a13d426b422f84c609641d7408385f21f1c0f287a7049e217404141e983d213a4427421386f61d320c5c4f5078905360a6847081df128424084d6819b1494351408983ca1f1c17c86fd0c82170417487db0d0d02060288827087100d6027803505c101f63c6844f006300c43c682f904ca12fc0f2818b0bca03344058089010203bc11785490e72003444985cd00fa18e42ca40318f1a0be4132818b010203bc11785490062084a132c22f0f1a033417c82e712e2019a0c5c78d019a2032025c04b031603f2117c78d019a1d943e8878d05f21c4c2d785c100ce059c3c841cd846607320ffc0451245047e17c82bd03ba06f4272811f04ca142c14d80c912560ba42d3839509c608ba0f0c05105f207841438643042107860f0838d106e09fc0ff87930545078613f81e10df207fc17c83c4850f0e2c3f2428180a2209c07e427f85f20a944894179831605e4038424d8162093213bc5a70c7618fc32080bf04ee19fa12fc18b085d0956142827d0ca909460e8856d0a0e145c3d6424d808e03da11cc423002d077e0ef8130846f209c45042358ab6079e210858c80730bec01c41df82160ef20b3c1c51001053e42487d4820306341e240e98a86040205dc2f503ca1d1203bc2d704be029c3e186ad0cf602ec074824d00ee0c6a080c1b70201050601e88628277179441b8891114d021621083ee80fb0bbc066814f1015007e0d28912803b007c00e82d080271df400983a9007a01f404287970bd217ac16388e5000a060c3c680150eaa04a628b808b8616213c2f186b503be0f4c006408580fa022c3b980850233060c368408b92da146403e83a90002) (ReplayFast.packedGroup 6 0x1e5c292809708420b6c08a8749023a120c340411d88420d8c08e4115804e1e5421082db06c60d1c08a811d9146136a08ac0270f2a17cc21085cb08e617ac1bf84430e3613643fe849508c218b41ff856d0969025e292829d06161e5c2e581f3022a1e5430c85570b8e1fe412283d3012e066c2b9849a822b0a7429287970be60c2c0f98115001204743b981030f1a145c1ee85730d3a10242a881a106c20de43be80490ec60fdc18b874904d206b410d411d83d2048c3c641158f2e07cc08a87730b961a9c422844501f61e3208ac2d302061a643c6410f890a1d2207fc71d0629036e06d8748800b1e5c1d4800481f71f1c1ee85e3052e16b4215893d0e5d03d619d846c81df0bd409d40bd84021342017c23104f1009e01784810842009c058c49f0b39009e013809b822a1cea02ec773066e1f0a02dc78d017a1dca013c02f09020bbc02e809b004e016c3cb409b889600bc240841a810f108404080510b2a144c108405d804e1e5c01784810932137a02dc5cb0ac500be38f802f004e1e5c02d805d0222021c3c88783006e101400a835306aa09ec0db86e50e91016e02d811c810f016c092849880b700bc27c84990b8e155c245805d0e921e0c23a875509c6021c20281a5040a06f4103800d04f60a4c372873b104e05e404a404182f211344c0402f805e010402d85250ea9016e02d85c710d6142408e83fe80b701041d2802e80b31484292875a80831c7c1ad402f805e01042a68421004e1e5c39d85cb0bda110c223835d0f1901361de8404808300bc08e818d005e010402681730a9a0fec02c844d084218c426c83bd0b2615dc03886f507ce018a02cc02f00b6016204bc1c909f9016e17b81e1031a01040138421104e12f403780c9050e03e4012862503dd016634f8772809b01042a68603004e044431085ab0b5e016c04b805907860f1c137809b01621cec2518827009a0e9c0ab81f68163009c3cb85cb01ba0bfc41b838b08461f3c25e409b812e15340888059078e0f0c02d86030c4216b42d382d700821d2404d873b05fe20dc17283810846164c2b6851b089610f41ec8791057204ca04dc54d0c0618842d5811100b20f0c13785af0082009c251844d009a0e9c2d685a7094e1d2a04bc54d0c060b5c04b809b0e76128c148827b0c42169c3c883370ee610bc3ef86ab0cbe07ec38581d10d19026e1de87911186110c2238670812f016c3aa404d80b20f0c00b83850846164c29b809b063a013404b80f680b715341ad405989ea133c46a4055831a225a020c48b06b2253a01fc4430f0d00be01788c1004e1e5c2e583ff090e105c429892f0932103c1a7874900821cec21781330d4a1aac38087fd0cbe00fc2f68443088e21cc268879109ea0eec24a877d0b2617fc2b6852d0c6e13741be81d28083121c0c6869510e500e62d785bd0c3d00be460835b0ea9009e1a580270aba0bc41ab802f049e212c0204027884200bc01c898b005e13d4077834b00e212a4013824e80730a54452402f8c0200e402c8055090e105c436887300b600bc058814b094a25b403883070cea20b2058c57d030a164a02dc0590072180426a885504ee20aa02cc55d00ab00e41a583ff094212044084039869600e425088c10c0200e426188c50992129422187910e1a1d843324039884200e2020c6010c7e140c2d38587105500e61a580410886180401c82890c7e140c2be85df0b4e056c26680b302f219343a4873b06421e343b9890f0839010602e84d6807300e4221834b0c0200dc02e8397118a135c3b987910a9209643e54039817e00de0098782805f1574243859310e621b40c28672805b1084170859508d215f4235402b85860b040068059005e00ac0178037016200b407f8782805b16f42db802d0c7e00dc0178783069a00e43cb80b1006e00b4020805500b20ab402d879481b7045c174405b88e60d1443f81ad0ea901562e185bf02fa016c1ff4041816200dc01783fd07f61e0c1a680ff0786010424781de808302c401b802f0f060d3407f83c3007a0a54402802d03ed00be0168059006e02c415d85bd0b6e16bc15685c101ba00bc3cb81710c7d00be00a816701f500b615d805900aa02c401b802f02e21dcc01685bd0f2a1e4411e8814805b00dc05885af0b8200b406d8041026d036e187812f0083118449e83d30b5e170427d402f8576010402c8037016216bc15685c101ba1e5c06d830f002a03ec0e280450256138c28083ff005e118409740db8f2e02c406e801501f60714022812b09c614041ff802f0f5d015601b80b10b7a16bc1aa828b0b3224fc1ff4041806e02c43c1834d008203fc02a813102160b7a02ac0370f0601041a684c50986036c02a80f481ff0d34087801680ab0d341de81b3078603b400b8055031103d601b824c81b702c40aa873d004603da020c2bb058602c401b878301ea0d3416085bd0b6e036c0208023025a1cf40a8891900e1036e2db85c10da2110c07b815501b610d43aa847509c20ddc37140f585f6011407f80f50866239a0bec137061e04ba0b8c0bf061a043e188892680b307f402c80b1006e04dc096846706261cf411940378e8e00dc0e0810f006e1d1c0b8817d0f220aec41988190ef105f6296824682e317042d78167006d04ae02d8324821f089c087802b0b5e00dc2e0816702fa05c409584d2821f)) (q (ReplayFast.packedGroup 6 0x1cec0bc88270efa01441618213013a026407b403b802a000c3cb843112cd00c600187970c1a005443587950c12182c1ff877d0b520c2c2ed83cf0a76140442f81a50e4e1abc11f4015802a1e4401883a509f200ec3ca833f01d100ee00187970c52004c34f83970ee500c63c887d100621dcc00a80030f2e00ec007873b0f221e542a1833f0ba20ea40db8243079217ac00c805108860e4c042403b80061e5c4b686010c52004c2fb80bf0a161e02018c79100061e5c2ef83650025005600a83a50c65008616880ad059100563c887d1002a1cec001879700a200843b982f903ca022414c821080431744001879707520a6c17080190935006e05b80a10da5005600d8795073a009a001c0310006005400dc0210f21000e0018031067601742e588eb0035000e018833b00ba07e43aa85f30b960dc42f580f5088e1dcc097856f0e621cb4366871d075e14a418a827b04fa1d2429d80750cee103441d8002803700c419d805d03f213b4167801b0ee600ec03d807900fa1b1c1d883af02c21ed203ec5f30b961edc38e8617033a1cc436683b1020e0eba03cc031067601740fc875509da0b3c00d8773007601ec14d8677063601d42f985cb06c20dcc03c86590f6a1d24378890902ca0ed436286c708421ff438e859108ee15b4373407b80620cec02e81f90eaa17cc2e5807d06c20da41b988af0efa19640c986a50f7a1ff439083150c2e17ac29d87a908ae04fc23b862d08421d242b68591064601ea03ec0310676017404186c700fa03fa041c031067601742e583b1075e14a40b0816f04f61abc210822c80fb14fc2a285f30d8a1b1c3fe87b70e3a13fc0c9861708ae1b6a01dc0310676017427685f30b9605ac01d83b10ad61b1436387fd0f6e1c7431784ff0c2e14ac22b8401033a064c36d403b8ee600c419d805d03f21d541b083690efa00ec3a4807d063619dc14d807880fb1d24018833b00ba05ac03981f90eaa17cc2e58285076a1a9c36286c7027e1ff438e8421062a185c3e6853b08ae18b42b6859100f70a4c28580d50166042c2538158807700c419d805d02d601cc0fc87550c56045c05386a7088e04bc210807b050a0ed440f86c7036a06a43db871d0076028c18a84770bea10043e0407b863619dc14d843f0b221b0c125822304e101e615d83ef03fa0f5202ec73b0c6618ac002875509da00c400d877300fa0be4218805d06c20b6418381230101017601885f30c5600143aa84ed00361dcc02e86cd05f201f408f83af076209ec0ad8143001a0314091828080bb01f421882f90b961cc443882e7060e020200dc5f30b960dbc2f5801b0e4e1cc418a86170c5e13fc200819d0a56115c02e84b702be11fa02ec5f30b960dbc31782af102e0984283881a80370dbc36686af0d72196c1d887c306da17ec40b807b011e006c09e8257032a193a018c795004e1e5401880a90efa0d5413288e5002900c63a488e5002a020c3ca80a90efa01e43aa873b07560cf436287fd0062172c2f585e9058e12e403e878d0ee60dbc10b825103ad00c60188083002a01743ca408384f601e43aa879501521df4303862b0752171c1d580270aae076c1ce84990b2e163c39d840709220ff423380c1037a0714093883d063e08240418019051903062e3860712721fe42e0827104120c7a018c7950062005402ec8e5004d00c63ca85570f2a171c01380790eaa1e54054877d0c0e172c0cc861f0c420cdc2398355073a1d2439d8169012617ac36386cb088611143db86f3006213043b9805d092e0dbc3e4836d011e02ac06081a9044902a61d48301006d01e62e5862b000a17a203ac0790f22008403a407980ea0ea43be85ff0652116c30b83690b9613b40ce87310d9a1abc1d885eb01c6219203ac3a90efa17fc194845b0c2e0da42e5873b002a13b40ce87310d9a1ae4070811b0ee61d5417c80510799008619d803d073a1b4422380210a76150c2a0853d084217a4293852100ea1c9c398875501860a6c3cb85f3045a0dfc03c837308ae1baa03cc42105c2164446d879680eb00f42f48521073a1b44010842d084214f42a085430a760cec36686af014606c4168823f02da1b6c05080e30e9211541da827b0b22146c29683ff016612240864021873a1f4419d86d1088e00842f885f30bf21e5c19388150efe0d841cb80df0ee900863e886d1088e0cec01e86150bd21c9c29386cd0d5e1d5405181b100f2030c384879700ea08bc2b883f5004101d619d86150e4e1abc03c80a303621c8434d86630d9a1c6c3fe87250fa200f4317862d06e2008422e80a900e9030e30982e1001e0a6a03cc03d0b4613ba010c33b0d9a12341d883610d5e028c3e8803d00420b2416681ab0cae198403a879700f217c440a40798b4a185203ac03d0be61c3c0ae402186761b3424683b504f60ec435780a30cc61c2437687d1007a168430a871b0e421c943fe869b0bd61124170879706e622bc24e807900ea18b42b883f3004102a638480a3007a0fc41fa81330c5e0dc41b988af091a0ed403c80750043030c0dc80a9003a0082061c2af05660f2c06184f7058a0392099c22f0ae104363be81fd021904c62528796825f1d543c6877307ba1efa02ac2a500a9039e2c380e6825b03ac37a412b852a0efc092c52d04e6143a08ac44b093e136204bc425131500160028783053a) (ReplayFast.packedGroup 6 0x8c1ee8513051a004c06040238052008c37c844f051a20dc17b83c4804701c42298517085612b401887fa800f14b428d8009093200140138613012e00e42cb86dd00e20edc1dd802307fe181430f85a7000e00a446585e1089e0a32011c00502e6028400480970dba165c1dd83b70a5a01c401c80270c2621b400380350046017c423804707da113c465404787c6014c06380cb015603e2011c3d10826008c1f44035851a178406780d308a62574006400787ba144c00340098012009c00280a10a2e0f7401a844f018100d64458887015d00263c68871004d001601380050181001e495828c800b00141ee802709460a32002c0050f8e145c1468026800b00141fc88c7004e001c2d585ad018a105429680df008e013c17d81ed00120f5c0738097022201c4230806d0b1600d43688153088a04243c6406d805203cc1f4404f800e16ac20a852d008e1be400283f9118e0f1c2c587e30051011e01e8845004d00a61f2802907d900c606a8108800f00143028623021e118c02380070062037c01381ed04ce01b4037812b024a0f0c05980f101d614bc1c9403189d21a2a003c047000a1814311846108c6231c013825d03c6001c220804f00e200c433a82fb08a5013e1528027009e05241e3803d05f62112027c0270fda0462003c2a5000e013c0a38070809f01ac01882fb01b1001e15283f91116113c06b800701a20f5c0274047800a181446386210a1e161c3f18394806b0efc1e186f905fd00160618047000e001401a83ff083215744b1809702221b74296840b07d2014c25181ed018a18842dc85b109c103162d585a709c100d6301854d09e61a82002c0c3000a144c28a83df12c60ffc301854d001e025c15a803502ea0a42002c0cd07fe10642ae858d0a1a1b7400280268187009c27480c3018a03341ff84190aba1b74002c03d0bd221c400240c5833e144c007896307fd030e06184e9018a143c20a819f0b4e003c4ab83fe818b146c1ff855d02221f8c44340c38b52180c1ff84190aba073c06187e307c9030e01383dd01c1011e00680c3018a033402383fe81c3037c14640478aba04440138119008e1f8c41440df804e128c06040cd8c06153412040c5818a109420c83ff0c06146c2a6800f006a163c136822b0521031601386b107fe15741e886dd0b2e163413385130946114c1f240c3804e1a3c1ee83ff08320f441f480470183239439d4005800a12fa05fc0270f15026621e8155013102de1d0828e816b019404440b3822e0642057c117092102b608b835e8157045c05a405f822e017a054c4890e91029e2418748814b05fc3a440a3869a1d22050c3590e91027e0578748813b042c3a440998c5612c2049c62b0965023e31d8796811718fc3cb40898c7a1e5a041c5030f2d01fe254879680fb0e643cb407b87221e5a03cc38f0f2d01d6255879680e70e1c3cb4069871a1e5a032c57d0f2d018e4b6879680c318e43cb405d8a321e5a02bc60b0f2d01263048796808b17743cb403b8bbe1e5a01bc60d0f2d00d60ec802680630a9c01a402d865e0afa015c82703ed00561a280e8800b0334002401385ee0a1a007c54d0fed002e0008782800712843cb4001875200dc009801500061e5c01887550076000418d829b00ae07f422f84390019000600a801300c200ec00587730f2a00c43aa83a9124a003c00085cd00061e5c21383930e7600ac04f8063008a2014016404580920052016c02d0bba18343b9805d0a220834105804501da003421d822907fd017602e81d1041a1394022800c80c71acc328871d0d8a23b409a405d8bba205c0a08361016e017421d85468077003c1ce873b00760e4a030c5c703b500ee0098015013e00c442e87548027000c3cb860d001e00042e6801508ea1d542f588710886060c3c685dd002600b401d81c5037a003444984ab095e24f43b787a08077014400187970bba1d2419c800f02d2002c3b98001002a0124489820d03a214442f3836100ba15f42ba803b03e20ffc004843b00c604b202ec56905ba0ffa01dc5dd0afa15d403883ff019610ea016c5dd0c1a142c1cd84af0c7d004e007800b0ee600042e680130bd6060c3a4816908ea1d5402884430e4e0ce400a867706360a6c1d680490e0e074428885e70492092c1a980610f2a01cc03f806900ba0ed2009c001001e002c3b9874908ea1d5419c80150d9a1abc049870502c61f0c1b6827b06d6019405280ab034a004c3da831b087e01cc02886c3075a1444125401392420952005c00b0026003c0c187410001004e25d800e8023004439d400f80160054007831b08f1003e013800b00061e5c009860d0002003c39d88270102108401682d5060d00c623a8000801720b4000c03d0bd6000400a80030f2e259c4b68445046900061d48037002a00042e380030f2e14640058755001e1cec045800b0eaa000c3cb8031072600ea02ec2af007a1b1436386510f6e201c101403b902a108412d8878801700c4001879700161dcc157881506c20862005c5190af100061d48037002a00c418580030f2e1464000831b08fa01743ae81bf07661ca2000c0030f2e005401d830b126e00c400083ff10f20e4c250400180061e5c00a83e10002002a02ec1a30bb611441ff4001802a0c2c0b380030f2e146428e87d9001a08543b9857b00761e5400783930002))) (q (q (ReplayFast.packedGroup 6 0x4e40fa80fd06a1004e01b8072800f002c27c8013000e16e4031808f0dc60a944374007801613e4031805d000d00fe27c8009001500ee3aa81e10ee500e601c83bf02ee0f0201cc07b00de00ca01ac1dd057a24ac2d9401980321e12009c0270025006e22680410036012a018c18f0ef21e743d280ab0e7500b6022805280271e440058013005a01e42e682a5007617b401a803e805b13d4011c0650061004e3ca803900161e44009802d00461d3c0348421008e020c032806309ea0aac1d1404780fe04c41de875700760482011c7910016011c0118083047a018a011c00b00f60ef401140478ba201fc0988757088e0ef42f6803b8a42017a016c791001600b402c87910a4e17bc01c80130f22002c016804f026200ec22184470efe02bc34186ff0d5e0caa01dc03b0f22149c2a1800b006e01f402384f50a460d1432e8473007d013e3c8800b005a013c02cc08300ca13d4031852308860a8a027c7910016149c098889d009e01643cf877480b3149c03585ed035e150c22184470efe020415b83330bf2137434181d50606024437b82830ca21cd42eb80b908b210a41ba404f8f22002c098802d006e013c3ba84470a460174023404f806e002c3c8802d00d6022411e805c805b01ec019818f005a013c291842300c60ef4036402d80f60ef40348131113a00cc0c7807b0a4e00b2009c0130ea9008e005806900661d3c0c7842309b201b403180590bb2112c3ab4013807202cc005806100261e4402480570a4e17bc22180bd0842008c26c40b38f2200e401e85270bda04c409f406181ba002c03080b30106019427a829106cd02ce06e807f0006107c1b384f50996019414780b704c501863c88527001601ec019841f031e108c030804f00da204c03140618846000c0308335016e0ffa016c5ed08861084016404f8886219a01cc00b0f2202d401c873b009e1de201cc0390ea9021623982ee807300e40d38790807302d400580850e9e1ccc01d806905ee063401c4085816a1cec005879101661dcc14880848167149c2f78443016502d601580b500161e440618733047a018c413808081871e4405a800b018601ac041807f077a08f404740c38f22149c2e8800b00f600cc0c7806b077a108c2c98029022502ce03d83bd031a01ec0598032816b1d54005829108ea01ac04740b38846097c098802c807300e420f807f019220c400940af80c60202055c051104e17f414040a1904e1e1a049c6d70f2101f601b807d0169023e3c08951001d00be01782ee811b0bdc251839f015a03241ed408585ee0402040c42103ce00a43fa4079854a017a03bc5330a621b8a039c073011101c60a7858e80df0ef40cb402d805a136a036c4d70052164a035c84d00c5019e04e818704fd017e031859512a2108c007405b831a1362007c05d0066003c02340538262022a027c1e10dae1d7a023c063011100e603483c4806b00a41ad402d805213642c9846101260182015c0270f2900a601482cf0056104400584211276183c1d2402b8056209c230842109b20634005402b814e1184014853b004e002c3ca873b068e243c353821d088604fc39388670b8a1abc23a87d305961d543b982ad01dd00a6000802900ca00d4230802b014e119401384210a7611cc3c180230026045426c84430f1a1e543b9873b068e243c3f0805b0f4a00b403b403580521624210888e80531044014800f006900a6005802908c2020c210807b077a1652014c78d00721084023859500520aa41de803300fe020a014c5350b9e00a402785250c8d013e1d085350a7611cc013805d01120d842f485270f461e2419f861b0ac900a62e7804f00521d6c1a085e8809f10842ca85cf060e013c04080590bd1013e2e78421009e094c03f80830a92136422186650f21013e2e780590f3e1cca011c4f500f2008a023c41107fd00e6208893a806b04c4022808e8047131c01184f4806701ec03c807080631084348402f904e014411b8033010900a602e808f011213140ab8252804b003c1f583fe804701940414013807601a4045400f80ae01241ff4009800a017433e8063000f022403d83bd00f21e040384005800a0d3c0b9800712c6002400987c70b0a0ffc1bd8175001d004e01383ff0d1e0a32004c007001212640028173069e0ff400983bd0f0201c40118027004a078c28f828c804b009c146851707ba10ac28781d1004a12543f18436804b1e443be86d70ace1d3a011c1eb0b0a0e2401740138c0a00240138023002610ac14680c90181008e0358027004a10ac01188370519009630280090fd200c4011c007001200140138613004a008c0144031895a0422014c28d0f8e10542e088dd05da0ee4465402580de001c01383dd051a1f1c01485c100ce139c17180c10df21f8c0124029804e0a3446e80c08047009c12e828c800f0024013851b0a5a001c21284190b0e01c401c802307ba0ffc20185130c0a187c2d687e900260bcc14640238012001c2c380390a5a109403884190a36009c30983ff0c0a187c2d385ad0fd2004c014814b095a008a014c0090a5a001c21280710832146c1ff86050b0e187c2d680130fd2169c01c80270c261104238814500470a3412e88dd1195004e0aa814c800f009c0028009093214b4003855d0c3a162428d83ff002601ac06086f912ee1f8c046401380e2) (ReplayFast.packedGroup 5 0x1e543b9842100020d1c3c1801d055e1d540d6887f0da200d623984430fe900560058015001d006605380a907fd00560058019000a00d400a803d05de108402780da807b0d143b98755055e06b4042887e802b006400282ff002a028c0d94035800a00762108291003a165a00ac0150ee50066005800f0027004c005401580861e543be873b0be60de4082878d0a2e0f7434e4013800a004c014811c80270d6c002c00b00121dcc0028794801f018c04780310552003a002c019000a1d5402e8063007a004c33c83450efa1ef42fc87210c2a14ec00a40058ee60e4c21380050e7500661468035003201dc01083fe803300d40608517000a113c1ee80590b5a006201ac0c1051a10ac021844f0dc60f7401a852f04ea032c4bb830480bf11cc404877c80b3145c02183dd081200da002c1290009015e49d800480ab03ec002405386620012027c2db0009012e0a1800480870c2c00240378b3e001201ac573000900c625a8004805f24dc002402b8a960012010c5590009007618d80048037155c0024017879e0012003c1c3000b001c00288e5002d001639d8093000a005e00387910aa61d5400587910c66148400b887d0135005e17d818d005d00160058755000a00ec081878d00160bec00b8291000e00043c88051089e07fc37d8849001a086c0528094800b001c2e587910f2a002c3dc80048033026421b4017803a1e4400381b70686005c01585f30d12207402787270d5e215c00581b7065a010c3be873301761cda00bc01d06861e440db8019000e005c30985f30d122074027871b0e4e1ff435788570016011c3a78055054a0bec056818b020208e42ca40178032000405f801d002e1e44013804b0ebd005e1a181e100aa0a9417d80270ef202b40808361070a005c1c1801b0061006600e80190f22001c2f9804f018200dc0054019800e030400c80070b9617a400387910a4200d200cc0070b9617a43c885210a4e006200ec02b0042002c3c880070be6013c1a2881d0e4e1abc34487e70d4e0d4400e844710fa09743ab401d8f2206dc1a28007003a2072027c3450a4e166a010c02b000e1e441a2881d11ca06dc00ec7270d5e088400e80208057024c015404b8aa6001a015c02b00960304003404b800213e402580270f161d7c15282fb010d012e27c8007003200d60028794803300043a980190ee20be43e3820f00a200d40e6877701921c0a00cc1030031011e3e384a3011a0e04056404187860c6404e83bc807f011402b80750115001e319800700161e44290803d80c60a44047401580c6025c2c68419001d001e3c8803f000e149c00a8794806f06dc01e847b058e)) (q (ReplayFast.packedGroup 4 0x400486930b9a001400184f10ea9000e01184f500050026002844b0262219c019803f005a012400483fe800f000400385f3000a0034451801d08420d241bf871b0ffa0044014835b1059004600085d309a2136c24a817b077a236c2ca400788e61cec0028421000e005c3538443027e02c431880570099001e00080050842228c26d83e502f60c1c1de826b0162014c02b400587261e540028007001f20b40004007801a0144003800f008a000417d81e100720a94056807d05d5003e17d81f30076086c152801e800b0014006c00f001a1d540c3800386b61084014802b0042135c26d83ff08861a9c001400d801a0462007c475000100360008475001a0b4c01d400d8eaa029417d8051054a1dcc0258849001a027c15040098b7216a401740018016002400580130002003c00880470039004e0078011014a0284210804f00310046007800100aa0e4a007c00b001e002c00880c100021e5412e890f068e1d5400e84210e321ef4390837f006a1a9a008c00b0182061c000825d0022172c02187950efa1cec2dd87550be60ac437084730032017c353887f0e36110c09f81a50ffa1ba403b85ad006d004605183810576061c0218067008211bc0178762800b00443ca4001800a009c002800100c61084018804f0049000600a80050026) (q (ReplayFast.packedGroup 1 0x14415280711045001608c802700071e540018001000e0c1c0028827001a0bbc210888700b611842494007800a209c17784210c6200a40264003800e) (ReplayFast.packedGroup 0 0x2c002800103c2003a000c005001e0004001801b05f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2451869 : (runProg 6 (evenMask 217) (s2451869,get4 s2451869 0) p2451869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h42 h58 h60 h64 h90 h100 h106 h116 h120 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u26 := (R (R (R Z4025 u42 42) u90 90) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have good : Claims4 f s2451869 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1002,(R u37 Z1913 37),(R u121 Z3132 121)⟩,⟨(R u71 Z365 71),Z1193,Z2358,Z3446⟩,⟨Z599,Z1447,(R Z2591 u116 116),Z3784⟩,⟨Z797,Z1580,Z2847,Z4063⟩⟩,⟨⟨Z61,Z1054,(R u120 (R u100 Z2054 100) 120),(R Z3206 u128 128)⟩,⟨Z440,(R u120 Z1224 120),Z2411,Z3531⟩,⟨Z673,Z1500,(R u60 Z2649 60),Z3876⟩,⟨(R u65 Z851 65),Z1600,(R u57 Z2925 57),Z4151⟩⟩,⟨⟨Z178,Z1104,Z2222,(R Z3261 u128 128)⟩,⟨(R Z515 u3 3),(R u121 Z1279 121),(R Z2459 u64 64),Z3610⟩,⟨(R u7 Z714 7),Z1516,Z2770,Z3961⟩,⟨Z902,(R Z1655 u128 128),(R u121 Z2943 121),Z902⟩⟩,⟨⟨(R Z295 u69 69),(R u7 Z1148 7),(R u101 Z2304 101),Z3336⟩,⟨Z553,(R Z1366 u28 28),(R u121 Z2516 121),Z3675⟩,⟨Z764,Z1553,(R u120 Z2795 120),Z3998⟩,⟨Z948,(R u100 Z1845 100),(R u121 Z3039 121),Z948⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1017,(R u101 Z1934 101),(R u121 Z3142 121)⟩,⟨(R u71 Z369 71),(R Z1205 u56 56),Z2370,Z3455⟩,⟨(R Z625 u5 5),Z1470,Z2615,Z3821⟩,⟨Z801,Z1584,(R u120 Z2889 120),Z4073⟩⟩,⟨⟨(R u65 Z65 65),Z1067,(R (R Z2086 u33 33) u42 42),(R Z3210 u128 128)⟩,⟨(R u26 Z454 26),(R u120 Z1228 120),Z2418,Z3566⟩,⟨Z689,Z1504,Z2700,Z3880⟩,⟨(R u26 Z869 26),Z1606,(R u121 Z2931 121),(R u26 Z869 26)⟩⟩,⟨⟨(R u100 Z183 100),Z1124,(R u60 Z2242 60),Z3318⟩,⟨Z525,(R (R (R u26 Z1310 26) u28 28) u58 58),Z2466,Z3616⟩,⟨(R u71 Z739 71),Z1520,(R Z2776 u56 56),(R (R Z3971 u42 42) u106 106)⟩,⟨(R Z911 u90 90),Z1712,Z2999,(R Z911 u90 90)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u71 Z1163 71),(R u101 Z2313 101),Z3384⟩,⟨(R Z570 u28 28),Z1388,(R u121 Z2529 121),Z3746⟩,⟨Z774,Z1557,Z2799,(R (R Z4008 u42 42) u106 106)⟩,⟨Z958,(R (R u100 Z1867 100) u116 116),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188),Z958⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1021 u116 116),(R u101 Z1939 101),(R u121 Z3150 121)⟩,⟨(R u1 Z392 1),Z1213,(R Z2377 u106 106),Z3503⟩,⟨Z637,Z1485,Z2637,Z3837⟩,⟨Z806,Z1589,(R u120 (R Z2908 u116 116) 120),(R (R Z4134 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1074 u69 69),Z2170,(R Z3234 u64 64)⟩,⟨Z477,(R u57 (R u26 Z1242 26) 57),(R Z2432 u103 103),Z3572⟩,⟨Z701,Z1508,(R u101 Z2729 101),Z3886⟩,⟨(R u26 Z878 26),(R (R Z1629 u28 28) u64 64),(R u121 Z2935 121),(R u26 Z878 26)⟩⟩,⟨⟨(R u100 Z187 100),Z1128,(R u100 Z2267 100),Z3322⟩,⟨Z532,(R (R (R u26 Z1314 26) u28 28) u58 58),(R Z2482 u128 128),Z3632⟩,⟨(R u71 Z746 71),Z1534,Z2784,Z3983⟩,⟨Z917,(R u100 Z1751 100),(R u60 (R u57 Z3003 57) 60),Z917⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u71 Z1171 71),Z2325,Z3397⟩,⟨Z591,Z1392,Z2554,Z3757⟩,⟨Z785,Z1562,(R (R Z2829 u39 39) u56 56),Z4035⟩,⟨(R Z969 u67 67),(R u37 Z1875 37),Z3105,(R Z969 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1046 u5 5),(R u120 (R u100 Z2049 100) 120),(R Z3183 u58 58)⟩,⟨(R u65 Z422 65),Z1220,Z2394,Z3519⟩,⟨Z653,Z1496,(R Z2642 u116 116),Z3868⟩,⟨(R u1 Z823 1),Z1594,(R u57 Z2919 57),Z4141⟩⟩,⟨⟨Z141,Z1088,Z2218,Z3257⟩,⟨Z496,(R u57 Z1251 57),Z2440,Z3579⟩,⟨Z705,(R u26 Z1512 26),Z2748,Z3945⟩,⟨(R u26 Z884 26),Z1644,(R u121 Z2939 121),(R u26 Z884 26)⟩⟩,⟨⟨Z290,(R u7 Z1139 7),(R u37 Z2281 37),Z3328⟩,⟨(R Z544 u67 67),Z1361,(R Z2486 u128 128),Z3663⟩,⟨Z754,Z1542,(R u120 Z2791 120),Z3992⟩,⟨(R Z940 u3 3),Z1765,(R u57 Z3015 57),(R Z940 u3 3)⟩⟩,⟨⟨(R u7 Z340 7),Z1177,Z2343,Z3433⟩,⟨Z595,Z1428,Z2577,Z3776⟩,⟨Z791,Z1566,(R u120 Z2837 120),Z4048⟩,⟨(R Z991 u28 28),(R u101 Z1891 101),(R u57 Z3112 57),(R Z991 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1004,Z1931,(R u121 Z3136 121)⟩,⟨(R u71 Z366 71),Z1194,Z2359,Z3449⟩,⟨Z609,Z1461,(R Z2593 u116 116),Z3789⟩,⟨Z798,Z1581,Z2850,(R (R Z4070 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z62 65),Z1058,(R u100 Z2055 100),(R Z3207 u128 128)⟩,⟨(R u26 Z443 26),Z1225,Z2412,Z3545⟩,⟨Z678,(R u26 Z1501 26),Z2651,Z3877⟩,⟨Z859,Z1603,(R u57 Z2927 57),Z4156⟩⟩,⟨⟨(R u100 Z180 100),Z1110,Z2223,(R Z3262 u128 128)⟩,⟨(R Z519 u3 3),(R u121 Z1280 121),Z2462,Z3613⟩,⟨(R u7 Z716 7),(R u26 Z1517 26),Z2771,Z3963⟩,⟨Z903,(R Z1656 u128 128),(R u121 Z2944 121),Z903⟩⟩,⟨⟨(R Z298 u69 69),(R u7 Z1149 7),(R u101 Z2307 101),Z3339⟩,⟨Z559,Z1369,(R u121 Z2519 121),Z3690⟩,⟨Z768,Z1554,Z2796,Z4000⟩,⟨Z950,(R u100 Z1859 100),(R u121 Z3040 121),Z950⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1018 u116 116),(R u101 Z1936 101),(R u121 Z3143 121)⟩,⟨(R u71 Z370 71),Z1209,Z2371,Z3469⟩,⟨Z628,Z1472,Z2616,Z3823⟩,⟨Z802,Z1585,(R u120 Z2895 120),Z4077⟩⟩,⟨⟨(R u65 Z66 65),(R Z1070 u69 69),(R u121 Z2102 121),Z3211⟩,⟨(R u26 Z457 26),Z1229,Z2420,Z3568⟩,⟨Z693,(R u26 Z1505 26),(R u37 Z2703 37),Z3881⟩,⟨(R u26 Z873 26),Z1608,(R u121 Z2932 121),(R u26 Z873 26)⟩⟩,⟨⟨Z184,Z1125,(R u100 Z2254 100),Z3319⟩,⟨Z526,(R (R (R u26 Z1311 26) u28 28) u58 58),Z2470,Z3618⟩,⟨(R u71 Z740 71),Z1528,(R u120 Z2780 120),Z3972⟩,⟨(R Z912 u90 90),(R (R (R Z1734 u33 33) u36 36) u42 42),(R u60 (R u57 Z3000 57) 60),(R Z912 u90 90)⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1165 71),(R u101 Z2317 101),Z3385⟩,⟨Z578,Z1389,(R u121 Z2532 121),Z3752⟩,⟨Z775,Z1558,Z2804,Z4011⟩,⟨Z961,(R (R u100 Z1868 100) u116 116),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188),Z961⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1022 u116 116),Z1957,Z3158⟩,⟨(R u1 Z398 1),(R u120 Z1215 120),(R Z2380 u106 106),Z3509⟩,⟨Z644,Z1490,Z2639,Z3854⟩,⟨Z808,Z1590,(R (R u120 Z2909 120) u128 128),(R (R Z4135 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z70 65),Z1076,Z2203,(R Z3235 u64 64)⟩,⟨(R (R Z490 u90 90) u106 106),(R u57 (R u26 Z1244 26) 57),(R Z2434 u103 103),Z3574⟩,⟨Z702,Z1509,(R u101 Z2732 101),Z3940⟩,⟨(R u26 Z879 26),(R (R Z1631 u28 28) u64 64),(R u121 Z2936 121),(R u26 Z879 26)⟩⟩,⟨⟨(R Z188 u67 67),Z1129,(R (R Z2272 u106 106) u124 124),Z3324⟩,⟨Z535,Z1341,Z2483,Z3641⟩,⟨(R u71 Z748 71),Z1535,Z2786,Z3984⟩,⟨Z924,(R u100 Z1754 100),(R u57 Z3010 57),Z924⟩⟩,⟨⟨Z334,(R u71 Z1172 71),Z2329,Z3412⟩,⟨Z592,Z1393,(R Z2563 u58 58),Z3762⟩,⟨Z787,Z1563,(R u120 Z2833 120),(R (R Z4041 u42 42) u106 106)⟩,⟨Z970,(R u37 Z1876 37),(R u57 Z3106 57),Z970⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1049 u5 5),(R u100 Z2050 100),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u65 Z424 65),(R u120 Z1221 120),Z2401,Z3522⟩,⟨Z656,Z1497,(R Z2643 u116 116),Z3873⟩,⟨(R u65 Z840 65),Z1595,(R u57 Z2920 57),Z4142⟩⟩,⟨⟨Z152,Z1089,Z2219,(R Z3258 u128 128)⟩,⟨Z499,(R u121 Z1274 121),Z2442,Z3589⟩,⟨(R u7 Z707 7),(R u26 Z1513 26),Z2753,(R (R Z3951 u42 42) u106 106)⟩,⟨Z891,Z1646,(R u121 Z2940 121),Z891⟩⟩,⟨⟨Z291,(R u7 Z1141 7),(R u37 Z2285 37),Z3331⟩,⟨(R Z545 u67 67),(R Z1363 u28 28),(R Z2487 u128 128),Z3665⟩,⟨Z758,Z1546,(R u120 Z2792 120),Z3993⟩,⟨Z944,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R u121 Z3036 121),Z944⟩⟩,⟨⟨(R u7 Z342 7),Z1182,Z2345,Z3437⟩,⟨Z596,Z1437,(R Z2588 u116 116),Z3778⟩,⟨Z794,Z1568,(R u120 Z2839 120),Z4050⟩,⟨(R Z992 u28 28),(R u101 Z1892 101),(R u57 Z3116 57),(R Z992 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1007,(R u101 Z1932 101),(R u121 Z3137 121)⟩,⟨(R u71 Z367 71),Z1196,Z2365,Z3452⟩,⟨(R Z620 u5 5),Z1468,Z2594,Z3810⟩,⟨Z799,Z1582,(R Z2858 u103 103),Z4071⟩⟩,⟨⟨(R u65 Z63 65),Z1060,(R u120 (R u100 Z2056 100) 120),(R Z3208 u128 128)⟩,⟨(R u26 Z446 26),(R u120 Z1226 120),Z2414,Z3563⟩,⟨Z679,Z1502,(R u60 Z2656 60),Z3878⟩,⟨Z864,Z1604,(R (R u57 Z2929 57) u58 58),Z4161⟩⟩,⟨⟨Z181,Z1121,(R u60 Z2229 60),Z3263⟩,⟨Z522,(R u26 Z1296 26),Z2463,Z3614⟩,⟨(R u71 Z733 71),(R u26 Z1518 26),Z2773,Z3964⟩,⟨Z906,(R Z1657 u128 128),(R u121 Z2945 121),Z906⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1158 71),(R u101 Z2310 101),Z3341⟩,⟨(R Z567 u28 28),Z1373,(R u121 Z2523 121),Z3701⟩,⟨Z770,Z1555,Z2797,Z4001⟩,⟨Z952,(R (R u100 Z1865 100) u116 116),(R u121 Z3041 121),Z952⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1019 u116 116),(R u101 Z1937 101),(R u121 Z3144 121)⟩,⟨Z386,Z1210,Z2375,Z3500⟩,⟨Z631,Z1474,Z2632,Z3830⟩,⟨Z803,Z1586,(R (R u120 (R Z2906 u116 116) 120) u128 128),(R (R Z4132 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1072 u69 69),(R u121 Z2106 121),(R Z3232 u64 64)⟩,⟨(R Z462 u42 42),Z1235,Z2421,Z3569⟩,⟨Z699,(R u26 Z1506 26),(R u37 Z2710 37),Z3882⟩,⟨(R u26 Z875 26),(R Z1627 u28 28),(R u121 Z2933 121),(R u26 Z875 26)⟩⟩,⟨⟨(R u100 Z185 100),Z1126,Z2256,Z3320⟩,⟨Z529,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2474,Z3619⟩,⟨(R u71 Z742 71),Z1529,(R u120 Z2781 120),Z3978⟩,⟨(R Z915 u90 90),(R (R (R Z1736 u33 33) u36 36) u42 42),(R u60 (R u57 Z3001 57) 60),(R Z915 u90 90)⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1167 71),(R u101 Z2320 101),Z3386⟩,⟨Z580,Z1390,Z2541,Z3753⟩,⟨Z778,Z1559,Z2806,Z4015⟩,⟨(R Z964 u67 67),(R (R u100 Z1869 100) u116 116),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188),(R Z964 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1023,(R (R (R Z2032 u36 36) u39 39) u56 56),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u65 Z415 65),(R u120 Z1217 120),Z2382,Z3512⟩,⟨(R Z647 u69 69),Z1494,Z2640,Z3861⟩,⟨(R u1 Z814 1),Z1591,(R (R u120 (R Z2910 u116 116) 120) u128 128),(R (R Z4138 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z71 65),Z1077,Z2214,(R Z3236 u64 64)⟩,⟨(R (R Z491 u90 90) u106 106),(R u57 (R u26 Z1245 26) 57),Z2435,Z3575⟩,⟨Z703,Z1510,(R u101 Z2734 101),Z3941⟩,⟨(R u26 Z881 26),(R (R Z1632 u28 28) u64 64),(R u121 Z2937 121),(R u26 Z881 26)⟩⟩,⟨⟨Z284,(R u7 Z1132 7),Z2276,Z3325⟩,⟨Z538,Z1355,(R Z2484 u128 128),Z3651⟩,⟨(R u71 Z749 71),Z1536,Z2788,(R (R Z3990 u42 42) u106 106)⟩,⟨Z926,Z1757,(R u57 Z3012 57),Z926⟩⟩,⟨⟨(R u7 Z337 7),(R u71 Z1174 71),Z2332,Z3424⟩,⟨Z593,Z1425,(R Z2565 u58 58),Z3763⟩,⟨Z788,Z1564,(R u120 Z2834 120),Z4042⟩,⟨Z977,(R u37 Z1885 37),(R u57 Z3110 57),Z977⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1050,(R u120 Z2051 120),Z3193⟩,⟨(R u65 Z428 65),Z1222,(R Z2404 u39 39),Z3524⟩,⟨Z659,Z1498,(R Z2644 u116 116),Z3874⟩,⟨(R u65 Z843 65),Z1597,(R u57 Z2922 57),Z4145⟩⟩,⟨⟨Z153,Z1097,Z2220,(R Z3259 u128 128)⟩,⟨Z503,(R u121 Z1276 121),Z2448,Z3591⟩,⟨(R u7 Z710 7),Z1514,Z2758,Z3952⟩,⟨Z894,Z1653,(R u121 Z2941 121),Z894⟩⟩,⟨⟨Z293,(R u7 Z1145 7),(R u37 Z2287 37),Z3333⟩,⟨Z546,(R Z1364 u28 28),(R u57 Z2490 57),Z3666⟩,⟨Z759,(R Z1547 u90 90),(R u120 Z2793 120),Z3994⟩,⟨Z945,(R u100 Z1799 100),(R u121 Z3037 121),Z945⟩⟩,⟨⟨Z360,Z1184,Z2349,Z3439⟩,⟨Z597,(R (R Z1442 u90 90) u124 124),(R Z2589 u116 116),Z3780⟩,⟨Z795,Z1569,(R u120 Z2841 120),(R (R Z4056 u42 42) u106 106)⟩,⟨(R Z996 u28 28),(R u101 Z1901 101),(R u57 Z3117 57),(R Z996 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1008,(R u101 Z1933 101),(R u121 Z3138 121)⟩,⟨(R u71 Z368 71),Z1199,Z2369,Z3454⟩,⟨(R Z621 u5 5),Z1469,Z2601,Z3820⟩,⟨Z800,Z1583,(R u120 Z2888 120),Z4072⟩⟩,⟨⟨(R u65 Z64 65),Z1064,(R u120 Z2057 120),Z3209⟩,⟨(R u26 Z452 26),(R u120 Z1227 120),Z2415,Z3564⟩,⟨Z685,Z1503,(R u60 Z2662 60),Z3879⟩,⟨(R u26 Z866 26),Z1605,(R u121 Z2930 121),Z4167⟩⟩,⟨⟨(R u100 Z182 100),Z1123,(R u60 Z2233 60),Z3317⟩,⟨Z523,(R (R u26 Z1309 26) u28 28),Z2465,Z3615⟩,⟨(R u71 Z736 71),(R u26 Z1519 26),(R Z2774 u56 56),Z3965⟩,⟨Z909,(R Z1658 u128 128),(R u121 Z2977 121),Z909⟩⟩,⟨⟨(R u7 Z305 7),(R u71 Z1161 71),(R u101 Z2311 101),Z3382⟩,⟨(R Z569 u28 28),Z1378,(R u121 Z2525 121),Z3706⟩,⟨Z772,Z1556,Z2798,Z4002⟩,⟨Z956,(R u100 Z1866 100),(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),Z956⟩⟩⟩,⟨⟨⟨Z35,(R Z1020 u116 116),(R u101 Z1938 101),(R u121 Z3149 121)⟩,⟨(R u1 Z389 1),(R u120 Z1212 120),(R Z2376 u106 106),Z3501⟩,⟨Z635,Z1479,Z2636,Z3833⟩,⟨Z804,Z1588,(R (R u120 (R Z2907 u116 116) 120) u128 128),(R (R Z4133 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1073 u69 69),(R u121 Z2109 121),(R Z3233 u64 64)⟩,⟨Z467,(R u57 (R u26 Z1239 26) 57),Z2427,Z3570⟩,⟨Z700,(R u26 Z1507 26),(R u37 Z2716 37),Z3883⟩,⟨Z877,(R (R Z1628 u28 28) u64 64),(R u121 Z2934 121),Z877⟩⟩,⟨⟨(R u100 Z186 100),Z1127,(R u100 Z2258 100),Z3321⟩,⟨Z531,(R (R u26 Z1313 26) u58 58),Z2476,Z3620⟩,⟨(R u71 Z745 71),Z1530,(R u120 Z2783 120),Z3982⟩,⟨(R Z916 u90 90),(R u100 Z1750 100),(R u60 (R u57 Z3002 57) 60),(R Z916 u90 90)⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1169 71),(R u101 Z2322 101),Z3390⟩,⟨Z583,Z1391,Z2545,Z3756⟩,⟨Z780,Z1560,Z2824,Z4034⟩,⟨(R Z966 u67 67),(R (R u100 Z1870 100) u116 116),(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188),(R Z966 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1032,(R u100 Z2048 100),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u65 Z418 65),Z1219,Z2392,Z3515⟩,⟨Z652,Z1495,(R Z2641 u116 116),Z3866⟩,⟨(R u1 Z817 1),Z1592,(R (R u120 (R Z2911 u116 116) 120) u128 128),(R (R Z4139 u42 42) u106 106)⟩⟩,⟨⟨Z87,Z1080,Z2217,Z3237⟩,⟨Z493,(R u57 Z1248 57),Z2436,Z3577⟩,⟨Z704,(R u26 Z1511 26),(R u101 Z2742 101),Z3943⟩,⟨(R u26 Z882 26),Z1643,(R u121 Z2938 121),(R u26 Z882 26)⟩⟩,⟨⟨Z287,(R u7 Z1135 7),(R u37 Z2278 37),Z3327⟩,⟨(R Z540 u67 67),Z1358,(R Z2485 u128 128),Z3661⟩,⟨(R u71 Z751 71),Z1541,(R u120 Z2790 120),Z3991⟩,⟨(R Z938 u3 3),(R (R Z1763 u97 97) u106 106),(R u57 Z3014 57),(R Z938 u3 3)⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z1175 71),Z2339,Z3427⟩,⟨Z594,Z1426,(R Z2566 u58 58),Z3775⟩,⟨Z790,Z1565,(R u120 Z2836 120),Z4044⟩,⟨Z983,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3111 57),Z983⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1051,(R u120 Z2053 120),(R Z3205 u128 128)⟩,⟨Z436,(R u120 Z1223 120),Z2409,Z3530⟩,⟨Z661,Z1499,(R Z2645 u116 116),Z3875⟩,⟨(R u65 Z849 65),Z1598,(R u57 Z2923 57),Z4146⟩⟩,⟨⟨Z158,Z1102,Z2221,(R Z3260 u128 128)⟩,⟨(R Z514 u3 3),(R u121 Z1277 121),Z2453,Z3596⟩,⟨(R u7 Z713 7),Z1515,Z2762,Z3954⟩,⟨Z897,(R Z1654 u128 128),(R u121 Z2942 121),Z897⟩⟩,⟨⟨(R Z294 u69 69),(R u7 Z1146 7),(R u37 Z2291 37),Z3335⟩,⟨Z550,(R Z1365 u28 28),(R u57 Z2493 57),Z3670⟩,⟨Z761,(R Z1551 u90 90),(R u120 Z2794 120),Z3997⟩,⟨Z947,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z3038 121),Z947⟩⟩,⟨⟨(R u71 Z362 71),Z1187,(R Z2351 u42 42),Z3443⟩,⟨Z598,(R (R Z1444 u90 90) u124 124),(R Z2590 u116 116),Z3783⟩,⟨Z796,Z1577,Z2843,Z4057⟩,⟨Z997,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3118 57),Z997⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2451869 ok2451869)
