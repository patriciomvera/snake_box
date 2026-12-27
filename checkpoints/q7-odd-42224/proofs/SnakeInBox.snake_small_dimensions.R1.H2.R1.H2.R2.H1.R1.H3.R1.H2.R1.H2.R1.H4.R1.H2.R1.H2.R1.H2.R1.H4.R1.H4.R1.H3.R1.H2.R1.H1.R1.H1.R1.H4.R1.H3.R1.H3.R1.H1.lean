import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2401053 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (lf 29140078338083) (lf 1794253) (lf 68726792429613)) (node (node (lf 112711552868493) (lf 139648178307096) (lf 112711552868493) (lf 112711552868493)) (lf 1400875) (lf 1761367) (lf 17114783927)) (node (node (lf 954848893111279762) (lf 123157516910646) (lf 954848893111279762) (lf 954848893111279762)) (lf 1387141674136125476) (lf 51132995575837) (lf 3416479)) (node (lf 1286173) (lf 34638576148527) (lf 15504023779) (lf 3391803))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (lf 95119098552453) (lf 663631) (lf 140203773452463)) (node (node (lf 1433759) (lf 139648446742556) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 9076798002144061472918) (lf 16980598971)) (node (node (lf 100615582834835) (lf 1597519) (lf 100615582834835) (lf 100615582834835)) (lf 1107986675685277862) (lf 121510330736797) (lf 3490067)) (node (lf 6936696433977169445004) (lf 565315) (lf 1099005867797004484) (lf 3195211))) (node (node (node (lf 13221798021) (lf 1597575) (lf 13221798021) (lf 13221798021)) (lf 56628540137507) (lf 1728595) (lf 679987)) (node (node (lf 1812127763) (lf 100067101294636) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 119311441764505) (lf 139105000128732)) (node (node (lf 10330573015638421454868) (lf 14362001487) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 94905178124557991190806554) (lf 140202833862871) (lf 3490077)) (node (lf 14966579351) (lf 13758931077) (lf 9076843046387410583718) (lf 3178841))) (node (node (node (lf 9739988966106397196292) (lf 17046757502) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8486322024707295297670) (lf 51133264076869) (lf 1728691)) (node (node (lf 29139004497941) (lf 1597492) (lf 29139004497941) (lf 29139004497941)) (lf 3557187619) (lf 14832853203) (lf 1040509)) (node (node (lf 7969822190145161560200) (lf 123159664394326) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661785629) (lf 123710025212121) (lf 3457325)) (node (lf 15100813465) (lf 15637995657) (lf 15638241449) (lf 3539301)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (lf 24741763391493) (lf 1925339) (lf 13429788191944845393964)) (node (node (lf 918828891648401540) (lf 100066027552796) (lf 918828891648401540) (lf 918828891648401540)) (lf 58827831877675) (lf 103367511432038939215151174) (lf 860249)) (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (lf 1387141674136010772) (lf 139103322218715) (lf 3547567)) (node (lf 85837127537679366701088780) (lf 69823216705567) (lf 15504007331) (lf 3211583))) (node (node (node (lf 4630585349) (lf 10469212167) (lf 4630585349) (lf 4630585349)) (lf 774711505958748292) (lf 1712335) (lf 15973810384)) (node (node (lf 2214731785) (lf 102265856147496) (lf 2214731785) (lf 2214731785)) (lf 59926403964965) (lf 5973401685) (lf 16846250171)) (node (node (lf 118209782161559) (lf 14362894422) (lf 118209782161559) (lf 118209782161559)) (lf 1107986125593821334) (lf 8265136760400524181660) (lf 3227927)) (node (lf 8117414155484147122316) (lf 1614019) (lf 1099004218327990436) (lf 3342667))) (node (node (node (lf 188423) (lf 14228185172) (lf 188423) (lf 188423)) (lf 96218610196643) (lf 6107619411) (lf 2007267)) (node (node (lf 12013707411) (lf 11543371820) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 15101272277) (lf 1139548161054572732)) (node (node (lf 88520954929301) (lf 15302516836) (lf 88520954929301) (lf 88520954929301)) (lf 1126003273486450858) (lf 122610245099679) (lf 3457315)) (node (lf 18143888220177) (lf 125908377247941) (lf 7047274597) (lf 3211615))) (node (node (node (lf 92919001391241) (lf 10200973336) (lf 92919001391241) (lf 92919001391241)) (lf 57727112241161) (lf 12544182333624451366932) (lf 16443547861)) (node (node (lf 46732801155093) (lf 14362001460) (lf 46732801155093) (lf 46732801155093)) (lf 3691405331) (lf 14967070875) (lf 211114689265760)) (node (node (lf 50031738724379) (lf 139652339056726) (lf 50031738724379) (lf 50031738724379)) (lf 11658900734477227884572) (lf 123709890896033) (lf 3375413)) (node (lf 87650737709102135901454371) (lf 1044953874766020804) (lf 7315742763) (lf 3539303)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (lf 55528088969221) (lf 7315497029) (lf 16040943847)) (node (node (lf 385041) (lf 10469629980) (lf 385041) (lf 385041)) (lf 102816082665643) (lf 119311441748119) (lf 8389615675)) (node (node (lf 30238650343447) (lf 13893058618) (lf 30238650343447) (lf 30238650343447)) (lf 65424633159703) (lf 139103053766813) (lf 3227913)) (node (lf 88521223397525) (lf 11732696719070564040734) (lf 57731139264549) (lf 3547567))) (node (node (node (lf 9463472261) (lf 11543830572) (lf 9463472261) (lf 9463472261)) (lf 1026915284316102788) (lf 15101206733) (lf 974947)) (node (node (lf 10805715085) (lf 116559507521576) (lf 10805715085) (lf 10805715085)) (lf 90673421238059478307602444) (lf 5973401625) (lf 8389615677)) (node (node (lf 118209782210711) (lf 15435874371) (lf 118209782210711) (lf 118209782210711)) (lf 12416524441) (lf 9298167940976408625308) (lf 3408153)) (node (lf 2080595991) (lf 1613893) (lf 108203214782563847118798918) (lf 3391829))) (node (node (node (lf 1237127) (lf 15033491552) (lf 1237127) (lf 1237127)) (lf 127005875314855) (lf 14698586323) (lf 2023651)) (node (node (lf 7748434236364146507923) (lf 123156845821996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452263) (lf 1008925627905638552) (lf 69826438225983)) (node (node (lf 101715631349911) (lf 17046683727) (lf 101715631349911) (lf 101715631349911)) (lf 1126002723126591642) (lf 9371954918371161129118) (lf 3408169)) (node (lf 10805829789) (lf 1630279) (lf 15638257893) (lf 3408225))) (node (node (node (lf 6198790635083801870468) (lf 10201194520) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10920940892388331929608) (lf 121510599237829) (lf 974935)) (node (node (lf 83418980732527781374738436) (lf 16912449588) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12282388643) (lf 68725718605909) (lf 3219847)) (node (node (lf 87421711769747) (lf 139653010145376) (lf 87421711769747) (lf 87421711769747)) (lf 103916399599773) (lf 1013431976446263456) (lf 3506485)) (node (lf 15235063971) (lf 1044953874766020744) (lf 16040943843) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (lf 55528894275589) (lf 14832738501) (lf 16040911023)) (node (node (lf 1302673) (lf 123155772080156) (lf 1302673) (lf 1302673)) (lf 102816082649251) (lf 122609976533143) (lf 8255135803)) (node (node (lf 47832447049751) (lf 125356808634426) (lf 47832447049751) (lf 47832447049751)) (lf 11437512780695877238806) (lf 139103322218701) (lf 3260687)) (node (lf 121508719730843) (lf 12617973920) (lf 13134568226422340206628) (lf 3227975))) (node (node (node (lf 10000375941) (lf 12214919222) (lf 10000375941) (lf 10000375941)) (lf 30239724216359) (lf 1843409) (lf 1007699)) (node (node (lf 14027071633) (lf 126455112319016) (lf 14027071633) (lf 14027071633)) (lf 103365704237220) (lf 6510288921) (lf 8389369917)) (node (node (lf 13745439023113) (lf 17046683715) (lf 13745439023113) (lf 13745439023113)) (lf 34638576050203) (lf 105785658228184424664121374) (lf 3244315)) (node (lf 10805829783) (lf 11953868503918561476612) (lf 131407277777063) (lf 3539285))) (node (node (node (lf 13745036271621) (lf 15436144742) (lf 13745036271621) (lf 13745036271621)) (lf 127005875364007) (lf 1744981) (lf 2056403)) (node (node (lf 29139004465171) (lf 139649520484396) (lf 29139004465171) (lf 29139004465171)) (lf 1369121227842879504) (lf 6241869851) (lf 140204511772910)) (node (node (lf 7969714099905612644488) (lf 125358553464916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570860085) (lf 6510338081) (lf 3195179)) (node (lf 123705863938201) (lf 8486466157489704943750) (lf 15638257833) (lf 3391845))) (node (node (node (lf 42334217805837) (lf 123155503644696) (lf 42334217805837) (lf 42334217805837)) (lf 1044936279962468516) (lf 9003002018649834406036) (lf 7986798647)) (node (node (lf 117108525703317) (lf 12214460470) (lf 117108525703317) (lf 117108525703317)) (lf 837769598262853778) (lf 53332555767837) (lf 3285391)) (node (node (lf 102815008776339) (lf 138553901154406) (lf 102815008776339) (lf 102815008776339)) (lf 16980091053) (lf 7181475939) (lf 3424567)) (node (lf 1351717) (lf 876635) (lf 68726792478821) (lf 3342703))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (lf 55528357404707) (lf 1925325) (lf 59930162339885)) (node (node (lf 95118293049477) (lf 92369446043676) (lf 95118293049477) (lf 95118293049477)) (lf 32438747504683) (lf 48934106587159) (lf 16577781975)) (node (node (lf 954846693886673028) (lf 125356540198966) (lf 954846693886673028) (lf 954846693886673028)) (lf 1387141674136125460) (lf 68725718556701) (lf 3449251)) (node (lf 51131384569883) (lf 34638576148511) (lf 15772459235) (lf 3244349))) (node (node (node (lf 872488965) (lf 3211649) (lf 872488965) (lf 872488965)) (lf 125905692598437) (lf 647239) (lf 9372022478413690945710)) (node (node (lf 927837191354318982) (lf 94569274638376) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944578930204834) (lf 9076798001593970114710) (lf 17114816747)) (node (node (lf 118207768879251) (lf 1695939) (lf 118207768879251) (lf 118207768879251)) (lf 1107986675685277846) (lf 139103053717661) (lf 3178773)) (node (lf 8117288054694580748428) (lf 581699) (lf 1099005867797004452) (lf 3244363))) (node (node (node (lf 7231862348606289805445) (lf 1105999) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 5839167571) (lf 13651140118577370775602)) (node (node (lf 82814444134824463330082835) (lf 102266124582956) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228259887) (lf 15101272279) (lf 139105000128700)) (node (node (lf 10330573011789929414664) (lf 15033172047) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 102816351084699) (lf 123710025162911) (lf 3522845)) (node (lf 999887088878043286) (lf 15369674949) (lf 9076870068535266164902) (lf 3277145))) (node (node (node (lf 9740061023700435124228) (lf 85772107743256) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1384489) (lf 48933972254741) (lf 9224480056518695862450)) (node (node (lf 46731190542357) (lf 647220) (lf 46731190542357) (lf 46731190542357)) (lf 3557187603) (lf 16846135515) (lf 8523849825)) (node (node (lf 1269787) (lf 125358687682646) (lf 1269787) (lf 1269787)) (lf 68723570810925) (lf 123710025212113) (lf 3522861)) (node (lf 15100813457) (lf 14027366537) (lf 1908905) (lf 3359079)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357437477) (lf 1053962173398220994) (lf 1957999)) (node (node (lf 918828892453732493) (lf 102265050841116) (lf 918828892453732493) (lf 918828892453732493)) (lf 10994736874783114616866) (lf 103367511432038939215151126) (lf 206716105719896)) (node (node (lf 17044108140563) (lf 12482797626) (lf 17044108140563) (lf 17044108140563)) (lf 1499191) (lf 123709890977949) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 69823216672815) (lf 15772442787) (lf 3244351))) (node (node (node (lf 2483200005) (lf 10470088732) (lf 2483200005) (lf 2483200005)) (lf 1026915284316102818) (lf 1695943) (lf 1949904)) (node (node (lf 3288473609) (lf 13087604776) (lf 3288473609) (lf 3288473609)) (lf 59927477755949) (lf 48934106603545) (lf 16846119099)) (node (node (lf 100615985488019) (lf 15033172035) (lf 100615985488019) (lf 100615985488019)) (lf 12416639145) (lf 9298167940976811344028) (lf 3277079)) (node (lf 8117414157133615890572) (lf 1630403) (lf 1099005867796758692) (lf 3195219))) (node (node (node (lf 319495) (lf 14362001415) (lf 319495) (lf 319495)) (lf 100616656707747) (lf 5839151123) (lf 2007251)) (node (node (lf 14161191059) (lf 13892943916) (lf 14161191059) (lf 14161191059)) (lf 7449600047) (lf 123709622493337) (lf 139104597278908)) (node (node (lf 84122774184073) (lf 15435874383) (lf 84122774184073) (lf 84122774184073)) (lf 1126003273486450842) (lf 140202699612319) (lf 3211559)) (node (lf 53328528777241) (lf 125907840311429) (lf 57731273498665) (lf 3244383))) (node (node (node (lf 10268844169) (lf 100065759117336) (lf 10268844169) (lf 10268844169)) (lf 57727112224777) (lf 12544200348022960848916) (lf 2023543)) (node (node (lf 46731190509573) (lf 15033172020) (lf 46731190509573) (lf 46731190509573)) (lf 3959840803) (lf 9224371956933029675162) (lf 3162371)) (node (node (lf 10404224882845128286226) (lf 125359358771296) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12685107373) (lf 1013431976714764496) (lf 3391797)) (node (lf 11208532131) (lf 972891882010476680) (lf 7449960491) (lf 3359083)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (lf 29140078338053) (lf 7315628109) (lf 17114718443)) (node (node (lf 647185) (lf 13892812828) (lf 647185) (lf 647185)) (lf 129204361732267) (lf 122610110881991) (lf 8523833451)) (node (node (lf 47830836387863) (lf 116560715481146) (lf 47830836387863) (lf 47830836387863)) (lf 11437260579116744491030) (lf 123709890928845) (lf 3162383)) (node (lf 88521223397517) (lf 12685090977) (lf 59930430971973) (lf 3178821))) (node (node (node (lf 10000343173) (lf 425991) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 1712333) (lf 974931)) (node (node (lf 14026940557) (lf 117659019165736) (lf 14026940557) (lf 14026940557)) (lf 103915460059301) (lf 6510288981) (lf 68727732019293)) (node (node (lf 6715326495144419672198) (lf 15436636262) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717040758936) (lf 1826911) (lf 3490073)) (node (lf 4228112407) (lf 55531042086981) (lf 108203214782563847118798886) (lf 3424597))) (node (node (node (lf 1368199) (lf 15301640199) (lf 1368199) (lf 1368199)) (lf 100617059360931) (lf 14295916691) (lf 2023635)) (node (node (lf 1220629) (lf 125355869110316) (lf 1220629) (lf 1220629)) (lf 130853629149350) (lf 1794139) (lf 115457101795695841518534718)) (node (node (lf 119307817394327) (lf 17047347326) (lf 119307817394327) (lf 119307817394327)) (lf 1548349) (lf 9371950412022486253726) (lf 3457321)) (node (lf 10805829785) (lf 12027664488512300269574) (lf 15638257893) (lf 3490145))) (node (node (node (lf 1155085) (lf 13892780056) (lf 1155085) (lf 1155085)) (lf 10920940892388331913224) (lf 121510330671253) (lf 974903)) (node (node (lf 86321931657363) (lf 17046683700) (lf 86321931657363) (lf 86321931657363)) (lf 12282388627) (lf 51133398294557) (lf 3227907)) (node (node (lf 102815008792731) (lf 126459138850916) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021037) (lf 1013430876934635680) (lf 3522869)) (node (lf 11476983971) (lf 1044953874766004360) (lf 16846282987) (lf 3162479)))) (node (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (lf 95119098552483) (lf 13758931085) (lf 17114718383)) (node (node (lf 1433745) (lf 125354795368476) (lf 1433745) (lf 1433745)) (lf 129205167055019) (lf 9076798002144061571270) (lf 17114833147)) (node (node (lf 84022336846697872777953286) (lf 126456320278586) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11437512784544503480342) (lf 123709890863261) (lf 3293455)) (node (lf 88521223348365) (lf 1540256) (lf 13134550210374361710628) (lf 3260743))) (node (node (node (lf 13221601413) (lf 12482723847) (lf 13221601413) (lf 13221601413)) (lf 56628003282983) (lf 15101206673) (lf 1007667)) (node (node (lf 936836693155217544) (lf 138549740404776) (lf 936836693155217544) (lf 936836693155217544)) (lf 95119165653132) (lf 12691792317210438565912) (lf 68726792364093)) (node (node (lf 48929945346069) (lf 17047249022) (lf 48929945346069) (lf 48929945346069)) (lf 94905178124558541550665770) (lf 105785658223678075989245982) (lf 3277083)) (node (lf 14966595743) (lf 11953940561512599404548) (lf 9076870068535266394310) (lf 3359063))) (node (node (node (lf 22541129293829) (lf 16912449543) (lf 22541129293829) (lf 22541129293829)) (lf 6715398561535624495238) (lf 48933972369477) (lf 2056371)) (node (node (lf 46731190509587) (lf 12214255668) (lf 46731190509587) (lf 46731190509587)) (lf 1466419) (lf 6107586587) (lf 140204511772894)) (node (node (lf 7969822190145161576596) (lf 126458065109076) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33539064438813) (lf 6510321753) (lf 3260715)) (node (lf 10805813393) (lf 14027382981) (lf 15638257833) (lf 3424613))) (node (node (node (lf 95117487743109) (lf 125354526933016) (lf 95117487743109) (lf 95117487743109)) (lf 1044928033423917192) (lf 9002984002601856041108) (lf 7986667575)) (node (node (lf 117108257235077) (lf 13893025846) (lf 117108257235077) (lf 117108257235077)) (lf 33538661834773) (lf 53332555702301) (lf 3293443)) (node (node (lf 120409073868947) (lf 139653412798566) (lf 120409073868947) (lf 120409073868947)) (lf 16980091037) (lf 6778806307) (lf 3473719)) (node (lf 24741763391523) (lf 12175328519692063703106) (lf 59930565189677) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (lf 55528894275619) (lf 1794255) (lf 68726792233005)) (node (node (lf 112711552966797) (lf 94568469331996) (lf 112711552966797) (lf 112711552966797)) (lf 58827026571307) (lf 48934106488855) (lf 16577781943)) (node (node (lf 954848892909928580) (lf 126456051843126) (lf 954848892909928580) (lf 954848892909928580)) (lf 1387137825643986964) (lf 105181121531399715726917660) (lf 3482023)) (node (lf 51131384602653) (lf 69823216705591) (lf 15369789603) (lf 3309885))) (node (node (node (lf 1409359877) (lf 3342721) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 778319) (lf 15973810384)) (node (node (lf 1187857) (lf 11274715176) (lf 1187857) (lf 1187857)) (lf 1053944579064422562) (lf 1777753) (lf 17114816731)) (node (node (lf 100615985504407) (lf 14227767363) (lf 100615985504407) (lf 100615985504407)) (lf 9076626847213796245654) (lf 139103053652125) (lf 3162391)) (node (lf 8117414157133615939732) (lf 680003) (lf 1044961022799544484) (lf 3260747))) (node (node (node (lf 1105927) (lf 1695879) (lf 1105927) (lf 1105927)) (lf 88858040197222780681601030) (lf 6107603027) (lf 2023669)) (node (node (lf 10134659219) (lf 11543273516) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 123709622509721) (lf 1139548161054572732)) (node (node (lf 10330573015638421454856) (lf 15034081376) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 138001260044443) (lf 140202833862815) (lf 3178785)) (node (lf 1318945) (lf 14295801989) (lf 9076870067985174806694) (lf 3359067))) (node (node (node (lf 10268778629) (lf 92369177608216) (lf 10268778629) (lf 10268778629)) (lf 22542605918217) (lf 12544200349672429731908) (lf 16980549861)) (node (node (lf 29138736029701) (lf 1695796) (lf 29138736029701) (lf 29138736029701)) (lf 3959873587) (lf 14832853147) (lf 1040481)) (node (node (lf 32437673631771) (lf 126458199326806) (lf 32437673631771) (lf 32437673631771)) (lf 68723570810909) (lf 123710025212065) (lf 3309873)) (node (lf 8264866511433774596240) (lf 14564237449) (lf 1925227) (lf 3408231)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (lf 29139809902597) (lf 1679437) (lf 61030076833839)) (node (node (lf 918828892453707908) (lf 10469531676) (lf 918828892453707908) (lf 918828892453707908)) (lf 10994736881380318601250) (lf 103367511405016791359471638) (lf 2056315)) (node (node (lf 30238247673875) (lf 13087752250) (lf 30238247673875) (lf 30238247673875)) (lf 34638307680279) (lf 139103053766869) (lf 3178761)) (node (lf 85837127663781805736280076) (lf 69823216672799) (lf 1876069) (lf 3277119))) (node (node (node (lf 4630683653) (lf 11275395112) (lf 4630683653) (lf 4630683653)) (lf 1026913085091496068) (lf 1827023) (lf 15973810384)) (node (node (lf 5435957257) (lf 11274936360) (lf 5435957257) (lf 5435957257)) (lf 59927477723149) (lf 6510288983) (lf 2072701)) (node (node (lf 118208171532435) (lf 15033983072) (lf 118208171532435) (lf 118208171532435)) (lf 12416639129) (lf 9298167940976811278492) (lf 3326231)) (node (lf 1302559) (lf 1728707) (lf 1892455) (lf 3227987))) (node (node (node (lf 581639) (lf 14362402902) (lf 581639) (lf 581639)) (lf 100617059377319) (lf 102157552558725185994768402) (lf 2007219)) (node (node (lf 10403111059) (lf 116559775957036) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 14564368537) (lf 2089087)) (node (node (lf 119307280507029) (lf 16912449615) (lf 119307280507029) (lf 119307280507029)) (lf 1126003273486385306) (lf 140202699579551) (lf 3260711)) (node (lf 53328528744465) (lf 125908377182341) (lf 7047274537) (lf 3277151))) (node (node (node (lf 11342585993) (lf 102264782405656) (lf 11342585993) (lf 11342585993)) (lf 10920940892388331929636) (lf 12544200349672429617172) (lf 1040503)) (node (node (lf 46732801187861) (lf 15301640244) (lf 46732801187861) (lf 46732801187861)) (lf 3959840787) (lf 1810525) (lf 3187075)) (node (node (lf 10404368998033204142098) (lf 126458870415456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12685107357) (lf 1013431976714764448) (lf 3424565)) (node (lf 11476967587) (lf 1044949476048404616) (lf 7181459499) (lf 3441003)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 14027432133) (lf 16040943791)) (node (node (lf 9961593105864873607174) (lf 116558702215196) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102815948431523) (lf 135804653084887) (lf 8523833435)) (node (node (lf 47832447000599) (lf 117660227125306) (lf 47832447000599) (lf 47832447000599)) (lf 11437512784544503578662) (lf 139103322218709) (lf 3211535)) (node (lf 121506840682651) (lf 12617973920) (lf 59930162274341) (lf 3195205))) (node (node (node (lf 11074084997) (lf 1105972) (lf 11074084997) (lf 11074084997)) (lf 30239321546787) (lf 15101206733) (lf 974899)) (node (node (lf 10805715081) (lf 123156577386536) (lf 10805715081) (lf 10805715081)) (lf 95119232770189) (lf 53332287332377) (lf 8389501021)) (node (node (lf 7895918115861830975622) (lf 16912449603) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1531963) (lf 69825364451415) (lf 3522841)) (node (lf 6375858207) (lf 46734412128261) (lf 108203214755541699262988326) (lf 3473749))) (node (node (node (lf 1630343) (lf 15301927012) (lf 1630343) (lf 1630343)) (lf 127005338427555) (lf 14698602707) (lf 2023603)) (node (node (lf 29138736029715) (lf 126455380754476) (lf 29138736029715) (lf 29138736029715)) (lf 26941189365801) (lf 6376104027) (lf 140204578824415)) (node (node (lf 119307280490633) (lf 117661971955796) (lf 119307280490633) (lf 119307280490633)) (lf 33539064504365) (lf 1843297) (lf 3522857)) (node (lf 15100813471) (lf 12027736546106338197510) (lf 128108608659625) (lf 3514795))) (node (node (node (lf 24740957921293) (lf 116558433779736) (lf 24740957921293) (lf 24740957921293)) (lf 128105521160357) (lf 9003002018649834406084) (lf 8523800631)) (node (node (lf 117108257235091) (lf 102266795671606) (lf 117108257235091) (lf 117108257235091)) (lf 12550824099) (lf 53332555767885) (lf 3252619)) (node (node (lf 102814874558611) (lf 138553766936676) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021021) (lf 1859683) (lf 3359031)) (node (lf 12013854883) (lf 745549) (lf 16040943787) (lf 3285391)))) (node (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (lf 125905424130211) (lf 14832738445) (lf 140203773485287)) (node (node (lf 1302663) (lf 126454307012636) (lf 1302663) (lf 1302663)) (lf 129205167022243) (lf 9076798002144061571222) (lf 16980599019)) (node (node (lf 84023517438318590189256710) (lf 138550948364346) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101717107859607) (lf 139103322218653) (lf 3326223)) (node (lf 121506840682637) (lf 1507488) (lf 13134568224772871192612) (lf 3342663))) (node (node (node (lf 11074183301) (lf 12483354682) (lf 11074183301) (lf 11074183301)) (lf 56628540153895) (lf 1712273) (lf 811091)) (node (node (lf 1543675923) (lf 139649252048936) (lf 1543675923) (lf 1543675923)) (lf 103365704237196) (lf 123709622509781) (lf 14020088513050138345532)) (node (node (lf 48929945346057) (lf 14227767375) (lf 48929945346057) (lf 48929945346057)) (lf 94905178124558541550665754) (lf 123710025195735) (lf 3440925)) (node (lf 10671579287) (lf 14295867589) (lf 9076870068535266394278) (lf 3408215))) (node (node (node (lf 22541666164741) (lf 16912539772) (lf 22541666164741) (lf 22541666164741)) (lf 8486285992611741450374) (lf 51132995625029) (lf 1859795)) (node (node (lf 46732801122323) (lf 12482723892) (lf 46732801122323) (lf 46732801122323)) (lf 3691421747) (lf 104576584825608357357961242) (lf 140204511707358)) (node (node (lf 7969822186296669536392) (lf 138552693194836) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570860077) (lf 6510288929) (lf 3309867)) (node (lf 15100813469) (lf 15637995717) (lf 1908965) (lf 3457381))) (node (node (node (lf 95118293082253) (lf 126454038577176) (lf 95118293082253) (lf 95118293082253)) (lf 1044936279962468488) (lf 9003002017000365523092) (lf 17114783975)) (node (node (lf 117108525670533) (lf 116560447045686) (lf 117108525670533) (lf 117108525670533)) (lf 33538661720085) (lf 68725987057693) (lf 3326211)) (node (node (lf 981871590655615122) (lf 139654889193596) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905906333) (lf 7181492323) (lf 3522871)) (node (lf 29139809902627) (lf 1695949) (lf 68726792478765) (lf 3359091))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (lf 29140078370853) (lf 1794243) (lf 13429788191944845590604)) (node (node (lf 918820095555379332) (lf 10469408796) (lf 918820095555379332) (lf 918820095555379332)) (lf 32438613270563) (lf 52232641372183) (lf 16577650871)) (node (node (lf 954848893111279748) (lf 138550679928886) (lf 954848893111279748) (lf 954848893111279748)) (lf 11363464594523139899412) (lf 123709890978005) (lf 3514795)) (node (lf 85835946946058649289785356) (lf 69823216705583) (lf 15772475619) (lf 3162431))) (node (node (node (lf 2483101701) (lf 10201653272) (lf 2483101701) (lf 2483101701)) (lf 125905692565637) (lf 909391) (lf 1949928)) (node (node (lf 1140957193) (lf 100066832859176) (lf 1140957193) (lf 1140957193)) (lf 1417261) (lf 53332287348821) (lf 17114816699)) (node (node (lf 118208171548823) (lf 14228676692) (lf 118208171548823) (lf 118208171548823)) (lf 1107986675685179542) (lf 9298167940976811344076) (lf 3211543)) (node (lf 8117414157133615939724) (lf 811075) (lf 9003056068993060733092) (lf 3293515))) (node (node (node (lf 73735) (lf 14227767303) (lf 73735) (lf 73735)) (lf 88859811084653856798556166) (lf 5704933395) (lf 2056437)) (node (node (lf 10403094675) (lf 13087637548) (lf 10403094675) (lf 10403094675)) (lf 4228243495) (lf 14564384921) (lf 139104999932092)) (node (node (lf 10330573015638421438472) (lf 15301640271) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 846779546229620890) (lf 140202699612375) (lf 3359011)) (node (lf 18144022470681) (lf 15369543813) (lf 1908841) (lf 3277149))) (node (node (node (lf 11342520453) (lf 94568200896536) (lf 11342520453) (lf 11342520453)) (lf 57727112241189) (lf 12544200349672429731860) (lf 16980549845)) (node (node (lf 46730922074117) (lf 14227767348) (lf 46730922074117) (lf 46730922074117)) (lf 3691405347) (lf 14967070931) (lf 1024097)) (node (node (lf 32437539397651) (lf 138552827412566) (lf 32437539397651) (lf 32437539397651)) (lf 68723570745373) (lf 123710025113761) (lf 3326257)) (node (lf 2886000675) (lf 15637979273) (lf 7449976939) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (lf 55528894308389) (lf 6241755205) (lf 13503584176538449985582)) (node (node (lf 253969) (lf 13087506460) (lf 253969) (lf 253969)) (lf 96218878664867) (lf 103367511432038939215052822) (lf 8523849851)) (node (node (lf 47830433718291) (lf 12482895930) (lf 47830433718291) (lf 47830433718291)) (lf 30239992635415) (lf 121510733455517) (lf 3211529)) (node (lf 85837127663781805736230924) (lf 11732696719070832476190) (lf 57731139264581) (lf 3350935))) (node (node (node (lf 4630814725) (lf 11543085063) (lf 4630814725) (lf 4630814725)) (lf 1026915284114751620) (lf 1958095) (lf 1900752)) (node (node (lf 9731940489) (lf 13892911144) (lf 9731940489) (lf 9731940489)) (lf 90671650296583557193433100) (lf 53332287348761) (lf 8389615725)) (node (node (lf 118209782145171) (lf 15302418532) (lf 118209782145171) (lf 118209782145171)) (lf 101717107875993) (lf 9298154428528259072156) (lf 3375385)) (node (lf 4228128799) (lf 1859779) (lf 57731273252903) (lf 3375445))) (node (node (node (lf 1122439) (lf 15033171975) (lf 1122439) (lf 1122439)) (lf 127005338443943) (lf 14430150867) (lf 2056439)) (node (node (lf 14161240211) (lf 117659287601196) (lf 14161240211) (lf 14161240211)) (lf 16040452267) (lf 15101272217) (lf 8523735103)) (node (node (lf 88520954929289) (lf 16913129596) (lf 88520954929289) (lf 88520954929289)) (lf 9224218816401005428890) (lf 8265145767599913156766) (lf 3375401)) (node (lf 10625756950164884652048) (lf 8412670172895966150788) (lf 7047258153) (lf 3318163))) (node (node (node (lf 11342651529) (lf 13087473688) (lf 11342651529) (lf 11342651529)) (lf 10920940888539839889416) (lf 119311307530437) (lf 974951)) (node (node (lf 46732801122309) (lf 15435874356) (lf 46732801122309) (lf 46732801122309)) (lf 12550856883) (lf 53332555817045) (lf 3195139)) (node (node (lf 10404369013426501148690) (lf 138553498501216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16980091067) (lf 1013431976714698912) (lf 3473717)) (node (lf 12013838499) (lf 1044953874094915720) (lf 109412288176133265261609002) (lf 3178861)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (lf 55528357404677) (lf 14832771277) (lf 17114718439)) (node (node (lf 1187975) (lf 117658213859356) (lf 1187975) (lf 1187975)) (lf 129205167038635) (lf 122610110881943) (lf 8523833403)) (node (node (lf 47832446984211) (lf 123157785346106) (lf 47832446984211) (lf 47832446984211)) (lf 11437512784544503578646) (lf 123709890928797) (lf 3244303)) (node (lf 103914386186389) (lf 1540280) (lf 13134568226422340206660) (lf 3211591))) (node (node (node (lf 13221568645) (lf 12214255623) (lf 13221568645) (lf 13221568645)) (lf 56627600613411) (lf 123709085556881) (lf 1007715)) (node (node (lf 14026940553) (lf 125355600674856) (lf 14026940553) (lf 14026940553)) (lf 846771849111306380) (lf 5973385241) (lf 8389500989)) (node (node (lf 1253401) (lf 16913031292) (lf 1253401) (lf 1253401)) (lf 33539064422427) (lf 105784551419033653416149022) (lf 3195163)) (node (lf 10805829787) (lf 55531042021381) (lf 108203214782563847118569510) (lf 3490133))) (node (node (node (lf 1122313) (lf 15435874311) (lf 1122313) (lf 1122313)) (lf 127005875298467) (lf 14430134419) (lf 2056419)) (node (node (lf 46730922074131) (lf 138550008840236) (lf 46730922074131) (lf 46730922074131)) (lf 26941055115281) (lf 6241869907) (lf 1148555360443678942)) (node (node (lf 6789122479188201341064) (lf 123159530176596) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33539064504349) (lf 53332690051105) (lf 3162411)) (node (lf 10805813401) (lf 15503909063) (lf 1908967) (lf 3375461))) (node (node (node (lf 24740957888517) (lf 117657945423896) (lf 24740957888517) (lf 24740957888517)) (lf 828755251310133384) (lf 8117540287063797563540) (lf 7986798679)) (node (node (lf 117108525670547) (lf 13087719478) (lf 117108525670547) (lf 117108525670547)) (lf 12550824083) (lf 68725987057749) (lf 3260675)) (node (node (lf 120409073885339) (lf 139653278580836) (lf 120409073885339) (lf 120409073885339)) (lf 12684992669) (lf 6913040483) (lf 3408183)) (node (lf 8338730055520019054755) (lf 876621) (lf 1126030764498763946) (lf 3309935)))) (node (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565667) (lf 990906280989720716) (lf 140203773485231)) (node (node (lf 1433735) (lf 138548935098396) (lf 1433735) (lf 1433735)) (lf 837765199746654370) (lf 9076770979996205891734) (lf 16980599003)) (node (node (lf 84023517546408279781031942) (lf 139650460008506) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 828762948696850582) (lf 139103053717709) (lf 3358995)) (node (lf 121508719730829) (lf 12617973920) (lf 13134568226422339960868) (lf 3162443))) (node (node (node (lf 13221666949) (lf 1105987) (lf 13221666949) (lf 13221666949)) (lf 30239724199971) (lf 15101206673) (lf 811059)) (node (node (lf 1812111379) (lf 11543150636) (lf 1812111379) (lf 1812111379)) (lf 103365704188044) (lf 14564384981) (lf 139104664395965)) (node (node (lf 10330320810210796666888) (lf 14228774996) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 94905178115550791936065562) (lf 140202833862875) (lf 3473693)) (node (lf 14966579355) (lf 15369609413) (lf 8781695141208057757862) (lf 3539287))) (node (node (node (lf 22541666230281) (lf 17046683655) (lf 22541666230281) (lf 22541666230281)) (lf 8486322021408760414342) (lf 46734814781461) (lf 1859763)) (node (node (lf 15944596496389) (lf 548916) (lf 15944596496389) (lf 15944596496389)) (lf 3959857203) (lf 14967087323) (lf 140204243271902)) (node (node (lf 7969822190145161576584) (lf 139652204838996) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723570860061) (lf 106389051217826615441096736) (lf 3440941)) (node (lf 10805780625) (lf 15638077639) (lf 15638241449) (lf 3506533))) (node (node (node (lf 112710479126669) (lf 138548666662936) (lf 112710479126669) (lf 112710479126669)) (lf 1044936279962452104) (lf 9003002018649834291348) (lf 17114783959)) (node (node (lf 702645114753925252) (lf 117659958689846) (lf 702645114753925252) (lf 702645114753925252)) (lf 11363464594523139899412) (lf 68725718556749) (lf 3350935)) (node (lf 981886983952621714) (lf 1135011022429847708) (lf 6913024035) (lf 3359035)) (node (lf 55528088969251) (lf 1679555) (lf 68726792429645) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p2401053 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13f445888bb14bf0de452ec6670d861b2c34e89a689fb0d9427e818e94ab177452a4a5b8cca29661bc8a1294ab016c02c8865105a22ac0108a55116219a426683c31466168252bc1e102b128ce334865d0b0a28cc23d4a55811e024402c805b048a00a401288a5004e0c3c18287710e0e1edc5208a53949222d251fc44308d128764e488a4862319fc24e42778042015c0118029004a009c02c805b01560424119808f01220914188830f03ee287413b8a3f10ce28ac43d83050ede1c143ee8a4500b2293402c8027005229542e48a5294ab166c2bb8a538dca21f43138a518c2e2202527ca41149b21e4524c4390c5d29162e385db0b3615dc43e4a3f80ae08cc1988a1e944f0f5c2e04a1f8bc609f250dc11d02de1c9c359c8130e6d09de43486b3143609da50eca1d13930d8417f82af13921db250eca2710d12726404875e8d6723b42f08a1e87eb28dc34541f787ea07dc359805b00b2024450e808f048a0c3c01380250052001400089c911491ace048805b07ea07dc0478059048a0c3c35980590122016c50e8027004a00a40028001139221a2359c09100b60fd40fb808f00b2091418781090d66024402d8a1d0466009c012802900ae0084002800104ee2726182876f0e0a1f744e44277866222fc13b821b11c220d452288e68d67024402d83f503ee023c02c8245061e0c441198109004e009401480570d660c1450d49c98b3616742f4828b0eb21bc43a585c9048d1d5e378872702391ace048805b143a023c02c8245061e0c4401380250052001400180010ed21dbc3b8870b0e0a1c1c3fe87dd0f6e16742f4828b0eae1d6437686f10fde1c9c08e8443139211ac35985010c11287600280010aee15e4123828b147e1d2a50dc33104fa171c2ed88ef0aee166c3ec8701100a1a2c25284b302be078447543378e061cf40c741f787ea0a04047809100b2016c122830f046602a401380250046008450d8a1d115620b445188b710ca29244588669099a0f0c182876d0e061cf419b818f09da11d432e866108a6007c10f81f6866f0d4c19b8365115222ec525c6a10d852926182876d0e061cf452484ed0a0622ec33283790d9529260c78353066e0d9445488bb0d4228f633286c2943b01641fa823300ae2874433887b1457088c5154a1d87ea08cc08480570042287451e8a47948e088c10e88cd118e20c400f8331148713345214a4791a6215449789590662086c522c4cd003e290e07a815c943b286c047809100b2016c122830f0466009c01283050ee21c1c3db8109004a00a402b8a430bc22872521c331145a290627c84b308d928fe4098758947b0cc413b4a1b80b622941fa823300ae286a51bc9a31009286e50d88ed1457178413d4a1b91da088c45f43f580b20fd41b088690466016c02b8a2887f30244002875907f2286a493c927003d1d3621c83f087eb08cc047809100b2016c122830f00020fd405580a90126009c01280290046001c0028a2b05fe1d343b6876f0f3e1e8438187050dda1bc439e875f0fba1fbc3a5818f0562091c2f48a37147715dc2e4859a9473212449f80a2946f1ad43034a35887215ca519c0f5003d28c62218a309457016c119805900ae28aa518c4a908d128be486883d003d1d6e45a8a210eb528b64b583f70eb7133c0af43f783c225aa1fac0ab0152016c02c8091011e009c012802300ae001400183f507ee28b41ad816f051a1cec3fa875a945b28ac17f876d0e061cf43af818f08260ac2515c86914532294513c5e3143d289626781e102bd288e2ee88ec9443078445a4a1f914a2876198827c87f30fe40b4828c94371e8439b8093011e001c001816f05120fea3a6c36105fe1db4381873d0ebe063c158841309b217a41fd4245800a000c000811b048a1cac3fa874c8e4b20443924a19837e05f250bc775103e1cba38ac09507f61c5440987a088df197423785a6942b148c3624a138d361b0a508c51508f11f4e3ea87d2941f113c24f477d8e121df240ec81f1039201e4048806941b1f8c2d94a0b9376200a504c1bd019a04ca503c1ef140b0bcc00f4a038b0216f2500c8210ef320243bc49ff847a16ca4fec51b0a16102a4fdc7090ee527e6227849a93ef0c642d7848c93eb050c4f9c76b13e3205c39849ef938e1dc24eec33113d227741ce49ed8ffa190a4f5c1d3014527a60e9839c93cf0254031871310221c324f2c1730695278e33c85b30c7e0c624f0c79d13bf025437f871c93bb077c05149db840e0c024ecc2150601275e0bc801e93ab07cc13049d386a60e6a4e8c1d503c6028a4e7c4a5139b1dcc3458709101d272e10783009393110c32149c78e0e1eda4e2c7090f71270e16f830293830afc15e81ed054926fe28385130815205640b8814937b26e440149bb903e1f8a4dcc81f0ee926de2ef89b584fe02dc31749b38016025437788130e2926c600586f38dea1bca4d7c76f135b1fec3ee49ab88aa128a4d4c2dd0605269e286851f0815269620b862e9347205c3d849a18a121464205499f8766267600583fb0de620043d1499b8a2a1b024ccc8050d15265e381876c8dfb002c37f86fc932b205c4024993900a264640b876a931f1a8c352840a931b0ddc4c5c1dd073526262ec825104f9261e11e85b30c7e0c524c2c5110a4a102a4c1c4ad097221da4c0c955095a255a4bfc3c308e9) (ReplayFast.packedGroup 6 0xbfe0c382ff03ef265c39e416b80b6298c452805b00b2298c43281f71106042402b81d7155a22c439b87b70e0e1dc40b54aad899a03e40ac428d855e0ac42f4828c94c7298c02c886903ee218c0b587710e0e1edc39b8875155a0774264851714692ac62188572955f1a7434f840a955b21e437286e7110221fc555c69b1553199c553c523154b0dec3624a6383ee042402b8a63110e2a8e1988a2503ae23ac3738a5311e12a86512889894c707dc0848057004205ac3b887070f6e1cdc510c33107f328841fc86f5099a255c0eb86e712ba294e1bd83989443223c41588950f6b290c394c7b5003d1bd60eb815e82d707dc02c808f004e0094001800114fa0c1408d82df0e5205ac37a87388fc707643edc439099e15ca39bc1f700b2023c012802900060004518811d0e4e1bc439b816d09b6136423547d1913a28ec44d47b58bc61e6e13e81eb04fd13f612680a289f727bc2344487844609fa1fcc4cf03b2057a19cc9ef060d09de17b82f5003d07de13b85c700b6016419c8865115e22ac0fb8109015a02ac0548093011e009c01280290046015c0038003000222942ee85d7116e22e4337857714761f5c3ec87db0fba1c2c38087030e0a1f8c3e8873d0ebe1dbc3da85b514fa046c45387270e560cb437886f90eb61e6c52084fd07a622c445d8485090e297c2af88a3030613ec1fc82ae84ef015c0118025004e016c05481090672016443288af1156229452984cd04ee228c52f88bb06ca0c243b687030e7a13f445a8a2114c60562529c0230052009402d80a9067222940b188b114a609141a9835706ca1b9445488bb117a1a9c54fc6c30c9a0d2a529c33900b6294a54ec5810b412a6e4c98a7c953310643604a978c36028a54ac69b0d812a4e30b86d8951b1a6c545c6650d812a263fa879a94bb1c144054a4f8d4e0d4250dc3d70d06127a503c7b310121cf219cc5e300b20ce454480230052009401380a5015204240b181f710d221cc4138a07065621ac33982dd14fa1da43b6876f0ee21c2c38187050e0e1dd439e87dd0f6e0c5450d822310f628ec527887d10ea297430c86269437016419c8a07065621ac33981f700ae008c0148025004e0294054810902c621a416e8a7d0ed21c2c3ba83150ee21c1c3db876f0e0a1f743b687030e7a2a24439882704f6286c43d8a3b149e21f443a824f14bb028c52e837906d60e4c43f886d038613f41c288790a8a220252ec87310de0e6c0ea887909fa297443f4a1b80b20ce450d88750cd20f0c2d54a1b80b20ce4503832b10d60094013886914fa1dc438387b714362932503c05906722a240108057004600a40128027014a02a4084816310d221cc413886f04fa09fc0f5822310f629ec0518a8d10d60944545835306ae21b45038a9186462a3e327834a951b29f43b687030e7a0e5c1ce837903aa21e427e887e9517016441380a9011e009c01280290046000c000887d04c228ec18587db0fba046c38187050e4e1cf43b786f1031e0c1c39b84d905be05ba53dca69049e21ac53d887c9513016419c886904ee219a40dc7fb10352a1e33483c30b4d2a1610d824904f52a0e12582f106492a064fd830494fb0b7418243398672042405480a5004e0094014802300ae008453a89238bc6248a523c6810db1248e19882a704fe09f410d80531246291c5408a7d13d228e253eca69049e29f2540c4cd148629fe00f83a907560fba53ec8fd12b629ee16e8a738aee1724535c305145b26bc2cd4923866209f4029827f0446289422c8a2d14d6129426389230146074c5398961088611a43db87070ee20c2453cc353072929de33982dd0629248e1fe8923085210ac1e783ec945b0cc413e8a2514d2093c539896d12020b74182876f0ff628b42bb85c90fba166a53ac5e30662289413f827d0436014c47088eb003e290c4738a73848a29861a98396943702a402c808f004e009401480230006000453084f908d60d5c26d8443143529c63ee87fb0f6929be1268327863e19541934a6d84960bc418f4a6b82be074c53280a294d3093413e4a678e0a1dba532c42908560fc2530c4f9031e1cf4381876d0f660c1c320846a848b091452047438e121d0a39dc7fb0ec10ce608480a9004a00a4011805700421cec2f18338932b26543ec4339917e0cc451288d11062231c530858d0672291c4668669099a0f0c51985a686730cc40c08459148213e43d987030e7a063c27e835311ae199419c4a6186620cda39dc10901520094014802300ae008413b83310e76178c19b4a55902e1f6239dc8e10bc220d451288eb04fe087400f8a4311ce1cec3328a1d8dce23c239dc18108b2290427c87b30e061cf40c786e706a60ce447843f589660fd45204339873e18bc36186cb03c210cc34f852884ef07dc05580a900b2024c0478027004a008c003800300020d8418487690eda1c2c38187750e7a1d7c0c782b1055e136420985e907f60fe43d286f10df21c9c39d811b023a05bc33d8276866f09fc13e81eb045d09de1728339062909163d984f9066d07de0fb827704890c3e1f883ef082a0f3a122c05b00b2023c0488245061e02ac0548027004a00a40118a1d1146229452a88b7060a1db43b787710e061c14383873d0fba1edc53085c70b3615dc2eb88b894c322945308a5294c710e41f984730ae5298645788ab1482)) (q (ReplayFast.packedGroup 6 0x29320b8c44509e211aa068c0590236008c0128027015205ac43480d106de0dec436873f10c5034602c811b0042015c0148025004e02944348873104e21bc06882af10c60a3443682df02e2176c2f0887d14e621ea0b8c86f104e21cc1578863051a21b41aa886702e2104c43a428d84ee1ed20b8c459055e218c439886f05be0d5443383050ede1dc438287070fba1edc518887702e20a3418784a508da13b436542af90e6209c437835706c221b443382770d420d241a581f785220a543a040d180b2046c01080230052009401380a5015221a4439882710de05ac0fb886301a2178443d8a450fba1c143b7830705b60b7c3da886c81a3046c02c80210046009401380a902d621a40fb8863104e21bc06882db0c9a196c13b8367060e21b443587690eda1dbc3b8870b0e061c14383877f0ebe1f743db82af142a21d2068c11b00b200840118025004e0294054816b10d207dc4318873104e21bc3da886d05be0c1c3b4876d0ede1dc438587030e0a1c1c3bf875f0fba1edc068832b10d60abc43a86670a46284c36488810d1a1d82209c87310de297a157c0590236008402b80230052009401380ab10e621bc0b58093011e001c001800108b228c408e88770e4e1bc43d081710b3a0a3443382b1055e17a4509841311021d861c2833c851b088c146459d80b200a40128a3110ee1164049802700ae0084003887b061e1294261846d08d221e427784f50c7218f41fd833f0bd216720b8c6450c92199443d830f1476130c43e887907ae1b9452885ba81a3016408d8869004e00940108057004600a405280a9021205ac0fb88630ec61d8443a852301a20cdc1e185a10cae1b22068c873104e21bc13f879b04fa088c00f887b08a603dc53d80d102e2028a3b0c057004600a40128027014a016408d8021015205ac0fb88630ec621bc41388730f6a21b43b087b310cd1ed63508349069605d40b9801f0532028a3d9c0590236008c0148025004e02ac084816b0126023c003800300020b7c18387690eda1dc438587030e0e1dfc3af87b705620abc51885e9023a21dc39386f10f42104c19e8a1311020e14435868706451d8613f82230ec11d8e332876190f621cc413827d14f6028c0e883948eaf0f5c251474193ae028a39bc7a107f50c3e437887b061e28ec1eb887c8e531c1c3a046f5948213e43b043f98d020c8a18fc69b0db5046e084805702362a8c0848027004a00a402b83f900a60cc40eb8aad02be2124263884d14621edc383877114fa20e437a883d05de0c7a37ac2df14f20c1a1fcc3310042015c0148025004e042437a83f906a6075c1cf43f986620fe40eb836d07310fe626781d702ae03cc1fc86e7125a1ca21fcc1d703020fe439b87b70e0e1dc418382df14a6247239bc1d7098e28c452989668deb0cc402b81090de91bfe2a084878cfe1b6a209c6390d3211ac20983fa86cf0bc4502419784ee065c1a5817301450a362d186570b06261436442498cb21272122c295069d06de07c85230cce113c23c41878d421a9c4be411b8212029401380250052015c0108187111e20ac449888706620d9c4458277036e221408d836306a6227c35080c704921edc383877114fa222439b80a314da275c548411b8042015c0148025004e02940848367111606dc442888f105609dc198889301560164048808f004600140018001048a046c44487270e6e1bc4051875903a60a340af8763138a0922122c10901560164048808f004e0094014802300ae00840028003000229f43b687710e061c1c3af87b7051a28843ac8a310ead06de447882b04ee0cc4449836b048a09243db87070ee229f44448737036d0d9e1988893105604240528027004a00a402b802106ce0d4c1aa8885048a09243db87070ee229f44448a6f036d091619888931056057c12281d314fa028c537888886cf0b7c02b810906622a840558059014a024c0478027004a00a40118021000e000c00083070eda1dc438187070ebe1edc1248245110a0abc1448a21096628c4234846d023a111427a872d07f61bfc3d44249899a131c44a8a31112d09163b887070f6e1dbc38287dd0ed61c0440283311542224c415815f03a6028c53788890ce628842598a3108d21a2c44b84410b8e286c24387d0830f0cc40108057004600a401280a5015204240b5805b030e23844728835144a29d447588bf049209141a9836711e21a8406384cd098e239c47484f914621d865038188818f09dc0af815d03a60d2c05180c7003e0a641a442458042015c0118029004a02a40848a2511d620d447082450f6a239a124ca2511d620d447288dd06b6091447384cd02be074c051883511c2239c521801f049228a20c3c057030e014c50f473f85be0d5c17f418794c2061a39ec5e30c5d06de05181d3073d061e0108057004600a40128027014a02a4055810902d60164048808f000a000c00081870e7a1cfc38187050eda1ecc3b08a7d060e046c16d864105be1c9c3788759156a0a34491815f036e178c5324923894a13342348923119906de0db864f12460c8c46041b7924627ac46081b7132d27ae55b873713d52ade46082af05020d4255ac91111ea29bc51280a3122e074c520815f099a244a559c1b7069507de0c381f70611298e1ba86c4832f03cc00f82f505320d240cb8350932f028c39bc24d063d) (ReplayFast.packedGroup 6 0x2682365c69b15a2220425c86a1123e0b7c323869d1276254c55786cb06061dac38088050d1a257c4d3868b0ce2297c4b44ad38aee16c2568c69b0d1a257c26686ec959f08544e2c9c50d152b364e68302959719643238573082a11d2564c1bf02fd297652e8752958f04a40ae47058e0a1d4a562c9bd0d152b0e128832095831f640684a378ce2110c3458a3708cd2af62e885a294e32af438088050d1618c4319859b14e211a255fc67312111e8e3d183fa957b1ec43ec8ab693e327c43d84abb94aa1d4255cc129093d155e2ab8140956f166c31e8468956b04a41914985876211b2346c69b1276254c34e89850d192ab6337897a9547195c323870a95430df4002470b8bc2168a383c0e908d11a3634d868d12f6175c34d893b12a62684557468d8d3623cc350891f11420d5c07682df06061dac38088051276254c55786570c8e19bc3468881096e1a2c2e385c9154225da346c69b11e61a344b486a1123e22841ab80ed05be0c0c3b887070f6e24ec4a98aaf0e1622f4263806f154625c452083b10866178c1f94aa388621cf2385c66f0d3623cc45086a1123e0d5c07682df06061dac38088051276254c557869d0b9a1a2c259870b12e12a861df85a08d1b1a6c49d89530d3a1a3407688a1130b2614548c37b00091a36323869b0d3a1a8448f86cb05be1a324d0c4330c5d1c2e4d081e1099e2ac2346c443095219c434686570c8e0c0c3b4876b0ee21c2c38087070ffa20143db86430d1628c42c785c7076216844bb46cb92a624ec1a983571142261436546ed8d3624ec4a98aaf0d3a196432386ec94f70f0401c841e94f3092c1904a75879216a23d2c20904e51be61fd86f90f4929ce11985b494db021415f4a6584720e0418a4a5f8cb2191c1de84bf08e9294e16681f305491cce3ea873294a3199432b858313421b02381c76d0ede1c0c38288190fba1af431b8598949b1b9c4b84a4586aa28a616f89da944b160434183d70ba61702510c679047a0c52503c04900960c62502c5cb047a09b24f5c0050d86106455749dd8dce22644ebc1e113930cb41ce49c593260c024dfc0e906111eee40f87ba84630bbc1a5422b84560044118499b86c60c024cbc4e502f91e360ef833107391c8e38c87f50f1903c600580f10dd6204439149238cd208941e685a68fa3150436b47b58a86049c24e47b38dc2227a3d0c6170c591e7e34d87638c3a1b62278c5c7149105ae2788899087205ac3b0c5c70c5d1d7e30886248eb718442c385ba8eb314f422a849a8e83113c4fc8669078611d42b183e88e7f114423a47278b06168237ac0fb08f51bc603283c507dd13c627886e7113d1b1e32b86d889e313c434d86c68ddb269c17f44f182d613c4363c6e5114113c62e38893111e20ac27886170c36184c44e85cd0b92220c44d89dd0cca218c36086c30c5e269c1a9836f082e22544458887081603a416f84df06061b6c3b886510cfe1c1c2d088970f6e0ec451844f18b8e189a0b5c16b0cd619b433788a1113a13c444c86e7113e17b634d8a9289e305ac33888970cde227433688a10cd6104e2a086170dbd05ae449888f0d1612940b588a10dca1b8444c889f082617b443184b70962225444b86670a2a113c29e8475032e0ef427845ed8872104c2528893111e20ac0f085730a2a268428c88950952225c2a1862b0c5e17d430a85dd0bc6028c03580bb0b3a02341e7837907d60ae424c822d02b217a600c81048b3b00e401d815909320faa278c69d0815104e2528413112a145421c856a8827129425b8863087207842b842ff877a11d20b5c68b02d6225c2568899095222542588863094a224c447843903c215cc4df81f78c2618aa0cbc667133505ae2528893111e19fc0b5889909661b9c44a889f089e1a6c0cb854703ee09de30986d883ef199c4d3840b153211d20cbc69b0cce19fc449888f0dae184c4d386c082d719fc2a08893111e05ac0b8c98f0db505ae25284350ae215ac0f0851310c612dc44a40f38dda1e7c1fd40d18aee1662063c3d7143619742e040938886122a048c6970675023e4d7830080b70b4413e40238cea0e1418b400783c20e7a002c6c70c8e1b2a000c05b00b20344432882d115605ac08480a9004e009401180570042229406388bb03ee0bfc44181d70dce22d4267815901e6007c000835306c60d6445188a904ee0a542788348800300a401280d100b6229406388bb00ae04240118027015205ac02c886503ee0bfc44180ab03ae2ab4458832d114e29f43b887070f6e05c40008003011e28c408e87270de21e843ac88b30dce22d426781590eda1c0c3af87690e161ff43bf82dd014a024c0488007032e228c1bb8004832f0ac42fe860507f500164168021115619cc4578005054e104c454819709e31a9c37088bc88271a4419f833d05160e142f688bd0c8619fc2a0844109390bfe1b282ff065a0b7445341f78dce1d6a063c0d100b6229402c886502d6042405580a9014a009c01280290046015c01080c703ee220c1b3c1d706f60e6a0fbc82d115e22ac39f88a9065a09dc350836f114e0d241a582dd050227240fb88a2818f031c44181d714a50c3e1488348818f20b445788ab0e7e1d6c45486f50d420dbc45884cd018d03462f180d0855f0f0c2d0428d8cd20f0c11185aa8237185c31340d180b2046c068887f0dce))) (q (q (ReplayFast.packedGroup 6 0x1b844b885910ce61a2c40288170fb218bc2f185d7116a25b41078b390d6e0342302c1c5073516462e385c90c5a185c4b64171966e19cc370817112ee10e431785c708720b7431785e30bae22f44bd820f047a15dc4c688a106ca0c0431587690c16207c50641718d5a11643028439166e19cc2c884a509521a243db81708c0b0ff420286050d6306042974171887205c459f86b10ae2150449447b7896e116404b809f104e2c8c58146b1887207dc4fe82dd167e1db444b836501da18bc18185e30bae1da445989650c56207c11e85770c1628320b8c92f10aa258c59f81708b2310e40fb8b3705ba13b42c8892f10aa252459f876d12c6110c4fe889b0b270d940768af08b2310e40fb84ed0b2618142c8884113fa20aa302c439085a181444985e306ee07741cf8571099e0cca2c8c4ed0b2610e40fb8591131a223a2c8cb3f09da164c21c876d0f6e110c2c880e90d62137c2858571099e218a358c43905ba19cc317840b0b8e178c2eb851b0d162c7c44e8803167215dc40f86b113d91ede21c87b70c5d164e1b280ed0b251ede33985c70bc6175c34588b312ca20141078b39102e1adc560476d898605c22c9c2dd0ce60c0c3b5876d0ee2205c40487d5100a20643db868b08ce11b431c85930d792cfe2b289d1167b186c36e4b3b86620e7a59cc2dd0ce61ff62e7820f1389164622182dd0ce628dc23387af0f6e207c3ea87fd0ee20c1418185910d62190a59bc6e10dce11643568b16966b19fc2a084c30493092436d4b178bba18bc3028a49087a14ac4288971162e0ddc0e8839a96670c143a9c75304d9117e31e845f0b352cb6091849c833306645964b318886119a27ec3230642049427e4b2d89da1b9c3708971087218bc1b185c70bc617744bb8b2716592ca612683209647075c0f0852a9633138426f849a955b19b45564a038832105c1f441718cfe15040b88570936f0ec41f4419983322c6450189b709da13c421c8b2916460b7416f886b11ea078426785710a8223fc2548a37073603b4597c36d11112ca621c8b270bba18ba591c199136e2c8c21c836309e2155427683010ed6205c4028a490bba2ca443d83f712e6133c2b8866f0a821a2c25489629647175c5914b2d8c022cae31d870306012ca63008702964f085410388b69647185c59187a0964b158c3154b238ac61b72590c2dd13b52c7e45589fd11052c762e388650b9a21f421c87a0963306644eb8b18963707841ce4b198d02280c0cc89b7054e1ab44378865104e21cc58c86dd0db61c7430d89d107352c66439886f054e13b435685650a82137c43b84a907361c7436c86170c2621f420585cd0a3628dc588c0ed10c52c3e3dd8802960712942548571085a15042a2884d0145280e3ba81988f5310bc315477588721cf236fc61b0c551b7636f864f0db91c76353898f0a360dfa0ccc6e70331181621784290c5916ae177836d069516962d586490b4917f6221848c89a70ffc2038526833326dc43c8b0f116a081c581832d12022b643b68809103213b435684590a56075c1b184d30c0206644b544d38d7a1a4448b819f86da0e6a0cccb0f116a2c0c196890105ba081c56c8769103e1dd43398b1114060c640d9876b102e1d4435684590a56075c4a28851128624ac42783630c0a17f40cc839b06da067c48b8381162e029404a871d0f1e1ea41fd84d30a4e105c05d876100ae09ba58bc0a3162b186c2ee8626833319cc16e8a030632042422c852b03ae2c540e1819907352c5622c84df0a9a149c4b0841709521d844e24a03846608f45014b138bba1682588c315144208cc501c96d0cfa185c2e88a02961f0cc4581c6ad08b214ac298c1d7073914ae29884010a5526de09b84b701d22c0c2768363161a1b9c3708971161e0c0c1848ad105b60b740fc8215040e245c480896b116a1a9c340832b072e1b6c4db8323073a0db40e081e4961f13b43708971128a24b422c86ad0ed61dc440b87d5100a1edc34584670b8e110c4b0867f161e1d840b8c41702e12c3e2a389a50a4d2c3631a863315e12c0e07484b709da2c0c3b58771102e1f5440287b708ce18cc585c4f10d152c262c08af896070d8c276830306122b4431a864105ba07e410a820708ce1ec440b88050d161b842e3862f085215a421a85631606242445e8b0586560e72581cb03160a1b6a583c83d01452c1632886450d02168c4814b038d4e24344c74b018b02160c3114aff8bea0a8257ec21b052a0ada375c8110dd6002a57dc06f04f91c46400871095f319f430b85ba95ef196c36c4af58cb2192c3614af38c9e19143604a6f865629ba250c49f094211542a84af1860627bc2334aef883a021a576c7a907f52bae18189f3027d2aee2bb85cb140a2aec2cc4ae9828e27cc1814ae785ba0c62572c35706052b8e28684ea95c31aa4118447f81d2051a23bc4770c9611fa31dc63b0c7e1af4376859895bf01bc1f74add8afa15fc4ce4adb8c72119a56cc2dd13352b5e088810d13652b561078a7c95a30d644e14aaf860a299e32084668ea7299c3a949a7841e25da40dc1150cf60c5a3eec5b10e6b182c31546ed90361f72365c69b0d1a257c376869b0d9625c434684c912bd1c2638487348d971a6c479869b12a624ec346895f155e0ef434d89530d3a24ec346895f134e2abc32c864708fa034c36587018b8e) (ReplayFast.packedGroup 6 0x10f405d48f78cd225fa470c3bd0862144c20f48c782ee1aac2d548ab85c20b8c4d8488f969a0af420d847c90df19b455682570f5521263538348908b1a9c1a548418caa2a3a415c6690b51207e0518173068d205e323865908f5204e441820f1135170e16e83168b7f16fc32885c282f705ec2034811927e0a5414b80131003006c3fd440592221012018c4c700611ffe33d8ade803f214400f47f390ba1fca3f6c8270fd91fae41c87ea8fcf20d43f347fb9092249a3eac84d0fa91f3e42c87ce8f8b20ac3e247ad90aa1eb23d5c8610f551e9e41687a68f3320c43cc47f58d3e2b8a205c84508151e3e421878e875701541d5442b80a626021ecc42b07b10f5621183d487a7108c1e943d587460f521e9c3a307a5102e420840a803b007420540138026102a00dc01b0815007e496801e8fe724dc00f47ed90de007a3f5c8f7003d1f9e470801e8fab24a400f47cf9266007a3e2c88f003d1eb6497801e8f5724ec00f47a79156007a3ccc8c7003d1e3e490801e880f101c00f43ab8756007a1d6c3ad003d0ffe1ff801e87530ea400f43af875e007a3b3c78f0ecd1cb63c7872c87f71f3c1fd40958f9e0252005c7cf00151bde3fa86f6889b2004226479590021e6238fc8130e3d1cde40987368ddf204c377479190261e52389c8110e251e1e40887f28f0320443c347558f221d52321c8170c851d2640b87808e2f1f5438b471b8ff61c6a3a3c7fb0fcd1c8640f872089bb207c26e41e9903e07a2061c81f0185190e3ff86428bdf1fb42f747218fd617ba26ec7c509b911363d6844c8e3f1eac22643fb8f4e0fea0f4c74703d11c6e3a481e881871c7c06147178e42030a04ac71b01291c4e38980948df71c5c04a400b8df6002a37bc6f7001513f619784fc8b3b012456b4031806216723cfc67d0f3d2b761d38adc946f12a451b49eb875227aa3a0c4c30e8128ce1d78a3293cf011c4f34adf89562b7a23fc4b708fd2b2e2898aca94a30ebc52840c78d06031a5a8c525152127a619889e8969f07843ed459192221642571c45115c52bde32a8af68de3133437840d18b9203425a3c2ef061d008e172802294d30cac5344b018bba2922123c04b048d11361d2844c8c1f109c30743bb87420eea29dc4250a7514de21285368a73109429c43b987420ee2031c04700c50186023806087ab01341ea43d3809a0f4a08fc049023d0476024811c93ab10bc5804071809e01c209ac051026904ce028813293030b344ea425d80a6097212dc05304b509860298260903320644c04551885a15422a9c42d0aa5153e216854e87b30eac1ec4623885e188a12fc05304bd2bfe1678afe941301445044b458aee16ca591c5410ad92c5e34183d70b752b7e2218115091527f61eb8ade869b0d3404a46ef8dde002a4f6c60b0b651dfe40f877e921b18fc2cc47fd825e0c8a39cc5410e3b10e4261856a8de7207c4f644d3852a0d221fec6a9069106661d8846482db05b400586f30e7105c60cc817107fa134c44280ed06ca13b422c86ad1646219c25b8b0d0dc21dcc34588d90b8e1a0434489a50a5d134e269839b03ba2432269c8cb118e1ab437086e711b22344340871d04ee27f21fec17109a60ff23b5c4a9096e21da398c68702620c8a295c65b0db50ff6356845907fa14ac2768b470dc22d3c5608b170aca1cc43fe86810dba1b6c344865b0a5e2d2c20e89d105a20b3c190839305791cc619587310d021b6c32d8b4b064209344e84731838a218444089d1096e03a4537876b0212205c3988140962f1ab422c8b470dc22d3c295839d06561ff434086890a5e105c5a286ad08b214bc20b852b09da18bc2e38b16968b129425484b70ae2150443b4b1795822c5c0748b1d961a1ec63b9868a8ed71dac3d84773901e20143c888170ee61ec63d88a6794ce0c0a58bcac110c621b458e80ed16891ff656086e10d5a1164295855509da220448f88bd096e03a416f8b17161a1ff44bb4b4f87fa14ac1b582ef073620245a589d10a5e0a445a6c41d05792d2e028805310c21a041944b498ec21a2a5a3c6ad08b22c8e59189c8968b2b4458689cc96870054028800d009e04140ab44d3931a134a5a0c6e110c12c1e4888b06963f01bc0b0498f83f20ae23ecc865041e21ea269cb1f02e20ddc37086ad08b21f64269839b03b6074452680a30d02186c36c898f166f105c3154b1f8dce2142581c6e111b12b061b283591115243637388d08e8b025438988110e891db611185a48e47182c3134405921a1db448a43fd87fa10142974719871e1c8c04a434d8fea1c621a3c34d0cb60d1a55fc66d157d283625984b710f1252610788d2928b0b745104819896612a44b0480989c613941a547d987fa101429347b78ce219cc47f43cf87520f3a3d0c36b0735164648689fd111505c60cc84ed08b21ab437386e102e2230448488f7107223ec4808b17167e10e40fb89030eda27f447f88890ce2110c25480ed08ce1ec440b88050b22164e2eb87a08b2324142e4868a82e31b84373819909da0b740b888d9118e20c446588d1167e1db44678443095216442c988848b2310e446588c703ee27f20b8c6e10dce116435681710a5621444a2897106ee164420b843d0a4e137c1cd86dd03a22a5a2c8c6ad08b214ac1bb86e7166e25ac2c884b710f22c8c1cd468989c6137c36d45918dce)) (q (ReplayFast.packedGroup 6 0x1b6259dc911086610e457189170d3e1b94361891f0c8a1a22391c5e30e452c260eb8b3a952f199c5f248e18dce245a21fc5d116110abe33482ae880b185c33e86d8821f1b9c48b86e1123e043c35a8911107a10142a2853f0a822454470843f152e189a470c83d1222305c2e384390bba18ac48c86130c36180457180a311862634040888b11c2248446e891310da038451b4405907a244460b86dd0c2610e4202856e982f274430d862b0ace1b72202cc17080a244a60bc9110a26141c5714c11886a164a087c83d12221b9c48b86e1123e043c48984c9087230442b986df13a130561058c138b220342608c6e7122e10e40878913099220f448886e1123e144c2838b3f15c615c43098b24821f043c3738a49122d10160b888dc821f1b9c48b86e1123e177448c84390b26246c2f188a90b8e101429985450a822454087862a8b2329544cc410f895215dc337883d1222171c41d890b121e182c30d89d101460e740528c110d1621b440188050f7626ec52a80930b661f1c068823b0422043a202c439122220f436e86130c3627445be857109da10142c884cf146e038c4364c118b8e0cb419888f511ba22a433982dd0d162714407820713f6230c18180ed131a222a4fac1c5073926ce255811505ba03a44fa8b56847308e411a89b2981f09940a14133838204ca606c3b108e9302e4dc89bb063216d408483d1093d30262a0849b0cb21b6a603c0d701ce1bba602c0f908ed300e10a88c2921b194c23d452b921a0c020dcc1b9037614aa600c5e5133914ae295832297ff0bc4342825706511b1e33e86170d8e17125fec49f09360704062813297f710641e744a1893e1284330873097f3110c2444bf7889e11d20aec0fb08f600dc0ae4bf58a1a11e25f9c3c50de92fc63098bdb0d812d661078b5893970b74074855716ad041e16e89ca820304040078106942f0c6450b814297df110c233848913461ef25f6c0e9125d1f7e07487de97d706ec2a94be98de61da25f3c3cd007a16925f2c6c3000a1a745edc9110a1a2f6a5f1c1cb02812f8636189eb0cae16825efc66108f12f763658a8a97b7147c5714bd986a20d241b6817c97af0c6418a86f703662f56395811c97a727bc1814bd185a21b625e7c6330886111c2da8bcd8dde1e5c1e94bcb8866107a5e4c2190609134e17a84d2978f0bdc0ba834a978b0bbc19147df841e1f7c31f863d09f60c123efc20f0fbd27862d985b1047627841e947b58cc219543da4ab18a262ac20fac1f504b52f0e283853f0ad9037e02e80df028d2b960708ae4974317ec5d0411385e20bcc1d4410f8226043c4d942e785ce0ba43774bc1822a12c4562831a8b4f19a41e185a7177f192432e847a977b0ddc1cf461f8c3e1b625ddc679047a16cc30586d897730ddc1cd4bb78c022dba5dac2d104b52ece468837711312ec60978457143528fe2558a3e975f12ac5984bad82ca071c0c54bab87060e0437d4ba98c9616825d3c97112d22e9621c84c30ae52e8e1eb8960974315e45b74b9f8c2a18aa5cec2eb0af6190a5cdc2ed088e190a5ccc2c9058a09b2532c2e514c924fe1728111127d2e5e30986a30dad2e262a08b88972b16cc11e88f49727175c342858904ae16f21a0c38506811d963b282d897230e941d08464971f06cc0d88340971b281c41b4b8b828e11b402e83ba8f8f15ec3e34b89898615b25c3c4550cc51d5e34187568f4b2e1c4d8805d0f492e1e0fd823504d92e1652288f0970715042b74b818b0a16a24a7c0e911e124fe1c1831690e7253c00e801300361fca400c93f1001141634f869d10e6004c2824b7f85ae09ca049c67101252df621c856e96f71a7434f88e496f30b7c5ab4b538ce6236a3e3c1ff0b311416439869d0d3e2d4a207c40f0a091e16136802704e11d2e2bf85b484bf097c16946f9875a0ebc331400b80161e12207c467081e11a2282c6f90f8e141226ec6ef0e951356222816909e6135426e453789aa14da3a2c6650d91135622284d508cd073e3a281ce915f0bac0ff857b08be1bca3d3c8af0026007400d87a689df1114277846696270efc5894b77877e174c2d04b758d3a1b22400c01310011f7e2cd87e10fbe27ec4e383050c821c1a38bc167067d042e07482df050e0a0c14487a315da26c44ef844702ce042c38b4adf80262b7a4a4c2071291011e024804702852dae5b5849e96e727bc5b44b718e8e1dba5acc5770b961662472c8e516b12dbe105859896db04240a148fb91f60074009801b0fd51cbe3dd872e96d704c42a8849a96d312d407184f908cd2d9e27784f515d92d9633c823d0b962d922abc115088612d43b487710f761ccc4e3855696cb15dc2da45578ffe155c2334ae380262b8a5b1c37900092d864968304839b017c0e6814696bf0a1c2bf81e896bb017413740c3888e043406142b185ae01d41584b5580262d525adc44708cd2d6600e801b00261f9a5abc0e906051d7608480228517002c3ae828a96ab006c00e879896a7007400d87ec95c7007400d8a2e95bf007400d87c4900300744004ad78ffe14cc36d46758cea0c52547c96b0b9e22d2527c6470cb211e221fc43f0c5d2606196839492ff0a541fe801c92771fb425887d4926f007c25c87ec9267260c4b084b110f124be16e85c3060624b64c8877692530bbc527492785ee0bd4203492180d6) (ReplayFast.packedGroup 6 0x96e33e85bf0b76195c2c48a471526096a644c32d0645321e2a084c50ad9320e2e58c82990b186c3134c838aee19e411e8ad516e216d2640c4f901da110c2538af0975319745d44bbf8cd22efc2d04c73855e0f0c2668bbe98d31b2c3338c538a1a1b02034c33100d2055a5e7c32b18a50e961d28bce98ab192463441b98d0206e2061c0d7018528462278a1098a71a0462a4bcf8c7a2f3a216c42d18a52f062eb811a8473012c11c49878cf2261a34cc67b1781135634c84d4944f0cac5134c698cba31a262dc32b18b504ae00a812a987f0cac1cb43a1874230fa5b5c68716d5207e1b6881e92ff0bd44bf49238cd2248a572c2df15c92d7e1758b5e81870ba40614c598cd231ca613c5e118b128463338a1096ef1a0459447d18cfe1f4255cc68715712af62c08abc96eb16045bb40938952024a437c86f157d2d562eb8c268f6b13143da4ae38cca2dd2465c8cb16a924464888ae298071aa460143d980aa0f624a9c3710356069404181750f550ace4a98013056531fe32786450ca22a2c27689850b4131f60f9825c96c30b740748b61063131ee26f8552869f0a5c1a74c79878611ea257c115095e2f8a376c6ed0d792f66283851300390ace4a9801d00361eaa007c07b001e010401a82b3069602ec20f819502f90d461a881bd17b1125e24c849707d531de32886450b4531d61778320944f1a1412885db144e197c3288ac298e70f0c638c5e10e4d31be34e86c298db1cc40514c6b85de2ca2634c47508f200fc06283ae98cf198424d4c6586f20e5a62bc40318ad317617981349247248c1e68c5d0b061484287801298c70144029832498c309e401a827c98bf17c43314a7985e229e262ec92301fa197423e4c4d989a23c41aa88d6989b0d641ae88be819b03346264c5b85de0c84126839498b3019c112827e98af1024294439586da30841ca4c5586420e741268c20885f186c36c412b85e604ac051442d885e10b436b4c5381460e740dd86da825704ac1914c5180de09fa627c66513d61b0c32b85a8989b06f409a4a11897a2842623c53f0d4a1b6a621c15b0066057a01bc037079d31062818bae987b0bc41d54c39801e00641164adf81da038443a489391262b7a607c35309da2bc2601c6a10d5621ca600c35b06790be600e82f897e3006c00980fe9677081c4534b1b85ba19cc4e242f98036004c20582f90df12a5e0768a36946b132451a4995981e0c623afc20f05c60354182424f8c6a18fc4ca868a821f1d7c0878917049e247437286cb123e2a5c25c84ad10da24543c689e90cfe1b6430d8b06952f1d7c127891d021e245c58d891b0cde17242f1868b100a2a5c48980ed09f22cec3b94a97849e247408789170cce310c372891f0d96264454b88f50d022fc436c4a9785ba093c48e83010606085407688c312260de454b4b1b8ebe043c48b86e5123e2b3e2ec811a91c319cc16e8361159d20f609486870982283a41dc2150e0618ec4cd424f91c2043e087883b09e21d7c127891b0aee20f4436890b86622c6a41ec10f188220ec278868b094a12dc2588913122a1454621844f16c6300c61c424f98821a2c488883d121627440f0824f10da12dc2588913122a176c0cb83d70d06195c2e0490b92221764313862f0c2210d4571850912152a4e33e8c3c9217129451a483b9076043e087891c9077203c4fd890b10da038441d84b7122614546218b6318060c22485c80f13f61d7c00388c306c2085418480d301da244c26586670a2a293c360400786620de4003483b900a268c0708c4d042a081410c88c306f22a5c4898b63122220ec485890f09da1464284846708da2b8c2238445076630023afc8a90b9e083c3af886d01c2043c48e8a93122e3104623868b189b203c40289fb13460c241828353188619044898467189313b40024c479152173c107875f10da2a4c48b810f123a060425284b70962244c48a86670a2a310c2278c3908f211d42bb83c5123603fc0628a1a988319c43368915123e1b2c37f4a93821e247425c86e50d963104345866b0cde2a4c48d4c4181c2203c40289fb13460c241828c430c822da4489475f8ebe22a2087c365021d2f6e1368a5d94ba1a2a3afc20f0b9e1d7c48b86e50dce247c48e869b188e17b448d866f0aee31243458c411226199c62186c116722f6c47a8c4b8c26291a624c69b041e173c25284b3095a244c48a86671886113c33f8c370db2184c5ed4c478ebe245c373891d0dca247c34d84ed09f2244c622c6670d81310e1a98a96988320144d1880f13f603b42598aae987f1bac3c983b8932b26542cc475f8ebe0d4c5cac1e107351d7e488810f123a2e5448d85d708722d3c28c85090ebd30f631086d8972b043c48e81e1172a244c3edc5150fb52e562bb820f0b9e03b41848769137619bc21c862b13ae182c5ca4c3b8b36166420883b89873199c28a8c3788f211d406983b1145a0c2261ac5410cfe126a2f6c67d0bd91d7e3af8ae298670c0431f859a986308144d84c2f8ba230b62c08c2b8cca1682614c20f0b3d2a4e3728a93123d30860ed8c20984f18442c38b16984b18442c385bc984718443134c2183a2028a60dc4390c592cee1a98c1b16752f863328be09677001459d862e983f1b943654c1d89da2d8a60dc3530c5e10e448b86e50dce247c48e869b1833184c3618be58c8a)))) (q (q (q (ReplayFast.packedGroup 6 0x12f42898474954b19c45528b878dfe259a552c6ff0ce2065c4aa47d58026006c00e87d4949b147455249a78ce219b43358861157e2ab44b4897d0b021b2c33289a712be03a425b8a4d161a13b45ee4a4d8d960d4c51e49a78a2a113c25e866319fe2fda0fac6330c6a07d407484b7149a269c373889916e7140c1b28af0934f19bc4d38b7312da17b44b74b73934e29340fa84b701d218cc31a8c490cde07d45268c0f170e03a43198635063622745b98304981f269c0fa84b701d23504607896e9a87006c009801d003d35064d38a4d03ea12dc07486330c6a3504624c69b0d4e312444f4d419a9212dc3398d4701d2303e3368c0e9893247427c835715e12e1e6a689a7949a07d4074866d0c6618d44b8897d11422da43dc89fb170e269c1824a4d98922934338866f1a8635044b64d438dce3122526c66d149931260fa86711a86352c6248d4f0d3635126a7c1f51a96353c624c4b701d219bc319863512f20c6c1bd8c489a9f350c6a6c25b1a75352e6a186710cde352c34d8d4512f1352e6a181f50ce635246a3837b0cca284a6a4c4b701d219bc3368c0f12f1351e69b89069a8707d425b80e90cda18cc31a897d06f62e1c4bb820f18930c143b889c7189232e25c3c1f5155a19b4346867112d22afc3358b868b7b1b9c4ae41f58b7a07d434d86710cde34f46a1866f0b7a07d434d8d3d0ce2351612d89669a871b9c6a0c25b12c134f669e89789a7f004c11441f58b7a19cc33781f512b634dc47e4d3d8dce25b269dcd370f6d07d62de86730cde07d44b68d3712010f261e683c91a73102c697c01b003a0ea20fac6e70b7a19cc33781f51a5e241c4bc8d378c2e291a697c6670ce619c4337866b0bda24144b9831b12ca291c2e7844f097e1b6c31885470a3e184c695c01b003a004c3e741f58b7a19c4337866b0cd234ac69781f49a6b19a4699c51f152934c630e8a469a5f19cc338866f0cda04dc1e18d2d120a25945238a8b0bba12fc3098c690a3e2fc45df4d2d878630ba695c6690ce219bc3358aa703eb25e44b3844f03e916f6336897112be16f43658c548b7b19b44b885bd18ab1b9c4be45bd8cda19c44b48aad157e19ac333844f18aa12fc1eb866317622dac178850d14d61eaa0fac42f0b02185c2e886630b7a291c0fa425b87ae185c2eb825a9a5310f43174c0f8c6618d434d866517ba303c3614d2780ae0faa692c61712b52be62e38af89a470f1423b4d2189860f5c5aa8d01077a0aca5c3cb5510c21994617858116260f1c1598113170d347e36d86d90a9a347630d80a29a3701440298326942b1b2c50a4d1992ae147444a4d1792e2147445049ab8a8e26aa68ac6170b79344e33c89069a2323f433c895a9a1f2c9c4a488a29a1b0bdc00f41338266126a685c3790d85341628b8429889e3412122c42904892f662148bd8872b10a41ca4c4f8852313a5f8c42917e10be621482f898b710a462d412b885204aa636c42918d9248e2148922979f10a45e74c178852305a250c429094130862148c2097c310a45f040138852004a00dc4290035207e214881e803b10a400e4b3f88522cfa27ec42909f927ae21489ea94a310a452849d188522742051c429014534262c082ae9a0f23641b1897c856f021415b8b4d007a06aa1e5c22707961692663c375198d29ae23a803f08f118c6318863508ea11e406983b114d5341625f88f69a0704245e24d018bae10e41f44cff88f200fc0894cfd92ba227c290850f10e533ee291850d0a3e224a61dc631187531562c4865d07ae12fc50d89f916d6014426f8c5499f312dc3454cf786de1b0a67ac79507a533ce1b089a899e31bf43ce4bed822a2fb2677c239063133b60768ad49977083c65d457b8af607a2675c659094533a61038308956b1a1c55a4ce78a3a0dd40024ce581c20c22671c0610e221bea670c23d02a119d6172867483db07b415e4cdf8612337627687a986a60012214c4290f51302633f8c0899b7083c1374cd9939a2b9266bc36b072d02f605e8318995b32b43b74cd585d2043418c408f841e023c5ac4cd386da0e5a668c1b302812ffe4ac80e910f509161b88295048a0af218dc973041e23ba189ca0511f9054618d8635062504d6342825700322ffc19081510269333e45885cf12b127ce4f98140999b29545ac4ccb8c7e18c418a4cc997220374377497f94aa28ea122c017002209141b8808512fd331e3508cc58cce2852661c2dd103533061de852108e906a60d281a90162022233ac3850ce932fe286851f11f532f64f983088d930df434f86c8848b0dc40bb86ab124e0912385c65d0c961c2a65dc24f060932e6074846681af035c5ad4cb7882a11da65ac28f056d32ce32d842e993b1a9c217427784ee0e6c0028c9d120d32c6334847d0bba2ea2657c6e7120d32b64d680d095032a044074c999932241a655c177034d32a630986dc84ef09dc46d4ca580be05123fbc0950fed325e14d834884ef329464b8276994f195c36d4ca58a2e24043738276993b077464c4277920e14744808c9d0a22149447d86470c8a09dc6464c9d8a22149464e86c29947203c40289fb1943268c5574c9f8bba168a64ec69d11f5326e0f8822899331b9c4804c9782e223f264ac2750c4d324e01e82be99230a4415b4c8f8d5605dc1a54c8d8dca2422596c4571659322e10681fd1361) (ReplayFast.packedGroup 6 0xbbc0f94d4b8416034255cc66108262ae26a4c6e712f12a7668d8a9d064d31f62888d4298c71a846314a679322268c53342cd859a31f26a3c6e112b9351627c8a969a83149415941f383e63502567c04f159d07ce19481f3069135061948349059a0972598c4f901da2cc2698c10f12310df6333837d14293486024804d0bfa212a537c9ef0611095e2c482568c6b00d402083ec83eb18d461e866f0ce624140fa887d02522ab4335832d1912346c32d8d2114de3262690c66f0c6a19cc48281f510fa30f4094866b155a322419682f10cb60c9c5e8825c99331e345c4cd210db5275e09484c1107a05741d546d78a3e2c5a31ac6350ce207d464c86d713ae2e2443b46d79a6218d464c867303ea19ac3db886b120e150426281e1164605c447e8bc30dad32663398d31193219c46988d4503ea35041968d1b02521bd41ce4d4592c21b9c4b34d4190f234f6373887e9a77235c1bb889e9a6317b431a4d2586f228f267dc32d072d2c5e009801d19f51ed635186a500390f3633483cc8c6b19b455f81f5110221843388969025218d437ac32d19fe096419346358cda07d4440867112d2131c55f866d03ea22043388969025218d437a88bc8c6b19b40fa8881157e0cb433889690252056c069815f00ae18d43da89770b9e083c182876f0e0a09bc11983268f6b2afc33681f5110219c44b48129065a34943da815f10c22c5a3dac32d0f6a1cc2692c66d03ea22043388969157e04a4335832d07ae128237ac32f04a20c9a1e6c3cd0de913de35284f68ec71a8c3b14d218a9a028a58bc5810ba6289458b806b05a2028a680c6a7178d20ae1e68227105533fe0ef81d3014533f60948bc4836f13040db4cfb80361fb265bc013003600743d64c6386e61b0a608c65b064530162918c04961b10fc61783db0b25095e12b85c089fb318c27e4acf80d6028a4d3cb13002513de2a386da83eb19ac0fa84f70cde19cc4d38acf187a24142a0832b0db629e432d8cfb16ee27441ce4aa7897a077428b8b228e83141c3a044f783ea2a9c33786731822256c482896d01d212dc1958cb7161a13dc27c8979113a0dec1cb4cfb802a00343e74c118ce619c40fa8c1112c2289c4804c118ce62a9c25c8cfb182223f40748b0d09ee13e413bc90711120dec13b4cfb8ce607d465b8caf0bda269a660c277111132de1a98c3e98c3259c1ac8914989325741ac891298770dec61f4aa7934e2b3c337896d189225cc69e81f50ce619bc482832b0cd629e425c8c3d04c618d434d8667154e319444e88d501c2072c1b0821506062ba43b8876f0e6626b40a0810914de0c9c191805305e610b43e7839d014a02e4010805708b212fc1e2806307e61c3c2e3879118753126567866f12da12e43398905134e312469e4c5b8656316c0298c74989319a40fa832b0cd629e431a869b154e319444e88d501c2072c1b083030ee21ccc0a081090646197c17987cf079a08942d44c3d8cde19c44b24acf934e2b3c0fa4c118cd607d44d3825106560c8432d8d36981f197c12885c118c2104a5ecc51f1a852e1e177832896e7116467d8cfc953b09340514a7186ea0d2a4d3c1f50cda2afc5568671144e25a2319c44f097e330221bc51f0a1a0aca209c2f3187907d633681f5117a19bc33888b911662e240fa88b50dce07d433688bd0cde22e42f688ba83eb07d42098437134e18ca36bc7410d46187436b49a782e219bc3358c47134e150437f86dd0d4634943a0c513097a2f64009801b075627e2319c1f5086e19bc3a0863301d229c44ad463383ea104c21b866f0e82269c538895b096e18cc5b94a7183ea10dc5c489a68e8319ac6238137134e1bfc25e86a31646293c0ee874117e1269e338866b188e19bc4b287b70c6230443ea47418a8212f43a04759996e15ca318c6a31a6110de0fa86310cda19c44b4843712ee173c1078aad14e207d2318c66d0ce225a4556866b097a18c41eb87588c6319b433889691a422ab221bc631134e1a9435186590c8e19bc20981f5026e2a7421b8171170e256c5c4c5410c2e1b725c3c5130a2e12f41e48b8397e211ea21bc1f50c622a742a086dd134e1a9435186470cb619cc33784130cda19ac21b80e9096e18cc30b8b73913a07745c4443796e6150436e895b11fa20043108b4b086e27442b74b73897a0f245fb4a9d8ce218c44d386a50d461f5432386571625269e0fa86310ce219bc37f89a68e8310c42b5417f8356068c1b6817e8c63104c0fa866d0e82257c07484b702e218cc45081dd0cda18c23a0c66d0cd62ab433889690ba60f5c3a046338c6618d45b946318ce225a4261866d0ce225a45568abf10c215cc2b68543144a10ec12c80a2882707d433586310cde19c454e89790826259a54ec69b0dfe2a72552c4c30ae12a7634d86710cde269e69d89648c6307d44d3866d155a25f44bb8671041e173c4b4863114e3257c07484b714e20f5c26183b11a0118c628a8667089e12f431849a78c6618d4335866f0ce219cc4d38aa501d212dc5c3865b0c8e1a6c35386a30d4a241c4bc896710ba247443985410dba18844e88437170613b428d8af10b730d5c44f4437886e10540518a9d026216e41944b878ce22e1c60786ff0ce219bc33587b712ca291c623861d0fa9303e332851915292a963388aa50c8e196434d86a30d4a25744b388730792)) (q (ReplayFast.packedGroup 6 0x7d416f86970de5136e2ec8c0f09b5115e22b8123093d1bb65db86010dd90c5649689a8823b0c6418a81b3023938d6258868a98bf1a8c62f86d89c6702ac3fb4d2f95ba0c02560c3c5077a34ba30fc6a30c3d16e67198ac10b7138ce478835f110d36fe08a8dbe9c6307d433888e89c5f1b2c0cb4e2d88160074009801b07520eb423a4e2b8d221bca714c0e1095d349e4078755100626ec11e8b6504de0f446934e278a822e5a54dc4b701d22a6c3454e25822a12c433985cf041e388434580d501ca200c40289b90f76295418c8235047a1bbc3cb83d5091a18f42cc8e239a9e166a710c6730b9e273456a4e1f8bba2f8270ec5cf0d1533be172893f19dd37ce6f986db037e0d2a516c0a9039d0c1e51683069c371a041904753840e0b7411e875313350c3e323864d061d3866432835306f2219c43482df040e2712525c36f14951b5e28686d69c2f0b7c10a83550601385614b82bc9c270dc46108291068d38460fa88689c1f038c257429d853a0d22706c4b90d15382e2ec8d158cfa3452678c75514091e8e25e8bf68a6b12a422184890a6a1e8c4ce8795022e0f5424644898952110c0498489022e33c2704c51508e9381e3eb87690612118c6194e058bbe18ba701c7cf1c0317243d64b77873a078c4e88d1d0cb62dda0f7c1eb03de0c826ebc20f04e51fde21387f70c1d24a634086a71bae24a26ffc61311c91ff617987fc8feb151c3fa49f393e626a2146c5e30519370e6e187e89bfb087413c4dfb879216826fcc5210a1e350a6eecddd135130c610c8c309bef1a04126832893cb27940514df588aa151c24e4d8f9b1e23c26f9c42f0145282e505868a9bb7376c2574c4181c631026bdc43d0e7926165ee85a509da261268ec6811a3913d627a8d7a95bb0b7416f88f48e372b742d985eb0e350fb603683ec97d31a445f44df18a961b6a6f7c6a311c92a9621c8541154937b62ee86249bd710d436a4de985be2bc254cca991859093e12789c49bcf038c27c8a368df3102c37c4de5888a119a37cc01b0df1146e44f851b12dd378e27c818a9bc31a6c353891c9bb324a4690c1bf09d2153a668c4251bb11cbe25584811a421cbc02341af835e33426efc0e91b4212ac6eec11513e51b5636a862a9bb727c45d74dd988462fe44a04d1d8db61b642a28d1c943313a450c4dd795fe1b621dac0e707690a1e1758287012137564df88be97d30b7c5f48ad09ba71a7c2848a8a9ba303bc10983089b9f0efc2d24dcd802a00343f64d3994d611d41de8d389b972354122834f0f9d37261e183ef07d202dc03880350066169a6e3c0d5018205026d8c6590d3a1a7c6d84dc58d3a2f626e1c9fb0611370611b826e9b7f03844974dbd81fa06aa6ddc0f701fa007a6dcc5830b4536de1e185e11ae72a1c6b985a69b6b094c1934d2381f6348a6d9c041075136c61e484749b5f041c49689449b5b160c1574dab809a012c2da474d80de133c3a646f98026007437c4da9959e0faa1dac3b508d9003e200800e999303bc6644c158cde30526b2c6791ac92cc62538b3089fb1a0427e49fd8bb627f267ec68719f91b2633286c88d1f105c002400f8132003a207c68f081d326633f8c98982b172c60a49d7889e275a68fc6811a3d254e122895289431a1c250492f83ea24ba4e2c1f5138936661b88d989acb172c6b244fd865e13f2607c655181d1d66289875898231a0460849fd898e27f25f6c67b17d904d6178813496c307d45b04cab86ea32aa5f9c4cd17e5327e3328c9e869f0dc41a74da78d361b12538c6a114e111be334846e99fb0cb467e4a158cce2852684c5d11a111b2628886c880d3077c03445c383ea170a6d2c66518c536263438d889aef15546bb4bd98a2a2f626b6c6651ad9368e3408b86978b1a045e247638cfa1d8a12bc68504ad11ae31e846a8d2b037431cc2e3060504c602881310145103e34986950c72103a6d0c2dd16ad367e34e869f1125367628c800494c7147455042478a3a298a0f3c1e7048d36660ba8d990349366e3558bc69b33142c28d834f869e1aa400d4d9795320f3a6cac5e31b2a093413c4d958bc626d40514d938a321b026c8c6510bed1d362f1874c94e70f4453943a787460e9c2d84ac3888612a423344db8d0a2b0a0b7c4db088e05ba6c7c66511d93636017846c9b17089c15f4d8988ae04bc24e4d878bb2188a6c2cb4d083a2cdc16789c0881f103c56d49b7936e11926c1c6ab02ee249c1a54d818f060da24cfc205133d298e3508a629aff015c13d4d7d8d420dd43614cab8a2232aa6bdc3b308d935e62928511162d32864c88ca09aef12e450688749aeb196435586a91abd31ce1578c731ae703ec5194d718f2e0f526b7c5c70f3535b62c185a897eb199c2288bf49ad706ec2a84ad38b922b4a27dc0ef076e13ec6b449ef81de0edc6b489ef08d935a60778bc89acf088c63b4d4d85ea35325adc0dd16b50d3e17b8175069e006a6b2c23d1689358e11e86749ab708446ad45d38cca0f5c34185d30b022ed464f4c678caa319a5ecc50d17b1358607689a89abf0f2423e4d5d8d421b12678ccf107a92ed62e085bb03d62ed26adc3b70b35356610a83089aaf01bc1e185e107dd355621e83f0976f15dc2e58bb69aa70f0c2ee83e89aa317746394d4f88220e826a6c6a10cce198a63cc66918f10dce350837303e7) (ReplayFast.packedGroup 6 0x212644e8cd31235040608081aa903f016c4b68acb1bd51fd602d896d06a638fc3d4431f8d020c7a3c1c3330e8b0bbc1a446eb848a1baa311cb5106f636f4362416183ae0cc403784c702c115762668d568ab70de43a241a982ee06a213fc06f066209fa150cc310f0506e61b786651ab90406080839b03230644709418d85be0d6418040b98c9a0ddc18789e480b723bc02d80b91172083c0fa88590372246c16f82a1113a0d5c373897906021dc44c88729100a173c4e28e41094a12b4259855d0ab621f4372896512b625ec365867f089e199c217848719fe10f44908073031a063c0b180d30fea11ec0fb8ac08543352405c88b900b6173c47781b912360b7c10781f50536256c259868b138a203c1aa89fb11aa0c14074887d03ae2ee214dc37b04bf148c00241b983720db405c82a10c461aa464b861505360bbc17a825e8c4706e4311836d072e06e405c8333118e34ac5a88d488543216405c81b910920db445c805b0b1a23bc61080a3103e2ee40b98a1505420bd419f8c29069528560dc836d10b202e43118849014605cc610839915c20cca424c36d03b60e6a311c1b903ae067a19fc0a302e629c20dcc1b906de35220dcc33f0172016c2c6862307361a9c42c864d0c8a06e4424834b085e1b6436d80b10bea286400c8c39057e0a82311cd490d4e1b0a0dcc6a70c9a19146f940b98aaa23bc42c80b906a6178c550891b03722274373836112f223543508a1516c61b0c62b8d7b0c4e1934322830f1be6188a0dcc0b906a62a8448d8cd303720e6a550c5e3017223bc1ab835906aa22744bc88d51542144429286271a56184c19f4b0986620e5a50ac3530d42261633386c283730cc42f180b90aaa23bc0dc8e45130a246c1ac835512f2235455085110a4a189c30a8d2a930b02e41a98d490d42261432686c2930b0d2416786268373216405c835311de308444e86e706ae25e448d86a11af61b0c051864d156502e647781b9120a216437389790dca25ec365898510fa12e405c837b113a03840e58ddd12ca19fc2178d7b090f19fc5c440b98736261443e84b90dce25e437286cb12f606e448288ef0aaa216405c8487113a2854610895b0c36272c7214487838a21f4477818101c207946ee81bb090e259205cc98510fa06e448288ef03ea076c05c889d01c226a44c888050ec238324c2c331072e1b9c4bc83790bc61b9c4bc87cf113a0cc437286cb12f606e448288ef05ba016c2c68859073a33fc30d8d9907b225940378c81066e1bc44ad47cf86f62c220dcc55500b6163419587cf0dca25ec1ce83970d0206e453c88591b2a35242f1837b18ca1b2c0f2822f0db601b421e80410c6a0fcc24983d88f9f216419f84fd86560e74340878d19fe32cc27e46e386de0e5a19fc6e512f5016e4b9833f00b5092e1258dfc867f23bc19f89790cca07a4525889d06ae246a19fc35311de0d941b18359113a246c19f86e312f51bae04180850f9e35d45e344999842384c148819305790cfe46a82451a02360c6c587ce80b725cc02d889d1a9207a63328b5106f638f2085c2df067d016e4b988ef129624c442b85dd00b622e424c887d0972038437381cb1c9625e43328be114960de448d88d505be2b9457487690ee21b9402e805f04d21ccc394897b17ba13b40c5818f1b8e05a403c810b12b60abc6348d351b95042e4e38733040e0b7c0e580e116d22e2c085863d0f2607a4375449980b622e447785dd10b231cc4ad80ed09661b9c372897912f61b2c3328a5b1496235448d82df148a32043b88965138e131c33f8a41130a10bc1d88cff0b421614114803d00ca0fbc0ac8499194d31ce2ee8859099a0f0c6394d73878613346b9405b8bba23bc42c8e4f1ca221f4037805b05ba24145348cff0739016e2ee8e4f1ca221f4037827d184e1e6c3e78e5304c2016c3134e5380de23bc42c8a69024233fc521815f12b6131c64089649ca3393c47785dd10b212e407086e7039625e43328a4b0c5e189c6bd891b08660b7c6de8ae900ae1b9402d879b04fa25ec216868104c1393e47785dd06560cc4482887d0972038437381cb1bba25e4372896512f62f7433f862f0c4e184c20b86891a5539361bc8c4e9c9723bc0fa868b101e27ec181830905be081c373891b11aa36944bc4dcb8b0634aa6c1c8d506e2216404180851b06372a724c5dd055d1d362e7874d1171391e01a80ba9c8b026c05081e49c8736644b24e418b9e383271fc5191c7b36f43614e3b887213246a94ca58392329271cc111038e0502653c651194d2cfe25e8c088e732a9459f87389b7b1a7c34e8d2a9b3319fc36c471d92f20d4c1b1836506b2235444e891b03ba145c122871d0f9e03dc6cc471d810636f20cbc71d0a7a2b0434e81969c6f145437089789c4f0dc470981a69bd71a943518d2a9aeb1aac3548d2a9853098c4bc86590c8e25cc18d8d750b9e1b844bd86a712360b7c1ac89c5060212943b78703135a13b461483b108c211d44ad4d75917225cc2e7831b12f2216437086e70d6e25ec4b686a70d4a1a8c48d8d2b05be10d46f589c5094a305c2b847418a82389c3a04b838a26141c5c14c238bae308a564c6691ae918e606a86388f5f13a456441af8076106c1e74027822a03a416e81f50f5e1ee44dc89fb0e12330c18c8305028605040d782c7132a009c05489e68bb3))) (q (q (ReplayFast.packedGroup 6 0x18ea363c83900a6014436388390c761d0400b800d002a1eac52386131696311c3268d9308151d06349863b1072014c0288741104e0cb40f0832516861934526474190721a4c336824700a6013c3a0882d0656287a3a0c017002a00343fd84b7106a03a416f8b0110aa173c1078a810d151a4e31d82471072005c00680150d26007c37287ab0d962aac69b88351a361f1402d81f506560cb44168dcd126e1c762e68cd88d2720e40298051064e18ec41c805300a21a4c363c65b06511a4e28a86670d8a0e4c51a463b848e20e404f809d012e01540298017001a005442e863b106a0b7c1ac86930e3a28e437386e1127621443d58d1b1696311c363832b15ee197c326805b105a184c2e6840b138a07e41078a7510a91a4e02980510d251c760fa884d00aa014c00b800d002a373425580e90dc21eac18189911a361b1c402832b00b61a2c2e6882c8dff013c02884a5095a057c0f088508c7718ec42e4693865a0c9a31dc017001a014400a86e70dc2214459a87aa88bb0a9415c42479072027c04e8097160e091c0288053170d091e41c864f0c8a0144029809d012e027c5838da310c2005412386e110ba0dbc36289971081091e41c809d012e027c583845d0c8a01440298da310c2091c311c6e110b9117641c805100a6027404b809f160e368c4308017001a00540f4c6e5003d04064dc881b109a2a9c5a0405b8202016c4b681e911aa11744bc83791729117602d896d11de1b844bd862302e211720f4c8ef0d26256c0f4897902e2188e02d871d12d907a631188ef0dfe1a4c4ad80ed03d22272311c8ef0dfe1a4c4ad80ed113a016c4b6862312f20dec28e80048c47188c349877512b5188e4778973042a1a4c4ad89650c4625e41b1860100b625b408081e111de1b84254863a8c4723bc37f869312b603b444e80d300b625b408081e106f614745a881a50356188c32284cf00b625b408081e110b215cc2b680b309d206fc0518d2b0c3e154a349c74112f22b2c34947418dfe034c02d896d0202078426587590dc225ec40f8bc31a56184c3e883d91c761a4a31dc97b0c76093a37fc10100b625b45a7805b12da1e8c4b981010dfe0f643a689650d26256c2768a368d2725cc3ed86928e3b2d3c08046938202016c4b684cb11de08540f089790e3a1804370897b103e18ec5e18ab11a56184c523890515b21a4c38146ff80b625b408081e1098a1bfc4ad87410fb7040402d896d03c21f6a37fc10100b625b426288ef0f4625cc10a81e10fea1dd44bc86ff00b625b408081e111de07d4299839d07360cb41a9836f0612241448d8769070a1a5c40e86d30c1610e431547f5887215c237fc05b12da25ec34686fe8eeb016c4b6810103c223bc3708171190e25ea3a0c9790dc225ec33f874116451bae30986268d2713b45a7464386621b8a31dc10100b625b43a68aa507b1065e30087030c76276a0c1c6a70db21b6c0c18aff06920d1c17b8a188307006417a8a19069504060cb864312f604040c183930dc200144bc41018c8625ec080895b00b638dc4b6464380b625b4477887d03ea21643218183038a27440f181dd0c36227436e80e10a82159c4b2862d0962171c345880f13f61c245728141123604543538d1d1209190e02d896d020211764ad85130a0e34ac3098b251951060e02d896d020228d44ad4101830625e443e88ef03ea0404370897b096e1a2c2e3817100b625b442c862f0c4e10d43098c171a560c6e29f8b7c8203060c4bc887d096e23bc074880f100a27ec14d8ad1113a246c1b6831b0202235218dc18312f221f40cb88ef06c636844df8905040e0cac45c410190fa016c4b688ef01d212dc0c18979100a0a6c44e81dd101e27ec568891b02e2116442c86eb0201060e18d887d11de1dd40c186650fea27920c1c775063621f4477897316c6235410a87a9137d030e4d1845d0c861a4c207899d0306030a3bac31b00b625b443e84b711de03a40fa894b1262215c27685190a121474695889d0bca2b9448d836f0eea25cc4638849934632842368de516b608644cf477580b625b43328e3e863723bc43e84b703ea2644402868b0b8e016c524896c832f1dd445c88ef10fa065c4ad84b703ea0c6c34585cf12e61e8e02d8b0112d90c6e43e819712b612dc47780e9101e20144fd831b0f4625e218dc80f13f6201443e819712b612dc47780e90eea22e450a831b1091299e2e7868b101e20144fd8849994233744df47a385362a8444e429b86ca140c5334197909219a44248775032e25e402d896d15c20a6c2e38e3b07860f643d185130a0e36b46954ae1901e27ec477805b12da1dd40cb871d117221f4550889d01c22b94184891b040e335c46a4aa180b625b43ba88b911de334c48d8a4515422352424c8ef00b625b43ba81970e3a25e445c887d12e60c6c2e7829b101e27ec184818d01c2212214dc8ef10fa016c4b681f510b21a2c37084b112f61ce44b24197917223bc43e805b12da07d442c86670a2a0a6c4c88805159625cc2e7868b096225940cb87a29597016c4b685150cce2a2c2648db08537199c02d896d0a2a1ea443e88ef15960a6c46a889d040e3392565c05b12da342c1bc8d9d1b792a860ee8bbc94e3177c5244a158cca1fd443e84b711de03a4407877313f613b44f2cb790372246a463c80516151dd602d877512d9) (ReplayFast.packedGroup 6 0x341d683ab094a24dc61a893a87db178c21e83ec826704cc24f4775801a1fb41d483ad094a12dc49b87fb0cce382202dcc2300b5136e26d805a8ec7382c02d47619a2a016a3adca9900b516b63ad805a86e716b41b941f38b5a07ca3accbb500b5174e2e9805a8eaf16b461e474d9a5a016a38ec5ad1a211bd6607805a8d8f16b455646938dea016a342c76300b518c6318805a8d072c3402d425b84b6016a33ecd3700b5095e12b805a8c7727f402d462195f2016a166c5ad059904d609a805a8c3b342402d4619944e016a30bc75700b51846549805a8bdb2f0402d4405880a016a2edcc2d00b5175e5aa805a8bab309402d45d1957a016a2e2cc2f00b517062f6805a8b7f2ec402d45bb9746016a2c9cb7500b5046e08d805a8b132e4c02d45878b26016a063c0c700b51606512805a89e31e7c02d44e39436016a12ac25500b5096612c805a87af0f5c02d44a38c32016a21fc62100b510ae30e805a8817184402d43d98b12016a128c25100b50c6e33e805a853f1a0c02d42618baa016a12ec5db00b5091e342805a845f175c02d41e98b5a10aa0d2c5ad04b905fe2d68260820b171402d41018b7e016a04fc5c100b502762dd805a812f185c02d40558b0e016a029c58100b501462d683d8808b262402d40178ba2016a00ac6a71b31003600b800d002a011442e86e710a2014402980550816144c0d24055808a21743738851002e003400a817e80a70054028804510ba1b9c4288017001a141c0d2405180a207a433980530d16203c4fd8835008a21743738851001a005400b81010f8a07a416e83650eb20c0a028c04510ba1b9c4288b4f00a1014e022885d0dce014a028c04510ba1b9c4288017001a005437087ab00aa1294604893a809f0b744ec821519590116022804f0d3a2d8c41882470d81011600b8015001a014442885150ff613b402785e502021f140f48673107e210c0228835020a1d6404b8a97109a1d346e684b70d1620143b98ca110920d840fc88551c9a1e6204bc05100a713c44284051809e1a74080809f002e003400a85550dca315c3d586670c26342c525829f0bee194436c404f80a6102c00b8015001a013c02887fb09be142400f86e50f56128c25984e3013a04044cb84ed0f8a07a404f8097106a0b740768af106a60d5c3618b070c9a2112029c017002a003402780510ff6105c28c801f0dca12cc36587610c5e014c2f1882c80a7003400a801702021f140f486730d16203c4fd80530d86199441a8ced10a9014e0f483531ac220d2028c50d0c75013e0068015002e04043e281e90ce60c6c43086e510a22d8c4188247106a1d641b080531352264440280510d16171c02788551ba629446fd405186362184372885100a6005c0068015094a01445a7893a80a301540288af3141d014e0068015002e04043e28b63106220d41b0875903d219cc3fd84f1020a26a44fd880f0d1612a425b884d0e9a209a027c5c700a6013c00b800d0b1a173c117827b1059091e0068015002e04043e281e900aa014c32486450cce199441a87fb10aa0d8412382151636171c2e08e02848f1294254824710990c6e546800d002e2d8c117831b0d8e20b218dc1e9106a2a3442a8b631062003400a801702021f141b08b39094a2a5433382470d261fea080c017001a0054080801f0dce1b9442e87ab0d960dec60c831b000910d6074821514f90c6e288852508150406080800d0a3a217400b80150a2e06963fd8171106905fe37087ab087207da080c98b06da0d4c0ee817f01a615540c081e90ce6015400b800d002a28bc172837b10ba1b843d5883513521da43b889b90e661f8c6e68103127e2cfc080884d12760e0408a877482ff06942048403013a025c0068015177202240bf41a5802a0c6c38e8377034a1ebc5be431b86362a4442e431b802e003400a819f10621b843d584350636102a21ac017001a005437087ab145e0d740f484350ae6129441a843f10aa085458d85c70236380a21fc1e900aa10fc02d87a31c0a20b23d1c2070b9a2c6a38ec3710e391dd64218045028228b40a1475981a6027c04e8097009e014407680e11472209c2658a56848f015402882468e9b013c02884c514ad128e02a80510882110c251884c8e832f6c055826e8e3b06ac0d2808502ee102a251c67f09451b1e029804f0bc609ea311c0e51791091e322864b093d07a641c81e90d022184311824706f620e40f4868110c2193c32286e50d8a14744284247848e005c00680150f8a1b1c1ab88348d8f003400a80170f8a1b1c41a46ff8c9e191436146c790721b1c12381e90d022184343884d002e003400a82df0e821bfc38e874d101e27ec3ac882d148a27143cc86e103f2083c42e8e4d10a91d6602986c7009e287a3a6c83903d21a1c42686ff0e3a19ac345471d907207a4342805b00a6013c38e4741907207a412380530d8e1a1402d86870cd6013c00b800d002a373449d8ae513222014345871d8b8e173413e882c8d8f20e40f4868500b61a1c3358247002e003400a832b065a20d44168dcd12761c72349c4a9109918ee28f840a83d31d0400b800d002a1b1c00f86930ff618ec1238839106a07d40f487ab1a362d2c195832d0c9a20b46e68d3700b61734706880f13f62de41a986c283d3005c00a800d0d8e07a23a0c017001a0054363801f183e)) (q (ReplayFast.packedGroup 6 0x185405147598816189a0aac149073905364688c450662199c0fa86590c9e1a743508bd91a86245c23a847d06aa12940a680d301ea055407d83ff150624044d48991100a35bc34547238cce1b12390c147028607242ce46f5808225bc364c3790cce2d8c6e286c28c2f0b7c1ab83008a6f034c1824501894a2712272cc5917b11386333869f18a5117643e817b069511561228dba876b331c44c414f935a21e40fa843d00d618bc117857714760ec41f583d10fb901064ab81f512de053c07484b7076a22d402089011c4225ac33288b914fa044c3b88cf90bba271c2e68c7f0bb6174402983b10eb228fc2dd4041876a053c020896e8227203c4fd880519be3282020c8b512ae12dc07481f51172010440286c9194222642768a90808322d44ab8cf90b8e173454782470cca2f842c985db0ba2014c46a86c106f614a4020811309c2198a1dac14f12ae12dc07481f512de0ed44808c3b06562264371891715ca1dc44c88733138e201467c85c7064a17244b5824b184e31fc6bd801f05e62ca4095432584a2091c37a8045064a015c5b643b583ea03a425b872119f2171c41a897105ba213c49589430c4e182c22a896b0cca2f84525835306f20dec48b8da111a2226434b83850ed21dc45f6892f0efe20744e38111021a0a1c19d86d309aa0a2429b87cb0f9226c439b8501076911560fa80e9096e1c8467c85c70c4e182c317883512e2172420584a31af610cc6a1845d11a2085453e87690ee226e440e89c709ca0d4c1b789170d2e0e140118bed0da604244b0853308aa185a272c69f000a1b0c27684df09ca13843268baf0696258448b875d0c2d117634f837916c61b0c28884e50c9a0d2c4e08aef0022088422e4721909e24ac4a18803101e20144fd89a314fa26a40fc8353189e25ac10a88d116c613b415c884908da2b6c14085790b2a1c8c390483585ba03a40fa869b120a29f44d481f906a6313c4b5821511a22d8c37f84ed085e246c51b883512c1246e2e385c90235241634d836712c219fc430c42f106b35ec2434683961e33e21b3c115096e1da44c889b90f76201456b83190bfa33e42d7831a835f0cac16f86e3122d053e4b78879035e22d4198836712021e344f4839d153a028c0a785e314d10d9e19887cf113229841b3897112ae35843b489b916120dbc48b8675046601bc50f43678f9e226434d8367094319fc217883486cf255c4b0881908861a6c36680ed06ce25ac3328bdd0d86292c27683531bd2245a1b3c36708c717242e0436781da07d43458a97101e13b44fd8b6311a207ae1b08d58835f21e44ab81f512de213c4a18263117207ac0d789611032110c1b3896b151e1a2c2e08803101e26e43aa84630d92240444c837b19f5118e16e84fb03210d9e4b086cd0cca2f74341886109da173451b41af8d361b3433f81af12d619945ee86c306f6315c3448d430bba26920d7c69b0cfe10bc41c84871392240445c89570b1a17042638921087a01ac0d783eb07a2173c0fa8d2716ca320c34587e508c625fa0f5c87906ce07aa1edc1d7073507ae0fa826310f207ac54783db0d1620644ab84a9094a22e44b58971109e250c44c80ed120a1da43b789ad1236245c4938901065a04a425085bb147615dc22d85d8924f1da44dc8675004623bc1198109045e031a48dc879117207d413181eb151e0f6c345881912ae22640768905095225ac427894319fa2404477822f0b760dbc2528005149619344048a030a5123be3b789ad0e0a1da44dc8a3b076e06421edc26310f207ac547896b1172255c407880513f629541ed8819120a03b44778898920b29f4182890105be33f448b48ef86f622e44b5846316a228ec2eb8c7d00090f6e36483db11311b2640789fb100a22e407682b71942307446843db900a22e41bd800509da3284077837b16a200142888d4310f2075c4078755100626e445c884f12860e7c19689010322016a0f5c8b904c6255c3328a4b122e0b7c36483010ee2271c2ee8be106f20dec44c80ed07b617442e283b1008228c4114896103d616021edc8b90cca292c48b86c905be0c042ee8be106f61da44dc89710b9a2714252881911aa1b0431784330a52137c1ed8d6312010f6e19681290d0e12841ed8ba90939235633286570d3e1a74463cb131a8522e60fc820f040e25ac72688d0913b0494193487d85ea3432364c35306aa0d5c4688899147a2d44364869d1a852186076889906f62d442888c6f1a85217661c803d01fd21664fd8e16832308f416e81f5063225140d98a0519b60b0c0558ce2801b00340c840b9801a02e219fc00d067d121e006848689fb003427e4499801a126242bc00d1ae51ce6006873890ab00347134851801a2b02426c00d1b65210e0068b76907f00346db4839801a33fa349c00d0d2520d60068c989063003468f4395801a0e52416c00d18d910b6006842c904f00345e7481f801a305a3fdc00d1841044e006811282f700340bd47f5801a249a1d4c00d07510ebe00683ae880f003420347ed801a29fa1d6c00d07590ffe00683fe8fcf00344e847e3801a28ca051c00d01451d2e07685030952110c578437194321b6a1a2cab902520cb4621434387a61d2a15bc36119d1003e0068371082e020c0b98195056e0afc14883450686003c05147db897e126a3e8c0e117c51ebe0fa87e68f3f) (q (ReplayFast.packedGroup 6 0x21e427bc9e90f1a3214051414d85ba07d45ab8769132226e43dd88050d1613dc4b085bb029913de221811513ed0d9e00082dd0dc225c41b181f50d4a13dc4b0874b113214c443c836716ad14c6198853089cb000c45a83b5094a13944ab8819141a17c42ae806f0bbe0fcc2198d430b4a31c42cf821d044a191400f833102462cb46b5815e8be30efc2ae8d430b77000437089710b3f184c3518d988abb0004370897109ef19fc27b44ff8832105c1f944e5876a12941e28003116a177c237893309b310a400188b5076a177c00086e112e219fc3448c850c5e34a424384330d46350a237c3c30cd201bc41f855d043a089402887ed089e03d423d43c5800622d41e283b488c31b8400043c580020ac42ef811a876b000c45a88d1000225ac027825d0dc2046c4b8400391a2098c001896b151e0ed2001c8d100860f14000800300a61b844b8840507931a1432386a5118d000e000836316421dbc38287691372081c16e81f51286213c2e6823d0f461d4c137831905ae0b5402b81b3027a1c4c1a6870d0f821cac1e484a900c2000c08e43c9894a255c1e184bb07de120402843c58b8e0ed42ee896a876b07d4000836316422644402868b094a1b844b8876f135a081c300804f0b3e065c20283b108c213b4323865908ea255a19ec0ed0a062bc2154c0e11bb902fe2c283ae8087000446880bf14ee010c154804f12d608cc2ef86e112e20c9443c8cc312c2189c3178d7b0c26186c21984870d4a350a027c3630c02013a192c33115f50aa6119800105520ac6370897085531d8c139c6570809010e05f8a7704660b7400088d106c622d41038b2114421dbc4d686e112e20c6c04b81a912d62a3c3008b390b3e1c0c23084ed0db2255c3238659008506a600b80530ec102fe05f891705ba000446883630eee26444ed88b5133607e44ec896b0606177c13f80d310f2038444c836d035203a44ab41a98bbe19a46dc892304a6100428781a884a7350c1e485211961084e33483c30b4e11bc23e40bf800223441b182dd0eee264418180d313b622d44cd8201042607e44ec896b102a1d244a1892b109e1a4419d833d05520a2405f86bd0dfa13b426c8aed081a13fc4ab86690bbe36e46a18451078611f20d7c25d023503ce029866280030004475404187ae115a000c96f0082138400040c19be2028a021c24f0b3e1294606400192de010437a88d10086030448080f3116a0b7400083b481e7240416e88790cce11640fa80f3035e2aa444c836101c226a43b4899113721dfc4dd88050d16129449984b10bc6113c02a875914963164313891712d6182c30985770b6225c42ec83d3070a1a5c0118797180204340b4871e835f240443c869d0d421b2c5ec8d43122e2d441aa8385113236fc52f896081e7171c079869d029b26846a140f38cce03cc4b585c90eb22f6436040f38b8e2a2c3138bd9106a102a060c87911a207d406088b5065603cc4998c3b113203840a6877113221ccc402868b0b8e0c942e4896b11aa1394545415586561b8a0a6c87901c223441b081af060503ce19588790cce113c34380f3101e27ec0a688990a460dec62d891705be0d5470b830312d6034c5718d5e829b1a1c0c0836101c22b94181891705b61a841b782310e621ff40be40f3889e0cac43c81f518761b8c44c891701c22b943b4877113761ccc07984a500aa18642f1869d18b220d46bd862712d620c4305857716d60f442d840f3889e1a2c2e383250b9225ac25f8c5900a903060fa80c105b6196c33082ef05e20bcc48b801f148a2644402814d01e624ca0a6c263056103ce5548899078a29143b789ad0ed226ec3bf8021040e098c333845903ea12fc02a847b007a35b44b58a8f18961204427897116d61a5c1e885bb0aee28ec06885b50b62180c11b86cf0742059c60040c184c6199c0fa80c11322201415884a51266113c34380550d3a317c3318b6b0be2022e31583df0c4d01563338bd91a71010e37a88d112de010433381f5029a22d4103805501821dbc4c88705135a201407982b1094a0cb445a866704e617dc4b5822b0086114c07a812108f60c8c1d88a3b048d010e02183b110a20f1451d840b0b12007a021c32d180a0554119825304de007c02b80fb1a460e74021851f03be022a0aac32d0cce0c840aa890c84a70cb4129860790720e720aac32d02aa0c9a2fbc5dd1aa20f0c15780fb0fc509ce13988b4856322d434582738b9a1d3454740f38cc20bc41798bf3003d03063338a450fb9015637a88d112de01040a688b512020b741da896f00821bd40a688b5000307d43b489b912de01043a88825122e299437a88d106aa1dbc39d87050efe0b74103884f1256250c43e867500460e1434b823501220cf41408289018206c402a8d43081a2d4444c8169133a03cc38a87ef0562000416b86070b9e09ca02ac69d00aa102c2fb487d92e21b2c20248258cce292a3a8c2dd0dea2344103896f0082199c0fa884f1286173411e875104da0b5c16a83b50ed226e451083190366277c41286e90cea1f7652589168ea31d444c883b5948a276c48b8361076905364688667029a0ec43ee8d43079210544b582150c5e2d44525825d1132245c51d89af0c2d2126028855c8fbb1a7433387dd0d8105363ee814c906b172462c896a8eb309743ac47dd97b2178c3138d2913d2) (ReplayFast.packedGroup 6 0x1b8425289330bfe1ad42dd819b03022eb442e8011003203fc010803907720aec3c98281054a1e0419d82c10721006634380c501920ca4539849e8023006400880fe8337000c09682a711322ecc6dd8bb904e2066c0f6434d825a000c000836506b2226422a8916856325ac0018001056223ac1af836506b2226448b834d17710d7e1af8879076a245c3378577016e22d42e58001025a250c427820f05be06344e2808f0ed21dc43b784a5096224cc4dd8729135a166c37083b10d6a25c423b8817148e20c42dd860b014a37e44f0889901c22eb21dac003016e22d400082ef06d60e6c0e2834d11d6226410780e106121dc43b78729135a2d6437086b512e2062c0b1884486bf04b41e28681099a272441c842f0c3e1a944288816856325ac48082b111d604b42668137016e22d411e866f0aee172c0008943109e083c370897106be0ec42cd87d70fc226e44fd875514fa336c012819086bf000c05b88b5041e0004096881706be10bc41c87a1122e0634496812d102e0d7c217883905ba02dc45a823d0b960c6408486d90c1605646b280570fd21d5466d435f8c8a2432158c96b11d621e44808577016e22d42e58001025a1164495884f041e0b74712833312c2113c25f82b106ca038408383070ed20ec437089bb08f6205c4b8864517750ac600182a717660e5a096c2b1025a226400182a717660f6a158c35f025a226400083b50ff60ac41178c84876b000c153812d17660e6a1afc95710f202dc45a85cd0cde33e440789fb025a2264001800111d62ee40748ad1069a245a096c8eb0002255c281836501da04b443c81f5000202dc45a84b70dc21dcc3458971063b171c2e6811a825b00041b2812d1202358416e874b0dc225844b88769137626e409b80b7116a250c427831d12d62a3c10788ef04b50c7633f80b7116a177408d86eb0c4e18bc2e6823d0c16278c2638433021237d46a1412d825a1774230862712e2086e30d814f90722722096c00106ca03b409b81f50a0602dc45a896b151e083c54b830912c21da43b78991025226ec40286e10d1625c4252814f065a304441840b7878a000c05b821b025a13f42f18325023632140bf412d80020ed448b80b703f2000c475818d132220140fa821b0442007c1e4896b078a178c6bd891b190a189c317868b0146184c21984a5126604b46a1867f1be90aa62178486816f0f244b583c5076a245c18e8899123602dc335867f11d60aa4198887912663362154c3c511d602dc33f89610d022404000831d11320ed448b835f073a0714125887912660aa205bc5e3078a0ed40018c850c4e18bc30980b7018210cc6a143c9878a0ed400182230bbe16947028c850c4e31dc20a86131a86030405bc0b3016e0aec529827a81831a9406043c588c225c21dac00306d62c241da8001063a000c1b586e112e21a9c6bd81e503762acc32a86da876b1e840014367853e0f5c5fe434d80060ddc24c431d88c225c4001837707361fec30d82c78bc6189a138c3770ff6066c65a425385a205fa125c5e318a1000e00188ea832f091c63a41538f4a09c402f86fa824332741258182808b1774543404385ca38aa001c0010562010c001890111a2094c16380010242011445a8097040e0d341b18589003e054c4b58a8f0c02065c12784ed094a348c40c41538242049404b8589003e019411781a9078e0c7412c80a3087a0fcc0a9839c808b0cbc0378044858f094c0218003058e24021a6c129058f0cb4349839c84a7010c0018901000223441298129058e25ac30082150b9215dc2cc832d0fc22f144fd8e17122d0b1e34084c7025237d464485bb0cbe19344d38ab884a7014400189010d02010c00088d106c60cb427e88b5040e1734129891705be27142528819058e023c4b585dd10ae07bc3788228858f0004300896b0bba0f0c15786f10fc5094e34082ef0d4e386c36d82cd1bb107c61778e1a808721e4001890111a2010c2528a0d1266255c343844f03e2094c2ee83c30cd211ec72485a517ce326a129c001116a081c4b586010dc225c41298cad04b507c62528933141a255c163876f135a00041a6896b0dc225c42528a0d12ae24cc2278669078611ec21485e30d0e39242d28c5917ce197c0f8879f018a36246fa8df70a9a350c051806d09fd0d360008601042a034402c42c78d0e21e40008363058e25ac10a8e170612245c0708c5b11310b1e2f1844f078619a423d80d3061207e42d2404390f2000c480800103ea234402188b50dc225c43408253132220143458a8f0b9a014c1e4867c84a7081c0008363148a0c2448b80e1193a2264125c7fb033d010e0018901000223441b1804312d6180410a824f029b172402cc32b09b5010e2ef80031202000435686e112e20cac34083970496309c00f82f30ffa0c8c41380cd12520dfa001c8d1000622d41da83c509ca05344ab8461008613644b0404391a2010c00183b5078a13941b38879022a22d40a689570bbe0b740fa89431256213c237868b04a61da43b889b90f761ccc18c82c7048216bc246848f0892112c0da85390f961f344d8834d01ca01640a1425390f219a416e800106c6094a237c8790cd20b740008363101e27ec129cad9060607e406980e11b72084c44c850f04a50d9e45a814d12ae21242ef84c108dd05362ef800106c61b844b88367029a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c6003871487f7001c1fd456f800e1cda2b6c00713bd025600380948ad7001c37d4569800e16722b3c00713cd0ea61d48e1e8ac303a45408cf887531a7434f83a90ac2098c1bc85450cae19945894565869a12f22a8c30106120b7c2a845618cae199458985608ac70784262456187521a7c34e86570cca006c00e87a7109a177c2d0455d8cda2b146b143a98d3e1a7432b86650aba006c00e8013075216a22aec6570cca0efc2d4455595be05ac4c9854e8aa3244c076888a8a9f22545ab886281ff060407f4545803a34fa062c67f076a10ec24d4007800e03122a1c1d50145066e21181e3000104b61da84c2818b04b421080c50336161c4a8454187ae10e41f4412d818a04b229fc421033e12341eb85d710a20fa2273c4df09ce11d229ec34d0722130a003c00711c514e633f83b5172d07b60f686c08a630d7c002452d884218ba062c0c511c514a60f682570d89149e05184a30c59147621881e109790026004871a891319ec2444519802e046a19ec3650679145e1b2874a80ab067c02a45158bc60c92020c4c70081144e2198dec83db067c0f6450b866a16e2284c5df0ed9141e2668d2289fb095c68c44d18aaa13420f2c55503c913962aa852c89b7155429444d98aaa149a267c5550aa1132e2aa854e800315c400044c98ade0002262c56d0001130e2b58000897b15cc00041e383c600020eac1d50001123629e800088df142c00044618a12000222ec507000107860f0800088ab12f4000443b898a000221cc4c3000110c62678000884f15a400044258ace0002211c43b0001108621c8000882b159400043db8ac600021e6c54300010f262a28000878b14fc00043b58a8200021c8c51300010d7e28c8000869b10c400042f18a2e00020ecc1d900010aee28e800084e3158400042658996000212bc515000107760ee8000833f13240004015833e07743fd8b3d0d4e10bc32a836d0696186c00a8d20818b001c117800704ca000415d8257115a07d421c82c11836128c3f382f104e214645a882b116c62d3c44889471a1e21c406280ed14cd0bc62848dd3169e2e944a38871018a33442e786828583102c31242bb800e24f413280010a2a08bc51a87e70946306a158c6650b2509c600e801b00261e3a12bc2570002001c132c5c10dca254212bc00704ba2922062c4a510e212dc258893d1282199c28a829f07ae113c5088a0f14d60d9c06282570f1d07b632c869d0d3e01520a4c29f07ae027a07dc1f50d1500460838b711ac9001e07d8001025a001c2bb8947029224f42ee80fb000212cc31f85750022327c5f088ad03f20d4c2e689c48293001c2bb89470aea3922096c6e7129903ee00385771602251a008c0070aee05244a3400783ea03ec4a385c9002226ec40187e913f61a2c096819b0dca00040f688c906f21b24531893d112212dc076887103c2001c4c088ad15aa23e20f6c0fb128e17240fa80111376200c34587e913f6085470b890f19ce292c448866706c2381c49e412d81f6251c2e481f500221f9452a87e913f625440f6894d0dce000409688c90c0208542cc412d931a224413288f9025a22b4107818d121e207c3d0426586ca26a408380e1115a242c43841ed83ea03ec4a385c9002226ec401868b12a207b449e87e913f61b2c5548667112238bc0008e0d095a21c44a0867f085e20e44e488f905ba099468588c884cb0d844ec41ed896612a40008739128103ee07d81491159066e370894c8293177c0a4887114e2000437284f712a105260a487710fa6066c53880008337109421084b90dca1b9c4a8894d0cca2a3450984ed06f6157c0e58890829329c400086e50dce25444a686651426292c1bd890f15ca2242096c32b108503ee0fa85cd002226ec401868b094a03ec4388e0d19f212c4000893d128219a42ee83c3085234142278727170503ee2e681f50d1612941318039127a02dc064c051006502de22783cd0bba008415740398966007e58080008023108c21385b080070b7c4e240018002000c37085ed12e1000e09680b7116a00440018961007208cc11e89010d0e032425285dd078639245df8be70cbe161400f80c50651032605b88b50072004400185cd0cde2584345880f13f603ec13280c9025a17741e18bbf01a623ac1a6830881f723ac05b88b50022000c2e6866f0d16203c38489fb007208f44808233025a258433480fb029200441e1812c82930004096844f08f6034c56886e1122e25c46d181090252050c43c40fb92c2032625f812c8073000c4b0812d097e02dc45a80110b9a00e41e8812d006717741e18e4907de37245df8033004100e600880030cde258409685dd0786392425f85a5177e15d447581f901a60d346e185b48007004405b88b5090219dc2e68001025a19a400185dd078639242d287270cae161447581f9044e0084499868b101e27ec0c6891706d618bc219845d1a8500861e184cd0fc50046158896b0022240447580b7116a08f4069866f0b960004427820f05ba0d3456a808f166636bc3b4876f0dc217e416189b913761c1418c8d6504de06cc7194011856204b400880f501f60f1400f868113920bc40a48c88802321e418580030562034c4b5866f0aee02dc45a85cb000204b422c88eb041e0d341da8309122e1da43b8869105be2fa43bf89bb0e52271404783070882) (ReplayFast.packedGroup 6 0x1a2c401880f022626e43aa80ef0bb502e63e186cb06f61b0c70f897700b61724548852312be0aec25984ed03ea1a2c401880f137226ec3aa87db087a02e448f82df13de176c45e85e30f9e189c44085f5131e15822edc7c306f6387c4bb805b0b92217c10785db03221f323edc7c300b60dec70f89770e7a18ac45e860b0bb635943e6c88119f624223e5c42103b210c425e468389661a0a3e1ca910a223502238c4a508e225dc373897d0d96199c0fa86c1086e1f0c4c888051c821a2c45e85c90eb11f0e36586c306a603845728309123e085463188d888e31b9c4be83a90cce03840fa84a50d861b041a9843708e2160c6b68c2b03f2171c4e683088f8303841b281f50a0612dc3d2c77319f11e7e0cf813f0979143e42a88f30a1e0acc29085250f3d143e655850f0f3f25f40b8895e8e3b178454345f98d0e2ca441645e78bc60fce21083f2805b00bc01683088a5f160c0a941c38b9a173c0e1897687fb199c33b41c38d9619945ee80170eb6118415980d988420b02040c8e712be23f42c6808112ba1b2c0e180110bce03620e1c8e711fa0d4c36186450386244c1ab8355085e225446687fb1771070e1a986c30c8a04841fe86d88103239c4af86ad010217e448986a70a5e03662e588e7041e23f411e82dd12be1c744238011020e36bc30587690ede0b2c6cc89b90e0a183c4aa8319140a336c3fc8119015615b2040c95f11ce0d6416f86ad0b96083c4e2808f0c02233437380d90386078c1bb80808f1f2164407478d88420faa3b6c4390ed9168e2d1862705a227523c0c46106be20021e6c1d5079a00023b6c421076a066c59e85430001059e0b381690b5d070e1cd8661038504b62528d7702591d8e14f83d716311d4621c84c28e9712b44aa474983aa078c051473b87522a2a19fc36f000a1b0c26d864d192e0cfa1fec9590b9a19bc3058d651376200c34587e90efa0de45b1873b08c214c4400869d0c2617d4685895f0c9a358c1fe89128e7735dc372895f0c361ce641c839a8e6f0db4398c1dd07351cae1aa89128a5f25746248365002a225206cc4210a5e028c1e481c307360de447381f512ba2ee444a8001094a0364345452f8c362cf41e2862b069a2004351861f052636420e1c1d50146186c59e810b884a18aa06cc80f13f6200c1538847124a1e841ce839b12261cac1a986911162239c16f8ae506022b4443a820d041e07f406c89c912b223f40858b150145042e4dc8a6505be26ec3bf83c90dba182c04b823d063216cc084857d03860a2c0b1810a8103108c2528001097a0ed41e289550a5e12c4040892110e91cae19888e715ca21d2390c4a500011c7e37381e08e37178c29647198cfe0ed436d406d80da09ea38ac4b112a91c4e27e86c48e070b0425e800109be1f5237dc43103c20f1a37ac32d03c20d1455a46eb88a21b9c03986b591021abe19684bb83c20e72228c6e700e6242455f86b50d261b1c4bb888103c2129421084bd08a2257c17888a1097623cc241c577047a0b741078365011e0c04357876913721bcc2418318897722040f084a5084212f44af82f1114212ec3e188f315120b74107836507a60c045b88b6488a3078425284508d8f1b9c00f46b58dce16fe210822f0c5d0f1e1178053055e16fc4af4073878e01cc37086b50d261a2c2e385cf12ee014c15743c78dc2257c1e389770b9e1ad467c46bd884208bc21c83d70a4e150425e83f1140600da1e3c6e7078d1ad60fa88f2878f01cc34986e108420f1c5a445bf8842114622884bc8a4f078c0ea852688a305c447943c7802e19c455f8969087216042a085bf078e21ba039c4b700e61baa20fc45108ba23da039c0730cd212c425c86e112d217740e3c3c308521c9c09fc39108ba0aca039c4b1096e12e425286eb0d7a173436386e110be25a44bb8421089e15dc37a848d079a23cc107807305e20e4445082b301c20d9418487690ee21dbc4dd8733135a166c31583b10c1618546b285b1014624241e880a50d0e0fac24f858900ae04240e3813e80e723cc09b8ba7038a078c0ee80a3114203841b283090ee21dbc39489ad0b32166c35a83b10c56063c23b861500e6107c5f846f58842066c261853d000211740ea82b3173e028a375c6e112bd1af625884b90dc225a429fc44f053e0f5c3ed822f0a7d1a4e2e686c70d1519f64be85db91e619ac4af86670d9619f42ed88a106fa35f4662852311b2247c1a98bdd040e0b7c4bb86838b9e271233ec6cb0cce12e433bc2570d81176e0fa866b12be19dc4c888050d16171c2e685cf12ee0f0c2ed467781c219ac4af8667056e2b9446c8c63123d19ae34684b70cd623641bc8a3d12ee173c47981f501d2083c33b466b91e612dc074866b01d2081c0fa84b70cef044c345466b8d1a171c2e685cf12ee2a2c70f805309da0d4c0a9466381da29043dc89fb0cca07d41fa85c717c2292c1a989c3123d19860f1839a8bff199c52c45f78722117447d455783ea0b7c1818769137224fc2ab881b1bbe26cc1c081cf8152073a0a9c6651856168c1d881f914de11b2003c00702a517c600387208b77001c4774191800e0642061c007018514d60038534804f001c01345b9800e33ba004c007001116be003899c881f001c207459f800e2d9a11cc0070471167600387188b13001c4f04573800e2eaa0e7c007039d)) (q (ReplayFast.packedGroup 6 0x170c3f681f90e3a22fc53089be872b19bc34387fd0b861fb40f78799026207e438e88a3044a22fc46985c90d16158440282db0c820b7c4d1832116d2230c12683951109066e37288d88263108c21c868707e623641da87190dba066c32d8c11098204c21f9c2e30b861fb4211868703de1ff43cc8035109a10e40fc839706a60dbc45f88c30fea171c1f944238976219c2e187ed03f21c74467867108862054402839706a622fc07489bf0d161f8c3f787690ee2230c1bf89c71bd21c1c27684230bb2163c31ac73b11a5108e40a8805072e170c3f187ef06fe233c338871d0d16171c3de84430fda23643468681063e07bc29983c909162fe408483d107f20c9c1798bd10f32028c2118634902b12ec43385c30fda07e41cb89910e3a0d4c6ea47f983c20e7a3fac0030b871c7425284b70966170a3f6c71d117e0e5c3f7888501da1fb23f7c7e306f6235c373846a8fdb22fc0fa839706a61f8c46182df06062644402868b0ee2271c3b487bb110a0dfc3ed88d90d961fb23edc68b0b8e1f6c45185cf0b9a234c0298c9e8fdb171c38e87ed14820ec420285c90b4a234a3f6c31f0a661c7438c88cf1586024c276810907f2193454a47e386de235c37086e711b21a0464e84ea8a1b199c39d85dd0786147c286872711951c76466871d11b21f8c3f3c8d70dca07b6333825703d91f8e38e8b028b4f113c25f85a68fbb077417880d48fb70cac13c86e5049a13aa3c6c66719ed1c8e340832b18d613aa23ac1f508fa11d406984a515991c76466871d11ae1c8c3d588cb0dce1e343e6c391069a1b543e2cb3d0f631d24264478d8d0210bc38e878d11ad1eae3518c4a8f1b1b9c39fc7490e730e4406a4723919a1c7446b86810d4a1b6c37383c48e3b1b3434d8a470c2631a433bc6671196198628f86c08c4b1a6c1fe425184662d1412842e38dc2235a016c301186614ac17082e3005a353a302c5850e39170e25488670dea233a079c66501e5169e1eb84e313f20704267455b847a148a2a1c3a906f61b0a2a0c58d1a1e0642260c2d10641104e286873e82bb04a4260883d089e05742098ab483b3076413282f1098914d652386dd0d4a132a27ec455141d13ae2758543073913ae0f1839c88d70e741cb81dd06fd06f60de84ea86732cc4076833888a70f1423084c8889728ec1d8878c82d31b84478416582d205942b8440180a209421ccc39912310cbe28a824d10720cba0afc06f0862057a197c32f07390ef626f84ca8733043c445427588020d341de84bd098615045f542138bc2084a11cc4530759088621180a2839f26e44a2417b83ea054c2e387b0828b108426440d5833e033e21084bc815321a41ac887e805f1b9441480ef10c60454258816b1006203c40289b913f61c244d180231116221c16e85c30a460e341c58233005e22540e780d301aa0394054830106a608e44418399028a015c1cd8661072e0754051844b113e0d8c442830f05220d1c1698615019e09d415c40cf852209ec54282210f8a05ec067888f1125112e35084fd0e450e660b58887101e02a416e89fb06020d4c3024239910e0b74431816b101e27ec1808353100626e42918709111a0c2c13182390666017c0a281c5073102a644380ef10c61b944148115096205ac4078709100626e42e1838d0716073c4fd8805134600bc44a82fd01522ce433b889a815303bc431811502d6200c4dc88871052170c1c6880f13f60e2c37284b10e12073c17e81f901a620144d1802f112a0b74011888b1106067c054889b13b222141b5855a815317842d3402f85ba12c408a867308861c1c0748a7d0286050401789950152159a077c0ef110d06e62188b1e81df1ecc077888302d6203c4fd880313720b7409b86e503c2190c198846b073e19d41a9837904660c0444281f91c2e09e42ef889a81df05ac40189b90c4a29dc11a89450dc2227c22586e501de05ac40789fb03c206e444d89d3020d03be22184a902d620144d188030f7620a444686e50ce613b41af84611586119444980ef076217942e2889b076614d2312c16b101e27ec3728385111607841a7839a88971b9444a86250f6619a4225467782d6203c4fd86e1113e095c0dc462582d6203c4fd889b020e2b54069835304ca156e3d982570cce293c362450f884218920dcc3a90ab606e44428a451115112e1d48676822f112c08b848a89330dbc0fc8c4f1a1e318c1878738861b1904186848a88d722a443687cf11150f1e313806f04a71e6c129434f86a60dac4438b211109073e0a081cf0285065e1958251032d0d0e25283c6856b1ab41ac83651a0e247c00688a0852f08340728a7c848b0454088856b0ad21e541a1417985ee0d2c0bc80a2834f03ac1db846b1ab5003e03d82be801b0dac122800d080610241a787ab01063852006c36b001e0a5c00681a705661aac0bb885501061fd41a541a7848a02140d3817519261eaa14bc00f06d612644a9400f86d60a5c007836b068e0ad4287400f82ee003c159450f86d61264287400f848a05d400787aa852f091453682bf0572020c14b87ab1b360aca3e1c6cb0d85176e1088b5c8a4707d457340b98f861b2c554837b12be387c4bb88f303ea02e446c82150a4622f461d87590f9e24242e48a9b1101148e365837b11e6387c4bb80b911b208540fa8aa912be001415d84b30b9e) (ReplayFast.packedGroup 6 0x124c24a8b510262235c12d88d3002e230416e8673118a20bc0b084ed0a22232c2f2821b0b8e17242d6421b93de03a467c8561100a08144d18de501ae13d42d741618262235c061c7a902bd00d601a88d701862c0a099c15f06b222fa061c161119a00d446b841f026212dc43381e1076a1c6435186a500020d34465403585c6219c00b88c10ce60584466821b110a0c7409985c919f220144d180e3096e057c1a9800509da11b406180350b2a044c45f40c382be0d4c32386cb0dca124201ac161119a086c44282e310ce0c7409985770b92005c460867319f2201452a859903f2165c1db83b31346200c01a88a301c612dc0af88c5105e22fc16e820504862da4233871909e6030c46c4243802e23043398cf9101e1c2440189bb01c612dc462882f074a08cc12185f10bc635fa099c21b110a0b8c0af8353002e0a7c1eb88bf06ae230c3508af509c604cc50482f7069500d60b088cd043622141718867063a038c25b8034863b057c1a982e99c3e234a171c137043622140b088cd02be0d4c00b88c1105e387c46988bf06ae03b446186431146343c2e78e2115aa12cc2dd86bc8437086c17181dd0ff61b9446c867f085d0b8e4e9815e84530aec002421b8d3a1a7c5a888ca82c3057c1a9816104363314333869d0d3e08a210dc15f02c23134461821b0c8e1aac35482298c66232a10dc2e902c322140af816111860d5c45f4161910a086c11481608437057c333821a8453057c350821b8452235a0b0c885117e057c1a983650d86235a0afc4cb05c6005c46088bf05ba086c46684fd0952233c0af8d6113520c04442816104b6343a0afc21b119a13f425984b710ce07842528017118222fc3b489b902be228c21084bd06be1184465862f0c56016c2ee860b0022234a0afc21b119a13f425984b710ce0784265801711820cc4321831d02bd13f62658017118222fc27e8b3911461b9438d44fd802e230445f821b119a234c27e850d101d13f646986650996005c46088bf04362334339868b0b8e1cec372854309da0d7c2308885119603b429744cb802e230445f82dd0436233433988d90996233c25484430262235c27e888501da3584578899109da201434584630c6913f610d88cd0996233c254813111ae22fc00b88c104b60dec4698b3911461f3c43389cb0e61132e46c821b119a132c46b868d09f914364fd86650a86358444244fd8996235c33f871909fa21844514161917e086c46680d301da03a4442816110cd13f600b88c1117e086c466867309662ce446986650a86221427c80ed0ee61a2c2e685c0899722fc10d88cd02e204c420f84a5096e0ed42b18866892314c400286c308c21a74465447987521b0a10dc21b117d0c3634c89b90f760c3418c4367889e0d9c5fa847889071d8c23c445589d206fc26542218e92131425e83c90441086e22a88d904361a6c24888d3002e23043128c690cee184c16388a3167212b46cc88ce8437115446c85ed11ae1b9c3ee888508aa236410d88cf0922234c00b88c10906130638d88a2890719cc2418b388923143446b86e7033e086c2108d5300a2187223cc29f0b4d115637087e6843712fc21083b50a7214f410d84c28847113c22a8478883f12cc09843f9833e107a1f9cb5b0dde33246c68a7c87df108400043958b92164451d431d8eba230a174caa911ae1b9c3ee425b8cca150a115c64d17bd02ee0ef80ba84530d9445f421b88ba232a0f7c67f09f904c645f813101da221407488670dce066e0b887ca80570094015826e817b0ba405e41318dce1c6c00b88c10ce6228c37386e111b204c444281570d16201414d88be82af171c2e680970a1d04c645f86e111b2005446186e7002e230445186731c422b440b888d30ed226444dc88050d1617340d4825b0f9608cc4678867022a148a090c6730b9a282c01ec6730b9a27fa01ac0171182388445f4017806a00f446c86e111ae387c01e88d90dc2235c38e8017117e0cb443380e903ea0cac45185c311a62524533403d8e3a005c45f832d10ce03a419588a30b8600f4407880513f604844a4830919421ae408988d6824300f440789fb0d0200d438e8017117e0cb443380e90242230c16f8b79060a31340fc8c4e807b005c45f81f5065a219c19588a30e3a33e42e785cd11a618c420280970d4a144c4654035802e22fc0fa832d10ce0cac451871d006a236401e831d19f100f61a9871d002e22fc196886701d2170c407877313f62de4461836f06da235c2818884806b005c1a9871d117e0cb443380e903ea0cac45185c30d9a1b8446b836f11862de44c888050fb61a4c11580530e7613b40bd40178262066c1ca8867065e170c3f6801702621a040f78229007a00d41f7815703a6086a1f7c39510ce005c09881250437086c29a4395917e0e5400b88cf02621c7437388d70dca23641cb83f906a60dec16d8c8111090e5609b8017119e04c42e187ed03f2042406688bf0b861c7407486e711ae0e54182830905be0d4c46186a104610e563b487710f761ccc04985590281005e09885c30fda1a1c3fe81ef0f32213401e803507e6219c1ca861908460c8c1eb822b002e1b9c1f788d709220ea407944238b861fb434387fd03de1e6401e803507e6219c1ca8619109a197c326822b002e16821f9c4c7158d0e5633785c3072a1734345880f13f6))) (q (q (ReplayFast.packedGroup 6 0x21942e68e1884ff09fc43d83c30bba0e0213fc30710ca173c1ec866700aa292c43686c1000a386413f898287b31b5c02a86e50f5622021eac36f1c3221b21c0c6670e761c9c36b43078656015437288810d9610bc6bd842c850b12342624055825a22041428869060e0dbc43682df06a62d8c00b873b10f6085438d88650b9e29144e287690ede12944d68421097a1d241ba8577147617641d8844108b618ac43a861500aa199c2094375884208bc2934307800a0a164348421050a0c1c160c22f05810c1e15d886304ae2b7c09688810cda21d4210835f0a0a1c6c43285cd06ea1b0c5258d0b06a621b400b8a290d2e0b7c70c82070ed218bc2ee887b0aee0c1c22d86f286eb108414286bf0c5618541a1c749073504b6210862f0d360d0c096861305632f9454a412d868604b43228a94825b1a6c36d869b06862a2c2e386cd076a0f1443b8b170ce20d34111812d000a21a438d835310ea1f644e282b105be044c43680ed06ea218a1a1c5c709da0aec431825710ea0a1429c8877152e21a2096c12d10e90ac643a8881084214b42e3868b025b1dac0968539050b11841af8b1684ff1a7428286d714bd09ce3ec8868847f0e0411f8a7684d30dbc3338a12846b258c47488ff167222ca119c66f15a5088e3338d32828b183414285ee8203177c6b340c78bc2088c13f40658d3a17d4361864d0691014e11e82630b8e09a42e7806500a6031c4bb86e50842149c080814503531b844ba414586be0b042308cb682031b94210850d01aa132443d8ccf0a661ffc3df87090a362ffc47640c78b8e08f411982730ec1014e11e85c7018e1b9c21085270dc208f42e3861d00a608cc3b080c700ca19cc134823500960c2c49c86fb08a2257c44083431006203c08a87bb0e1217f428d83d5180e1e5a063c0c7047a014c11985c70ec20194134810112fa1b9430e842112ba0b04293814509da06a4071889f04cf11bc24841a9958627c428d414592ba051429987ff0f7e1c244a7851a820308f402982330b8e1d842e28101078619ac4af40c7847a014c11985c70ec2019406385c507620f0c080895f038602e4450866311e50406372852c818f19cc43f897d0dca18744ae84a911e21084160895d0862149c286800109da14cc26f88730922280c07683d117dd01962e3823d0466099c03281a90b02259c3a689550562014c5f0873b06a613b41bd88e9112e03b40bd84a509661084293870280cb173c2e3887b12c61474263829f0292040422b80c707b2128c3d6812700ca355405141a9846608f42e781a90dc213d2133c137046608f42e781a904ce171c2948651053e258c47482dd0a6a259c27e873b06f61d341a984ed12aa155425b81528a6b01cc40789fb14fa03a430e89548a5308cc11e85cf035213d437085cf035213d42e382630a5214d42ea858112ce199439d85d105620de42a285438dca118229ac5cf12c61b94297c53f0d7914a62e785c709fa258c4ba85c70292192432b86c289fb2f8427e451d8b9e0f5c4b1451b822a12ac0a1450d8842147210fc21f002d13f62c0896689f70d8464041a98b8e06a44b183d7012e040227ac9690b0225da279c3d9075d132e71480e11979130633c8c0a892b0b7c1ab8c808927088c00b44078f3605fa1ffc3ff080e1362248c49106be146a248c8730576224a231c3c90001107e19884ba86d704a4322864d19110246172838501210c7625c84b711ce07b425b88e7096223a425c816911e61c6435186a511ca0e4452f413186de04c2189ca010da5057e201840902be2a341bd84da861f0dac00b42fd86d60c3a17accf50ad50ba61bc801685c70de44438e17002d0a765728d3084bf03840f5425b86d60de448e42438bf6180c2b742298b9a157210ec35b0d2e3004143816682c30dec0b0421b843a18120b0c25f02c1065660a88a482c30dec00b819504520dec70f89590b92239c10a821b02c22d4400288b10a2230fc6bd880111fa1f3c34e82dd1aee0cfc39589c48437085406887e10dca27ec4af8e17002a244a0b0c37b1c3e25642e488e703ea058434586e51aee33ec040416186f6387c4ac85c911ce0854423880f100a27ec3aa8a551c2e00b448982ab02c20c4a0cac37b16a20014288805b100105861bd86a10b560e6c0ca800482bf1a7451e413386aa2712061c4ef0b5d00d635482f50539005e00b88d70dce005c46b81331186057c45f83650e6e221200bc035119e22fc0b088cd002e1b9410d825b0185086e00b86e50436234c2e784c08437057c1a98e1e802f057c1a988d9002e118c1744017843600d44678161119a12a400b88c1117e19cc34588030486096e27682bb152e2212121c7bb0486086c46c8161119a1a3400b88c1006a233c0af83530d8a191456b88670862078425e8221069a187c46542438436236423083c508421f1210dc15f06a600140b088cd002e230445f8035119e236410d866511a6118c6a288850ce612a4345880313721a3432282dd0f762b5c433880f0eaa110c27d815f105e13b42928511146e232c17e868503221f3c451421b91b2057c1a98a1282c3057c1a9866702621b9450988d88263199c2944035917e00d421c815f06a604c4442835711861b9446c867f030504c601a84a5097e233426388670872058409888d70dca236433f86cb0db50586252813111ae) (ReplayFast.packedGroup 6 0xcc36180050cca23a415d8963112e359407687e913f62b52019c0250066018600f896280670d4c00888e8804b098c01284a5096612b437386e500c201444aa89670d9623a44c28353002200cc4b14061804a12cc252801500c202bc05b88e6815f018437280250dce12cc2528015047a17341318673015e1fa401e85b70aea0f44724895f12ba327c33f8a5b151a19940af8b1316321512057c2dd13f602dc4ae81ef1c3d0186372802509660c2c030895911ce35940408ccd0fc9018637280250dce12b425280150b9a19cc0308109017a01341d183d107a61e5c08e87770ef626443a3803d1aca18fc4bb89750cfe199c36582a913f2077c49080af0166125c47681ef13d5047611e85cd0ce60c644f1852305ce1fa43f288ed0eaa2954108826f005228ea05ec23d0b6e1fa43be87550632148c08e82e51bc223743c688f080c3113c37280250dce12b42528015047a173433980610b6e1fa43be8755023a19fc1888547017a25d433386cb036e0aa411186c317e6077c4908379011902f609b85cd0ce602f447886cb0db2088c6ff40bd86160b745c680bc823b04dc4bb885f11e602f611e8c8300d7083c015c02b032101862278137047a0f441e9849f0f3a19fc39689771aca1fa447989fb0efa0b7456a80bd0239009637283d5100626e42e689bb130e08f409d806b04da0b0c3398741004a01841a989e30366012440789fb0b3a0d7452281d280d700940308353040e08d2030c02506a601ac1ea8803137626e42e68987047a278c0d98049027619cc0cc81f9189e01820ccc26d0e820b0c04a4061802e1b9c0128353002a0ae41cd81d71072142c148891c804b01ac1ea8803137600f42be857f0c7a18fc2ba823d0b9a26e44f180490ce60e9c40289a3101e27ec09d80251352276c18080bd0056005c0fc86fd0dce393472485dd12ba16942cf8198804b08d437383d5100626ec6b28d8f11e201ac1ea8803137600f431e8575137217344c3823d13c6012433985b7100a268c09d801506de23741d481370d8213b401281f90b520ec423283c311cd009611e85cd0ce609bc3a085730f2a1c4403083d31c9200940148a3111cd08d637381d387aa200c4dd8d651b1e01ac23c88f080d70f5440189bb1aca01ac054c6e712e901ae05483d5100626ec6b288ed13721734339823d0b6e0f4401e863f13c6042440789fb002a07bc035839b0d3620e40e98b3d085e0ef43228da683df0d4c1bc89db002d01ae34d867f1b32131c4d582a90c26283c24f843d00d632dc32583eb0782365a054c3d5100626ec6b286e512ed00562e68673002a02a47068015046a02a425c813b047a17343398803101e26e44dd870919aa278c1d3803d0b6e261c02481ee846b08f42e68673022a12c411a8ac513c5025604a8764827b0ccc1ce40a9803e02a209dc5cd0ce62972064c39110e502a600a823d0b9a19cc064833d01521d3c4018cf907aa12c41ec8d650fd21df4209892511ce04f4291813b1905104e2e686730152200c0648015067a33e41ea84b107b21da43a7841303da259a209cd650fd21df42e6823d096219cc2118935027a104c178889f063a038464144138842129406a84c3091a1d24220841308ed11065cf88508847095c33384230827034c56a831c87b325d40f6895881530054064833d137635944ba823d137200f4131830b015219d4209891887ab1734339868a867b17343398e0d097208f42e686731006203c4dc89bb0e121d5466a898713c60e9c01e85b7009204540f7c1110afe07bc16183d30f2e1e74377856d0056073211ac9bb100619cc71a40c9802a032437086e701520c74090413d8bb6335402683d30f2e0b9c377831903fe04f413740a9847a1734339863f0aee25dc0548803137226ec18c85b7021204541e889630e3219fc1da8cea83df1e145e640c9802a098c185833314c2004416e823d0b9a098c339830b0dc21b9c4bb80a91006203c4dc89bb13f60c642db8da11352042408a83d112b204ec0f7823481531a2c258876d12c5005643483d5002a21ec0548010802b0f6400a83d5015221fc43485cd04c619cc3708881067a1da440189a90d162b7c252876d01910cf61ea887f0dc222041ec8015015221a416e823d0b9a19cc4dc89bb063200f42db85750c7a11044e2833d03f2011443a44418eda121443b401587aa21fc18582630666218c3708881002a07741cf837708d502a643f88690616098c19980a906c621b4216ccd7002d0f661ea8d3c81e302f407843d5847a1734131867300aa0f543bd89b90e8e200c6b285b70d1621ec1e884a51aee17746e443d590d20f5440789fb100626ec6b2887b07b221b4185826308270ccc37143d985ba28845228385002e296c44043d58ce608f416e8319021201542e6868b0dca12944c18d770d96220433f844f1bea199c36c8d0b1496184c00b886d0dae21441aa8474867302f45eb4307848e09ca13fc3791b0a2d8a139c05504fe35dc19c887b060e21942e7827307aa0e0643285cf10ea01546bb8e11070222043d5868b10d200140898d7916210e063728054867321a413f88750cca0ea4361837b10c603b4525886d05be0d4c02a8d7706720ec45e98a40867317744348665149621b416f83a90d860dec431835300aa171461585a50cbe07e419c887707020cac6bd85f88703)) (q (ReplayFast.packedGroup 6 0xa9c2a242af9a16005a0c1c2a703050aa617e80168547324400b42958a12005a146c28d002d0a4e6d2801685230dcc00b428f86fa005a12ac3cb002d09262698016848b319400b4235854e2522113c811002d088e5b1801684232d3400b420995fa005a0fdc7a1002d07de1538afe83bf2d1c00b41d39456005a0dfc2a7066d01f603e801680f701ec00b41b78526005a0dac28f002d0236153808c8107020c00b4199852a005a0afc9c1002d056615e8016810b021400b4151854e0a8a0a5c2b9002d052615f801682770a9c1bf4127844e005a091c377002d017e02f8b7e800f19cc11e85cd19f2200c4dc880f0eaa26ec3dd8015096e001c1378741173201741228ce106320b9c0914007847a335410481fb0dde1e5c0038ccb02a216d408a83d2800f07ec11e8cd504121bbc1658123063204442b482d7000d048e16587890f2e18fc17285b507a61ffc36881b5071d04860718a36820b07d45728089932633e201dc477097a00ec20d80b3011103d61d48d2481770a4400b409f85920b2c53b406b85ba07d440189b9140e203c3aa89fb047a01ac56a409d895a12e4259886b11fe23f4227809d020a2fca04eccaf013a229c25688ff097221ac37289090d96128204ec09d096623f425688ff089e12e443584a50b9a027c37389070cce02ec4818577041e03d43d48c3681eb12b447f84b311fa027c3738907197e1a7437289090cfe34a415440bb80420aba04fc4b311fa12b447f844f097221ac2528121013e1fac09180f502b2290c1c98caf0cce27ac23d409f895a23fc09d8121013e0f7c1ee84b311fa12b447f84b910d6049c20186e70dca241c48486cb0bfe0aa40db808d0175049e25988fd029232fc657409f813a173425988fd095a23fc25c886b094a27e409383b10786240c2bb820f0b361f8437386e513f6241c484809f0a8e162c4284127894a0fac25688ff097221ac25284b311fa283c09389f902922c6420b84cf0f6a10f41544149896623f425688ff094a04145fb4121895a23fc090813b8cfe3232090c3e707c212cc47e84ad11fe113c25c886b094a283c0a5847b020b199c657409d896623f425688ff089e12e443584a507ae0a7c2718041024e04843f584f3013a052c5678255029204141f3843f090611da090c22f0de1027625c886b095a23fc14f804109e608bc04e409f889e06dc6a688890c2e23d204ec4a5097221ac25688ff096623f422784e3024e0a7c1eb83f1013a027c168843d0145047618e8868817b04dc172880313720c6408480bd11ce078444380f184ca0bc407c84bd08ee0f8c0ac40bd85ca0c2c40189b9171a203c4fd8ad1031a08340fe80f0816f0b5c3fb403d8dba0ed401283770e6100964318115112d005601e8015004a02dc6b287e90efa02f447986e11ac623c446e81e106de0e6a05ec03d002a0094019843b03c202f205bc03d016d02f61da84c50002105c33f87190d1237ba01ec03d05ba005409b85cd0ce60c2c6b287e90efa2e34015403d823a02f409d812100660054012843b0ce61dec3a38779104200f431b83850da614cc0f083ee8243005401281e1006610ec1f780250dc219cc2e6823d02761dec3a385b7009a00f431b8779104200540f085330da60e2c1c6812082771b8400a802503c20b7411e867306162e3418c8a211ac606cc1c58121873600cc240823d0b9a19cc1a9825b002e081c59087690ede26ec38285b704da09bc05582f4823b005401281e105ba00cc21d823d0ce619fc1da84c50002105c08e83190212092208ec3b50cfe17343bd87470b6e0f44633849b1632192c32c85390df102f605e897680c30b7409d81fd060100ce030802500661634057ca230a5900ce00a802503c20474030803311da10c4210850d0002137c37088f3015e0e440fb88e4823b23a4030c0330d5a01440128015023a212c090801703c21e84630801100c104ee16e83011352083419c412185ba08f42e6867306c61d4c4ed82d505ae1da44dc89bb0a4625142db86e10366167467a8572823b0b7411e85cd0ce6047400b836302761e8a08ec11d004a005421884211aa6057c4dc89bb1aca009400a83f702421e844bb8d631231057e012801506161f5c40186e108a2048400886b716b10486210850d08ba0e440fb8cb6823b173400a8137024212a4423802b023904860908577023904ee4ed8769137226ec29184850b6d0086334865d17e6008208ec0bd12b2009400a80ef82e21432019c051004a005409b85cd0ce600cc42d896711e210c4210802b12ea354c077895c805708f46b2820f0fd227ec3be875500562b52077c4a908861a2c4028431084214342ee89a309da26da019c033023a0094210801508621b3407781e10a1a000412b835f057611842a98955112e1f540df80ed0d3a04c448a8d6306ae0c52077c0250842005421886cd0b9a19cc0f0850d000213b412b82bb08c214cc2a980ef037e2a5c3c0869d0262244c6b183850d2e0c4a098c36f153d04760198025047a02dc2bb8d6502421fa43be867511d22374254813111cd02de05e88ec806700cc01286cb07fa02bc05b80bd804a007a05bc02507fa00542e6895911da19cc254868b101e27ec05b80050f960d4c6b0889a816f13b415d8a97113502be18585771aca04843f284a914aa239c0408b588067009436583fd12aa) (ReplayFast.packedGroup 6 0xb7c40789fb060a117c06e85611ad2385c3bf888d10521a5c2ec802f004622bc2bc828b0dee2e3c5ea40619116284c45080610126222444380d785ca0e14005888d10520d540b58803101e26e43bf89fb0cea024414389db1ba21a5414184dd03cd024e030888b00ca221a030c22301ea0b246cf86c28017002c44340258126225a005c00b113e05ac40789fb01ae222c01283630dce1b84450806113ba2224590841f1105018622c816b101e27ec431854f137e0bf410387231105009606b888b02d6203c384800b113e0c3c03086e70dc22c244508c3f10c61a9c38c81fb111212dc07481c5004a0502030c00b113e1b8406b888b11060c3c0b588031372002c44f88291142018408c8889002a156c4a2860b013e06cc2ce80a702d6203c3848863007a12dc07481cc82331a9c1188681023207cc066812f06e1018606b888b11421a9c0b5880f13f6002c44f869500c204dc6d086e711121a0438c80cc80c32284441888b02d6203c4fd88031372223441488630232222416e80610602322c3c541198d4e1d1419682cd03e101863378015047a156c4a2809f00c204641c740d782d6203c4fd800b113e05c422c850b05be153c373850c80cb0d5416f845902d6203c4fd854f14520cbc441400b910e0194445800b002e0d5416f866508b205ac40789fb0a9e0c0451481f911060cc42ef84f70b4609e2032c00b0cca292a005c66f1136172406b8335110e0194321815510c60bf42b08205042a002a032c88701ae0dbc44d85c908b2220c409816b100a0014276806506be12cc65080e910c601ac67d888880cb0dbc525864d000a202426d88930842019431540d791361724337888b0266220c0d8886301ae0cac44382df0ac2085412240d79116226c0b5880f13f6035c111816d9c2e221a06bc4ed026622240b588051346203c4fd889b0362218c44180d70d36221c0748da115860d4c44b86ff10c1035e44d81330362218c25b888902d620144d184ed01ae222c3378803137224fc40789fb0efe0b942bb85c9111a20a445086970cea1bcc1208445110e1a5c17286230ac2368470b816d03f20d4c1a08281029506c6441888b0662221c0b5880f13f6385c12241338266129425984b70952218c44b86f50842222439a80148267222c44d85c90cde06c4450868d0266222411e801505ca05ac305880313720c646cc8897022a01ac4434133911604cc3d5831f044609fc26f88928363098c445889b0b9219bc22c8229111206c409982e902de221c1c082df0ac104ce44d81b1110e0b7c09940098aee201452a8d5b1346200c4dd880b173a22bc3e382eb046e07fc2228ab708222d7c004860907f61fc2005c88b02aa2224321886302d6203c38489fb096e1ab4446882903f6071444380e91b4208640a08369021a002a0d8c20f110d05be1968244823f07f42b440a786a61c7c1cd4073809a2d94429400d801a029c62a400d814e25f400f89770e3622f42e78073101e20144fd8a5511e60ad4107852b0612063430080e1123e003445040d9843e2e02053c0d912be19ac45e80a7017222840e5871a81b3029c05c88a10396071412b80d4814f23cc0538353056a25f436586c30cce257c33588bd0e36029c1a982b512fa02e4450836104460d5c48f86cb0d860aa4333895f0cd622f408f80d909b5047e201868f166e361c31740d9814e0ad44be80b911420d5c48f86cb06a60d84361864d1012088a053c0d918aa02e445080e1038e22f406c83151272217c14d87690ee209d44dc87330e52271c4af87d108fe378c5b48a4109f22cc46e381b10052063c05380630ace1c3c38686b30dde1c940b7823f023d0a6e0708ae51352247c0aa890884eb1b2c0fa877113221ccc402868b04ea25dc5458c59086d09d605c88a108e2038409b85c900b224241b384af12d1071e06c86e70cf9036618a80d912be03a438d88bd0cd625f4039880f100a27ec14d89bf16f22284103800d123d036622c831503ea24e442f8421038e25dc13a80d9090214fc2e485770d16200c4078805137627ec52a8639005a081410c86ef0f2e0f4c2d8860b0c5909d60fa885f0b8e178c34588bd101e2014107813f93f6295401640d981b210240e38977033e108418a81f5027e203c189870913f625a418a8ddd12120c240a381f9041e015c45e83f1080209ea09fc1c712ee108434585c906ea1e7a06cc19f066e036409f827505650cde0e38977033e108418a81f500a20fa41d88395041e0ce20e3c19f084219a42ee83c31aa60fe40e38727056601442c94315897212c425b896912be0c542ee81c6862b12e425b895f03da25f418a84b9096e257c3ee88a1066e264440286eb06731c6c45e433792ee26a4184829d03d62424107842d065622f218ac4b9096e257c189c0e10fba22820e3c669038d0c4605c897c85fb0b7456e8b2f19810bd6074855685cf239c47e82dd0102023a015c5cb00550336177834b019a07ca13ec40704f90b562ef8db8851f11640b0828e807f11cc01f8bfa854f19941af8a9481b7111c06d846681cf0edc0738ab681eb1a74157403b854e00ea00bc0f5002d00f601e801684ff09fc00b41018202005a063c0c7002d0586153816085970a9c2a0425b84b6005a164cd85002d0036006801685870a9c62642bf9056005a007c00f002d0af636480168573)))) (q (q (q (ReplayFast.packedGroup 6 0x141b7837b00161ba441180e319f2200c4078805137627ec4d18a55074e0a746c788dd1a96135412141b182d61ab43e284ed092204840ae41a388421b7c0d180a30e92118a0d1c76d084205ac356809b03c60884317845309da0d7c248815d0b8e060a0cdc5c9031b19bc6094183952e23920b5c61302d61b720b6c2e7116105ae309862b0d360f6c158415d88c20d7c3ea41558302099a099c6e10019048e0fa8b528237113c25f8c78823311743d3410d8c7a163c23440f9932607aa078c1f51c39035e07681ea817b002c1b68744817312f463d8000814b03e400540619ac200e6091800a801b02f401c80f101ae25f40308977001a100c20482e9000a02940f0839a814b02e426d40618072035c00b897c801b03c44af88f3014a002c076803901ae25f403088bd001a388425284b3095225a417481e1021a14c4159410d88c20a12052c0d7062100e647980d712fa00e41b080b9001500e60528039021a25da052c0d712fa018445e80b9014a002a01cc0f112be23cc03088bd040e003416e803913890436078895f11e6018445e8207001a0b741808683167212a44b481e1174e03c44af88f300c222f42e7876f135a1c143b889c70ed226e410380d712fa04dc006885f09da345c230835f034e0acc0c885d681e3035c4be8061117a04dc00688f310be11640788977041e173c08680c11672041c3b4876f0d9626e438289ad023212b44b48c45086e175c165823d147600a466d411981ae25f436583fc821b035c4be866701e70ba43e140f18042392206bc061117a0034479830b08a20ad440789fb020e1b1c4bb40618e3601844bb85df0662189c19282d10c0d018606b895f09661b9c4be800d11e607d405c800b01da13e4321891f092a0d5c4b48d610ee61dc434589c70b92018452040d78dce25f406b82e906621634373897d01e2171c2e48759086e01bc28381be81e323cc00686e712fa0a3c00583310cce163447084ad12d2037603785e3089e2fcc0df40d78d962612060c361014f0584005403b85e2002a006c00d117a242419780bc801b242401d800d0d6900ee01d86e7001a25f40b788808077029c005803b0dce0c4201dc03b017b0034440403b814e002c0ee832d017a257c07c82f101e209940ec822b00762ad4092855309d2068a05ec0a7017a0cb4005837b0ff102f6053800b12fa066c47940a7801a220435788f3001a220467d832d06c2081c373897d014a0dbc48f82df138a12cc256895f12d2199c0ae40a591e617342e781c312ee171430e83b10cc6257a034c4b301da13ba032c19f06ea033a01ec1dd0015009608788dc8047043c10786168017009445080230dc2002a017c74903f5008e011888b004a22841b787b28047008c44d816b101e27ec017889f05c6002e44f800b112a199c361889f0016225434e8b73000900be0178025804a019400588950d4e00f2032c88b0dce227c34d800b112a199c011889b02d6203c4fd816d055d00f63c6889f0dce0092019c44f097e1272012c0250e36220a012c00b112a009444580330d4a1a8c3e68892804b098c012888902d6203c4fd834f072e0e6c0f083328067019444f8025111219cc0b588031372002c44682e500d21c642028033047a182c05e803d063101a6032889f0046226c0b5880514aa2edc2024065804a008c44d816b101e27ec00588950cce1a6c15e82690e26082c1a98d2f110d009600588950f56019444f8b73004901963d58065078a224c1a6868100d21b54217406980ca002c44a87ab078a1cfc44940658d02008c0b5880f13f62cf436d84eb0d4e0cac445888710260632011c0230d8e227a011c00b112a19a40b5880f13f61ab41d480170e76292c3618b73110e0d4c4458a4505be220c011830080830e442644025801622543338a94804707e416a400b80160094441825d0046046c450402380461eca012c887004a173c020889a804b0094020c023113e002c28c802f8dc22282012c16b100a268c40789fb04c6008c44f889b1026009443180a70602008c44f82dd13ba2222012c4b701d226fc65d86bb155d008e00580230d4205ac0128889048e0bbc443836f032e33ec57a886301e612dc074881302250096443800b00d20194017889700460dbc57a802502d6203c4fd86a115aa03a443183d70082131c24d8a190261024e30185ae805f002c01186a1005e1014450406986360a7c450802f112d019644d8065004a098c185800b114200bc2e9889680cb226c011829300160c6c012816b101e27ec011888716420d4c0c140259106008c321802480c30ec431d40258046221c16e836f02d6203c38489fb066a1ab422c888d1052218c2a784b701d20c140fc8c4f0736226c0e2821502820da408682a08047221c030889b0cca0ea444582df03ea008c1a9800b08b2223441482e902d60194407888913f6035c59083010a9e0c0c34a8dd11142220c10080d3063618442788261136200943ad810905f201a406040618046222c174878f02d5008e4458061110e199444d800b02d6203c4fd8e170046220c1118759059206bc44985431141008e0fa82df02d6083c2e7880f13f615844318e170126008c0b78888804b002c308816b10061eec4dc8829062e15cc36d80a50a66121c012409380161704450402382d6200c4dc81f514ca083c4028a550b9e) (ReplayFast.packedGroup 6 0x83c0c840cb867e002200cc0cb0031063e6d58588831b07d40df415b8cf6056a096c4b7025902de16280b68317190c24c40278956009a025c4f9009505162be814482631a8409841838cce19820b5c40304fd045e33d811682d310c437a41678bba373a0b2c2e90dfd058634387fc82bb0ba469d415b896204541864157878a00320aac18b031e01dc0b3404b81c6072c0c740498092012c291883682a30ed4006413381c20ada029c6e700a6246416e81330d4e1c644b1851700c31cdc005405386b21b9c0b8813308b2014c407815113f601844d483f717fd014e0fa850d0eda21ec4b1805319f10546185826307360e5c1fb833280c303544ac815102ae01820a8c4a5095213141da896280c30d4c16e86730d162714407820713f60182059c6e5016504fe2b5857113620a241768716826b323c00541258356002a029c2dd00a603a408a84ab16c209ac50b40e78872123400040c587c618a205cc00902d102ce00481a8815f144400540a782aa002a04cc80f027e2012023c4c3069a38b4400401b81760d0a008c135094609640a882d2801300442308421001212343a84009802211840f680c5001a026402a801b0016026c33682230e761ab4050871b000a0dbc2df80310d16203c4fd8709053a011c46f88ed11ce229446e820b0d2e0022050c4b70e29026e07180e111cd022604489be81330044230850c812723b408e81948013172425b8cf9031a200c40285fb1346021c00440118022171c29640318b92173445b4011802200c438d80c5001a0154009809905d20dbc1a9866d0036002c34e83fd0bca1ab404d88a511ce237c419831d11ba33e434b8803100a268c04380af0416002667c880514aa268c2bb8c1501ce00245cd809281371084062800d00aa19b43568adf011a081c15b81bf0ed21dbc4c88847124a244c3bf89bb0e0a201434b82df00be1a2c258801f0c560f643058577011e1624301838902c902360e188b08063004400981e10022006c04c82e90806026c21d8421079a0004315861501462484018808c8137004404d832d065e078400d869d07fa0314210843101720284092889d02b6310c2f481a481370314006869d07fa006c005809906a60dbc174809b0cda029c0d180ed15ba0c0c4c888050d1612a438d88b2814f1a741fe871b1161026e04d80a711ce244c590892d1ac5029e00a80a711ba23a42548228814f03b415b87690d9e073a04dc26311b623f447f8add167612a44e24099800a00741cd409191b62a5c47f401d8e92109c5cf401b85762a42009c42105810046062800d0cda05740088013003a006c39d800506de0dec1c988e511da221c46f883311ba10341a685650362082c34b84c90c56129402a85330c161a2c401880f100a20743aa89a314aa1b4c02f8ba1070e0e242b88087033e239a043c0e309a90076111801b86be2392009c15d04c60314006866d014e088c00b82bd05d20aec1af8183012232dc00e80130036083c11683cf075606fc0a48055010e02cc21d809b013236a2053c6ad014e0d4c1b084910009029e0ae8207018a003433680a702c206fc0b58054837f12dc67c80e9022505860b080910e7600141b7839882d7004419680c5001a19b40b5868b138a044c07682fc82d711640f086ad094a06bc15d835f0306006c4888421180604c41e6817c814f0574103826305be271425280a700aa07840df81af06be0074009801b057232dc1d78c9e814f0b7c0ae8207018a0034336856102d6029a0dfc58d00220574062800d03c20cb40d7835f04ae060c47d83851b5e1af20d7c4a5019d05ae0088105012200141c980ce8123095c3c0401182ba0314006866d0d5a06bc206835f069a14c45a88af30e76088c0b5835306de002c0d88055012208d414e87690ede26444dd881d0e0a201402f868b19f21294258856509860f643a48533021e18ac34b860b09460b4400886d30aee0c8441b83890b11024602a836f06a605ac11188dd023a02420b2c33b18020a0c0b24091818a0034336868b101e1c240df8091064218ac16884ea837f27d406f41b186be14320d7c15d003a004c00d81af0e76088c0028cb706a60dbc105891111ca0b7c4e2850d0ee906be25d82570f021ab424884ed0036004c00e815d018a003433680550eea038c345880f100a27ec4d184670c8223940f7839682bb05740d1c71b1149024641988df0cda236c345838505ca200c3bf8091051208720b5c64d0cb61b020aec1b106be1cec5a8800b0a620dbc1a982230e3622a459382df0a020d7c2b281e100aa04140f688b0825b038c1b087a4818b108409681e10d360ff40b586ad08a6068c276835f09221e0400e8013003623943d783ad075e0eac07680c502ba12a456181af13461e9c402868b0b9a18820d7c8e50036004c00e832f161238140d788fb05d232dc70088e083471434096c69b07fa04b40d18421037e00141b7837b001618bc38d85c7116222940e1c105115106fe21086df0e92114c0d1816b06be06c638d87a683071ab4276846109221e040c1815c834704b4131869b07fa05ac210876d0b0e1d5c36f874908a6068c400878111ce2554153853116a2088c25885cd0d160304593836f101e27ec2a841a388421b7c3a484530b0e1db43ab812d0d9a1ab40d184a5003e18ac317860b0b8e06c41388223152a)) (q (ReplayFast.packedGroup 6 0x23741728691050607ac299815111d2110c2548a370d1603ac40188050f761bcc5ce8577091102ae0b880ce812b02ac04a4211812e08aa0ccc1f501d21cbc17a419783462ca20c7c5eb0c1d04960df83db0c55044e25b820f022603c2067c431019d015602a887e81970654140407b832a0792029c07b00a502ce1178626807f00fc286405381661c6c47680cb12ea014c45b8125031e068c357887b0f8225640cf8421032e18ac0ab81c3037e1d2465b81778722033a092c8b7120602a6141812680a702cc03d8053015200f458240a9807a00ec02980a911da2c9c45b80cb12ea0d8c4ac818f01121abc43d4053920601ec01e8053007700ec06a405391da032c4ba895900a61c6c45b40a981ea01ee06580a8801701f4092800b02ee05d426c821100f606641ff40f5807200f41cd40dd81d20372044c1f5011103760138bae819723b40fa82850d3a032c33383fd149603d448c80dd116e29144c88805047e1a2c25686e512c606fc125c1a503d908fe018825c81bb23b4065866714960a1434e86c303fe0ff40fa80dd10f60a743728991037e201431385c71c19037647680cb0cce292c48c82df050a1a7422c80f501820ff4198825d052608fc06e8962847f23b425689c5044307e412540cb8012256406582890c8a0a1434e88ed04ba0a4c11f80ed03fe33ec4818247116e005430582208527171c018832f04c30cc41e38514847f2564259823f01960a14204840311da07d434581130ee607e41a9800519f60874481828b048e0982065c959050a1a74204840311da07d443d8bff096e002411f829f05362c9c1498cf90ee60d5448c8d7b01950a4e004829305090a6e00488ed05360a1214fc00912b221ec47682850812100c1748223043a0a2c0fc829b831a0a4e37285c7051f06fc313428b829206760ce839a85130a1434e840908061b0c36081ff043a0022142c28912b2199c1428cb70a3e1b0405986ca85130a1465b81ef11da07d400484f909661c04144887b020a04b40c68919061e088c0fc841d02910a2647680ed03ea1a2c089877306ae062c48c4285846a1a7c14280050d86137c322800c850b0ba400480af18d22564476828512060b7434f84fb12c60694143c1d900190a16004869f015e23b411a826718d2076422a84df12b2258c116800501da13e422184a712320d4c6f442838c16005404b4271832a07ac0f681a508a907c60f88085024905ce1a58173014509a633984b1022a1a2c4de83188493076c0514197801a14f4134418f84c6171c018815d8842025c3164127884218aa073c0b717b503260df8280800721b40018868817b1174064407b80f6105c7238148801f049c00740a7865e0cac43f8ae50fa2340c48e408382ba020c12487f305ee05d41a5405f85be0b7448e8197120d00de0cf865918060e4417f401d80260074004842101ce05a439a81b8803b002443f8421006e029c4ae843907221174439801d000223c4004805f007600dc4ae405f801221fc00985771176082c2e783db017a19b41388409080613b43588361026603843b487710ede26444dd87290e0a201402f868b0962035c0738687089e18ac30585f30bea08cc0c783d1175a127c48e812f05de0d42073c009006e25741c8845d10e600ec2108013014e21fc4788361017a1abc06bc8bb120e06e43678dae817b06fc31540a7802600244b388bb006e257401d85c90cde12c4345880f13f604cc47840378012004c2e4866f09da00dc252843108721a2c43f8967100a110c4d18cb911e100de0048459014e100c20486b10842004c2c680d7006e0f4438d80bc81af10842f180d707a202f605e8769137618ac305823281af00242f188bb041610842e4866f017a1dbc4c88705135a2014225868b19f2015c254887f04de259c11e8169120d02f631580091176182c2f985f5037223c452280bd123900de5018036814f029c210801300121c6c06b84b7095221fc4b381e101ce05a443981b90c162cda06bc5c90cde1a2c40789fb01ae23c2009c0090b1a13b4009895d0456102c053852f0e36259c45d85cf152e23c2009c00907221174009887282db05b44ac4281834607b213ac41504ea1d2213fc1b103d906e645d8015120d00fe218806f037200fc2f34275838607aa135c00911e109a60d581a9196d099e0d1800c84c32c9c53e80c1132212cc4cc425d846a06c436581c1812e07b20dec1c1037900de1f4803707e10966259874a84af199c002851f16f61b0a057c1ff015e0012123c33103ae0e7a0f7c1ff03de001211fc4ed09f207fc00242358dca0022116c2ef06de0d2a115c22f0a1d08a62818a9684431b940f641e5838607b20c0c18103c908760c084da83430604272413b830204ea0bec18102f9002e0d0800a83a30744005407d80fa002a0cec19d0015020e041800a81fb03f400541db83b6002a0ebc1d7001508061b6800a83ff0dec00540f781ee002a03fc07f00150216042800a83e3148400541ef8a4a002a0bbc177001505ce0b9800a8327064c005417582ea002a006c6db001907b636c800c83d71b7400641e7879200320f1c42b001907762a5800c83b3151c00641cf8a9a00320e3c43f0019070e30d800c837f184c0064097812e00320d8c31b001906ae352800c83531a8c00641a58cfe00320d1c68100190656353800c8323) (ReplayFast.packedGroup 6 0x53a04bc053000200ac46d8a1d00e708f400a82831066082c33785c90d9601cc2fd81ed03d619140d286c111d20ef425681ad01cd01ce2e485770b32066c3eb84a5096612b447388e904ae0694227836f09820b94012402b80a6082c33785c900020d84018802b013a20dc04b402b80a6041c0158769137601ca027c0ab019e013c047c1a3011d013e452836100a6172400088a7009e238445d84b3095a1b2c0b688b309c2060c0d280ad0f4d023e67d814f038601ec14086cb027500ae10a82dd020e00ac6d787690ede023c4dc87050bf6156c50281b3016d033e05581d71392000402980cf143a17242bb821505fa03bc25284b3095a027402788bb12ba259c11e81a5089e13043a787690fae281408382ab16dd03be10a866f0b92066c34589c50c02203c15588bb19e2241a067c1ff0735032e0ff8cc10d96000402980cb096603044c2816c819707fc365866f0b921a2c03581ef015e1b0c3d380b38c8a02b60df81ec815701bc198832f0bc609f4054c1c30c4d02860eb839c8067042401940638e1e1f24031853b015a157a04bc0990d1502560e7800c8123077410e407f8b920632024c3b7043228ea023c0e9022501060d18272806312cc07684f9194603ea00dc6e7000300240004011864231741934003838e09fa000c71b00a6000400880030036099c0f581ab035221cc00e81c3069a1ec200dc8bb0062241a001c0110006000445d80530b9e05444b384b10ce21a2c40789fb00362e1448e401b8002014c0088003117624d4299815112ce007400d8907034619c42e784b10d16203c4fd815703ce082c0ca80cb00f607040df88f101460e54439813300fe0ec45e5401b8b9e19c4258868b100a295440187bb022a056c247848b047a18f42248b6f048635c2008c003000222ec02985cf003623c40fa820f0022099c3238195035606a448e887305be15844ae839100821a2c4e2880f06a60d5c4fd803d0a6e07c2020c4a5008d0046000801b11e207d400188bb00a6173c0a8896701ea12c4345880f13f62b9414e825b032a004200dc003000222ec02985cf120e006c018c28303d5006e4838673117624d409b853302a2259c25881150d16200c40789b90f761c2408b80f5027a006c65281c5123a037c2dc40018006014c00086010062229410a8363084201040f581c3012e1d24390819a8083054445980410962093a020c5c70b920572018c05300021804020800100a618040188c15042100c600181370002014c0188151009212c448a8211176e1f844fd8a45023901260d180530b9e18040ca807b0382024c3a48c1506c620ec27681ae8063014c3008031008307ac0e18749012e305425283ee8063014c30081510f6e00c402088ff09623054021c0970165010630082830156082c30084b1096e2454425822b05ca0d743488577176e08f455d86ed0fae0b5c4dc80431442335426b844d0ae500c602981510c02065401888ff096230540d881c0806306540298601026e0a0c0f681b1009e024a000c003026e000402481eb01ea070c04b81bf0e9200bc018813d04ce22940d5808d0f4e0d34020404980a6054445980f5009207ec01288a505be145c458819f019d000600180950122099c0d481ab03d6014c2e780f501420c7447281c3012e0d343a4866f0992000434584ed07222014473809b0872268c56188e8814306a40d581950c8e173c10783650f82043c16f89c5094a011c2108275000102560298003009203d40a88e3102ae173c1cd830f012a1a2c407880513f6268c01188e91882239c09381bf0e72239204ac15702a2129425880a101aa05dc09287d4812304dc04881eb03861d2409e4091826e04f4024c749084a070c315401b832a0c3c216801b0f0500460ef83428007012404a80030092014c048886b10d221940d1820b0b9e18041b18b2b049e13b40d781d50e92070c03d828103d621b40d4815105be023c00840918092078404889c9114d024600181e1009202444e488da8123014c10585cf0c020d8c59584ed0a19000e02480910006025602a86af120d024645386af10c9000e024809110d6000c3a481c3021607aa001c05310d2083c07a83650b9e07ec00184a5012a07ac0778267098a06fc43a81ab07222c5a04ac4a502a2055c3b5842110ea12f40bb8125162d024602980a901221abc46d409183c2173c107809104ca02540f584c5139206fc2fb409584ca07840ab839d065a05dc04a88fa8123078404880ef0d5e23f2077c36503ea03b40b88309139e1312048c1e102a20e7419688fd0a060242054c039072e0cb46604049809202a402a80bd80a6007428640a98092014c05488a5009e0842055cc150165012602980ab117601540f088f101de04644ae82650736083c2e7867306a6096c08387690ede26e43828a65017a078c11e8048817b08a405e84c48453055c0bb887283c706c40d481e303d904660768e21094a12a44b381a502a20004006834d035606a443940ef83c203ae01c839a815702ac054886503c209940bb80cf03d613140df8118819f05dc0ab87a7012b049406a40498616012453b826d04de0e0c04a40ab815622c445280ef10c902ae07a80530b9e02ac0f0874910ea21a40e1822903d6054443b40ab86160e6c1ce8353061e0ccc05582e7050602ca055c5cf0ce6140c05588df1066))) (q (q (ReplayFast.packedGroup 6 0x10c478887f03ea39040248907097200e422c839711e2083c43f819b03ea0e542088577101e27ec3af87550e12200c4dd85cf10b6026403a805d01ca0bec1dc83a10f2608dc3c38bdb0b6615ec162818e80bb0c140a182e100ba0e8203ac8f110fe1d7c107826310b6042403a8623060a0e8409c8dc080eb068c47882db05be0ca448e82cd032a1e0a024c263061600a61998092804b00440018015117600e41cd81db03a2028c0e182c6802b199c00880f2800700040298003002a23c44ae802510fe00a400084b503ea014c45d8049120e068c039880f029a3832039c9fb0e12029a024c93510b60124034c5c90085012625a84f905ba27bc06e81cb01da07d43458561101e2014406820513f61c244d187d307e6051c71c806900c5009647880250053173c1078030804b23c445d8331008622ec25984f901da07d42e4868b100a088465040158006000402980251aee00a42e7801511ce21d44238adf01f6083c0e58047901e20144fd870914aa1d7c65d830501be18fc1708e22802b014c00180250052173c131800100220ba436580150346010413380471bce23a40ec81cf0086088c04b839b043a028c05a816b0866106424b8290802b00a412e80011aee014c03f801511b500a60008d7700220ba436580530052239c458887503ea2b7c61f88fd04ba088c2e486c30d16193440789fb14fa0a740fc83490292202420e82268053000400882e900a600a40208c3f114a0974365826705d230fc0d185c91bce0234459822d052204bc0ec81cf02f900a6000801100a6097409184f91aee1b2c2bb85c90d16200c4078805101a26ec38489a30fa636ac5c880db009221a446d809b039604840a38e3907ea13bc474802900c6069437781ed048227b2024c4f91aee048c2e4868b100a268c06d8b910aee200c4dd8dab14aa1b2c56f8d451942012410286ef0f2e0f4c0b282330c1607b2012c011000605bc039802511b6097400ac0110d960054305816503d90096039801100ea05bc12e800100a6173c107803111fa0054305801100a605b40b28357005a0092039c01100ea05bc0008053114a22c4039825c80eb0cc4122407389f212cc07685c902461a2c402877319420d5c0c58024809b03b42e58ad519061da43b8876f009a26e44e38705135a069c0c8400380220004029800312ba12cc47881f5126a216c039887f00ea173c10787df011215841db82df1156360203ac95d096600e445d83970656010c478890705ba257443f80e903ea00e42e4868b0ac2203c0fc870900ea06ac1cd81c503a2076c0a080a3022a070c125896680eb00e40a4814b00fa0214439839b036e07440514073896604dc03988bb00ea173c07d890700d6010a03ac03919f501ce01c82468007004402986cb00e6098c043808101260ccc13381e3000601d418380ad008e07bc4004075807201d2056c1ef11c9024e01c8396810300040438d7700a601cc365809311ce083c0cd81ef015e200406480808127014c131801100fe1b2c01c81ef015e0e5c19980c911c901fe2e7804701f60104035886a80e70974043801100a601cc45288b110ca01fc0fc80390516088a039c0390446059404b80ad00e606740af4073807201cc1cb408783ae00440754075873607741244073851606fc64a404f83a20922016c19503d90046021804f0002014c0088a1d0cde1724373887f1c1a203c4fd8e17123a097c015c195040202b41cd86551082076c1a4827102e60a640fb40118cde014c2e4804f0aee0004365801104c600ac41988df023a21a472080931006203c40286030bf626ec38489a3005a072c06f807311b60a0430581bf0b6608dc03a88e703061384472407589f2038c06d80c2805b1b2c0ff81ef015e1b0c05988e48057013c0008053005a01040158074805b082c33785c90aee011c0168e4080eb098c0278041019500460298001009e02dc06788a510d2072c08e86cb0cde17247068803101e26ec384807503460cac1408267073a182c0df81bb04a2004419381d9021223940a08183013501d6000866f009e014c05b80cf10d21724706880f0e86072c08e88db00ea021c46e836f0262095c002816311ce026c2768189055a378a043c66f0b92383440687d3100a268c4078709100626e445288df0d9624fc04388e703060302043c1cb09f2383c0718a41010e051c1db824300c501d60298001009e02dc06788db0cde21a42e48e0d101a1f4c4028a551346203c38481cb023a237c41980d10406085c03a88dd06de095c473809b09f2383c06d84ef028e38e4377806280eb1b2c0298001009e02dc067883311be0474434866f0b9238342bb880514aa165c0688203042e200c4dc88db127e01d44738183114a03062f1862709c2030203ac35b100a268c407874310061dfc40381cb09f2012c07183b3010e055456d8075028a04fa067c66f0b92033c25c80e101f21a2a067c6cb0b922194020886b11c235dc0c184e10bc60a3c58b40b7816e22942f181ef015e189c060c1bf11c902de33785c90aee085405b8e0d00fe00b6401880f100a03044dd89fb14aa36ac01640b783fe1b2c0208cc1016e0d5443680ad0c8a292a05bc2150b922c6c4c28d76815b0654100807b073600340dd8248812f1b2c0f2408f886621ca027c0cf026e013c047809681571b2c140809d8386) (ReplayFast.packedGroup 6 0x1fcc02782f3032d002e01c803b0dca189c1cd81c3009d001e00180010016010c00380190dce21fc4788907123a0b0c0cc86e512ce0044313873d037e023a00ec0190166004414788728017000c0008029008600e400c80af003a1b9c43f88f1001621cc0a5802f0bea07a406280468017241c005802712ce1b94008400b81d212cc01c800b008602bc03580a7076201240a5814900b628fc23681e9036a01f44b384ed008e028c1f280b48017102402180af003201ac0a581e9054a011c16780c48007001400140078dce216c49a887f120e001c45d40058dca00aa001c00108b20014373800300161b940c3400584021b9c002802900860064057801d04120a8c601817f04f601b403381790fe5000600085bc803b02bc00c801c804b194404640018086005401f80830dce21fc47888bb0cde12e42e6868b101e27ec0128a45123a080405d804501fa00f407b8001006a01344394045803602c403f8b730d520274016c6e503450096012802d01320112012c01b007a01745b98025010d01fe00a847d00fe194c04ec04304020332041c043007e006c00a86e710fe23c44838d1311760b742e6823d1c1a09a4407896713f602c4069803d016e020a046c6570cbe009437c405d802a11f432e809d047100fe04b86e7007a00fc02e8b7280af0cac04b8019015e015413c8057136a0ebc1268651025500fe04b801b002a023423e803f0471003e435887705ba13ea005c30f05de077c118817302ea002c0078102817b12cc27c80ed163902ee17782010269010e11780430a5902e6049802303fe1b0a00ec01d005d010e3728042816f0b741038304816b15240de849c800302fc000400f801e0002059c167000102c608d8000815f124c00040ad818e0002010c0210001005e00b8000814f0404000401f803e000204ec2bf0001026610f8000812f086c000409387520002046c2130001022e0bd80008113054c00040879c920002022c0450001021670f80008107036400040819856000203fcac9000101d6289800080d70a540004069851a0002032cd5100010186214800080bf0954000405d98b2000202dc70b0001016663b800080af2a1c0004055984e0002029c73b00010136589800080932a8c000404783a60002009c013144500fe112800080771774000403780260eea017c5a5000100b62c28000804b160c00040238cca000200ec3bf0001006e1e180008033178400040158cd20002009c58d0001000e01c81d103b6028c05d800302b1000600a8001002603d2002c085007d00060008005003200246a340058036008c000866d00a6015425b80e3003a173c67c8805000a09ac1078ca0800b008c02a80010cda007402985cf19f2203c38489fb01c612dc00984ed04d6083c7108105053a1584044825b05b606140028141120e0424210862b005e077c168864f0651008e00d80530046173c135850d09da2a5c0128009120e05a44b3402589da04dc00c8053009a002435e8966804700043708009005a22ea00cc0010dc200640f08265004a098c00481770a1a108422e88730c56016c30586af0371006600086e10032004c01d401980021b8400c8013057a10840cf805500a6009410785cf000219b40708047006e008c08787690ede0b7c1ab89bb0e0a26b44e284b112ce14bc343857714760ec4315860b0b6608cc11d83d107a6283c1f5879d0212015c3b38aeb1bae072416c4037861e00bc154803703bd011e02a8013057a014c01282630666011c21684b1021e0d5c000805312ce035c297404780a6173c07d880f13f6083c009861704b60e5a01fcc03010500f607b80fd0fe500ee15e88f0805b0cc40f0803e804b0004370801d80121c6c45d4019807a00ea009c001002a02e400086e1004a004c00a805500a60004336825f132220143b789ad0ed226ec1b082150012108438d88bb003a173c0788cf9094a12c44ae84bd0986259c0328749091a15dc51d80d7076218ac23b8615003203fc53d8872804b00043708015083e02f2009c01300371b8400040138026000411a88f08027000437080010cda014c0098015003600f42e78263042a002400e802501aa2572012c00900aa158416f80611239006e009801504c602f2009c01b004a005400480551176004c02c89068027014c009800900be00b4032895c805b002449a800100a6085433684b701d210d42b087690ee2271c207810d0a5e1bcc2218966804b006c000866d00a600540048055117600f40128b0504ed009601e80090b92085416e85610076257200dc0150012107c45d40158dca0002008c1a503560a1a001c193068d000600d80110002014c0018459002a23c442d81f5004a01242e7820f005a12e40e580e1008e3902016c87f11e2083c2e7802d120e0cb4216891d05be0d5c4e284ad12ce0274045883c805b23c4021830b04c606e4305823d0aee0b7443f85cf00d6133407884ad12ce0694227802d09821da401140498006005445d802511e20044000804909720384034880f13f61c2402e829d03f2065418780e1026e22ec1cb839b0656241c2578967034a00340dd818101620522034c04900a6000c00a88f103ea00040348e0c80bb27ec53e8907034601ca024c003002a21fc001801511760cbc198804300de145416385e304a500960298003002a00440008087004a)) (q (ReplayFast.packedGroup 5 0x405c801706c223f4458800b04b21e8a001c0010172236c452801300a634a4141800300ea02440f5400d808600ec13040078002002400280010dca02e400b8007008221d4434800b001d001e021800500021b9405c8093000e099c029803b0016137c10e805109a2280a003c04300021b9405c8005013635dc04980530076001c00584ed06a601442688a03043a137c006865100b207e400880150116132c47e40158136239c6ed88da8023255404488e88017069400080930076002a003c0850001001600d80010076024c0118183010213840124001803e010c373800712ce12b4002800111e200444ae8b3101da1ee44d189fb100a005445d85cd01f500564788001065e02b46798906802300440024007800a1b9c021800111e2001c197832d004e33f4343812906d622ec41c891d064617346da835705e6275c05e895c800f010c478885b0002241c008895d096613e407680071176173411e80fb0062200c402820d03fa26ec4d183a508cd001e000801900de02b437281a5000d00460108086801734a404a8002800f010c198832f072e04ec03d827c800b010c002805100021b9c43f896711e2260c07080071176002c2e680fb101e27ec3848ae502661f4448e830f02121b9402181a3032a07ca003c8f10002001c4ae84f901ba2cc448387b9005a01ca003c8f10002006c04b8007120e0cac02b86e503460fb402a83970fe604ec635812a800f03840e58ddd06c201a2002c6e7008621fc25c866f000223c40028687000e257427c801111761b942e68105025a33e448e825b101e065438481f302121f42008c687065629e40b080550fe5001e0218005000221fc47880e10972018425f80071176173437280fb101e004401d89fb034234a415b805f00e213fa002c00110fe23c407081cb0972120448382dd0016098c002895d09f21b9400a8cf306c21dc44f98ae915e21ca44e387d302221114025846d00ee01e40318791006d0056057801c8017010c48384b9126a22ec0dc85cd01f6200c40789b913f61c242ad809f14fa0a5c0e6811e800b018425f801b002a000443f88f101c2072c25c80190dca06940348361000a27cc2738032800f02c4195816100aa03fa002c9a50341000600f80430002075c00384b300161b9c4788005065e22ec2e680fb101e27ec522891d04022602002c0430002001c00586e711e212cc483802911761e8c1aa8005123900a600083310141009e3438129098e0d1464440078dce25740528064800702a405140018086002c0038003000219bc373887f11e2247407482df05860c0c37289910346201467c85cd11760cac53c839d00aa) (q (ReplayFast.packedGroup 1 0x24003800300021b940554003800e001402180010dca005c33780b9001a000c1b0800f096613e407687730d161734453800b05ba13ec459400f8086) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2401053 : (runProg 6 (evenMask 217) (s2401053,get4 s2401053 0) p2401053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h28 h58 h60 h64 h88 h90 h95 h96 h100 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2401053 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,Z869,(R u101 Z1891 101),Z2771⟩,⟨⟨Z289,Z3959,Z289,Z289⟩,Z1023,Z2170,(R u121 Z3038 121)⟩,⟨⟨(R Z489 u90 90),Z4043,(R Z489 u90 90),(R Z489 u90 90)⟩,(R (R Z1310 u28 28) u58 58),Z2347,Z3331⟩,⟨Z652,Z1564,(R u121 Z2516 121),Z3591⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,Z902,(R u37 (R u7 Z1962 7) 37),Z2850⟩,⟨⟨(R u71 Z330 71),Z3979,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1072 u69 69),Z2221,(R u121 Z3138 121)⟩,⟨⟨Z522,Z4083,Z522,Z522⟩,(R Z1389 u95 95),Z2373,Z3408⟩,⟨Z699,(R u37 (R u1 Z1666 1) 37),(R Z2588 u118 118),Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3914,(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,Z2064,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z398 1),Z4000,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1129,Z2253,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R Z569 u28 28),Z4116,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1473,Z2414,Z3456⟩,⟨(R u71 Z749 71),(R u100 Z1751 100),Z2644,Z3725⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3938,(R Z163 u36 36),(R Z163 u36 36)⟩,Z969,Z2128,(R u121 Z2944 121)⟩,⟨⟨Z452,(R Z4021 u90 90),Z452,Z452⟩,(R u57 Z1244 57),(R u101 Z2307 101),(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z598,Z4140,Z598,Z598⟩,Z1517,Z2462,Z3531⟩,⟨(R u96 Z803 96),(R u100 Z1854 100),(R u100 Z2689 100),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,Z876,(R u101 Z1901 101),(R Z2777 u56 56)⟩,⟨⟨(R Z296 u69 69),Z3963,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1032,Z2191,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z493,Z4049,Z493,Z493⟩,(R (R Z1314 u28 28) u58 58),Z2358,Z3339⟩,⟨Z674,Z1569,(R u121 Z2529 121),Z3608⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3897,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z911 u90 90),(R u101 (R u71 Z1988 71) 101),(R u120 (R (R Z2908 u88 88) u118 118) 120)⟩,⟨⟨(R u7 Z339 7),Z3983,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1083,(R u60 Z2226 60),(R u121 Z3149 121)⟩,⟨⟨Z529,Z4088,Z529,Z529⟩,(R Z1393 u95 95),Z2377,Z3425⟩,⟨Z703,(R u101 (R u65 Z1692 65) 101),(R Z2592 u118 118),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3922,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z944,(R u57 Z2076 57),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z421 65),Z4006,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1148 7),(R u100 Z2260 100),(R Z3209 u118 118)⟩,⟨⟨Z573,Z4121,Z573,Z573⟩,(R Z1495 u95 95),Z2421,Z3483⟩,⟨Z769,Z1755,(R u60 Z2649 60),Z3752⟩⟩,⟨⟨⟨Z184,(R Z3942 u90 90),Z184,Z184⟩,Z980,(R Z2141 u58 58),(R u121 Z2980 121)⟩,⟨⟨Z456,(R Z4026 u90 90),Z456,Z456⟩,(R u57 Z1251 57),(R u101 Z2317 101),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩,⟨⟨Z609,Z4146,Z609,Z609⟩,(R Z1524 u32 32),Z2476,Z3563⟩,⟨Z833,(R u100 Z1865 100),(R u37 Z2710 37),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,Z880,(R u37 Z1911 37),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z305 7),Z3969,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1051,Z2200,(R u57 Z3112 57)⟩,⟨⟨Z499,Z4055,Z499,Z499⟩,Z1361,Z2365,Z3353⟩,⟨Z679,(R Z1578 u32 32),Z2545,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3902,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z916 u90 90),(R u100 Z2048 100),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z362 71),Z3990,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1102,(R u60 Z2233 60),(R u64 Z3162 64)⟩,⟨⟨Z538,Z4093,Z538,Z538⟩,(R u96 Z1437 96),Z2381,Z3433⟩,⟨(R u7 Z716 7),Z1712,Z2615,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3926,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z952,(R u121 Z2096 121),(R u121 Z2936 121)⟩,⟨⟨Z436,Z4010,Z436,Z436⟩,(R u71 Z1174 71),(R Z2272 u124 124),Z3231⟩,⟨⟨Z578,Z4130,Z578,Z578⟩,(R Z1499 u95 95),Z2432,Z3509⟩,⟨(R u96 Z787 96),Z1765,(R u120 Z2674 120),Z3759⟩⟩,⟨⟨⟨Z188,Z3949,Z188,Z188⟩,(R Z995 u28 28),Z2154,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z462,(R Z4032 u90 90),Z462,Z462⟩,(R u121 Z1276 121),Z2335,Z3320⟩,⟨⟨Z626,Z4152,Z626,Z626⟩,Z1534,(R Z2486 u128 128),Z3569⟩,⟨(R u65 Z847 65),(R u100 Z1869 100),(R u101 Z2738 101),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,Z884,(R u101 Z1936 101),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z320 71),Z3973,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1060,Z2214,(R u57 Z3124 57)⟩,⟨⟨Z512,Z4059,Z512,Z512⟩,(R Z1365 u28 28),Z2369,Z3386⟩,⟨Z688,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z2563 u58 58),Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3906,(R u65 Z66 65),(R u65 Z66 65)⟩,Z922,(R u120 (R u100 Z2054 100) 120),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z369 71),Z3994,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1124 u88 88) u118 118),(R u60 Z2242 60),(R u64 Z3174 64)⟩,⟨⟨Z548,Z4101,Z548,Z548⟩,Z1461,Z2406,Z3445⟩,⟨(R u71 Z736 71),(R Z1734 u36 36),Z2627,Z3715⟩⟩,⟨⟨⟨Z152,Z3930,Z152,Z152⟩,Z961,Z2117,(R u121 Z2940 121)⟩,⟨⟨Z446,Z4016,Z446,Z446⟩,(R (R Z1206 u32 32) u56 56),(R u37 Z2285 37),(R (R Z3259 u95 95) u128 128)⟩,⟨⟨Z594,Z4134,Z594,Z594⟩,Z1507,(R u64 Z2445 64),Z3519⟩,⟨Z797,Z1817,(R u120 Z2680 120),Z3776⟩⟩,⟨⟨⟨Z267,Z3953,Z267,Z267⟩,(R Z1018 u88 88),Z2166,(R u57 Z3014 57)⟩,⟨⟨Z479,Z4039,Z479,Z479⟩,(R Z1282 u90 90),Z2342,Z3324⟩,⟨⟨Z637,Z4160,Z637,Z637⟩,(R u96 Z1541 96),(R u57 Z2493 57),Z3575⟩,⟨Z864,(R u37 Z1885 37),Z2758,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,Z871,(R u101 Z1892 101),Z2772⟩,⟨⟨Z290,Z3960,Z290,Z290⟩,Z1025,Z2174,(R u121 Z3039 121)⟩,⟨⟨(R Z490 u90 90),Z4044,(R Z490 u90 90),(R Z490 u90 90)⟩,(R (R Z1311 u28 28) u58 58),Z2348,Z3333⟩,⟨Z662,Z1565,(R u121 Z2519 121),Z3601⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3888,(R u1 Z36 1),(R u1 Z36 1)⟩,Z903,(R u37 (R u7 Z1971 7) 37),Z2858⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3980,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1074 u69 69),Z2222,(R u121 Z3142 121)⟩,⟨⟨Z523,Z4084,Z523,Z523⟩,(R Z1390 u95 95),Z2374,Z3412⟩,⟨Z700,(R u37 (R u1 Z1672 1) 37),(R Z2589 u118 118),Z3665⟩⟩,⟨⟨⟨Z87,Z3919,Z87,Z87⟩,Z935,(R u57 Z2067 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z410,Z4001,Z410,Z410⟩,(R u7 Z1137 7),(R u100 Z2254 100),(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R Z570 u28 28),Z4118,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1490,Z2415,Z3458⟩,⟨(R Z754 u95 95),(R u100 Z1752 100),Z2645,Z3729⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3939,(R Z164 u36 36),(R Z164 u36 36)⟩,Z970,Z2132,(R u121 Z2945 121)⟩,⟨⟨Z453,(R Z4023 u90 90),Z453,Z453⟩,(R u57 Z1245 57),(R u101 Z2310 101),(R u64 Z3267 64)⟩,⟨⟨Z599,Z4141,Z599,Z599⟩,Z1518,Z2463,Z3534⟩,⟨(R u96 Z804 96),(R u100 Z1857 100),(R u120 (R u100 Z2692 100) 120),Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3862,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z877,(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨⟨(R Z297 u69 69),Z3964,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1046 u5 5),Z2193,(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩,⟨⟨Z494,Z4051,Z494,Z494⟩,Z1341,Z2359,Z3341⟩,⟨Z675,Z1571,(R u121 Z2532 121),Z3609⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3898,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z912 u90 90),(R u101 (R u71 Z1997 71) 101),(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128)⟩,⟨⟨(R u7 Z340 7),Z3986,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1091,Z2227,(R u121 Z3150 121)⟩,⟨⟨Z531,Z4089,Z531,Z531⟩,(R u96 Z1425 96),Z2378,Z3427⟩,⟨Z704,(R u101 (R u65 Z1698 65) 101),(R Z2593 u118 118),Z3699⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3923,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z945,(R u57 Z2080 57),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z422 65),Z4007,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1149 7),Z2262,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨Z574,Z4122,Z574,Z574⟩,(R Z1496 u95 95),Z2424,Z3500⟩,⟨Z771,Z1757,Z2651,Z3753⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3943,(R u100 Z185 100),(R u100 Z185 100)⟩,Z986,(R Z2142 u58 58),Z2999⟩,⟨⟨Z458,(R Z4027 u90 90),Z458,Z458⟩,(R u57 Z1253 57),Z2325,Z3317⟩,⟨⟨(R Z620 u5 5),Z4147,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u96 Z1528 96),(R Z2482 u128 128),Z3564⟩,⟨(R u65 Z840 65),(R u100 Z1866 100),(R u37 Z2716 37),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,Z881,(R u37 Z1913 37),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z306 7),Z3970,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1053,Z2201,(R u57 Z3116 57)⟩,⟨⟨Z500,Z4056,Z500,Z500⟩,(R Z1362 u28 28),Z2366,Z3382⟩,⟨Z680,(R u96 Z1644 96),Z2553,Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3903 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,Z917,(R u120 (R u100 Z2049 100) 120),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z364 71),Z3991,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1107,(R u60 Z2235 60),Z3166⟩,⟨⟨Z540,Z4094,Z540,Z540⟩,(R (R Z1444 u90 90) u124 124),Z2382,Z3437⟩,⟨(R u7 Z722 7),Z1729,Z2616,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3927,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z954,(R u121 Z2100 121),(R u121 Z2937 121)⟩,⟨⟨Z440,Z4011,Z440,Z440⟩,(R (R Z1177 u88 88) u95 95),Z2276,Z3237⟩,⟨⟨Z579,Z4131,Z579,Z579⟩,Z1500,Z2434,Z3512⟩,⟨(R u96 Z790 96),(R Z1787 u36 36),(R u100 Z2676 100),Z3762⟩⟩,⟨⟨⟨Z247,Z3950,Z247,Z247⟩,(R Z996 u28 28),Z2161,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z467,(R Z4033 u90 90),Z467,Z467⟩,(R u121 Z1277 121),Z2336,Z3321⟩,⟨⟨Z628,Z4153,Z628,Z628⟩,Z1535,(R Z2487 u128 128),Z3570⟩,⟨(R u65 Z849 65),(R u100 Z1870 100),(R u101 Z2740 101),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,Z891,(R u101 Z1938 101),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z321 71),Z3974,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1064,Z2217,(R u121 Z3132 121)⟩,⟨⟨Z514,Z4060,Z514,Z514⟩,(R Z1366 u28 28),Z2370,Z3388⟩,⟨Z689,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R Z2565 u58 58),Z3647⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3907,(R u65 Z68 65),(R u65 Z68 65)⟩,Z924,(R u100 Z2055 100),(R u57 Z2925 57)⟩,⟨⟨(R Z386 u88 88),Z3997,(R Z386 u88 88),(R Z386 u88 88)⟩,(R (R Z1125 u88 88) u118 118),(R Z2245 u36 36),Z3178⟩,⟨⟨Z550,Z4102,Z550,Z550⟩,Z1469,Z2408,Z3446⟩,⟨(R u71 Z740 71),(R Z1735 u36 36),Z2641,Z3716⟩⟩,⟨⟨⟨Z153,Z3935,Z153,Z153⟩,Z964,Z2119,(R u121 Z2941 121)⟩,⟨⟨Z447,(R Z4017 u90 90),Z447,Z447⟩,Z1235,(R u37 Z2294 37),(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z595,Z4135,Z595,Z595⟩,Z1508,(R u64 Z2447 64),Z3522⟩,⟨(R u96 Z798 96),(R u100 Z1845 100),(R u100 Z2683 100),Z3778⟩⟩,⟨⟨⟨Z285,Z3954,Z285,Z285⟩,(R Z1019 u88 88),Z2167,(R u57 Z3015 57)⟩,⟨⟨Z481,Z4040,Z481,Z481⟩,Z1294,Z2344,Z3325⟩,⟨⟨Z644,Z4161,Z644,Z644⟩,(R u96 Z1542 96),(R u57 Z2497 57),Z3577⟩,⟨Z865,(R u37 (R Z1888 u5 5) 37),Z2760,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,Z873,(R u101 Z1895 101),Z2773⟩,⟨⟨Z293,Z3961,Z293,Z293⟩,Z1027,Z2179,(R u121 Z3040 121)⟩,⟨⟨(R Z491 u90 90),Z4045,(R Z491 u90 90),(R Z491 u90 90)⟩,(R (R Z1312 u28 28) u58 58),Z2353,Z3335⟩,⟨Z668,Z1566,(R u121 Z2523 121),Z3603⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3892,(R u1 Z37 1),(R u1 Z37 1)⟩,Z906,(R u37 (R u7 Z1973 7) 37),(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩,⟨⟨Z334,(R Z3981 u90 90),Z334,Z334⟩,(R Z1075 u69 69),Z2223,(R u121 Z3143 121)⟩,⟨⟨Z525,Z4085,Z525,Z525⟩,Z1391,Z2375,Z3422⟩,⟨Z701,(R u37 (R u1 Z1677 1) 37),(R Z2590 u118 118),Z3666⟩⟩,⟨⟨⟨Z88,Z3920,Z88,Z88⟩,Z938,(R u57 Z2070 57),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z415 65),Z4003,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1139 7),Z2256,(R Z3207 u128 128)⟩,⟨⟨(R Z571 u28 28),Z4119,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1493,Z2418,Z3469⟩,⟨Z758,(R u100 Z1753 100),Z2646,Z3733⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3940,(R u100 Z182 100),(R u100 Z182 100)⟩,Z973,(R Z2138 u58 58),(R u121 Z2977 121)⟩,⟨⟨Z454,(R Z4024 u90 90),Z454,Z454⟩,(R u57 Z1248 57),(R u101 Z2311 101),(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z602,Z4142,Z602,Z602⟩,Z1519,Z2465,Z3550⟩,⟨Z806,(R u100 Z1859 100),Z2700,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,Z878,Z1905,Z2819⟩,⟨⟨(R Z298 u69 69),Z3966,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1049 u5 5),Z2194,Z3105⟩,⟨⟨Z496,Z4052,Z496,Z496⟩,Z1353,Z2361,Z3351⟩,⟨Z676,Z1572,Z2541,Z3610⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3900,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z914 u90 90),(R u101 (R u71 Z1999 71) 101),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩,⟨⟨(R u7 Z341 7),Z3988,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1096,(R u60 Z2229 60),Z3158⟩,⟨⟨Z532,Z4090,Z532,Z532⟩,(R u96 Z1426 96),Z2379,Z3430⟩,⟨Z705,(R u101 (R u65 Z1703 65) 101),Z2594,Z3701⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3924,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z948,Z2086,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z424 65),Z4008,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1167 71),(R u100 Z2264 100),Z3211⟩,⟨⟨Z576,Z4128,Z576,Z576⟩,(R Z1497 u95 95),Z2427,Z3503⟩,⟨Z776,Z1758,(R u60 Z2656 60),Z3754⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3944,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z992 u28 28),(R Z2143 u58 58),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z459,(R Z4028 u90 90),Z459,Z459⟩,(R u57 Z1254 57),Z2329,Z3318⟩,⟨⟨(R Z621 u5 5),Z4148,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u96 Z1529 96),(R Z2484 u128 128),Z3566⟩,⟨(R u65 Z843 65),(R u100 Z1867 100),(R u37 Z2719 37),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,Z882,(R u101 Z1932 101),(R u120 Z2836 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3971,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1054,Z2202,(R u57 Z3117 57)⟩,⟨⟨Z503,Z4057,Z503,Z503⟩,(R Z1363 u28 28),Z2367,Z3384⟩,⟨Z682,(R u96 (R (R Z1653 u88 88) u95 95) 96),Z2560,Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3904 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,Z919,(R u120 Z2051 120),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z365 71),Z3992,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1108,Z2236,(R u64 Z3172 64)⟩,⟨⟨Z541,Z4099,Z541,Z541⟩,Z1447,Z2394,Z3439⟩,⟨(R u7 Z725 7),Z1730,Z2618,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3928,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z956,(R u121 Z2102 121),(R u121 Z2938 121)⟩,⟨⟨Z443,Z4012,Z443,Z443⟩,Z1183,(R u37 Z2278 37),Z3251⟩,⟨⟨Z587,Z4132,Z587,Z587⟩,Z1505,Z2435,Z3515⟩,⟨(R u96 Z794 96),(R Z1788 u36 36),Z2677,Z3763⟩⟩,⟨⟨⟨Z261,Z3951,Z261,Z261⟩,Z1011,Z2164,(R u57 Z3012 57)⟩,⟨⟨Z470,Z4034,Z470,Z470⟩,(R u121 Z1279 121),Z2340,Z3322⟩,⟨⟨Z631,Z4156,Z631,Z631⟩,Z1536,Z2488,Z3572⟩,⟨(R u65 Z851 65),(R u37 Z1875 37),(R u101 Z2742 101),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,Z894,(R u101 Z1940 101),Z2843⟩,⟨⟨(R u71 Z327 71),Z3975,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1067,Z2219,(R u121 Z3136 121)⟩,⟨⟨Z515,Z4063,Z515,Z515⟩,Z1375,Z2371,Z3390⟩,⟨Z693,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R Z2566 u58 58),Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3908,(R u65 Z69 65),(R u65 Z69 65)⟩,Z926,(R u120 (R u100 Z2056 100) 120),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z389 1),Z3998,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1126 u88 88) u118 118),Z2250,(R Z3183 u58 58)⟩,⟨⟨Z555,Z4114,Z555,Z555⟩,Z1470,Z2409,Z3454⟩,⟨(R u71 Z742 71),(R u100 Z1749 100),Z2642,Z3718⟩⟩,⟨⟨⟨Z155,Z3936,Z155,Z155⟩,Z966,Z2122,(R u121 Z2942 121)⟩,⟨⟨Z450,(R Z4018 u90 90),Z450,Z450⟩,(R u57 Z1239 57),Z2299,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z596,Z4138,Z596,Z596⟩,Z1509,(R u64 Z2454 64),Z3524⟩,⟨(R u96 Z800 96),(R u100 Z1847 100),(R u120 (R u100 Z2685 100) 120),Z3780⟩⟩,⟨⟨⟨Z287,Z3955,Z287,Z287⟩,(R Z1021 u88 88),Z2168,(R u121 Z3036 121)⟩,⟨⟨Z484,Z4041,Z484,Z484⟩,Z1305,Z2345,Z3327⟩,⟨⟨(R Z647 u69 69),Z4167,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1546,(R u57 Z2499 57),Z3579⟩,⟨Z866,(R u101 Z1889 101),Z2762,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,Z875,(R u101 Z1898 101),(R Z2774 u56 56)⟩,⟨⟨(R Z295 u69 69),(R Z3962 u90 90),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1028,Z2188,(R u121 Z3041 121)⟩,⟨⟨(R Z492 u90 90),Z4048,(R Z492 u90 90),(R Z492 u90 90)⟩,(R Z1313 u58 58),Z2356,Z3337⟩,⟨Z673,Z1568,(R u121 Z2525 121),Z3606⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3896,(R u1 Z38 1),(R u1 Z38 1)⟩,Z909,(R u37 (R u7 Z1974 7) 37),(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128)⟩,⟨⟨(R u7 Z335 7),Z3982,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1076,Z2224,(R u121 Z3144 121)⟩,⟨⟨Z526,Z4086,Z526,Z526⟩,(R Z1392 u95 95),Z2376,Z3424⟩,⟨Z702,(R u37 (R u1 Z1678 1) 37),Z2591,Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3921,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z940,(R u57 Z2074 57),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z418 65),Z4004,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1146 7),(R u100 Z2258 100),(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R Z572 u28 28),Z4120,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1494 u95 95),Z2420,Z3477⟩,⟨Z759,(R u100 Z1754 100),Z2647,Z3746⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3941,(R u100 Z183 100),(R u100 Z183 100)⟩,Z974,(R Z2140 u58 58),(R u121 Z2978 121)⟩,⟨⟨Z455,(R Z4025 u90 90),Z455,Z455⟩,(R u57 Z1250 57),(R u101 Z2313 101),(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z605,Z4145,Z605,Z605⟩,Z1520,Z2470,Z3551⟩,⟨(R u1 Z823 1),(R u100 Z1860 100),(R u37 Z2703 37),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,Z879,(R u37 Z1910 37),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z304 7),Z3967,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1050,Z2195,(R u57 Z3106 57)⟩,⟨⟨Z497,Z4054,Z497,Z497⟩,Z1355,Z2362,Z3352⟩,⟨Z678,(R Z1577 u32 32),Z2544,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3901,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z915 u90 90),(R u101 (R u71 Z2000 71) 101),(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128)⟩,⟨⟨(R u71 Z361 71),Z3989,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1097,Z2230,(R u64 Z3160 64)⟩,⟨⟨Z535,Z4092,Z535,Z535⟩,Z1428,Z2380,Z3432⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1704 65) 101),Z2604,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3925,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z950,(R u121 Z2093 121),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z431 65),Z4009,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1171 71),(R u100 Z2267 100),(R u64 Z3220 64)⟩,⟨⟨Z577,Z4129,Z577,Z577⟩,Z1498,Z2430,Z3508⟩,⟨(R Z782 u32 32),Z1763,(R u60 Z2662 60),Z3756⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3947,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z994 u28 28),Z2145,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z460,(R Z4029 u90 90),Z460,Z460⟩,(R u121 Z1274 121),Z2330,Z3319⟩,⟨⟨(R Z625 u5 5),Z4151,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u96 Z1530 96),(R Z2485 u128 128),Z3568⟩,⟨(R u65 Z845 65),(R u100 Z1868 100),Z2722,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,Z883,(R u101 Z1933 101),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z319 71),Z3972,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1058,Z2203,(R u57 Z3118 57)⟩,⟨⟨Z509,Z4058,Z509,Z509⟩,(R Z1364 u28 28),Z2368,Z3385⟩,⟨Z684,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R Z2562 u58 58),Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3905,(R u65 Z65 65),(R u65 Z65 65)⟩,Z921,Z2052,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z367 71),Z3993,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1123 u88 88),(R u60 Z2239 60),(R u64 Z3173 64)⟩,⟨⟨Z546,Z4100,Z546,Z546⟩,Z1455,Z2404,Z3443⟩,⟨(R u71 Z733 71),Z1732,Z2619,Z3713⟩⟩,⟨⟨⟨Z141,Z3929,Z141,Z141⟩,Z958,(R u121 Z2106 121),(R u121 Z2939 121)⟩,⟨⟨Z444,Z4015,Z444,Z444⟩,Z1194,(R u37 Z2281 37),(R Z3258 u128 128)⟩,⟨⟨Z593,Z4133,Z593,Z593⟩,Z1506,Z2439,Z3517⟩,⟨(R u96 Z796 96),(R u100 Z1799 100),(R u120 (R u100 Z2679 100) 120),Z3775⟩⟩,⟨⟨⟨Z264,Z3952,Z264,Z264⟩,(R Z1017 u88 88),Z2165,(R u57 Z3013 57)⟩,⟨⟨Z473,Z4037,Z473,Z473⟩,(R u121 Z1280 121),Z2341,Z3323⟩,⟨⟨Z635,Z4157,Z635,Z635⟩,(R u96 Z1540 96),(R u57 Z2490 57),Z3574⟩,⟨Z859,(R u37 Z1876 37),(R Z2748 u118 118),Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3881,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z897,(R Z1957 u118 118),Z2847⟩,⟨⟨(R u71 Z328 71),Z3978,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1070 u69 69),Z2220,(R u121 Z3137 121)⟩,⟨⟨Z519,Z4064,Z519,Z519⟩,(R Z1388 u95 95),Z2372,Z3401⟩,⟨Z698,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R Z2567 u58 58),Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3913,(R u65 Z70 65),(R u65 Z70 65)⟩,Z928,(R u120 Z2057 120),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z392 1),(R Z3999 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1128 u88 88) u118 118),(R u100 Z2251 100),Z3203⟩,⟨⟨(R Z567 u28 28),Z4115,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1472,Z2411,Z3455⟩,⟨(R u71 Z746 71),(R u100 Z1750 100),Z2643,Z3724⟩⟩,⟨⟨⟨Z158,Z3937,Z158,Z158⟩,Z967,Z2126,(R u121 Z2943 121)⟩,⟨⟨Z451,(R Z4020 u90 90),Z451,Z451⟩,(R u57 Z1242 57),(R u101 Z2304 101),(R (R Z3262 u95 95) u128 128)⟩,⟨⟨Z597,Z4139,Z597,Z597⟩,Z1510,Z2457,Z3530⟩,⟨(R u96 Z801 96),(R u100 Z1850 100),(R u120 Z2686 120),Z3782⟩⟩,⟨⟨⟨Z288,Z3958,Z288,Z288⟩,(R Z1022 u88 88),Z2169,(R u121 Z3037 121)⟩,⟨⟨(R Z487 u90 90),Z4042,(R Z487 u90 90),(R Z487 u90 90)⟩,(R Z1309 u28 28),Z2346,Z3328⟩,⟨(R Z651 u69 69),(R Z1551 u90 90),(R u57 Z2503 57),Z3589⟩,⟨Z868,(R u101 Z1890 101),Z2770,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2401053 ok2401053)
