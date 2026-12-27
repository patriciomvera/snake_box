import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162443) (lf 155653) (lf 155653)) (lf 1335331) (lf 55530236715013) (lf 468429893160960036)) (node (node (lf 112711552966797) (lf 85772107743256) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881714614408) (lf 1925339) (lf 15906726061)) (node (node (lf 83418980840616371454885892) (lf 109963377180726) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3691405347) (lf 119311307530437) (lf 17114783927)) (node (node (lf 6241361941) (lf 123159664394326) (lf 6241361941) (lf 6241361941)) (lf 4362510365) (lf 69825498701915) (lf 3260675))) (node (node (node (lf 1409359877) (lf 3244383) (lf 1409359877) (lf 1409359877)) (lf 1315079680977813508) (lf 8412634141899923931268) (lf 495453140528414790)) (node (node (lf 1433735) (lf 11544002588) (lf 1433735) (lf 1433735)) (lf 95119232770189) (lf 1695823) (lf 69826438324271)) (node (node (lf 100615985504407) (lf 123158187999296) (lf 100615985504407) (lf 100615985504407)) (lf 101167217918116) (lf 122609976533143) (lf 17114816731)) (node (lf 6375596055) (lf 11732417495893667069982) (lf 122610245099679) (lf 3195157))) (node (node (node (lf 188423) (lf 10200743943) (lf 188423) (lf 188423)) (lf 125906229436549) (lf 57729259986953) (lf 57731273498697)) (node (node (lf 11879456905) (lf 12081004596) (lf 11879456905) (lf 11879456905)) (lf 11879702699) (lf 114912724066449) (lf 17248936145)) (node (node (lf 13745371906056) (lf 15302418532) (lf 13745371906056) (lf 13745371906056)) (lf 135802505339063) (lf 123709622395033) (lf 69827243663455)) (node (lf 35736342749209) (lf 17114325151) (lf 123710025113761) (lf 3260709))) (node (node (node (lf 10268778629) (lf 1695751) (lf 10268778629) (lf 10268778629)) (lf 127005875364007) (lf 8560262142083443769480) (lf 7315742763)) (node (node (lf 14161240211) (lf 105565196386356) (lf 14161240211) (lf 14161240211)) (lf 1450159) (lf 102157552558725185994768402) (lf 811059)) (node (node (lf 1269787) (lf 14362001487) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 68725718605909) (lf 9408965512754617893054)) (node (lf 106113677910169) (lf 9445602264933327044768) (lf 106993846205060452603936802) (lf 3326269)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293515) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2886000675) (lf 97926681079912863791333380) (lf 1062977070778040516)) (node (node (lf 253969) (lf 105563317338136) (lf 253969) (lf 253969)) (lf 163834346455083) (lf 6241787981) (lf 16980484325)) (node (node (lf 30238650343447) (lf 117659958689846) (lf 30238650343447) (lf 30238650343447)) (lf 12148170915) (lf 14295908548) (lf 1144050110474928310)) (node (node (lf 10738704538) (lf 139652339056726) (lf 10738704538) (lf 10738704538)) (lf 173727132581916) (lf 69825364451415) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3342691) (lf 2483200005) (lf 2483200005)) (lf 15369281699) (lf 56630687899719) (lf 495452590436827174)) (node (node (lf 927837191354318982) (lf 10469531676) (lf 927837191354318982) (lf 927837191354318982)) (lf 792728653582860428) (lf 909391) (lf 16040943847)) (node (node (lf 118208171532435) (lf 139650862661696) (lf 118208171532435) (lf 118208171532435)) (lf 12349513892) (lf 9076770979996205891734) (lf 2072701)) (node (lf 10805829783) (lf 12953575599) (lf 9371954918371161129118) (lf 3211543))) (node (node (node (lf 1237127) (lf 1409031) (lf 1237127) (lf 1237127)) (lf 56628540137507) (lf 360328107062231048) (lf 128108608659657)) (node (node (lf 14027202705) (lf 1597612) (lf 14027202705) (lf 14027202705)) (lf 11745452199) (lf 15101206729) (lf 17248919729)) (node (node (lf 101715631349911) (lf 17046683715) (lf 101715631349911) (lf 101715631349911)) (lf 135802505322647) (lf 1008925627905540248) (lf 69827176546398)) (node (lf 53328528777241) (lf 1581121) (lf 1153045214564909264) (lf 3227943))) (node (node (node (lf 110511187435657) (lf 14228185172) (lf 110511187435657) (lf 110511187435657)) (lf 15637733541) (lf 745551) (lf 15906726059)) (node (node (lf 46731190509587) (lf 12080242740) (lf 46731190509587) (lf 46731190509587)) (lf 1450157) (lf 14698602707) (lf 2023651)) (node (node (lf 10537361555) (lf 15301640271) (lf 10537361555) (lf 10537361555)) (lf 12416622745) (lf 53332555767837) (lf 17249067201)) (node (lf 106113677893785) (lf 581699) (lf 15772475619) (lf 3326271)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (lf 11476967587) (lf 125908377215173) (lf 1062977070777794724)) (node (node (lf 647199) (lf 10201194520) (lf 647199) (lf 647199)) (lf 129204227498147) (lf 7315628109) (lf 16980484269)) (node (node (lf 47832446984211) (lf 139650191573046) (lf 47832446984211) (lf 47832446984211)) (lf 12282388627) (lf 52232641470487) (lf 8389615707)) (node (node (lf 1302559) (lf 139653010145376) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 105785658223678075989245982) (lf 3326217))) (node (node (node (lf 11074084997) (lf 3211631) (lf 11074084997) (lf 11074084997)) (lf 11611185285) (lf 127008023060679) (lf 9076870068535266394310)) (node (node (lf 5435957257) (lf 13892812828) (lf 5435957257) (lf 5435957257)) (lf 1062944631225090188) (lf 1958095) (lf 16040911023)) (node (node (lf 7895918115861830975622) (lf 1695939) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 30239992635415) (lf 119311441764553) (lf 8389501021)) (node (lf 12819095707) (lf 106115691372703) (lf 53332690051105) (lf 3195163))) (node (node (node (lf 13745036271621) (lf 12214255623) (lf 13745036271621) (lf 13745036271621)) (lf 10847144912193109417990) (lf 114912455614661) (lf 15638257865)) (node (node (lf 3422724115) (lf 14228488276) (lf 3422724115) (lf 3422724115)) (lf 16040452263) (lf 8265082710607389065360) (lf 1071986469257216176)) (node (node (lf 101715631349897) (lf 116561655005256) (lf 101715631349897) (lf 101715631349897)) (lf 9076653869361651925142) (lf 6241869907) (lf 572024230268092478)) (node (lf 53328528744465) (lf 141300197744817) (lf 9445746397715736690848) (lf 3195179))) (node (node (node (lf 1207006483456303108) (lf 15033491552) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 15637880999) (lf 1695949) (lf 9224444023324234498218)) (node (node (lf 46731190542357) (lf 123157382692916) (lf 46731190542357) (lf 46731190542357)) (lf 12953460881) (lf 51132995625029) (lf 2056403)) (node (node (lf 14698143899) (lf 16913129596) (lf 14698143899) (lf 14698143899)) (lf 16845889707) (lf 68725718556749) (lf 141304224555201)) (node (lf 123708011454621) (lf 1630403) (lf 57731139264549) (lf 3227973)))) (node (node (node (node (lf 1597587) (lf 3244381) (lf 1597587) (lf 1597587)) (lf 8338730055520019054755) (lf 117111747289221) (lf 57731273252903)) (node (node (lf 1302673) (lf 123155503644696) (lf 1302673) (lf 1302673)) (lf 15771984035) (lf 15906480325) (lf 139104127393965)) (node (node (lf 84023517546408279781031942) (lf 12885549120) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3557187621) (lf 47834259308566) (lf 16980599019)) (node (node (lf 6375612447) (lf 138553901154406) (lf 6375612447) (lf 6375612447)) (lf 69823350956079) (lf 140202833862871) (lf 3244303))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (lf 15369281669) (lf 1646665) (lf 9076870068535266164902)) (node (node (lf 2951695242168969035784) (lf 125354795368476) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 7449485359) (lf 53331750363153) (lf 9372022478413690945710)) (node (node (lf 18143619768341) (lf 14362894422) (lf 18143619768341) (lf 18143619768341)) (lf 30239925518358) (lf 119311441666201) (lf 17181942010)) (node (lf 14966841503) (lf 12819292335) (lf 53332622934048) (lf 3244321))) (node (node (node (lf 9739988966106397196292) (lf 1597447) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12282355879) (lf 8560262142083443769540) (lf 1908937)) (node (node (lf 5570224147) (lf 15436447846) (lf 5570224147) (lf 5570224147)) (lf 167129056133136) (lf 5704933395) (lf 1007715)) (node (node (lf 972878685320454294) (lf 138551887888456) (lf 972878685320454294) (lf 972878685320454294)) (lf 106115288719541) (lf 1126021967331868826) (lf 9445881521099734106302)) (node (lf 87046200935750735069642768) (lf 869299194036617376) (lf 7181475939) (lf 3195197))) (node (node (node (lf 112711552868493) (lf 16912449543) (lf 112711552868493) (lf 112711552868493)) (lf 12416491657) (lf 1794255) (lf 1639370194860933196)) (node (node (lf 46731190509573) (lf 139650057355316) (lf 46731190509573) (lf 46731190509573)) (lf 1466419) (lf 50583239802948) (lf 1728691)) (node (node (lf 2214830107) (lf 123159530176596) (lf 2214830107) (lf 2214830107)) (lf 137451705614506) (lf 105181121531399715726917660) (lf 3187075)) (node (lf 123708011454609) (lf 46734412161093) (lf 59930430971941) (lf 3227975))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 286725) (lf 286725)) (lf 2617548835) (lf 55531042086981) (lf 486444291670442020)) (node (node (lf 918820095555379332) (lf 11543969816) (lf 918820095555379332) (lf 918820095555379332)) (lf 1044936279761125512) (lf 1053962173398220994) (lf 139104127639781)) (node (node (lf 1237015) (lf 12214460470) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 118761551708356) (lf 16577781975)) (node (node (lf 3394345040695296950284) (lf 125358687682646) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 8389140533) (lf 69825498701911) (lf 3285391))) (node (node (node (lf 2483101701) (lf 3277151) (lf 2483101701) (lf 2483101701)) (lf 1315106069256880132) (lf 8412670170696942895236) (lf 495453140528414758)) (node (node (lf 1433759) (lf 98966515908636) (lf 1433759) (lf 1433759)) (lf 130303739125925) (lf 663631) (lf 69826438291503)) (node (node (lf 118208171548823) (lf 125357211287616) (lf 118208171548823) (lf 118208171548823)) (lf 12349513906) (lf 9076798002144061571270) (lf 2089211)) (node (lf 6375858207) (lf 11732696719620923834398) (lf 140202699612319) (lf 3227925))) (node (node (node (lf 319495) (lf 10201653272) (lf 319495) (lf 319495)) (lf 8412526040113556504708) (lf 44535120437257) (lf 7047274569)) (node (node (lf 14026940553) (lf 12215222326) (lf 14026940553) (lf 14026940553)) (lf 11879702695) (lf 15101206733) (lf 17248936113)) (node (node (lf 17593863946248) (lf 15436636262) (lf 17593863946248) (lf 17593863946248)) (lf 105015642841239) (lf 1008925627905638600) (lf 69827243663423)) (node (lf 53328528793625) (lf 140200551833775) (lf 141302345490593) (lf 3309861))) (node (node (node (lf 110511187370117) (lf 1105999) (lf 110511187370117) (lf 110511187370117)) (lf 8486322024707295297670) (lf 8560262142083443753096) (lf 7449960547)) (node (node (lf 945853788618670227) (lf 12080144436) (lf 945853788618670227) (lf 945853788618670227)) (lf 12953460911) (lf 14430150867) (lf 679987)) (node (node (lf 1270064574955225115) (lf 14362992726) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 12416639129) (lf 51133398294557) (lf 17249067261)) (node (lf 123705863954585) (lf 1153027619828400288) (lf 15504023779) (lf 3211583)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (lf 6644097059) (lf 117111747322053) (lf 1062977070778040484)) (node (node (lf 385041) (lf 10201096216) (lf 385041) (lf 385041)) (lf 11745468587) (lf 7315529805) (lf 15906676941)) (node (node (lf 47830836387863) (lf 123157516910646) (lf 47830836387863) (lf 47830836387863)) (lf 12148170899) (lf 14497259716) (lf 2056315)) (node (node (lf 87971467575436) (lf 125359358771296) (lf 87971467575436) (lf 87971467575436)) (lf 1423205656265392156) (lf 69825364418591) (lf 3178761))) (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (lf 125905692565667) (lf 98530627489893313900199942) (lf 128108608413863)) (node (node (lf 1187857) (lf 13087506460) (lf 1187857) (lf 1187857)) (lf 1062946280693907620) (lf 1712335) (lf 17114718443)) (node (node (lf 118209782145171) (lf 13423370312) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 9076798002144061472918) (lf 68727732019293)) (node (lf 12819112095) (lf 12953575583) (lf 9371950412022486253726) (lf 3227927))) (node (node (node (lf 1368199) (lf 1409159) (lf 1368199) (lf 1368199)) (lf 56628540203047) (lf 468414498119122952) (lf 15638257893)) (node (node (lf 7674638256168252833928) (lf 13423181896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226795) (lf 123709085524113) (lf 17248886993)) (node (node (lf 119307817394327) (lf 17047249022) (lf 119307817394327) (lf 119307817394327)) (lf 135801968320663) (lf 1008925627771322520) (lf 69827176546366)) (node (lf 53328528777233) (lf 4362592289) (lf 1013431976446263456) (lf 3260711))) (node (node (node (lf 13490069641) (lf 14362001415) (lf 13490069641) (lf 13490069641)) (lf 12416589991) (lf 876623) (lf 16040943787)) (node (node (lf 46732801122323) (lf 13893009460) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766673) (lf 14430134419) (lf 2023635)) (node (node (lf 120407060603027) (lf 15302516836) (lf 120407060603027) (lf 120407060603027)) (lf 12953526425) (lf 68725987057741) (lf 141304358772929)) (node (lf 123705863938201) (lf 680003) (lf 15504007331) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3227987) (lf 1204359) (lf 1204359)) (lf 12013838499) (lf 117111478853765) (lf 1892455)) (node (node (lf 647215) (lf 13892780056) (lf 647215) (lf 647215)) (lf 15772000427) (lf 14027432133) (lf 15906480301)) (node (node (lf 47832447049751) (lf 12885450816) (lf 47832447049751) (lf 47832447049751)) (lf 1466531) (lf 47834326425623) (lf 8523833451)) (node (node (lf 2214846491) (lf 126459138850916) (lf 2214846491) (lf 2214846491)) (lf 35738356211759) (lf 123710025195735) (lf 3260685))) (node (node (node (lf 13221568645) (lf 3244399) (lf 13221568645) (lf 13221568645)) (lf 15369347237) (lf 7896134315035445444742) (lf 9076870068535266394278)) (node (node (lf 3288604689) (lf 116558702215196) (lf 3288604689) (lf 3288604689)) (lf 1062946280693858444) (lf 1712209) (lf 17114718383)) (node (node (lf 7896026205551489900678) (lf 14227767363) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 34638307581975) (lf 119311441764505) (lf 68727664902236)) (node (lf 14966579355) (lf 140200686117047) (lf 53332689952801) (lf 3277083))) (node (node (node (lf 40133315338245) (lf 12214919222) (lf 40133315338245) (lf 40133315338245)) (lf 11745419427) (lf 119310502125765) (lf 15638241481)) (node (node (lf 5570207763) (lf 14362706006) (lf 5570207763) (lf 5570207763)) (lf 16040583343) (lf 1728595) (lf 1153052362329948336)) (node (node (lf 119309428072601) (lf 117661166649416) (lf 119309428072601) (lf 119309428072601)) (lf 9076626847213796245654) (lf 4501428942933745877018) (lf 141304358887615)) (node (lf 53330676293657) (lf 141300197744801) (lf 1153045214162190496) (lf 3178801))) (node (node (node (lf 86321394720901) (lf 15301640199) (lf 86321394720901) (lf 86321394720901)) (lf 12416589989) (lf 1679555) (lf 1941613)) (node (node (lf 29138736029701) (lf 125356405981236) (lf 29138736029701) (lf 29138736029701)) (lf 1581233) (lf 51132995624981) (lf 2056371)) (node (node (lf 14698111123) (lf 17046683727) (lf 14698111123) (lf 14698111123)) (lf 12013887643) (lf 51132995575837) (lf 17248821441)) (node (lf 106113677861009) (lf 1728707) (lf 59930162520133) (lf 3260741)))) (node (node (node (node (lf 1597603) (lf 3277149) (lf 1597603) (lf 1597603)) (lf 1351717) (lf 125908377182341) (lf 61029808365639)) (node (node (lf 1433745) (lf 125354526933016) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 13758931085) (lf 9298226494919463764140)) (node (node (lf 87421443301523) (lf 13893107776) (lf 87421443301523) (lf 87421443301523)) (lf 3557187605) (lf 51682885550102) (lf 16980599003)) (node (node (lf 2080595991) (lf 139653412798566) (lf 2080595991) (lf 2080595991)) (lf 69823350956063) (lf 123710025162911) (lf 3260687))) (node (node (node (lf 882795696314450053) (lf 3252619) (lf 882795696314450053) (lf 882795696314450053)) (lf 99517413499013) (lf 44535120453701) (lf 9076870067985174806694)) (node (node (lf 10805715085) (lf 126454307012636) (lf 10805715085) (lf 10805715085)) (lf 4228243495) (lf 12396576851988690042896) (lf 16040960233)) (node (node (lf 18143619768329) (lf 15033172035) (lf 18143619768329) (lf 18143619768329)) (lf 34088551759894) (lf 123709622493385) (lf 16980590828)) (node (lf 8191210140627843104918) (lf 12819292319) (lf 53332622835744) (lf 3277089))) (node (node (node (lf 9740205138888510980100) (lf 1105987) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 15503581351) (lf 7969930299079227113608) (lf 1925227)) (node (node (lf 3025491222364862709779) (lf 16912842876) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879702701) (lf 6107619411) (lf 1007699)) (node (node (lf 972878684850667656) (lf 139651399532616) (lf 972878684850667656) (lf 972878684850667656)) (lf 12416639157) (lf 53332555817045) (lf 9445881521099733975230)) (node (lf 88521357631641) (lf 1153027620231119024) (lf 6778806307) (lf 3244349))) (node (node (node (lf 95118293049477) (lf 16912539772) (lf 95118293049477) (lf 95118293049477)) (lf 15637880997) (lf 1925327) (lf 1639378441399517260)) (node (node (lf 46732801187861) (lf 105565330604086) (lf 46732801187861) (lf 46732801187861)) (lf 3691421747) (lf 50583239802900) (lf 1126035161941164210)) (node (node (lf 6241361947) (lf 126458065109076) (lf 6241361947) (lf 6241361947)) (lf 137451705614490) (lf 105181121517887267174711324) (lf 3195139)) (node (lf 8264866511433774596240) (lf 55530505183301) (lf 59930162274341) (lf 3260743))))) (node (node (node (node (node (lf 286739) (lf 3244363) (lf 286739) (lf 286739)) (lf 3422855203) (lf 55531042021381) (lf 486445941139210276)) (node (node (lf 918828891648401540) (lf 98966247473176) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044936280432230536) (lf 1679437) (lf 130307900350637)) (node (node (lf 30238247673875) (lf 13893025846) (lf 30238247673875) (lf 30238247673875)) (lf 12282405043) (lf 14497259730) (lf 16577781943)) (node (node (lf 88521223397517) (lf 126458199326806) (lf 88521223397517) (lf 88521223397517)) (lf 8389140509) (lf 53332690001951) (lf 3293443))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (lf 11611185315) (lf 8412670172895966150788) (lf 468430992672604198)) (node (node (lf 1695903) (lf 100066027552796) (lf 1695903) (lf 1695903)) (lf 130303739125901) (lf 647239) (lf 13503516619794991923246)) (node (node (lf 118209782161559) (lf 126456722931776) (lf 118209782161559) (lf 118209782161559)) (lf 101167217918116) (lf 8191327264458147414166) (lf 2056427)) (node (lf 3468267126628559306774) (lf 11732696719070564040734) (lf 140202699579551) (lf 3277077))) (node (node (node (lf 581639) (lf 10469212167) (lf 581639) (lf 581639)) (lf 1368103) (lf 57729796874249) (lf 7047258185)) (node (node (lf 11879587985) (lf 12886310976) (lf 11879587985) (lf 11879587985)) (lf 12819243183) (lf 123709085556881) (lf 17248919785)) (node (node (lf 17593863929864) (lf 16912449603) (lf 17593863929864) (lf 17593863929864)) (lf 100617327796375) (lf 1008925627905638552) (lf 69827243532351)) (node (lf 53330676293663) (lf 140200551833759) (lf 123709622460577) (lf 3326245))) (node (node (node (lf 13490004101) (lf 1695879) (lf 13490004101) (lf 13490004101)) (lf 11879637157) (lf 647245) (lf 4501501009324950700074)) (node (node (lf 29138736029715) (lf 13087703092) (lf 29138736029715) (lf 29138736029715)) (lf 12953460909) (lf 14698586323) (lf 67076786634802)) (node (node (lf 87421711769747) (lf 15033172047) (lf 87421711769747) (lf 87421711769747)) (lf 12953526453) (lf 53332555767885) (lf 141304359002305)) (node (lf 123708011454623) (lf 1597507) (lf 15772459235) (lf 3244351)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (lf 3615787041520735256611) (lf 125907840344261) (lf 1044961022799544484)) (node (node (lf 647185) (lf 13087473688) (lf 647185) (lf 647185)) (lf 129204361732267) (lf 6241755205) (lf 15906676909)) (node (node (lf 47832447000599) (lf 125356540198966) (lf 47832447000599) (lf 47832447000599)) (lf 1499315) (lf 1761367) (lf 8523849851)) (node (node (lf 10537353356) (lf 126458870415456) (lf 10537353356) (lf 10537353356)) (lf 173731159212060) (lf 105784551419033653416149022) (lf 3211529))) (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (lf 125906229436579) (lf 98531217785703672605851654) (lf 135805726941351)) (node (node (lf 2214731785) (lf 109961632350236) (lf 2214731785) (lf 2214731785)) (lf 8707655931444491223180) (lf 1695943) (lf 16040943791)) (node (node (lf 118209782210711) (lf 1695811) (lf 118209782210711) (lf 118209782210711)) (lf 34638307680295) (lf 9076798001593970114710) (lf 8389615725)) (node (lf 14966595743) (lf 17114341567) (lf 1843297) (lf 3277079))) (node (node (node (lf 1630343) (lf 12080021511) (lf 1630343) (lf 1630343)) (lf 10846928735012479320070) (lf 468418346611163144) (lf 15638257865)) (node (node (lf 1204243) (lf 1409103) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 14027399313) (lf 1153052362330144976)) (node (node (lf 101715094462601) (lf 13422420040) (lf 101715094462601) (lf 101715094462601)) (lf 7010591510958326464662) (lf 1794139) (lf 69827176415294)) (node (lf 53330676293661) (lf 35738289045536) (lf 1153045214564909216) (lf 3309863))) (node (node (node (lf 13490135177) (lf 14362402902) (lf 13490135177) (lf 13490135177)) (lf 11879637129) (lf 876635) (lf 15772442795)) (node (node (lf 15944596496389) (lf 116560312827956) (lf 15944596496389) (lf 15944596496389)) (lf 12953460909) (lf 14698569875) (lf 2023603)) (node (node (lf 14698127515) (lf 15436734566) (lf 14698127515) (lf 14698127515)) (lf 864792845495992472) (lf 53332555702301) (lf 17249050849)) (node (lf 106113677893777) (lf 811075) (lf 15772442787) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3277139) (lf 1335431) (lf 1335431)) (lf 11476983971) (lf 125907571875973) (lf 61029942616135)) (node (node (lf 9961593105864873607174) (lf 116558433779736) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452195) (lf 15906513101) (lf 139104127590573)) (node (node (lf 84022336846697872777953286) (lf 13087801408) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1466515) (lf 51682885648454) (lf 8523833435)) (node (node (lf 2214846487) (lf 138553766936676) (lf 2214846487) (lf 2214846487)) (lf 35738356211743) (lf 140202833862875) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (lf 12148056197) (lf 8486430125394151096454) (lf 8781695141208057757862)) (node (node (lf 5436088337) (lf 117658213859356) (lf 5436088337) (lf 5436088337)) (lf 1433647) (lf 53331750395977) (lf 140203773485287)) (node (node (lf 7896026205551422750854) (lf 14228676692) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34088551858214) (lf 123709622509769) (lf 140754468946156)) (node (lf 12819095703) (lf 140200686117039) (lf 53332622934096) (lf 3326235))) (node (node (node (lf 40133852209157) (lf 12885426183) (lf 40133852209157) (lf 40133852209157)) (lf 12282290339) (lf 128107668906183) (lf 1908965)) (node (node (lf 1812127763) (lf 15033794656) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 5839167571) (lf 1153052362061512880)) (node (node (lf 828750302635278472) (lf 123158724870216) (lf 828750302635278472) (lf 828750302635278472)) (lf 9076653869361651826838) (lf 14967070931) (lf 140204578824415)) (node (lf 53330676293649) (lf 141300197695649) (lf 1859683) (lf 3211569))) (node (node (node (lf 95117487743109) (lf 15301927012) (lf 95117487743109) (lf 95117487743109)) (lf 11879620745) (lf 1794253) (lf 68726792478821)) (node (node (lf 46730922074117) (lf 126455917625396) (lf 46730922074117) (lf 46730922074117)) (lf 1450129) (lf 46734814781461) (lf 1859795)) (node (node (lf 981871590655615122) (lf 17047347326) (lf 981871590655615122) (lf 981871590655615122)) (lf 16845725851) (lf 68725718556701) (lf 1157564759124213952)) (node (lf 123705863905425) (lf 1859779) (lf 59930162520101) (lf 3162439)))) (node (node (node (node (lf 873787397950718084) (lf 3162463) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894275619) (lf 8412670172896167502018) (lf 61029808365607)) (node (node (lf 1695889) (lf 126454038577176) (lf 1695889) (lf 1695889)) (lf 97318390292621) (lf 15906480269) (lf 1957999)) (node (node (lf 100615582834835) (lf 116561118134336) (lf 100615582834835) (lf 100615582834835)) (lf 3557072917) (lf 122610110881991) (lf 2072827)) (node (node (lf 6375596059) (lf 139654889193596) (lf 6375596059) (lf 6375596059)) (lf 69823216672815) (lf 140202833862815) (lf 3293455))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (lf 125906229502117) (lf 40136939708425) (lf 1908841)) (node (node (lf 14026940557) (lf 138548935098396) (lf 14026940557) (lf 14026940557)) (lf 7449468967) (lf 123709085556937) (lf 17248936173)) (node (node (lf 18143619751945) (lf 15033983072) (lf 18143619751945) (lf 18143619751945)) (lf 279253416822489110) (lf 123709622493337) (lf 17181941996)) (node (lf 1318945) (lf 17114325175) (lf 53332488618016) (lf 3178789))) (node (node (node (lf 84122371432581) (lf 1597575) (lf 84122371432581) (lf 84122371432581)) (lf 15503646887) (lf 8560226109437932765320) (lf 7449976939)) (node (node (lf 10403111059) (lf 17047060606) (lf 10403111059) (lf 10403111059)) (lf 106114751783085) (lf 5839151123) (lf 1007667)) (node (node (lf 7969822190145161576584) (lf 14227767375) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107974297) (lf 68725987057755) (lf 9445881521099197104318)) (node (lf 106113677910173) (lf 1153027620231119008) (lf 7181492323) (lf 3277117))) (node (node (node (lf 112710479093893) (lf 17046683655) (lf 112710479093893) (lf 112710479093893)) (lf 828759099600830600) (lf 1794243) (lf 15906726117)) (node (node (lf 46732801122309) (lf 12214362166) (lf 46732801122309) (lf 46732801122309)) (lf 3557187619) (lf 46734747664404) (lf 17114783975)) (node (node (lf 2214830101) (lf 138552693194836) (lf 2214830101) (lf 2214830101)) (lf 137451705548954) (lf 1826911) (lf 3227907)) (node (lf 8265006124671624773776) (lf 55531042054213) (lf 486445941139456068) (lf 3293511))))) (node (node (node (node (node (lf 548883) (lf 3260747) (lf 548883) (lf 548883)) (lf 6644080675) (lf 97926090784102505085681668) (lf 130307497435301)) (node (node (lf 918828892453707908) (lf 100065759117336) (lf 918828892453707908) (lf 918828892453707908)) (lf 1044936280432214152) (lf 5436448837) (lf 139104127639725)) (node (node (lf 47830433718291) (lf 116560447045686) (lf 47830433718291) (lf 47830433718291)) (lf 1482931) (lf 118761551708356) (lf 16577650871)) (node (node (lf 87971467575436) (lf 138552827412566) (lf 87971467575436) (lf 87971467575436)) (lf 8389042205) (lf 69825498701855) (lf 3326211))) (node (node (node (lf 4630618117) (lf 3342687) (lf 4630618117) (lf 4630618117)) (lf 12148056227) (lf 1630279) (lf 495453140528185382)) (node (node (lf 1695919) (lf 105563585773596) (lf 1695919) (lf 1695919)) (lf 130303739076749) (lf 778319) (lf 13503584176538449985582)) (node (node (lf 100615985488019) (lf 138551351017536) (lf 100615985488019) (lf 100615985488019)) (lf 12148162724) (lf 9076798002144061571222) (lf 2056411)) (node (lf 10805829787) (lf 12953575607) (lf 8265145767599913156766) (lf 3326229))) (node (node (node (lf 1122439) (lf 10470088732) (lf 1122439) (lf 1122439)) (lf 30239724199971) (lf 468418346611163204) (lf 15638257893)) (node (node (lf 14027071633) (lf 1409091) (lf 14027071633) (lf 14027071633)) (lf 16040468655) (lf 14027432081) (lf 17248919761)) (node (node (lf 88520954929289) (lf 16913031292) (lf 88520954929289) (lf 88520954929289)) (lf 105015642742935) (lf 977398781112287384) (lf 69826438225983)) (node (lf 35736342732825) (lf 9371810785588483047582) (lf 141302345441441) (lf 3211559))) (node (node (node (lf 10268844169) (lf 14227767303) (lf 10268844169) (lf 10268844169)) (lf 11208532105) (lf 745549) (lf 16040960235)) (node (node (lf 46730922074131) (lf 109963242962996) (lf 46730922074131) (lf 46730922074131)) (lf 11879686289) (lf 14295916691) (lf 2056439)) (node (node (lf 10671595675) (lf 15034081376) (lf 10671595675) (lf 10671595675)) (lf 106115288703129) (lf 68725987057749) (lf 17249067233)) (node (lf 88521223381137) (lf 565315) (lf 15369789603) (lf 3277119)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (lf 11208532131) (lf 112713432342661) (lf 1062975421309026468)) (node (node (lf 385055) (lf 109961363914776) (lf 385055) (lf 385055)) (lf 11611234467) (lf 7315497029) (lf 16980484301)) (node (node (lf 30238650327059) (lf 138550679928886) (lf 30238650327059) (lf 30238650327059)) (lf 12282388643) (lf 52232641470535) (lf 8389615723)) (node (node (lf 10738704524) (lf 138553498501216) (lf 10738704524) (lf 10738704524)) (lf 173731159113756) (lf 105785658228184424664121374) (lf 3227913))) (node (node (node (lf 9463472261) (lf 3309933) (lf 9463472261) (lf 9463472261)) (lf 12148121765) (lf 98531217821735768159698950) (lf 131407143297191)) (node (node (lf 3288473609) (lf 10469629980) (lf 3288473609) (lf 3288473609)) (lf 1062946280693907596) (lf 1827023) (lf 17114718439)) (node (node (lf 6715326495144419672198) (lf 1597519) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638307680279) (lf 123709622509781) (lf 8389615709)) (node (lf 10671579287) (lf 106115691372719) (lf 53332690051153) (lf 3326231))) (node (node (node (lf 1122313) (lf 12080701492) (lf 1122313) (lf 1122313)) (lf 10847144907794593103878) (lf 468418346611146760) (lf 1908967)) (node (node (lf 1543675923) (lf 1695916) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 15101206673) (lf 1153052362330144944)) (node (node (lf 119307280507017) (lf 13893173320) (lf 119307280507017) (lf 119307280507017)) (lf 9076653869361651925158) (lf 6376104027) (lf 69826371108926)) (node (lf 35736342700049) (lf 141300197744825) (lf 1153045214564843680) (lf 3326247))) (node (node (node (lf 7379382255801213173892) (lf 15033171975) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12416508041) (lf 12175328519692063703106) (lf 16846250155)) (node (node (lf 29139004497941) (lf 117659824472116) (lf 29139004497941) (lf 29139004497941)) (lf 11879686289) (lf 1744981) (lf 2056419)) (node (node (lf 10671579283) (lf 16912449615) (lf 10671579283) (lf 10671579283)) (lf 12819194011) (lf 68725987057693) (lf 17249050817)) (node (lf 123705863938193) (lf 1614019) (lf 1876069) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 3342675) (lf 1335443) (lf 1335443)) (lf 12013854883) (lf 125908377247941) (lf 61029942616103)) (node (node (lf 1187975) (lf 117657945423896) (lf 1187975) (lf 1187975)) (lf 15772016811) (lf 14027432077) (lf 130307497500845)) (node (node (lf 84023517438318590189256710) (lf 109964048269376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1482805) (lf 51682885648406) (lf 17114833147)) (node (node (lf 4228128799) (lf 139653278580836) (lf 4228128799) (lf 4228128799)) (lf 69823350956087) (lf 123710025195679) (lf 3211535))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (lf 15369412773) (lf 8486466157489704943750) (lf 9076843046387410583718)) (node (node (lf 5436219409) (lf 123155772080156) (lf 5436219409) (lf 5436219409)) (lf 3288719399) (lf 53331750395921) (lf 140203773452463)) (node (node (lf 1253401) (lf 14362001475) (lf 1253401) (lf 1253401)) (lf 34088551858198) (lf 123709622509721) (lf 140754468946156)) (node (lf 14966579351) (lf 140200686117023) (lf 436900847076114464) (lf 3178785))) (node (node (node (lf 40133852274697) (lf 12886007872) (lf 40133852274697) (lf 40133852274697)) (lf 15503515811) (lf 128107668906181) (lf 15638241481)) (node (node (lf 3422740499) (lf 15302230116) (lf 3422740499) (lf 3422740499)) (lf 1450033) (lf 6107603027) (lf 1153051262549885104)) (node (node (lf 972865490711134344) (lf 125357748158536) (lf 972865490711134344) (lf 972865490711134344)) (lf 9076653868811560468630) (lf 14967070875) (lf 9445881521099734106334)) (node (lf 87045020344130017658339344) (lf 141300197630113) (lf 6913040483) (lf 3326257))) (node (node (node (lf 95118293082253) (lf 15436144742) (lf 95118293082253) (lf 95118293082253)) (lf 15637815461) (lf 1925325) (lf 68726792429645)) (node (node (lf 46732801155093) (lf 138550545711156) (lf 46732801155093) (lf 46732801155093)) (lf 12953460881) (lf 51132995510293) (lf 1859763)) (node (node (lf 1286173) (lf 117661971955796) (lf 1286173) (lf 1286173)) (lf 104465551409306) (lf 105180088500219139439820828) (lf 3162371)) (node (lf 123708011454617) (lf 1613893) (lf 55531981545509) (lf 3211591)))) (node (node (node (node (lf 1089541) (lf 3211615) (lf 1089541) (lf 1089541)) (lf 55528894275589) (lf 7822338331541218279556) (lf 61029808136231)) (node (node (lf 1302663) (lf 138548666662936) (lf 1302663) (lf 1302663)) (lf 130304007577771) (lf 1062963875027648652) (lf 69826438324327)) (node (node (lf 118207768879251) (lf 117660629778496) (lf 118207768879251) (lf 118207768879251)) (lf 29140413874196) (lf 135804653084887) (lf 17114816747)) (node (lf 4228112407) (lf 69823216672799) (lf 140202699612375) (lf 3326223))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (lf 125905692565637) (lf 44535120453641) (lf 7047274597)) (node (node (lf 10805715081) (lf 139648446742556) (lf 10805715081) (lf 10805715081)) (lf 7449600047) (lf 14027432137) (lf 17248936169)) (node (node (lf 17593863946260) (lf 15301640259) (lf 17593863946260) (lf 17593863946260)) (lf 101717107957927) (lf 119311307448473) (lf 2089087)) (node (lf 18144022470681) (lf 17114325167) (lf 141302345490641) (lf 3227941))) (node (node (node (lf 9731907717) (lf 13422878792) (lf 9731907717) (lf 9731907717)) (lf 127005875298467) (lf 8560262138234951729288) (lf 7315742819)) (node (node (lf 12013756563) (lf 100067638165556) (lf 12013756563) (lf 12013756563)) (lf 12953460911) (lf 6107586579) (lf 811091)) (node (node (lf 972878685320454280) (lf 14228774996) (lf 972878685320454280) (lf 972878685320454280)) (lf 12953526455) (lf 53332555816989) (lf 9445881518900173848766)) (node (lf 123705863954589) (lf 1153027620231053472) (lf 7181459491) (lf 3309885))) (node (node (node (lf 112711552835717) (lf 17046757502) (lf 112711552835717) (lf 112711552835717)) (lf 1044936280432230564) (lf 1925315) (lf 16980484331)) (node (node (lf 83417800140907063963435012) (lf 13087719478) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187603) (lf 50583239688212) (lf 17114783959)) (node (node (lf 6241394717) (lf 139652204838996) (lf 6241394717) (lf 6241394717)) (lf 137450900242586) (lf 53332690034775) (lf 3252619)) (node (lf 8265006124671624741008) (lf 46734143692805) (lf 486445941139456036) (lf 3342663))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16e24cfc4110a05 0xcda4d0c55f0afe 0xe544d1c5170dc6 0x14624d2c1130b0a) (w 0x11fc00e49a7821a 0x193c12e828488ff 0x89c11a801c9353 0x7bc0ef80a89357)) (q (w 0x26be1b782ae935b 0xb643ca883d0fa5 0xba436749b1812a 0x26d61e080a89367) (w 0x1e1a4dbc0c30501 0x1b523c3c0090f12 0x98a4dcc4cf05ea 0x26ee1428287041e))) (q (q (w 0x20124dec1f307c5 0x24237877d1076 0x270617d831e937f 0x1a2439b49c39202) (w 0x271e0818336938b 0x1df6004877f0ef9 0x2543bd883f0f2d 0x30c36b477f8012)) (q (w 0x272632a82f5050e 0xf6a4e5c4ed0df5 0x1dc15949cd86ca 0xc924e8c2f5139f) (w 0x8f430549d3846e 0x19c4dd49d58d1a 0xdac1db82f30152 0x275e271852c9377)))) (q (q (q (w 0x98a4ecc1a70151 0x5bc00e49db842a 0x277e03b80ca93bb 0x255a4f0c56f0b71) (w 0x1e243cf49e38caa 0xda41944789812a 0x27961b781868f3f 0x279e31186e10671)) (q (w 0x1e2a4f4c16706f5 0x25402d8795107a 0x27b6027814293d7 0x27be17981e107c1) (w 0x27c626a857509f5 0xc824ddc3b31375 0x139c28249f3860e 0x27de271852293eb))) (q (q (w 0xbbc15980bd0dad 0xc4400e49f98d1a 0x27f62be874893f7 0x4ba4ffc5830b71) (w 0x72500c1af01ba 0x16e2501c30b0612 0x1422502c569039a 0xc2c1914a078836)) (q (w 0x282e27185289413 0x141a506c7170e6d 0x20fc4014a0f87ee 0x284604a846f0f2e) (w 0x1f2a509c1b302e9 0xbcc36a47cb906a 0xda411b8282942b 0x14fc0ad4a178cae))))) (q (q (q (q (w 0x15040fb815c9433 0x24ac42f89aa9437 0x287627380e29357 0x287e434895f0151) (w 0x1802510c6f50a05 0x1182511c5d70c7e 0x24d400e4a258992 0x28a601284fe944f)) (q (w 0x28ae1b4836b11c1 0x1cea516c22f11ad 0xb9413e4a2f8de6 0x20fc3e84a3186d6) (w 0x28ce2b484fe8fa3 0x28d611986570501 0x231251bc4d309f9 0x1ec251cc2e905e6))) (q (q (w 0x1bfc29347b1907e 0x28f626486d69477 0x1b5a51fc1e302b9 0x13f2520c4c90ee6) (w 0x124c2124a4389aa 0x1412522c46108be 0x89c1904a4789ca 0x292e1b483229493)) (q (w 0x83c1214a4d9406 0x23b2527c287050a 0xb7c0544a519466 0x280c52588e694a7) (w 0x12ac25684609497 0xb7c12c828494ab 0x29661d7834c94af 0xb1452dc1ab0151)))) (q (q (q (w 0x24ac18b8a4a94bb 0xc3c1a64a4b90be 0x1bb41aa4a5f84aa 0x96452c83af06ab) (w 0x29861d580a894b3 0xaa4155849d0105 0x2996182832094c7 0x241a533c2fb0669)) (q (w 0xfc422f4a699382 0x29b600e8a6b87de 0x29be1d987010eb1 0x28fe4908541147d) (w 0x1964538ca39050d 0x23ea539c8e1045e 0x29de12c8a759382 0xa1251fca33147d))) (q (q (w 0x28fc05482db14ee 0x28fe53988571236 0x28fe51f8a191239 0x29ce12a830f06a5) (w 0xa0251fc659147d 0x89416d825384a6 0x29e6208860c94ef 0xc8a53dca751455)) (q (w 0x29fe5018a7d86ca 0x295c540c9c1110d 0x2a16373837a9507 0xd7c5404a8786a2) (w 0x24d4519893c9513 0x14fc52888f09517 0x1c0c2944a518a82 0x20d43fd4a8d8862)))))) (q (q (q (q (q (w 0x2a3e32c88e68ff7 0x120a548c6af0eb1 0xba451e4a938ab2 0x9741414a3d8d22) (w 0x1c041e28350952b 0x8bc1748286952f 0x2a6e1cb874a9533 0x2a7617486910dad)) (q (w 0x182254fc6950c15 0x8a41414aa18bc6 0x2a9616580a89547 0x2a9e18a83130039) (w 0xe441bd4aa986f6 0xba411982869557 0x2abe1c188da955b 0x2a2558c383113d))) (q (q (w 0xe9c1a84ab384b2 0xa141078286956b 0xed41db80a8956f 0x23b452188ee9573) (w 0x13242a085d29577 0x7a40aa4abd83d6 0x227c38e8aa8957f 0x22341e683830722)) (q (w 0x1c6c2414aa99086 0x2b0e37a85049583 0xd32562c53f02ad 0xaa2563c2590772) (w 0xef41a84ac9844a 0x2b3616d80a89597 0x2b3e1c08a5102b5 0xdec1bf81ab1549)))) (q (q (q (w 0x22cc52188b4954b 0x56c568c53f0a72 0x1db451e4acf959e 0xb6c1458a6304f6) (w 0x2a940d381fd0152 0x1c7446088eb0792 0x55c472884f154e 0xe04528838511ee)) (q (w 0x69c5524a3d959e 0x228c4e088a494a3 0x28f65678363147a 0x2942531c5830e99) (w 0x2b3e0fe89270e3a 0x1c744c78a3312f9 0x2a414583a906f2 0x2a9a567cacf03c2))) (q (q (w 0x150429f8acf1516 0x28644684a8b82b6 0x231450d88d51466 0xea45304a8b9516) (w 0x28fc17283d914c3 0x28e43b783e2947f 0x2a2c51f88c511b6 0x19643b78a9c947f)) (q (w 0x12ac467891b12e2 0x40c51e8387147e 0x9401080230156 0xa1251fc01f009e) (w 0x215c42582e50cb2 0x40c51e8a3f0096 0x9401080230156 0x23b251fc01f009e))))) (q (q (q (q (w 0x286c4788a331432 0x94010810311c2 0x14e455d4a1b809e 0x286a54ec53f1517) (w 0x2ac0818a3d147e 0x13c01280210046 0xdac53d4a1b803e 0x40c51e8a1b06c6)) (q (w 0x9401080230156 0x229250dc01f009e 0x7844e080a914b2 0xdac458884702ba) (w 0x940278ad1114e 0x40c05580230042 0x7c51e8a1b1146 0x8c0108025009e))) (q (q (w 0x29aa50dc1030156 0x27044844a3d8cb2 0x14e429f8a691486 0x59c1dd8a86947f) (w 0x290c4b14a69861a 0x2b1c5348a1f0152 0x14fc29c8a3f061a 0x290c4364a7b82b6)) (q (w 0x14fc29c8abb90d2 0x267253dca7b02b6 0x55a567c71d0e46 0x138c2824ad183d6) (w 0x2b26564801c95a7 0xe441cb8acf06f5 0x2b5e147837e95ab 0x29da56cc1db02ad)))) (q (q (q (w 0xdfc0b4801d0cb2 0x243c461871d0516 0x2a451e89c1154e 0x196452a4a3d95b2) (w 0xe0c53d8363147a 0x28f44e08852947b 0x28f653d8363147e 0xf3251fc56709fd)) (q (w 0x2b4450d4a558722 0xde253dc04f0206 0x5a400e829514aa 0x23ac0ed8aa50152) (w 0x1c74472884f154e 0x6145644a5582ae 0x89410c4ac982d2 0xddc377801d059e))) (q (q (w 0xa2c5648aa5143a 0x2b140ed80a905b6 0x23dc51f88c111da 0x2a9c53d88f114aa) (w 0x28f442788eb11ca 0x2ac05680af0206 0x13c01280210046 0x27ea52aca1b003e)) (q (w 0x2a7452a49fb861e 0x94027801f147a 0x40c05580230042 0x1bfc3ad4a3d9436) (w 0xdac53a4a558b32 0x13c0ad8a7586c6 0x29ee08180230042 0x7a448e8a43123d))))))) (q (q (q (q (q (q (w 0x26d61df89b4953b 0x55256cca431271 0x29ec29c853f153a 0x13c01280210206) (w 0x29d6011802114ea 0x7a45628a8b02b9 0x28f453a8a2b11c2 0x84012804f1436)) (q (w 0xa2c5644a1b8206 0x76c55280a905b6 0x232c38e8155154e 0x217c4a7838312b2) (w 0xd8c4e14a3d9256 0x270e1c088ad147a 0xdec1ec828b13b1 0x232c38e82e506f2))) (q (q (w 0x2a9c530838712b2 0xdac42f894f1256 0x2afc45649d9922e 0x270c48b836b13b2) (w 0x13c00f8a1b11ce 0x14c05580230042 0x8bc4f949c38206 0x286e380835093b3)) (q (w 0x293251ecad91499 0x14e450c8a3d126a 0x14e455d836902b6 0x13c00f8a1902b6) (w 0xda40818021004a 0x14c00f8a4b1386 0xa940c549359386 0x28661dc83789387)))) (q (q (q (w 0x2a414589c1110e 0x2a9c38e8aa902ce 0x22041c1889f1106 0x224c421888d0702) (w 0x292e401846e947b 0x220c526c22f064d 0x280e421888d1406 0x221253ac5e70c15)) (q (w 0x2b40578a3d1406 0x7c01080230156 0x2a2501c051126a 0x10c429649dd93ba) (w 0xec40dc8263147b 0x290c0ee889707b2 0x2adc1428a830152 0x98a53dc8931086))) (q (q (w 0x225c53d87070e06 0xa145418a43146e 0x28de42182e5156e 0x2a2506c7651419) (w 0x139c54180e302ca 0x22341728ab7003a 0x277253dc8931086 0xde41bd828b051e)) (q (w 0x220c5538a610e3a 0x22244498843111a 0x24d400f80ab1406 0x223453f49dd80a2) (w 0xe1c4428a7f9086 0x29ec51b88949507 0x221454188811106 0x22244ee889f1512))))) (q (q (q (q (w 0x40c029888f1406 0x9401080230156 0x24d4442801f009e 0x104430449dd80a2) (w 0x27744fd8a80946f 0x1964421888d110a 0x14c447801f0042 0x14e0118051126a)) (q (w 0x14a4eec2cf0509 0x7c501888914fe 0x2862028c051126a 0xeec1bd40538516) (w 0x14c054893582ce 0x280e269852693f7 0x2b4250cc69f0e91 0xb6c13e4a7b8a82))) (q (q (w 0x7a40f5892094ff 0x1acc17086d49503 0x2a2636e874c9507 0x2a2e22580b1088d) (w 0x16a254ec4d50a2d 0x17f2554c1b30aae 0xf3255dc65d0cc6 0x2b0255fc0af015a)) (q (w 0x1cf439c867f0d1e 0x10dc32884329583 0x2b2641f877a958b 0x44412582490efd) (w 0x17fa088c337066a 0x20042374ad98bae 0xb1c05447798ef2 0x13340544adb818a)))) (q (q (q (w 0x2b7e1b583e095bb 0x1b5a529c2f714a5 0x1c5c5484ae18cb2 0x2b8e37787589523) (w 0x2b96357825d0c65 0x2b9e031841308bd 0x2ba633e85e50c11 0x148a575c2e10151)) (q (w 0x1d62576c59309d2 0x48c2934aef875a 0x8e420d860c95e3 0x1044324860c95e7) (w 0x13942844af58bc6 0x2be620b850295ef 0x2bee11f822b0039 0x1f9a57ec0c50151))) (q (q (w 0x2b7a57fc79b106a 0xdea56fc1f305e2 0x5d2580c30d074e 0xde41bb8727035e) (w 0x10402183389607 0x2c1e0928352960b 0x17fa584c2930561 0x40c09f4b0b8db2)) (q (w 0x2c3e04082b2961b 0x201a588c2450c49 0x206c3c1c46f0f06 0x2c4e3b68990900f) (w 0x9f258ac255069d 0x3dc18f4b17828e 0x4941b183509633 0x2c7607b84fc9637)))))) (q (q (q (q (q (w 0x182a58fc081031d 0x195c3054b218c96 0x2c961fb84fe9647 0x290a593c3fd09fd) (w 0x1b7c27e4b2987fa 0x15a45934b2b8c02 0x4fa597c0fb165b 0x16c409f4b3183a6)) (q (w 0x2cd62eb85fc9667 0x11ba59bc4d509f1 0x4ac1a94805900a 0x8f611e83269673) (w 0x2cee11b83650641 0xd3a59ec4d509f5 0x1a645874b3f84ba 0x2d0e092815a9683))) (q (q (w 0x2525a2c5d70c41 0x7242de47978f2e 0xbac16e80a8968f 0x2d2e21486249693) (w 0x120a5a6c10d066d 0x13ea5a7c7250e4e 0x2cd25a8c31f0dc6 0x4143bf4b3587fa)) (q (w 0x1b6c27d4b538212 0x2d5e2b384fa96ab 0x9f25acc06d08bd 0x51418f804f0436) (w 0x2d7607b814496b7 0x2d7e19286f90a0d 0xc9a5b0c7251601 0xb3c52d4b63860e)))) (q (q (q (w 0x113252dc35306a2 0x14c42824b658972 0x1bac2814b6789c6 0x2dae17d833896d3) (w 0x24a25b6c6730e75 0x202c2374b6f8706 0x2dc61b283289017 0x142428584e30a91)) (q (w 0x14ac27485a896e7 0xd7c52c4b758a52 0x1bf42f586fa94b3 0x1bf4357863096ef) (w 0x1ccc18e8b0a96f3 0x1e3a585c56716ae 0x40c28c478f9076 0x2df6036828496f7))) (q (q (w 0x2dfe07b80fb03ad 0x223f8c83b0fe1 0x63a3bbc83d0eee 0x1d325c0c07703ce) (w 0x15fc28a4b838e1a 0x1ac1424b8589b6 0x5a40c44b8785ea 0x8c45c5c01d1713)) (q (w 0xa3c10c4b8d844a 0x89414782a8971f 0x2e4e335829a9723 0x2e562f185e50d71) (w 0x2e5e081857d0a4d 0x149a5ccc5e316f1 0x194c3044b9b8206 0x96c35b8632973b))))) (q (q (q (q (w 0x2e7e26a85188d6f 0xdea5d0c6db09f1 0xeb41f04ba3861a 0x12c425586d4974b) (w 0x19f42f2860a974f 0xf8a5d5c6551753 0x3ec59e4bad86d6 0x1d7c373875c975f)) (q (w 0x1d7e03380ca8ebb 0x2ec626a84290a31 0x2a25d9c2f107c5 0x2a21e2c3c3078a) (w 0x27f25dac3b1075e 0x40c28b4bb78d3a 0x2eee12c834e9773 0x86c5dec6550c21))) (q (q (w 0xd3c0908ab2977f 0xe9c1ec4ab386a2 0x2f0e08f85269783 0x13d636f84f50c01) (w 0x1cb42f9c5f30dc9 0xc7427a8b0b09f2 0x2f1636d87329617 0x270427f84fb0bf6)) (q (w 0x120a585c2fb1616 0x13c2304bc78e4a 0x2f2e03580ca9793 0x1b525e6c1bd07bd) (w 0xf7a5e7c64d0d5e 0xe1c4504bd1875a 0x2f561c883de97a7 0x2982212c3ef0849)))) (q (q (q (w 0x2f5e1c88b8310fe 0x277a5ecc077030d 0x19cc39949df899a 0xdda5eec2b317b7) (w 0x2de21bec37d0de6 0xaca571c6af15c6 0x1e6a5efc21b0ce6 0x2bfc04a479b906a)) (q (w 0xf625f0c3a315ff 0xa740c34be386d6 0x5625f2c16706fa 0x10c42954be78206) (w 0x1bac2954be98e06 0x2f6c15745258a4a 0x195458589228a57 0x8cc3084bdb8c7a))) (q (q (w 0x20f43db4beb8d1a 0x1ede04a81d70f2a 0x2fb62da843b0a29 0xcd403382450509) (w 0xf641c88a610caa 0x2e4c3ac4bef86d6 0xdf41bd86ed0626 0xb8c3b48a5302ce)) (q (w 0x13e25f8c723075a 0x16245084bf389ea 0x2f9c19b4bf58b16 0x2fde1d6875c97cf) (w 0x2f425fcc06702a9 0x1a343084bf197e2 0x2ff61af83d897f7 0x1d625ffc0f716a1)))))))) (q (q (q (q (q (q (q (w 0xa4c1bc4c018d56 0x30161868c038e4a 0xd32603c3a717f9 0x302618680490096) (w 0xe1c4534c0b8152 0x21fc3808356981b 0x1d6a607c0490096 0x4b41a84c118de6)) (q (w 0xd7c1ed4c138e0e 0xd841ec4c15874e 0x30662be8522982f 0x20415586810905) (w 0x6240c7816d06de 0x30765c080a89837 0x246c48a8b8d1835 0x159c60dca8110ae))) (q (q (w 0x62c1b782a8983f 0x1b5416980a89843 0x1b40c484d102ce 0x215c48d8bdb0502) (w 0xbec4908335048a 0x308404080770722 0x307c42b8915171a 0x1ccc33986d297b7)) (q (w 0x12cc49482d30e1a 0x6ac2de89b50152 0x24845ed81bd03ce 0x2f6e60f88571236) (w 0x2f6e5ed85ad1835 0x1874492864f0c69 0x10cc26a86e50baa 0x215c48d8915123e)))) (q (q (q (w 0x18ca60dc69d048a 0x1b2c38185270dea 0x14dc29285cb086a 0x215c48d89151836) (w 0x172a365c69d048a 0x20c260dc5410992 0x11bc3528803107e 0x15f460d86ca9063)) (q (w 0x1dd45c089b48d97 0x306e42b891b0e52 0x2e0c3a581030d95 0x1c3417d8335066e) (w 0x1d9c1c888fb1252 0x1b2e47d8bdb1836 0x7ac0f389b50ee9 0x215c48d87290d96))) (q (q (w 0xdfa365c8fb17b6 0xa7403d8aa7169e 0x6ac0d8818b0102 0x2f6e17380a8969f) (w 0x28e43654b4f969e 0x277e03489de8d97 0x59c08d84ed01c5 0x2a9c054801d0906)) (q (w 0x1ec145828f0526 0x306e15982ab161e 0x306a60fc72506f1 0xdf260dc2b300ee) (w 0x1a04241816d1386 0x2e3460d49c38d26 0x246c48a89c39386 0x5b45e34c1b90ae))))) (q (q (q (q (w 0xa94553837d06f2 0x1ab43384bc780f6 0x309614783789847 0x1bdc37686b71249) (w 0xde4494863d0c7e 0x248c385870d1616 0xaa43398afb0e66 0xdf40c28169055e)) (q (w 0x76c2b380a90516 0x245460d8a8103ce 0x2b3235bc8571236 0x1adc5f28afb85de) (w 0x2b325f2c91b10ae 0x1adc5f280c503b6 0x23ec365891b10ae 0x11bc34f824e8d6f))) (q (q (w 0x20ec41f87c91006 0x15c42c68821103e 0x1b2e15e82030ac2 0xdbc1b882931525) (w 0x13ec33984d30556 0x159c36543718e66 0x1d2c5c1857d06e2 0x1dc4da89290e1a)) (q (w 0x42410d8c210102 0x2d3419a83371382 0x2464489891510aa 0x3dc17d88571236) (w 0x2d6a1b8c8890722 0x3dc17d8335048a 0xe444448371037a 0xdc41628b4e86e3)))) (q (q (q (w 0xdc642b891b122a 0x2a9c0b4872706f5 0xa4c03d801d0906 0xaac58782b3051e) (w 0x2a4e0408bc69007 0x2a9e2b38bc516ad 0x63c14589ad1242 0x200c3398a930552)) (q (w 0x246c48a89c10436 0xba444480f710ae 0x14d42e4437186e2 0xdc2566c5990992) (w 0x23ec18b86b706da 0xeec60e4371981a 0x245460689c30772 0x1ade1b888571236))) (q (q (w 0xa2c24180810a55 0x2a438587270e4a 0x79c0ed856713f6 0x215c48d89151502) (w 0x1adc1b88c0d061a 0x20f441586788a57 0x63a35bc46f1002 0xeec054880180ee)) (q (w 0xdc442b891b0772 0x200c549818e9057 0x120c0b683769387 0x270c0c780810542) (w 0xd42540c30d180a 0x20ac5404b4f8256 0x246c48a8387114e 0x2f72415c37110ae)))))) (q (q (q (q (q (w 0x24842b38bff0436 0x2a44d6870d0176 0x246c1de83b91252 0xe1c453837110ae) (w 0x20ac0d5852b1112 0x2d6e38687329503 0x126401d80bf13f5 0x5b40b48483003a)) (q (w 0x2d6c494872306f6 0x19cc54982a9051e 0x24545ff821b1006 0xc3441588571236) (w 0xe1c4538a81180a 0x14ae1b8852b1112 0xaba401c6e10bfd 0x120c0c28a938d26))) (q (q (w 0x27ec145872706ee 0x159c49081ef135a 0x24541868c050a56 0x20ac1b888571236) (w 0xdc65408387114e 0x29721bbc6ef0c65 0x28e41b8452b818a 0x20ae2b38b5086e3)) (q (w 0x111a52ecb8114c1 0x29741b84a8187fa 0x2f162b3873294bb 0x2e0a5e3c2910555) (w 0x2f761cf83370342 0x29761b88a5d17c5 0x25aa5f2c3611781 0x9fc31e86551616)))) (q (q (q (w 0xf641c88335048a 0xbec498836b171a 0x173a606c9670ace 0x12bc6068c1b8ee6) (w 0x2f944824c0d8956 0x29761b88a5d181a 0x270a606c80114c1 0x19cc5e249c3971a)) (q (w 0x2a414586db0556 0x13ec03b81670436 0x3dc0c7818917fe 0x270c49e888d0ace) (w 0x17c13e49c3981a 0x29744e18370971b 0x30763b983de9387 0x270e4e18371181a))) (q (q (w 0xb523bdc77b0011 0x1ba43074c0d84b6 0xa3c03d8b8a9843 0x2f1433982ab0566) (w 0x86c4988b570db6 0x12bc2558c1a9717 0x3dc4e08b8b12ce 0x241452e889306e2)) (q (w 0x1b2c3a549c39386 0xe445a683351706 0x270c60383708d97 0x297657f83a09387) (w 0x2bfe38087230ec1 0xa125c5c76917a1 0x22e41228b0b0c7a 0x2fbc19a80670ace))))) (q (q (q (q (w 0x1dcc1c88a61116e 0xbec1b583e307b2 0x2456487a89617 0x1e6e3cd80949593) (w 0xe1c5854bd18f5a 0x2d62585c387114a 0x2c2c1b84b598862 0x2c2e1b88be51386)) (q (w 0x22dc3b986cb07bd 0x22bc45488450ace 0x22e2365c70d05f6 0x19cc1fb85fb177a) (w 0x2f743658b5b09fe 0xbec1c38b8b117e 0x220407b89c10436 0x2f7608685168d97))) (q (q (w 0x10c43184be589aa 0x2c2c3654bef8e06 0x22941c389c306e2 0xdc460389c3070e) (w 0xdc41c388b086e3 0x16642e643719386 0x188a4e1c76b0d97 0x1da41f04b0b8bae)) (q (w 0x1245004c078766 0x2aa62578aa89403 0x10d25c9c2cd1725 0x12c435c443587e2) (w 0x10ce1f884328d73 0x169a21bc3f1086d 0x12bc2d545a7895e 0x108e1f784228b57)))) (q (q (q (w 0x1072210c3ef0841 0x12bc2d4441d87de 0x98e02582628b53 0x4ca4edc2c913b5) (w 0x12409741338092 0x4d60248134825f 0x1342098c0490261 0x11c03744d18956)) (q (w 0x107e1f7841e80df 0x2bfa56dc4b115b5 0x12c45ca4aff877a 0x45e0208116972b) (w 0x10aa08cc0410231 0x114216442b808a 0x10be022842e885b 0x16a02cc03f00b1))) (q (q (w 0xf9c203405b807e 0x163e253858e880f 0x16422c6c4a70b19 0x12a43524591894e) (w 0x10261f384088d4b 0x1a9a25dc4a30975 0xfb42f046a78952 0x13861f584e08bc3)) (q (w 0x93a128c04304a1 0x10408a424f8086 0x936021824c822b 0x295a50bc06d142d) (w 0x19545564a5786be 0x2b1e1868ac6955b 0x2b12029c30d00a5 0x18fc56c4ac587e2))))))) (q (q (q (q (q (q (w 0x2c263438b0895b3 0x2e1a573c53f15cd 0xbb45c54b878cb2 0x27be1b589ee9717) (w 0x27aa543c30d150d 0x29ac52249eb807e 0x29460528a50948b 0x20c2535c3ef1581)) (q (w 0xc344fd48318952 0x2b060208b5293f7 0x2fc2559c3631565 0x1e040044b539716) (w 0x263c280088f03 0x2523c2c7990129 0x1e7404a47958f2a 0x11be404846e812b))) (q (q (w 0x13823ccc81509c1 0x204c270479d902e 0x178641485e089c3 0x20723fac83d0fe9) (w 0x20f43ca4809907a 0x1e8641f87a08f2b 0x1fba3ecc83f0fb1 0x20fc3bd47ef907e)) (q (w 0x204e41f8a4a8ef7 0x1e8a3fcc83b0ff1 0x20ec3d547a39076 0x1efe41d87be8f57) (w 0x13823e4c83b0f91 0x20d43c944e19076 0x1f0641a87c08f27 0x1e023f9c8350fe5)))) (q (q (q (w 0x20943fe4781906a 0x2641280088ffb 0x11ba04ac8250129 0x1fac3c8446f904a) (w 0x1e9e3f587a68f23 0x1ed23d7c7eb0f5d 0x1fac3e247b58fd6 0x1f3e3f587ce8f8b)) (q (w 0x1f823ebc7eb0fad 0x1fac3f447e18fd6 0xfd61fa801c8fd3 0x721f7c3ef0039) (w 0xfcc00e447388e6 0xf961f2801c87e7 0x721f8c3f10039 0x216400e447d88fa))) (q (q (w 0x2056497801c8fd7 0x7240bc9310039 0x232400e481d9256 0x20a64a5801c904b) (w 0x7241ac9410039 0x250c00e483b9156 0x20fe49c801c907b 0x7242cc8e50039)) (q (w 0x23fc00e48ab922a 0x2236446801c9193 0x72472c9470039 0x64241401d927a) (w 0x4600884828033 0x120a00dc01b0905 0xfa4215448390ba 0x10b61f4842c8857))))) (q (q (q (q (w 0x10aa217c3e9085d 0x1294216442b894a 0x10be252842e885b 0x10d240bc865102d) (w 0x12b42194435895a 0x10de25684368867 0xf9242ec04b13b5 0x1341f843e590b6)) (q (w 0x1fae01e87ea87e3 0x120a40ac8631029 0x12b4562448390ca 0x207642f881c91ff) (w 0x20a2412c84b1049 0x21d441a482990fe 0x20ee423883a906b 0x20fa41ec8771079))) (q (q (w 0x21a4513483f90da 0x21664278858908f 0x2322434c8571155 0x210c44648ab90a6) (w 0x232643d88e4911b 0x294200ec8710039 0x1da45a948e5813e 0x24ae1da89ba922b)) (q (w 0x88a497c01910d1 0x1df43de88050cee 0xdc04149318eee 0xa3c40b80a89273) (w 0xfbc284493d8516 0x250e37c83131283 0x11f24a3c019108d 0x1ba431c494b82e6)))) (q (q (q (w 0xbec19b46358c6a 0x276e37c85089377 0x57c0aa85330269 0x289e189837e826b) (w 0x2984054816706f9 0x46c0b780e29497 0x287208dc31509ce 0x176c3724a51862a)) (q (w 0x202c3c187990f0e 0x2a12562c5810b06 0xbac5254a858dda 0x17c06542dd85ba) (w 0x2d4e391837885d7 0xdea5c5c30d077a 0x14225f8c7271296 0x126c2844c1b8932))) (q (q (w 0x306e60d82af184f 0x30a639381711601 0x30ae17e82ff0ef9 0x30b603484cd0195) (w 0x30be18a831308f9 0x10d2618c5e50df5 0x30ce29285270e06 0x1c9c0b985930ab1)) (q (w 0x30de3938558986b 0x30e618a8c030031 0x6a60ec2ed1839 0x2f8a61dc28f183e) (w 0x19c0544be385ca 0x47408d8155158e 0x19c173827c987b 0xd3c09083b90152)))))) (q (q (q (q (q (w 0x95410c86e906a6 0x30fe186828f044a 0xf961f288150efd 0x5623bfc789104d) (w 0xce4081815704de 0x1bc4282426f848a 0x310603b82a8904f 0x1ad637e86b50c61)) (q (w 0x1d6a1ffc3ff09fd 0x2d345f283910afa 0x31162be85b89887 0x280a4a3c01b128d) (w 0x6441d4a038afa 0x644464c478036 0x1bd42914c498036 0x6400d88249897))) (q (q (w 0x1c6c34c8010989b 0x313e39c873d0e32 0x314604a88370d49 0x246c627801b125d) (w 0x1c6c39e86990d0e 0x44434492f8e72 0x2162627c01b0032 0x314e00d80190022)) (q (w 0x1ce433f868f0e36 0x13ea62ac8eb0e7a 0x446264c5789b2 0x3166467868f189b) (w 0x316e26c810501b5 0x31762c085871421 0x2caa62fc6910e79 0x175c3124c6187fa)))) (q (q (q (w 0x1e143fc842c98c7 0x12e425a8c5c98cb 0x156c2b2880a98cf 0x13ea635c78718d3) (w 0x22aa636c0f10ad2 0x241400d80110032 0x31c6081814098df 0x2032629c8eb18a5)) (q (w 0x1e12639c4bb0ef2 0x46263ac3990736 0xfc0a04c778b0e 0x446234c798082) (w 0x313e48d8c4e988f 0x1cea4a3c011128d 0x2e72341c7190d06 0x156c27d4b9d881a))) (q (q (w 0x12cc2dd4c7b89ae 0xfac1f686e498fb 0x12a4253874898ff 0x65c0cc874c9903) (w 0x2b2656481188333 0x462641c4d509b2 0x153c27d4c858b06 0x68409f4c8789ae)) (q (w 0x207c2c64c898382 0x1cea646c77b1917 0x1d8c4944c8f8d2a 0x1db44b24c918ede) (w 0xfac1f384fc9927 0x325e643858c992b 0x15e264cc17f09f5 0x13f264dc7831036))))) (q (q (q (q (w 0x13fa64ec4fb091a 0x129c2dd4c9f891e 0x243ef4ca18946 0xfcc1fa86fa9947) (w 0x122424384fe994b 0x2c4e3b18b12994f 0x32a618283590645 0x50a655c2a7031d)) (q (w 0x16e2656c041007e 0xae43a54caf8ab6 0x326e64e8c9a9963 0x3122659cc8709f6) (w 0x312644987190e36 0xc8265ac19f027d 0x1e5a65bc30506b2 0xd4265cc39f073a))) (q (q (w 0x24bc4624cbb8206 0x32f634488d6925f 0x312265fc68f189d 0x1c6c38c88930022) (w 0x251e4af89469893 0x2322660c57d0e99 0x25c400d80110032 0xd641d983509987)) (q (w 0x2322662c701060a 0x1ec01d4cc780f6 0x28f63818a3c9993 0x2842665c4e90df5) (w 0x21ce4b4893f10e6 0x233442488c71421 0x333e5828850999b 0x33461f583e709f1)))) (q (q (q (w 0x334e25184a70b69 0x15da50dc3b31435 0x1a843a54577900e 0x335626b84f8900f) (w 0xdc266bc46f105d 0x22a45084cd985da 0x176c3be4cdb908a 0x1c7c3ab4cdd900a)) (q (w 0x1b7c3124cdf8d56 0x338e2ec85fc99c3 0x1b92672c2b91061 0x6842dc4ce789b2) (w 0x15f45c14ce9832a 0x33b626c84fc99d7 0x63a677c5e313a9 0x198c3724cf1810a))) (q (q (w 0x4ac2758a8c99e7 0x33de504882499eb 0x33e62fe86df09f1 0x1d2267dc2ed07c5) (w 0xe5c3a64cfd8b06 0x34062cc89f699ff 0x340e2088a210c19 0x341618083030ef5)) (q (w 0x341e187831107dd 0x342626d84dd137d 0x118a685c6dd0e95 0x1fe44024d0d8992) (w 0x2ad2688c42b1a1f 0xe5c19b4ab5861a 0xbd45754d1385f6 0x345610a829a95d7))))))))) (q (q (q (q (q (q (q (q (w 0x345e18a816906f5 0x2324612c3131849 0x87c18f4d199a2e 0x34561648d149a37) (w 0xfba68ec4bf093d 0x14fc2834d1f8836 0x348e11b8b709a43 0x1412692c71d1389)) (q (w 0x15f46194d278df2 0x178c31b4d298206 0xc2c1848d1e9a57 0x18225afc32516be) (w 0x1a2439b8a6b0dde 0x347e0e4813e94d7 0x2eca696cca30719 0x1c6c39c4bb383da))) (q (q (w 0x34c621486209a5f 0x1ae2699c4270a35 0xb1e36b86cd058e 0x4345a686e30a2d) (w 0x34d620985068d9b 0x1bea69bc7150e91 0x1b7c3104d398bd2 0x13c16b827c9a77)) (q (w 0x34fe38a8a109a7b 0xcd26a0c4e30a05 0x135428a4d439512 0x34fe3898d3e9a8b) (w 0x2dd437c81b91825 0x182a6a3c5250a52 0xd426a4c73b0dde 0xfdc2fe4c119822)))) (q (q (q (w 0x353636c87329a97 0x189a6a7c0cf0229 0x7244f04d51848a 0xcc01c82829aa7) (w 0x135407b8b569aab 0x356626a8b569aaf 0xe646adc39b1421 0x357e61586e49abb)) (q (w 0x30426b0cd4d0bf9 0x2842608c1a9035a 0xf626b1c5850afe 0x98a6b2c391037a) (w 0x299a6b3c5e30bce 0x3d43bd4d69848a 0x4345d84d6b81ce 0x35be37185189adb))) (q (q (w 0x74c6b8c5670b71 0x35d6214851a9ae7 0x16ea6bbc06b08b9 0x1d626bcc0b1015a) (w 0x1abc37e87570372 0x16643b387569af7 0x2e663238b989afb 0xf741ed8c1115b5)) (q (w 0x2b7256dc3b30e02 0x182a56ecbcf1af6 0x30462f1868d0466 0x2a6a6bfc53113ed) (w 0x7740544a9b8e1a 0x360e1748b0e9b03 0x361635485e90c65 0x361e179836504fd))))) (q (q (q (q (w 0x362635485e917dd 0x1cea6c0c1ed1b01 0x191c6774d8b8d1e 0x2a863238aa099df) (w 0x1c5c6c6c7630e71 0x364610e877c9b1f 0x364e3b186fd1521 0x2baa6cac64f16f1)) (q (w 0xa140af815b0352 0x56a6cbc36304ba 0x26a26ccc15f0352 0xd8c54a4d9b86c6) (w 0x1ddc3f68406952b 0x294c1da8adc9b3b 0x1c5c6bd86fd1522 0x5f40c085bc9523))) (q (q (w 0x1c1c2998a0a95bb 0x176466e4d9f824a 0x1e6438986e499bb 0x16042dc4da1900a) (w 0x1b7c2fe455f8abe 0x2d543994da389fa 0x148c29b812e9b4b 0x20fc2cc86ff0a5a)) (q (w 0x6400d83f307e2 0xd9c1914da78906 0x1bfc6654da98616 0x1a545064ccb8e42) (w 0xb2c1678218941b 0x1c743938cc29b57 0x1b6c66085589b5b 0x10c431c4daf89a6)))) (q (q (q (w 0x2bf231cc7030ca2 0x1b643a44afd834e 0x36c621485830c42 0x311a1a6c3550699) (w 0xc1c1bd43559162 0x8a41f886369163 0x2ce2623c5e30472 0xe044934b398622)) (q (w 0xb145ed4db3870e 0x3ec077889497b7 0x9fc06082829b6b 0x36de18783f08183) (w 0xd4a315c62b0869 0x14126dcc30f04be 0x1540a24dbb8a5e 0x14fc2854dbd81e6))) (q (q (w 0x18cc22a863a9b7f 0x370e0d781309b83 0xa1a6e2c06b050d 0x49c1a84dc780da) (w 0x199e33386b89b93 0x21a26e4cdc90151 0x2ed46e44dcb8616 0x161c3a64dc98622)) (q (w 0x373e65c87971b9b 0x37461da86b30eb1 0xa126e9c3a707b5 0xa6a6eac0470096) (w 0x10c422f4dd78596 0x376e6c083d89bb3 0x22c26eec04f050d 0x2e4c3b048b18e3a)))))) (q (q (q (q (q (w 0x29261848a489bbf 0x378611382351051 0xa1a6f1c5690b71 0x379e0328de58472) (w 0x37a61cc86a30e95 0x292c0d78b610535 0x376c17282f10152 0xd441a7825904aa)) (q (w 0x370a525c30d074e 0x105422e4b6181ba 0x338428c4dc380ca 0x37b627385089bd7) (w 0x37be57986f50a11 0xa1a58ac30f1629 0xb9c02f8df18462 0x9fc01882849be7))) (q (q (w 0x9641e1834e9beb 0x7242b785bc8787 0x12402583529bef 0x37be20d8dee9bf3) (w 0xfca6fdc16914a1 0xc926fec227046a 0x37fe2738dfd0df2 0x14b2700c70d0e91)) (q (w 0xe0c4444e039552 0x14b2702c89f110a 0x6d41a74e078372 0x1b6c28a41b586a6) (w 0x26fa704c58314c6 0x2d2a705c3fb0802 0x6325a5c6410bae 0x12e42dd4e0d82d2)))) (q (q (q (w 0x12e40ea85bc9c1f 0x13ac095852c9c23 0x385621085089c27 0x97431a86c304fd) (w 0x318e3208c629c2f 0x38662f582570c65 0x3602596c0f11659 0x386e1ed83dd05be)) (q (w 0xd3a70ec6f90a45 0x387e18682590772 0x304e5da8c130151 0x388604d806f14ad) (w 0x9fa219c04d0865 0x96416f8e210062 0x192c6954e2194ae 0x386c5d98bb49a57))) (q (q (w 0x386e385873a9767 0x34462c185811a21 0x2e32711c70716c1 0xc341a74b8d8462) (w 0xbc46e24e25874e 0x9743828d2a9c4f 0x38ae374860a9c53 0xdfa69dcd3b0a31)) (q (w 0x342408bf11bae 0x2fc60b98315002e 0xea41bf82110535 0x6e42aa85a89baf) (w 0xe4151849e9c5b 0x19042ff4e2f80ea 0x644144e318bae 0x1802719c9750036))))) (q (q (q (q (w 0x347a71ac401043e 0xa4c1bf4e37821a 0x38ee11a83249c73 0x175c32083fd0c01) (w 0x38fe16583c69c7b 0x38ca720c5411a19 0x20a2719c9750022 0x63c0c4807b02d2)) (q (w 0x8ae1158bc69c87 0x10da21ac04d0869 0x13447f4437809a 0x24e624d893891ff) (w 0x18aa5e3c7251b59 0x233c626462b8096 0x1ad62f486b4989b 0x32f26d6c76f18bd))) (q (q (w 0x1a245504cbd8d22 0x36263268d889543 0x2ce2709c7071c25 0x2644724b398e0e) (w 0x31663488c5891cb 0x2e7261ac4eb1869 0xc2c1934b9d8d16 0x2c862f18b209c8b)) (q (w 0xf0a6bec6ff1af9 0x1da46e843c38e02 0x379e32b8de69ba3 0x2cd26e1c6571b85) (w 0xb9c5c64b358c82 0x2fc63938bf0971b 0x250a115c6850455 0xc0c62d4943862a)))) (q (q (q (w 0x2b8e37e8ae298b7 0x38826c1c6931b05 0x192c6234e2186be 0x296e6fc8a5a988f) (w 0x30fa61dc3131875 0x22bc66d4c3f86c6 0x320e0208c8299b7 0x2a42684c3eb1a11)) (q (w 0xf9c6ce4a918ec6 0x30463238c109b3b 0x37225d9c35f1765 0xd7c5254dc98026) (w 0x34462538d109497 0xf9262ec4a718b9 0xd8c61e43e58fd6 0x2fd62538bf48fd7))) (q (q (w 0x319a61ec4a71ac5 0xf9c7054c67894e 0x365e3278d969ac7 0x2b12659c4a71965) (w 0x12c431a4ac5894e 0x13431a4e0b895a 0x138c6dd4e478096 0x2fc60098bf09b77)) (q (w 0x30fa62dc0e718b5 0xfac6414c3f802a 0x34461f48d109907 0x32ca3f5c0130fd5) (w 0x31fc5624cb3992a 0x39261b58bf8958b 0x2882725c69111b9 0x1822726c4110a7e))))))) (q (q (q (q (q (q (w 0x1bd43044e4f9442 0x394e0b68c369ca3 0xa4c34086a90ce1 0x395e0b6818c9cab) (w 0x396634986811985 0x38fe1bf81b91c7d 0xc4c2f58225171d 0x396e1b08350971f)) (q (w 0x2e2272ec38311bd 0x13ac5e14e5f83d6 0x1ce039818e9787 0x19a460f4e6183da) (w 0x398e11a8328983f 0x5b41bd4e6586ca 0xaa2734c7271ccf 0x9ec3674e6b8516))) (q (q (w 0x289e3928a269cdb 0x22aa737c2f307c5 0x39c668b83790532 0x2ae2600c71f1801) (w 0x39ce1f183dd05ee 0x39d61d4829706f1 0x1d2273bc095106d 0x230a73cc74d057e)) (q (w 0x1ec1594e7b845e 0x39fe11a8b629cfb 0x3a0646f8e7b16e1 0x1cf2741c9db064d) (w 0xbcc1ef4e858cfe 0x3a2617983d89d0f 0x62a745c36511bd 0xff46d14e8d82da)))) (q (q (q (w 0x2e0a748c6451d1f 0x1c947384e938722 0x31ba738c16d18de 0x5b4637c6930d02) (w 0x298403b818b135e 0x230c1768853120a 0x6244a18e70935f 0x241c0c7808100f6)) (q (w 0xf64745885306e2 0xbb46d6890f135e 0xaba4d7c3c91186 0xdf40b6818518de) (w 0x194c7284c6f8516 0x1b3a728c50916e6 0x374224ac6d5092a 0xc1c1914e718e46))) (q (q (w 0x360463788c29d17 0x241442981dd14a6 0x1bcc6e84c6f935e 0x3a5e68886209d2b) (w 0x26bc0f68a6118dd 0x1ce24d7c853120a 0xea41be4c6f8e3a 0x2d4e1d68b529d33)) (q (w 0x13ea74dc0e718ad 0x200c18f4e9d81ee 0x1c9c6178ad69d3f 0x5440e4ad782da) (w 0x2ec0424ea18016 0xc9a751c189031a 0x102c2814a2f945e 0x1a64343801a9d4b))))) (q (q (q (q (w 0x36ac0d880a89d4f 0x20400d85ed144e 0xc4c1128b911882 0xa3c00a800f15ae) (w 0xb4c15386709d53 0x6c44fd83c71b56 0x26d42f68a270e4a 0x20403b801b14c2)) (q (w 0x540078ad70626 0x2ac444242a7851e 0xbec5a64a2783a6 0x289e51383cc9b57) (w 0x3aa2755c70d14c5 0x2e42754c0150a56 0x3aa40c581b117b6 0x17fa5edc2a7002a))) (q (q (w 0xaa43398ea98436 0x2bec5c84ead855e 0xdf40408167002a 0x3c56b8bdb1876) (w 0x2e3a5edc28f002a 0xa9c61d4b8f84ae 0x540078ad70102 0x30ee1c188fa854f)) (q (w 0xa3c15382250561 0xa9c7538e58854f 0xa9e00a800f15ae 0xac666880eb0ef5) (w 0xcd256bcb970e99 0x13544d34b978dc2 0x3abe2cc84329d4f 0x622549cafb1525)))) (q (q (q (w 0x3ac600a80a902ce 0x3ace0da8e1f0151 0x382a75ac3651491 0x15bc1aa4eb78c9e) (w 0x7dc0f489671d73 0x3aee23c847b08e2 0xdbc4b3818b1d71 0x12bc23883df0b9e)) (q (w 0x3ae623c847b0956 0x3af61c1832711d5 0x1da45bc891b0dee 0xbe41934ebf895a) (w 0x3b06533833511d6 0x4344b1870313ad 0x224c02781430206 0x6f41ea8ebb050e))) (q (q (w 0x15bc4af8355031e 0x246c3b98967178a 0x11c43998ec1072e 0x12b423c847b095e) (w 0x25d43868e0b048a 0x12c425586d51d7e 0xa8c14f82a50c9e 0x11ec23885ef0d36)) (q (w 0x24144b8896d0ce6 0x191c68a8e0a93af 0x382a75fc47b0d1a 0x25ac4eb864f04ba) (w 0x246a4ebc96d1d7e 0xc3475e8c15982a 0xc0c08283389c17 0x12bc2588bf69d7f)))))) (q (q (q (q (q (w 0x13843c08da097ef 0x224c09f8105021a 0x3ae42a881bd1d76 0x1ccc10e831d07f6) (w 0x2b6459a85fd1c6a 0x253c47582fb0dca 0x25d4386865916e2 0x24b443084a117ee)) (q (w 0x18f44b585d7054a 0x1a343628e0b120a 0x154633982a3053e 0xe0c75e830711d5) (w 0x1544760c91b1d73 0x15464b882a313ae 0x3b02761c38311d5 0x512760c9710546))) (q (q (w 0x224c56c831d1bba 0x63c0de83d51d76 0x23ac399838706aa 0x1da44ba870d16c6) (w 0x25ac2a88ba71d82 0xa8c14f82a50d1a 0x19cc23c847b08e2 0x316446789d712e2)) (q (w 0x2b6214fc47908f6 0xd6c53242a38436 0x275e18283228aa3 0x8dc6c34ddd86b6) (w 0xe5c19a4d878caa 0x9ac5d34ebb85f6 0xe0c48d427184e2 0x2f8c4494ba78ed2)))) (q (q (q (w 0x1e1c0c281051d83 0x86c10e821f0552 0x2b12762c92d10c2 0x2e3c3a48817003e) (w 0xc7c4b68831019e 0x12844058ec515b2 0x246c174892d10c2 0x15ac2b3855d0706)) (q (w 0x5a417d870d0e66 0xe1c1aa829f06fa 0x3964346896b0ce6 0x11e423d88cf0d22) (w 0x19440b4ec788e2 0xfdc5c7894f08ba 0x17fc301896d0c8a 0x3b2625684ab15b2))) (q (q (w 0x1e740c2810d1d81 0x3b2410d8ec50552 0x3b1c2ec86e501b2 0xe441ce837d02d2) (w 0xa7c17d8a670672 0xe1c1aa86c505d2 0x159c2ae847108f6 0xe0c48d877312ce)) (q (w 0x2e9c4ba870d0e66 0x1a4472c868d12d6 0x2e9e3398479119e 0x175c31f81851d59) (w 0xe9c4b683d906fa 0x2412760c25d06be 0x246c1aa8ec1174e 0x11ec2388383070e))))) (q (q (q (q (w 0x1a4472c82e9053e 0x233c346896b08f2 0xd6c4ec429f848a 0x3b161838a4c9d83) (w 0xa7e467829f11d6 0x98a763c70713ed 0x9c40538a651492 0x12ac36a864f04d2)) (q (w 0x246a532c2e90962 0x299c1c88ebd07b6 0x29c4828263042e 0x193c1348271048a) (w 0xba425884ab0daa 0x9a453288eb1c16 0x12ac258829f0daa 0x11e43488e5905d2))) (q (q (w 0xe0c60a40a7919e 0x9c476088ea84e3 0x3b0c48d427185d2 0x86c13f835f06b6) (w 0x19cc13886c515b2 0x25b4346896b05d2 0x74456042719d6e 0x259c4498141028a)) (q (w 0x246c125877306d6 0xe0c10e831d174e 0x9c4482892d0942 0x1a4472c85fd005a) (w 0x18fc33985d708f2 0x1a344b58eb712da 0x1b14140804f04fe 0x86c46782e9014e)))) (q (q (q (w 0x9c45b188ea84e3 0x134c28442718436 0x25d438686e5053f 0x2dc4475831917ee) (w 0x2cd44af8eb91236 0x9c436a8659129e 0x2b6410d85fd07ee 0xba433984ab0962)) (q (w 0x3adc4b6863f0bae 0x3964053868d12d6 0x29e46784790d22 0x16e2138c3fd0c09) (w 0x224e2c18a631aca 0x299643084a114b9 0x23aa289c5130c49 0x288c18e821b16e2))) (q (q (w 0x2e9e2b383fd164e 0x1dea5fbc22f16e1 0x299465c86250492 0x16d40cb80b50876) (w 0x2b145c18e790b72 0xc743728a2301a6 0x2fdc4758e350636 0x2d6c33b8675119e)) (q (w 0x246c49688610942 0x38c218dc70d0bae 0x205a532c731063a 0x28245b88a49046a) (w 0x29944758c1586ca 0xaaa18dc91b0636 0x27440b893d044a 0x258a04ec865014a)))))))) (q (q (q (q (q (q (q (w 0x1cc41af8e131126 0xbec18c8803120a 0x29638684ad095e 0x16d40cb80b50f2d) (w 0x2b145c18e790b72 0x12845ad86770cea 0x35d2256c70d10c2 0x15742b58da10b06)) (q (w 0x1dec3be8781095a 0x40c052831f043a 0x1284066816914a2 0x257c2eb892d10c2) (w 0x11e423d838706aa 0x8c473e40a588e2 0xd54052809d0943 0x23ac71a88cf070e))) (q (q (w 0x11c45d3831b182a 0x175c48d847908f6 0x1dbc4ba896712e2 0x253c36987690ee6) (w 0x1964179896b12da 0x12c448d86550c9e 0x27631e80a70956 0x296467822f1d71)) (q (w 0x27218dc1d50f11 0xd7419140a5814a 0x1de43e982d888e3 0x11ee625863a88f3) (w 0x27604e80a51d85 0x29c052c71d0e75 0x3dc59844ad92e2 0x27604e84ac895f)))) (q (q (q (w 0x233a256c71d0e6d 0x12ac25886d105d2 0x11c204ec09d014e 0x4741a940a7860a) (w 0xc141ae832488e3 0x12c6081851a8957 0xfca3e9c5db0419 0x5f464c481789ce)) (q (w 0x21962c18a9c90c3 0x224e1b081e907b1 0x233e1a78e230699 0x5f60c0817d0b71) (w 0x402475cdd706f5 0xdc28449058f4a 0x24b603d818c9237 0x113a49ec4290a29))) (q (q (w 0x1bc13e494f815a 0x243e1822092bf 0x259e0f48be292c7 0xe324b5c7870ffd) (w 0x3ec27d496d8fc2 0x1c1c1868b1a92e3 0x29961fe8b1c92eb 0x46258dc30d06a5)) (q (w 0x12242dd4ba78f56 0x1a3446d4c158b72 0x40c55a4c4b997a 0x35962748e529933) (w 0x39526ebc531133d 0xa12705c5e90e4a 0x142a711c0c30192 0xce11882810066))))) (q (q (q (q (w 0x229a5b7cb6f1339 0x38c66d988bd0706 0x231272ac4190a15 0x30ec4874e7d955e) (w 0x1942078dd89877 0x26641c189249bb3 0x26b604e89ac9d6f 0x24aa054c09d0151)) (q (w 0x274530492b813a 0x27ee04e89fa94c3 0x294a552c09d1549 0x2745ba4a53813a) (w 0x296e04e8a5a96eb 0x302a57dc09d15f5 0x2745594c0b813a 0x2f5e04e8bd69567))) (q (q (w 0x2ae248ac09d1229 0x2744da4ab9813a 0xf1604e83c4936b 0x2ed2295c09d0a55) (w 0x27400d4bb5813a 0xb7604e82dc8037 0x2d2261fc09d187d 0x2743f54b49813a)) (q (w 0x30e604e8c388fd7 0x4200cc09d0031 0x2745754011813a 0x29ae04e8a6a95d7) (w 0x3602548c09d1521 0x2746cb4d81813a 0x351e04e8d469b2f 0x304a5d9c09d1765)))) (q (q (q (w 0x2746e44c13813a 0x292e04e8a4a9b93 0x2bf26d3c09d1b4d 0x2746ed4afd813a) (w 0x2f6e04e8bda9bb7 0x39ca153c09d054d 0x2745494e73813a 0x3ac604e8eb09527)) (q (w 0x375a04ec09d1d65 0x1abc3194dd789c6 0x3ae65b0837a9d67 0x3af612283910699) (w 0x29ba761c19f0285 0x10d42914a6f95b6 0x124026852895b7 0x3b2e3b189c49d93))) (q (q (w 0x1bea65fc67f197d 0x142a766c723061a 0x19345bc4ecf8826 0x3b4e08181429da3) (w 0x2b2a76ac04f08b5 0x1abc6be4acb861a 0x105c34b86109daf 0x6c008883c9db3)) (q (w 0x6c1f74edb8032 0x105c2418edd8032 0x12ec2da4edf8836 0x4400d801c9dc3) (w 0x6c41f4ee38032 0x36da772c0110032 0x14c47524db78622 0x2ec0ff4ea589c6)))))) (q (q (q (q (q (w 0x3b9e0c4818d0352 0xd5a774c2590151 0x111a775c3bd061a 0x5b47714eed891a) (w 0x141422985089ddf 0x30c638f8c309de3 0x97431b8df51b6d 0x12c7124ef38dee)) (q (w 0x273a525c35f1496 0x25f277ac2e70d32 0xa6a77bc91d0706 0x26bc4524ef98d32) (w 0x1d9438b8a6e935f 0xdde1bb8d7c94df 0x18d277dc21d0f0d 0x3bfe3278efd8d5e))) (q (q (w 0x23fe31d88ff0c65 0xdde357864f06ed 0x270e29781f11385 0x22fc46e8b8113f5) (w 0x21fc494871d0702 0x2ac655888889e03 0x552781c06102b5 0xd341a98ef30a56)) (q (w 0x3c16030836304ba 0x1a4783c1e702bd 0x1a742be875c80d3 0x9545514f098722) (w 0x37e41e28ab29547 0x97e12f86369e17 0x277a786c7211dbd 0x2bac4d449df83ce)))) (q (q (q (w 0x369e0088da69e1f 0x4400c801b1069 0x3c4e0f380a89e23 0x183278ac0191119) (w 0x8cc54f4f17881a 0x3c660308cc8953f 0x26ca78dc25b0151 0x78405449b38c9e)) (q (w 0x1c6c2d44f1d83e6 0x1c8c68b4f1f8a5a 0x3c8e2d280a89e43 0x141a792c4cd179d) (w 0x9741a64f278836 0x36dc1a94f2986c6 0xd8c12e8f051a56 0x1b4425984469e0b))) (q (q (w 0x79c0ab4f2b87ee 0x30c3684f2d80ba 0x3cc60b380a89e5f 0x3c52799c6991dc9) (w 0x1d6a78ac0110036 0x2a2c02c4f239e46 0x5a40714f358896 0xb3c57880a89e6f)) (q (w 0xddc4dc875d0de2 0x1abc32787671dae 0x1dea578c5370b32 0xe422e4f39843a) (w 0x17ac12f4f3b8062 0x38c5548e1284bf 0x296a79ec4eb0256 0x3d060a98f3f83ce))))) (q (q (q (q (w 0x1c1413083b906ad 0x3d0e2728e5284c3 0x1d2279fc14b1e7d 0x3c3a7a2ce791062) (w 0xd4c7a3c1b5029e 0x1c1432786370dee 0x16e27a4c36304ba 0x2fcc5934f4b838a)) (q (w 0x1f40c74f4d87fa 0x3d4655788c09e9f 0x1cea6dcc7051b71 0x1ec4234f538d22) (w 0x10b42438d0e9eab 0x2cdc2da87130e2a 0x343e2c18a631c12 0x1040228b9f10d5))) (q (q (w 0xfa470489369eaf 0x31962528c649eb3 0x1f327adc5831a89 0x58c06d47fd8ffa) (w 0x383e0e58e0e81b7 0xc3458d8df91e8d 0x3d1e1b1825d0e0a 0x1a741a786f711fd)) (q (w 0x1c1453187490722 0x2c6a7aec58304ba 0x1c147ae86db1772 0x2ee648f858304ba) (w 0x25f25d7c569175d 0x23fa7afc98710ca 0xe0445048ff85a6 0x3d8e57d82b29ec3)))) (q (q (q (w 0xe0442c4f658d2a 0x8541bc4f679076 0x1a245914f6986ae 0x3dae3d58c749647) (w 0x4c0b48bd90151 0xd34164837897b3 0x1eb46a74f6d8772 0x3dbe69f879b193a)) (q (w 0x5b414c8d8b0035 0x3dc638e837b06f2 0x22d27b9c6e71ea5 0x3dde4778f758702) (w 0x3de602080450a35 0x22ec7bdc4291159 0x3dfe344873a9efb 0x1b927c0c1db030d))) (q (q (w 0x14527c1ccfd0c36 0xfa41f589370b06 0x2e0c1e585b89f0b 0x66405a87b69f0f) (w 0x3e2673c85b90b6a 0x3e1a7c5c68d1ec5 0x15a445e4f8d8ace 0x16e44308f889f1f)) (q (w 0x19c53480a890c3 0xd4c79f82cf02aa 0x1c1c1b18df906a2 0x2a27c8c30d024a) (w 0x18403383f31c0e 0x3cf412a82cf02aa 0x37e41a883531e7e 0xb3e092870706c6))))))) (q (q (q (q (q (q (w 0x381e2778f910a85 0x8e42ee86a310e5 0xff401d86250c4e 0x134c27c83f70876) (w 0x16042c384b50a5a 0x17762dc85bd0afa 0x288c59a8bdf1141 0x15a47bf88b907fa)) (q (w 0x22ea2eec6430bba 0x3e4647a8bdf8702 0x177447383811159 0x2ac05d871d1f22) (w 0x5540de8a5b0a56 0x37e47038f6700c2 0x9147a384351e7a 0x1c1c1a8835304aa))) (q (q (w 0xd8c2778543024a 0x37a434f8c5c8bbb 0xc342ee4e078e96 0x1b6c660852c8bbb) (w 0x1c747bf4f3d89a6 0x3cfe79f81549ecf 0x1c4c38a86a308f1 0x1d343a783cd182a)) (q (w 0x3e4e2c188a9115e 0x296c2dc80ab0ad2 0xd441c88583037a 0x3cfc7bb8f9102aa) (w 0x3cfe29c806d06c6 0x3ba66048ee90699 0x17747a3830d1e7d 0x547b988249e7f)))) (q (q (q (w 0x2b1c05480130016 0xd8c7cac1e703b6 0x177403681551e7e 0x79c0aa4f9786c6) (w 0x3e6e05b83cc9f33 0x16e42dd85691f26 0x1a8c7b74f9d8b06 0x22bc28b874d0e9e)) (q (w 0x7540e688a9108a 0x13542c18f9d038a 0x3e767b98f609edf 0x160c7ce8de31145) (w 0x3e447b783cb1eee 0xcac09b8f971eee 0x3cfc2ee85391e8e 0xa1c01a883e9bc7))) (q (q (w 0x19645758c2d156e 0x3dbe54e8f3f80da 0x3dbc7cbce1f0151 0x3cfc0544f9d86c6) (w 0x3e742c183631c3e 0x261643289849f3b 0xa5c7728f4f107d 0xdec1bc816d052a)) (q (w 0x3dbc54e80a91e9f 0x3d3c79f8c0a9edf 0x1bb47b7858306c6 0x52c7ce83490dce) (w 0x47409085390206 0xd8c2ee8de30092 0x302c4328f769817 0x378c08185dd0a72))))) (q (q (q (q (w 0x37e45fc80a88bbb 0xc3456389750776 0x2fe6092870706c6 0x3d045c18f8f0b71) (w 0x25d45fc8391037a 0x17740928707061a 0x23da5fcc4ef0a86 0x38c44518c0b870a)) (q (w 0x14b437c82cf1bc7 0x1c1c0928bf90afa 0x13bc7a384350a86 0xe0c42c4bf98bba) (w 0x2c00a887b1e7f 0x3c4e0ed8f129e83 0x3e3e5638f6f82aa 0x3d040368f9d86c6))) (q (q (w 0x3d040098f8e9e83 0x22f27a0c06d06c6 0x302a7c7c8a30706 0x3e867c78f9f8702) (w 0x23bc7d1c383130d 0x3d040818a9c9f4b 0x14e47d08fa50b06 0xb3a2eec5dd17f2)) (q (w 0x19c7cc4bf9861a 0x1b243628dd49e83 0x1ce4534873b0152 0x25026eacac70e3a) (w 0x10a4225494187e6 0x3e862148e089f33 0x37561b18f411ba9 0x23b47d3c3811165)))) (q (q (q (w 0x3e8441f4fa98a66 0x2a41dd8a5f103a 0x2b1c023806100ce 0x2dc23c4fa186c6) (w 0x6f41e685bb182a 0x12a43518fa102aa 0x1d343a787130e2a 0x12ea23ccf8506c6)) (q (w 0x203431e80591f32 0x3143ca82870f16 0x23940fe4fa18156 0xe47ba8f791f42) (w 0x16ec60a850907ee 0x1840aa81bd1942 0xd443758941003e 0xe6c1cc8a5f1812))) (q (q (w 0xd8c09b84790722 0x356a0fec71d061a 0x38245c28e0f182a 0x7346d8869f0d46) (w 0x228c47784290c86 0x213447188e911ce 0xe047c988b488f3 0x1d2434f880a9ab7)) (q (w 0x22d469f87890abe 0x3e4e60a8ca110d6 0x1eac25d81151ae9 0x3de43c48c751022) (w 0x356c1cd83991f26 0x328405585bb182a 0x1fac08d81bd0152 0xcac09b8013019a)))))) (q (q (q (q (q (w 0x1a4445041159f0a 0x7f208dc3810e76 0x11e41b18ac7022a 0x17746ea8fa90a86) (w 0x23d46ea8bde83fb 0x3dda0fecf4703fa 0x7f46ea85831f52 0x3d0450f41fd8bba)) (q (w 0x3e9c1b18ac714d2 0x17740fe853f11da 0x5b40088a4e83fb 0x1a3c33f86c90d8a) (w 0x3dfc39d81890d22 0x3df2364c71d0e72 0x3dd428d8dd58702 0x3dda7bacf9108f2))) (q (q (w 0x3e4e3648f750b06 0x211c55980351859 0xa1c1428ab70696 0xc341c8865915d6) (w 0x160c28b86db0e9a 0x53c7c9853f12ee 0x49408e81210296 0x3d1c0fe81030092)) (q (w 0x3ea20fec5dd06c6 0x29a47744bf997f2 0x21ea616c3631e82 0xe441dd80a91706) (w 0xd8c7a08ac7185a 0x3e8671884789f27 0x3e8447a83831331 0x160c7d24f939f26)))) (q (q (q (w 0x10d45fc8f931f43 0x2fe60fe85dd1e8e 0x3e4e29f8ef711d9 0x10a47d3c38312b1) (w 0x3e8e75b8fa30a36 0x23d44738d7511dd 0x4947d0cfa11f46 0x7f47c98bf90206)) (q (w 0x2a20fec5dd1e8e 0x3d045638c2d0776 0x3d0405445dd86c6 0x37e456389750776) (w 0x2fe61b18707061a 0x25c6453856912e1 0x10d43838f3d17f2 0x2a25fccf470a72))) (q (q (w 0x1847b74f3d83b6 0x2fe41c889749edf 0x133434486d097f3 0x2bac05489df149e) (w 0x2b1c32c8f6f14d2 0x1d3c5c1869d124e 0x277e036885706c6 0x293e0fe88570bb9)) (q (w 0x2fe62998bf91239 0x18927c9cbaf123d 0x1b6c36f874d1d7a 0x190c2148ebd8a2a) (w 0x3e4c48e853f122e 0x293c4538bf9123e 0x23847a3892506c6 0x2a7448f4a4f83fa))))) (q (q (q (q (w 0x14fc6ba891697f3 0x49448f8bf9123a 0x3d1c4928a4f0206 0xb3c4b84a4f83fa) (w 0x10d429686f909a6 0x4942998539123a 0x15f42c1891f0e0e 0x3d1c0fe88e1149e)) (q (w 0xb3e18282ce83fb 0x20fa0fec0a703f9 0x25c61948227046a 0xca41138235108d) (w 0x2fe61c088b6949f 0x2fe65fc88710bb9 0x263a79ecf411e79 0xe041c188b70d92))) (q (q (w 0x52c0a7892111e2 0x24841b188f117f2 0x2a20fec0a703fa 0x2b1c61683bb1bf2) (w 0x1b261b18f41061a 0x3e325fcc25904f9 0x4943644c2d8b06 0x23e41c088bf0e0e)) (q (w 0x384c6f083248d93 0xb3c45f8a050afa 0x25fc21a86c9060a 0x26441b185330a72) (w 0x1b2643f8f9c859f 0x2aca7c6c2311991 0xd1c1a28f3b099a 0xd8c5758285050e)))) (q (q (q (w 0x19641a2c12100da 0x30fc46e4ab390fe 0x1b2408e8ab31052 0x2bac1424ab380da) (w 0x3e7643f8f938cb2 0x3e8e1128afb04f9 0x484559834b1f39 0x22fc03683630d92)) (q (w 0x10dc27783810a86 0x7f44948f47059e 0x177643f85dc8d93 0x17762ee8381117d) (w 0x9f2559c23111b9 0x23727cec87f15d6 0x3e7455988291f46 0x146436f8625048a))) (q (q (w 0x40c08e8121029e 0x10a4321887f06c6 0x266c4bf853f12b6 0xb3c4c486c90bba) (w 0x53e0fe89291e8e 0x53c167c0a711f1 0x2f1c552414f83fa 0x17762c08cae83fb)) (q (w 0x16ea364cf9b0b75 0x1a444604ab3816e 0x209c39d4caf8e76 0x56405f8a5a9e8f) (w 0x3e6e383812502b6 0x27ec153805d107d 0x3db405f80a880bb 0x3db6186815b02b2)))))))))) (q (q (q (q (q (w 0x11626dbc0631b6d 0x10d27cec4110ca6 0x351c7cd815b1b6e 0x28426dbc707024a) (w 0x3e027d4cc151342 0x1747834f8182ce 0x1761868f9b13f6 0x2cda716ce2d06f5)) (q (w 0x3d1a5f6c4d517da 0xc147cd4f478d22 0x4946a34f9b86ba 0x3eae26985149a8f) (w 0x329275ec4b11d79 0xa1c0ae8239023a 0x2bac03381e7156e 0x1c746fc89350152))) (q (q (w 0x19541b1830d1c3e 0x18420f4fad829e 0x19545568d8317f6 0x10a475e4faf8466) (w 0x3ece2c18fb18c86 0x3eb44c1899312ae 0xd8c0a784351a8e 0x264e08e815a92af)) (q (w 0x3eb6024804b1635 0x2a27dac3631b6d 0x387c38e893500d2 0x53c4ab8fb7861a) (w 0x38224abc3631f5a 0x40c1a883911baa 0xd8c18685831eea 0x160c23c88f49bab)))) (q (q (q (w 0x351c7bb8dd508f3 0x3dd61b1814f086a 0x3ee645c838111e5 0x36de1b1814f1b6d) (w 0x4740ae80c714b5 0x117c20a8a6d1a0e 0xd8c32b8aa308c2 0x36dc21b8fb900da)) (q (w 0x3eb40a789571eea 0x19c783495786c6 0x387c38e89350152 0x3af2783c363061a) (w 0x23bc31f84290b06 0x141275ec8f511ce 0x3eb47834f7589a6 0x3dda783c363029e))) (q (q (w 0x351c75e8f071baa 0x255c1b1814f086a 0x3af61b18fb69bab 0x3e5a783c3f70c09) (w 0x3af27dbc0691b32 0x37541b18fad029e 0x175c31f86249d7b 0x255c6a384271f22)) (q (w 0x4940a78b1b048a 0x356a4abc3631d7a 0xd440de80ab0722 0x40c58dc15d14b6) (w 0xe044598a9d061a 0x228a6adc5831f22 0x160c6ad88ed140a 0x2adc5364d5b9eee))))) (q (q (q (q (w 0x196457583451f77 0x387c58d81150242 0xd8c7bb8583061a 0x3eb421b8bdf00da) (w 0x1b475e89571ab6 0x4560a783631baa 0x16ec259865908c1 0x228c2c181cd068b)) (q (w 0x255c21b811511de 0x53c6ea806d1d7a 0x146c2148950822b 0x3e540ae4957953a) (w 0x255a58dc363029e 0x4740a38f4f0b06 0x2a456383b90206 0x1b9c3768363126a))) (q (q (w 0x2f7e03380470e0e 0x2c6c469804900b9 0x1ca40a78bdf1326 0x17638383630dce) (w 0x255c0818bdf1635 0x56a02ec05d0b06 0x29a47b68957808e 0x1744bd89850206)) (q (w 0x1c1c1b186e7029e 0x1241a58f9280bb 0x1bb41b18b1b126a 0x141402e806d0dce) (w 0x17608a86eb029e 0x117a1a5c7071eed 0x1b44bdc4110cae 0x1741a58114930b)))) (q (q (q (w 0x2bac5738fba8697 0x1b41a24a698cb2 0x46c4518479039a 0x1b9c0a7834b0b06) (w 0x17408a8707086e 0x4560368a6880bb 0x2ce45398f0307e1 0x1c141b181251a8e)) (q (w 0x19c787411b84ba 0xd8c186809d036a 0x1c147d6825d0e0a 0x23fa02ec05d06c6) (w 0x311c54a41b58bd6 0xd1612e87050c96 0x160c28b86db1eb9 0x11e61b1815a8697))) (q (q (w 0x2a7428b8f751239 0x23fe03684790206 0x76c774839113bd 0x245c036815d03ce) (w 0x277e1b185831f62 0x160c7d888ff122d 0x24946db891f06c6 0x46c5dc48ff829e)) (q (w 0x53c02e88ff14d3 0xe0c7af405d86c6 0x3e9c03684790206 0x160c1b18eb71f62) (w 0x8ff9f4a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14942159955973048942596),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(25,70125667490451823923609733),(40,12645524643845),(41,137451235827885),(44,1188963496839159812),(45,1188989885118226436),(46,5152358504694332962502937158869089),(52,7969898764533234868369),(55,900803498022609028),(57,87971467501701),(74,14942214005766452543494),(78,74355727132375418844348550),(82,2072812),(83,12282405017),(84,95668115996806),(96,1044936279761125521),(109,5719862362221666539633259202117651),(136,140210792108072183817423701499176711929860),(138,4381527897601324558607221439742086),(139,10256777031044749778962),(140,10256777044239291965458),(141,76775312950216084623384729),(151,819742003801809042),(152,963857191877664914),(153,963870386419859607),(154,527418074038609775691406917768),(167,9371954915070881226905),(190,53332622417941),(204,69827175915551),(218,74357461265937083420426403),(254,61661784566400540577153148),(277,1058471818326024355),(286,125906229543085),(294,1324087980348203042),(295,1324114368627269666),(296,1324114369164197927),(297,8560081979953923776648),(303,9076843046385531412643),(304,1040432131183337622),(305,1035927981531652258),(311,7969745628951495499826),(312,3984965149813551734820),(335,14295793747),(337,90716957892709),(339,95118695833724),(344,973048679308345234545711300612),(355,77380624464303882124443856),(359,1144014920934735924),(366,7121240444705097097350),(373,7674638256168252833925),(397,1012664271464551554390421651462),(418,8523427186984063484040),(421,571992982470421117346664603670),(422,855785096552431766),(426,1053962173263609884),(440,435807185773713844138603446325),(443,9408947490108898730150),(446,12752076954),(481,1148519072331612335),(482,1148522920622030982),(498,3286111874179291240596150509764612),(503,887298196832829572),(504,109412279795844),(505,950348591616016516),(506,1022406185653944452),(511,414377899861377029),(515,11953868503918762827780),(516,11953940561512800755716),(526,1026937276964864197),(527,954875284611965060),(528,1026932878649892996),(529,1026937276696404100),(530,1026937276964839556),(533,179226167279687),(534,179227241021511),(535,179227241136199),(537,14362935495),(538,15436677319),(539,15436792007),(567,14942340130748496445506),(568,74355727132375418844422291),(569,923326993851793540),(572,972878135094853768),(573,609138438938069845619039060134),(574,986377388634980484),(575,1058434982672908420),(577,128657491853447),(586,1153052362061488304),(592,1062946280693801093),(597,100617461989529),(598,17181941996),(599,3579051192005664382998),(600,83019436843078),(605,1513254010118275088),(616,1008921229187940496),(624,14647120165776485146642),(634,3837377677628765667349),(649,31435871780660140518457367),(658,999917878962077846),(661,105015240040582),(680,12282405028),(687,572010485097168925),(699,2150173130585465956269840052797468),(710,12913153249393756520478),(711,12913288357932669026334),(712,12913288357382577635358),(723,1008928926708973726),(724,1144037465621479582),(725,1144036915530088606),(750,572010485097603104),(752,15053020601789300105250),(761,4501496501875354673202),(789,128106528039079),(794,1071984270166769830),(796,1071983719337238694),(819,1144045712898310318),(833,16980467941),(850,1648378493627318318),(851,1648386740300103726),(858,1148547113166889158),(859,32947139744651717431099458),(860,1144045712696983726),(868,3579091724402914754577),(869,9445881507353825304736),(870,423386197889835033),(942,1153061708313116862),(943,7674638256168789745804),(955,14351864145614343290884),(956,14352044320389790793794),(957,14499438098204019703812),(958,14647012050793696116740),(959,12949965645805820968966),(960,14794586003383372529668),(961,14794766178158820032578),(962,14610172612439680614406),(963,15089733908562725355524),(964,15089787958356128956422),(967,3252489),(968,3350793),(969,3285261),(970,14351918195407746891782),(971,14462598659850004201478),(972,14757800630218742456338),(973,14794640053176776130566),(974,15052948535398095282194),(975,12148048025),(976,3219733),(977,3252501),(979,3350805),(981,3252503),(983,3350807),(984,3219739),(986,3350811),(987,1582186419313723367543556622385158),(991,3252517),(992,3285285),(994,3350821),(996,3252519),(997,3285287),(999,3350823),(1000,3219755),(1001,3726467505962992566307),(1003,3350833),(1004,3219773),(1008,3350845),(1012,3350847),(1013,959367336682528915),(1015,3219781),(1016,3252549),(1017,3285317),(1018,3187015),(1020,3252551),(1021,3285319),(1022,2679079),(1024,95118494507153),(1025,486445941139071012),(1026,14610298737421724516418),(1027,572024230066503727),(1028,3187039),(1029,15053020595190753755202),(1033,14499618272979467206722),(1034,89070240825423),(1035,959382729979379844),(1038,900808995714924616),(1042,94568872820868),(1043,16846094549),(1044,1144003375592931454),(1045,4612122914324044087316),(1048,33551602663466231138893870),(1050,1026909785281298532),(1053,729668911339962396),(1054,1035916984536039526),(1055,963859390498111574),(1059,954852191243370580),(1068,810737003167514676),(1070,126456052408487),(1072,172883715090398951496483933214628271816710),(1074,572010484829167638),(1076,864780198695960640),(1081,564532698138107373520033136656),(1094,729666712316706840),(1097,7121298996998213705881),(1109,819744202422255670),(1112,139100973080730),(1124,1134996176338190460),(1127,57430765657770610398552216),(1138,137450900168863),(1141,75566497671433415650746522),(1151,23021215667699078152293651919076130039831563083829),(1154,120895681248669875870777348),(1162,1148524018590261382),(1165,117112082374789),(1173,77077581325616841105809542),(1174,95118293155973),(1175,140754468470848),(1176,170159296342070071981092670829848590073860),(1178,1126000524103245981),(1180,108312365498509),(1182,463922444504809545),(1184,959355790870757508),(1185,117110001942660),(1187,1053962173800874068),(1189,986377389238960260),(1191,3837283095438514462737),(1195,972878684850667655),(1199,495231632795855984555747049604),(1201,19949194651676926294409220),(1203,869299193298264217),(1205,12064467880474358890500),(1206,224858449903644),(1208,963871487474942038),(1210,118210252169369),(1213,8449581680389965529224),(1218,8449581680389965529241),(1225,7969822202789545271432),(1231,1031443076219551945),(1232,436899197472735261),(1233,423386197889835030),(1234,436896996973273119),(1235,391858252256043033),(1236,1040432681274704008),(1237,900819442350571592),(1238,1013405584475791494),(1239,106115086336028),(1240,2877912777171212042246),(1241,1153052362330136749),(1242,140200551514246),(1243,8560230599291517042833),(1244,1153052362061652113),(1245,34088551882774),(1246,9445602261634255102097),(1247,2150158270771006118228631549427716),(1248,30240126828564),(1249,9408852905719825440925),(1250,140754468946149),(1251,83017289097266),(1252,9445795941157780619409),(1253,9224480046622621188243),(1254,1153027620231094448),(1255,8707655931444088512657),(1256,1062944630822379665),(1257,125906430894258),(1258,1044961022799421613),(1259,12349530293),(1260,12349513901),(1261,14295793843),(1262,8560149538896942063752),(1263,2408741848708844206093824621300329430934806592),(1264,563003286043754525),(1265,128106527227976),(1266,860281547810644108),(1267,4058752127205888016406),(1268,1126004372393943197),(1269,23576710020813959689478148),(1270,75318694191126),(1271,1153027620230914201),(1272,562997787881611284),(1273,12349513892),(1274,14497259667),(1275,9076798002144061595846),(1276,9445777926758532939921),(1277,9224196290704877682822),(1278,122604070322286),(1279,572010485164728352),(1280,100065961246871),(1281,9076770979992178516051),(1282,436900846606229533),(1283,125908377288837),(1284,12349513875),(1285,9076770979996407218326),(1286,1148557008569901229),(1287,118761551708229),(1288,2150158270771006118235229424582662),(1289,1004422574141300882),(1290,1153052362061512897),(1291,1031434827734499481),(1292,572024230066839646),(1293,9408708773487305965718),(1294,959364587500781715),(1295,954858789118541908),(1296,124809067012292),(1297,56631627382820),(1298,8560302678878136615048),(1299,76168968148188647481917488),(1300,414377896304517125),(1301,101715093749812),(1302,125356473622628),(1303,139104060088484),(1304,7121222426457894232200),(1305,436895897662758932),(1306,8449514106052710547592),(1307,8707908163813708046537),(1308,1450048),(1309,9408839395470833500310),(1310,8523395679382683590806),(1311,563003285440069652),(1312,8707908161613006905520),(1313,47834460618772),(1314,574473094970082794893887996036),(1315,14698610901),(1316,12349513891),(1317,135252883726493),(1318,12148162733),(1319,954864288220201044),(1320,117108324352147),(1321,106114751643782),(1322,9445881521098324631742),(1323,1044941228704391304),(1324,106115154436246),(1325,74355727132375418508853392),(1326,193137991266166129909121024006),(1327,855785096552407190),(1328,106115691053190),(1329,572024229395619902),(1330,3726625153942532038681),(1331,34088551882790),(1332,345765270793846367674792725386661280358464),(1333,140754468798693),(1334,574469467638996418572978274436),(1335,9408978994412817670278),(1336,1044936279626678336),(1338,1062977070777532579),(1339,1044931332428554376),(1340,8560320698775009566884),(1341,8301940143016331362440),(1342,12953493682),(1343,6789190044178802049160),(1344,3837377677628564643910),(1345,1153061707910348975),(1346,16577446042),(1347,855785096552333462),(1348,69825297104947),(1349,468414498119122961),(1350,8523368657784919367830),(1351,128105184821300),(1352,9408979015304679530630),(1353,7563944286425543966854),(1355,9408668240540568117398),(1356,1044936280767832200),(1357,572025879535296567),(1358,51682885672982),(1359,1139538264443338925),(1360,139103724937412),(1361,8560320675683251806344),(1362,9224173766109469737094),(1363,563009333559468052),(1364,139653010940059),(1365,137450900111423),(1366,125906430828680),(1367,138550008356917),(1368,1135012669414613016),(1369,436900844190040081),(1370,1107991623554752662),(1371,1044936280432205960),(1372,1148524020670529670),(1373,499958389490360388),(1374,1153045213155139737),(1375,35738288791561),(1376,1582191373794443236556237485244420),(1377,15235481813),(1378,1416263395516071695166875080784786096824303620),(1379,101167352111254),(1380,1744450650320982405170890815881220),(1381,1148553157259223190),(1382,1153061707440644297),(1383,16845357180),(1384,8302007697010741919880),(1385,14497276117),(1386,6567734512757298946103),(1387,609131789255712062669834403863),(1388,59380540940324),(1389,74357424408491479600349384),(1390,53331682893845),(1391,1153027620230865041),(1392,1153051260939215024),(1393,9445881511203122495678),(1394,9408947490659057287351),(1395,8560248627436069265541),(1396,129208187396292),(1397,11879563398),(1398,9076811514592278274246),(1399,9445881521099734106305),(1400,77078097838972098397282438),(1401,1044961022799683717),(1402,1040457422299799716),(1403,14698586308),(1404,1031443076219551949),(1405,97318390186118),(1406,797232802361991302),(1407,140203706269879),(1408,137451906982042),(1409,7010564482212260143250),(1410,3691397127),(1411,74356870835014338048475289),(1412,1139539909952176268),(1413,495453140528439334),(1414,83015275585556),(1415,8707786537483153735837),(1416,752158319288533062),(1417,141304223744096),(1418,1107989974287311011),(1419,55617081703874596701413527),(1420,382835108740366361),(1422,382851052867067929),(1423,112711552991389),(1424,129757876101284),(1425,1139536614974365860),(1426,108308070047764),(1427,454914145604149268),(1428,454911396825079828),(1429,3837377677627759034388),(1430,3726679198787327729689),(1431,3726679198787327926301),(1432,436884899660742676),(1433,3579096243393221804052),(1434,486445391383535689),(1435,50583374045252),(1436,968375087236694163),(1437,125907034874034),(1438,50583374045204),(1439,9076838520244976148658),(1440,9334975835989278490781),(1441,7969961814929762885768),(1442,495453140528439366),(1443,436899746758762521),(1444,869292046472691846),(1445,463926292795432998),(1446,391847256133091353),(1447,74356870862036485904154771),(1448,414377898519330836),(1449,140200686010538),(1450,67626139820052),(1451,563003285440184340),(1452,70126220906306276448305305),(1453,69827377856604),(1454,382835107532316680),(1455,69218973125745250625945734),(1456,117658147291287),(1457,1482916),(1458,3837359656632313847816),(1459,14430150857),(1460,135804183290052),(1461,30240126844950),(1462,16980590701),(1463,1144052856703139893),(1464,12953493668),(1465,1008923427942727832),(1466,628947897159993720095179522198),(1467,9408965504506401276067),(1468,1148545463832297670),(1469,83018967040070),(1470,8560194574893215695001),(1471,713079154663467799570886598672),(1472,95118293147793),(1473,69827377741886),(1474,53332421566534),(1475,110513267982481),(1476,10738704531),(1477,17114259626),(1478,828757450333233285),(1479,15503564963),(1480,96768634413196),(1481,131403183644834),(1482,1144045712361414830),(1483,54429986775078),(1484,140203236565190),(1485,9076798002144061571095),(1486,125909249663177),(1487,47834460635158),(1488,67626139820100),(1489,137451705655450),(1490,9445881489759491457184),(1491,14647102133782165250066),(1492,129208187396260),(1493,15772459172),(1494,1153027619291398297),(1495,436896998315434013),(1496,463918596079820822),(1497,1153027619761135750),(1498,869299743725060230),(1499,131406605836410),(1501,9076653869361651925167),(1502,129757741613220),(1503,129757741613093),(1504,869295895434625184),(1505,9076798002144061104275),(1506,563017030879158357),(1507,16845996156),(1508,8560262142083443769353),(1509,7674750854956036792460),(1510,1153027620231053345),(1511,9445881510651823202480),(1512,10293634499191645536262),(1513,94568469995573),(1514,1153027619291398207),(1515,9371815289185559879774),(1516,6420246148357993767059),(1517,11611168925),(1518,423386199232012313),(1520,311984466314865308045613858822),(1521,869299193298288793),(1522,423386199433338905),(1523,65288783381669157729132594),(1524,8523395679932774949014),(1525,127558718357677),(1526,3579091739247999885385),(1527,8781695141208057897161),(1528,14698250387),(1529,31435797966661147397750805),(1530,2576128491667288936085706539925510),(1531,12953493677),(1532,6789226074625692434568),(1533,1044961020786090148),(1534,869299193969508512),(1535,414377898519330841),(1536,1153061708850094270),(1537,129205368406189),(1538,129205368447149),(1539,9408708773487305949344),(1540,104465954168967),(1541,1135006066506367005),(1542,8781690615065086386346),(1543,855784546460819582),(1544,15504023725),(1545,532372554352735999789439778950),(1546,53332622811168),(1547,7121298996998213730457),(1548,9076770979996205891679),(1549,7859258844033771217066),(1550,1013416031782543520),(1551,130307900031154),(1552,1112518865702125732),(1553,9224435015574619545770),(1554,137451705573539),(1555,117112082899085),(1556,120409476751519),(1557,14647012061241271173124),(1558,4686035998007800537153),(1559,120408536825988),(1560,9408947492308190380210),(1561,67103352950441143751065734),(1562,123709756727443),(1563,122060489244826),(1564,981896881704902803),(1565,1135012671427887157),(1566,2150175607069896720337866078683142),(1567,100616925110425),(1568,6494033130150792765585),(1569,5192928283521803088329183917916185),(1570,122602056810528),(1572,1139548708125474840),(1573,130307496837220),(1574,128657491853484),(1575,1053962173263904832),(1576,274854729019061305799199555590),(1577,1053962173263806516),(1578,140754468372532),(1579,50583239294995),(1580,139104127631578),(1581,382836206641291283),(1582,2576128492272046993798200480104454),(1583,17181941933),(1584,3837377677628094578708),(1585,463926291855884326),(1586,30830265051100522454581254),(1587,2576128492272047016320048250077190),(1588,123314344747336099095494722),(1589,17614238568164229386743440200291106820),(1590,436895898602283033),(1591,2097405),(1592,83014805782536),(1593,262470492148165809933201719312),(1594,119688341966159519812812806),(1595,688333048816540436867087261714),(1596,1677885447),(1597,53332421550100),(1598,114905475432480),(1599,8187830322),(1600,8523825231),(1601,25692736069540179337207812),(1602,688333048816540419273290604562),(1603,52232909922324),(1604,427877700808679444),(1605,14462679751585358856222),(1606,15952663001186538795149480332208685060),(1607,139105000005805),(1608,141304223744064),(1609,141304223498319),(1610,5704802324),(1611,105784551419031454325391380),(1612,1107991623554752535),(1613,168797668211071234014984479319514989953044),(1614,46734747738132),(1615,490942942623146004),(1616,6510207008),(1617,11695532999000167858180),(1618,75566940325728392431321220),(1619,46734680629268),(1620,12953510069),(1621,1067448230516883613),(1622,2147688455),(1623,139104999604276),(1624,572024227046498351),(1625,307041169819196846699693965332),(1626,283744370790965268),(1627,106115154485412),(1628,118479416146543790589607942),(1629,9076653869361651925015),(1630,16980484196),(1631,1139541012483932224),(1632,122604070322238),(1633,1135035763589218428),(1634,1148524020133961878),(1635,76168709938840602607198332),(1636,7231902889800170012805),(1637,1148542164492017842),(1638,51987721358538431929761808),(1639,12214222855),(1640,6174711875),(1641,6510313551),(1642,50583642480708),(1643,13466600604851732316226),(1644,477897147109416773485173669941),(1645,386269332112014665571836854288),(1646,2048768509300306193827614299308036),(1647,1153061708850094302),(1648,468430991665971238),(1649,486447590608248900),(1650,33551602663466231138893873),(1651,549493036313624595),(1652,53332488216599),(1653,122604070346814),(1654,46733807747091),(1655,127008962420909),(1656,7527046289180872278148),(1657,549500184615862322),(1658,8523368657784315240595),(1659,828761848782536836),(1660,3984965149814021595204),(1661,1153027619828375712),(1662,572024230268117079),(1663,572024229194113079),(1664,77078097811945552831226054),(1665,8560320693277451428004),(1666,14499438109751106387972),(1667,887309743919513732),(1668,262469585527588075253608267780),(1669,69826370846771),(1670,8560302678878136598664),(1671,21103563479053288078062407182604320830),(1672,38387305919409498479984711),(1673,571992890495377430),(1674,128654404575399),(1675,137451705442451),(1676,76171550863537540275667068),(1677,454892702778163205),(1678,1062962225491771532),(1679,436865108451442708),(1680,959382182841319577),(1681,15369511093),(1682,17181941989),(1683,14497259699),(1684,65289927305007552445276183),(1685,1108012517295702182),(1686,307029079380134328772889460740),(1687,17181941979),(1688,4058752127208774099017),(1689,109407715909654),(1690,972894631594893445),(1691,69826371108955),(1692,9224480051571229081778),(1693,4058752127208035762198),(1694,828753601907531785),(1695,2576170576490284032236265043787782),(1696,118761685950660),(1697,572008833883758630),(1698,51682885673030),(1700,1139540463667945636),(1701,887268507200036962),(1702,68726725304412),(1703,10256632915856673923093),(1704,752161617890566214),(1705,563003286043729945),(1706,1044943427794681989),(1707,4612122915425703338009),(1708,563003285574426644),(1710,21103644591356310488466182758950109190),(1711,982961267046021354363690205188),(1712,4612172464368527310916),(1713,2150185509078721673959301611405318),(1714,122060489285789),(1715,1031449121452834983),(1716,91813382119477),(1717,118780098020886115820675078),(1718,3800421139085892444185),(1719,47833453846550),(1720,563003286044188704),(1721,4612122919273994133529),(1722,463922444504735766),(1723,8560226109437932765329),(1724,53332622319625),(1725,1153061709118496927),(1726,1148555359906701527),(1727,9076798001594171465926),(1728,869290396399935622),(1729,112711553024157),(1730,1108014716520554662),(1731,125907034874022),(1732,129208120172745),(1733,16980590797),(1734,17114833146),(1735,2089213),(1736,982954919004746136508650536964),(1737,140204712976574),(1738,140203236540614),(1739,8523368640188907585670),(1740,972878685253345416),(1741,1040432131048939656),(1742,207996898847158477818741964804),(1743,968391031162069145),(1744,4460688068078809726915169061851819083729092626),(1745,3984965149813551693844),(1746,563009333223923732),(1747,631420150498008126055739801686),(1748,106115020038291),(1749,391847256133115929),(1750,16980123821),(1751,9224358409844088791102),(1752,38387453524891685003911241),(1753,138551350435869),(1754,954846687443263509),(1755,76775276056727385904963737),(1756,1040432681274597526),(1757,15101255893),(1758,328791912003870725),(1759,117111478845593),(1760,74357719596934553291792550),(1761,1031438677367636101),(1762,8560194574893215678609),(1763,8560194574893215678617),(1764,74356059178275094559613072),(1765,7084364974254185283648),(1766,572024229395415071),(1767,7951019038277249810684646955024390),(1768,1148555360443310255),(1769,1153027619828457648),(1771,125908511531209),(1772,70126220906306276716781701),(1773,58337681387912967446831238),(1774,1499317),(1775,631424986976067842369496899746),(1776,1144013822228578430),(1777,1135012671294505025),(1778,8560320675682781823109),(1779,1031434827935907973),(1780,572024229798092847),(1781,3837386685926659637270),(1782,14295793811),(1783,127558718496901),(1784,8560118009301302313093),(1785,1044936280230731909),(1786,1044936280432230533),(1787,563003285104205849),(1788,1107986675685277831),(1789,117108525678739),(1790,950359038251647110),(1791,959382731456159878),(1792,69827377872990),(1793,628947897159989213746773057686),(1794,1135012671294472216),(1795,172883715212100837664991919292865285586950),(1796,572010484829044798),(1797,15772475565),(1798,10537296012),(1799,436900845800628241),(1800,436899746289295377),(1801,999917328065290387),(1802,8412674679794598215812),(1803,77682044239930503630086308),(1804,1108016365787996323),(1805,16980476027),(1806,9076798002144061472947),(1807,135252279746735),(1808,8560190076241860485272),(1809,1044950024864448657),(1810,1107991623554752678),(1811,8560194579841554874513),(1812,127008962560183),(1813,1112518865903722660),(1814,76776013926494733608566938),(1815,62871706564247692854304901),(1816,138551351279669),(1817,1144042962843959422),(1818,3837377684774920298501),(1819,3579060193705750372372),(1820,1126029111405682842),(1821,101167217918085),(1822,463926292661215268),(1823,628949106048811746990665121946),(1824,8560302670631463493768),(1825,9371725201251167871102),(1826,12148048019),(1827,130857454854279),(1828,869282699281612945),(1829,139654957211774),(1830,1031449123533430937),(1831,8707908163813036957892),(1832,8707894650265174311064),(1833,122060489244829),(1834,118761551667333),(1835,14698127500),(1836,1135037412856406140),(1837,74356059205296692592320662),(1838,819754096617070646),(1839,123705595469971),(1840,106113409360005),(1841,12349513861),(1842,12953493637),(1843,1126020316118007965),(1844,120409275383965),(1845,792729753295814796),(1846,9445804952205393264805),(1847,140750441873568),(1848,140204242903215),(1849,9445881489759491326086),(1850,1126029112412356783),(1851,13540261456164526620678),(1852,69827176415279),(1853,100067706183734),(1854,138551351410741),(1855,1482885),(1856,106115086336052),(1857,117111143178404),(1858,17181941995),(1859,140750441922720),(1860,106115624272032),(1861,1507509),(1862,120407261945996),(1863,3984965149813551734804),(1864,486444290798067732),(1865,105011884302430),(1866,1148553157863170223),(1867,21103725760616665366375855197088481352),(1868,106114617524378),(1869,50583239335955),(1870,414377900465627161),(1871,3984965149811403948052),(1872,109960961777736),(1873,918828892520923268),(1874,118211795853513),(1875,391859901523484697),(1876,743153319124181090),(1877,572025878663061566),(1878,53199119402182096639008866),(1879,1148541615004516551),(1880,783715956098834576),(1881,9408947490659057287334),(1882,12953493667),(1883,1135033562820296757),(1884,9224335911640584355991),(1885,571992890495377446),(1887,30239120105491),(1888,12282405037),(1889,283744370790965256),(1890,1482925),(1891,8191327264458348740791),(1892,1108004270019068039),(1893,140204713132261),(1894,1148553160078016695),(1895,118761551634565),(1896,1148544913740734662),(1897,83015275585544),(1898,7969930299079227113481),(1899,1148555359436939479),(1900,8560320691627646886052),(1901,1053968771273293926),(1902,8634058123378244501636),(1903,1053968221517553861),(1904,101553347939368097936900112),(1905,1053965472738410592),(1906,1053962173935091798),(1907,8265006122472333050007),(1908,7010591510956984156304),(1909,1148553157191975062),(1910,3837341646082565283910),(1911,8634085144973324542048),(1912,117112082866375),(1913,74357498235982576751108272),(1914,9334975834339407011985),(1915,1135023667215499317),(1916,76473302901271258052518050),(1917,1012665479947595263106229518340),(1918,1148545463832068262),(1919,140203236311206),(1920,76776124462821993664725045),(1921,972878684850667653),(1922,609136625549371930726565593222),(1923,887268507200036900),(1924,1153061699789250623),(1925,77078097627279823683657872),(1926,9408970009756571443397),(1927,8523224525001167274118),(1928,1053967671761666148),(1929,783714856385847430),(1930,1053962173263577112),(1931,8560320698774472695972),(1932,7231902889800170152069),(1933,1040423333747884166),(1934,869290396399902854),(1935,42208120937321059761590064915854639254),(1936,140200484511891),(1937,5192928283521803664847668568522886),(1938,9445881510651353235601),(1939,1031443076219551877),(1940,1040435979809398934),(1941,589330793883374830065117896774),(1942,7969700589106730508421),(1943,8781713156152967176329),(1944,783712657228300422),(1945,76473302901278407562469462),(1946,79792941346134117385961476),(1947,945853788819996819),(1948,973051398690463094309457543172),(1949,8560226109437932511365),(1950,55617007894376454898761862),(1951,6641557529948280823873),(1952,828748653367836817),(1953,122060489269405),(1954,314473646127153998485709750338),(1955,139102718173357),(1956,8523373152036885569670),(1957,436900847075991583),(1958,3837377681477190885412),(1960,138550546104385),(1961,16980590765),(1962,64079451742694310860136532),(1963,14361993223),(1964,963840145755758654),(1965,572010484829167686),(1968,94568469504053),(1969,8707642415697001283718),(1970,76473007478623960367726726),(1971,2072805),(1972,75566940379783134979580054),(1973,84327261742431616452657158),(1975,55617007876359857164566661),(1976,1139515171276087453),(1977,16980566189),(1978,14497259603),(1979,963869286773473345),(1980,6308945927),(1981,7379400247656378327068),(1982,8486403079599613861916),(1983,16980590821),(1984,87421711753356),(1985,314473646016451012196487979058),(1986,117656267792451),(1987,4686035998008270356545),(1988,21103969127245965758816601282386788358),(1989,8449387998665067561094),(1990,882800645257625733),(1991,1135006072613380124),(1992,1035926880811532353),(1995,9076626847212453888134),(1996,3837386685926861209608),(1997,972895729294418073),(1998,8449581680390435315910),(1999,138550545227805),(2000,41875347351332480070151361445080080406),(2001,55616971023409604486824070),(2002,1135024765921837121),(2003,1135017062092513333),(2004,1182071540700682063872091161532213784660279302),(2005,116004785676358),(2006,135252279746695),(2007,69218825493245865256788121),(2008,55617339782617703566205001),(2009,55617339782617703767531593),(2010,76775276056727937204281497),(2011,4990007613350593870269075122356358),(2012,1026919681556774977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ec4473806d1f6d 0x3e942c188ff11ea 0x341c28348ff86c6 0x3d040308a5b0df2) (w 0x296e1b1815b02b2 0xd8c0af81e71f2d 0x3e5a539ca5b0242 0x296c0908a7300ce)) (q (w 0xd8c0a78fad11fe 0x56a47fc05d1b6e 0x3bda52dc363029e 0x23b2539c583153a) (w 0x296c0818a73153a 0x1746db8fa50b06 0x2a40ed815894b7 0x1b47d08103158e))) (q (q (w 0x53c52d804700ce 0x141402e8db706c6 0x378c0a788ff0dd6 0xe0c46448ff80ba) (w 0x3c0c188885914b7 0x1c141b18db906a6 0x40c1a54a7384ba 0x46c1b18fa514e6)) (q (w 0xd2e02e814f11fe 0x1c3426a856710c1 0x45448e48618b06 0x474090891710c2) (w 0x247c2c189df1f62 0x53c09b8fb5086e 0x215c42a891906c6 0x249c4708e31124a)))) (q (q (q (w 0x53c02e834b14d2 0x3ebc46a405d86c6 0x13c22583fd1316 0x10a428c810308f2) (w 0x13541b189550c86 0x4560a7805d12f2 0x235438e806913f5 0x26341b1811510e2)) (q (w 0x53c7da805d1302 0x4547a388d4822b 0x248208ac05d029e 0x23c408a88b70702) (w 0xe0c490411580ba 0x1744788115131e 0xd4c188801c822b 0x2c521a5c7051b72))) (q (q (w 0x48400e80a9036a 0x184033834b023a 0x974382887106c6 0x6d44388d96836b) (w 0x53c02e81150236 0x160c1b18fb080bb 0x176053805c822b 0x89c6fe83ef0a0d)) (q (w 0x56c1928e3b0092 0x89c40b8504836b 0xd2e0308047064a 0xd8c1a589930369) (w 0x8fc6644479860a 0x12cc22d895a902f 0x14642de84270876 0x56c0af8103037a))))) (q (q (q (q (w 0x218626a8b3707ee 0x79c46e887f13f5 0x267438e836302be 0x26241b188610ace) (w 0x26441c088bf1f6a 0x218602e814f1252 0x1eb479e82b50f35 0x12e427d8d4f02b2)) (q (w 0x11342c281030b5e 0x190c2148515173e 0x2184027806d12b6 0x266c7da898909aa) (w 0x21f40a7832b026e 0x22fc1b1887f12e6 0x17449489910702 0x17443f8d9690c3))) (q (q (w 0x385a47fc861029e 0x1c7432787350436 0x33744ce8e4b0c02 0x3f42b285670ab6) (w 0xff45948b3701d6 0x10cc69589970c8a 0x262447f806d12b6 0x2184382825d0236)) (q (w 0x25cc4a4887d029e 0xb3c1b1805d1322 0x38f44cb411b80ba 0x17408d897e859f) (w 0x23e47808b6e8237 0x1740a7811b08f2 0x46e2758f3680bb 0x53e2758e0301c5)))) (q (q (q (w 0x38a23cc61f0e9d 0x1cd60b48d170de2 0x218637287430c45 0x21f646b83fd1195) (w 0x314247fc07b031d 0x1d3c3898ccf0952 0x204a4aaccff1512 0x1c5468787f70aca)) (q (w 0x298c252842d0e26 0x26062868f591eb6 0x262634e82450c69 0x1d2c15e87c9049d) (w 0x17642ed8b97100a 0x1804248855b0db2 0x26361fe86051e9a 0xa426c87a301fd))) (q (q (w 0x2aca4c9c4f9100a 0x1a5425640b38166 0x1a560b68188895b 0x3fa4cdc48709f1) (w 0xf1a4efc7810f4a 0xc5408d43c78356 0xc5408f811a94d3 0x29ce7b389268237)) (q (w 0x31aa4c6ca231319 0x108254ac5db0bb2 0x1c747a94ab3806e 0x104021833a9637) (w 0x2f7e5d0874a9773 0x387218dc1c50635 0x335c33d4c478dda 0x2b64511840318a3)))))) (q (q (q (q (q (w 0x2aa437c8e2c9993 0x11ea66bcbe9151a 0x2a243a5857d0d3a 0xcec19b82450dba) (w 0x8ec193447b8e06 0x2fa4081847a9a0f 0x2e6c19b447b8862 0x358a5cdc2f90df2)) (q (w 0x200c3a586010cba 0x1b7437083010606 0x291401c845e97d3 0x2e6e3768b9a948b) (w 0x1d0638987411d2d 0x1d043a5869f1991 0x160451183fd0806 0x26c2664c5d70c7e))) (q (q (w 0x342c19a4d0f816e 0x343c6a3c2b70572 0x159c5394d4f8b0e 0x356e38e8c8e94e7) (w 0xc540b48e390031 0x36e633f8c589b6f 0xdfc14583c70311 0x1c7418a81691a2e)) (q (w 0x6c60d88174878f 0x1b9475d824b1a7d 0x3ac62b4dd585f6 0x135426c811698af) (w 0x380e20a86109bc7 0x314270bc6d90c01 0x34a45c14c518916 0x12dc3c44d29866e)))) (q (q (q (w 0x12de35288311072 0x1d3c2dd82bd0c3e 0x1c5419a89a50a2a 0x33fc36e86db0e26) (w 0x33fa70ec583072e 0x23dc477870d0b06 0xde40d8837e9c5b 0x25143868c7e8363)) (q (w 0x3954149801098ff 0x139427383f306f2 0x38e65ed86f90de2 0x21a22a9c4db0aa5) (w 0x2b5c4dd4e55862a 0x3a5e1b48e8a95af 0x3cf475ec2db1cd5 0x2a2780c14b02a6))) (q (q (w 0x63c5c081db1d7a 0xf1c455823100f6 0xe0445288c3054e 0x17447d88530e52) (w 0x3cde74b88de9e07 0x38aa781c05d1e06 0x19144c64e2b8466 0x2db65b68b34931b)) (q (w 0x362c3278d851899 0x9145b688d90e06 0x3d6c23c89809e8f 0x150c46984390b06) (w 0x193c35e86349e9f 0x394c39d87390a3a 0x2db47a388d909d2 0x228438e8f6711ae))))) (q (q (q (q (w 0x3aec7a782450702 0x14e446588c5072e 0x23141cb8ebb1e9e 0xff44c64b6d9e06) (w 0x2db65b688d09e8f 0x2d926a4c6551a91 0x9242178785157e 0x1eac3bd87fb048e)) (q (w 0x3d3e08b87a90f5a 0x1c4c16c87d718d1 0x7146748cff079a 0x3d3c04780890b0e) (w 0x24fa0e2c3971772 0x7141f383ed0c02 0x3d3e1188280927f 0xf1c41a8f5d80c2))) (q (q (w 0x19147dc82e9054e 0x1ca409b893f0c7a 0x29fc79e493f848a 0x18411888ff02a6) (w 0xa9c1e38ea1103a 0x1d3a53fc729115a 0x29fa750c4a9094e 0xc7c07e80eb127e)) (q (w 0x14e428682fb062e 0x91468981030702 0x24fe1cb8ea11d76 0x2432287c30445) (w 0xe5c7508bb9038a 0xf1c41a47c38406 0x7c10f8fb9054e 0x32527afc3170e52)))) (q (q (q (w 0x3c6441a4f6d863a 0xfdc1fe8fb9054e 0x33407584d909fa 0xc5c09b8f6d0f86) (w 0x29fc10d8ebb1a26 0x9146ad893f1ebe 0xe046898ebb0206 0x3c0c5b6872900ba)) (q (w 0x2d023e1c5390a1a 0x54c79e841d05b6 0x3b940a98694883b 0x2c2422b840f0506) (w 0x20fc118807b0076 0x1ca47bb82a7078e 0x44249fc06d062e 0x38744c089a503aa))) (q (q (w 0x2c1407e8111927e 0x3a847ac843905f6 0x29fe75d8245072e 0x29fc4e08f5f0221) (w 0x3aec75082451ab6 0x2c145b6805d1eb2 0x10e4781839705f6 0x1802088c7c30a86)) (q (w 0x19141fe8f4d152a 0x3f40758d5b1246 0x21544898919063e 0x373c3898c688f87) (w 0x45c047808919d2 0x1e1c3c0877b0f5a 0x2a560758cec94ff 0x1ec676ca390565))))))) (q (q (q (q (q (q (w 0xf1c59a88690ce6 0xce41ce824f054e 0x2453f87cd1376 0x87410f88a7152a) (w 0x356c49183fd165e 0x14e448b87c30436 0x1ca402e81370a1a 0x2154489891905f6)) (q (w 0x5b42078c4e8013 0x1ec496803b1612 0xa9c1e388690462 0x247c0368baf114e) (w 0x17408880090a86 0x265b68f030e52 0xec005841d11fd 0x446118806100f6))) (q (q (w 0x38744a381bd0d29 0x44429c893f081e 0x1ec6ad803b1612 0xf1c42380610462) (w 0x40c12288b3054e 0x25746898ebb0702 0x2448e88671266 0x3c0c394805d16da)) (q (w 0xaf40158bde8013 0x1eb43d0879b01fe 0x3a8406781170f52 0x1eb415e879a883b) (w 0x13ec36d8de30e96 0x274a20ecea1083a 0x24fe18387c386d2 0x19145f449d39182)))) (q (q (q (w 0x23025b6c8e711e6 0x2fa60048bdf9d2e 0x1d3c544861f0669 0xe5c2c189811eb6) (w 0xda450489709b9f 0xa9c1e3885892e3 0x52c0884f198e52 0x1746ad8f1911fe)) (q (w 0x44629c800917d2 0x28141e68d4f0b79 0x44445181cd0ad2 0xe5c7508bb90012) (w 0xda44ec41119e06 0x4465f481111a9f 0x10e46e78d4f11dd 0x3c0c00481110a86))) (q (q (w 0x398c434411197d2 0x23845f4ca491412 0x240888e639456 0xda45048a4e8223) (w 0x44479ec8ed149f 0x87c0e240098012 0x232c3228a95131a 0x3d9c46b887d118e)) (q (w 0xe5c7508ebb1a26 0x71607e8d1a8223 0x1b940ea87410d91 0x13640878c9d1baa) (w 0x9240e28a7f01d6 0x335c46c863f0bae 0x3d9c46b88c70e3a 0x2409b81110872))))) (q (q (q (q (w 0x3a8475d8bb905f6 0x3c0c6898103072e 0x2dc2de410f8a1a 0x2b5a088c1d5079a) (w 0x3dcc7a986f10e16 0x3c0c1cb8009021e 0xf3405982d8821f 0x3a8463487d70636)) (q (w 0x1d0615e89548d93 0x3d6c3a781d50852 0x160c70e8dcf134a 0x1f5e1cb8ea11772) (w 0xf3400882d71681 0x2c240c681bd02da 0x184118807b02ae 0x3ddc15383c7107e))) (q (q (w 0x43c7ac87d711a6 0x1746898ebb0206 0x3c0c1cb80090e52 0x45c1238bd0821f) (w 0xadc687424794fe 0x16f415c8d0e92ab 0x161c7a5498d879a 0x13e420289de94ff)) (q (w 0x277e371830109f6 0x107619a841d066d 0x350a23dc47b11e9 0x1f5e1cb85830fae) (w 0x25561e689550b79 0x29fc19a841d039a 0x263220ec3970222 0xc0c3a589df039a)))) (q (q (q (w 0x356c479841d0dba 0x238c426839714fe 0x280c3724cd791d2 0x280e38985d919fe) (w 0x343e04785870d91 0x1b263a782bd0d91 0x1b242be8cc908f5 0x88427e83fd11ce)) (q (w 0x378c0028001019e 0x1ebc3e28d0f022e 0xcdc0818a0318d2 0x238c4268397066a) (w 0xe3a000c8ef11d2 0xc0c78c801f1946 0x356c47980010602 0x335c2b48f731146))) (q (q (w 0x213447187d71182 0x1ca402e8137021e 0x2cda000cf030012 0x2ee420e87d707ce) (w 0x2067c3971d42 0x19147a640019d2e 0x107631f8b44821f 0x231223dc69f0cc9)) (q (w 0x600086659636 0xf3405482d71cd5 0x3cb40ab81bd03b6 0x1b26030823100f6) (w 0x234415388470016 0xe0408188b30236 0xe5c39488ed1a26 0x1d02501ca4f12ee)))))) (q (q (q (q (q (w 0x38243a787418c3e 0x387408981d51d76 0x219c02e88ed1376 0x160c1cb895d1266) (w 0x24000891d1406 0x60008a4f1e06 0x3972004c16d1259 0x39ec194492d86d2)) (q (w 0x243c496838311be 0x296a501c8fb125b 0x23fc527c11b17b6 0x296e18b8f8f155e) (w 0x150c21c8dcf1f49 0x3c0452d4b45862e 0x293c005807b0462 0xc5c7c78aaf168a))) (q (q (w 0x2abe1b48f5094b7 0x8d4113811b1049 0x3d4455783291ea2 0x2f6c42c4aaf9142) (w 0x54c45188ff0236 0x205c4794b4586d2 0x21644ef83f700c2 0xc0c08d8bdb09f2)) (q (w 0x238c2b380cf0dc6 0x4dc47b88a3109a 0x2d144efc9d9102f 0x373c4694b45955e) (w 0x328c6a78e2c9947 0x296c5a285430872 0x8c46764a5b9406 0x247c08d886900f6)))) (q (q (q (w 0x19cc5ed8f890b06 0x246409b8bc51cfa 0x159c38688a710aa 0x296c5a2ce63124e) (w 0x328e1c288da94b7 0xe041c28d4f11ed 0xe1c7314ca39946 0x296c651892719af)) (q (w 0x293c08186c894b7 0x38c41c18d1310f6 0xda44ef46c9872e 0x280c55786c9102e) (w 0x1f5c4b88fa48d93 0x280c36483971eb2 0x2d12364ca5b1946 0x174364892719ae))) (q (q (w 0xe0c79e46c98002 0x4364891d12fa 0x1b2658d88d28003 0x38243a781d50e81) (w 0x3aec7508e1d134a 0xe5c17d8b051eb2 0x1b2636481d58b06 0x3c0c000805d0a66)) (q (w 0x205e58d88a08e83 0x402e8ad30d91 0x228a364c7411e06 0x1c7465747419d2e) (w 0x6d2364c6c91d2e 0x261a0dac34b13ea 0x75661d838303aa 0x38b446f434b8a66))))) (q (q (q (q (w 0xd2e299834b12e3 0x40c6198aa90319 0x1ec01d84131a26 0x46c46480610462) (w 0x38c473e887b17b6 0xd2c61d84e30706 0x277e000805d0d92 0x2db455d89310bf9)) (q (w 0x1d2c37083010606 0x191467f85811a52 0x23cc1fb841311ce 0x8c403d8f270076) (w 0x2f6c42c801f00c2 0x213c2718f510236 0x1c3447488e3109a 0x23dc1cb83851146))) (q (q (w 0x1b241a589df11be 0x25c21a5c05d0002 0x1b2402e834b03aa 0x1e1c3ce41d59d2e) (w 0x1b262998ad28697 0x33823c3cf531189 0x10a428d85150666 0x75433249718c86)) (q (w 0x280e3228aba93bf 0x14041f980611f19 0x1b9c68b450189ce 0x192c2f188690c62) (w 0x253c2dd4a4f8836 0x191450184b71422 0x24641fb8a4f1246 0x249434e88551226)))) (q (q (q (w 0x2f6c2808509129f 0xe441cf89711cfa 0x380473c856b0aba 0x229c2c18f891d56) (w 0xe1c48f89170866 0x246409b85330a7e 0x249c386885710aa 0x1404569891e8a03)) (q (w 0x39f45c7894e949f 0x245c2198971124a 0x33f41c388a70a1a 0xe4438685831cf2) (w 0x253e4938eab073e 0x39f45ed8d1707dd 0x209c285894f0826 0x3e241c8856b0aba))) (q (q (w 0x160c1c388a71d56 0x246409b8501149e 0x249c386885710aa 0x23ec00088e113be) (w 0x2fa2000c05d03aa 0x754000850186d2 0x282471d801c8003 0xc920eac3071492)) (q (w 0x395c771494f8616 0x23c41b481d492e3 0x1c747a988d483ab 0x752527c00113bf) (w 0x24844c781d58706 0x38ca000c001149e 0x1ec58480091b06 0xa9c1e388290462)))))))) (q (q (q (q (q (q (q (w 0xe0445f872911ba 0x26000892900ba 0xda45048de10651 0x4004805d91f2) (w 0x245b7805c8013 0x12bc42040018002 0x1d32004c04110ce 0x2c74445405d8e26)) (q (w 0xf1e1f583e71266 0x24a638a85810e99 0x320a499cb250c21 0x2ffc74e8023043a) (w 0x235c0e98b5d095e 0x47b38b1b1106 0x3d4c4684a4f94fe 0x91a527c71d149e))) (q (q (w 0xbec669889b038a 0x29fc6698954848f 0x1f5c7b3824692ab 0x25540e9889518ae) (w 0xe5c75d8d130222 0x2453f8a4f0656 0x220a123c001078e 0x255638e80011ea6)) (q (w 0x16c0448c851af1 0x10143bd878d0f52 0xbf417f8a65163a 0x1c4c40940898dc6) (w 0x16c2fb878d0dca 0x320a527ca65163a 0x2afc52786db1b9a 0x74c65084af16ba)))) (q (q (q (w 0x3dc18f821d038a 0x35e43a286e494b7 0x320c58e8a4f0bee 0xc7c10e8a5b0736) (w 0x12bc5ae8089038a 0x1d160e98ca101ee 0x10f42dd8f5b18ed 0x1ea43f684090886)) (q (w 0x2c74012877b0eee 0x1dde37182fd05fe 0xae43d78c850e9d 0x15943898d3f18d2) (w 0x46415c8bd0949f 0x293e5278a630e96 0x20d403d86910565 0x86c46b8a4f019a))) (q (q (w 0x343a527c3cd05ae 0x2afc527858700ba 0x2d04788405d9942 0xd441ab816d04d6) (w 0x1c741868c0506f6 0x86c02e8391121a 0xa9c7b98777063e 0x3dc081874511ae)) (q (w 0x25540e98b5d095e 0x3dfc2ad85650e52 0x80c560405d8e3a 0x2afc4e082b70046) (w 0x74c5ae80f7079a 0x3aec6898ea112aa 0x234202ec05d072e 0x24123805d1636))))) (q (q (q (q (w 0x3e4202ec001078e 0x22b44f58a3d1bd2 0x2c4221857d1eee 0x13fc01184d30db6) (w 0x3a742de85b9167a 0x2d744578a7f17fe 0x12bc08180f703a6 0x2b02123c3171166)) (q (w 0x714153c203056e 0x3aec4e083cd157e 0x3ee43a2839705f6 0x177412385651ab6) (w 0x74c5ae84af01ee 0x220445988af1142 0xf1c004838100ba 0x1dda004c001062e))) (q (q (w 0x32242c6405d8112 0x1df44108c750e9a 0x1dc7b2898b043a 0xc3449a89fb0156) (w 0x24ec4b280011132 0x22dc38e887110de 0x22610d88d50702 0x42467f82031919)) (q (w 0x2244858ebb1a26 0x13fc36d84d7005a 0x3a6c5ff8e9d167a 0x226407b886f1276) (w 0x153c3a640898002 0x30ac40c8c750af2 0x327458e80ab080a 0x242c36e86e313f6)))) (q (q (q (w 0x24ec4b289c1063e 0x22dc07b887110de 0x12be34889ce848f 0x1c7443889fb05ce) (w 0x34f41e647778436 0x1c4c659486f828a 0xaf43a5874f0db6 0x91443781cf1582)) (q (w 0x242c1cb8ebb1a26 0x87c10e877706da 0x3dfc4c582470436 0xe0445b88d50112) (w 0x24ec4b28729062e 0x444c871d01ee 0x1d2a004c00912f2 0x1e3402d4089931a))) (q (q (w 0xbfc53282478ef6 0x1723bbc6e305fa 0x27045ff831f0aca 0x3dc0e981451662) (w 0x243636d808880bb 0x24d60e98e9d14fe 0x21ec4fd8c4b139d 0x1a5c587493b932a)) (q (w 0x1d144ca893b178e 0x289c16b89350aca 0x25bc43c8945062e 0x243c10d80f718f6) (w 0x2c44f546978706 0x3dc27f85bd0886 0x135437249358046 0x1410381191277)))))) (q (q (q (q (q (w 0x34fc3d587bf0446 0x25561cc839b18ea 0x1bbc5e386571e2d 0x2ac02b89fb1f4e) (w 0x15943a2899512aa 0x1a5c1cd8399126a 0x31ec598887b121e 0x17401183190436)) (q (w 0xe0c4a2887912de 0x1a5e0e980f7028a 0xcd45138abf054d 0xc640118697072e) (w 0x74c598814500ba 0x263c4a2887912de 0xe0c7188e7d01ee 0x2418b80011562))) (q (q (w 0x1cea004c0091dee 0x5b478a405d8d32 0x1a5e20184fe854f 0x4623a2c1ad1ca5) (w 0x1e1f480071eb6 0x24d63be88190af1 0x9144aac04f0501 0x262e4e889fa92f3)) (q (w 0x1b924c6c385116d 0x50a4e8cc2b09c2 0x945644a3d9af2 0x161c2d88b5d027e) (w 0xbfc5448a63163a 0x270436e86e305fa 0x21544898bff063e 0x10146154a4f81ee)))) (q (q (q (w 0xe3464787db1246 0x1ca442a8913118a 0x293c4904a5b8e3a 0x2448e80011112) (w 0x2abe3ed838c949f 0x2ac6491821d1a59 0x2ac2564c07b10d1 0x215448981771efe)) (q (w 0x2ac638e802d0e52 0x12ec02d87911021 0x5140588ca70886 0x229a582c4ff0b7a) (w 0xb458281c91562 0x248407b84ff1d36 0x2c9600088891563 0x23ec3be81051375))) (q (q (w 0xe34348898b0fb6 0x248c10e821f118a 0x4444871d14e6 0x1ca442b88551226) (w 0x24842b488a70436 0x2448e8a4f164a 0x29ce34e86d0949f 0xc7c3718a5b1639)) (q (w 0x222407b8bff0ad2 0x2448e80011242 0x2c9615d862294b7 0x1a446128ac90565) (w 0x229c68b88c51472 0x222438e8ab10ad2 0x296c10d8a4f0722 0x24490891d0002))))) (q (q (q (q (w 0x31744088ee0949f 0x3dc4154a5b8f12 0x44908889124e 0x152c21a8c189563) (w 0x197432386531c02 0x248c35b86111842 0x134c1fb85fb091e 0x31ec5ab84ff123e)) (q (w 0x24645e286731aae 0x159c38680f71226 0x86c4908889123a 0x247452789271562) (w 0x221a004c0010012 0xc9c1ad82f9019e 0x220a067c8850652 0x33e44280cf045e))) (q (q (w 0x293e34482371a91 0x33243398e1b0e99 0x3b9a558c72915b2 0x1c0c218814f1402) (w 0x1f5c7a38897111e 0xc2c504835b110e 0x444c888b1122 0x89c11a888c829f)) (q (w 0x225c31c888e9593 0x1f5c7a382450d7a 0x1bcc44383350e72 0xc9c517835b05f2) (w 0x22740a78ac90652 0x2204527889b1562 0x222c44880cf0ad2 0x33e0008899110a)))) (q (q (q (w 0xe5c0a7cddd110d 0x240008885019e 0x1f5e347873c819f 0x230244ece071139) (w 0x28be08788f31ab6 0x176407a80e718d5 0x19143008b2b0bb6 0x28bc7b388f307fa)) (q (w 0x23c447488e3109a 0x35946c58c52945f 0x1bdc1bf4ac98e3a 0x18e45f7816d1a2a) (w 0x23d433f86bd18a6 0x315439d8d8b1ea6 0x23a447188f11562 0x3142558c71d0cb2))) (q (q (w 0x33242dd874f0cba 0x23ba5a0c5dd15b2 0x23cc5a089811562 0x23a447187291ece) (w 0x1cea4c0c8e711e2 0x2ac638e8ac90cfe 0x2164259806508c1 0x3d6c7b885bb084e)) (q (w 0x2ac447785450b06 0x1c7468b837b1552 0xe441cb88df061a 0x28bc47386591302) (w 0x23c406781d30002 0x9458249818012 0x15a45198145145f 0x260445180f11563))))))) (q (q (q (q (q (q (w 0x2447880cf03a6 0x254c6778ada9303 0x31324a9c54b1196 0x254c3298b9d13aa) (w 0x1bbc37886e70e36 0x201a341cf7f0d06 0x203440987950e26 0x202a407c4bb101e)) (q (w 0x1c4c38a838f0fc2 0x254c65889b092a7 0x1ca41e68cd11593 0x384453f8ea102ee) (w 0x32b400485bd096a 0x13e256dc0cf03a6 0x33444078487121a 0x16f453f85dd1d42))) (q (q (w 0x74c656811103a6 0x231a486c0cf15b6 0x1ca438589531ea6 0x109c292898295b7) (w 0x40c22784490c8a 0x2afc0a2814309ee 0x161c2d782b91362 0x1d34531874b0afa)) (q (w 0x3a842b28cad15b6 0x10e42a581d3079a 0x293c0bb80090002 0x2d060678981121a) (w 0x46418085df0dc9 0x1f743d5877d0f06 0x337430145df8fb6 0x3d4c39d88d70ce6)))) (q (q (q (w 0x313425f86d0968b 0x3164117827b1196 0x1c6c38c83270646 0x231c5a24b6d8de6) (w 0x13dc5b68b459ea6 0x2afc0a280f501ce 0x161c34e82b91362 0x32b456d874d0e96)) (q (w 0x3a84527855b0aca 0x2d040e983cd05ae 0x243406781770012 0x266c4a9490d9302) (w 0x2244cdccd10db6 0x74c2de8a7f1d42 0x514221880e949f 0x4440788a33194e))) (q (q (w 0x33445278a7f0b7a 0x203e0e985dd1d42 0x244078569102d 0x74c656890d0e52) (w 0x1f741c74817819e 0xe641cd890d8f36 0x1ea2527c1d31942 0x50c08c838f0fb2)) (q (w 0xe6c1cb8a4f0162 0x16e42c185bd1d36 0x2c47b54a4f83a6 0x3c409f81450232) (w 0x16e42de8583149e 0xe5c0e98e9b1942 0x205c39480090736 0x293e06781d3195a))))) (q (q (q (q (w 0x31a47ad869f0859 0x1d240a180070232 0x1e2d780b10972 0x16be341871d1689) (w 0x2e42be858300ae 0x13dc03880070b76 0x32b400080f501ce 0x32842b28adb0ab6)) (q (w 0x1f6c3d587f90fc2 0x1ca41c787dd0f26 0x1022003c0090ad2 0x136437284fd0bb2) (w 0x1442c1811901ae 0x51463480571af2 0x1eac0038c95027e 0x2b6c3ed87e10fe2))) (q (q (w 0x24342b28397071e 0x293c2b489811942 0x205c1cd8399195a 0x2439480cf03a6) (w 0x113c321842e800f 0x1fec2d780518892 0x39c27b81190f5a 0x160c0a2814301ea)) (q (w 0x2dc05980af0afa 0x4650890d000e 0xe6c1cb87290012 0x33c0e98cad0732) (w 0x293c2ad85650ad2 0x832003c981102e 0x13e431086e304a2 0x2ce336829a80e3)))) (q (q (q (w 0x51205cc30b1049 0x3a8456440cf9452 0x51451784fe81af 0x4fc1ad8cba8893) (w 0x1c4ef45af8e0e 0x19b664d8b54800f 0x23ca044ca7f0111 0x196432a88e7021e)) (q (w 0x16f425982e90dae 0x159c5e28f510ce6 0x221447b81d30e1a 0x203c2b289528d07) (w 0x1cca3c9c70d128a 0x19d439948178cee 0x177440b8a11121b 0x50a4c0c5670e1a))) (q (q (w 0x19d40588805174e 0x17742de89810cee 0x26cc33b889c9303 0x44434e823d1136) (w 0x19cc1838b830e96 0x220c3868567178a 0x222e4458841113e 0x39c27985df071d)) (q (w 0x2bc0a2814301ea 0x1d341e6858701ae 0x15942ad879314c6 0x25144b7880f0ad2) (w 0x222057c1d3195a 0x159c044c74d094e 0x74c65680af0e1a 0x3b0448740af9116)))))) (q (q (q (q (q (w 0x177e1cb88db071f 0x111421f80711ad5 0x12ec0a18b310886 0x1eac3e4880d0232) (w 0xe5c63a87950f2e 0x33440e983990736 0x18f416340719d36 0x83412886130c42)) (q (w 0x102421584f90dc6 0x1fbc6b587cb0ff6 0x3d408c87a90f5a 0x2c470881450286) (w 0x196c32f866100e2 0xe641cd83970d6e 0x177474d8cd10ce6 0x74c2de848b0966))) (q (q (w 0x1c42b3898080e3 0x30b46688e9b0e8e 0xe5c5e28c811f0e 0x1c340e983990736) (w 0x74c65685df0ace 0x1a0c0578397029e 0x400480070eea 0x13ac0958526800f)) (q (w 0x2be34686d680e3 0x1a08cc23f1f15 0x1e39f83c909de 0x13fa0a7c21b13e5) (w 0x86c5b1420d9326 0x39a4629423f800e 0x9461868c051b06 0x228a163c037083d)))) (q (q (q (w 0x237c1c28f5104a2 0x1c10d8391072e 0x13bc004823f0e52 0x74c04483c90e7e) (w 0x159c11f8885109a 0x13bc00480010e1a 0x243a128c73f0792 0x74c582444586b6)) (q (w 0x177e01684fe8bbb 0x35a330cb550111 0x15944a9874d0b0e 0x51455f86610ad2) (w 0x16f206bc1d3079a 0x20c2044c0891336 0x325406b46618cc6 0x1e2c02d40d79d42))) (q (q (w 0x27ec77a8c528d07 0x1e4e38e884f02da 0x60c51980270bb9 0x9e0e980f10ad2) (w 0xc341bd8c050f25 0x9c45188c10e3a 0x1c74186837b02c2 0x86c1c8839711be)) (q (w 0x221412888f7000e 0xf2427780090002 0x1b92013c23f0e7e 0x13cc102820712a6) (w 0x3d404489630aca 0x74c06b80f101ce 0x213447188e9004e 0x1c128823f110a))))) (q (q (q (q (w 0xf2427780090002 0x13b46db40078e7e 0x383407180810de2 0x29d2013c1691dce) (w 0x73c3cb4089845a 0x60e24c803a81af 0x244788ec511a9 0x1c39f83c909de)) (q (w 0x2615c89b0800f 0x8bc11382351049 0x9463828b3e847f 0x235a2eec4d51279) (w 0x1964512479393b2 0x1fbe4ec88ca8f97 0x2b62407c2271191 0x12cc22d488b8ce6))) (q (q (w 0x22e04581d8913b 0x10da0ecc1eb02bd 0x1b43e5815b024a 0x10cc7a449538a82) (w 0x371405449818a6e 0x38a4c9c65915d6 0x9fa093c12702ca 0x1964575899304b2)) (q (w 0x4945d8898682cb 0x1c9400c499b8206 0x27ce39389d99b6e 0x28965e38e671985) (w 0x62403d816910b1 0x62a514cbdb031e 0xfb42fe4a2f935a 0x2044ec4a4f87ce)))) (q (q (q (w 0x13b47294a759c1a 0x1c6438d83549593 0x35e0e080d695b7 0x2e5c40987c7049d) (w 0x7062fe8ce30bb6 0x213c42c8c2f1395 0x1c1c58347c78e4e 0x205e2b888169397)) (q (w 0x1c4c38a86db0cd9 0x221476088828cdb 0x23040f58a28960f 0xd8c4eb8b319146) (w 0x1b40ec4b3f960e 0x3c409f41d98a82 0x341419b4b41838e 0x12409680a8968b))) (q (q (w 0x2a7e2f18a9e96db 0x3962559c49b1565 0x17bc6254b978d22 0x97e382825e974f) (w 0x3baa565c7011595 0xc341304bd18e02 0x1c6383807084c3 0x3b325f4c1f31c91)) (q (w 0xda471d4c198e02 0x30b60228c649843 0x39ca093c311024d 0x19446ec4c4b8ed2) (w 0x2d6629c8b5898cb 0x3bca1bbc6ff06ed 0xd8c7854c698dda 0x1cd618a873498d7))))))))) (q (q (q (q (q (q (q (q (w 0x3dba63ac0151f45 0x2c08c4c778016 0x1e4e1b487928233 0x272641cbdb1c85) (w 0x192c782409d9bf2 0x2bc637f8af0990b 0x3da2646c3ed19b9 0xda40da4c9b861e)) (q (w 0x31462518c50836b 0x31ba4c0c5411301 0x12a425b4ca78eda 0x19b6386866c896f) (w 0x3ea23bbc03f0eed 0x334c52d4caf9942 0x32c63b78a6a94b7 0x31aa5acc65116b1))) (q (q (w 0xc3404e4c6b8e02 0x32163828c84813b 0xac2138c64504e1 0x192c54f42b181fa) (w 0x66c54483368c97 0x1b7419b419b833a 0x32920cac1950332 0x2d320cec0110036)) (q (w 0xd6c1284a9f9a16 0x63c03d88aa994b 0x1c1412e83569977 0x335e33b85fc9993) (w 0x337602280430c49 0xc92407c235101d 0x19c04e4ce18482 0x1c144c0825d1b2e)))) (q (q (q (w 0x26063478c48813b 0x142a624c03907dd 0x195c6814ced8836 0x2a7c4c4833a99df) (w 0x1bdc1934989821a 0x342e26d8514953f 0x136c28b4d0f8a9e 0x34f63a386229a53)) (q (w 0x11326a1cd6f1699 0x1b5a01fc045007e 0x4346a140458d26 0x35263938ede9a87) (w 0xcea304c68b0c11 0x27946204d57848a 0x20451749e580ee 0x15626b7c28b1acb))) (q (q (w 0xdfa6c5c52d1402 0x35409f4d978cd2 0x160c36640d581ca 0x195c11b8d029b6f) (w 0x92c1248ac09a07 0x32ea6e2c335066e 0x22940f58e5f17b6 0x227c053890e9b9f)) (q (w 0xc5c59f4dd5872e 0x230a59fcdd5070a 0xe1459f88871b9e 0x3d1259fc3971baa) (w 0x322e64088131916 0x2cc647b83851661 0x2f6c0c78b89198d 0x2cc41c18e3103d6))))) (q (q (q (q (w 0xf2459f8f511c0a 0x331e0368a98967f 0xf2400080071129 0x2cfe59f8dcf8e7e) (w 0x2cfc6eacca71b9d 0x316473488a0967f 0x3766742873d0d22 0x223255ec76d1579)) (q (w 0x2c1a6f0c0130016 0x302a583c89f0706 0x302e5838381014e 0x373c59880a7160d) (w 0x266c0aa4e05960e 0x23244cc895900c2 0x2f6c5c4809d12a6 0x22f40f583631ea2))) (q (q (w 0x381418b838310f6 0x37546058b071b9e 0x9c418e8da2813b 0x1cf2138c3fd0c8a) (w 0x9c63b682710ce6 0x254e3b68c5f11ad 0x23e645808f1061 0xe0c4428ec51105)) (q (w 0x329c583c89f1337 0x260439e4c0b9b9e 0x22c1e649818e72 0x1e0c67288310f76) (w 0x22e75085890b16 0x23a645c56119a9 0x293a045c74b0116 0x322c0458cd10e62)))) (q (q (q (w 0x205c5c183fd1576 0x2072045c70d0e96 0x7ac5ed8b8911fe 0x317a047c8ad1196) (w 0x243c4618cd58eda 0x9c479b4ce5870a 0x22944968abd1202 0x2746058dcf19ca)) (q (w 0x1cc4668820c813b 0xff459a8e3d1916 0x239c1b487ee841b 0xda417488c084e3) (w 0x91410d82830502 0x109c1fb86251446 0x196403687cb1c82 0x1a7c10682710a82))) (q (q (w 0x1c3440b83830bae 0x76454c88a0841b 0x766036865906d2 0x22c04782719662) (w 0x16b4750874b041a 0x9c2045c3830e1a 0x22c322808f0706 0x2f6c5c488c88117)) (q (w 0x19cc10d82b300f6 0x23e0f58b351c7a 0x23dc4dd810314f5 0x76645e81d900da) (w 0x9145c48f5d1191 0x353c47b8ebb17b6 0x256404789990c9e 0x7ac46d82e903b2)))))) (q (q (q (q (q (w 0x373c651808b117a 0x22e04e8b3f1816 0x2282047ce3f1ca5 0x329c045409d98be) (w 0x1e4c479408b9b9e 0x26520ecc89b0706 0x373c04581d912a6 0xda432c8cc68117)) (q (w 0x22541c08f3c83b3 0x2e247aa420d8116 0x9c64688bdb031e 0x225410688b303d6) (w 0x29aa045cdcf0116 0x126c163420d8ca6 0xba41598bfb058f 0x3d4432a868d0466))) (q (q (w 0x1f2e11b8b628f27 0x261a3f7cca7000d 0x290c46489d9186a 0x2fec1fb8415081a) (w 0x23a480cbdb0ca6 0x1c9c73484ed1316 0x21644ec831502d2 0x194c5fd8415081a)) (q (w 0x23e5ed884f0d1a 0x7bc552808113e5 0xc540b48a291c1a 0x23c4514415909e) (w 0xe0c4808e30811f 0x1e4c119808f01ee 0x1fbc3e58f511f3e 0x1c39f84ef0792)))) (q (q (q (w 0x1ec1658a2e811f 0x1bac3e38e6906fe 0x2162276c6f50df2 0x2f6c17484a1082a) (w 0x2f6c42784ec882b 0x39a2276c72702da 0x33fc1c888df061a 0x13b4729857d1706)) (q (w 0x1054340869318a6 0x3d4447b88a30e1a 0x32742028934882b 0xc7c37182fd163a) (w 0x13bc1e380f716a2 0x2b2466142fd826e 0x86c1558d830526 0x3dc2be8c8705fa))) (q (q (w 0xba425088c9019a 0x35bc61c42fd97b6 0x1d341c88e6906fa 0x232418a816905fa) (w 0x2f6c43d82e90942 0xf1c07b896f0cda 0xbf62d6813709de 0x15e42ec8d5f1031)) (q (w 0x3a7464e8cb3080a 0x3dc3a68daf163a 0x153409b84ef078e 0x39a41868c3a8af3) (w 0x1c9c2bc8391072e 0x19b417e8b9702da 0xf1c63c896f132a 0x105407b83831c62))))) (q (q (q (q (w 0x13bc1e481371ea2 0x1fbc04780070b5a 0xbf46538f9e85fb 0x8ec7b142fd800e) (w 0xc9a20ac00b00f6 0x1dc0fe42a18542 0x7f60c681890102 0xff4747873109fd)) (q (w 0x8fc5b145798c8a 0xc1c150837c8cdb 0x1e4e76282fc8543 0x1fc054817106a9) (w 0x2203fc00b00ea 0x130c36840099912 0x33dc626827b04e6 0xdf41bd8b930e4a))) (q (q (w 0x622139c227060e 0x9ec67b47c783de 0x130c0c4852b0da2 0x1d2c34e87c7010a) (w 0x4c5f882730722 0x1c5b18227047e 0x6343c9870d05fa 0x1f1e11a832684e7)) (q (w 0x9ce17e830704e6 0x6323e5c7251b2d 0x9cc3e5869b093a 0x1e4c17e8307011e) (w 0xc9a139c79311b6 0xbf434dc307044e 0x209473f82fc8f97 0x5923e5c1690f96)))) (q (q (q (w 0x1f2c139481986b6 0x1fbc3c988a10f26 0xe3e1cb838e84e7 0x263a580090e99) (w 0x1de41fe84050d05 0x1c4c38a84fd193a 0xf3455f80090db6 0x51465682fd071e)) (q (w 0x25bc0788c95038e 0xe1446d808f132a 0x1e0038ca704e6 0x1802004c35b119d) (w 0x1c344b7408f991a 0x214c79842739902 0xd6c150828b114a 0x8bc19482b30556))) (q (q (w 0x273c1ad88a48543 0x8bc17482a10652 0xbf651488c08543 0x1c8c1c7c76714a9) (w 0x237446a88d30d07 0xa2614487d28f27 0xce23e5c57d17c9 0x320c45f47d38416)) (q (w 0x28423f7c72311ba 0x2b2a435c93710d6 0x2c7c6d3490186b6 0x27ea4a9c90b125b) (w 0xa4c4a98c0f1002 0xdec73481670f26 0x200618387ef06f2 0x326c05480731049))))))) (q (q (q (q (q (q (w 0x345c4618c0f0e02 0x1ce183837b02ce 0x14d40a280551195 0x1e5c2e5877d1ad6) (w 0x2a405584c50f0a 0x2e4c62680150402 0x16643b082cd0cd6 0x235446388d30dfe)) (q (w 0x23fc00e4953995a 0x254c6128293125a 0xcac0b0837918b6 0xdec0b38d171cd2) (w 0x1d9c3ae492d860e 0x2ac3c249539726 0x80414a8eb10efa 0x316c09f80f512a6))) (q (q (w 0x21244638a9d0afa 0xdec0b0837911aa 0x1b924c5c10d060e 0x34142c787d30e22) (w 0x1e143cb88230efa 0x2c7c24147d38f36 0x3d43e980ab0152 0x3d5c28c813f07d2)) (q (w 0x5840038a9d18b6 0x14341bd81671cd2 0xa2c149810d09aa 0xe4c1ca892d1316) (w 0xc1c1c883790796 0x2e4c00a89ac87d3 0x1bfc2cc8761059a 0x1492496c8d511a6)))) (q (q (q (w 0x20fc2cc8a550b8e 0x262e4d6800b009a 0x8ec05f8183139d 0x7477181ff15fa) (w 0xa2c4c580bf90e2 0xf244968c250526 0x59c68b8e6906f2 0x60e183837b030a)) (q (w 0x21c600a82950151 0x7bc54e857d12a6 0x60c0b3837911aa 0x24b6183837b1402) (w 0x26b4241823f1b05 0xa2c1498d171cd2 0x60c086892d06f2 0xfa409b832b1402))) (q (q (w 0x2fc183839106f6 0x24b461282930516 0xfa40c28183021a 0xf247348d1702ce) (w 0xdec1958a0106f2 0x2fe09b83070722 0x22b40b8840f06a9 0x13c02b80a90076)) (q (w 0x316c3e981430156 0x7c11d807f153a 0xf2c003883b0016 0x22a41ca839302c2) (w 0x43426a8c25108a 0xa4c145838f116a 0xdec45088b706f2 0xe1405f8391060e))))) (q (q (q (q (w 0x1f4c01281428307 0x208c54e858f1916 0x5bc05480ab0f36 0x4340c18013019a) (w 0xa2c1c788b509aa 0x22a442288a1116e 0x1c1c98395017e 0xde41bd83850796)) (q (w 0x1ca05fc3070722 0x2d845e882c9135a 0x230c60787930a1a 0x1ce183837906f6) (w 0x60e42989ad1975 0xc1c60789ad1001 0x1e4e5b0890087d3 0xa2c0c183e90a1a))) (q (q (w 0x1c09b8073184a 0xc1c1bc837b070a 0x8ec2a840739a2e 0x23544858c25003a) (w 0x1e4a039cd1700e6 0x1cc45288b7071e 0xdec1c28137017e 0x2c7a039c3070722)) (q (w 0xa2c7348e33135a 0x264446e88bf0526 0x1c1bc807310fe 0x1ce1c283070722) (w 0x5a4193823b08e5 0x26b45ed828b06fa 0x264446e88bf1c66 0x1c9439387ef10fe)))) (q (q (q (w 0xe4400380730e46 0x35ca039c385060e 0x1f1c41240bf8afa 0x345c1bc82950307) (w 0x33c3bd4295860e 0x2ac3cb8d6b18b6 0x159c00a82010152 0xa540c188c71092)) (q (w 0x1cc1e58393072a 0xdec0b38d1702c2 0x2bfa067c3070722 0xc1c1bc8b93017e) (w 0x2fc10a8008817f 0x1cc09b80cf1186 0xc1c1c8837b06f2 0x1a4c20a40099d8a))) (q (q (w 0x33e5868aca817f 0x1d6c35e86c30565 0x1fc6b8857d0ec2 0xdec1e5883b0476) (w 0x22841458293184a 0xc1c1c88379070a 0x127c21c842280ff 0x1d843ad86bd0976)) (q (w 0x35c42de857d0966 0x1e405587891022 0x30e411e80a9090a 0x34009816f02e6) (w 0xdec2b383cb00fe 0xa2c03984ef108a 0xde41c280091142 0xe541c983070722)))))) (q (q (q (q (q (w 0x3df4027889c80ff 0xfdc28c81430b7a 0x10dc26a810d166e 0x1bfc37e88b50a8a) (w 0xf2c277813700fe 0x1cc2b385ad070a 0x1af4150407f8012 0x35c42be8aff0eb6)) (q (w 0x228403f88a50e02 0x1cc1c283cb0012 0x2fc71940098722 0x39a468b81671052) (w 0x237445f8c250526 0x1c1bd83790012 0x261c283070722 0x341c414822f1c89))) (q (q (w 0x1c8c46e88bf17b6 0xc1c00383850012 0x1ce2ab8a128013 0x129c6a2868312c1) (w 0x1fe0038973094a 0x259405fc1d31941 0x26004839100fe 0x258203fcaeb1795)) (q (w 0x85625281839a8a 0x1d742e786b31359 0x2584435423b8986 0x188c220842a847b) (w 0x39a400842958c52 0x8ec37686ab0543 0x2a742be875b0eba 0x1d9c52a88ef021a)))) (q (q (q (w 0x3c8442c8723109e 0x237c3948f5117b6 0x241c883851146 0x1b0c250423b8706) (w 0x3d443ad87610d7a 0xfdc76a88e6871f 0x43459b8d6d0286 0x23bc2a2843711ea)) (q (w 0x13bc09b86ff0dfa 0x16f42be84b3071e 0x8ec47885671ae2 0x1c8c5ed8f2110b2) (w 0xe0c7a888a311be 0x1ca41c883cb070a 0x65c65a423b8012 0x8562538214871f))) (q (q (w 0x1a4c1f4ce2f139d 0x314c1778859098e 0x27ec5ed816d02d2 0x2e2c1bd88a3180a) (w 0xe4418683851ea2 0x24427823b0e52 0x131c17780448477 0x8ee1c1823a808b)) (q (w 0xbbe0d985570b4d 0x23e211dc7230475 0x1ca4004823b16de 0x261a004c0070792) (w 0x1c8c3b38a551b1e 0x10562b286968477 0x108e790880f064d 0x13ea220c0190339))))) (q (q (q (q (w 0x11141a8455189ae 0x11062418440888b 0xc1c211468380ba 0x23dc211c0090722) (w 0x2c43bf46978012 0x31ec50285bd0b22 0x241c8823a8d7b 0xe5435e81448477)) (q (w 0x25bc43c80070726 0x1af62b480f10012 0x263c35e85af121d 0x22f407883070476) (w 0x23dc1e583910d2e 0x111211dc009130e 0x434183890f0e02 0x108c45e8b410206))) (q (q (w 0x2447b80090722 0xbaa11dcd8f0476 0x4fa211c4c505ce 0x360a222c0f70796) (w 0xa4c4e08a250436 0xe441e48e7d06f2 0x24487823b01ee 0x16be11d83c91c62)) (q (w 0x301451282311b05 0xe441e48e7d1a32 0x38c400485af0476 0x63a2d7c23b0792) (w 0x29542cc85270b8e 0x265460889988d2f 0x1ffc10e8207052a 0x1a746bc87891582)))) (q (q (q (w 0x21e43ad87590afa 0x81e086894512de 0xba415986c5050d 0x1ec34b898f040e) (w 0x7c08689870206 0x2d74718804f0436 0x23241e58e7d1382 0x111419983150626)) (q (w 0x243c1b68393072a 0xc5c1c883c9026e 0x1bb4004823b01ee 0x16bc18685af0df2) (w 0x131c1f442078e46 0x2a47348b9715f6 0xdec0b383790516 0x2b0410e831e852b))) (q (q (w 0x59c14580a90156 0xe4c1c88ad506f2 0x9ac25043e985f6 0x9ae186835117a2) (w 0x167c3558c590e79 0x1bfc3b1875b0eb2 0x1116103871d0722 0x3b9405487451d19)) (q (w 0x2b0475e805d0156 0x86c10e86f91612 0x25841c989c107d2 0x1ec00f800b126e) (w 0x2f6c41f8d5b1306 0x3cca00fc3911a2e 0xc34602826b1cd2 0x40c00f89090e02)))))))) (q (q (q (q (q (q (w 0x2f6c68b883f027e 0xe442228f7711a6 0x8ec07b83170012 0x7e1e582070e3a) (w 0x17625284a71a89 0x230c135c76318bd 0x1d8c6ec43e9840e 0x4fc08683e9061a)) (q (w 0x7c10383910702 0x7e1e5823b01ee 0x2672103c6991c65 0x1c00f8009014a) (w 0x2400f899d1c96 0x3d4c46e4009800e 0xd6c6fc401f8e3a 0x8fc190423b860a))) (q (q (w 0x15c02a8dc487d3 0x16be3b38acc888b 0x362a2d1c5a30eb5 0x51234cc4e90b3e) (w 0x16bc4ac4445888a 0x71c00484450d7b 0x11164a2896f01e2 0x190c31183311681)) (q (w 0x1a7422286bd0dc2 0x1c8c76b89991afa 0x1af62668ae0888b 0xea361c0f113e1) (w 0x394a3a2c05f0462 0x3592276c59509da 0x5a468b89d9077e 0xf04099477f8e46)))) (q (q (q (w 0x128424c87448f27 0x59c03d80a905ce 0x2164145829318a6 0x345c1bc8e6906f6) (w 0x209224ccbdb109e 0x1f4e009800b002a 0x1b4c3f7caeb05d2 0x203e4f480a89003)) (q (w 0x20460c680bb0311 0x8fc0b48d17136a 0x3b143e98307064e 0x19a42628c528fa7) (w 0xb9c4e782eb1882 0x6ea262c23100f6 0x16740b382f9138e 0x27ec054849911be))) (q (q (w 0x3af44d684c5136a 0x1dfc42c807b0462 0x242768bdb109e 0x11220ddc7d31ea2) (w 0x1f5416c44498ace 0xb6619d8b45056e 0x37cc5c6864f04c5 0x4344778a6910b2)) (q (w 0x112407a82d90206 0xdb446f80ab144e 0x4dc1df83bd136a 0x213c42680090792) (w 0x74c7a88bdb11c6 0x11542a542d991ee 0x15f45cd852d1bea 0x23bc122810305ae))))) (q (q (q (q (w 0xcd419b8a271ae6 0xc341b688df169a 0x216417c86ed0df2 0x4dc16c8d170932) (w 0x2f6c00484ef0792 0x6ec47888f71ea2 0xb9c4f241bb8fa6 0x203a16cc0a9135a)) (q (w 0x1bfc34b8b8d0df2 0x299c0818987048a 0x3af443d89bb1b56 0x2468c823100f6) (w 0xdb461d8e7d0706 0x6ec18b83c9026e 0x270410d82d888ab 0x115443d83c1077e))) (q (q (w 0xf2473e80f71876 0x108a16cc1bb0706 0x34644d6801100ee 0x14c60289fb1cd2) (w 0x39f416c830d077a 0x6ec1c1887b0792 0x91410d886e85b3 0xdb4211ca671382)) (q (w 0x241e481371876 0x4222ac0f7062e 0x30147348d19052a 0x74c22a830d077a) (w 0xf2473e82d9131e 0x6ee0dd838310f6 0x15942ad84f7011d 0x115676288a085b3)))) (q (q (q (w 0x261a24cc3851146 0x126445e810d088a 0x2d040dd83c91c62 0x38c424c890f117a) (w 0x263a222c1bb0792 0x3c40e384451562 0xf247188499117a 0xd6c06744458376)) (q (w 0x71c078844511ee 0x6ec7188499117a 0x33e6c787230792 0x16a0ddc1c51609) (w 0x3d8446041c78046 0x126676288dc888b 0x3642262c007019e 0x2421144ed843e))) (q (q (w 0x33c48888f901ee 0xf2409b836d000e 0x33544c84009898a 0xf245b7800903a6) (w 0x1c26288f911ba 0x2c241034009819e 0x5a441482310942 0x26440f7818b1d1a)) (q (w 0xb9c45f807717b6 0x1ddc0128b1c840f 0x8cc18f89970dc6 0x12bc07b89490436) (w 0x27ec17380ab16ba 0x1c7445f887f0012 0x23e45b7838111ba 0x1c06783c9098a)))))) (q (q (w 0x244fd820703a6 0xf245b7871d10fe 0x23e446e8381117e 0x1e00380cf098a) (w 0xdfa004c52f1a01 0x3b2a067c3bf0536 0x10fc02d42078e2e 0xb9e37585088537)) (q (w 0x9fa211c1031375 0x3df428d443f8452 0x131612e8efe895f 0x2fea27bcedf0c11) (w 0x182632c82330822 0x2d3a34bc52f0d95 0x1bcc3b046cb8622 0xeef))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139653010686105),(3,5704785945),(4,9408947486809692741830),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(15,17047724158),(19,67706930249879390216454291),(25,70125667490451823923609733),(31,57179973951495),(34,1153049061714403473),(40,12027664489611946131464),(41,137451235827885),(44,1188963496839159812),(45,1188989885118226436),(46,5839167567),(52,7969898764533234868369),(55,900803498022609028),(56,999917878961954963),(57,122606016749714),(63,62871558931741159854276742),(68,1062977070777671843),(69,1026937271796375576),(71,17282012691426659095524608977703845892),(74,14942214005766452543494),(78,140754468175900),(82,2072812),(83,12282405017),(84,95668115996806),(87,9445777926760881848493),(89,1022412784468844706),(92,815249950388797572),(95,53331616079897),(96,1044936279761125521),(103,631424986533206366414949335194),(106,238708374248824851),(107,118477608307068424572575750),(109,5719862362221666539633259202117651),(135,454914145604149284),(136,436899745752399889),(138,55314001523069623900758089),(139,10256777031044749778962),(140,1031419433027993733),(141,118208037331091),(147,945856537733341331),(151,819742003801809042),(152,963857191877664914),(153,963870386419859607),(154,527418074038609775691406917768),(167,12349513765),(178,7416419880578997010566),(190,53332622417941),(193,963822003008692294),(202,571991241227771935),(204,69827175915551),(205,571991241227755547),(206,619044377214654560520776073350),(216,9224353919441487233170),(218,972894629648547993),(221,2048763558144870112939274641022996),(224,1204381815134998452524159677858376845160276014),(226,454910295165779973),(227,1188989886527569929),(234,1008890437559910465),(236,110513066713241),(254,6567820099298134114428),(259,17114833125),(262,140754468774089),(266,14361993295),(277,1058471818326024355),(285,135252212621447),(286,529870376669163829950157144080),(287,12148056210),(291,178283314187578071569095770116),(294,1324087980348203042),(295,1324114368627269666),(296,1040435979876753586),(297,8560081979953923776648),(303,1044962120432017571),(304,127005875363990),(305,1035927981531652258),(309,17114833069),(311,7969745628951495499826),(312,116558971248724),(313,16912474191),(324,737844303674773939675023573027),(330,5071110013759568863693704052908156),(333,9740245701522196865028),(335,14295793747),(336,8633995065285605040261),(337,90716957892709),(339,8633995047142119637016),(344,118780356360881986638880774),(355,116561655931021),(359,76775201828336747751743524),(364,141574248110181199457729880137267545161732),(366,7121240444705097097350),(371,16577634500),(373,7674638256168252833925),(375,123160269340827),(382,98966785204276),(397,123616244075262640916799494),(418,8523427186984063484040),(421,1825629815405912092242252031639556),(422,855785096552431766),(426,1053962173263609884),(440,435807185773713844138603446325),(443,1148544913673740454),(446,12752076954),(455,34636696854548),(481,1148519072331612335),(482,1148522920622030982),(483,116558433640501),(498,3286111874179291240596150509764612),(500,101167217918098),(503,887298196832829572),(504,109412279795844),(505,950348591616016516),(506,1022406185653944452),(511,414377899861377029),(515,11953868503918762827780),(516,11953940561512800755716),(522,454916894383251476),(526,60480052568134),(527,954875284611965060),(528,1026932878649892996),(529,83017289097269),(530,1026937276964839556),(533,179226167279687),(534,179227241021511),(535,179227241136199),(537,14362935495),(538,15436677319),(539,15436792007),(543,8560320675682782068899),(544,9224480051020600803506),(546,98967590502465),(548,4612122914322634711060),(554,12147982364),(567,14942340130748496445506),(568,74355727132375418844422291),(569,923326993851793540),(572,4685936917165657014311),(573,38387896264766051968630826),(574,986377388634980484),(575,1058434982672908420),(577,128657491853447),(586,1153052362061488304),(588,17047134334),(592,1062946280693801093),(597,100617461989529),(598,140754468774061),(599,69520614028083886121254934),(600,83019436843078),(603,18445188629502782599727253331441336326),(605,1513254010118275088),(610,140203236311223),(616,1008921229187940496),(624,14647120165776485146642),(630,119989614136321549866778630),(634,3837377677628765667349),(635,70730720768154582065520845),(640,105565264224320),(649,31435871780660140518457367),(658,999917878962077846),(661,105015240040582),(680,50583642480660),(681,4501428942933745917978),(687,572010485097168925),(699,2150173130585465956269840052797468),(700,563005484463366164),(710,12913153249393756520478),(711,12913288357932669026334),(712,12913288357382577635358),(721,77380661420849020523757727),(723,1008928926708973726),(724,1144037465621479582),(725,1144036915530088606),(727,140202833797321),(750,463922444504834121),(751,414377897445457925),(752,15053020601789300105250),(761,4501496501875354673202),(772,125908377215149),(789,128106528039079),(794,1071984270166769830),(796,1071983719337238694),(805,139103724937389),(816,33551455076002842580369454),(818,16980115520),(819,1144045712898310318),(822,1482898),(833,76473782570676315900756141),(842,14698152093),(843,9445881507353758179488),(844,631424986976054345316255056024),(845,1482915),(850,1648378493627318318),(851,1648386740300103726),(858,1148547113166889158),(859,32947139744651717431099458),(860,1144045712696983726),(862,1153051260469248145),(865,562997787881611289),(868,14430150809),(869,9076766462650938220691),(870,423386197889835033),(922,104464141959315),(928,85772175048732),(930,882800644452352133),(942,1153061708313116862),(943,7674638256168789745804),(955,9408947493956987895987),(956,14352044320389790793794),(957,14499438098204019703812),(958,14647012050793696116740),(960,14794586003383372529668),(961,14794766178158820032578),(962,14610172612439680614406),(963,139104999702592),(964,15089787958356128956422),(967,3252489),(968,3350793),(969,9408803352927704121495),(970,14351918195407746891782),(971,14462598659850004201478),(972,14757800630218742456338),(973,14794640053176776130566),(974,15052948535398095282194),(975,12148048025),(976,3219733),(977,3252501),(979,3350805),(981,3252503),(983,3350807),(984,3219739),(986,3350811),(987,1582186419313723367543556622385158),(991,3252517),(992,3285285),(993,125906229543065),(994,3350821),(995,12148162693),(996,3252519),(997,1004350551364132889),(999,3350823),(1000,3219755),(1003,17181941965),(1004,3219773),(1008,3350845),(1012,3350847),(1013,959367336682528915),(1015,1450142),(1016,3252549),(1017,3285317),(1018,3187015),(1020,3252551),(1021,3285319),(1022,2679079),(1024,1153052362329948318),(1025,486445941139071012),(1026,14610298737421724516418),(1027,572024230066503727),(1028,3187039),(1029,15053020595190753755202),(1032,10537353361),(1033,14499618272979467206722),(1034,89070240825423),(1035,563017030409297997),(1036,7416415375879858012294),(1038,900808995714924616),(1042,94568872820868),(1043,16846094549),(1044,1144003375592931454),(1045,4612122914324044087316),(1048,33551602663466231138893870),(1050,1026909785281298532),(1053,729668911339962396),(1054,1035916984536039526),(1055,963859390498111574),(1059,954852191243370580),(1068,810737003167514676),(1070,126456052408487),(1072,314468205850267247214774861862),(1074,572010484829167638),(1076,864780198695960640),(1080,94019184214160),(1081,564532698138107373520033136656),(1086,1026930677746671685),(1093,130299040931876),(1094,729666712316706840),(1097,7121298996998213705881),(1109,819744202422255670),(1112,139100973080730),(1124,1134996176338190460),(1127,57430765657770610398552216),(1138,137450900168863),(1141,75566497671433415650746522),(1151,95118494507141),(1154,120895681248669875870777348),(1158,563017030812082268),(1162,1148524018590261382),(1165,117112082374789),(1172,69825498669118),(1173,77077581325616841105809542),(1175,140754468470848),(1176,170159296342070071981092670829848590073860),(1177,71335183677927803335647252),(1178,168796006615221842187011064880922290601988),(1180,108312365498509),(1181,549493036448129074),(1182,463922444504809545),(1183,15369412761),(1184,959355790870757508),(1185,117110001942660),(1187,1053962173800874068),(1189,986377389238960260),(1191,101167217803411),(1194,1044931881714614281),(1195,972878684850667655),(1199,495231632795855984555747049604),(1201,19949194651676926294409220),(1203,869299193298264217),(1205,12064467880474358890500),(1206,224858449903644),(1208,8634085144973324419168),(1210,118210252169369),(1212,1044931881579372553),(1213,8449581680389965529224),(1216,140754468143128),(1218,8449581680389965529241),(1220,574474000999981850562608422937),(1222,1008892086827352129),(1225,7416419875631194685574),(1229,83571272851480),(1231,1031443076219551945),(1232,436899197472735261),(1233,423386197889835030),(1234,436896996973273119),(1235,391858252256043033),(1236,1040432681274704008),(1237,900819442350571592),(1239,106115086336028),(1240,2877912777171212042246),(1241,1153052362330136749),(1242,140200551514246),(1243,8560230599291517042833),(1244,1153052362061652113),(1245,34088551882774),(1246,9445602261634255102097),(1247,2150158270771006118228631549427716),(1248,30240126828564),(1249,9408852905719825440925),(1250,140754468946149),(1252,9445795941157780619409),(1253,7932928714643804045465),(1254,1153027620231094448),(1256,540388671385284996306840201641253796888580),(1257,125905625358388),(1258,1044961022799421613),(1259,12349530293),(1261,14295793843),(1262,8560149538896942063752),(1263,16980377696),(1264,563003286043754525),(1265,128106527227976),(1267,4058752127205888016406),(1269,23576710020813959689478148),(1270,75318694191126),(1271,1153027620230914201),(1274,14497259667),(1275,9076798002144061595846),(1276,9445777926758532939921),(1277,9224196290704877682822),(1278,122604070322286),(1279,572010485164728352),(1280,100065961246871),(1281,499958389288804420),(1283,125908377288837),(1284,12349513875),(1285,9076770979996407218326),(1286,1148557008569901229),(1287,118761551708229),(1288,2150158270771006118235229424582662),(1290,1153052362061512897),(1291,1031434827734499481),(1292,572024230066839646),(1293,9408708773487305965718),(1294,959364587500781715),(1295,954858789118541908),(1296,124809067012292),(1297,56631627382820),(1299,76168968148188647481917488),(1301,101715093749812),(1302,125356473622628),(1304,7121222426457894232200),(1305,436895897662758932),(1306,8449514106052710547592),(1307,8707908163813708046537),(1308,1450048),(1309,9408839395470833500310),(1310,3579091706258489786385),(1311,563003285440069652),(1312,8707908161613006905520),(1313,47834460618772),(1314,574473094970082794893888233608),(1315,14698610901),(1316,12349513891),(1317,135252883726493),(1318,12148162733),(1319,59380608049219),(1320,117108324352147),(1321,106114751643782),(1323,1044941228704391304),(1324,106115154436246),(1325,172881056634402425068398018199786461724678),(1326,193137991266166129909121024006),(1327,855785096552407190),(1328,106115691053190),(1329,572024229395619902),(1330,3726625153942532038681),(1331,34088551882790),(1334,574469467638996418572978274436),(1335,9408978994412817670278),(1336,1044936279626678336),(1337,1062977069368344687),(1338,119858378547347),(1339,1044931332428554376),(1340,8560320698775009566884),(1342,12953493682),(1343,572010485164548127),(1344,3837377677628564643910),(1345,1153061707910348975),(1346,16577446042),(1347,855785096552333462),(1348,69825297104947),(1349,468414498119122961),(1350,8523368657784919367830),(1351,128105184821300),(1352,9408979015304679530630),(1353,7563944286425543966854),(1354,46733808017427),(1355,9408668240540568117398),(1357,572025879535296567),(1358,51682885672982),(1359,15235195044),(1360,139103724937412),(1361,8560320675683251806344),(1362,9224173766109469737094),(1363,563009333559468052),(1364,139653010940059),(1365,137450900111423),(1366,125906430828680),(1367,217711624323100),(1368,3579051173862111911956),(1369,125357748953229),(1370,1107991623554752662),(1371,1044936280432205960),(1372,1148524020670529670),(1373,499958389490360388),(1374,1139534414273028249),(1375,35738288791561),(1376,1582191373794443236556237485244420),(1377,15235481813),(1378,1416263395516071695166875080784786096824303620),(1379,101167352111254),(1381,140200082071702),(1383,16845357180),(1384,8302007697010741919880),(1385,14497276117),(1387,4990007617582793217391283436707893),(1388,59380540940324),(1389,1139548708125507612),(1390,53331682893845),(1391,1153027620230865041),(1392,1153051260939215024),(1393,9445881511203122495678),(1394,9408947490659057287351),(1395,8560248627436069265541),(1396,129208187396292),(1398,9076811514592278274246),(1399,9445881521099734106305),(1400,9408879932815281692806),(1401,1044961022799683717),(1402,1040457422299799716),(1403,14698586308),(1404,1031443076219551949),(1406,797232802361991302),(1407,140203706269879),(1408,137451906982042),(1409,7010564482212260143250),(1410,29319845709387882234544132),(1411,138548666179608),(1413,495453140528439334),(1414,83015275585556),(1415,8707786537483153735837),(1416,752158319288533062),(1417,141304223744096),(1418,1107989974287311011),(1419,55617081703874596701413527),(1420,382835108740366361),(1421,2072749),(1422,382851052867067929),(1424,129757876101284),(1425,1139536614974365860),(1426,4058752127208773902383),(1427,454914145604149268),(1428,454911396825079828),(1429,3837377677627759034388),(1430,3726679198787327729689),(1431,3726679198787327926301),(1433,3579096243393221804052),(1435,50583374045252),(1436,968375087236694163),(1437,125907034874034),(1438,50583374045204),(1441,7969961814929762885768),(1442,118779397026608461018873860),(1443,436899746758762521),(1444,869292046472691846),(1445,463926292795432998),(1446,391847256133091353),(1448,414377898519330836),(1449,140200686010538),(1450,67626139820052),(1451,563003285440184340),(1452,1040449724913057945),(1453,69827377856604),(1454,382835107532316680),(1455,69218973125745250625945734),(1456,117658147291287),(1457,1482916),(1458,3837359656632313847816),(1459,14430150857),(1460,135804183290052),(1461,30240126844950),(1462,968374536876777616),(1463,1144052856703139893),(1464,12953493668),(1465,1008923427942727832),(1466,628947897159993720095179522198),(1467,9408965504506401276067),(1468,1148545463832297670),(1469,83018967040070),(1470,8560194574893215695001),(1471,713079154663467799570886598672),(1472,95118293147793),(1473,69827377741886),(1474,53332421566534),(1475,110513267982481),(1476,10738704531),(1478,828757450333233285),(1479,15503564963),(1480,96768634413196),(1481,131403183644834),(1482,1144045712361414830),(1483,130306759041148),(1484,140203236565190),(1486,125909249663177),(1487,47834460635158),(1488,67626139820100),(1489,137451705655450),(1490,9445881489759491457184),(1491,15906676860),(1492,129208187396260),(1493,15772459172),(1494,1153027619291398297),(1495,436896998315434013),(1496,463918596079820822),(1497,1153027619761135750),(1498,869299743725060230),(1499,131406605836410),(1500,4161200135),(1501,9076653869361651925167),(1502,129757741613220),(1503,129757741613093),(1504,869295895434625184),(1505,9076798002144061104275),(1506,563017030879158357),(1507,16845996156),(1508,8560262142083443769353),(1510,1153027620231053345),(1511,9445881510651823202480),(1512,140200014823574),(1513,94568469995573),(1514,1153027619291398207),(1515,9371815289185559879774),(1516,6420246148357993767059),(1517,11611168925),(1518,423386199232012313),(1519,11543978036),(1520,311984466314865308045613858822),(1521,869299193298288793),(1522,423386199433338905),(1523,65288783381669157729132594),(1524,106113140965521),(1525,127558718357677),(1526,3579091739247999885385),(1527,8781695141208057897161),(1528,14698250387),(1529,31435797966661147397750805),(1530,2576128491667288936085706539925510),(1531,12953493677),(1532,6789226074625692434568),(1533,1044961020786090148),(1534,869299193969508512),(1535,414377898519330841),(1536,1153061708850094270),(1537,129205368406189),(1538,129205368447149),(1539,9408708773487305949344),(1540,104465954168967),(1542,8781690615065086386346),(1544,15504023725),(1545,532372554352735999789439778950),(1546,53332622811168),(1547,7121298996998213730457),(1548,140202900865207),(1549,7859258844033771217066),(1550,1013416031782543520),(1551,130307900031154),(1552,99517748945029),(1553,9224435015574619545770),(1554,137451705573539),(1555,117112082899085),(1556,120409476751519),(1557,14647012061241271173124),(1558,3763460089245669244944),(1559,120408536825988),(1560,9408947492308190380210),(1561,67103352950441143751065734),(1563,122060489244826),(1564,981896881704902803),(1565,1135012671427887157),(1566,2150175607069896720337866078683142),(1567,100616925110425),(1568,6494033130150792765585),(1569,5192928283521803088329183917916185),(1570,122602056810528),(1571,999917878962077875),(1572,887299847174111366),(1573,1148524020200898694),(1574,128657491853484),(1575,1053962173263904832),(1576,4575283480919508918338),(1577,1053962173263806516),(1578,140754468372532),(1579,50583239565331),(1581,382836206641291283),(1582,2576128492272046993798200480104454),(1583,17181941933),(1584,3837377677628094578708),(1585,463926291855884326),(1586,8523368657784583823493),(1587,2576128492272047016320048250077190),(1588,8560329682882506678448),(1589,1148518522240049296),(1590,436895898602283033),(1591,2097405),(1592,83014805782536),(1593,262470492148165809933201719312),(1594,6789181033131055235208),(1595,6789185531782209126533),(1596,1677885447),(1597,53332421550100),(1598,114905475432480),(1599,138546988474418),(1600,8523825231),(1601,1144009423846613118),(1602,8523427186984063516806),(1605,68725584339012),(1606,250093812170447533423001124868),(1607,139105000005805),(1608,141304223744064),(1609,141304223498319),(1611,105784551419031454325391380),(1612,1107991623554752535),(1614,46734747738132),(1615,490942942623146004),(1616,6510207008),(1618,1040435979809628338),(1620,12953510069),(1621,1067448230516883613),(1622,2147688455),(1623,144295842370688724872495736458395047297030),(1624,139103792046273),(1627,106115154485412),(1628,118479416146543790589607942),(1630,16980484196),(1631,1139541012483932224),(1632,122604070322238),(1633,1135035763589218428),(1634,1148524020133961878),(1636,1040435979809603734),(1637,1148542164492017842),(1638,51987721358538431929761808),(1639,12214222855),(1640,6174711875),(1641,6510313551),(1642,16980385965),(1643,4612154448320548937796),(1644,477897147109416773485173669941),(1645,386269332112014665571836854288),(1646,57181517660167),(1647,1153061708850094302),(1648,1031425481885761669),(1649,486447590608248900),(1651,549493036313624595),(1652,53332488216599),(1653,122604070346814),(1654,125908578640005),(1655,1031443076219478180),(1656,7527046289180872278148),(1657,549500184615862322),(1658,8523368657784315240595),(1660,3984965149814021595204),(1661,1153027619828375712),(1662,572024230268117079),(1663,572024229194113079),(1665,1031443076219478197),(1666,14499438109751106387972),(1668,262469585527588075253608267780),(1669,51683154124870),(1670,8560302678878136598664),(1671,51133398310982),(1672,38387305919409498479984711),(1673,571992890495377430),(1674,128654404575399),(1675,137451705442451),(1677,454892702778163205),(1678,1062962225491771532),(1679,436865108451442708),(1680,959382182841319577),(1681,15369511093),(1682,17181941989),(1683,14497259699),(1684,51683154124822),(1685,1108012517295702182),(1686,307029079380134328772889460740),(1687,17181941979),(1688,4058752127208774099017),(1689,109407715909654),(1690,972894631594893445),(1691,69826371108955),(1692,9224480051571229081778),(1693,4058752127208035762198),(1694,38387232159456451948437542),(1695,2576170576490284032236265043787782),(1696,118761685950660),(1697,391851654649405465),(1698,51682885673030),(1699,571991241227903023),(1700,1130532164700119237),(1701,887268507200036962),(1702,68726725304412),(1704,752161617890566214),(1705,563003286043729945),(1706,1044943427794681989),(1707,91813382119446),(1708,563003285574426644),(1710,21103644591356310488466182758950109190),(1712,4612172464368527310916),(1713,2150185509078721673959301611405318),(1715,1031449121452834983),(1716,91813382119477),(1722,463922444504735766),(1723,8560226109437932765329),(1724,53332622319625),(1725,1153061709118496927),(1727,9076798001594171465926),(1728,869290396399935622),(1729,112711553024157),(1730,1108014716520554662),(1731,125907034874022),(1732,129208120172745),(1734,17114833146),(1735,2089213),(1737,140204712976574),(1738,140203236540614),(1740,972878685253345416),(1741,1040432131048939656),(1742,207996898847158477818741964804),(1743,968391031162069145),(1744,4460688068078809726915169061851819083729092626),(1745,3984965149813551693844),(1746,563009333223923732),(1748,106115020038291),(1749,391847256133115929),(1750,16980123821),(1752,38387453524891685003911241),(1753,138551350435869),(1754,954846687443263509),(1755,4685909891718998056985),(1756,16980484314),(1757,15101255893),(1758,328791912003870725),(1759,117111478845593),(1760,74357719596934553291792550),(1761,1031438677367636101),(1762,2089281327771814240621441486815236),(1763,8560194574893215678617),(1764,74356059178275094559613072),(1765,7084364974254185283648),(1766,572024229395415071),(1768,1148555360443310255),(1769,1153027619828457648),(1771,125908511531209),(1773,58337681387912967446831238),(1774,1499317),(1775,631424986976067842369496899746),(1776,89070643503128),(1777,10256772556582583205911),(1778,8560320675682781823109),(1779,1031434827935907973),(1780,572024229798092847),(1781,3837386685926659637270),(1782,14295793811),(1783,127558718496901),(1784,8560118009301302313093),(1785,1044936280230731909),(1786,1044936280432230533),(1787,563003285104205849),(1789,117108525678739),(1790,950359038251647110),(1791,959382731456159878),(1792,69827377872990),(1793,8707908163812029923461),(1797,15772475565),(1798,10537296012),(1799,436900845800628241),(1801,999917328065290387),(1802,8412674679794598215812),(1803,553999935549767716),(1804,1108016365787996323),(1807,135252279746735),(1808,8560190076241860485272),(1809,1044950024864448657),(1810,1107991623554752678),(1811,8560194579841554874513),(1812,127008962560183),(1813,1112518865903722669),(1816,138551351279669),(1818,3837377684774920298501),(1819,3579060193705750372372),(1820,65289853522529362294055046),(1822,463926292661215268),(1827,130857454854279),(1830,1031449123533430937),(1831,8707908163813036957892),(1832,8707894650265174311064),(1833,122060489244829),(1834,864789545618538560),(1835,14698127500),(1837,74356059205296692592320662),(1840,106113409360005),(1841,105563384447028),(1842,12953493637),(1844,120409275383965),(1845,792729753295814796),(1846,9445804952205393264805),(1847,140750441873568),(1848,140204242903215),(1850,1126029112412356783),(1851,13540261456164526620678),(1852,69827176415279),(1854,138551351410741),(1856,106115086336052),(1857,117111143178404),(1859,140750441922720),(1860,106115624272032),(1861,1507509),(1864,486444290798067732),(1865,105011884302430),(1866,1148553157863170223),(1867,1482905),(1868,106114617524378),(1869,50583239335955),(1870,414377900465627161),(1871,3984965149811403948052),(1872,8523472958),(1873,918828892520923268),(1874,118211795853513),(1875,391859901523484697),(1876,743153319124181090),(1877,572025878663061566),(1878,53199119402182096639008866),(1879,1148541615004516551),(1881,9408947490659057287334),(1882,12953493667),(1883,1135033562820296757),(1884,9224335911640584355991),(1886,96218878607500),(1887,30239120105491),(1889,283744370790965256),(1890,1482925),(1891,8191327264458348740791),(1892,1108004270019068039),(1895,118761551634565),(1896,1148544913740734662),(1897,83015275585544),(1900,8560320691627646886052),(1901,1053968771273293926),(1902,8634058123378244501636),(1903,1053968221517553861),(1905,1053965472738410592),(1906,1053962173935091798),(1908,7010591510956984156304),(1910,3837341646082565283910),(1911,8634085144973324542048),(1912,117112082866375),(1916,76473302901271258052518050),(1917,1012665479947595263106229518340),(1918,1148545463832068262),(1923,887268507200036900),(1924,1153061699789250623),(1926,9408970009756571443397),(1927,8523224525001167274118),(1928,1053967671761666148),(1929,783714856385847430),(1930,1053962173263577112),(1933,1040423333747884166),(1934,869290396399902854),(1935,42208120937321059761590064915854639254),(1936,140200484511891),(1937,5192928283521803664847668568522886),(1938,9445881510651353235601),(1939,1031443076219551877),(1940,1040435979809398934),(1941,589330793883374830065117896774),(1943,8781713156152967176329),(1946,79792941346134117385961476),(1948,973051398690463094309457543172),(1949,8560226109437932511365),(1951,6641557529948280823873),(1952,828748653367836817),(1953,122060489269405),(1958,3837377681477190885412),(1959,8560081978854546145413),(1960,138550546104385),(1965,572010484829167686),(1971,2072805),(1978,14497259603),(1980,6308945927),(1981,7379400247656378327068),(1983,16980590821),(1984,87421711753356),(1985,314473646016451012196487979058),(1986,117656267792451),(1996,3837386685926861209608),(1997,972895729294418073),(1998,8449581680390435315910),(1999,138550545227805),(2005,116004785676358),(2009,55617339782617703767531593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42013c315004d 0x12846c18e570d02 0x22d23bfc23100f6 0x1a2c36b44af895e) (w 0x1f5600388d08fa7 0x10d42678f1b06ed 0x1a5c2d785c90352 0x28ec37f8ec90012)) (q (w 0x26297859909c6 0x3c841bf83bf0165 0x2d8c113823f02d2 0x1c8c18388a10df6) (w 0x1f5427186ff070a 0x1e4c52840b39ea2 0x2d8c11f81691e42 0x2cc7a883851142))) (q (q (w 0x2ce46d87d5026e 0xdde2548e770d4d 0x3b0a34bc48d0bf9 0xd641a746a7832e) (w 0x190c3124793860a 0x3c7400047d58852 0x6844dd480f83ea 0x83c109834e90d7)) (q (w 0x21be38f8d38841f 0x20d2098c1a90261 0xfca44ec83d0c7e 0x3c3437d4901845a) (w 0x2402484c5091862 0x1c5c39d49018482 0x235c51188d89217 0x24b602489569223)))) (q (q (q (w 0x6d628286f90369 0x1c8c68b8169019d 0x3f416c8f4c819f 0xff43228b2b01d6) (w 0x230c1c88ba285b3 0x1e0c3898cff0e9a 0x16e460a857b1036 0x13940b68e530afa)) (q (w 0x1c7439d8db90a9a 0x74c39488cd118e 0x269a2bdc8d102ee 0x8408084dd0536) (w 0xe94086813f0286 0xe1400385910706 0x1e143d1878f0b7a 0x32b43cd87e71046))) (q (q (w 0x74c2dc81a31942 0x34c06886e48537 0x4fc0a180210202 0x1c043278ae481a3) (w 0x2be32a80ae874b 0x30b23c7c25518e9 0x1e8e28b85150226 0xde23f3c6fd1d65)) (q (w 0x3c471b481b8532 0xd3c5c383c4926f 0xa2c74c49498e02 0x2c6c44149539b02) (w 0x25962c1851a92af 0x24324c1c4cd0da9 0x1c946a4490d8e1e 0x26462c18be49317))))) (q (q (q (q (w 0x2f6c013877f10d1 0x34ec784851a8eff 0x1dfa4cbc10d1a86 0x2bda3bfc8c51472) (w 0x3d41ff49ad87ee 0x271e10d8a7087ff 0x38da28ec51d0865 0x7440a149cf81de)) (q (w 0x15f46ba49d980ae 0x16b45898c6e93cb 0x2bcc11483f093d3 0x27c66778657130a) (w 0x215c427838310f5 0x104c2058edc93e7 0xcd40cf8116940b 0x1d946374a138672))) (q (q (w 0x34246b18cd6944b 0x2982514c4dd09b6 0x28be1f183db03e6 0x28ee275811f0a51) (w 0x29463278c6904a1 0x109601b849b0849 0x252ac6571c05 0x13a42918aed0b3e)) (q (w 0x1b4328828289d3 0x1ec0b4886894d3 0x29ae5ed818f0312 0x39f2538cd4d0bfd) (w 0x1bf44374a6b94d6 0x190c214899694f7 0x1c9c3928eda932f 0x36041ba818a9533)))) (q (q (q (w 0x2041728ebd0552 0x8c4706883c9593 0x2f6c54c80811592 0xe1c75b88d91176) (w 0x62a54cc72910ee 0x2e2441e4ac992a6 0x294a566cbdb11fe 0x2b561f183dd0762)) (q (w 0x2d1a572c4050ef9 0x1bfc3ac4aeb8ad2 0x16441ce880695f7 0x1fb440487950ef2) (w 0x42401284870812 0x16e457584430162 0x4fc5198c7b16aa 0x10262b480f1028a))) (q (q (w 0x1c6c38c868f1db5 0x4fa221c7390e7a 0x3e720dfc109037e 0x1cca403c4c90a76) (w 0x1842404c7110aba 0x194c51b4aeb846e 0x2c2624885bc946f 0x3a8a589cec511b1)) (q (w 0x11d472b816d006a 0x3adc58d88d8963f 0x2cae1e48b1311ea 0x254c1458185055d) (w 0x95421f4b319b02 0x2cd60308de4887f 0x2b7c78e8e9518d5 0xbcc3b48c070e02)))))) (q (q (q (q (q (w 0x199c35e4b3f86be 0x133404d86590daa 0xea41d58bd88ccf 0x21dc0b48d1712a6) (w 0xe1c45d8a99124a 0x2a6658988f511b2 0x1ec75e8d8111fd 0x2f6c54c883d0462)) (q (w 0x21dc1c388bb11b2 0x1dbc4cc8b1311ea 0x3b6a41ecb2b124a 0x254c349868102da) (w 0xbcc43b8acd1662 0x2ae47914925924a 0x110c4cc4a998dfe 0x249446c4443870e))) (q (q (w 0x2c4c22188f491b3 0x236445d4443907a 0x2012221cb2b0886 0x13b43ed483d89da) (w 0x270479c8cb89177 0x1b41b5828691b3 0xf640d78a5291eb 0x14fc4c241af8312)) (q (w 0x3c740a58a58924b 0x1a0c343873a8297 0xe9c18683788d07 0x15e607b8578930b) (w 0x5c189807306f5 0xdf418a80729333 0x1d6c4cc8b9306f2 0x3d3a039c7230eb2)))) (q (q (q (w 0x33ac43f405f80be 0x21b429789c30a4a 0x26660268049169a 0x1ec4072810501b5) (w 0xe8c3f287e30efa 0x2f44429885b007a 0x5400580131052 0x212a06dc0490096)) (q (w 0x3be424147b19636 0x1cec1bc8e69183e 0x27cc3f1c0a1002a 0x270c1c0883a9387) (w 0x4c0058869109e 0x1b9c186835b002a 0x1dc463749c39812 0x30241af89c28ee3))) (q (q (w 0xc8c42749c390a6 0x21a43d8887b0706 0x4c4e183a70682 0x214c18680150016) (w 0x1ca411d89f28683 0x1240258357074e 0x1ec443d423b861a 0x8ee42983410476)) (q (w 0x2baa1a0c4e50905 0x24b23d8c63d0d12 0x289443d485386d2 0xe041c389c390ae) (w 0x1be43758682959b 0x14145238717104a 0x4c0ab81e913e6 0x11c00a800b0092))))) (q (q (q (q (w 0x1a0c566883a8d07 0x213c00a800b0026 0x86c51888248d07 0x5400580131382) (w 0x2b3611d804b008e 0x24b40ab83d518dd 0x11c024838710f6 0x20ec0f48156925b)) (q (w 0x213c3418001125a 0x2c00980470092 0x2092341c853002a 0x54009800b04d6) (w 0x20ec43d81e90002 0x211c00e85690ace 0x54009800b0d06 0x19545f5884a84d7))) (q (q (w 0x116c42f83fd10ea 0x14944368b3707ee 0x16e42de857d0966 0x11c02481bd04d6) (w 0x1a0c423801d009a 0x55c00a80130016 0x4fa0abc0470092 0x2cca135c1090386)) (q (w 0x1ce222dcbe5021a 0x1bc45ba86838eca 0x27c02680490dd6 0x214e7ba85169097) (w 0x116c09f8a1f0b62 0x28404f8097021a 0xe44542445b8476 0x1a242fe8874925b)))) (q (q (q (w 0x1b6405286170ce6 0x1d343a7887b066a 0x2aa44968b831512 0x1bfc1fb844310fe) (w 0x8ec5058d410e06 0x13402485250afa 0x24b63b787388c2f 0x21ec4258ec90dce)) (q (w 0x211c003856710ae 0x2c009801d0c2e 0x1da43ad4617802a 0x145c2c188291097) (w 0x159c50f850509a6 0x25c00a800b0026 0x31ba575c0a1013e 0x2bac43d8b138ede))) (q (q (w 0x540058013003a 0x27c2d3839110da 0x21b4086809703fe 0x55c6f08617013e) (w 0x120a595c23b002a 0x1d84355818f0936 0x21a428583971052 0x159c575883b143e)) (q (w 0x28404b887b0ade 0x27c2d38b2b0722 0x378430b886d021a 0x4c00e823b02ae) (w 0x213a24dc0150016 0x20ec0ba80ef1162 0x27c00a800b0026 0x120c34380849163))))))) (q (q (q (q (q (q (w 0x63c39d8687893a 0x25c595849b1162 0x378430b886d08b6 0x2c009801d02ae) (w 0x20a224dc391002a 0x21ec2c187390eca 0x1c2b38be510ae 0x126c5238765908e)) (q (w 0x378411d861710da 0x2c009801d02ae 0x1c7443d449b802a 0x4c41388470ace) (w 0x270a575c0150016 0x4c00e80070ace 0x4024e1c0150016 0x1e043d289c30302))) (q (q (w 0x16c441481430042 0x36dc6d583010606 0x216c01e8b4d0d9a 0x74436823b021a) (w 0x1b3600a800b0026 0x126c37585050ec9 0x21b422d8aeb0d9a 0x2c009801d0c2e)) (q (w 0x8ec00a81571bc2 0x160c3b4882888b7 0x54005801317ca 0x126e00388570476) (w 0xc043be87db0711 0x185e11d885b007a 0x185c62186ed14f9 0x215c07380f50936)))) (q (q (q (w 0x2cf407b884f000e 0x2f942c18829126e 0x5400580130476 0x116c0058013003a) (w 0x39e00a81571bc2 0x21d207ac30714f9 0x391c21d8a030c8e 0x187c43b84b7185a)) (q (w 0x1b6c26d8cfd0d3a 0x27fc2da851703a2 0xf42c18965073e 0xbec19c82bb10b6) (w 0x10ee11d8dab021a 0x1340258ac30c75 0x39c50f86af0dfa 0x20a404b80a1013e))) (q (q (w 0x215c07a884f0876 0x740ab8de108b6 0x126e00a800b0026 0x21d430bc0f31a35) (w 0x15fc42f80db12f6 0x269c28b84290b0a 0x36ac15d804d008e 0x43417d83390492)) (q (w 0x843be40db8476 0x7443f2813f0286 0x218c01e8be10746 0x70c2dc46cd90b6) (w 0x36c26e86cd0346 0x126c2218249139e 0x36ac19c82bb0876 0x215c07a884f05f6))))) (q (q (q (q (w 0x116c0058013003a 0x55c6f0823b021a 0x27c0738a1f002a 0x21ea06dc0970142) (w 0x36ac1c9829b1b1e 0x5400580131052 0x1f8c458443b8476 0xc1c14d887b148e)) (q (w 0xa6e11d83910726 0x2d141e682b70f2d 0x10ec427829b0676 0x16f4010857f0162) (w 0x27fc09f81430b72 0x287c06d81d3134a 0x218c01e810d01ce 0x28404f809710b6))) (q (q (w 0x37840058013003a 0x116c11d801502ae 0x39e554818881b7 0x1bfc29486f914f9) (w 0x74c42b81bd01ce 0x15f42dc81c91076 0x116c02680490a4a 0x5400e81571bc2)) (q (w 0x3a7214dc00b0026 0x282c294884709a6 0x5400580490026 0x1bfc07342b7809a) (w 0x20ec14d884f056e 0x15f42dc81bd0392 0x12406d886d0a4a 0x2c009801d009a)))) (q (q (q (w 0x116c00a81571bc2 0xa6e0e98be081b7 0x160c5f28827143d 0x8ec050809f012e) (w 0x124373852910da 0x20a215bc04d0de2 0x378406d82b70e46 0x2c009801d02ae)) (q (w 0x187c19c40db802a 0x3704371844302af 0x160c4b2869d0a2e 0x1c2c391887f19fa) (w 0x43402586ef0dce 0x194472342b78476 0x33f430f869d10ee 0x145c37186db0672))) (q (q (w 0x8ec086858312ca 0x391c22b85088727 0x36c43b843b8d5e 0x2b6401685fc88af) (w 0x126e0e88a3c88b7 0xe3c3538021048d 0x215a123c85b007a 0x74c42788751a46)) (q (w 0x4fc4e0857f8c02 0x8ec0108023004a 0xa4015857e8d4f 0x1a9c0a0814301e6) (w 0x92424d824707ca 0x10e428d84570c32 0x4c00e83931052 0x1b7c26980150016)))))) (q (q (q (q (q (w 0x43419c82bb09ba 0x91e11d86e3169a 0x218c15d803d0535 0x50c010805a8537) (w 0x1e543c5829b027e 0x115e15d8863007a 0x342221dc43b01b5 0x21d455d85fd0922)) (q (w 0x34ec28483f70822 0x1b7c2698863007a 0x1d9620885088aff 0x110c124857f113a) (w 0x8405885bd0876 0x115c0e8813f0286 0xce412385850a1e 0x43426986e3169a))) (q (q (w 0x741c988290872 0x8ec00a800b0026 0x1ec405988688043 0x2fac17d884f1b0e) (w 0x227430c84110672 0x5400580130c7a 0x184c11d832b0096 0x19f425f8340848f)) (q (w 0x195c22e8e510a12 0x151402680470822 0xd0606d850d0a92 0xb9c3ad86c10ec1) (w 0xb9e026804708ba 0x19cc395890b10f5 0x196417383f70bfa 0x1b940e880b10b7a)))) (q (q (q (w 0x218c15d832d13d6 0x175c1c884390476 0x16f40c080d085cf 0x35c05887a5027e) (w 0xafc1f287810d9a 0xbec18083031a0a 0xb9c19c89e70dba 0xd0443a85d70d4e)) (q (w 0x216c431803d048e 0xadc1c9882909de 0x145c2c2857d134e 0x14342a485450042) (w 0x8ec6f0810d01b6 0x540058013003a 0x1bf4357876081af 0x20a41c880d710ee))) (q (q (w 0x145c2be82b70726 0x14342a485450042 0x8ec6f0810d01b6 0x540058013003a) (w 0x21dc3288efc81af 0x8ec026804b0496 0x10b43fe824e85cf 0x15bc341887a865b)) (q (w 0x1e942de80d110ae 0x1e040e88abf0162 0xcb412386a707ca 0x1b84180830305ce) (w 0x2d346d5833b0dba 0x10e442d803d01ae 0xadc1c9882909de 0x8428b8585134e))))) (q (q (q (q (w 0x36c28685490a8a 0x7411d8de1021a 0x35e00a800b0026 0x36ac123c0f5109d) (w 0xbec12342b78476 0xa6c19c42478476 0x8ec08682b7048e 0x74c42b81d10b0a)) (q (w 0x8428b80d70286 0x15241c98545021a 0x746f080db0a1a 0x5400580130476) (w 0x80c27682228043 0x2dfc5ff81410046 0x7240e9885b0712 0x1e6c3ee87bb0f0a))) (q (q (w 0xf415d87950f7a 0x3a6c0e1886303a2 0x71c4e040d78ace 0x1eec11d8b7f0282) (w 0xf43ca878b0f36 0x211c06b838b10c6 0x21b406d84390a62 0x1f740e481d30042)) (q (w 0xf40e182bb0f36 0x4c00e8de103a2 0x35e43180150016 0x74c0e3c0f510ad) (w 0x4c00a8223803a 0x1cfc5f042478016 0x1c0c29680e70537 0x3941f2824910ee)))) (q (q (q (w 0xf4024814101e6 0x7440de804d10c6 0x72441d81d30386 0x91c427886d09c6) (w 0x8415d80db0a96 0x8ec19b833901ae 0x2c009801d1bc2 0xf414d40f3802a)) (q (w 0x360c241429b90c6 0xde473488250526 0x2c00986ed0dce 0x39c29642b7802a) (w 0x270410d829b056e 0x91c42780f3027a 0xaec06b854b09c6 0x12419b83390722))) (q (q (w 0x21b411d80db009a 0x70c0e881bd0042 0x37840e4883b03a6 0x2c0098015003a) (w 0x39e14d80e681af 0x2094172876907bd 0xe44073839d1052 0x5442b800b0026)) (q (w 0x193c43b40e78476 0x195443a8d1b1b8a 0x3ce11d885b10c6 0x3cc123c2f30501) (w 0x6f4025804701ce 0x74c42b81c303a2 0x4c00e81c91076 0x4e44e0821b0016)))))))) (q (q (q (q (q (q (q (w 0x8ec00a8de101ae 0x112c2d9847881cf 0x299c6e2802d089e 0x74411d885b10c6) (w 0x3cc1c882b681e7 0x1bfc221887f0c86 0x217c073852d0e06 0x13402484e30a62)) (q (w 0x20ec010886d01b6 0x2c009801d0392 0x4e44e0821b0276 0x8ec00a8de101ae) (w 0x11c32c824681cf 0x39c2a580f38096 0x8ec06d89c10436 0x4c00e81d310ae))) (q (q (w 0x378406b81390016 0x4c11140d7802a 0x213c00a8de10016 0x4c11f40d781ae) (w 0x32ac41240e796c6 0x7fc4f9871d0e76 0x25c00a800b0026 0xdcc37d413b813e)) (q (w 0x306c2ea870306ea 0x288c51c860110ee 0x138c43a84210c8a 0x54005882510be) (w 0x8cc1fb821b0026 0x21b406d853116e6 0x20ec0c688250042 0x2704005801301de)))) (q (q (q (w 0x546f0884f0436 0x8cc55942238476 0x36c2988b730446 0x2c412802110da) (w 0x4ec1e48013002a 0x86c4e080ef1076 0x39c427800b0026 0x4ee00a8de10476)) (q (w 0x120a111c2ed0555 0xbb458782ab0526 0x16e42be8f43048f 0x18ec34f84428537) (w 0x1bdc1cf869d1422 0x12e45c18e011cf2 0x2f5c2dd887f1cd2 0x3d0c2be851f0b3e))) (q (q (w 0x12c42d8863007a 0x14c442f823b009a 0x1cbc12382b7812e 0x36c14d856b0aba) (w 0x4c00e802110da 0xada123c0150016 0x15f42dc8c150e5e 0x1a0434984831e86)) (q (w 0x209412386731012 0x8443680db13e6 0x213c43d83871076 0x2c0098015003a) (w 0x35e09d80d701ce 0x242c39d86e71e3d 0x138c04f804d0092 0x2bda026c02110da))))) (q (q (q (q (w 0x1a3c34484830842 0x2c06b804d0cfe 0x8443680db0a62 0x211c00381c68043) (w 0x2c0098de10042 0x22ec43a404d802a 0x216c01e8c8f071a 0x3ca06bc87b0e3a)) (q (w 0x270400388570436 0x134427823b01ee 0x4c01088470a96 0x546f080db0016) (w 0xbec073884e8043 0x3a5c010c23b0042 0x846c78000809b 0x4ee02689f301e7))) (q (q (w 0x20ec0f4836b0269 0xcac04f8047070e 0x8400a800b0026 0x4ec11d804d109e) (w 0x1cec34a8686826b 0x2c0f4818f0e3a 0x324462f41c7812e 0x2094566817d0b06)) (q (w 0x4c00e81c71076 0x14cc43680150016 0x13442780db0042 0x4d443d813b0792) (w 0x71e1b58154826b 0x12e02580471461 0x124427836702a9 0x552123c1e9008e)))) (q (q (q (w 0x840f480470092 0x5441d802106d6 0x3ce079800b0026 0x2c14dc38310d1) (w 0x213a15bc0150026 0x3cc43d82b7009a 0x86c0258824856f 0x20ec4b388248097)) (q (w 0x840058013002a 0x2b402842e7856e 0x1e6c63383f90b7a 0x197442f88130ff6) (w 0x14e43d487ad057a 0x160443681170e96 0x33a4755870d16b6 0x26ec533887f17ae))) (q (q (w 0x315c1738391075a 0x21ec2b382b7048e 0x218c01e883b01e6 0x7411d809710b6) (w 0x211c010813701b6 0x54009800b026a 0x3ec02589c080a3 0x8411d804d109e)) (q (w 0x2c09a884700a2 0x8609d80150026 0x2b42025c3911699 0x210a026c0470092) (w 0x7c40238049038e 0x35a023c02110ae 0x12740b0808518b6 0x21ec39e8189031e)))))) (q (q (q (q (q (w 0x5dc11d80970016 0x20f2024c85703e2 0x369443a85710ac2 0x218c01e86730d0a) (w 0xa4c111865b10b6 0x5b40408c5b0906 0x6240c7882502c2 0x5400580130092)) (q (w 0x86c010885703e2 0x213c02380f71382 0x154201ec23b01ce 0x1dcc01e40478ac2) (w 0x13201ec02110ae 0xe4460e40498a7a 0x20940248de11332 0xf450f877110f6))) (q (q (w 0x54005801303e2 0x84050809f012e 0x8ec073884f05f6 0x36b4412403d90ae) (w 0xf441d838710f6 0x54005801310ae 0x209201ec0e7109e 0x2c00989f319aa)) (q (w 0x39c01e83c9002a 0xe441ed400b8042 0xeb43918afa8027 0x863098708802b) (w 0x110a01ec6470885 0x184c21a40499352 0x14630986b8809b 0x110a042c613086d)))) (q (q (q (w 0x17a422140978bc6 0x2863168442813f 0x110a06bc6af0885 0x18dc22140db8c62) (w 0x3ce319844281cf 0x98a08bc6350885 0x184c42e41358c26 0x58632684428277)) (q (w 0x110a0e3c6490885 0x193c22142238e0a 0x91e309892a8477 0x110a131c7030885) (w 0x97422142b78dfa 0xb9e2f5844284bb 0x110a196c6a90885 0x10c4221433b8d62))) (q (q (w 0x95e12b84428683 0x110a1bac62f0885 0x2a34221425b84b6 0xe4e57a84428717) (w 0x110a1f2cb790885 0x2f3c22143f996ee 0x10d660684428863 0x110a21bc6b50885)) (q (w 0x2e64221443b99ea 0x11e6548844288af 0x110a241cd7b0885 0x364c221449d9542) (w 0x143e5908442897f 0x110a28fcd850885 0x2b8c22145459b12 0x15fe5f784428aa3))))) (q (q (q (q (w 0x110a2f1cc110885 0x18e422145e99a56 0x18665c784428bd7 0x110a316ce0b0885) (w 0x3214221462f98ca 0x18ce5ac84428c63 0x110a12fc25f0885 0x3b44221463595e2)) (q (w 0x18e679484428c6f 0x110a31dcf0f0885 0x3c9422146479366 0x193663484428c93) (w 0x110a130c2610885 0x192c2214345868a 0x193e71484428c97 0x110a128c2510885))) (q (q (w 0x38642214651994a 0x19fe66484428cfb 0x110a341c9890885 0x184c25746859b36) (w 0x13162628442895f 0x2442343c7e70885 0x21bc22146898c26 0xe961d284428d1f)) (q (w 0x110a353ca510885 0x29ec22146a994d2 0x110e6ca84428d5f 0x1d72309c6130ccd) (w 0x39a333c6b3076a 0x1ac611d822304ba 0x1ad632c84cd1aed 0x2f1c39d847d1b71)))) (q (q (q (w 0x1ae600584730e52 0x1ae4464866d1e7d 0x1b0600589408d73 0x148a366c0ef1a3d) (w 0x6642dc46dd8a62 0x26bc47d46fd8b0e 0x1c1620c849e8e07 0x294a384c35f1c49)) (q (w 0x2c05447ad8016 0x91e00582468153 0x27ea3d8c00b14c1 0x2c55247bb8016) (w 0x1f9e00589148fc7 0x26d23fdc00b1571 0x2c1e247fd8016 0x14ae005852a878b))) (q (q (w 0xdc2421c00b1769 0x2c61943718016 0x11ce0058472909f 0xfca16ec00b05b9) (w 0x2c23f43f38016 0x215e0058a6c88ff 0xfd223ec00b08f9 0x2c1f743f58016)) (q (w 0x216e005894287df 0x30ba42ec00b1691 0x2c4a5485f8016 0x21b60058b5e90c7) (w 0x360223cc00b08f1 0x2c5d9486f8016 0x21de0058c1290eb 0x2bf243dc00b1bf9))))))) (q (q (q (q (q (q (w 0x2c6ed487f8016 0x22c60058c4a913b 0x18c245dc00b1525 0x2c31a46318016) (w 0x18ee005863a8c6b 0x29ba485c00b1e39 0x2c6ff49118016 0x24ae0058e38922b)) (q (w 0x264a0b2c00b02c9 0x2c40c49378016 0x1fe005807e9033 0x7f20cec00b0339) (w 0x2c14a41fd8016 0x25060058cd8852b 0x31224a1c00b145d 0x2c4a4494b8016))) (q (q (w 0x259e0058f129293 0x254a4bdc00b1409 0x2c48049538016 0x203e005880e9203) (w 0x2cc24c4c00b1591 0x2c59f49938016 0x26960058a989333 0x52a0d7c00b035d)) (q (w 0x2c56a414b8016 0x2a447283d88017 0xd9450449a78f62 0x26ce11183569353) (w 0x26d6086829f0a2d 0x5c1478bdb0361 0x270e178875e8363 0x32324f3c05716c9)))) (q (q (q (w 0x2a24f9ca9501fa 0x97435449fb84b6 0xd8c12846a986c6 0x28161c88d6884a3) (w 0xf641bd81670f59 0x28be090834c943f 0xf461b583d10f5a 0x26621b0c3610015)) (q (w 0xbcc4a149998766 0xf82518c36b1287 0xebc4854a3d9086 0xdac179836107b6) (w 0x29463d8837a86c3 0x1241a9804f18e1 0x294e12e82230c9a 0x5724c7c9df131d))) (q (q (w 0x14fc4f849df9216 0x29863d683d893e3 0x2c041ee82df10fd 0x1c746e983a705bf) (w 0x168c054487f86be 0x14c41c545a38ff6 0x29b611d811694d3 0x35c3ab4a6f8c3e)) (q (w 0xd741828ce08eaf 0x2a361a08a3a94f7 0x2622548c1e10f59 0xb7442e829d02ce) (w 0x26261188c4085bb 0x2a4e15b80d70eb1 0x2a6601e80970d0d 0xfd2550c36b16f9))))) (q (q (q (q (w 0x332c76f4aa58bce 0x2ae66a080849553 0x10ca564c86f0fcd 0xd8c262863b00da) (w 0x39c45648072959b 0x88c71240738ed2 0x1ca46ee80b29593 0x26364c6898e95a3)) (q (w 0x1284154866912e1 0x72334c8d500f6 0x25c646a8bdb004e 0x23541748d830cd2) (w 0x19a61e48137131a 0x2634334823112e1 0x19a61e488d5026e 0x371a238c31108e1))) (q (q (w 0x259c17549718cb2 0x7544c7498d8152 0x6220eac6691132 0x1b3a334c8110fc6) (w 0x1a3432a82ab059a 0x1a0477747e38466 0x23544c989530d26 0x1a0434a8ee29023)) (q (w 0x7244cc8d50d26 0x204444c84a11712 0x23545ed892105ca 0xe1c45b401d83aa) (w 0x2a1a00ec98f003a 0x23c2408c1a9034e 0x248446a801d17ee 0x1c842d1401d83aa)))) (q (q (q (w 0xb9617289cc83ab 0x19222d1cdd11349 0x296235ec6bd1116 0x222e4858259162e) (w 0x774437885d1cd5 0x22663948e3090bb 0x226241ec83d0d6d 0x1b923bfc0010efe)) (q (w 0xe0c3bf45118a22 0x44ab889e8eff 0x1c2bd48998efe 0x7c58d801d1132) (w 0x2f1c20c8508803f 0x1a4c382457b8de2 0x2dcc47281ff0982 0x1ec20c88ff13b6))) (q (q (w 0x1306003897d0af6 0x59c0ff80c51311 0xa4c03d88ff031a 0x1ec72b84c10022) (w 0x236c0138bdb0d72 0x1dfc00f80011132 0x38c458d8444803f 0x373200fc01f062e)) (q (w 0x1e1c4934027871e 0x249c38e801f0efe 0x16f200fc01f0efe 0x1412062c4b50ad6) (w 0x12a431041ff9256 0x14ec55c438f894a 0x2574260c411100e 0xe5c7504705800e)))))) (q (q (q (q (q (w 0x25bc55e88ae8eff 0x23d23c3c3830702 0x24641798a410c0e 0x15040368d0d0f0e) (w 0xbcc55046078caa 0x1b451a88cc8f0f 0x226617488cc900f 0x1f9c4574807900e)) (q (w 0x128c2dd81bd0392 0x224400e88b7894e 0x224405f891912e6 0x852403c01d100e) (w 0x201c260895d0b5e 0x1c1400f44c192e6 0x16be4488cb11232 0x16bc30387870001))) (q (q (w 0x2534260873f04e6 0xe3c3148643048a 0x632a84a9094a 0x44b4863f071d) (w 0x175c69289688003 0x1b6464044c18002 0x28344b745af8002 0x24640f887e68c0f)) (q (w 0x18a666a896f0706 0xe041c386071231 0x25cc4668629115e 0x42eb89690b5e) (w 0x18a6003895c8c0f 0x175451b868d1199 0x1c1600085d712d2 0x16bc4b987630981)))) (q (q (q (w 0x25bc2b385b48983 0x128c382895d0982 0x1306303801d094e 0x2574382c4e30a11) (w 0x129c25185b50ace 0x81c4b7480787ee 0x24f44b08447100e 0x74260894d0c86)) (q (w 0x25a42d789730c0e 0x128c00086df0bae 0xe3a000c4a7094a 0x130628a82078dbe) (w 0x129425186411501 0x181e299850a8b5f 0x25ba403c56719a5 0x23560008807093a))) (q (q (w 0x25a4472c6451501 0x235625284a311aa 0x181c4b0829f0a29 0x1f9c48c80bf1122) (w 0x2574252817f115e 0x128c2da897311aa 0x5fe65081bd094e 0x131457f852117a1)) (q (w 0x1454481896104ba 0x129c25286e305f6 0x111a14fc00101ae 0x5fc1fb84a50946) (w 0x14862f188cc82ff 0x40bf864512d2 0x1dbc1c88bcc82ff 0x181e1398ea11942))))) (q (q (q (q (w 0x5fc39f801f05e6 0x36b4466417f8b5a 0x2572478c27311ab 0x25d444880071b76) (w 0x1b6c1c8851512c2 0x1dfc4818c811d42 0x129c25288f11232 0x1d72478c17f003a)) (q (w 0x1d9c06b85511d5e 0x2431488909243 0x2a2004c7670c6a 0x45c377825b0906) (w 0x2464004843307ca 0x1d9c4dc89210ff6 0x8ec478897301ae 0x5fc00e84390002))) (q (q (w 0x98c1a080e68013 0x2054317819c81cf 0x10ec576825f013e 0xc341a0853501ce) (w 0x88c12e851512c2 0x3204481870b0db6 0x27a43b889190efe 0x25340b084a7094a)) (q (w 0x25ca0bfc0010012 0x28c20cec4790c0e 0x40ce443b8ede 0x5fc00e8009129a) (w 0xf043f7419d85e6 0x19243fe4479897e 0x7c23c84bf0ec6 0x25340bf819d0002)))) (q (q (q (w 0x4440a417f8012 0x23320cec01b0032 0x1d244b944798c96 0x129c254870b0e2e) (w 0x1d8c3b6801e897f 0x1acc00a82ee803f 0x374437681ed14a2 0x1da443786670e46)) (q (w 0x7200ac7e703e2 0x7c400e42ef8a76 0x14ee3b5801c83e3 0x72303c76d0039) (w 0x1dcc00e453d8a7a 0x7be0f7801c8c53 0x720f5c1eb0039 0x12f400e462f8ece))) (q (q (w 0x130e261801c897b 0x722ccc5990039 0x165c00e45958b2a 0x16762ce801c8b2f) (w 0x722dfc5bf0039 0x166c00e45c38b86 0x1326264801c8b37 0x72265c4cb0039)) (q (w 0x133c00e45c18b82 0x17162e2801c899f 0x722a0c5410039 0x14dc00e45358a6a) (w 0x171e2e3801c8a6f 0x72297c52f0039 0x164c00e41f783ee 0x7960f2801c8b27))))))))) (q (q (q (q (q (q (q (q (w 0x720f1c1e30039 0x7e400e41df83be 0x7d60fa801c83f3 0x722e9c5d30039) (w 0x173400e45c98b92 0x173e2e7801c8b9b 0x722e5c5cb0039 0x16b42d3401d8ba2)) (q (w 0x16a62d685a88b4f 0x1522268c5ad09a1 0x16b40fd45498b5a 0x152e2d6854a83f7) (w 0x1dd22a1c5ad0a85 0x1dbc00f45ad8b5a 0x174629f8ece803f 0x203a31ac65517d5))) (q (q (w 0x1da433346498136 0x199e17788268c97 0x270a385c35f0015 0x14e454641f383e6) (w 0x1dae0d588108ecf 0x1fa3b6c6590f0d 0xeb4039407f8132 0x1dc61b5888a80e7)) (q (w 0x65227bc47509ed 0xf244a04195832e 0xb6600482d8832f 0x10223b9c23b14a5) (w 0x7dc2e944098392 0xcec36a47758a82 0x7e43c3c0a90f5a 0x1f9e2e485d3035a)))) (q (q (q (w 0x2242333c6670e71 0x203e29f82ef017e 0x2462408c97b0a0d 0x1452445c8d5017e) (w 0x233625384a51eea 0x235448c88f1901e 0x138c21b88109243 0x24844b048118682)) (q (w 0x24644078a471022 0x18da408c97311aa 0x1bd402e823d0682 0x11940498091011a) (w 0x42490c46b08d2 0x124e230845f0926 0x148c0a683f50b3e 0x8f41a0838b0ece))) (q (q (w 0x1bec1fc832300ba 0x24c048808d0d1e 0x1c5c235846908ca 0x235448c80071122) (w 0x25cc408895d1242 0x167c207819c829b 0xd04291843708be 0x2054031805d047a)) (q (w 0x24840a6830b0612 0x11940498091011a 0x22444b9846b08d2 0x2464408895d000e) (w 0x95c073406391aa 0x14e410a40e785ce 0x2574003889100c6 0x18e46a89191022))))) (q (q (q (q (w 0x8f411687671295 0x224404b8b23093a 0x13bc003808b00ba 0x11940498091011a) (w 0x235448c846b08d2 0x25744078ad280bb 0x235448c806300ba 0x174478895c829b)) (q (w 0x5344b088d51232 0x1dfc481405d80c6 0x246415b822312e6 0x58402e406391aa) (w 0x5fc474405d80c6 0x11e4439405d80ba 0x11940498091011a 0x2462031c46b08d2))) (q (q (w 0x240c39b83970ede 0xe442ff86510ce6 0x12fc6408ea10db2 0x8d411388150616) (w 0x191410d800911d2 0x18e02e894d00c6 0x18c004832711d1 0x23a2031c05d129a)) (q (w 0x25340318009060e 0x128c472405d80ba 0x1d8c4b94063894a 0x25cc38b873900ba) (w 0x1c448405d80ba 0xc8465b835d1232 0x81c49e414d860a 0x190c4b0817f894e)))) (q (q (q (w 0x85626486d6840f 0x89e25384a50981 0x20520bfc64302fd 0x63c5248329006a) (w 0x224445783691412 0x328405f81bd039a 0x8d602e800111d2 0x3ad46d48e651029)) (q (w 0x447482351232 0x222c448405d80ba 0x324c637405d80ba 0x31c2e4405d80ba) (w 0xd0436e42358b9a 0x95e1398972847b 0x5fe0bf805d08ae 0x240a113c645044d))) (q (q (w 0x9cc0868973098a 0x25a4113c2270a36 0x22444a6843302fe 0x14bc29e82ef12c2) (w 0xc8602e84a7094a 0x145422384d3141d 0xc8e25384a50946 0x1722194c4c30b91)) (q (w 0x175c1c7435d8992 0x9ca207c63f071f 0xc841ae443780ba 0xadc37f820688bf) (w 0x25cc523819d19be 0x25341908329086e 0x8dc436420788be 0x18d2190c00911d2)))))) (q (q (q (q (q (w 0x25cc2ca80b31dbe 0xda448c889104e6 0x174103835b06ca 0x2447482371752) (w 0x5fc4b043298caa 0x5fe21c852f0a3a 0x81c0bf83290641 0xc862aa850282ff)) (q (w 0xc840ce8a211739 0xbbc208865315d2 0xc840bf894c8643 0x3314481417f840e) (w 0x9cc081810d12e6 0x17425384a50a36 0xe3c3f784308643 0x132421b89730b3a))) (q (q (w 0xca6103817f12d2 0x258419483231299 0x2244113894c8647 0xc8c29e82ef0a3a) (w 0x17425384a512c2 0x89e103817f12d2 0x89c2cc843712e5 0x25ec22c4227840e)) (q (w 0xbbc2c983410a8a 0x6b42e943238992 0xbbc103806b0152 0x118c523897a8653) (w 0x1324177833b0652 0xca44bd8462871f 0x1b543f782e10b2e 0x13241778207071e)))) (q (q (q (w 0x1fbc2ce82568653 0x1324194832d0daa 0x18f4322863f129a 0x5fc4b4805d044e) (w 0x25c554417f840e 0x25ca103c4e30d5e 0x5fc113c4370c5e 0xc2c184881482ff)) (q (w 0x81c21984568653 0x111c208894d0c86 0x253421b89730652 0x128c1fb84110836) (w 0x14544b0438f894a 0x129428484d309c6 0xe3e1c78457894e 0x145448184d31831))) (q (q (w 0x25846df8891136a 0x25c25384a51bae 0x244a680010822 0x25ca1c7c38f11d2) (w 0x129c254838f1c02 0x24621c7c05d12de 0x25cc0bf80bf116e 0x36fc448445f886e)) (q (w 0x23344b0445f88be 0x58431b857f08a6 0x111c4b9894d01ae 0x1294251840f1c02) (w 0x1744b784a70952 0x115c1fb838f12d2 0x25ec196867c88f3 0x1bac27384e507e6))))) (q (q (q (q (w 0x203c48c432d8826 0xca41968a7d0a0a 0x191431f894d0826 0xe3c4b484790c7a) (w 0x9bc448432988ae 0x240c19c8961021a 0xa7c2bf8453048a 0x35c1f28687074a)) (q (w 0x38046508973037a 0x1744b784a70952 0x244a6816102fe 0x115c19488e90002) (w 0x242988ac28013 0xa7e29f89f484df 0x22bc0b584b11439 0x27c40a897b070e))) (q (q (w 0x129c252800105ce 0x2437b805d12de 0x117c209826f12c2 0x2fc1908918813f) (w 0xb9c40a829f1122 0x104c04f88e9081e 0x5fc137896108be 0x26004838f12d2)) (q (w 0x191422b83f7088d 0xe3c4b48009129a 0x2572004c4a50946 0x1744b78009100e) (w 0x253a05fc227013f 0x14d422c417f846e 0x18c4ae42278682 0x18e29089690012)))) (q (q (q (w 0x95c05f88990861 0x18e02e8063129a 0x18e031809f0991 0x128c03188e51299) (w 0x25a4004895d094a 0x52419240638a42 0x240a6895c8293 0x536031800111d2)) (q (w 0x5260d48149025d 0x524137c4c90039 0x447480bf09d6 0x14d4623852500c6) (w 0x1bfc12b4149829a 0x14d402e81490a46 0x148c275887a8293 0x17413989730dfe))) (q (q (w 0x524031800111d2 0x3e6c47441498a6a 0x720a6c0630002 0x1e4a139c4cb03f2) (w 0x9cc43b884304b2 0x53444880071232 0x2574182870706b6 0x447480bf0012)) (q (w 0x720a6c53500c6 0x67409784bd03ca 0x1bc438f87210a4e 0x2fc21b89730eb6) (w 0x1eb20cec14d0a6a 0x7dc0ae83e10246 0x2a214fc53500da 0x149c09482e78d66))))))) (q (q (q (q (q (q (w 0x1d6c3ae819d0de2 0xa7c21b89730dfe 0x18c00088e906ca 0x4a605f853504e6) (w 0x9cc09487fb04ad 0x4a629a80bf00ba 0x179c30684510b91 0x285c14382c3026a)) (q (w 0x14d405f82370cae 0xda4036814d0292 0x244ae80071122 0x2464031800111d2) (w 0x103c03140bf8252 0x4a405f88728253 0x11940498091011a 0x1f0a05fc46b08d2))) (q (q (w 0x1c4488537188e 0x25342d78873009a 0x244004895d017e 0x234049846508d2) (w 0x18c00088e908d6 0x12946a88d868253 0x190c00088e90952 0x257403185af10e6)) (q (w 0x119423480910012 0x2464235808d0126 0x605f894d0252 0x174000859904ad) (w 0x129c004895d0306 0x7940544001894a 0x604f80008013 0xf6a02ec2371459)))) (q (q (q (w 0xeb41b2876905e6 0x220c00388c480c7 0x1b841988624811b 0x6c00886b88123) (w 0x237a049cc4f0032 0x174a04fc57d1c26 0x44f540bf8986 0x5260008ac08253)) (q (w 0x1e120a6c0011261 0x440241838002 0x95e0008794833b 0x1e5a04ac0010129) (w 0x43cd429f8002 0xc9600087888643 0x204a194c0011015 0x43c1432d8002))) (q (q (w 0xe3e00087788663 0x15da1d2c00108dd 0x435b43e58002 0x10c60008a10881f) (w 0x2f8221bc0011971 0x468444518002 0x115e0008d6288a7 0x1eda22fc0011b41)) (q (w 0x452e44658002 0xc6e000831a88d3 0x34fa235c0011919 0x44d8446f8002) (w 0x70600081c088f3 0x371224ec0011ab9 0x404744a38002 0x129600089be811f))))) (q (q (q (q (w 0x28a2253c00118e5 0x420444a98002 0x12c600088d88813 0x20f225ec00113e5) (w 0x288c15b40018002 0x13063f8819c897f 0x138c11e44c5880e 0x5ac751423d84c6)) (q (w 0x632275c4f70032 0x1d5a281cea3184e 0xbdc1ef451d856e 0x58419142f783f2) (w 0x138c13183410dba 0x1486272899e8647 0x18a40fc81e50f0d 0x58429a87e68aef))) (q (q (w 0x155c2d4457f8992 0x16be108894a8b2f 0x18de3928727128d 0x1946393816d0cd1) (w 0x1b42334c8330d49 0xa0233ec6d70ea6 0x16643ad468780d6 0x196410a46b78dfe)) (q (w 0x1b7616580a8842b 0x171626785c51479 0x72378c1f107bd 0x13242304753899e) (w 0x1de632c86ce8eaf 0x1dfe0f281f90151 0x1b723c1c5350b91 0xacc15580bb0356)))) (q (q (q (w 0x1b762cc85228357 0x9fa3c2c2e915c1 0xd6c12e823b05d2 0x7943d64787845e) (w 0x1c2a3c4c3db07ba 0x24f23c9c84303f2 0x12a62eb84a9187a 0xe443cac0ab0945)) (q (w 0x1e6e32c8a828f2f 0x184a3dbc84307b5 0x2400e461385ea 0x13242cc82730c96) (w 0x7741d583de8013 0x9ce76288d0803b 0xde23e1c369129d 0x14d400447e78f62))) (q (q (w 0x1fee0f780a88013 0xd12402c6431a61 0x5fa1a2c631023a 0xb8409a417f86d2) (w 0x18459a8a7b0506 0xb8611b8369001e 0x147a318c2bd06ed 0x2a2403c23b04ba)) (q (w 0x53c538480b8c92 0x19642648462901f 0xaf455d83769023 0x2d2c3108a8b0342) (w 0x175c1fe85dd173e 0x18a467d41a18852 0x171631485c486ef 0x1c1c4218bbb10ed)))))) (q (q (q (q (q (w 0x197c32e88048bbb 0x204e32b8a788cbf 0xe9c5808893119d 0x20ce19d8434902b) (w 0x13240f585410ba5 0x126624c88f8907b 0x5a442e82311051 0x2f6c6418953030a)) (q (w 0x26ec0818be890db 0x29440b780a890e7 0x21b445f4877862a 0x107a436c38711ba) (w 0x974564488b8986 0xaf462e489186be 0x1d2c19a80ab0cba 0x224e1c887b11706))) (q (q (w 0xf6a3c9c6290f25 0xd7c17987930c52 0x226600f8c5e8f27 0x22be31481f707c1) (w 0x1b7c53183330fa9 0x10e449e84af0db6 0x19a2257c5830a1a 0x1c4c28a842d0ff2)) (q (w 0x160c531874f0db6 0x22de05a85b48cd3 0x35e4227848d1061 0x109c08b863d0cd2) (w 0x12dc2da82450d3a 0xaf436d85150c3e 0x268c0898a89066a 0x14347c2874f0e26)))) (q (q (q (w 0x160c53187151772 0x164001824e8cd3 0x1e2c3e6848d089e 0x95c04a87a308de) (w 0x12dc31e85b50cd2 0xaf4213861f022e 0x1a7419a8515048a 0x44c36d87150e26)) (q (w 0x268c531874f1512 0x160c2868bb91f0a 0x24fc7a840599b6e 0x1b429f815e8227) (w 0x239c49288f288df 0x222225bc8ed110a 0x3a2c334c36506d2 0x221421d88e08e2b))) (q (q (w 0x21ec19347158e2a 0x1641cb87148e9f 0x2c4c00f892e8e2b 0x1641cb87158e2a) (w 0x1b6430d8cfc8f17 0x144e28988608c37 0x160c36f861b0a29 0x144e28983388a2b)) (q (w 0xcbe371832f0a2d 0xce436d861f19f9 0x43419785170a36 0x186e02c85830f16) (w 0x33f436fc69d14d9 0x91430d85170db6 0x109c02c832f0672 0x186e2c1810d0a36))))) (q (q (q (q (w 0x45a3c5c65d0d49 0x1e8e12283331a66 0x16e20bec17d1381 0x186c38a4861916e) (w 0x216230dc059072e 0x104457982291bda 0x25e1c981c7012e 0xcbc28d815719f9)) (q (w 0x143404284b7021a 0x23dc38680590b06 0x10e427780970c36 0x28ac74440978bde) (w 0x35144308c2c82af 0x159c1978f5b1f06 0xe741cf858309aa 0x296a0e3c70d00b2))) (q (q (w 0x24345ad88610cee 0x259408684648727 0x1a7c25d842d0b76 0xc94218880d0ffe) (w 0x194212bc58304ae 0x17446df897b10b6 0x1e8c19c810d110a 0xcbc32d869f02c2)) (q (w 0x187c28d442d8d3a 0x145431f85130666 0x12de2c18059065e 0x238c1ce842d1061) (w 0x15742b588a3096e 0x160c67e83930ade 0x1c3402c839d073e 0x71c476809711e6)))) (q (q (q (w 0x213430d88f70872 0x154c218409791c6 0x16d40bc865d096a 0x15bc4f08e0f16b6) (w 0x10c20bcc70d0b06 0x119425a810d1a52 0x16e443085b50cba 0xe7c1cb858316b6)) (q (w 0x1e8a1c9c059073a 0x43434f83390476 0xe7c1cb84650862 0xcbc42688e3073a) (w 0x55c442442d8d3a 0xe440de842d03a2 0x15742c1839711c2 0xe740bc83930ad6))) (q (q (w 0x1c3467e8059073e 0x238c426809711ce 0x55a216c61b11ee 0x3420abc8e103d2) (w 0x198c0ab8885021a 0x12e421b84310f42 0xe442c1842d0b76 0x15ac2ae88a3072e)) (q (w 0xe740bc83930ace 0x1c3467e8059073e 0x238c426809711ce 0x9ca04bc61b11ee) (w 0x1524086899110a6 0x143474583691112 0x16421c83970b06 0x24f433086e481a3)))))))) (q (q (q (q (q (q (q (w 0x15742b5850509a6 0x3e143a1839d0726 0x1641978f790a1a 0xd9406841578b06) (w 0x2f942b3889e81a3 0x3460688e8a82f3 0x144a1f4ca0907d1 0x30b428a86150c3e)) (q (w 0x160c197839d073e 0x10b607a8926865f 0x43424d832f0a35 0x3804334849b8b06) (w 0x186c04b80d1085a 0x3a2c2c18059072e 0x152428240d1812e 0x126c25dc439085b))) (q (q (w 0x25f426986db19fa 0x227c0868be50a2e 0x186c02c85830a1a 0x10e4269842c8a27) (w 0x1434086849b0a2e 0x160c2898e0100b2 0x134c28684ba885b 0x223a24dc5830a2e)) (q (w 0x187c08b849b02c2 0x2dac28d8245084e 0x160c2898e010d3a 0x95a24dc42d01a2) (w 0xcbc2328b85182a 0xe741cf83970b06 0x23fc03d885c84af 0x220c5ed888d1e76)))) (q (q (q (w 0x59c4fd432f8966 0xcbc2dd81bd0312 0x3bc208bc69d022e 0x45a197c4271f56) (w 0x126c081873502c2 0x2204055832f0722 0xe1c12b83971112 0xcac66785131c02)) (q (w 0x16417d861b18fe 0x160c068842d111e 0x226c2698764822f 0x45c28a84b70dca) (w 0x380438682fb111e 0x344289842d0b06 0x10e42a48156822f 0x160c700850d022e))) (q (q (w 0x45e0688513070e 0x160c0bc8bed038d 0x29ba0abc5130c36 0x2dac28d8245084e) (w 0x45c0ab8895021a 0x160c2898e010d3a 0x7a4138411781a2 0xe4c2b3891d1166)) (q (w 0x186c63f8059072e 0x45c19582fb199e 0x3441c385831c02 0x5e61b58e8882af) (w 0x2474459825783d2 0xe441c38157038e 0x45c0688059072e 0x71e1c8817882af))))) (q (q (q (q (w 0x25f45d788bd03d2 0xe5c0ab892701a2 0x55e08b861b00b2 0xe5c30d81c7124d) (w 0x9fa138c11700b2 0xb8c1b5823b04b6 0xccc4b2432f8436 0x25c44ac84290faa)) (q (w 0xb8c197851506d6 0x242c45e817d0436 0x45c068858303d2 0x186c02c8397124e) (w 0x71c08b417d84e2 0x29ac45341c780b2 0xe1c02c8397038e 0x71e068861b02fa))) (q (q (w 0xa2c49184b70869 0x39f44b382e90fc6 0xe4439f85ad114e 0xe1c0e38e010d3a) (w 0x186c08b817d0b06 0x9c602c839701a2 0x12dc45689251171 0x143421a8085095e)) (q (w 0xa2c171869d0722 0x55c70088a11216 0x71c13881e90b06 0x5f41c38059022e) (w 0x1c4c679405981a2 0x27600f809c82fb 0x2f8c1c888730f61 0x27471881f71142)))) (q (q (q (w 0x4a204ec74100b2 0x4fc016843d015a 0x3dc5cf89c10282 0x2b608684d5163a) (w 0xca20e3c6291d0d 0x6f40e3427192da 0x344c45389bb0722 0x220408684551146)) (q (w 0xd52171c059013a 0x20ec43180e11836 0xa2c1408a770462 0x1aec13d82aa865f) (w 0xdf416a86ad065e 0x79405488a10516 0xbcc0e382f707b6 0xb8c0a1804f0c52))) (q (q (w 0xe7412280ad1166 0x2dac4538391073e 0x11544518d131376 0x16404e8881021a) (w 0x173c34a85aa813b 0x71c00e87b1099e 0x7631481f105e6 0x2b639f850d00b2)) (q (w 0x130c2e781b90b55 0x13242e941b988ea 0x1ec2197c2ef05c7 0x13242a34333899e) (w 0x2f621c9c5cf0b9a 0x1ff41df83c103ce 0x2a2216c7231a2e 0x271404544658996)))))) (q (q (q (q (q (w 0xfca24dc00709de 0x122c22343f389ce 0x1bfc36e448f891e 0x20a2257c52f09c6) (w 0x12de41f881d1f66 0x19c13e834702a9 0x52c1b183d91086 0x48413681548977)) (q (w 0xd8c25d87ad07a2 0x210c1ec44bb8296 0x9f4289c0670997 0xf461b183d10ee2) (w 0x574033826d0995 0x96448583630976 0xd1c1ec426d87a2 0x4843d6890b0977))) (q (q (w 0xf4412c826d06c6 0x1c2c548877084db 0x1b64311426d84da 0x132e32a88f287a3) (w 0xd320dcc1b9010d 0xd8c13380671086 0x242c0aa426784da 0x277a28ac36314b2)) (q (w 0xd8c712454794b2 0x25622a9c26d04d2 0x52c1ec45ab8876 0x1bac28a85050692) (w 0x9b413b83630aa6 0x154e08e85148693 0x57a1a4c34912a1 0x234a2e8c1f70a7a)))) (q (q (q (w 0x367c1b186159f66 0x22441368231009a 0x37ac3188d3a8c3f 0x8c430f88dc8c63) (w 0xd8c2e8826d1332 0x454448461f8692 0x234a2e8c3630ba2 0x9b42e8883f044a)) (q (w 0x22440268d9f0692 0x23722e8c61f0aa6 0x198613682251332 0x174433089991051) (w 0x1e4a2a9c5530c3e 0x286c4bb897f1f66 0xd8c188811d1672 0x6e40f945d19122))) (q (q (w 0x18a44218875099e 0x25fc7d981f7115e 0x8944e589771332 0x22441b188470426) (w 0x6e6136826904ee 0x57c42185c50ebd 0x25dc7d981f7115e 0x14544cc812512fe)) (q (w 0x154c2e881b9006a 0x9dc44883630692 0x151a0dcc26d04d2 0x19640dc41f386c6) (w 0x84e1d88a2e8373 0x4843d684bb0509 0x295c48583630a2a 0x99460b41b98372))))) (q (q (q (q (w 0xe9c13682591216 0x84c3d68bc084ef 0x52c1a4c27706c6 0x12ee0fb815e8297) (w 0x256a2a3c14b06c6 0x3ecc167455390ca 0xf4c16a42cf8aa6 0x1afc0af85539216)) (q (w 0x84c3d6828506c2 0x8440a5827706c6 0xb3c469421384da 0x1db44cc84b70462) (w 0x9dc448826d0436 0x151c0f9811d0206 0x52c1b182130372 0x20fc5d7883a84ef))) (q (q (w 0x9dc11b823910b2 0xd8c136815f03d2 0x151c0a581f3023a 0x14520a5c2130372) (w 0x144a0a5c14b024a 0x9d41b18267028e 0xd320a3c26d0296 0x10fc3f781210776)) (q (w 0x2a20a5c36304aa 0x1846f841b984b2 0x84e4d584aa83e7 0xe0c465889912b1) (w 0x51c48b821311ce 0x99e16d8bf88427 0x9b60b78ac70151 0x38c1dd86eb06a1)))) (q (q (q (w 0xc44563826d0152 0x9b61dd80a881c7 0xd8c70f86eb0a09 0x19243b58ee884eb) (w 0xe0448f42779596 0x275c47742cf828e 0x1eea167c363059e 0x234c4c3871d1702)) (q (w 0x22d40a3891f0706 0x29e05388ef059e 0x234c4c3801f0959 0x370a167c91f0706) (w 0x228a064cde70192 0x7c24d42db9e82 0x126e324815486c3 0x387c05480671596))) (q (q (w 0xd8c09289750776 0x2ab404541258e0e 0x5dc1c0844511f2 0x126e033849a8957) (w 0x29a256c4270c49 0x7d40ae40a7824a 0x31dc222412580ce 0x31da0aec09b171a)) (q (w 0x12de1b18445158e 0x12dc118826704d9 0x5761b1806102ba 0x19c32487eb0955) (w 0x30fc1dd88590152 0xd8c09b88a31596 0xeec16d80a884db 0xee4136817706c6))))))) (q (q (q (w 0xeec7a080a88a27 0xd8c2898445158e 0x202c0aa415d82ba 0xd8c42c80610776) (w 0x144e0ae825504b2 0x2b2c13680610955 0xd8c09b8177088a 0x55403685428a2b)) (q (w 0x228c4b3854382b2 0x29c28683630a2a 0x49a28ac15d04b2 0x31dc054885909ce) (w 0x49e1b188a305b6 0x2b2c136800d0a25 0x14540938177088a 0xd8c0ae825904aa))) (w 0x9b61b1827682bb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2211045117289995720523604235010054),(3,5704785945),(4,9445881501855260352608),(5,1153027619828457632),(8,128657491853445),(9,1153027619828400191),(10,17114341533),(12,128657491853459),(13,128657491853475),(14,1144031966049575008),(15,17249050677),(16,1144050109400924263),(19,4686022487205159837716),(25,70125667490451823923609733),(30,15638241382),(31,57179973951495),(34,1153049061714403473),(35,68725584338964),(36,828762948562387046),(37,860235361274970137),(38,13423403111),(40,1144045712696524903),(41,137451235827885),(44,69825498636343),(45,1188989885118226436),(46,12148056164),(47,8560081978854546219141),(49,17114341557),(52,7969898764533234868369),(55,900803498022609028),(56,999917878961954963),(57,140204242903212),(63,936859234150260876),(66,14362927207),(68,1062977070777671843),(69,1026937271796375576),(70,105564660236373),(71,2109620689871344523598971118075908),(72,3837386676579804274711),(73,128657491853504),(74,1823983139865886726),(75,6641399877020267503668),(78,702631366697082908),(79,64987068525668260530012212),(80,135805726416998),(82,2072812),(83,12282175574),(84,11678236816),(86,869281048268824631),(87,1153047412648313005),(89,9408974484765070073881),(92,815249950388797572),(95,1153040265621274720),(96,1044936279761125521),(98,563003284903239712),(100,8449514118148076478597),(103,77077654878394408502534291),(104,572010484828921908),(106,238708374248824851),(107,17114718310),(109,9076870068534930620518),(113,828762946817646736),(115,1044953324540158054),(121,9076870068534930358374),(122,1581237),(135,454914145604149284),(136,436899745752399889),(137,1135033011722723393),(138,55314001523069623900758089),(139,684616968858951735),(140,1031419433027993733),(141,118208037331091),(146,7969822186296669511776),(147,4320606386040266328744603729428508),(148,2656538328690782707716),(151,819742003801809042),(152,963858841145106578),(153,963870386419859607),(154,819750800901554279),(157,100067035111527),(163,12953510041),(164,163424709612943488351884935172),(165,1044961019913592985),(166,20771398479256600140777012611094986756),(167,12349513765),(171,954832946501181495),(174,472948410004779634044516704308),(176,15638012006),(178,905324692453490846),(188,106115624075417),(190,572018182752714802),(191,125906229338259),(193,1783450743219552262),(202,69822679621663),(203,7121222423156741546037),(204,69827175915551),(205,571991241227755547),(206,1783483732595408962),(208,311992325771710000214114377734),(213,8707723487088370548897),(215,7121298997546895777943),(216,1126019765556846755),(218,118761551470745),(220,100616522416272),(221,2048763558144870112939274641022996),(223,247715023881969684),(224,147019264542846490786566762669879754940462),(226,454910295165779973),(227,106115624075360),(234,77380661402819776862339216),(236,110513066713241),(239,88521357631584),(241,88521357598816),(242,106113677910112),(245,88521223381088),(247,88521223315552),(248,106113677893728),(249,8560118009301302452357),(250,88520954880096),(251,106113677860960),(252,106113677795424),(253,5940563246247708852321),(254,801735851965104252),(255,972894630252486813),(259,77077470577609399957078118),(262,140754468774089),(263,9076653869361651818659),(265,900820541056893000),(266,1153051260469248096),(273,16577388646),(275,70125630574459423805980768),(277,1058471818326024355),(282,1153043564894232672),(285,1908838),(286,999917329072070758),(287,12148056210),(291,9408884418821112406119),(294,1324087980348203042),(295,1324114368627269666),(296,855784546460967014),(297,8560081979953923776648),(299,106115624050841),(301,11745419366),(302,12282290278),(303,1044943977483362406),(304,100617059221606),(305,16577650790),(307,6789226074075802402952),(309,436879402505281556),(310,855784545320116374),(311,9445732883617312669792),(312,37480611523162883175743516),(313,14228562004),(314,972894629782741145),(324,737844303674773939675023573027),(330,619031984101509871056360349820),(333,7084279387717310062645),(335,1765436344710070278),(336,8633995065285605040261),(337,90716957892709),(339,8633995047142119637016),(344,118780356360881986638880774),(347,17114783846),(355,116561655931021),(359,1031441975297622069),(364,30528955996465790372315142),(365,55617229219272693566046236),(366,106114751766685),(367,77380476696672315993678001),(368,8560320674031970852967),(369,1153040265352839264),(370,1153027620231094445),(371,140203772854416),(373,7674638256168252833925),(375,119311307448416),(379,1153027620230799456),(382,98966785204276),(397,15089873537195483340806),(400,1805968741356404742),(401,968391031362732128),(402,1841997538375368710),(404,1837526928123854914),(406,1769972933713297474),(407,1153038616085397600),(408,1806001730732261442),(409,114911918678112),(413,16040452198),(416,118210990497894),(418,1031424930250555494),(420,106115154313369),(421,1825629815405912092242252031639556),(422,855785096552431766),(426,1053962173263609884),(430,1153043564894691424),(432,9335178471028568891445),(440,53199119357137852752724021),(442,131404995551334),(443,869295894763405408),(446,12752076954),(453,7969961829224621981798),(455,1751958535203815490),(457,77379443773591873450606688),(466,1824016129241743426),(481,1148519072331612335),(482,140200551833744),(483,116558433640501),(488,554003234286264358),(498,262472305979671137239836409884),(500,12349513906),(503,108312768168068),(504,109412279795844),(505,117112149655684),(506,124805442584708),(508,9408965492959381577830),(511,414377899861417989),(515,11953868503918762827780),(516,2028481146727829771642927361236998),(519,4021867644610805334082),(522,454916894383251476),(526,60480052568134),(527,954875284611965060),(528,1026932878649892996),(529,83017289097269),(530,125358554259597),(533,179226167279687),(534,1148513023272624275),(535,179227241136199),(536,262470491963644309505084358662),(537,14362935495),(538,8781505959783715651686),(539,14462819345579271913478),(541,16980123801),(543,8560320675683251912867),(544,9224480051020600803506),(545,140202900766822),(546,98967590502465),(548,4612122914322634711060),(552,38083524784854321131028486),(553,32039744327097051387052036),(554,12147982364),(555,262473817026188621641226010630),(557,3984965150914137309189),(559,544517586435401577992574348369483201396754),(562,941362834717261920),(564,19345137646807024857645062),(565,30529029805961730265759748),(567,959377233897848985),(568,9076626847212990832787),(569,112710814679172),(572,220701672521990150),(573,38387896264766051968630826),(574,120407396073604),(575,129203489095812),(577,1153061709117907046),(583,490949539156009030),(585,579426064126848921316006887557),(586,1153052362061488304),(588,17046683700),(589,1144015470690746513),(590,2576128490155725788161253572739078),(592,1062946280693801093),(593,255035597656455968619560566788),(594,262470491963644302907209203716),(595,32039854998554296940249104),(596,766327098550714920461138449639992085228683463467408080900),(597,628937619814625296824209219608),(598,896273507364388902),(599,1148536116775272544),(600,172880225238078554912935381689483755831300),(603,55314997849939078796058689),(605,7969862735735947329632),(606,2048768509300564448245748093591558),(607,1148553701444059172),(608,1463728159052103746),(609,14027432032),(610,262470492258837264976979705860),(612,14027399264),(613,128105185050676),(615,14026940512),(616,941364485729419361),(624,14647120165776485146642),(628,74357018553099709329178777),(629,4746658320652061356271336131027076),(630,119989614136321549866778630),(634,3837377677628765667349),(635,8634121187518869840077),(640,105565264224320),(641,7859258825890554134660),(647,129757741351014),(648,4501446958981254103063),(654,1153061709118423142),(655,1108014716520022118),(656,1031444725688344777),(658,999917878962077846),(661,12819243169),(663,119311441764448),(666,119311441666144),(667,119311441272928),(669,141304358510688),(670,119311307055200),(672,119310501748832),(673,64685353597620216331944033),(674,129207046316134),(676,977398780306587745),(677,977397680794959969),(680,9445881511200907837542),(681,636373118400188471189978751129),(687,572010485097168925),(699,8560226105037402456160),(700,4612140928723895885849),(701,138003004563580),(703,9445701350173046521952),(710,12913153249393756520478),(711,12913288357932669026334),(712,12913288357382577635358),(713,122610245099616),(714,140202699612256),(715,1144036911503073377),(716,140202699579488),(717,122609976205408),(718,140202699120736),(721,77380661420849020255346832),(723,1004422578033639521),(724,1144036915529629793),(725,900826038614851656),(726,1157564759123951713),(727,108313372303506),(735,141302211158112),(736,122609573568608),(737,141302210764896),(739,141301808111712),(740,1153043564894748768),(741,999917878492004448),(742,1153043564894355552),(743,1153043564357484640),(745,1153040265822601312),(750,7932969247590541836432),(751,414377897445457925),(752,15053020601789300105250),(753,15369347174),(756,1108011415703437414),(757,1071974922304405606),(761,4501496501875354673202),(771,17249050720),(772,125908377215149),(777,1153061156073644135),(778,529893954154128050538366640201),(779,454892702778204165),(780,11611168870),(781,1139480531223371831),(788,17248559200),(789,128106528039079),(790,15772000358),(791,17249067104),(792,20937491126553073296562810781847126022),(793,968384433957838950),(794,15369535661),(795,138002938036308),(796,855784544783220838),(797,828762947354427494),(803,1153052362329661542),(804,139648782508177),(805,140202632290479),(806,8560118013149995991142),(807,125907370434662),(808,14698299549),(815,490951190168395849),(818,16980115520),(819,1153060607123595360),(822,1482898),(830,9408902454661239791792),(831,855784546460942438),(833,574464024742419781414476505113),(834,824255499100815462),(835,8560194570494498078865),(836,1026915279953231908),(839,9408947492306915049574),(843,3984965149814424313933),(844,631424986976054345316255056024),(845,1482915),(850,1648378493627318318),(851,855785096552513638),(852,905324141422518374),(855,1148547111690059878),(856,124258102992998),(858,110514207752337),(859,9445881521097653338208),(860,89070240825409),(862,77380661200134150908846116),(864,117108861190276),(865,562997787881611289),(868,14430150809),(869,9076766462650938220691),(870,436878302859436054),(879,108862792130662),(888,9445602264932790018144),(894,572024229395660831),(897,100059853537308),(898,14430150852),(900,135252883726502),(922,104464141959315),(928,85772175048732),(930,882800644452352133),(935,116010624893074),(937,9445732883614561083488),(939,8560262138234951237728),(942,1153061708313116862),(947,9076766468696171503718),(949,101167351996575),(950,110513871962265),(953,6789226074620792348692),(954,9445669824975655346272),(955,9408947493956987895987),(956,1153052362329890992),(957,14499438098204019703812),(958,14647012050793696116740),(959,106114550341728),(960,14794586003383372529668),(961,9445732883068026953824),(962,1153051260939215021),(963,100617462063206),(964,1153027620231118944),(965,1648378493828644910),(967,6789226072975619637384),(968,3350793),(969,12953509984),(970,359033743667864827568477904900),(971,472936922368302842318548049924),(972,14757800630218742456338),(973,1153061706299678895),(974,15052948535398095282194),(975,12148048025),(976,3219733),(979,3350805),(981,3252503),(982,12953460894),(983,3350807),(984,12953575568),(986,3350811),(987,9445602261634725052560),(991,3252517),(992,3285285),(993,99516809420947),(994,3350821),(995,12148162693),(996,3252519),(997,1004350551364132889),(999,3350823),(1000,3219755),(1001,9445777926760882086064),(1002,463924643527991334),(1003,17181941965),(1004,3219773),(1008,3350845),(1011,1126006021661474960),(1012,3350847),(1015,1450142),(1016,3252549),(1017,3285317),(1018,3187015),(1020,3252551),(1021,783714856452989024),(1022,17114325136),(1024,1153052362329948318),(1025,486445941139071012),(1026,495452590436966473),(1027,135255702298726),(1028,68726725288027),(1031,55617265986636958923530332),(1032,972888033585070176),(1033,1031448573777617060),(1034,619028357102712619032512872605),(1035,563017030409297997),(1036,905324142563459230),(1037,1126029112211030179),(1042,94568872820868),(1043,16846094549),(1045,4612122914324044087316),(1049,855780697969082470),(1050,1026909785281298532),(1054,1153032016062783584),(1055,963859390498111574),(1057,106115691372688),(1059,954852191243370580),(1061,9408965512753543913662),(1063,8191327264458147430550),(1067,70125667436400930001584260),(1068,810737003167514676),(1069,14295654532),(1071,14698307716),(1072,53332622934033),(1073,120407396147332),(1074,572010484829167638),(1076,864780198695960640),(1077,427876053152079903),(1078,1144020416680927285),(1079,106114550341789),(1080,94019184214160),(1083,1126006021392851088),(1086,1026930677746671685),(1087,140754468479159),(1093,7822360849539354624096),(1094,729666712316706840),(1096,12953509990),(1097,2152281908490562766520595165889521123907223558),(1102,7121298997547969659037),(1109,819744202422255670),(1112,140200686059680),(1117,923333042776555660),(1124,1134996176338190460),(1127,57430765657770610398552216),(1141,75566497671433415650746522),(1146,8560194579841018003609),(1151,95118494507141),(1152,1031440325292630162),(1154,120895681248669875870777348),(1156,77078097829965448764604594),(1157,106114550341785),(1158,68726658211932),(1160,1148557006153908407),(1162,117112149835957),(1165,117112082374789),(1172,69825498669118),(1174,16980590785),(1175,140754468470848),(1177,71335183677927803335647252),(1178,168796006615221842187011064880922290601988),(1179,905324691849511070),(1180,108312365498509),(1181,549493036448129074),(1182,463922444504809545),(1185,140750441873561),(1187,1053962173800874068),(1188,9408744802284324929702),(1189,108312969625746),(1193,869289846644121754),(1194,1044931881714614281),(1199,495231632795855984555747049604),(1201,19949194651676926294409220),(1203,95668317429913),(1205,12064467880474358890500),(1208,905324691983728793),(1212,1044931881579372553),(1213,1053962173867958469),(1216,140754468143128),(1217,9445804950007443751057),(1218,137451906982058),(1221,138004078960837),(1222,515036255498959830755702833285),(1225,8707732494287625265309),(1227,77380660758732454326886425),(1229,83571272851480),(1231,1031443076219551945),(1232,436899197472735261),(1235,75564984997886975089688720),(1236,12953493651),(1238,14698586181),(1239,106115086336028),(1241,7010587004609114587238),(1243,8560230599291517042833),(1245,34088551882774),(1246,9445602261634255102097),(1248,30240126828564),(1251,1044936277747040293),(1252,9445795941157780619409),(1255,3579060193707361017881),(1256,540388671385284996306840201641253796888580),(1257,125905625358388),(1258,1044961022799421613),(1260,436889297707253777),(1261,14295793843),(1262,8560149538896942063752),(1264,563003286043754525),(1265,128106527227976),(1266,1004359347591520278),(1267,3837359656632313913361),(1270,75318694191126),(1271,1153027620230914201),(1272,8449626716386238865554),(1275,9076798002144061595846),(1276,9445777926758532939921),(1278,122604070322286),(1279,572010485164728352),(1280,100065961246871),(1281,499958389288804420),(1282,105014568083509),(1283,125908377288837),(1285,9076770979996407218326),(1289,84023517550922875531362322),(1290,1153052362061512897),(1292,572024230066839646),(1295,75564985024911871522898077),(1297,56631627382820),(1298,17114833089),(1299,76168968148188647481917488),(1301,101715093749812),(1305,436895897662758932),(1308,1450048),(1309,9076770979995400216723),(1311,563003285440069652),(1313,47834460618772),(1314,574473094970082794893888233608),(1315,14698610901),(1317,135252883726493),(1318,12148162733),(1319,59380608049219),(1320,1126006021661343888),(1322,1062975419631042693),(1324,106115154436246),(1325,172881056634402425068398018199786461724678),(1327,855785096552407190),(1328,869299194036486302),(1329,572024229395619902),(1330,3726625153942532038681),(1331,34088551882790),(1332,7933059333877948137574),(1333,9298023792249535987765),(1334,130855172620390),(1336,4612172464368527310884),(1337,1062977069368344687),(1338,119858378547347),(1340,8560320698775009566884),(1343,572010485164548127),(1346,16577446042),(1349,468414498119122961),(1351,128105184821300),(1352,106114751668377),(1353,1153061709118160998),(1354,46733808017427),(1355,9408668240540568117398),(1356,140203101831270),(1357,572025879535296567),(1358,51682885672982),(1359,15235195044),(1360,8560194579841018019993),(1361,8560320675683251806344),(1362,125909316288644),(1363,563009333559468052),(1365,137450900111423),(1366,125906430828680),(1367,217711624323100),(1368,3579051173862111911956),(1369,125357748953229),(1370,1107991623554752662),(1371,1044936280432205960),(1375,35738288791561),(1377,15235481813),(1378,1416263395516071695166875080784786096824303620),(1382,9408803348528047005798),(1383,16845357180),(1384,9408654723690814513177),(1385,14497276117),(1387,4990007617582793217391283436707893),(1388,59380540940324),(1389,1139548708125507612),(1390,53331682893845),(1391,1153027620230865041),(1394,982954919705794484847643869190),(1395,8560248627436069265541),(1396,129208187396292),(1399,9445881521099734106305),(1404,1031443076219551949),(1408,137451906982042),(1409,7010564482212260143250),(1410,29319845709387882234544132),(1411,138548666179608),(1412,490945691066671136),(1413,495453140528439334),(1414,83015275585556),(1416,752158319288533062),(1417,2072769),(1418,1107989974287311011),(1420,382835108740366361),(1421,2072749),(1423,120408067317917),(1426,4058752127208773902383),(1427,454914145604149268),(1428,454911396825079828),(1430,3726679198787327729689),(1431,3726679198787327926301),(1433,3579096243393221804052),(1434,8560320675682781962373),(1435,50583374045252),(1437,125907034874034),(1438,50583374045204),(1441,7969961814929762885768),(1445,463926292795432998),(1446,391847256133091353),(1448,414377898519330836),(1449,140200686010538),(1450,67626139820052),(1451,563003285440184340),(1453,69827377856604),(1454,382835107532316680),(1456,117658147291287),(1457,1482916),(1459,14430150857),(1460,135804183290052),(1461,30240126844950),(1462,968374536876777616),(1463,1144052856703139893),(1464,12953493668),(1469,83018967040070),(1472,95118293147793),(1473,69827377741886),(1478,828757450333233285),(1480,96768634413196),(1482,1144045712361414830),(1483,130306759041148),(1488,67626139820100),(1490,9445881489759491457184),(1491,15906676860),(1492,129208187396260),(1493,15772459172),(1494,1153027619291398297),(1496,463918596079820822),(1499,131406605836410),(1502,129757741613220),(1503,129757741613093),(1505,9076798002144061104275),(1506,563017030879158357),(1507,16845996156),(1508,8560262142083443769353),(1513,94568469995573),(1514,1153027619291398207),(1516,6420246148357993767059),(1517,11611168925),(1518,423386199232012313),(1519,11543978036),(1523,65288783381669157729132594),(1528,14698250387),(1529,31435797966661147397750805),(1530,2576128491667288936085706539925510),(1533,1044961020786090148),(1534,869299193969508512),(1535,414377898519330841),(1536,1153061708850094270),(1537,129205368406189),(1538,129205368447149),(1546,53332622811168),(1552,99517748945029),(1553,9224435015574619545770),(1554,137451705573539),(1556,120409476751519),(1557,14647012061241271173124),(1563,122060489244826),(1564,981896881704902803),(1565,1135012671427887157),(1570,122602056810528),(1574,128657491853484),(1575,1053962173263904832),(1576,4575283480919508918338),(1577,1053962173263806516),(1578,140754468372532),(1579,50583239565331),(1581,382836206641291283),(1582,2576128492272046993798200480104454),(1584,3837377677628094578708),(1585,463926291855884326),(1587,2576128492272047016320048250077190),(1589,1148518522240049296),(1590,436895898602283033),(1591,2097405),(1596,1677885447),(1597,53332421550100),(1598,114905475432480),(1599,138546988474418),(1605,68725584339012),(1608,141304223744064),(1611,105784551419031454325391380),(1612,1107991623554752535),(1614,46734747738132),(1615,490942942623146004),(1620,12953510069),(1622,2147688455),(1623,144295842370688724872495736458395047297030),(1627,106115154485412),(1630,16980484196),(1631,1139541012483932224),(1632,122604070322238),(1633,1135035763589218428),(1638,51987721358538431929761808),(1640,6174711875),(1645,386269332112014665571836854288),(1646,57181517660167),(1649,486447590608248900),(1651,549493036313624595),(1652,53332488216599),(1654,125908578640005),(1656,7527046289180872278148),(1660,3984965149814021595204),(1662,572024230268117079),(1663,572024229194113079),(1665,1031443076219478197),(1669,51683154124870),(1671,51133398310982),(1672,38387305919409498479984711),(1674,128654404575399),(1675,137451705442451),(1678,1062962225491771532),(1680,959382182841319577),(1683,14497259699),(1686,307029079380134328772889460740),(1687,17181941979),(1690,972894631594893445),(1691,69826371108955),(1693,4058752127208035762198),(1694,38387232159456451948437542),(1696,118761685950660),(1697,391851654649405465),(1699,571991241227903023),(1701,887268507200036962),(1705,563003286043729945),(1706,1044943427794681989),(1707,91813382119446),(1708,563003285574426644),(1712,4612172464368527310916),(1715,1031449121452834983),(1722,463922444504735766),(1727,9076798001594171465926),(1734,17114833146),(1735,2089213),(1740,972878685253345416),(1742,207996898847158477818741964804),(1745,3984965149813551693844),(1746,563009333223923732),(1749,391847256133115929),(1752,38387453524891685003911241),(1753,138551350435869),(1754,954846687443263509),(1756,16980484314),(1758,328791912003870725),(1764,74356059178275094559613072),(1765,7084364974254185283648),(1774,1499317),(1775,631424986976067842369496899746),(1777,10256772556582583205911),(1779,1031434827935907973),(1780,572024229798092847),(1783,127558718496901),(1785,1044936280230731909),(1786,1044936280432230533),(1787,563003285104205849),(1789,117108525678739),(1792,69827377872990),(1799,436900845800628241),(1802,8412674679794598215812),(1803,553999935549767716),(1807,135252279746735),(1808,8560190076241860485272),(1809,1044950024864448657),(1810,1107991623554752678),(1811,8560194579841554874513),(1813,1112518865903722669),(1816,138551351279669),(1818,3837377684774920298501),(1819,3579060193705750372372),(1822,463926292661215268),(1830,1031449123533430937),(1831,8707908163813036957892),(1833,122060489244829),(1834,864789545618538560),(1837,74356059205296692592320662),(1840,106113409360005),(1841,105563384447028),(1844,120409275383965),(1846,9445804952205393264805),(1847,140750441873568),(1848,140204242903215),(1850,1126029112412356783),(1852,69827176415279),(1854,138551351410741),(1856,106115086336052),(1857,117111143178404),(1859,140750441922720),(1860,106115624272032),(1861,1507509),(1864,486444290798067732),(1865,105011884302430),(1866,1148553157863170223),(1867,1482905),(1869,50583239335955),(1870,414377900465627161),(1871,3984965149811403948052),(1874,118211795853513),(1875,391859901523484697),(1876,743153319124181090),(1877,572025878663061566),(1878,53199119402182096639008866),(1884,9224335911640584355991),(1886,96218878607500),(1887,30239120105491),(1890,1482925),(1891,8191327264458348740791),(1897,83015275585544),(1900,8560320691627646886052),(1903,1053968221517553861),(1906,1053962173935091798),(1908,7010591510956984156304),(1910,3837341646082565283910),(1917,1012665479947595263106229518340),(1923,887268507200036900),(1928,1053967671761666148),(1930,1053962173263577112),(1936,140200484511891),(1939,1031443076219551877),(1941,589330793883374830065117896774),(1943,8781713156152967176329),(1946,79792941346134117385961476),(1952,828748653367836817),(1953,122060489269405),(1960,138550546104385),(1971,2072805),(1980,6308945927),(1981,7379400247656378327068),(1983,16980590821),(1984,87421711753356),(1996,3837386685926861209608),(1998,8449581680390435315910),(1999,138550545227805),(2009,55617339782617703767531593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480437 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8c34f81910861 0x36c47748c151c1e 0xd8c47c86490b06 0x268431c884d11c6) (w 0x1a743134277814e 0x29c21481ad0ec2 0xea289c7010c86 0x23ca01dc41b0472)) (q (w 0x3ba405d803b1696 0x1c041a886f30a26 0x14fc473864304ee 0x914030815502b6) (w 0x57431c8363069a 0x38a01dc1cd014e 0xc441a887010936 0xd8c52f803b10b2))) (q (q (w 0x14342a1403b82ba 0x9b413bc363014e 0x9da01dc15d0076 0xec451812712ce) (w 0x57452f834d04b2 0x1c0470f403b86c6 0xd8c09b808b11f2 0x1c0443288f8824f)) (q (w 0x2ec4327415d91da 0x9b6286843311ce 0x8e406481b90505 0xd14551808510b2) (w 0xd8c136806d0cae 0x47408180a70a1a 0x49c05440c98242 0xec47680c90242)))) (q (q (q (w 0x84c32081a0824f 0xd8c1a18949159a 0x48408e884d0a1a 0xec05380c911e6) (w 0xe449b41b991f2 0x18fc0d088e70d6a 0x14341b18acd010a 0x23e44798121109a)) (q (w 0x23b405380c90116 0x49c04d81370076 0x4741b18b1510b2 0xec053810302ba) (w 0x49c1a381b8824f 0xec09b80c90116 0x1ddc63540c991da 0xa8a093c701078a))) (q (q (w 0x19c318827d0cba 0x15f42c281270156 0x91469d851b0d3a 0x2b343f78b4b0852) (w 0x2134286836311ce 0x23cc01d81210206 0x1964053863d0e7e 0x216412a8e22824f)) (q (w 0xd8c29f8ae708c2 0xbd4142415d80ce 0x5744738b4b048a 0x4742868363010a) (w 0x23cc05380c90076 0x1434566815d80ce 0x49c053803b0242 0x21646aa85088343))))) (q (q (q (q (w 0x31ac12c8b150df2 0x49c0d080a9078a 0x48408e83630e02 0xa12064c0c90076) (w 0x49e12c83630fde 0x239c42c8fb304bd 0x49c03680610866 0x49e053850d06c6)) (q (w 0x6861288fb3151d 0xd8c093830d0772 0x23e401d8121023a 0x682093c0a70192) (w 0x1b6c3a6830d0722 0xec08183630a2e 0x29c06488f90b06 0x3240ae863a8193))) (q (q (w 0xd8c09380a900ce 0x2162064c03b0242 0xd8c3f7814b166a 0x8a40608c6a824f) (w 0x49a060c363061e 0x47409080c90caa 0x132c060403b8076 0x1c042f7847110b2)) (q (w 0x19f2060c36311f2 0x17bc26587ef0d16 0x32404380ca8193 0x5dc26787ef155a) (w 0xd4403381f505b6 0xc4408e8a9718d6 0x1c04060825510b2 0x21e01d836311f2)))) (q (q (q (w 0x49429e84ab05b5 0xec1b1813700ce 0x15043ab40c18e7e 0x38c42c40c980da) (w 0x17bc1b184cb0296 0x49a043c0870182 0x21c08e81210996 0x48425b40878bde)) (q (w 0xd8c2658aad024e 0x21c030800d0bde 0x7ac1338444810f 0x36640af81f50152) (w 0x3061b1803b0a7a 0x7ac06082310889 0xd8c01d853d02be 0x21643c784448183))) (q (q (w 0x57c08e81eb0182 0x14f41b1815b1b32 0x14f413a40c18076 0x78c0ac40e38076) (w 0x19c07180a90242 0xec29e83630182 0x38e3e783288183 0x18ba090c21b1e0d)) (q (w 0x30404588f90076 0xb9a092c087026e 0x1bcc3ac875b0b3a 0x1c0401d8c6b078a) (w 0x4dc060808b11f2 0x552092c125010e 0x1ad4473842916f6 0x133c04280cb084a)))))) (q (q (q (q (q (w 0x14341b18acd0fde 0x23e405388ed09aa 0x21c09b80c10116 0x4940fa80670132) (w 0xba44b8403b8076 0x30632c80c8810f 0x1ba064c52f15a5 0x5c121827d02ca)) (q (w 0x4c40fc81a9001a 0x5e1af834d07c2 0x3894065c8cf1509 0x15542d44125861a) (w 0x282a093c5290a4a 0x1fa098c12b0a5e 0x1dfc1f0407f899a 0x14c404241598c52))) (q (q (w 0x434270415d88c6 0x51c44141a181b2 0x78e65488c08373 0x8fa0dbc1b70b51) (w 0xf041b481331bf6 0x377a0facddd1d16 0xde40b382110b4e 0x7d60fa872306f6)) (q (w 0x23141b48ad11105 0xde2109ce8b075a 0x209c28584e70b5e 0x385c53142438a0a) (w 0x97e273823e84a3 0x377446142678a0a 0x99c177805904db 0xc1c0fa88dc84eb)))) (q (q (q (w 0x7d629882ef163e 0x234c0fa811704d9 0x99c177853f0a62 0x9b613a88d283eb) (w 0x3c8411f42758a62 0x19cc39d88db0426 0x1b9c10d88d715b2 0x7d413a88dd056e)) (q (w 0x9b446e4213846e 0xfdc34484bf04c6 0x84c6818b6911ae 0x230a0fac21b03ea) (w 0x220c0548b4d04c2 0x1b840b38b6103de 0x1804281818f0a7a 0xe455982511446))) (q (q (w 0x234c10d850907ee 0x84e46588d70c8a 0xfe4067894b0a11 0x33e39182b70d1e) (w 0x10a46a183691105 0x23746ee88c3019e 0xc1c469825f0426 0x7d446582671d16)) (q (w 0x140c0b4823e819f 0x33c27185090072 0x139c0b48502819f 0x33c1168241104a) (w 0xe2c0db89f6819f 0x377446041b78682 0x84e2f3881283eb 0x2d8a073c16101cd))))) (q (q (q (q (w 0x7c637422d819e 0x9060fa8e7d046f 0x9461228b0b04b9 0x363c46d801517a5) (w 0x1dfc2e7425f8482 0x902130c7690c96 0x1b9c40a42679122 0x28e41af8a4b04a2)) (q (w 0xc3412083c911ae 0x39d4275882484db 0x37bc21f86e90dce 0xd7c32a8a4b113a) (w 0xc3412083c91472 0xe1c450826d04eb 0x9de525824084db 0x3b7c626868b0c1d))) (q (q (w 0x2092108c2990422 0x114a108c211140e 0xc642fe86e5091a 0x2b642eb821f043a) (w 0x345c469821111ae 0x1bac3738707130a 0x9b434f82770dd2 0x1ccc1868e6904ce)) (q (w 0x234442483871142 0x97c46e870d0482 0x90431f88908423 0x99c13a88d684cf) (w 0x846468821117a6 0x123c20785891a15 0x99e46384290cbe 0x6de2718531036d)))) (q (q (q (w 0x15740e881991999 0x12cc2da85bb0922 0x1a7432e86a30da2 0x19cc3868cfd0b06) (w 0x9b631482148333 0x66446987071495 0x196413683871142 0x1a9c0a388830ce6)) (q (w 0x9041e48a3906be 0xe1c52588a08333 0x5a13ac7070482 0x318c2f78629048a) (w 0x234c21482671f66 0x664465864304ea 0x51c51c835f0d4e 0x90418b83c90422))) (q (q (w 0x90200bc25f11ba 0x5c46d801f10fe 0x6661d38240802f 0x90200bc1f5002e) (w 0x51c12041f5996e 0xf74161886e8423 0x97e120801f07b6 0xf6c1ee82c110dd)) (q (w 0x21bc164881484cf 0x287c4c2830d07ae 0x904186898504ce 0xe1c3b788da84cf) (w 0xf6a13ac8a10482 0x2304133827505be 0x1b3445042678482 0x242c437877f1106))))))) (q (q (q (q (q (q (w 0x9d6120810304b2 0x6ba13bc66f1a29 0x904460835104ea 0x99c37986e7069e) (w 0xd4413b8b0303ea 0x99c37986e7069e 0x3741be41af83ea 0x1b9c1a7835104ee)) (q (w 0x6bc1888cb704ce 0x1eb41f141af8482 0x9041d381ae83eb 0x99e3148788835f) (w 0x18a40fa42758482 0x9d41d783b10efe 0x1e4c12041f58482 0x9de11f88c084eb))) (q (q (w 0x99412c889d1141 0xbe4371834f18da 0x90411f88c11632 0x6bc0fa821b002e) (w 0x8fe0cc87070d96 0x220a132c5391685 0x20940188265047e 0x6bc38386cb041e)) (q (w 0x1c74580423f8332 0x90407b882b11b6 0x9045b081e3002e 0x8fc0fa81af0436) (w 0x97c450423f826e 0x8fc1a68bff0ad2 0x3dc41588db0332 0x6bc10d801703ea)))) (q (q (q (w 0x9040dc824103c6 0x88c38386148373 0x9720fac1b91196 0x8fe0dc88cb1f66) (w 0x9742a5804d024d 0xec411f88d3028e 0x5c277835106a6 0x9040fa873f0372)) (q (w 0xb6411c88d6824f 0xc4418788c1104a 0x5c4248127060a 0x6e446581af0436) (w 0x8e471e88d6824f 0x234c365882504ba 0x232c10d801710ca 0x83c09381030372))) (q (q (w 0x7d471281af0332 0x244446d41278482 0x86c00b80f71056 0x90409388dd035e) (w 0x9040f182111106 0x15c464f401784ea 0x9041af8016824f 0x230c5df89c0802f)) (q (w 0x19d446b8673002e 0x130c0ea8c4c8333 0x1664130864b099e 0x1745de41af8dfe) (w 0x235c33981991182 0xe7c2c641998cea 0x143a0dcc7490e96 0x86c499405d80ba))))) (q (q (q (q (w 0x17446089c10e62 0x230c46b8673007a 0x7241c4405d802e 0x10142fd8b051382) (w 0x1f7c0038a3f0ace 0x103c00b88c3074a 0xf8a0eac127118e 0x15d41b288a103e2)) (q (w 0x21f42bc84ff1182 0x754314826d1196 0x231c2078a390bde 0x4dc04680070ce6) (w 0x130c62641d5824e 0x22840f88e530b9e 0x15f426985750c52 0x1d2427e84ff147e))) (q (q (w 0x234a0f1c137011a 0x2343b48a43035e 0x78c46e8a3f026e 0x1c3c32e819907ee) (w 0x11c0ea41998cb6 0x7dc5d241998332 0xe0c4628a3906d6 0xd9c45841af8c5e)) (q (w 0x2b9427e41d583ee 0x78e37183010606 0x1adc2c78a9d11a5 0x230c19b8391072a) (w 0x24ea0fac8dd002e 0x1adc54988d30bae 0xda47a0420f8c5e 0x7d4081820f0ffa)))) (q (q (q (w 0x75446283851142 0x220c39181af1182 0xcc4411862f0332 0x49c0ce840f03c6) (w 0x5c46188dd008e 0x2d520d7c849118e 0x17aa0d7c1af0e56 0x230c122824901ae)) (q (w 0x232c3be8a13002e 0x1b8c26c88d30f56 0x67420783fd080a 0x49c51f8b57167a) (w 0x230c4638849008e 0x159c46e8199002e 0x7dc1f141af835e 0x28e443e8a3f0c52))) (q (q (w 0x22c462888306d6 0x231c093840f0bde 0x6bc2778199008e 0x91426c8a1283ab) (w 0x9b43b6815716ae 0x220c3398a3903aa 0x21240ce81e30f56 0x103c2f7808b118a)) (q (w 0x230c02388c7024e 0x6bc2778199002e 0x49e1818ce6808f 0x176023867500b9) (w 0x2b7c4f782e70d9d 0x55e3b4824705e6 0x224170817f1049 0xe443a540898caa)))))) (q (q (q (q (q (w 0xe1c45081e91d12 0x23141b5815711ba 0x17404488c10706 0x66444186730caa) (w 0x19d446b865d0e1e 0x5473e4047808e 0x2263d68bd480bb 0x2282039c6ff00e5)) (q (w 0x36942ba85cd03d6 0x1664039808d0a6e 0x21f2039c62f008e 0x290c450883d0226) (w 0x23140468da50aea 0x234c31780470e52 0x18bc5d6415780e6 0xe4a0bfc15705e6))) (q (q (w 0x230c0bf88830f96 0x234c31784ef002e 0x15f45ee417f80e6 0x1dfc0fb864b1106) (w 0x234c26a815702fe 0x1ce00b88c300e6 0x7c4450857516b5 0x15f419985ce82af)) (q (w 0xf7c0bfc3911706 0x55c0ccc62905e6 0x55e03988dd008e 0x23400381130115) (w 0x1cc46e8157118a 0x11c55384ef0e52 0x3d474b808c808f 0x1c3c388819c80e7)))) (q (q (q (w 0x6e40568e7c8227 0x1584372819d0cc6 0xbec39484f30ace 0xb520abc1131042) (w 0x224c0bc41af8676 0x2124236865d0372 0x7a400b88c3118e 0x135c2f98c8a83ab)) (q (w 0x2b40ea84a50cf2 0x1ca40ab87331cfa 0x228407b888305f6 0x208400b88c301f6) (w 0x21243be8113105a 0x1cc46080eb01fa 0x1720abc8c7008e 0x11c07d88a10e52))) (q (q (w 0x23740eac0731182 0x19c20abc15703c7 0x18a434e86f106de 0x1c940b387ad0372) (w 0x2a414b8c228373 0x1bf42de81d70156 0x313439285e50372 0x122c0b6816711ae)) (q (w 0x62405688170ce6 0x23740f4870d16b6 0x15c40ea8e7d1ea2 0x20840ab848508ce) (w 0x231c424877d0f72 0x220c07580fd0e52 0x11c07d88a101ee 0x5c46180731182))))) (q (q (q (q (w 0x1bdc339867081d7 0x1c943148379178a 0x31341ef82970d5a 0x398403e87b10152) (w 0x5a40b388250f5a 0x7a40c7818902da 0x220c394870d1cfa 0x11c07d88a101ee)) (q (w 0x3ac10080731182 0x17602e88c0808f 0x71a023c04703c5 0x265c44140738722) (w 0x230c297853d11a6 0x1664219407d802e 0x35c11d875d0aa2 0x17445040eb8c5e))) (q (q (w 0x1763948317070e 0x237207ec6291189 0x17473e88a1015a 0x2b600b88c3070e) (w 0x55e46d86c911a6 0x1640dcc53d0369 0x55e0ab89d283ab 0x1f0a0ebc6f50885)) (q (w 0x106430088250436 0x1bec62683f70baa 0x75c35783f90a12 0xc1c39188d7056e) (w 0x308421041d79182 0x75c23a84e50a12 0x75e4608433060e 0x280c33b80230951)))) (q (q (q (w 0x18042fe844b1516 0x188448a850907ee 0x10a41b4824b0492 0x6e40eb85d71696) (w 0x5c46188c71092 0x236c36488d30872 0x23040ab88d70c8a 0x55c0ea88dc82af)) (q (w 0x234c00b88c31182 0x2b446d41578d92 0x1b244698157015b 0x291c6dc873c82af) (w 0x237430d853d0c0e 0x5c46181571b1e 0xc9a0abc6c911a6 0x85c54c41b99202))) (q (q (w 0x13410380df104a 0x167c37f85590d32 0x5c0ab84390a92 0x37e39084e50836) (w 0x218c2f3885b1211 0x1c8427285950ab2 0x23143b180b283ab 0x75415b807d0a76)) (q (w 0x55c4418a4701be 0x35d203ec41b002e 0xc2405c40b3821a 0x179c5f888248173) (w 0x139442f898b0df6 0x1b9c7bf40df8836 0x2cec46241d581be 0x75e1c383851182)))))))) (q (q (q (q (q (q (q (w 0x164c4278a01186d 0x33320f1c4e50a5e 0x16ec1cf869f0972 0x15f45c18e790e92) (w 0x3140eb88a11e86 0x230c46e870d0a9a 0x3a4c73440c5802e 0x7244508f430afa)) (q (w 0x237421c81e3018a 0x8400b81571106 0x8600b88db0dda 0xbdc412817110e1) (w 0x18a45f8837b06f2 0x45c1c88397118a 0xf446984330d06 0x1b9c0ea802104c6))) (q (q (w 0x1f446e80df0dda 0x220c21c841b1dbe 0x8600b88c302ae 0x139c37c81b91181) (w 0x91421485e8807b 0x10e42198b6b0a32 0x5c46188d3021a 0x142426986eb007a)) (q (w 0xf601081571106 0x1f62f383130df5 0x8601087050079 0x39e201ec7c90305) (w 0x16cc46e81490226 0x51402e821d09da 0x185c46388491382 0x5c461810505f6)))) (q (q (q (w 0x237456285b8818b 0x17433a872d0e62 0x212410e85db0bfe 0x37e00b88c305f6) (w 0x39e42c0846b08bd 0x524089805d11ba 0x4e406f877d0f02 0x231c4248105018a)) (q (w 0xbec30b864509de 0x1e72062c0171186 0x11ac37285ff1df6 0x37e3868b5b0ad6) (w 0x185c02b813d0961 0x19dc194411385f6 0x380209cc90d0e66 0x15ac2d884310d3e))) (q (q (w 0x175c37284df0272 0x11443e6870d049e 0x276415d8325012a 0x9ac1c1813f1376) (w 0x140728ebf020a 0x1cc406f413d85f6 0x9245b540df8aba 0x20e43bd80c50f16)) (q (w 0x3804192829f0226 0x16d42dc8e791706 0x1bf433b8ac510c2 0x1c3406f890d0e66) (w 0xbec30b864500b2 0x230c02388d1027a 0x31642488c7002e 0x1df422b80550895))))) (q (q (q (q (w 0x3afc19a842f0602 0x67415e86a30ff2 0x31741ce85810e96 0x165a06fc64500b2) (w 0x108c0aa41138366 0x16400a88dc827b 0x14cc00b88c311a6 0xe4453040158a7a)) (q (w 0x1a467841559376 0x142c46584130816 0xdac0f4801502ae 0x23044d48276802b) (w 0x90a034c8c116e2 0xc1c5b180cf0722 0x1c04540cf9182 0xac012814482af))) (q (q (w 0x161c0d24025880e 0x5120dcc1090336 0xf3455f80b715ba 0x351c0dc8479039a) (w 0x7344248883079a 0x23741cb822d1142 0x230400b88c30ec6 0x23446378607003e)) (q (w 0x237402c88d30d92 0x234463786070ec6 0x23205bc0171186 0x23605b83c917be) (w 0x2340e6c01f0e6d 0x2363948ba70e3a 0x22c0eacd8f11b9 0x2dc04684ef000e)))) (q (q (q (w 0x1dec2768288811b 0x67c14f81830fa2 0x2de17d8b6b14ce 0x1dec15885df1381) (w 0xbbc290419f98ae 0x236c1c288a083af 0x8b47a841e3811a 0x236c02388d103c6)) (q (w 0x345c33641f5811a 0xe5c46e87231ea2 0x5c46181f50722 0x2b5a046c1e3011a) (w 0x6da0f1c4e304c6 0x28e43bc41b784c6 0x174c2ce846483eb 0x169a100c77f0b9a))) (q (q (w 0x2e20d9c5570366 0x199a05cc6f91a6a 0x2e41f442078ede 0x23446280b986ca) (w 0x8462a084ba841f 0x85e0468b131189 0x7c409f80f11141 0x8b604688c5037a)) (q (w 0x6e60e1839f0371 0x2a820e1c04711b5 0x23407e423f84b6 0x906271899e81fb) (w 0x23141c380b91181 0x2e602388d1011a 0x39d444e8797134d 0x25ec6a042438e4a)))))) (q (q (q (q (q (w 0x1cfc46381b70486 0x33c17d86171472 0x90446b80171186 0x2e445080151106) (w 0x1dbc46d804711a2 0x3f607e808d118a 0x168447583a9126d 0x1c9c7a1816d1cd2)) (q (w 0x2e445080fd0902 0x1dbc46d804711a2 0x209207ec08d118a 0x6de18983151a6a) (w 0x345c1bc82991049 0x34d47528c4d0e4a 0x90627181b71cd2 0x22840db80fd079e))) (q (q (w 0x11c46884e30172 0x234462876f11b6 0x3f43b488dc81fb 0x236a07ec08d118a) (w 0x6de07e83870e72 0x22840db820f1181 0x1c7405c88da836f 0x78a05cc8a1036e)) (q (w 0x230c06780fd0c26 0x237438680b9002e 0x236c1c883ad0f62 0x2e4120808d118a) (w 0x1c6c7528c4c8173 0x3f405c87390e32 0x234410b81c28173 0x58a05cc0b9019f)))) (q (q (q (w 0x316c3da80d50326 0x102206ac4a50652 0x15a407b82fb0376 0x14c406740fd8392) (w 0x289446e40b98172 0x3d446240cf80b2 0x33c1034193811a 0x23446280171186)) (q (w 0x1ca067c0b911a6 0x23146d5810d045a 0x1ce00b88c3011a 0x132403987751105) (w 0x33c46881931182 0x16404688c50ede 0x234c00b88c303aa 0x2b446040738172))) (q (q (w 0x17fc2b5846a815b 0x33e18e80e514e2 0x1cc05c80ad11a5 0x23403488c480e7) (w 0x1ce0c98072815b 0x234462838700d1 0x1a410b88da80d3 0xc4c40d40699142)) (q (w 0x1a468b88250e4a 0x15f411a40b98e4a 0xe443d88b830a5e 0x1740e388dd003a) (w 0x23140f880ad0c52 0x236c02388d1011a 0x138c2a4401d80d2 0x2e420d8ced0a12))))) (q (q (q (q (w 0x11c46880150042 0x23446280731196 0x8600e88db00d2 0x235c062805d11b9) (w 0x11c46880151106 0x23446280731196 0x236c00e80ad00d2 0x1782010c02100bb)) (q (w 0x1b940be861d0416 0x160415e83250f3a 0x4243868b830e96 0xcdc46e80ab020a) (w 0xeb43d88b4d14ce 0x1742f780210722 0x220c05682fb003a 0x236c02388d1002a))) (q (q (w 0x231400b88c31092 0x3a4200ac069011a 0x85c00a401781ee 0x76273874e802b) (w 0x8646f80d111dd 0x84a023c09711bd 0x1ea4509405d8452 0x1ce264888a80d3)) (q (w 0x13e2046c1df0ff5 0x93204bc4d70ac6 0xafc59240ad8576 0x3162ad84f88173) (w 0x27da068c5811a6d 0x42c21841098a5e 0x10a449e851b09b6 0x113405a81428327)))) (q (q (q (w 0x1dbc43f40b580ae 0x13240b08226836f 0x218473c8a5a8377 0x11602280148387) (w 0x520eac3bf06f1 0x1c44241e385da 0x82e3918aee840f 0xa7a107cbfb0029)) (q (w 0xe82109ce7910c2 0x3fa10bc3290fd2 0xae59e8b370056 0x3fe479864511cd) (w 0xdac0fb853b07c1 0x8b655b8134844f 0x1344711809b0186 0x5211ac6d5092a))) (q (q (w 0x275400a42418466 0x4400c83f08487 0x6540d240118036 0x161c1cf8ce90336) (w 0x15f463e86d48033 0x35c241851d0fde 0x19cc4c98370832b 0x23d20cdcbc505ba)) (q (w 0x38aa0d2c6570466 0xec46f42338caa 0x9364fc8014848f 0x2a212fc68d0029) (w 0x2c6c44f426185d6 0x205a132c0151336 0x1072135c4031742 0x181c4c042758852))))))) (q (q (q (q (q (q (w 0x13240b0857684ef 0xa0e2c985cc84fb 0x196435e821b0d0d 0x26c05181fa8513) (w 0xa661328888852f 0x5214fc27311d9 0x1ebc19442a386ee 0x22d2158c4d71bc6)) (q (w 0x336a15dc881021a 0xb0645e88090ad6 0x15f42cd80890e99 0x7fc00a40898c52) (w 0x1ca44368b6e83ff 0x29e05388fa8587 0x5840738ae710ad 0x98c3b3834100da))) (q (q (w 0xaa615480148593 0x299a16dc1a310d5 0x5216fc2bd057e 0xeb41ed428b8516) (w 0x65e0cb801485c3 0x48e081812302a9 0x3520aacec50029 0x1c4c27e8c9d005a)) (q (w 0x2c1206ac0f70db6 0x20ac2b38b5d0046 0x91471142e781ee 0x3f602c80fc85d7) (w 0xbb61c887950f61 0xbd66a184270d05 0x53c2b38bf3147d 0x8be1178014829f)))) (q (q (q (w 0x52174c2e90029 0x8c400a4225844a 0xbde34880148463 0x5217cc6930029) (w 0xacc00a43098d02 0xaae15580148567 0x5203cc0790029 0xabc00a40818102)) (q (w 0xab61568014855f 0x52147c28f0029 0xa4400a407b80f6 0xa4e14980148523) (w 0x5214ec29d0029 0xa3400a42a5854a 0x1d603a8014851b 0x5203bc0770029))) (q (q (w 0x14c00a430f955a 0xc465c0801480a7 0x52199cc050029 0xdc400a43439722) (w 0xd1e61c8014868b 0x521a6cdf30029 0x309400a434f971a 0xd9e756801486a3)) (q (w 0x52115c22b0029 0xcc00a4369972e 0xdc65ed80148067 0x521bbc8bb0029) (w 0x3b6400a43938bc6 0xe7e5ec8014872b 0x5208cc1190029 0x128400a41d983b2))))) (q (q (q (q (w 0x7f60fe80148743 0x521d7c6090029 0x3af400a43c58c6a 0xfa63a28014879f) (w 0x5214ac2950029 0x2bc00a43f9949a 0x103e4a98014815f 0x52209c8ff0029)) (q (w 0x18b400a44218c8e 0x10fe4c980148847 0x52221c6190029 0x17c00a44459806) (w 0xb96172801480bf 0x520d8c1b10029 0x6ac00a42dd85ba 0x112e3c380148357))) (q (q (w 0x52229ca750029 0x10b400a44638f0a 0x21e0438014885b 0x520f9c1f30029) (w 0x69400a419b8336 0x561198014834b 0xaa2119c65108a5 0x10da162c2cb058a)) (q (w 0x1c44342cb83a2 0x14b2229c8fb120e 0x3a427d44658b52 0x18fc22540e989b2) (w 0x17b4148867088cf 0x34e06987988523 0x2104428814710a9 0x8b6116828488db)))) (q (q (q (w 0x120e44f800712f9 0x1b42247c25f1c9d 0x7e4737449b972a 0xbec38144a18f62) (w 0x88c40344a98792 0x12c614582aa8957 0x19541af8e2102b1 0x130c3e944b785e6)) (q (w 0xb0c11b899c8977 0xd7c3b944998932 0x2ac26844bf85e6 0x103a261c6d5092a) (w 0x10fc18482f9054e 0xa9e0f1819703d2 0x19cc15780350555 0x22d436488b3178a))) (q (q (w 0xb0c381870d00b2 0x192c029835108fa 0xf242ab872702e6 0xdf40fb838703c6) (w 0xd6485828b0752 0xcec2a9862b0da1 0x54c29c8943009a 0x16445a8bc30a5a)) (q (w 0x1b9c24b8e5b0e06 0xddc17c82c30226 0xd1c0708b5306f2 0xd40ba831501ba) (w 0x78414583a906fa 0x78c1e481f71216 0x3860bc8035870e 0x138c299876d109d)))))) (q (q (q (q (q (w 0x65c45a857d1166 0x914081809d1706 0xeb453383370586 0xd2438184a90722) (w 0x3841c383c9006a 0x3861e78260806b 0xd440b888631236 0x382089c4e50e4e)) (q (w 0x30dc152885f0b42 0x86c089837d06f6 0x22b432280cf1d3e 0x185c45a8ad30a62) (w 0x22e442282fb022e 0x1b1c393854d04be 0xd540cb88b309ca 0x2204314830905f2))) (q (q (w 0x1da41618673006a 0x3861c381e307be 0xf64070835f0e05 0x3861c381e30792) (w 0x44e1ed86c50699 0x14c43180a906be 0xd440f18b011852 0xe1c17c83550e4e)) (q (w 0x78c08941178612 0x87405c81488227 0x2b642eb84a3027e 0x52631e823b019e) (w 0x2dac050852d0575 0x17c122813506ea 0x44c1ea81490daa 0x155c0fd80ab018e)))) (q (q (q (w 0x22a40f181a71402 0xd442a68673108a 0x185c1e487030e4e 0x97c45c81170952) (w 0x6f417388b309ca 0xd5401a888101c2 0x286184838705f2 0xb0c296870d13f9)) (q (w 0x65434e83750576 0x91409a86d516d6 0x44c02f812f07aa 0xd440f18099018e) (w 0xf2408b87030e4e 0xb9c45984e5001a 0xd444080e1037a 0xc241c382f906aa))) (q (q (w 0xd52006c0a1150a 0xc241c382f9186e 0x2ac0a4800c8227 0x28408981ad03f6) (w 0x153433988451152 0x12a430b83c90e06 0x139412f88b9022e 0x3840de82e71166)) (q (w 0xbe41aa80351102 0xd414b8309070e 0x14d4408400d81c2 0x15e404e88ad116a) (w 0x142473888b30932 0xdc01786ed0df2 0x1dfc14583cf06f2 0xd44408231001a))))) (q (q (q (q (w 0xd54393825f1172 0x1c0c070830905f2 0x361c383c9022e 0x34431885f06f5) (w 0xbe41aa872706a2 0x2b12006c3870612 0xcb4109800117fe 0xbe0ce8c2b0dfa)) (q (w 0x20dc05b82490d49 0x218404a877b08d2 0x160406882bf0426 0xbe37e802f1252) (w 0x10bc35180b90e95 0x16cc02d8cdb088e 0x1e443fb821303a2 0x4e4196813f0282))) (q (q (w 0x1b9426e84df01b2 0xc7c2fa85f90bf6 0x1bf401782ff01ca 0x1cb439888451152) (w 0x2861c386770cea 0x2de33d83a5105d 0x2e658980351179 0x270410d800d0555)) (q (w 0xea41458a59114a 0x6f409f810303c6 0x65c05c888101ee 0x1dfa070cb13117a) (w 0x2e444080e105ce 0x2c4c45e8197037a 0x2e407a88a28173 0xe243f083288173)))) (q (q (q (w 0x1c3a0888081c3 0x229c1c180b9114e 0xba410a41138172 0x3a5c11b88a2822f) (w 0x44c45e80071102 0x2a205cc0b9114e 0x5c443187ef00be 0x44e01a8e3080bf)) (q (w 0x4be19d828b0869 0x52617381bd0689 0x1b4073876710ad 0x78c0d240e782c2) (w 0x6562718a6882e3 0x38c20cbc25f0a1d 0x3bb20d2c8a3046e 0x78668783e50912))) (q (q (w 0xd1c3f780790565 0xa2c0b9816f0152 0x5be18a837906f6 0x126a0b9c1550349) (w 0x93430580bd0ed2 0xacc1e286551272 0x904155828b03c6 0x2f612f817303c6)) (q (w 0x69631484a104cd 0xe441d68b83117d 0x24026421582e6 0xbcc0b94009895e) (w 0x56474a83c2849b 0x93438083b306be 0xbbc137424d82e6 0x107400488b51ef6))))))))) (q (q (q (q (q (q (q (q (w 0x1d743bf869d01ae 0x22e405c88b30c96 0x260b98769017a 0xbbc264879b0401) (w 0x3dec07542018ed2 0x22d415d851b0402 0x89c004857d0b32 0x93445280b91166)) (q (w 0x5cc1d6817305e6 0x3ae1d681728013 0x80637f820b02e5 0x89e0b987231095) (w 0x11403c827b0565 0x168c1aa82e105f2 0x80411387550b3e 0x1bfc3b480eb1802))) (q (q (w 0xdea022c17305e6 0x82c3ae86ed0366 0x5cc3b48723075a 0x5ca075c009008a) (w 0x3943be406380c6 0xe8c0e887e5027e 0xa24054819108a2 0x220415d8b4d0c2e)) (q (w 0x92c12482f30eda 0xf24454884505f6 0x240b987690e7e 0x91420e8f7b0d66) (w 0x11445a85d70c46 0x3ac06b863f0d3a 0x18c45180bd1172 0x229438087088013)))) (q (q (q (w 0x188c12281730012 0x35c31f869d0bae 0x2605e88b901d6 0x22f43b787d715b5) (w 0x22f43b7873902e6 0x6840be404582e6 0x44c39888810582 0x2e445489290272)) (q (w 0x12a439480bd1172 0xb7c0c183251376 0x211438683910e96 0x22fc022821505b6) (w 0x2ac1d388a50012 0x1d4a031c1730f62 0x18c314852f03f2 0x22942be809d116a))) (q (q (w 0x22cc1d387b1042a 0x22fc02281730172 0x32445a40638012 0x22cc00488bf013a) (w 0x2b4c45a40eb8172 0x22fc05c88b3013a 0xd40b9417d8012 0xd622a88a3008a)) (q (w 0x86c1598ab30a11 0x28440480cf1382 0x14c44568645001a 0xd4440861702fa) (w 0xbec45a84e301d6 0x2e44598845013a 0x11405e88b90792 0x5cc0f18009117e))))) (q (q (q (q (w 0xd622a88a300c6 0x3415982690da1 0x7ec02880bb018e 0x3a24092876b04b2) (w 0x22441af81470666 0x18c01a88a50f26 0x2402284551146 0x3a1a004c17303c6)) (q (w 0xd6314800d8efe 0xb8a022c1f10011 0x31ea031c2ef04fa 0x3e0408c409d81f6) (w 0x19c09e40a180f6 0x2f613180e68173 0x8a412940c78a72 0x27c42738d2081cf))) (q (q (w 0xe416240eb8822 0x1ec209850b011a 0xdc40ff850507e6 0x7ac004413d9c62) (w 0x2f4274849282e7 0x19642a282630682 0xdf205ec53900da 0x12e406f417d8f62)) (q (w 0x64611883ce8307 0xaa20d9c96700f6 0x3e040f8c7ef0462 0x1ec0d9818706e6) (w 0x6ce29e8504830f 0xe0c43483ad04ad 0x21643798d8d1192 0xc541898187060e)))) (q (q (q (w 0x48c1d5846483ff 0x1bb40f4825706d6 0x11f418688ab0df2 0xc4c0c3885907e2) (w 0x20fc0498307062a 0x11f40ff849900b2 0xc34455847308fe 0x48e18a8313030e)) (q (w 0x24a0ffc2dd0689 0x11fc23e88c91626 0xf240ff420188e6 0x1be40d9884703d6) (w 0x48c100830710b2 0xa6c18a8313030e 0xc540c388590402 0x31ba091c3070626))) (q (q (w 0x7dc5d641878c0e 0x7de0788b2683d7 0x4ce0d480c90265 0x23b20ffc673002d) (w 0x1e0a100c0f101de 0x120c493420b8b26 0x36145800c842b 0x2562113c35f0bb9)) (q (w 0x1c3467e4229830e 0x93602c890e8493 0x1172031c62900c5 0xa9c089415d82ba) (w 0x15fa089c1370e52 0x63c00442538c52 0x6ce27281b284af 0x762828d270039)))))) (q (q (q (q (q (w 0x986179862903d5 0x173a0cdc19b0011 0x18a426781f90112 0xe1c0cd40898e1a) (w 0xb220cdc3c90e1a 0x1fbc1d042698a7e 0x9ee2cc849884df 0x16ec0a184b31791)) (q (w 0xd041c5857d0206 0x14c42718161047a 0x13dc37a8af88513 0x194c7ce8ae90022) (w 0x75c17784110992 0xa5e186867e83af 0x25f214dc62f0931 0x7c4be42a798de))) (q (q (w 0xa7a153c29f054e 0x7ca15dc2a70706 0x75215fc2e90476 0xe1c47641d58516) (w 0xb0e09d82ac8583 0x2ac054828b06ed 0x259c17e42c5864a 0x2047c082c5056a)) (q (w 0x11142dc8c530346 0x21341c883cb1cd2 0xaec00388850246 0x46c01588ee8347) (w 0xae4428009019a 0x126439181d51319 0xf3453f84b305ae 0x48c18d83250b7a)))) (q (q (q (w 0x63a162c07b0222 0x3e0416282b512ce 0x68c015885900f6 0x159c66883290f4e) (w 0xe0c4428371109a 0xe1400482bb000e 0x1c0508884831f 0x9ac47983850012)) (q (w 0x68e1c182bb0ace 0x1c3437e85830425 0xac47784990f42 0x242b3811b085a) (w 0x23ca015c885109a 0x4662b3890d0232 0x63c404867304dd 0x1ec0d18f810232))) (q (q (w 0x22141b8802b10b2 0x1c1c283830012 0x3d9c47b402b8576 0x8c415941198056) (w 0x26604c87ef00ea 0x1e424f81210565 0xac6c788f680f3 0x1c08c808b0932)) (q (w 0xd8424c408b8576 0x259c20941198e3a 0x2b3c21681d51192 0x4861b881230932) (w 0xee41dd8967073d 0xb3c126811d0e6a 0x55c05088c90236 0x241e483710242))))) (q (q (q (q (w 0xaec003889f0702 0x462015c02b0116 0xaec045802b1b1e 0x10c5b588508057) (w 0x111415040418082 0xc541194043852a 0xdcc1b780428117 0xdc404588c90af6)) (q (w 0x104c0c681a703e2 0x120c04588c900f6 0xe0400483710706 0x1ec14581f08087) (w 0x5a40b388c90152 0x48c18881fd06e2 0xe0400483830086 0x1c01582768087))) (q (q (w 0x8dc021408b8576 0x4b42cd85268087 0x165424c40a18e0e 0x23604680088233) (w 0x249a075ce4d01d5 0xaec48e411b830e 0x4860ab82ba823b 0x2952091c7070d95)) (q (w 0x98c3b3412d8472 0x5612f801482af 0xfa20c7c1471c41 0xba4057407580ea) (w 0x68e29581aa815f 0x52a0d3c2f304d9 0xc4c0d8414b8caa 0x6c6386874a8357)))) (q (q (q (w 0x312092c3a70249 0xfac15840c589ae 0x7c61f384c483ab 0x9aa0feca6b1c61) (w 0x51c25b42338ae2 0x9361ce8d468473 0x84a135c5d708b5 0x3de40c942138dfa)) (q (w 0x9b638b84988327 0x1262137c7230931 0x1bfc24c42958e02 0xac638f84988543) (w 0x1262162c7210931 0x1d8c24c42b7856e 0xb3e3b484988593 0x126216bc3bd0931))) (q (q (w 0x1aac24c40d781ae 0xb76359849885b7 0x126216fc3ad0931 0x167c24c42e18b4a) (w 0xbf61da849885cf 0x1262188c3b70931 0xefc24c431b8782 0xd1e29d84988653)) (q (w 0x12621a4c75d0931 0x1d6c24c43558eb2 0xdbe3b0849886c3 0x16b2028c73f00a1) (w 0x5a400443718e7e 0x5ae0b5800882d3 0x220c2c1850011 0x5b4004416782ce))))))) (q (q (q (q (q (q (w 0x206040800882db 0x220f4c1e90011 0x7b400441e783ce 0x1ee03d800883db) (w 0x2203bc0770011 0x76c00441dd83ba 0x7be0f7800883b7 0x220efc1df0011)) (q (w 0x63400441898312 0x260c58008831b 0x20a0bac17702e9 0x5dc0fd408382ee) (w 0x62e52781c082ef 0x70634e827501ad 0x20020fdc2dd06a9 0x7bc2e742758612))) (q (q (w 0xdde0ef80a886eb 0x109c1a08ea7123d 0x86637782188683 0xe06112823110d1) (w 0x21a21c5c16d0311 0x5a4434439f851e 0xe8e0b3837c8743 0xa3c0d5816d06fd)) (q (w 0xea603b8008874b 0x86614782190749 0x1d244778397013d 0x23dc38688050362) (w 0xdc42df8c36813f 0x27c34e86d10d9e 0x1341f788630baa 0x106c305807d11ce)))) (q (q (q (w 0x97c00a82e9075e 0x139439383c9078a 0x9041ca8ba918a6 0x1f67b38241032e) (w 0x27e1af82f30d4d 0xf8a0cbc1611305 0x239a1d5c36b03d2 0x4406d43ad81ea)) (q (w 0xadc37782c50562 0x6961b281a48767 0xed611d825d04fd 0x196426486291429) (w 0xc4417e80a8876f 0x144116806705fb 0x1dfc151406785a6 0x1c5ad8926877b))) (q (q (w 0x3c474843bf8532 0xf0644f899512b2 0xf0e13d82a10211 0xaea1eac4d51d39) (w 0xf9613282bb800e 0x6221f3cb3d130d 0x2acc12b43e982d2 0xc2e18583f8881f)) (q (w 0x292209c04311e5 0x17ac5b040a585ee 0xec12e867f06f6 0xe441cb88df061a) (w 0xe5c14b88de8077 0x103c28542978722 0x10b63708e34881f 0x29421ac04311ed))))) (q (q (q (q (w 0x7b41ec443f82aa 0xbc408181590d9a 0xc341138ab51c3e 0x51c44f835f074e) (w 0x16421541598e0e 0x96c48785d70c4a 0x9144ac893702ca 0xec4533890e82cb)) (q (w 0x5940ee83d90722 0x256432c827f048a 0x29420b2c1e30436 0xd44464831502d2) (w 0xbc603b807b0f62 0x40c5b582450ed9 0x1644c3853902b6 0x243c1b5806d0422))) (q (q (w 0x32c70f415b828e 0x242a065c30d04b2 0x5a41bd4211847e 0x227c64c86cc847f) (w 0xde21d8c14706be 0x1ec12b44458516 0x35c167835488a3 0x116e02188ee88ab)) (q (w 0xb24637445d923e 0x1196394843e8593 0x11a618a831310b1 0xba415483730319) (w 0x3e7c1b9c07b0462 0xc1c232804308d2 0xbf41d98454860f 0x1e2a1d9c2b701ae)))) (q (q (q (w 0x296c41b8439009a 0x1d2473c8861012a 0x138c50585270afa 0x1bf40e140958dfa) (w 0x21453180c08387 0x1a5c09c44558a1a 0x16245fa83250cee 0x298c0c343258b16)) (q (w 0xba412f8f2a88ff 0x142a241c655078a 0xfdc1fe88ed0a7a 0x23cc2eb83251516) (w 0x1a7434f86a30906 0x10a475581b10e9a 0x238c22a88e70c86 0x115623f88f7109a))) (q (q (w 0x4262978b690211 0x1140bf8045038d 0xe4411c88de82ff 0x10740d8810d11e6) (w 0x23dc32184291a76 0x2a211cc8e7030e 0x59c1bd447f80ee 0xa4c03d82ae8907)) (q (w 0x5b40b48f11106a 0x9bc19484448913 0x9bc18d8482888b 0x8bc18383268907) (w 0x125e05088188927 0x1eda24cc1ed0151 0x2c0ee81ed0f5a 0xce608683388017)))))) (q (q (q (q (q (w 0x40224dc07b1069 0x95a001c003000a 0x16040e141018102 0x248a250c70d0aba) (w 0x26f2249c49301ea 0x32f439e44a38f5a 0x1ec4152837c8953 0xa960b683a90012)) (q (w 0x12a2189c3130749 0x119449143a58ede 0x1dc12b43a5874a 0x12a63d88e8688cb) (w 0x103a257c04508ca 0x124c209440f8a7a 0x95c0b4849a8827 0x11943d8449b8312))) (q (q (w 0x12de0f18bfc88cb 0x59c1be829d0011 0x59e0f483d90f5a 0x126c3d6828f0745) (w 0x248c232892307be 0x6441a18834853b 0xa2c1be8169030a 0x2a43d687b10747)) (q (w 0x248c14e81ed03ba 0x122403b817c853b 0xa4c18481ab055e 0xe2c0f18f110e4a) (w 0x2a20bec9230202 0xf5c0f681dd0746 0xa74491817d07a6 0xa7616b833282fb)))) (q (q (q (w 0xbf20bec41302f9 0x5f205cc3910172 0x23cc1d28995070e 0x19cc0d3417d8926) (w 0x65c24a83b28717 0x7ea0cbc2cf02c2 0x3820fdc26f0652 0x1ccc48684030e22)) (q (w 0x11fc12b40e19ac2 0x2a21d1c483088a 0x5a442c43a58906 0xc4a1d9c26f0626) (w 0x1ef411043d784de 0xa42ed84bd071e 0x3a4430285fd19c6 0x103a1c7c3fd0c8a))) (q (q (w 0x100e0b9829b065e 0x9d440082f9189d 0x1724054811905ba 0x132417781df03de) (w 0x95a0efc29b065e 0x120c054807703de 0x227a209c44503df 0xbe4049427784ee)) (q (w 0x122617c849e88ff 0xff45948181166d 0xc6439786e48303 0x1ca40b981fc8633) (w 0xdd41bb85ce8927 0xbe416e8c4f0232 0x132408b86d50612 0x15e41bac9170cb2))))) (q (q (q (q (w 0x47447084931112 0x15c41c743779472 0xff43228cf91916 0x80c19a84528927) (w 0x258c3718ddd0722 0x13e41378361011e 0x9ec6458e9b07fe 0x1cc459b891f0542)) (q (w 0x244c42a84930cee 0x8bc3cf8889062e 0xdd408e83fd0c8a 0x23e0be8a3906ee) (w 0x23a13dc0d70841 0xc5e1c3808f8536 0x534196820300d1 0x19dc37180f909ea))) (q (q (w 0x13fc04b80e90cea 0x4dc053849309f2 0xff459b891310aa 0x13fa034c6450aea) (w 0xff4034888901e2 0x14d448f40698aea 0x3c408c8b3d0b92 0xc2417c8889189e)) (q (w 0x245c264811703b2 0x23c2ba817d00d2 0xa6c18b88e1023a 0xe9204bc403011f) (w 0x1ec4ed8075079e 0x1c4425280cd10d2 0x87410f83f707f6 0x3584399890d0436)))) (q (q (q (w 0xc4c489885514e2 0x8fc43440e984de 0x3e6189823110b6 0x9bc029830d03dd) (w 0xd244f28a6c822f 0xce40868391048a 0x23ea0a6c2fb169a 0x10cc0e0814d022e)) (q (w 0x77c48b80c9123e 0x5f404b88890536 0x23841c3808f11c2 0x4641b0408f82aa) (w 0x23e047811a812f 0x2a208bc173081d 0x10d20efc483088a 0x26442c41ef9d2e))) (q (q (w 0xe141838412847f 0xfe447b4317811e 0xc5c183804306eb 0xf7a047c187011e) (w 0xc540ba4317808a 0x9bc006837906fa 0x36ac14f4175868e 0xb7c047429f920e)) (q (w 0x1bb404b817486ef 0x34743837903ca 0x23ba04bc26f068e 0xd1c18b41758382) (w 0x23c1bb809705e6 0x25e0f381de811f 0xdea0e0c16d18a5 0x130401241e582da)))))))) (q (q (q (q (q (q (w 0x18142ff856b0bb2 0xe8a18bc80914e2 0xa841aa4347812e 0x79616b81e486ab) (w 0xdde39b8d2f197d 0xca43768c4506dd 0x249c2b3826f012e 0x76c0f380a9037a)) (q (w 0x79c0ed80a905ba 0x249c51c88e1068a 0x3a5c49388e1070e 0xd1c1b9885a812f) (w 0x2f605e891e86f3 0x222404b83790239 0x3a5c49388e1070e 0x372c19340979112))) (q (q (w 0xacc193c07b0d36 0x244c07086730747 0x524470822f0ace 0x36a070c11d1472) (w 0x35c48b8341153e 0x18fc32288fb056e 0x8bc070863d08ce 0x47451c814911c2)) (q (w 0x724078844881b7 0x23c0be811d01b6 0xcd417580a881b7 0xdbc1c8831b0652) (w 0x1b4425985b50afa 0x9bc15b823b01ae 0x1ec09d895e81c3 0xbae15982ab00ee)))) (q (q (q (w 0x5a40ef879706f5 0xbac1188869062a 0xdb417d861701c2 0x4dc470891311f6) (w 0x11ca18dc3d704de 0x77c62781690132 0xa7418681e506f6 0x3a4339831b05ae)) (q (w 0x23841c383d704de 0x30c24440e98872 0xfdc0548c4f00ee 0xdbc2fe82e105ce) (w 0x3afc1c8891f08d6 0x91412d8a670672 0xbec42a828704fe 0x30e06b823b056e))) (q (q (w 0x30a12dc0cf1d3d 0x247a061c26f0846 0x15642be82e70166 0xc2404984e502da) (w 0x86c06182eb05f2 0xe1c137885504b6 0x23ec17d86170872 0x15742b5836d026e)) (q (w 0x238409b80e90e62 0xbe426380788167 0xc340f281df189e 0x3a439880b3053a) (w 0x1e6470838704de 0x1ac0328e5503bd 0x794049406b87ae 0xdb4242833f053a))))) (q (q (q (q (w 0x86c4e381f10502 0x20246b08a71005a 0x1ac32c826f1472 0x1112059c90d122e) (w 0x8c409a8869062a 0xbec143828501c2 0x30e47088fb06da 0x313c4bd80771a39)) (q (w 0xa7418681e503be 0x13bc05986730186 0x19641eb826f1472 0x96a059c91700d6) (w 0xdb417d89c70c2e 0x4dc470885511f6 0x1dc17c8d1c8187 0x7940ef8c4f12f6))) (q (q (w 0x386137829d061a 0x157407087310185 0x245c32c806b0166 0xe1c09b8a3900f2) (w 0x281407c407991c2 0x23ec1b68287050a 0x1ac13788e101c2 0x1e431e8645122e)) (q (w 0x4dc49388e1070e 0x36c0aa8a39012e 0x23c0be8927012e 0x4742b3880e80d7) (w 0xd1c1b9846880f3 0x9941c28e970086 0x7bc44f409780d6 0x63204bc06b012e)))) (q (q (q (w 0x8ec1a680b38766 0xd3c05940c380ee 0x111403b80c3026a 0xcac1b683d703be) (w 0x10c183813707f2 0xecc20c80748167 0x79414e837b18a6 0x10c13781df05ae)) (q (w 0xfe405988df060e 0x4741838043070a 0xdd40358097000e 0x1e0358043060e) (w 0x97423883810d51 0x76c054406b86c6 0x87c511407583ce 0x32446374097880a))) (q (q (w 0x33e42b2838e8167 0x1a061c3fd018a 0x2f448b40078592 0x36e02188de817b) (w 0x17f410d83f71d05 0x8b2070c5d715b2 0x2c42db40e993ba 0x1e3440f805b0b22)) (q (w 0xc4425182fc80b7 0xf6c54883dc81f3 0x6b424c40f981f2 0xb7c0fd83df06c2) (w 0xbf20edc2cf04de 0x7961ed83e303da 0x79e6cc87ad0421 0x35c0cbc2f3032d)))))) (q (q (q (q (q (w 0x35c0cb895883df 0x65e0ee849881af 0x1b40b081e702bd 0x4340ca898682bf) (w 0x9b449641e78206 0x78c1d541fb800e 0xa340ee80a88423 0x20417e8cc31d0e)) (q (w 0xda415982ab00ee 0xe443ca82fc845b 0xb741aa898684db 0x7b409f80a9021a) (w 0x9b474381bd03ba 0x86c10f822d058a 0x227c07b89451632 0x23dc48782fb12fa))) (q (q (w 0x35c0ff827a850f 0x78c0f2835f050e 0x35e47b889f12fa 0x35a0ffcc2b155d) (w 0x5f40fd82cf0422 0x86c4b840d7800e 0x28cc1fe8b5112b2 0x78c1b5856901f6)) (q (w 0x27402d421191ee 0x8740cf8145037e 0x3ec5198b1907fa 0xbec0e283d50392) (w 0x16e4a288790ad2 0x27648782950761 0x23c003817d00b6 0x23dc4be8211113e)))) (q (q (q (w 0x23c0be80d703f6 0x4c6d5405b800e 0x5e405c890e8027 0x23dc0f4814706d6) (w 0x17f205cc00703f6 0x7d43398369135a 0xda473640d78792 0x5344c382e7045a)) (q (w 0xd2406b8959009a 0x7b40ee80a905ba 0x251430b826d1d0e 0x7941af890f05f6) (w 0x78c2eb863f113e 0x78c0ed40d791ee 0x2e40be80d7056e 0x16e003805b03f6))) (q (q (w 0x16e02d82cf000d 0x2e644f836b01f1 0x2e206bc16111e9 0x2e600381fb059e) (w 0xaca04ec9c10139 0xb9c0bb83690176 0x261c1508361035a 0xf7c1af890f1c6e)) (q (w 0x3bc09b81e307b6 0x86c13782df059e 0x23c05c80ef013a 0x7ec02d88f7000e) (w 0xb3c16f82e480b7 0x16e02d809d800e 0x3a1c37681ed03bd 0x78c16f82cf03b6))))) (q (q (q (q (w 0xe1c44240b9800e 0x2e4003836b0177 0xb3c4a140f980b6 0x2e407c80bb000e) (w 0x78c0f240f980b6 0x6141be40fb859e 0x16c1c380b8829b 0x4141908798833f)) (q (w 0x51409f8057021a 0x4d402f8a84835b 0x15f41af8c5306c2 0xf6c17c830905ba) (w 0xd4423186d51aa6 0x16f4259826f05be 0x15bc0cf865903de 0x3e405c81c900b6))) (q (q (w 0x1c16781e3011e 0xd24150817480bf 0x15f413782df06c2 0x5f402f88e71aa6) (w 0x23c05c819f01f2 0x27400382cf00b6 0x16e1ce8128800f 0x5f416c815b12b1)) (q (w 0x3a2202fc879000e 0xd7c1d380cb032e 0x35c01c8632811f 0x5f431f80ff018e) (w 0x93c4ec803c8073 0x65a01ecebf020a 0x36409f409d8196 0x1ecc0b18c5a8173)))) (q (w 0x2ac2065c331094a 0xcba06bc0f10392 0x11ba06cc629008a 0x10dc5c140f983d2) (w 0x28ac29c815e8253 0x2b7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2211045117289995720523604235010054),(1,10182981059646022975509),(3,1867902),(4,87971266134044),(5,1153027619828457500),(6,1153027620231012448),(8,128657491853511),(9,633883637574105607098010607641),(10,2023653),(11,3984951630217771130905),(12,572010485164466207),(13,128657491853475),(14,14497259701),(15,17249050677),(16,7896026217644439642164),(18,97926090784102505085403161),(19,4686022487205159837716),(21,116560312934465),(23,778599035955807758868416209728753886853790152119092822020),(25,8560262144830544855173),(26,106115624190048),(28,564565644798191648824246476852),(29,5071191721126781282512548403863604),(30,16949624520745101754493477851335122950),(31,57179973951495),(32,12214247431),(33,532533),(34,106113677393948),(35,6715425560588702113844),(36,828762948562387046),(37,860235361274970137),(38,13423403111),(40,1076488965479981159),(41,16778715311),(44,69825498636343),(45,314458532967777120910179377156),(46,125908377215139),(47,5111731779114451138832159939665956),(49,959377234501353568),(51,39715433032384132140578291549404864615),(52,58033051482430924281872413),(53,74356354362209069521748032),(55,900803498022609028),(56,999917878961954963),(57,954878033189175392),(58,95668317397020),(59,9731940380),(60,4300346260566505702539337459867745),(61,9463439388),(62,70126147105799936307372084),(63,110511657197708),(64,13758472220),(65,918813498284212253),(66,14362927207),(67,110513267966105),(68,7932969226146306564192),(69,1139527266038120513),(70,95668316930076),(71,106115154247708),(72,3837386676579804274711),(73,128657491853504),(74,184098786894825905887245978158636562641852873633710086),(75,463926292661051397),(76,15838879877),(78,58337681387916814865072156),(79,106115624263782),(80,7969961829223414095968),(82,253),(83,864775246866546742),(84,11678236816),(86,1324092928687398946),(87,17181745360),(89,16979574848),(90,3837251568588969656337),(91,4575283480919508877378),(92,373816362935681043),(93,810731504199245848),(94,7084238831128320475200),(95,1153040265621274720),(96,110514207400032),(97,267426484283631318524081225734),(98,53332421550148),(99,968384431071985766),(100,14430150752),(101,1182062011298803646117557730067826436697276420),(103,170159130148033020083452654309792408453124),(104,69826371133531),(105,14757800630218742456341),(106,1416264753986758792032865923985313460941692934),(107,53332018438169),(108,959377234501304348),(109,100067638255670),(111,11602029736067659326807038243826720089420366741510),(112,7859128186313431113829),(113,1328620170230988866),(115,8560320671284668424328),(116,70124745022647047988248679),(117,125908377215129),(121,9076870068534930358374),(122,1581237),(124,7859218305040591822876),(125,106115221143580),(126,2576106205723492392370349476618246),(127,1026930678283706420),(128,13758627868),(132,8191322759758203093088),(135,454914145604149284),(136,436899745752399889),(137,869278849111334965),(138,55314001523069623900758089),(139,8412674674293616672796),(140,122610244370528),(141,105561438552128),(142,14228652116),(144,125358553686081),(145,968378385838825619),(146,869295895434543256),(147,549493036313665555),(148,118479416358230015506251782),(150,129757741654149),(151,104465417232486),(152,74356870965626973914816608),(153,7859132719053338239072),(154,819750800901554279),(156,123315045836205289259089986),(157,100067035111527),(158,9298131907780000088117),(163,12953510041),(164,53197348185958008469495833),(165,125906363637913),(166,855777398494437404),(167,455616642962511951453515063364),(170,181),(171,968384431072108646),(172,9298127393184652689461),(173,64987179264682796947865652),(174,70125556787483128968052839),(176,15638012006),(178,29780906017240723899956519055201512040224484794396),(179,869299194036428828),(180,10403078172),(181,120406926319644),(182,14698111004),(183,1126029661966729363),(184,125907571843225),(185,88520954478620),(187,5940563244048148340765),(188,106115624075417),(190,1867876),(191,9445602230294750691356),(192,454911396825079837),(193,11602029736067659326807039755094706603395811319814),(194,88521089064988),(195,2072672),(196,10738679836),(197,17946687566265440769844575520957063214),(198,10335911964),(199,1044945077666242735),(200,11745198213),(201,17614360265098335764491118244803059728),(202,968391031363125350),(203,106114550341660),(204,869282697536577632),(205,7121015238330549968949),(206,1783483732595408962),(208,119989208389033215431745559),(209,129755191214241),(210,12953493600),(211,129755862540384),(213,16779002019),(214,122515610669114341436731923644941487734790),(215,7010555477762724118630),(216,69827377872958),(217,120410818682976),(218,118761551470745),(219,16980123831),(220,572010482681241625),(221,968384433957421152),(223,247715023881969684),(224,8633995059786502537244),(225,21103969149529793234168190492096348166),(226,454910295165779973),(227,106115624075360),(230,139105000063029),(234,32039670540120756280557591),(235,125908377215072),(236,13490364569),(238,106113677910044),(240,17614380552461513367910398302825758748),(241,1581233),(243,623986162515875757616529612823),(244,106113677860892),(245,1153027619291340896),(246,106113677795356),(248,32039855012065095822385156),(249,1044936280432124037),(250,1153052362329890880),(251,3726656680789190877209),(252,106113677795424),(254,1135012669951574069),(255,307029079380219909810864308228),(256,954862078995406869),(259,810731501515186228),(261,9445719372269144842336),(262,140754468774089),(263,127558718357668),(265,118479416344720868509450246),(266,1135023667216056444),(267,2150158270166174264548588851150878),(268,801732004144242716),(273,16577388646),(274,1351843),(275,968380035039117456),(276,109959485063240),(277,129207985635491),(279,1482917),(280,1351813),(281,68726255427661),(282,5192886188118604533581723072258145),(283,2072629),(284,33234614845373203191244281526606004249),(285,1908838),(286,999917329072070758),(287,8707673939794075983924),(288,1876133),(289,127558718603445),(291,810732049928732724),(292,572025879535558743),(294,69822679752751),(296,824250548412547173),(297,968384433756094560),(299,10738565148),(301,170159130148033020083452654315839990841348),(302,12282290278),(303,1941733),(304,12953264224),(305,16577650790),(306,10201079832),(307,106115624271968),(308,968391031363149926),(309,486445941273698309),(312,37480611523162883175743516),(313,14228562004),(314,1153052362262839454),(315,83571205996568),(318,905329638778912864),(321,9445719372819370082400),(324,64987622022541325113753625),(325,1433771),(327,1400995),(328,1126030764565946531),(329,1925291),(331,54407196477893657858924596),(332,12886147096),(333,17248010336),(335,7822239190219424776217),(336,16577650814),(337,106115221422176),(338,1067473521163370524),(339,14228095060),(340,96768433094796),(341,129754184630436),(342,1062946280492531852),(343,129754184630412),(344,16846250110),(345,129754184581260),(349,14227611673),(351,101165338501222),(352,954862085438341149),(353,71333338764831306229579879),(354,16846119038),(355,116561655931021),(356,2072702),(357,970583377773463007312172228614),(359,17248559230),(364,30528955996465790372315142),(365,16040943742),(366,16040452222),(369,1153040265352839264),(370,140750441922741),(371,122610245099646),(372,177),(374,477902585172369931653653667844),(375,119311307448416),(376,9298285019168792084508),(378,70122383470058209267867673),(379,2072813),(380,1941709),(387,1466433),(388,1941739),(389,1482899),(391,15369437320),(393,16778551324),(395,170159130148033020083231378971841809088537),(396,4612127422323664265253),(400,1805968741356404742),(401,968391031362732128),(402,11602063208964359515170906937417545549282594127878),(403,7084364966006438232092),(406,1769972933713297474),(408,1806001730732261442),(409,15772139703),(412,391843407506751513),(413,16040452198),(417,11812495500),(418,6493974558611322961973),(419,97866803560476),(421,1825629815405912092242252031639556),(430,1153043564894691424),(435,6494019602855209246818),(436,15906586748),(440,1157563655585259617),(443,1153060609606549568),(444,117108257046556),(446,12752076954),(453,110513871495264),(457,1876070),(458,1044961021927202980),(463,864785146498285632),(464,7084279392665111887900),(465,71333707722235726359167004),(468,87971266175004),(470,109964115378228),(471,15369674953),(472,623996135859005397603329679389),(474,828762948562616422),(475,130855374168160),(478,106115221536864),(479,76169410870062912071499861),(480,623990695950931937216267198493),(481,968391031161602144),(482,1876164),(483,116558433640501),(487,11745394828),(488,554003234286264358),(490,414379000178581529),(498,14228324417),(499,9298122851645766934548),(500,10738622492),(503,108312768168068),(504,109412279795844),(505,117112149655684),(506,124805442584708),(508,1482930),(515,11953868503918762827780),(516,2028481146727829771642927361236998),(522,454916894383251476),(526,60480052568134),(527,954875284611965060),(528,140753462198374),(529,1925222),(530,125358554259597),(533,179226167279687),(534,3837377671029682757637),(535,179227241136199),(536,262470491963644309505084358662),(537,14362935495),(539,14462819345579271913478),(541,16980123801),(543,1015873),(544,9224480051020600803506),(545,1335398),(549,12282404966),(552,10738507804),(553,954868686333870134),(554,445704660241359649037070352436),(555,262473817026188621641226010630),(557,117659824472129),(558,117660630548566),(559,544517586435401577992574348369483201396754),(561,140753327751369),(562,106115691184156),(563,100617461506149),(565,30529029805961730265759748),(566,35187996164103),(572,220701672521990150),(573,38387896264766051968630826),(574,120407396073604),(575,130307833151680),(583,1044961022128595140),(587,534855084482626400175137259616),(590,2576128490155725788161253572739078),(592,2576175536713696786917350842056710),(594,262470491963644302907209203716),(595,32039854998554296940249104),(596,140750441676944),(597,15772082278),(598,896273507364388902),(599,140750441152540),(600,129754184671396),(603,106115624263840),(605,9445777926760680521824),(607,869295340241756180),(609,77380034150460429452451857),(612,14027399264),(613,128105185050676),(615,14026940512),(616,941364485729419361),(630,119989614136321549866778630),(640,105565264224320),(648,4501446958981254103063),(655,1108014716520022118),(661,12819243169),(663,119311441764448),(666,119311441666144),(670,119311307055200),(676,977398780306587745),(677,977397680794959969),(687,572010485097168925),(700,4612140928723895885849),(713,122610245099616),(725,900826038614851656),(736,122609573568608),(737,141302210764896),(739,141301808111712),(740,1153043564894748768),(741,999917878492004448),(745,1153040265822601312),(779,454892702778204165),(788,17248559200),(795,138002938036308),(806,8560118013149995991142),(818,16980115520),(831,855784546460942438),(833,574464024742419781414476505113),(834,824255499100815462),(835,8560194570494498078865),(856,124258102992998),(860,89070240825409),(864,117108861190276),(865,562997787881611289),(868,14430150809),(870,436878302859436054),(879,108862792130662),(894,572024229395660831),(897,100059853537308),(949,101167351996575),(950,110513871962265),(953,6789226074620792348692),(957,14499438098204019703812),(958,14647012050793696116740),(960,14794586003383372529668),(968,3350793),(969,12953509984),(974,15052948535398095282194),(982,12953460894),(984,12953575568),(991,3252517),(992,3285285),(994,3350821),(995,12148162693),(1002,463924643527991334),(1004,3219773),(1008,3350845),(1011,1126006021661474960),(1015,1450142),(1016,3252549),(1017,3285317),(1018,3187015),(1020,3252551),(1025,486445941139071012),(1026,495452590436966473),(1028,68726725288027),(1032,972888033585070176),(1036,905324142563459230),(1043,16846094549),(1049,855780697969082470),(1057,106115691372688),(1059,954852191243370580),(1063,8191327264458147430550),(1067,70125667436400930001584260),(1068,810737003167514676),(1076,864780198695960640),(1083,1126006021392851088),(1094,729666712316706840),(1096,12953509990),(1124,1134996176338190460),(1154,120895681248669875870777348),(1157,106114550341785),(1158,68726658211932),(1172,69825498669118),(1175,140754468470848),(1178,168796006615221842187011064880922290601988),(1182,463922444504809545),(1187,1053962173800874068),(1194,1044931881714614281),(1201,19949194651676926294409220),(1205,12064467880474358890500),(1212,1044931881579372553),(1213,1053962173867958469),(1239,106115086336028),(1241,7010587004609114587238),(1243,8560230599291517042833),(1245,34088551882774),(1248,30240126828564),(1251,1044936277747040293),(1252,9445795941157780619409),(1255,3579060193707361017881),(1256,540388671385284996306840201641253796888580),(1260,436889297707253777),(1264,563003286043754525),(1265,128106527227976),(1267,3837359656632313913361),(1270,75318694191126),(1278,122604070322286),(1279,572010485164728352),(1280,100065961246871),(1281,499958389288804420),(1292,572024230066839646),(1297,56631627382820),(1299,76168968148188647481917488),(1308,1450048),(1309,9076770979995400216723),(1313,47834460618772),(1314,574473094970082794893888233608),(1315,14698610901),(1319,59380608049219),(1320,1126006021661343888),(1329,572024229395619902),(1330,3726625153942532038681),(1331,34088551882790),(1334,130855172620390),(1337,1062977069368344687),(1340,8560320698775009566884),(1349,468414498119122961),(1354,46733808017427),(1357,572025879535296567),(1362,125909316288644),(1365,137450900111423),(1369,125357748953229),(1370,1107991623554752662),(1371,1044936280432205960),(1375,35738288791561),(1377,15235481813),(1388,59380540940324),(1411,138548666179608),(1412,490945691066671136),(1414,83015275585556),(1416,752158319288533062),(1417,2072769),(1420,382835108740366361),(1427,454914145604149268),(1430,3726679198787327729689),(1431,3726679198787327926301),(1433,3579096243393221804052),(1435,50583374045252),(1438,50583374045204),(1445,463926292795432998),(1446,391847256133091353),(1453,69827377856604),(1454,382835107532316680),(1457,1482916),(1459,14430150857),(1462,968374536876777616),(1473,69827377741886),(1488,67626139820100),(1492,129208187396260),(1493,15772459172),(1499,131406605836410),(1506,563017030879158357),(1507,16845996156),(1523,65288783381669157729132594),(1557,14647012061241271173124),(1565,1135012671427887157),(1576,4575283480919508918338),(1578,140754468372532),(1581,382836206641291283),(1582,2576128492272046993798200480104454),(1584,3837377677628094578708),(1587,2576128492272047016320048250077190),(1596,1677885447),(1597,53332421550100),(1599,138546988474418),(1611,105784551419031454325391380),(1620,12953510069),(1622,2147688455),(1623,144295842370688724872495736458395047297030),(1632,122604070322238),(1640,6174711875),(1646,57181517660167),(1649,486447590608248900),(1663,572024229194113079),(1665,1031443076219478197),(1672,38387305919409498479984711),(1686,307029079380134328772889460740),(1694,38387232159456451948437542),(1697,391851654649405465),(1701,887268507200036962),(1705,563003286043729945),(1707,91813382119446),(1708,563003285574426644),(1715,1031449121452834983),(1727,9076798001594171465926),(1742,207996898847158477818741964804),(1745,3984965149813551693844),(1753,138551350435869),(1754,954846687443263509),(1758,328791912003870725),(1764,74356059178275094559613072),(1774,1499317),(1779,1031434827935907973),(1780,572024229798092847),(1786,1044936280432230533),(1787,563003285104205849),(1792,69827377872990),(1802,8412674679794598215812),(1811,8560194579841554874513),(1818,3837377684774920298501),(1841,105563384447028),(1852,69827176415279),(1856,106115086336052),(1859,140750441922720),(1867,1482905),(1876,743153319124181090),(1884,9224335911640584355991),(1887,30239120105491),(1891,8191327264458348740791),(1897,83015275585544),(1903,1053968221517553861),(1906,1053962173935091798),(1930,1053962173263577112),(1939,1031443076219551877),(1943,8781713156152967176329),(1946,79792941346134117385961476),(1996,3837386685926861209608),(1999,138550545227805),(2009,55617339782617703767531593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480437 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e20afc8031631 0xb3402840f986d6 0x2a4145837c82c7 0x67e713822682eb) (w 0x109c1228a450501 0x7d434e841d0c46 0x7c03686590a72 0x249c48b891f05ee)) (q (w 0x18fc2eb80070242 0x7c02f41db82fa 0x196407489c707b6 0xcac51c85ab00da) (w 0x48451c81db06d6 0x256202fc00700b2 0x2c4c15f8987018e 0x48402f80bd06d6))) (q (q (w 0x227a02fc00700b2 0x49c27640bd846e 0x32c06a87db0bb2 0x105463d821d071a) (w 0x3dc07e81b91382 0x48402f83c7017a 0x1c0e2832b0082 0x1cf202fc2fb02fa)) (q (w 0x1ec2063c927003e 0x7a41ec82b300ee 0x86c59780c706d6 0x5f4195804105b2) (w 0x191452780c28197 0xf1c69640c382fa 0x87406186730196 0xff459782d9152a)))) (q (q (q (w 0xbec02081c500be 0x48451c817d0656 0xf443a4405f800e 0xa1434e863f048a) (w 0xd8c2c181f50d0a 0xbdc00f806d0cb2 0x249c48b88fb014e 0x243a065c00702fa)) (q (w 0x32e06581471626 0x9c206ac237124d 0x25aa07ec0070e26 0x1b9410e816509b2) (w 0x7c07e81ff063e 0x25c00585d70c7e 0x31e41e3841518f6 0x35c381835f097e))) (q (q (w 0x32c06a80bd01ee 0x1c0908a3902fa 0x51c381409780be 0x11b40618673018e) (w 0x2f60be8b2f026e 0x1c1c34f89fd0a45 0x134c4c3804d0002 0x1dcc630841501fa)) (q (w 0x30c07b8a651486 0x2c00f8879113e 0xf1c06a870306be 0x31454a80bd0a96) (w 0x10e432283fd165e 0x48451c805f012e 0xc9a000c00702fa 0xbdc11782b301ae))))) (q (q (q (q (w 0x28e449388e10532 0x25e07a88f680bf 0x25a02fc05f1626 0x402f8e630876) (w 0x615380070242 0x16f433984b308c5 0x17e2b3800716b6 0x6f4003872906e2)) (q (w 0x30e2588074817b 0x2f141c3821b0ce6 0xd1405e8917021e 0x159c003870d02fa) (w 0x1a740d840bd9cc6 0x128419681f5086e 0x8cc339867503a2 0x1c0be8b5b00be))) (q (q (w 0x19ac028405f8ace 0x28c33981f50556 0xd6c233881900f2 0x245c02f88fb0896) (w 0xdc442a891302fa 0x28e405e82990e52 0x17e11780070242 0x1e609c87e10711)) (q (w 0x17c1fe8069018a 0x2f414c814911c2 0x5f409089131472 0x42b380070e1a) (w 0x175c2568a4480bf 0x23bc0ab85390072 0x2adc122805910b2 0x1db404388df03e6)))) (q (q (q (w 0x5f40ec865900da 0x51c1b581e3000e 0x28e08983ac8073 0x3cd419e8d3d085d) (w 0x1e443fb82130406 0x75409c832d12c6 0x31409380290dc6 0x1bf459b8b2709f2)) (q (w 0x19dc42688e311be 0x2f140a785f50cea 0x28c32283fd021e 0xdac0a381130072) (w 0x1c386817d026e 0xe602f80010ace 0x2212051c19b000d 0x128403c40bd81ea))) (q (q (w 0x19d4119870d109a 0x159c668800716b6 0x2f406b80f502fa 0x402f80390146) (w 0xe2203cc0070242 0x3d43f08885165a 0xff466880c50272 0x48401c80a300f2)) (q (w 0x159c003870d02fa 0x59a01cc05f0002 0xdac1c381e908ca 0x3d4476405f823a) (w 0x474000805f00f3 0x1d1c19b405f8072 0x67468881a1083a 0x243433b84a10386)))))) (q (q (q (q (q (w 0x5f42eb86e516b6 0x28e17d80070e1a 0x1a7c0828b331c01 0x17f410e81f11b3a) (w 0x15ac3988ad9019e 0x175c31f80a30aba 0x1c0be82fb0c2e 0x20c13c82a88147)) (q (w 0x214019801308c2 0x164c16882cd130e 0x174c2e4805103f2 0xda417c830900c6) (w 0xbbc32c81a7076e 0x78c00384c901b2 0x243c07a88f70c52 0x146a009c1870f26))) (q (q (w 0x10a44028b4d0e8e 0x175c0648987021a 0x243c003895905f6 0x5f40c388f7113e) (w 0xd400681ae80c7 0x2d3419c8391048a 0x4c03180c9130e 0x227c3c9890f05f6)) (q (w 0x3d447b862903c6 0x10fc08d8261030e 0x18a41c3817e8027 0x20ca031c013000e) (w 0x1a0c1c88035001a 0x8ec06488ef0866 0xd631482e9000e 0x31628d87471a85)))) (q (q (q (w 0x23bc08684290472 0x1c47380350192 0x22143c981a511be 0xd7201ac063034a) (w 0xd417783b7176e 0x18a400380130e1a 0x9d423f403584c2 0x164c3a4869d0da6)) (q (w 0x284291857d0b82 0x1c29784e30e0e 0x28614582d480c7 0x91434e8f9f011a) (w 0x23844738b4b100a 0x282063c17d0bae 0x201404682450d3a 0x10c48b83871696))) (q (q (w 0x175c6ee845d018e 0xc940c940c782fa 0x1b4c259844d00ae 0x7845ad86730cee) (w 0x1a7434f8f9f0197 0x239c6f48429100a 0x61c22e88e111c6 0x1c2eb8cdd0e1a)) (q (w 0x32a06cc17d0c7e 0x201415e869d0d3e 0x245c1c384291696 0x117406c80431226) (w 0x18fc66e80c91bba 0x1c340be84ef0bae 0x326003829905d2 0x4ac03882971981))))) (q (q (q (q (w 0x110c01983f100e3 0xba438688e100c6 0x974225823b000e 0x282031c52f0192) (w 0x23419d80a18772 0x3e7c04640cb870e 0x18c2198a6d0676 0xba40c380cb11c2)) (q (w 0xd4064825d0896 0xa0c04940638026 0xd5a05fc52f017e 0x1a740d883911d72) (w 0x1ac453686ef0dee 0x97403180bf0866 0x4c06484ab0446 0xc92031c007006a))) (q (q (w 0x1a7c05583851226 0x1d34054808d0d46 0xeec1dc845d0362 0x3b1c0638ddd0722) (w 0x13438685c70b86 0x18fc00385d719ba 0x40404940bf82fa 0x23847cf80c78666)) (q (w 0xe1c06340c98722 0x2e0c1c88ddd0192 0x14bc763857d0b26 0x2fe05f8007009a) (w 0xcc40a284011209 0x137426d80571516 0x2e0c49e81930796 0x10a4386863f1bd2)))) (q (q (q (w 0x5f42eb88050d3e 0xc22b40c7800e 0x2a2c3d28145020e 0xcc40e78abf016a) (w 0x31c3a38589064a 0x3e7c0f08b5b0cee 0x37a421488050d3e 0x1c3447088e311ce)) (q (w 0x18fc00385d719ba 0x42c10b400382fa 0x2e0c49e851b09b6 0x30ac28840c78852) (w 0x1624192819d016a 0x7845ad8677018e 0x38d421486a30d3e 0x244c48b8387100a))) (q (q (w 0x377422e80030086 0x175c31f8cdd017e 0xa64386817d09de 0x216205ac32b000e) (w 0x2384221803300e2 0x14bc12e80070e1a 0xcc1f4886880e3 0x10c06583870886)) (q (w 0x8ec174852f00e2 0x26ca038c25d0896 0x1a740d883911d72 0x1ac453686ef0dee) (w 0x2d412e80710866 0x4c174818700c6 0x2382031c007006a 0x4340624071827a))))))) (q (q (q (q (q (q (w 0x247c47d8429100a 0x2341d440b5922e 0x1b0419d806f02d2 0x9145368df5050a) (w 0x23ec17d83870672 0x110c11d82e911c2 0xe5c34140bf8532 0xdb422e80bf01b6)) (q (w 0x8ec21980070532 0x1c62978070817f 0x2acc50081330011 0x15f41c28109109e) (w 0x1c3403880db19fe 0x1c02684e30a5e 0x61c038400982aa 0x2b0c6ab80f280e3))) (q (q (w 0x6c4427869d0206 0x36c67f83970afa 0x14bc003870d00e2 0x24131823b09c6) (w 0x1172004c155030e 0x10c18383f90006 0x5f427785d7016a 0x2fa001c0070532)) (q (w 0x18c004800302aa 0xe01a8013030e 0x35fc22c859312f5 0x964050400985de) (w 0x1a742be85cb011a 0x1c38681b10e9a 0xfc4112821880c7 0x9141ab80330256)))) (q (q (q (w 0xccc00484270c4a 0xc34004c0630722 0x132417488e1070e 0x175c383865905de) (w 0x1c60be83230c7e 0x1c41838f9f0011 0xbbc26482e9030e 0x18fc2eb87070cb2)) (q (w 0x125a004c17d0646 0xbbc2718009045e 0x162407180ac8013 0x6c431187490406) (w 0x19d433b86d10d3a 0xfdc51185fd0ce6 0x175c31f808508b2 0x1c6003870d02fa))) (q (q (w 0x5a4042c82706f5 0x18c019839110d2 0x23841868443070e 0x247c038844b04ba) (w 0xbbc26482e91226 0xc004832b0cb2 0x212050c013006a 0x3e7c03181690722)) (q (w 0x97422180330d72 0x377447788e300e2 0x240508043060e 0xba400981870656) (w 0x196417784c9006a 0xbbc09e40098006 0xcc0aa88e08067 0x7c2031c1870067))))) (q (q (q (q (w 0x17f4135854f091a 0x1a7c36886730e66 0x33fc1cb81b10d3a 0x18fc2eb870d01b6) (w 0x1c600e800702fa 0xba4277832300c6 0x196417784c90872 0x1c6277807080c7)) (q (w 0x117406d839705e9 0x1c400e80858532 0x196400480630066 0xc21c84c905de) (w 0x1c01a82e9030e 0xe1c08b40038026 0xd400981b511c2 0x45a004c0030a7a))) (q (q (w 0xe5c22a401d870a 0x22019c24711de 0x260018013003a 0x288c10d8b110501) (w 0x42009c5d70c7e 0x102c0098423148e 0x304408842707ee 0x14f4004865900da)) (q (w 0xe0be82e90006 0x95c0c4807b0741 0x465e382f08013 0x1ae2009c2570202) (w 0x62412b816900f6 0x1ec0b483ee803b 0xc4c12b850b0312 0x1c940d54035904e)))) (q (q (q (w 0x1c604288e080c7 0x1b42042c6a30361 0x132432c81bb00a2 0x10941458293123e) (w 0xacc15586c3122e 0xefc3398a3900d2 0x4742ba872902fa 0xc0908299045e)) (q (w 0x1c090811b000e 0xe1c08d40698006 0x48403480a191c2 0x245a034c0070006) (w 0x14040504087810e 0x1a400380030242 0x23da050c26100d3 0x325c3a840ad830e))) (q (q (w 0x6fc50188210722 0x243c252877d001a 0x87415586db09b2 0x1e4c339821b043e) (w 0xf04630818109fa 0x19141fe8879128a 0x8a40c381e30c52 0x5f42b18573015a)) (q (w 0x9dc0788069000e 0x2c9c114400d8142 0x9dc078817d001a 0x1c4c252400d8142) (w 0x13c42fb8c5b0dca 0x87c10e8da302f6 0x3c4003817d02be 0x2d617d85730ac6)))))) (q (q (q (q (q (w 0x94c743804b130d 0xbec05a863f04fa 0x9dc0be8793121e 0x61c4a288790142) (w 0x18a426484630ce6 0x12e00680ad00d2 0x118c1b4820b07cd 0x12c0c386290992)) (q (w 0x9dc0788069001a 0x1b9c1ab400d8142 0x22140fb88e68097 0x2d62ba817d070e) (w 0x1c05a838b16b5 0x1a4050800d0aea 0x2d65898958801b 0xd9433981a30545))) (q (q (w 0x86c31483c105ca 0x2d43228c61030e 0x3c4034800d02fa 0xf8a050c0a104ee) (w 0x78c1b282e50346 0xb4c1db40b5845e 0x2841b28267077a 0x2d2050c069001a)) (q (w 0x1c5ad86730c52 0x2842ba800d00d2 0x340018272801b 0xc0c3897d0582) (w 0x136449a400d801a 0x13f410e821f09ae 0x256432283fd18c2 0x21e43398491034e)))) (q (q (q (w 0xb8a034c187128a 0x2c9c4c382290a6a 0x28607b818707aa 0x12a4114807700fd) (w 0x3dc0508069002e 0x78c31481eb04ee 0x1140aa817d015a 0x1140cc4017801a)) (q (w 0x5e0038017001a 0x1c00181210236 0xdb44e389c080d3 0x12a03fc8e108a6) (w 0xc3412c80530772 0x4fc027810300fe 0x15e448b865916ba 0x5cc046829901ee))) (q (q (w 0x5f451c8345037a 0x48400b88e1001a 0x1c03481550006 0x460408010802f) (w 0xa7c4bb80890f61 0x1140e387930722 0x61c4be800d023a 0x3600380170006)) (q (w 0x62403d8169108d 0x3444a404584ae 0x47413080170006 0xe4001c003002e) (w 0x1604109400d89de 0x23bc0ad88e6802f 0x12e04086368073 0x114040816d0035))))) (q (q (q (q (w 0x3421182570312 0x5b42118ee480a7 0x40401a81890a66 0x5c198403583d2) (w 0xe2433b87dd0fb2 0xc0be8b5b121a 0x3c5200bc0070e1a 0x17c001406982da)) (q (w 0xc02c803500bf 0xd61e48703000e 0x1a608080690311 0x7b405487b1025d) (w 0x108c034807f83ba 0xea201ac03503c6 0xf4c446835301ba 0xc4112864d1086))) (q (q (w 0x1241da823b013e 0x78c1af825d0016 0x2e01a8223028e 0xc6006805f1129) (w 0x134c22880f91c29 0x4042eb82fb0dca 0x1c386817d03d2 0x12636488ee806b)) (q (w 0x5e4299839117cd 0xd417d898706d6 0x3d44d780590092 0xc4003800303d2) (w 0xc543f340318016 0xabc1188077111a 0x1c9414980630556 0xd60f184810612)))) (q (q (q (w 0xa2c1be818506cd 0x7740f680a90f62 0x18fc0f1803500d2 0x2c0be85d70062) (w 0xc60a3800b9626 0xe9c01a809d00d1 0x2e005803106be 0x11412b804b0625)) (q (w 0x5341574031801a 0x1eb43d880a90516 0x1b0201ac1dd03da 0x17f2022c4430322) (w 0x340be846b1b3a 0x5040e8805a8093 0x12e082813f1376 0x16e00180070092))) (q (q (w 0x14a031c78108bd 0x6b2029c1e300fe 0x19cc15a8809019e 0x7740f680350152) (w 0xc0be800d037a 0x185c05186e50062 0x1c0dc870d05f6 0x5f431f85d70006)) (q (w 0x219c005890700a6 0x3403c800d12fa 0x14e10e805a8063 0xcb409f82cb1375) (w 0xbc25080e5020a 0x1c345ad890d0cee 0x1c00182fb0c2e 0x14c12d405b82fa)))))))) (q (q (q (q (q (q (q (w 0x15742b58731019e 0xc30b81b900b6 0x14e17d800702fa 0x41401e839d1375) (w 0xf60018007000a 0x2d6c4868677005d 0x5f400380030e1a 0x874276806280b7)) (q (w 0x15ac398825b08d6 0x14c01e805b0aba 0x185c0dc8059001a 0x5f4003800305f6) (w 0x17e407289c0807b 0xbec30b8b5b00b6 0x101a029c17d000e 0x2744301845f0fe6))) (q (q (w 0x344e080e508d6 0xc17d861700b2 0xd2a031c17d000e 0xc742f886e50096) (w 0x1c340068063043a 0xbec30b81b900b2 0x5f432280070006 0x14c2ae856b0e62)) (q (w 0x10c201ec003007a 0x3afc26f89d90496 0x243402d8677020a 0x28c30b81b916b6) (w 0xc2eb86e5001a 0xbec003870d02fa 0x16c450c84308097 0x3afc09f89d90496)))) (q (q (q (w 0x33c10e834b020a 0x15742b5873115b2 0x18fc05186e50096 0xbec30b803d0bae) (w 0x5f400680590372 0xf600380030e1a 0x2c1e480410e06 0x17fc01684068097)) (q (w 0x1fc419885d919c6 0x340be87db0fba 0x10dc35081b0805b 0xcc421789e70642) (w 0x1f743ec802d0ff2 0x6e402c83890fb6 0x512016c0070006 0x14e01180298052))) (q (q (w 0x15742b587310059 0x1b92016c003002e 0x88400282050f3a 0x5f400684070c06) (w 0x7442d88128800b 0x180a02dc003000e 0x1402d802500a6 0x1fc43df83310bb2)) (q (w 0x1f6c3ee87d90fc2 0x164386800d0712 0x5c2ae856b000e 0x5f401686450006) (w 0x684069813e800b 0x62407a81c0805b 0x19cc21180350202 0xf24005804b000a))))) (q (q (q (q (w 0x288c011814280a7 0x3421580250122 0x18fc003800300b2 0xa4511402382fa) (w 0x1df4011840100aa 0xb437283010606 0xcb43f887f900b6 0x1c340068331033a)) (q (w 0x5f42eb800700b2 0x8e001856b0aba 0x8841c487c10fb9 0x2b6413586230412) (w 0x1c3433a869f08f6 0x5f431f85d7000e 0xa401180168053 0x2c02583c900a6))) (q (q (w 0xa607a884c802f 0x12c0148017135d 0x5a402280a8802f 0x4c0c681dd03da) (w 0xa601880170022 0xd9c14581970025 0x18fc0f1817d0022 0x5f400b80290bae)) (q (w 0x2c09b808e8027 0x2e41a5400b8026 0x1c00685830b62 0x10b430b40138006) (w 0x39e434f8216802f 0x9c00987491706 0x9ac067821d0632 0x15742b5873115b2)))) (q (q (q (w 0x175c31f8cdd0e1a 0x4e0be80070006 0x9e477823d11cd 0x2a014cb0d1569) (w 0x554471400b9626 0xfb41f586e505f6 0x1c386800b11fa 0xb40a3808e805b)) (q (w 0x2e589800b128a 0x38042be8155004d 0xc210869d0492 0x1c006800b023a) (w 0x23ea018c673005b 0xf60218041007a 0x279c06f849d11f5 0xfc0ce87f9085e))) (q (q (w 0x6c4124874901a2 0x108436b869d0966 0x1c3400182e90476 0xc40be8645000e) (w 0x5f433a8677007a 0x249a018c6730016 0x2a6c46f403f887e 0x108474b869d11c2)) (q (w 0xfc003800306e2 0xcec03a40418016 0x10c22184210012 0x19cc01882990082) (w 0xfc003800306e2 0x1447d40318016 0x16005803d10aa 0x1c414484c308f1)))))) (q (q (q (q (q (w 0xc00382e90476 0x32b409b800d023a 0x289c0d8824d0d3a 0xfe446f83970372) (w 0xf400281d3060e 0x1c0018371026e 0x16018800b007e 0x6c40c582b90799)) (q (w 0x142c67f83f70b62 0x3fc5ad855d0ad6 0x164477853304d2 0x3a5c47088df072e) (w 0xc0be800d023a 0x1c005803f0e1a 0x164364891e8083 0xc1c188fb008b))) (q (q (w 0x104006811d007e 0x1c00580050532 0x8bc1d140058062 0x2c33988e11472) (w 0x289c08884788063 0x237c1cb80230372 0xc46f4830707f2 0xc09b803d19ba)) (q (w 0x18fc2eb80070e1a 0x2c01f8675000a 0x1cc4088404182fa 0xe5c5c18de918ba) (w 0xc474b88df109a 0x19d4002870d0006 0xa6401f817d0cee 0x12e003800b0082)))) (q (q (q (w 0x1a7420e8d111c01 0x1c001891703ea 0x5f433b86750ce6 0x10c0228c3a80a7) (w 0x47402082990096 0x2c0038003001a 0x47407088e08083 0x5f431f800b001a)) (q (w 0x8c34f81b0808b 0xfe446f884d072e 0xfc003830716b6 0x1402080450016) (w 0x14cc6a5850a8047 0xa6474b80330097 0x3408e80450046 0x1c005803f0e1a))) (q (q (w 0x5f4002863f0bae 0x12c48f40238082 0xe0c14c88fb00b2 0x3408e8023007a) (w 0x2c01f8003000e 0x5f4002863f0bae 0x10fc33240058082 0x1600580050e52)) (q (w 0xa5c011c10313b1 0x1a740d880d1093a 0x19cc1b88421005a 0x2c01f86770cea) (w 0x9940e9817d195a 0x112c0018031000e 0x37741234033800a 0x141958033007b))))) (q (q (q (q (w 0x118c47340338062 0x16f42598c671bba 0x33746f487310b72 0xdc4002826503a6) (w 0x19cc003870d0006 0x18fc2eb80310cea 0x2c01f817d0066 0xc4002832b007a)) (q (w 0x4ac04c88688063 0x6c41c8867f16da 0x92448f830d0886 0x2c001803f000e) (w 0xdc4210869d0676 0xce0058003000e 0xacc155807b073d 0xbfc072831f0436))) (q (q (w 0x1c0be802f019a 0x2c42a86730006 0xa6408a80a6805f 0x14c3988e35005e) (w 0x1c38683710656 0xc17486770cea 0xfc019863f0bae 0x1433980310016)) (q (w 0xbe018804302fa 0x2c018cddd11c1 0x298c34e803a8083 0x24c22e87270492) (w 0xb407f82f90512 0xdc4006811d1bba 0x74c005803f0e1a 0x1c02082650006)))) (q (q (q (w 0xb6211817d0c8a 0x298c5c1857d004d 0xee003870d0006 0x6a40a187ef12a9) (w 0x58401d82970206 0x3418b88e70436 0x9940be800303a6 0x109c4f3403b800e)) (q (w 0x1a740018a6d08f2 0x2e0c0d882b90b0e 0x74c656803f144e 0x116001800704ca) (w 0x8ec2ec8ea90501 0x50c3f78431009e 0xa5c08181a913b2 0xec022839b0732))) (q (q (w 0x9740168443003a 0x1574006811d1bba 0x74c6568b5b0ad6 0xc002804104ca) (w 0x5f4005803f000e 0xcac01e401d805e 0x14020801d005b 0x9243fa842a803b)) (q (w 0x9434f87ed083a 0x1c001800d03e2 0x8c23c403b82fa 0x161c27187070a5a) (w 0x289c5c1845d0afa 0x3408e800314c6 0x1c132803f0e1a 0x14b421e8ed28047))))))) (q (q (q (q (q (q (w 0x117420e84e30e0e 0x4742be85830e8e 0x5f40038003001a 0x127201ec439009a) (w 0x1d242dd869f0972 0xc1c1fc8023007a 0x1343868de919ba 0x175c2fe803b0872)) (q (w 0x15ac0be863f04d6 0x74c0178b5b0aba 0x1402082650006 0x74005803f000e) (w 0x760028041005a 0x298c393816d1555 0xa2417c891f0126 0x191428f89170066))) (q (q (w 0x1c34006811d0c7a 0xc3412e8223007e 0xc00580070532 0x65448f402382fa) (w 0x12409f8103020e 0x245c10e821f063a 0x2154006811d062e 0xc5ad856b0aba)) (q (w 0xa02016c17d000e 0x13c33f852b0476 0x86c09f81450206 0xb400b825b019e) (w 0x110c00481bd0046 0xa645ad855d061a 0xbc003803f02fa 0xc12e8855003a)))) (q (q (q (w 0x1d22004c0050016 0x14342c184330dbe 0x97400480a700d6 0x1c34002832b0446) (w 0x2c0018007007e 0xa640098b5a8013 0x3ecc0434013800e 0x86c00980a706c6)) (q (w 0xc0be800915b2 0x2c01f80050656 0xe0c00e802f000e 0x26005803f003a) (w 0x10fc497801f0061 0x2c00280090e52 0xc1c1fc88e2800b 0x2c00289130086))) (q (q (w 0x15f407a8026800b 0x1c0e48d5313fe 0x2600280030ade 0x32b46a981831d01) (w 0x16f45ad84b50cea 0x5f405e81c90012 0xc2b780070e1a 0x3b41104009800a)) (q (w 0x2c43008203028a 0x344425380250c4a 0x5f42eb800d000e 0x1fc400180050392) (w 0x60c09c87c5033a 0x7242de89e10abe 0x3374002856f0e1a 0x18fc00385d70006))))) (q (q (q (q (w 0x19dc74080bd02fa 0x5f40048b5b0cea 0x14001856f000e 0x245a004c00d00f2) (w 0x19d46a98b670306 0x16f45ad891f0916 0xa6447d81c900b2 0x15bc004811d10aa)) (q (w 0x5f4002800d0e1a 0x249a004c003000e 0x3152004c009012e 0x3144584400b8ede) (w 0x724003855f016e 0x22009c003000a 0x48c11f4009814a 0xc341d38255044e))) (q (q (w 0x27fc092867311de 0x23dc2b7835f16b6 0xc00281c91952 0x221200bc009000e) (w 0x5e00480171952 0x2400b8ca90015 0x17f424385bc802f 0xc2009c0130ada)) (q (w 0x299a004c009002e 0x25641228057086e 0x21e411d81e70502 0x1c4c0094017809e) (w 0x175c31f86e508be 0x1df410d8145002e 0x342af89cf0696 0xc7c10e87810ef6)))) (q (q (q (w 0xbec30b838710f2 0x1c09f810502fa 0x1407780030392 0x141c3890f03c6) (w 0x341c3889e801b 0x360048237000a 0x34009c2371b65 0x32ba006c009000a)) (q (w 0x42c055869f0d46 0x1dac0bb82510b06 0x12dc09289870c7e 0x21e41af81591122) (w 0x227c0be86cd0392 0x1c0018387074e 0x3400981b7000a 0x2006c009000a))) (q (q (w 0x340018005070e 0x11c01c40018012 0x191431f8003000e 0x47c04a400982fa) (w 0xafc221826310b2 0x14cc4268003000e 0x1db46888b10801b 0xc00388e70386)) (q (w 0x4e0be85d7109a 0x12e463384370109 0x157c4f085bd065a 0x1c5ad8677121a) (w 0x5f400280030ade 0x6c43518430802f 0x72c0bc83911252 0x340098017037a)))))) (q (q (q (q (q (w 0x243402c88ef109a 0x1c341b58e970032 0x15bc0038b5b0cee 0x240be80050006) (w 0x474b88df11ee 0x474b800a8013 0x89415540098012 0x24731400b851e)) (q (w 0xe1c4c340098002 0xc02c80050d92 0xe1c4874003800e 0x421d80050006) (w 0xe1c00240038012 0xe004800301aa 0x2600181470001 0x238411b8db30009))) (q (q (w 0xe00480031bba 0x6001805f0001 0xe0028385087d 0x238c17d823718fd) (w 0x400388fd02aa 0x6dc4a240078006 0x32a44718005070e 0xc0008913000e)) (q (w 0x2001c5ef0003 0x272400040058726 0x2632b8000800f 0x2006c4110001) (w 0x19540004013881a 0x6612f8000802f 0x200ec2430001 0x179c00040238bca)))) (q (q (q (w 0x9e3088000804b 0x2016c60b0001 0x105c000402f8836 0xce30680008063) (w 0x201cc00313c5 0x83c000403b861e 0xfe6f38000807b 0x2020ca790001)) (q (w 0x3b7c00040458456 0x1267938000808f 0x2025cba90001 0xebc00040539a06) (w 0x15e1e2800080ab 0x202cc0af0001 0xc204405b825a 0x18e106800080bf))) (q (q (w 0x2001c0030995 0x52c000405d80ba 0x1ae1ca800080d3 0x200ac0150001) (w 0x904000407182e2 0x1e6073800080eb 0x203dc4bb0001 0x3ac000407f891e)) (q (w 0x2165d580008103 0x2043c1d70001 0x2a94000407d80fa 0x66b380008113) (w 0x1562048c043124d 0x11f42a4816b05ce 0x24e1f982c5148e 0xf601e82c70565))))) (q (q (q (q (w 0x7b40ee87b102e9 0x9a04ac16d054a 0x2e845e240978026 0xb41fb86730ace) (w 0x81c47040998066 0x78c00c86d6813b 0xf204fc6290992 0xb044be403d8032)) (q (w 0x23dc1c288e08143 0x1bdc04a84408147 0x12c01386e90dde 0x3403a804100d6) (w 0x1ba46e440278012 0x10471383f504b2 0x78c03a803f04fe 0xfe1af805d0012))) (q (q (w 0x1bbc37b80230881 0x4c04a89468047 0x240258033005a 0xd4232401380ea) (w 0xce0b6809506f6 0x1d400482f9012d 0x1bdc0198022806b 0xd431b80130dd2)) (q (w 0x294409d86868027 0x9c009403386fe 0x8c0b680328027 0x26437486ef0dee) (w 0x1d401a80050012 0x2322009c01303c6 0xa04343806510ee 0xd0c1e78bc7026a)))) (q (q (q (w 0x240f18075006a 0x23c0098011000a 0x943e383f48023 0x3a2009c30b0dee) (w 0xdac036817905e6 0x51c0f480050012 0x2404f40118022 0x237a008c0110047)) (q (w 0x213444288ed00be 0x143402a838711c6 0x3c401440278022 0xd7c38388850392) (w 0x9c00880a1070e 0x67a013c0f516ce 0xc141ac8009045e 0xce02f897c8053))) (q (q (w 0x21e4286890f16ce 0x106008889f128a 0x10438383b10021 0x14c4029404191ee) (w 0x44014890f0066 0x1044a288790a1a 0x572013c027113e 0x237c259810d13da)) (q (w 0x7241c38df711de 0xfc05d8005001a 0x260048011004e 0xe1c1008b3d11dd) (w 0x36d46ac400d8ade 0x2840068885112e 0x2600880270012 0x4402a80d712f9))))))))) (q (q (q (q (q (q (w 0x1c407a8009113e 0x1dbc03140098046 0x1bc14040098012 0xbc15580770276) (w 0x6402b80750566 0x3600282f30012 0x2140b140118006 0x6403a86d10556)) (q (w 0x22140088df70966 0x1b2400282f30006 0x32001c8f70042 0xbb40b74011802e) (w 0x72437780891b7a 0x227c016802f05f6 0x1d44a28959121e 0x241c3801900ae))) (q (q (w 0xc00b8011000a 0xaac09d827e8007 0x46002801900ea 0xc1b5801705e6) (w 0x1d400b803c8007 0x24011c1e30043 0xe5898003004f 0xbc03780511e5d)) (q (w 0x15c01d8019010a 0xbcc0c7800500ea 0xc0a3835f002e 0xe00480230012) (w 0x8e01282250059 0x9a012c4ef004d 0x26da006c017001a 0xb426882dd0002)))) (q (q (q (w 0x1d402c806b0d9e 0xb3c0f18019002e 0x24001800d0142 0x41af80fa8003) (w 0x1ac268400d8006 0x5c03a8059000e 0xb3c00c800906be 0x3400180010142)) (q (w 0xb6c0334001804a 0x5c17983e1046a 0x14167800906d6 0x8d416e890a800f) (w 0xdac00b82f3000e 0xc00282cf0012 0x2c4c00081470002 0xe31484ae8003))) (q (q (w 0x3c04140078002 0x4ec1688135055a 0x13c01d828106be 0xfdc25984cf089e) (w 0x16403a86cf00f6 0x64314801700ae 0x190c006c00503c6 0x140c3800912b2)) (q (w 0x190c0068002801f 0xe002800911ce 0xc0038387001d 0x245a000c0f50002) (w 0xe00088e70086 0xec1fb804f1f31 0x23da003c00500ae 0xdda004c0010122))))) (q (q (q (q (w 0x3638e88e1003e 0x42007c2e90291 0xdb4008c01705d2 0x8dc004401f8002) (w 0x134404d8050804b 0x15401880850d9e 0x16402b807505d2 0xdc400280170032)) (q (w 0x1f52013c0010e52 0x4c422e8f9912f2 0xbc01683ef0baa 0x1d4174802307ee) (w 0x13400c8057002a 0x5c04380030c86 0x7c00ac001000a 0x34004401f804e))) (q (q (w 0x1f200fc001003e 0x7e00f80170086 0x232007c00f0049 0xba41a282ab0516) (w 0x400c811b00ea 0x3c08d8387004b 0x7c08e83e5013a 0x3e0aa80010532)) (q (w 0x1562009c0130039 0x224049816b0232 0xbc02386ef0dea 0x1540258023005a) (w 0x3c00b807500ae 0x524012401d8032 0x4c4708237042a 0x7408e801705d2)))) (q (q (q (w 0x2382009c0011112 0x249c000838716c6 0x1d4009800f0166 0x24c02340138002) (w 0x1540258023005e 0x3c00b807500ae 0xdb4003401d8032 0x140008643002a)) (q (w 0x3c02683c308ba 0x1400e80870006 0xe1400940038002 0x3c16440038006) (w 0x2c1a001c0030012 0x4c00182bb0116 0x36cc1bc800382aa 0x9c47080010e52))) (q (q (w 0xac414840078002 0x141c1f7804705b6 0x14cc0248a3b148e 0x13400c82a109c6) (w 0x2600280030102 0x1d401686f7068d 0xc00c80810072 0x12cc5398804801f)) (q (w 0xfdc01684470baa 0x5c174805700ea 0x1421486430032 0x2422d800f0027) (w 0x1c1c28007004e 0x261a003c0031d2e 0x2944ac80130d92 0x1e0018081000e)))))) (q (q (q (q (w 0x1fc03a8085008d 0x5c00180070a7a 0x1e00180070366 0x54c0a8805b10ad) (w 0x7f401080110016 0x5c00c802b11c2 0x4003800305d2 0xdc16182808013)) (q (w 0xc002807500c2 0x14403680788017 0xc23a8481083e 0x58a007c007000a) (w 0xb1c20f82ad08ee 0x6a002c007000a 0x3c0028035008a 0x1cc02c86d10536))) (q (q (w 0x15c004800b07de 0x6400b807505d2 0x7344704005800e 0x1438e81870056) (w 0x1600380010032 0xd8c03481f307dd 0xc00b82e900ae 0xac0064005800a)) (q (w 0xba40614009830e 0x36cc0fe801900ea 0x2e000800311c2 0x28c0b481730311) (w 0x1400080030086 0x24003800b0056 0xaa80070002 0x0)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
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
  intro h22 h28 h30 h44 h56 h58 h59 h60 h64 h74 h84 h93 h94 h110 h120 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R u1 Z5 1),(R u1 Z5 1)⟩,Z811,Z1728,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z293,Z3939,Z293,Z293⟩,(R u84 Z1019 84),(R u101 Z1901 101),(R u120 Z2783 120)⟩,⟨⟨Z465,Z4038,Z465,Z465⟩,(R u57 Z1250 57),Z2145,(R u121 Z3038 121)⟩,⟨⟨(R u30 Z671 30),Z4140,(R u30 Z671 30),(R u30 Z671 30)⟩,(R u30 Z1512 30),Z2385,Z3323⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3753,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z885 u20 20) u22 22),Z1761,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z328 71),(R Z3961 u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1108,Z1958,Z2821⟩,⟨⟨Z525,Z4072,Z525,Z525⟩,(R (R Z1336 u94 94) u122 122),Z2214,(R u121 Z3143 121)⟩,⟨(R u7 Z723 7),(R Z1574 u29 29),Z2421,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3895,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z910,Z1828,Z2650⟩,⟨⟨(R u71 Z366 71),(R Z3999 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1158 71),Z2050,(R u120 Z2893 120)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4092,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1374,Z2267,Z3225⟩,⟨Z764,(R u93 Z1595 93),Z2470,Z3493⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3918,(R u84 Z181 84),(R u84 Z181 84)⟩,Z961,Z1869,(R u37 Z2710 37)⟩,⟨⟨(R u65 Z431 65),Z4019,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u120 (R u84 Z1215 84) 120),Z2086,(R u57 Z2927 57)⟩,⟨⟨Z599,Z4116,Z599,Z599⟩,Z1426,Z2335,Z3263⟩,⟨Z790,Z1657,Z2511,Z3604⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3668,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z823 1),Z1735,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z304 7),Z3945,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u37 Z1907 37),(R u120 Z2790 120)⟩,⟨⟨Z499,Z4042,Z499,Z499⟩,(R u121 Z1270 121),(R (R (R Z2168 u74 74) u110 110) u122 122),(R Z3050 u124 124)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z4146,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,(R u30 (R (R Z1521 u22 22) u29 29) 30),Z2394,Z3328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z894 84),Z1773,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3966,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1123 u94 94),(R u37 (R u7 Z1974 7) 37),(R u120 Z2833 120)⟩,⟨⟨Z532,Z4078,Z532,Z532⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2220,Z3158⟩,⟨(R u71 Z736 71),(R u93 Z1581 93),Z2432,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3901 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z932,(R (R Z1840 u44 44) u164 164),Z2676⟩,⟨⟨(R u71 Z370 71),(R Z4004 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1167 71),(R u120 Z2054 120),(R u120 Z2900 120)⟩,⟨⟨Z578,Z4101,Z578,Z578⟩,Z1386,(R Z2274 u124 124),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z771,Z1606,(R Z2482 u110 110),Z3501⟩⟩,⟨⟨⟨Z185,Z3922,Z185,Z185⟩,(R u84 Z1000 84),(R u37 Z1879 37),(R u101 Z2736 101)⟩,⟨⟨Z447,Z4023,Z447,Z447⟩,(R u120 (R u84 Z1221 84) 120),(R u121 Z2102 121),(R u121 Z2936 121)⟩,⟨⟨(R u93 Z631 93),Z4120,(R u93 Z631 93),(R u93 Z631 93)⟩,(R u84 Z1434 84),Z2342,(R u120 Z3299 120)⟩,⟨Z796,(R u37 (R u1 Z1672 1) 37),(R u121 Z2525 121),Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z843 65),Z1752,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z315 7),Z3949,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1056,(R u37 Z1913 37),(R u120 Z2794 120)⟩,⟨⟨Z509,Z4049,Z509,Z509⟩,(R u121 Z1277 121),Z2183,(R u57 Z3111 57)⟩,⟨⟨Z705,Z4152,Z705,Z705⟩,Z1553,Z2408,Z3359⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z902 84),Z1799,Z2641⟩,⟨⟨(R u7 Z341 7),Z3970,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1127 u94 94),(R u101 (R u71 Z2000 71) 101),(R u120 Z2839 120)⟩,⟨⟨Z541,Z4084,Z541,Z541⟩,Z1355,Z2251,(R u30 Z3178 30)⟩,⟨(R u71 Z745 71),Z1585,Z2439,Z3443⟩⟩,⟨⟨⟨Z152,Z3905,Z152,Z152⟩,(R Z942 u20 20),Z1845,(R u84 Z2683 84)⟩,⟨⟨(R u1 Z395 1),(R Z4008 u22 22),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1174 71),Z2059,(R u120 Z2908 120)⟩,⟨⟨Z589,Z4105,Z589,Z589⟩,Z1390,(R u37 Z2281 37),(R (R Z3237 u59 59) u191 191)⟩,⟨Z776,Z1641,Z2486,Z3519⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z3926,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,(R u84 Z1005 84),(R u101 Z1889 101),Z2748⟩,⟨⟨Z453,Z4027,Z453,Z453⟩,(R u84 Z1225 84),Z2122,(R u121 Z2940 121)⟩,⟨⟨(R u93 Z641 93),Z4129,(R u93 Z641 93),(R u93 Z641 93)⟩,(R u93 Z1488 93),Z2346,Z3306⟩,⟨Z800,(R u101 (R u65 Z1698 65) 101),Z2545,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3745,(R u65 Z32 65),(R u65 Z32 65)⟩,Z859,Z1756,Z2604⟩,⟨⟨(R u71 Z320 71),Z3953,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u93 Z1067 93),(R u101 Z1937 101),Z2799⟩,⟨⟨Z519,Z4068,Z519,Z519⟩,(R u30 Z1293 30),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z714 7),Z4160,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1562,Z2414,Z3385⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z906 84),Z1818,Z2645⟩,⟨⟨(R Z360 u136 136),Z3974,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1139 7),Z2029,Z2858⟩,⟨⟨Z547,Z4088,Z547,Z547⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2258,(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨(R u71 Z751 71),(R u93 Z1590 93),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3471⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3912,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z948 84),Z1865,(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨(R u1 Z402 1),(R Z4012 u22 22),(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R (R Z1205 u20 20) u22 22) u56 56),(R u57 Z2074 57),(R u57 Z2923 57)⟩,⟨⟨(R Z595 u74 74),Z4112,(R Z595 u74 74),(R Z595 u74 74)⟩,Z1421,(R Z2325 u110 110),Z3259⟩,⟨Z780,(R Z1653 u94 94),(R u57 Z2493 57),Z3599⟩⟩,⟨⟨⟨Z289,Z3935,Z289,Z289⟩,(R u84 Z1010 84),(R u101 Z1895 101),(R (R Z2776 u22 22) u56 56)⟩,⟨⟨Z458,Z4033,Z458,Z458⟩,Z1235,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨⟨(R u30 Z655 30),Z4133,(R u30 Z655 30),(R u30 Z655 30)⟩,(R (R u93 Z1495 93) u94 94),Z2353,Z3318⟩,⟨Z804,Z1723,Z2554,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z814 1),Z1729,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z295 u69 69),(R Z3941 u22 22),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1020 84),(R u101 (R Z1904 u69 69) 101),Z2784⟩,⟨⟨Z493,Z4039,Z493,Z493⟩,(R u57 Z1251 57),(R (R Z2164 u110 110) u122 122),(R u121 Z3039 121)⟩,⟨⟨(R Z674 u142 142),Z4141,(R Z674 u142 142),(R Z674 u142 142)⟩,(R u30 Z1513 30),Z2388,Z3324⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z887 u20 20) u22 22),Z1762,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z330 71),Z3962,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1109,(R u37 (R u7 Z1962 7) 37),Z2824⟩,⟨⟨Z526,Z4073,Z526,Z526⟩,(R (R (R Z1337 u74 74) u94 94) u122 122),Z2217,(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u7 Z725 7),(R Z1577 u29 29),Z2424,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3896,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z915,Z1831,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z367 71),(R Z4000 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1161 71),(R u120 Z2051 120),(R u120 Z2894 120)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4094,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1379,(R Z2270 u124 124),Z3226⟩,⟨Z765,Z1597,Z2471,Z3495⟩⟩,⟨⟨⟨Z182,Z3919,Z182,Z182⟩,Z969,Z1870,(R u37 Z2712 37)⟩,⟨⟨(R Z436 u74 74),Z4020,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u120 Z1217 120),(R u121 Z2093 121),(R u57 Z2928 57)⟩,⟨⟨(R (R Z623 u5 5) u29 29),Z4117,(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,(R u84 Z1428 84),Z2336,(R u120 Z3292 120)⟩,⟨Z791,(R Z1658 u94 94),(R u121 Z2516 121),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z827 1),Z1749,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z305 7),Z3946,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u93 Z1051 93),(R u37 Z1908 37),(R u120 Z2791 120)⟩,⟨⟨Z500,Z4043,Z500,Z500⟩,(R u121 Z1271 121),(R (R (R Z2169 u74 74) u110 110) u122 122),Z3105⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4147,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u30 (R Z1523 u29 29) 30),Z2401,Z3351⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,Z897,Z1787,Z2630⟩,⟨⟨Z334,Z3967,Z334,Z334⟩,(R Z1124 u94 94),(R u101 (R u71 Z1988 71) 101),(R u120 Z2834 120)⟩,⟨⟨Z535,Z4080,Z535,Z535⟩,Z1341,Z2221,Z3166⟩,⟨(R u71 Z739 71),(R u93 Z1582 93),Z2434,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3902 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z935,(R (R Z1842 u44 44) u164 164),(R u84 Z2677 84)⟩,⟨⟨Z386,(R Z4005 u22 22),Z386,Z386⟩,(R u71 Z1169 71),Z2055,(R u120 Z2902 120)⟩,⟨⟨Z579,Z4102,Z579,Z579⟩,Z1387,(R Z2275 u124 124),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z773,(R u30 Z1609 30),(R Z2483 u110 110),Z3503⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3923,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1001 84),(R u37 Z1880 37),(R u101 Z2742 101)⟩,⟨⟨Z450,Z4024,Z450,Z450⟩,Z1222,(R u121 Z2106 121),(R u121 Z2937 121)⟩,⟨⟨Z632,Z4121,Z632,Z632⟩,(R u84 Z1437 84),Z2343,Z3300⟩,⟨Z797,(R u37 (R u1 Z1677 1) 37),(R u121 Z2529 121),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3701,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z845 65),Z1753,Z2594⟩,⟨⟨(R u7 Z316 7),Z3950,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u93 Z1058 93),(R u101 Z1932 101),(R u120 Z2795 120)⟩,⟨⟨Z512,Z4065,Z512,Z512⟩,(R u121 (R u93 Z1279 93) 121),Z2185,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z707 7),Z4153,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1558,Z2409,Z3376⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z903 84),Z1813,Z2642⟩,⟨⟨(R u7 Z342 7),Z3971,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1128 u94 94),Z2011,(R u120 Z2841 120)⟩,⟨⟨Z544,Z4085,Z544,Z544⟩,Z1358,Z2253,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z746 71),Z1586,Z2444,Z3446⟩⟩,⟨⟨⟨Z154,Z3906,Z154,Z154⟩,(R u84 Z944 84),Z1846,(R u120 Z2685 120)⟩,⟨⟨(R u1 Z396 1),(R Z4009 u22 22),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1175 71),Z2064,(R u120 Z2909 120)⟩,⟨⟨Z591,Z4106,Z591,Z591⟩,Z1391,(R Z2299 u173 173),Z3246⟩,⟨Z777,Z1642,(R Z2487 u110 110),Z3545⟩⟩,⟨⟨⟨Z284,Z3927,Z284,Z284⟩,(R u84 Z1007 84),(R u101 Z1890 101),Z2753⟩,⟨⟨Z454,Z4028,Z454,Z454⟩,(R u120 (R u84 Z1226 84) 120),Z2124,(R u121 Z2941 121)⟩,⟨⟨(R u93 Z644 93),Z4130,(R u93 Z644 93),(R u93 Z644 93)⟩,(R u93 Z1490 93),Z2347,(R u120 Z3310 120)⟩,⟨Z801,(R u101 (R u65 Z1703 65) 101),Z2547,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3746,(R u65 Z33 65),(R u65 Z33 65)⟩,Z864,Z1758,Z2606⟩,⟨⟨(R u71 Z321 71),Z3954,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1072 u69 69),(R u101 Z1938 101),Z2804⟩,⟨⟨Z520,Z4069,Z520,Z520⟩,(R u30 Z1294 30),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z716 7),Z4161,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1563,Z2415,Z3386⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3854,(R Z87 u74 74),(R Z87 u74 74)⟩,Z907,Z1819,Z2646⟩,⟨⟨(R u71 Z362 71),Z3975,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1146 7),(R Z2034 u56 56),(R u120 Z2886 120)⟩,⟨⟨Z551,Z4089,Z551,Z551⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2260,(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨Z754,(R u93 Z1591 93),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3472⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3913,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z950 84),Z1866,Z2700⟩,⟨⟨(R Z410 u137 137),(R Z4015 u22 22),(R Z410 u137 137),(R Z410 u137 137)⟩,(R u84 Z1209 84),(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨⟨(R Z596 u74 74),Z4113,(R Z596 u74 74),(R Z596 u74 74)⟩,(R u84 Z1422 84),Z2330,Z3260⟩,⟨Z785,(R Z1654 u94 94),(R u57 Z2497 57),Z3601⟩⟩,⟨⟨⟨Z290,Z3936,Z290,Z290⟩,(R u84 Z1011 84),(R u101 Z1896 101),(R (R Z2777 u22 22) u56 56)⟩,⟨⟨Z459,Z4035,Z459,Z459⟩,(R u57 Z1239 57),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u30 Z662 30),Z4135,(R u30 Z662 30),(R u30 Z662 30)⟩,(R (R u93 Z1496 93) u94 94),Z2354,Z3319⟩,⟨Z806,Z1724,Z2560,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z819 1),Z1732,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z296 u69 69),Z3942,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1021 84),Z1905,Z2786⟩,⟨⟨Z496,Z4040,Z496,Z496⟩,(R u121 Z1265 121),(R (R (R Z2166 u74 74) u110 110) u122 122),(R u121 Z3040 121)⟩,⟨⟨Z680,Z4142,Z680,Z680⟩,(R u30 Z1516 30),Z2389,Z3325⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z891 84),Z1763,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z331 71),Z3963,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1112,(R u37 (R u7 Z1971 7) 37),(R Z2829 u56 56)⟩,⟨⟨Z529,Z4074,Z529,Z529⟩,(R (R Z1338 u74 74) u122 122),Z2218,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R Z728 u143 143),(R Z1579 u29 29),Z2427,Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3897,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z917,Z1837,(R u60 Z2661 60)⟩,⟨⟨(R u71 Z368 71),(R Z4002 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1163 71),Z2052,(R u120 Z2896 120)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4099,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1381,(R Z2272 u124 124),Z3227⟩,⟨Z768,Z1598,Z2479,Z3496⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3920,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z997 84),(R u37 Z1873 37),(R Z2722 u181 181)⟩,⟨⟨Z443,Z4021,Z443,Z443⟩,(R u84 Z1219 84),(R u121 Z2096 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z626,Z4118,Z626,Z626⟩,(R u84 Z1431 84),Z2340,Z3294⟩,⟨Z794,Z1659,(R u121 Z2519 121),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z833 u145 145),Z1750,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z306 7),Z3947,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1053,(R u37 Z1910 37),(R u120 Z2792 120)⟩,⟨⟨Z503,Z4044,Z503,Z503⟩,(R u121 (R u93 Z1274 93) 121),Z2170,(R u57 Z3106 57)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4148,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,(R u30 (R (R Z1524 u22 22) u29 29) 30),Z2404,Z3352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,Z899,Z1788,Z2638⟩,⟨⟨(R u7 Z339 7),Z3968,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1125,(R u101 (R u71 Z1997 71) 101),(R u120 Z2836 120)⟩,⟨⟨Z538,Z4082,Z538,Z538⟩,Z1352,Z2222,(R u30 Z3167 30)⟩,⟨(R u71 Z740 71),(R u93 Z1583 93),Z2435,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3903,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z938 u20 20),(R (R Z1843 u44 44) u164 164),(R u120 Z2679 120)⟩,⟨⟨Z387,(R Z4006 u22 22),Z387,Z387⟩,(R u71 Z1171 71),(R u120 Z2056 120),(R u120 Z2906 120)⟩,⟨⟨Z580,Z4103,Z580,Z580⟩,Z1388,Z2276,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z774,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2484 u110 110),Z3505⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3924,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1002 84),(R u37 Z1885 37),(R u101 Z2745 101)⟩,⟨⟨Z451,Z4025,Z451,Z451⟩,(R u120 Z1223 120),(R u121 Z2109 121),(R u121 Z2938 121)⟩,⟨⟨(R u93 Z635 93),Z4123,(R u93 Z635 93),(R u93 Z635 93)⟩,(R Z1443 u124 124),Z2344,(R u120 Z3304 120)⟩,⟨Z798,(R u37 (R u1 Z1678 1) 37),(R u121 Z2532 121),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3703,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z849 65),Z1754,Z2600⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3951,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u93 Z1060 93),(R u101 Z1934 101),Z2797⟩,⟨⟨Z514,Z4066,Z514,Z514⟩,(R u121 (R u93 Z1280 93) 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z710 7),Z4156,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1559,Z2411,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z904 84),Z1814,Z2643⟩,⟨⟨(R u7 Z343 7),Z3972,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1129,Z2022,Z2843⟩,⟨⟨Z545,Z4086,Z545,Z545⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2254,(R (R Z3205 u110 110) u122 122)⟩,⟨(R u71 Z748 71),Z1588,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3449⟩⟩,⟨⟨⟨Z156,Z3909,Z156,Z156⟩,(R u84 Z945 84),Z1852,(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R u1 Z398 1),(R Z4010 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1177,(R u57 Z2067 57),(R u120 Z2910 120)⟩,⟨⟨(R Z593 u74 74),Z4107,(R Z593 u74 74),(R Z593 u74 74)⟩,Z1392,(R u101 Z2313 101),Z3251⟩,⟨Z778,Z1651,Z2488,Z3546⟩⟩,⟨⟨⟨Z285,Z3928,Z285,Z285⟩,(R u84 Z1008 84),(R u101 Z1891 101),Z2758⟩,⟨⟨Z455,Z4029,Z455,Z455⟩,(R u120 (R u84 Z1227 84) 120),Z2126,(R u121 Z2942 121)⟩,⟨⟨(R Z647 u69 69),Z4131,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u93 Z1493 93),Z2348,(R Z3313 u124 124)⟩,⟨Z802,(R u101 (R u65 Z1704 65) 101),Z2548,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3750,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z873,Z1759,Z2607⟩,⟨⟨(R u71 Z322 71),Z3955,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1105,(R u101 Z1941 101),Z2806⟩,⟨⟨Z522,Z4070,Z522,Z522⟩,(R u30 Z1305 30),Z2201,(R u121 (R u93 Z3138 93) 121)⟩,⟨⟨(R u7 Z720 7),Z4167,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1571,Z2418,Z3388⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,Z908,Z1822,Z2647⟩,⟨⟨(R u71 Z364 71),Z3978,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1148 7),Z2048,(R u120 Z2887 120)⟩,⟨⟨Z557,Z4090,Z557,Z557⟩,(R (R Z1367 u59 59) u155 155),Z2262,(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨Z758,(R u93 Z1592 93),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3488⟩⟩,⟨⟨⟨Z178,Z3914,Z178,Z178⟩,(R u84 Z952 84),Z1867,(R u37 Z2703 37)⟩,⟨⟨(R u65 Z424 65),(R Z4016 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1210,(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨⟨Z597,Z4114,Z597,Z597⟩,Z1423,Z2332,Z3261⟩,⟨Z787,(R Z1655 u94 94),(R u57 Z2499 57),Z3602⟩⟩,⟨⟨⟨Z291,Z3937,Z291,Z291⟩,(R u84 Z1017 84),(R u101 Z1898 101),(R u120 Z2780 120)⟩,⟨⟨Z460,Z4036,Z460,Z460⟩,(R u57 Z1244 57),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨⟨(R u30 Z664 30),Z4138,(R u30 Z664 30),(R u30 Z664 30)⟩,(R (R u93 Z1497 93) u94 94),Z2382,Z3321⟩,⟨Z808,Z1726,(R (R Z2562 u58 58) u178 178),Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3666,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u1 Z821 1),Z1734,Z2586⟩,⟨⟨(R Z298 u69 69),Z3943,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z1022 84),(R u37 Z1906 37),Z2788⟩,⟨⟨Z497,Z4041,Z497,Z497⟩,(R u121 (R u93 Z1268 93) 121),(R (R Z2167 u74 74) u122 122),(R u121 Z3041 121)⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4145,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,(R u30 Z1519 30),Z2392,Z3327⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z892 84),Z1765,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z332 71),Z3965,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1121,(R u37 (R u7 Z1973 7) 37),(R Z2830 u56 56)⟩,⟨⟨Z531,Z4077,Z531,Z531⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2219,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u71 Z733 71),(R u93 Z1580 93),Z2430,Z3420⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3898,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z928,(R (R Z1839 u44 44) u164 164),(R u120 Z2674 120)⟩,⟨⟨(R u71 Z369 71),(R Z4003 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1165 71),(R u120 Z2053 120),(R u120 Z2899 120)⟩,⟨⟨Z577,Z4100,Z577,Z577⟩,Z1384,(R Z2273 u124 124),Z3231⟩,⟨Z770,Z1604,Z2480,Z3500⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3921,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z999 84),(R u37 Z1875 37),(R u101 Z2729 101)⟩,⟨⟨Z444,Z4022,Z444,Z444⟩,(R u84 Z1220 84),(R u121 Z2100 121),(R u121 Z2935 121)⟩,⟨⟨(R u93 Z628 93),Z4119,(R u93 Z628 93),(R u93 Z628 93)⟩,Z1432,Z2341,(R u120 Z3298 120)⟩,⟨Z795,(R u37 (R u1 Z1666 1) 37),(R u121 Z2523 121),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z840 65),Z1751,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z314 7),Z3948,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u93 Z1054 93),(R u37 Z1911 37),(R u120 Z2793 120)⟩,⟨⟨Z505,Z4048,Z505,Z505⟩,(R u121 Z1276 121),Z2181,(R u57 Z3110 57)⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4151,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,(R u30 (R (R Z1525 u22 22) u29 29) 30),Z2406,Z3353⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z901 84),Z1791,Z2639⟩,⟨⟨(R u7 Z340 7),Z3969,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1126 u94 94),(R u101 (R u71 Z1999 71) 101),(R u120 Z2837 120)⟩,⟨⟨Z540,Z4083,Z540,Z540⟩,Z1353,Z2250,(R u30 Z3168 30)⟩,⟨(R u71 Z742 71),Z1584,Z2437,Z3430⟩⟩,⟨⟨⟨Z141,Z3904,Z141,Z141⟩,(R Z940 u20 20),(R (R Z1844 u44 44) u164 164),(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R u1 Z389 1),(R Z4007 u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1172 71),(R u120 Z2057 120),(R u120 Z2907 120)⟩,⟨⟨Z581,Z4104,Z581,Z581⟩,Z1389,(R u37 Z2278 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z775,Z1639,(R Z2485 u110 110),Z3506⟩⟩,⟨⟨⟨Z189,Z3925,Z189,Z189⟩,(R u84 Z1004 84),(R u37 (R Z1888 u5 5) 37),(R u101 Z2746 101)⟩,⟨⟨Z452,Z4026,Z452,Z452⟩,(R u120 Z1224 120),Z2117,(R u121 Z2939 121)⟩,⟨⟨(R u93 Z637 93),Z4128,(R u93 Z637 93),(R u93 Z637 93)⟩,(R u93 Z1487 93),Z2345,(R u120 Z3305 120)⟩,⟨Z799,(R u101 (R u65 Z1692 65) 101),Z2541,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3706,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z851 65),Z1755,Z2601⟩,⟨⟨(R u71 Z319 71),Z3952,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u93 Z1064 93),(R u101 Z1935 101),Z2798⟩,⟨⟨Z515,Z4067,Z515,Z515⟩,Z1288,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z713 7),Z4157,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1560,Z2412,Z3384⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z905 84),Z1817,Z2644⟩,⟨⟨(R u7 Z344 7),Z3973,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1135 7),Z2026,Z2850⟩,⟨⟨Z546,Z4087,Z546,Z546⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2256,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u71 Z749 71),Z1589,(R (R Z2457 u44 44) u176 176),Z3469⟩⟩,⟨⟨⟨Z159,Z3910,Z159,Z159⟩,(R u84 Z947 84),Z1858,(R u84 Z2689 84)⟩,⟨⟨(R u1 Z401 1),(R Z4011 u22 22),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1182,(R u57 Z2070 57),(R u120 Z2911 120)⟩,⟨⟨(R Z594 u74 74),Z4108,(R Z594 u74 74),(R Z594 u74 74)⟩,Z1393,(R u101 Z2317 101),Z3258⟩,⟨Z779,Z1652,(R u57 Z2490 57),Z3551⟩⟩,⟨⟨⟨Z287,Z3930,Z287,Z287⟩,(R u84 Z1009 84),(R u101 Z1892 101),Z2770⟩,⟨⟨Z456,Z4032,Z456,Z456⟩,(R u120 Z1228 120),Z2135,(R u121 Z2943 121)⟩,⟨⟨Z652,Z4132,Z652,Z652⟩,(R (R u93 Z1494 93) u94 94),Z2351,Z3317⟩,⟨Z803,Z1712,Z2551,Z3644⟩⟩⟩,⟨⟨⟨⟨Z35,Z3752,Z35,Z35⟩,Z884,Z1760,Z2613⟩,⟨⟨(R u71 Z327 71),Z3958,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1106,(R Z1957 u110 110),Z2817⟩,⟨⟨Z523,Z4071,Z523,Z523⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2202,(R u121 Z3142 121)⟩,⟨(R u7 Z722 7),Z1572,Z2420,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z909,Z1825,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z365 71),Z3979,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1149 7),(R u120 Z2049 120),(R u120 Z2890 120)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4091,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1369,Z2264,Z3211⟩,⟨Z759,(R u93 Z1594 93),Z2469,Z3491⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3916,(R u84 Z179 84),(R u84 Z179 84)⟩,Z958,Z1868,(R u37 Z2706 37)⟩,⟨⟨(R u65 Z430 65),Z4017,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u84 Z1213 84),(R u57 Z2083 57),(R u57 Z2926 57)⟩,⟨⟨(R Z598 u74 74),Z4115,(R Z598 u74 74),(R Z598 u74 74)⟩,(R u84 Z1425 84),Z2333,Z3262⟩,⟨Z788,(R Z1656 u94 94),(R u57 Z2506 57),Z3603⟩⟩,⟨⟨⟨Z292,Z3938,Z292,Z292⟩,(R u84 Z1018 84),(R u101 Z1899 101),(R u120 Z2781 120)⟩,⟨⟨Z461,Z4037,Z461,Z461⟩,(R u57 Z1245 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨⟨(R u30 Z668 30),Z4139,(R u30 Z668 30),(R u30 Z668 30)⟩,(R (R u93 Z1498 93) u94 94),Z2383,Z3322⟩,⟨Z809,Z1727,(R (R Z2563 u58 58) u178 178),Z3651⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
