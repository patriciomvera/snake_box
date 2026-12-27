import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (lf 17314627618) (lf 132503030833321) (lf 1843297) (lf 1597592)) (node (lf 87421443301523) (lf 96114251527134608588390430) (lf 68727060930667) (lf 14228602938)) (node (lf 2751766563) (lf 8486466157489704943750) (lf 8892402629997261095088) (lf 15034122336)) (node (lf 129204361732267) (lf 8265082710607389065360) (lf 3309863) (lf 129204361732267))) (node (node (lf 882795696314450053) (lf 1499191) (lf 55531981545509) (lf 11274838056)) (node (lf 6241394715) (lf 9371810785588751483038) (lf 110016824868412175078228012) (lf 125357211287616)) (node (lf 1026915284316102818) (lf 1794255) (lf 1794235) (lf 139653010145376)) (node (lf 8707709976289488437388) (lf 14430150809) (lf 3195211) (lf 8707709976289488437388))) (node (node (lf 7379382255801213173892) (lf 101717107875993) (lf 60480052543526) (lf 13087637548)) (node (lf 14966595743) (lf 869298094524989600) (lf 139104127393965) (lf 15435874371)) (node (lf 127005875364007) (lf 15906480325) (lf 17114718399) (lf 127005875364007)) (node (lf 16040452267) (lf 8389369947) (lf 3244399) (lf 16040452267))) (node (node (lf 3288473609) (lf 35738356244511) (lf 132506789388457) (lf 12214460470)) (node (lf 106113677861009) (lf 125907571875973) (lf 140203907735783) (lf 139651399532616)) (node (lf 97318121808009) (lf 53331750395977) (lf 3227913) (lf 97318121808009)) (node (lf 62125695672337) (lf 53332690034719) (lf 1105999) (lf 62125695672337)))) (node (node (node (lf 1597573) (lf 106114751733905) (lf 53332488618016) (lf 1736856)) (node (lf 100615985488019) (lf 106115691405471) (lf 68726792478765) (lf 126456320278586)) (node (lf 3020234789) (lf 43985364631620) (lf 811091) (lf 16913170556)) (node (lf 1417261) (lf 14765695172) (lf 3309873) (lf 1417261))) (node (node (lf 1630343) (lf 34088551858214) (lf 55531914428452) (lf 14228455464)) (node (lf 2214846491) (lf 4362584096) (lf 139104127639781) (lf 139650862661696)) (node (lf 1368103) (lf 1679437) (lf 1024092) (lf 139653278580836)) (node (lf 4228259887) (lf 15101239449) (lf 3342667) (lf 4228259887))) (node (node (lf 1216014783430770704) (lf 34088820293658) (lf 130857454854342) (lf 117659287601196)) (node (lf 14966841503) (lf 680003) (lf 62129856929895) (lf 16912449603)) (node (lf 1384489) (lf 15906480269) (lf 3187075) (lf 1384489)) (node (lf 8781505959783715651750) (lf 8389369933) (lf 3252619) (lf 8781505959783715651750))) (node (node (lf 5436219409) (lf 69823350956087) (lf 1080992019110232232) (lf 123157516910646)) (node (lf 1008894837821472912) (lf 125908377182341) (lf 8855513644349823500462) (lf 14362992726)) (node (lf 6789194545579406164104) (lf 53331750363153) (lf 3260687) (lf 6789194545579406164104)) (node (lf 62126769446929) (lf 69825364451415) (lf 15033491552) (lf 62126769446929)))) (node (node (node (lf 1597587) (lf 7084346957107568115856) (lf 1013431976714698912) (lf 15436284006)) (node (lf 10268893321) (lf 140200686117047) (lf 68727060930637) (lf 12885450816)) (node (lf 10773348923201055662114) (lf 8560226109437932765320) (lf 2089213) (lf 126458199326806)) (node (lf 216197523944275980) (lf 52232641372183) (lf 3350935) (lf 216197523944275980))) (node (node (lf 145140366835721) (lf 855785096552431766) (lf 129757943210148) (lf 126455112319016)) (node (lf 2080595991) (lf 106115691421857) (lf 132507057823949) (lf 1736771)) (node (lf 56628540203047) (lf 6241755205) (lf 139104127525053) (lf 138554572243056)) (node (lf 7449468971) (lf 6376104027) (lf 3244383) (lf 7449468971))) (node (node (lf 1695889) (lf 139101174472891) (lf 130857387475110) (lf 131952938975276)) (node (lf 53330676293663) (lf 1613893) (lf 69826572574767) (lf 13893173320)) (node (lf 26391030841380) (lf 647239) (lf 3252619) (lf 26391030841380)) (node (lf 62125695688749) (lf 123709890928845) (lf 11275395112) (lf 62125695688749))) (node (node (lf 14026940553) (lf 34638576148511) (lf 7315742763) (lf 138550679928886)) (node (lf 6644080675) (lf 1630279) (lf 62129856946225) (lf 15435874383)) (node (lf 8560118009301034123400) (lf 123709085556937) (lf 3211543) (lf 8560118009301034123400)) (node (lf 97318524526761) (lf 140202833862875) (lf 16912539772) (lf 97318524526761)))) (node (node (node (lf 13221568645) (lf 3959873587) (lf 7181492323) (lf 94569274638376)) (node (lf 3959676955) (lf 105015911309471) (lf 68726792429613) (lf 13893107776)) (node (lf 125905692598437) (lf 1695949) (lf 2089195) (lf 125359358771296)) (node (lf 130304812884109) (lf 51682885550102) (lf 3211591) (lf 130304812884109))) (node (node (lf 92919001391241) (lf 855785096552431766) (lf 1062977070777794724) (lf 100067101294636)) (node (lf 6375596055) (lf 869299194305118384) (lf 132507057627309) (lf 15033172035)) (node (lf 100617059377319) (lf 14832771277) (lf 8523726942) (lf 100617059377319)) (node (lf 11879702699) (lf 1794203) (lf 3195245) (lf 11879702699))) (node (node (lf 1695919) (lf 138551150198956) (lf 132506789404873) (lf 105565330604086)) (node (lf 53330676293649) (lf 117111747322053) (lf 110621361578709332567638062) (lf 125357748158536)) (node (lf 92919941079177) (lf 1695943) (lf 3326211) (lf 92919941079177)) (node (lf 26941055115281) (lf 1008927827197329612) (lf 12886007872) (lf 26941055115281))) (node (node (lf 1237015) (lf 69823216672815) (lf 1941739) (lf 13087752250)) (node (lf 11476967587) (lf 12027736550504854511682) (lf 62129655382064) (lf 16913129596)) (node (lf 32438613270563) (lf 132506252353737) (lf 3178789) (lf 32438613270563)) (node (lf 132503030849705) (lf 140202699579551) (lf 12215058486) (lf 132503030849705))))) (node (node (node (node (lf 1106053) (lf 106114751766673) (lf 53332622934096) (lf 13423018056)) (node (lf 100615582834835) (lf 96114251522628260181950494) (lf 62129722712109) (lf 117660227125306)) (node (lf 3020202019) (lf 1646665) (lf 1085498367919390896) (lf 15302557796)) (node (lf 102815948431523) (lf 6107619411) (lf 3326247) (lf 102815948431523))) (node (node (lf 1122439) (lf 34638307680279) (lf 59930162274341) (lf 109962437656616)) (node (lf 761883) (lf 1581121) (lf 132507057873125) (lf 126456722931776)) (node (lf 1026913085091496068) (lf 1925327) (lf 2072701) (lf 126459138850916)) (node (lf 1433647) (lf 15101255833) (lf 3244363) (lf 1433647))) (node (node (lf 95117487743109) (lf 106115288604825) (lf 56631426072614) (lf 109962706092076)) (node (lf 12819095707) (lf 1597507) (lf 9298240007368015970476) (lf 15436636262)) (node (lf 6715398561535624495238) (lf 13758931085) (lf 140203773386943) (lf 6715398561535624495238)) (node (lf 12819226791) (lf 68725987057741) (lf 3285391) (lf 12819226791))) (node (node (lf 5435957257) (lf 69823350956091) (lf 128108474212521) (lf 13893025846)) (node (lf 123705863905425) (lf 125908377247941) (lf 132507192058031) (lf 1736783)) (node (lf 128104984289445) (lf 62127843418185) (lf 3162383) (lf 128104984289445)) (node (lf 35737416572945) (lf 69825498701911) (lf 1695879) (lf 35737416572945)))) (node (node (node (lf 1204359) (lf 132504104607913) (lf 15101321377) (lf 14362542166)) (node (lf 118209782145171) (lf 140200686117051) (lf 68727060930661) (lf 131953878499386)) (node (lf 55528357437477) (lf 40136872591368) (lf 811059) (lf 17047388286)) (node (lf 26941055131685) (lf 1761367) (lf 3326257) (lf 26941055131685))) (node (node (lf 1122313) (lf 34088551858198) (lf 59380406452260) (lf 117659019165736)) (node (lf 2214846487) (lf 4362469408) (lf 130307900350637) (lf 13422362691)) (node (lf 30239724216359) (lf 5436448837) (lf 8389492828) (lf 131956831289446)) (node (lf 7449485359) (lf 14295834777) (lf 3178833) (lf 7449485359))) (node (node (lf 1187975) (lf 34088820228122) (lf 130857454854310) (lf 123156845821996)) (node (lf 1318945) (lf 811075) (lf 69826572574827) (lf 16913031292)) (node (lf 26940786663461) (lf 8707854109071898083468) (lf 3195139) (lf 26940786663461)) (node (lf 1450033) (lf 123709890978005) (lf 3187075) (lf 1450033))) (node (node (lf 11879456909) (lf 69823350956079) (lf 1925227) (lf 125356540198966)) (node (lf 1335331) (lf 7822338331541218279556) (lf 9372026984762365821102) (lf 15033172047)) (node (lf 8560118009301034123428) (lf 62127843385361) (lf 3293455) (lf 8560118009301034123428)) (node (lf 91880723694654925561987088) (lf 52232909938719) (lf 15301927012) (lf 91880723694654925561987088)))) (node (node (node (lf 1597603) (lf 450611) (lf 6913040483) (lf 16107372656)) (node (lf 10805780617) (lf 140200686117039) (lf 68727060930605) (lf 13087801408)) (node (lf 95119098552483) (lf 876621) (lf 2072811) (lf 131955757547606)) (node (lf 486415151055323172) (lf 51682885648454) (lf 3178821) (lf 486415151055323172))) (node (node (lf 92918464454789) (lf 104465954168998) (lf 1062977070777794724) (lf 131952670539816)) (node (lf 4228112411) (lf 106115557171361) (lf 132507057823917) (lf 1736899)) (node (lf 10846928735012546469922) (lf 7315497029) (lf 139104060407996) (lf 139654083887216)) (node (lf 4228243495) (lf 6241869907) (lf 3277151) (lf 4228243495))) (node (node (lf 1302663) (lf 139100906021037) (lf 132506789404901) (lf 138550008840236)) (node (lf 4362346513) (lf 55530505183301) (lf 69826438324327) (lf 14228717640)) (node (lf 22542538801160) (lf 778319) (lf 3260675) (lf 22542538801160)) (node (lf 35737416622121) (lf 139103322218709) (lf 11543830572) (lf 35737416622121))) (node (node (lf 14027202705) (lf 69823216705591) (lf 7449960547) (lf 139650191573046)) (node (lf 2886000675) (lf 56630687899719) (lf 62129789829200) (lf 15436734566)) (node (lf 8560118009301034107016) (lf 132505178579145) (lf 3227927) (lf 8560118009301034107016)) (node (lf 106114751783085) (lf 123710025195679) (lf 17046757502) (lf 106114751783085)))) (node (node (node (lf 11074117765) (lf 3959840803) (lf 6913024035) (lf 100066832859176)) (node (lf 102815008776339) (lf 140200551866551) (lf 59930162339885) (lf 14228652096)) (node (lf 125905424130181) (lf 1679555) (lf 2089179) (lf 126458870415456)) (node (lf 8707709976289488486564) (lf 122060220711062) (lf 3227975) (lf 8707709976289488486564))) (node (node (lf 110511187435657) (lf 104465886920854) (lf 1892455) (lf 102266124582956)) (node (lf 6375858207) (lf 869299194305118368) (lf 139104127590605) (lf 15033983072)) (node (lf 127005338443943) (lf 15906513101) (lf 8523726910) (lf 127005338443943)) (node (lf 11879702695) (lf 1810525) (lf 3309933) (lf 11879702695))) (node (node (lf 927837191354318982) (lf 1564735) (lf 132506789404841) (lf 12214362166)) (node (lf 106113677910169) (lf 125907840344261) (lf 110621361574202983892762670) (lf 126457259802696)) (node (lf 128104447402149) (lf 1827023) (lf 3350935) (lf 128104447402149)) (node (lf 62125695672361) (lf 1826911) (lf 1105987) (lf 62125695672361))) (node (node (lf 47832447049751) (lf 69823216672799) (lf 1958123) (lf 109963645616186)) (node (lf 11476983971) (lf 127008023060679) (lf 132506789224625) (lf 17046683727)) (node (lf 58827831877675) (lf 132505178546321) (lf 3227941) (lf 58827831877675)) (node (lf 132504104607919) (lf 8265145767599913156766) (lf 12483493946) (lf 132504104607919))))) (node (node (node (node (lf 1204357) (lf 132504104607917) (lf 53332622934048) (lf 1245263)) (node (lf 100615985504407) (lf 106115691405495) (lf 68726792478821) (lf 123157785346106)) (node (lf 55528357404707) (lf 44535120453701) (lf 1085498367650955440) (lf 15436775526)) (node (lf 1053944579064430763) (lf 1522266157846519874) (lf 3309867) (lf 1053944579064430763))) (node (node (lf 1237127) (lf 30239992635415) (lf 59380406698052) (lf 11274936360)) (node (lf 270349) (lf 35738356162593) (lf 139104396091627) (lf 131954281152576)) (node (lf 1026915284114751620) (lf 1925315) (lf 8389492828) (lf 131956697071716)) (node (lf 3288719403) (lf 14430052505) (lf 3260747) (lf 3288719403))) (node (node (lf 112159850864772) (lf 101717040758936) (lf 60480052314150) (lf 13892943916)) (node (lf 12819095703) (lf 565315) (lf 9298226494919463764140) (lf 16107044931)) (node (lf 8486285992611741450374) (lf 15906611405) (lf 140203706269886) (lf 8486285992611741450374)) (node (lf 16040452263) (lf 6510321741) (lf 3309935) (lf 16040452263))) (node (node (lf 3288604689) (lf 35738356211759) (lf 132506789159081) (lf 14228570166)) (node (lf 123708011454617) (lf 117111747289221) (lf 140203907735727) (lf 1736911)) (node (lf 128104447385737) (lf 62128917192781) (lf 3211535) (lf 128104447385737)) (node (lf 62126769446953) (lf 53332690001951) (lf 1736839) (lf 62126769446953)))) (node (node (node (lf 1335431) (lf 132503030800529) (lf 123710025113761) (lf 15033630816)) (node (lf 88520954929289) (lf 106115691372719) (lf 62129722662989) (lf 138550948364346)) (node (lf 6778331173) (lf 43985364631560) (lf 679987) (lf 123159664394326)) (node (lf 59926403964965) (lf 52232641470487) (lf 3244351) (lf 59926403964965))) (node (node (lf 40134926016521) (lf 30239925518358) (lf 130307766132933) (lf 123156577386536)) (node (lf 4228128799) (lf 106115691421881) (lf 139104127639725) (lf 13423370312)) (node (lf 56628540153895) (lf 6241787981) (lf 8389492828) (lf 138553901154406)) (node (lf 3154468903) (lf 15101141145) (lf 3211601) (lf 3154468903))) (node (node (lf 1302673) (lf 32438948806682) (lf 1071984270166769830) (lf 125355869110316)) (node (lf 4362346527) (lf 1614019) (lf 69826572574823) (lf 17046683715)) (node (lf 22542605918217) (lf 1695823) (lf 3219847) (lf 22542605918217)) (node (lf 26941189365801) (lf 139103322218715) (lf 3219847) (lf 26941189365801))) (node (node (lf 14026940557) (lf 69823350956063) (lf 7449976939) (lf 126456051843126)) (node (lf 2617548835) (lf 8412634141899923931268) (lf 9372022478413690945710) (lf 15034081376)) (node (lf 8560081976655523119240) (lf 62128917192721) (lf 3326223) (lf 8560081976655523119240)) (node (lf 91882494582086001678942224) (lf 69825364418591) (lf 15436144742) (lf 91882494582086001678942224)))) (node (node (node (lf 873787397950718084) (lf 483379) (lf 7181475939) (lf 16912679036)) (node (lf 828750302635278472) (lf 140200686117023) (lf 62129722466349) (lf 109964048269376)) (node (lf 125905424130211) (lf 876635) (lf 2072795) (lf 138552827412566)) (node (lf 103915728511117) (lf 51682885648406) (lf 3227973) (lf 103915728511117))) (node (node (lf 92919001325701) (lf 104465954168982) (lf 127558718357668) (lf 138549740404776)) (node (lf 6375596059) (lf 106115557105825) (lf 139104396091597) (lf 14362001475)) (node (lf 10847144907794660253730) (lf 7315628109) (lf 2089087) (lf 139654889193596)) (node (lf 7449468967) (lf 6241869851) (lf 3318163) (lf 7449468967))) (node (node (lf 1433735) (lf 139101174472877) (lf 128108608659657) (lf 139649520484396)) (node (lf 6509830161) (lf 1459208065542299714) (lf 69826438291503) (lf 117661166649416)) (node (lf 26391030841352) (lf 909391) (lf 3285391) (lf 26391030841352)) (node (lf 62126769446959) (lf 139103322218701) (lf 12214919222) (lf 62126769446959))) (node (node (lf 7674638256168252833928) (lf 69823216705583) (lf 7449960491) (lf 105565599039546)) (node (lf 3422871587) (lf 12027664488512367419458) (lf 62129789829168) (lf 16107823216)) (node (lf 1400875) (lf 132506252353741) (lf 3277079) (lf 1400875)) (node (lf 132503030849709) (lf 140202833862871) (lf 11275534376) (lf 132503030849709)))) (node (node (node (lf 13221601413) (lf 417829) (lf 1876069) (lf 102265856147496)) (node (lf 119859250970779) (lf 140200551833775) (lf 68726792233005) (lf 117660629778496)) (node (lf 125905692565637) (lf 1794253) (lf 2089147) (lf 131956428636256)) (node (lf 8707655931444491223180) (lf 15101255893) (lf 3342663) (lf 8707655931444491223180))) (node (node (lf 110512261177481) (lf 106115288719529) (lf 61029808365639) (lf 105564659515436)) (node (lf 10805829783) (lf 869299194305052832) (lf 139104127590573) (lf 15301640259)) (node (lf 127005875314855) (lf 14027432077) (lf 8523595838) (lf 127005875314855)) (node (lf 11745452199) (lf 68725987057755) (lf 3162479) (lf 11745452199))) (node (node (lf 1187857) (lf 35738356244535) (lf 128108608430249) (lf 13087719478)) (node (lf 123705863954585) (lf 125908377215173) (lf 132507192090855) (lf 131954818023496)) (node (lf 97318121824393) (lf 1958095) (lf 3178761) (lf 97318121824393)) (node (lf 35737416605713) (lf 53332690034775) (lf 1597575) (lf 35737416605713))) (node (node (lf 152835740385303) (lf 96111964126363120197550110) (lf 1941613) (lf 12482895930)) (node (lf 93469629776035) (lf 7896134315035445444742) (lf 1085498367919587536) (lf 17047347326)) (node (lf 10994736874783114616866) (lf 132506252353681) (lf 3211559) (lf 10994736874783114616866)) (node (lf 106114751766697) (lf 9371954918371161129118) (lf 12886147136) (lf 106114751766697))))) (node (node (node (node (lf 1335429) (lf 132503030833297) (lf 53332622835744) (lf 1695896)) (node (lf 118209782161559) (lf 106115691405487) (lf 59930565189677) (lf 125356808634426)) (node (lf 6778298403) (lf 40136939708425) (lf 1085497268139327664) (lf 16107864176)) (node (lf 1053944579064422562) (lf 14832804037) (lf 3178801) (lf 1053944579064422562))) (node (node (lf 1368199) (lf 34638307581975) (lf 59380406698020) (lf 13892911144)) (node (lf 761889) (lf 4362584112) (lf 132507057873069) (lf 138551351017536)) (node (lf 1026915284316102788) (lf 1053962173398220994) (lf 1024108) (lf 138553766936676)) (node (lf 3288719399) (lf 15101239497) (lf 3293515) (lf 3288719399))) (node (node (lf 112161729912964) (lf 34088820293674) (lf 128108608413863) (lf 14228488236)) (node (lf 14966579351) (lf 581699) (lf 1957999) (lf 16107724912)) (node (lf 8486322024707295297670) (lf 14832738445) (lf 3162371) (lf 8486322024707295297670)) (node (lf 16040583343) (lf 8389402717) (lf 3342703) (lf 16040583343))) (node (node (lf 5436088337) (lf 35738356211743) (lf 1080992019110461640) (lf 117659958689846)) (node (lf 123708011454609) (lf 125907840311429) (lf 140203773485287) (lf 14362001487)) (node (lf 128105521160329) (lf 62128917192777) (lf 3244303) (lf 128105521160329)) (node (lf 62125695639569) (lf 69825498701855) (lf 14362402902) (lf 62125695639569)))) (node (node (node (lf 1335443) (lf 132504104607889) (lf 15101206689) (lf 15302066276)) (node (lf 10805780631) (lf 106115691372703) (lf 62129722662957) (lf 139650460008506)) (node (lf 6778363941) (lf 43985364615176) (lf 6577340466) (lf 125358687682646)) (node (lf 59926672416805) (lf 47834326425623) (lf 3277119) (lf 59926672416805))) (node (node (lf 145138219352073) (lf 105015642742935) (lf 129757943210180) (lf 125355600674856)) (node (lf 6375612447) (lf 106115691421873) (lf 139104396091621) (lf 1695811)) (node (lf 56628540137507) (lf 7315529805) (lf 16980484317) (lf 139653412798566)) (node (lf 4228243499) (lf 123159665344712) (lf 3277139) (lf 4228243499))) (node (node (lf 1433745) (lf 106115557187757) (lf 127558852591782) (lf 126455380754476)) (node (lf 6509830175) (lf 1630403) (lf 62129856897071) (lf 17047249022)) (node (lf 26940786647049) (lf 663631) (lf 3227907) (lf 26940786647049)) (node (lf 35737416622125) (lf 139103053766869) (lf 1245319) (lf 35737416622125))) (node (node (lf 11879456905) (lf 34638576148527) (lf 7315742819) (lf 131953610063926)) (node (lf 2885984291) (lf 8412670172895966150788) (lf 1974385) (lf 15302516836)) (node (lf 8560118005452542083208) (lf 101553901350691461298487312) (lf 3162391) (lf 8560118005452542083208)) (node (lf 91882494649641645491159056) (lf 105784551419033653416149022) (lf 16107233392) (lf 91882494649641645491159056)))) (node (node (node (lf 11074084997) (lf 417827) (lf 6778806307) (lf 17046896766)) (node (lf 1269787) (lf 105015911309487) (lf 68726792429645) (lf 12885549120)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 2072763) (lf 139652339056726)) (node (lf 103915460010125) (lf 47834259308566) (lf 3342661) (lf 103915460010125))) (node (node (lf 110512261111941) (lf 101167352037526) (lf 129757741613220) (lf 139649252048936)) (node (lf 4228112407) (lf 7121298999747529801888) (lf 139104396091565) (lf 14362894422)) (node (lf 100616656707747) (lf 14027432133) (lf 69826438225983) (lf 100616656707747)) (node (lf 7449600047) (lf 1827035) (lf 3342687) (lf 7449600047))) (node (node (lf 1433759) (lf 105565801365676) (lf 128108608659625) (lf 102266795671606)) (node (lf 6510092321) (lf 1459221259950268482) (lf 110620845065368920025317422) (lf 123158724870216)) (node (lf 26391030824968) (lf 1712335) (lf 3293443) (lf 26391030824968)) (node (lf 35737416605737) (lf 139103053717709) (lf 12483354682) (lf 35737416605737))) (node (node (lf 10335994003) (lf 69823216705567) (lf 16040960235) (lf 12482797626)) (node (lf 11208532131) (lf 12027736546106405347394) (lf 62129789599792) (lf 16912449615)) (node (lf 32438747504683) (lf 132505178579089) (lf 3326231) (lf 32438747504683)) (node (lf 106114751783081) (lf 140202833862815) (lf 11543969836) (lf 106114751783081)))) (node (node (node (lf 13221798021) (lf 409636) (lf 59930162520101) (lf 105564391079976)) (node (lf 270363) (lf 140200551833759) (lf 110016382146554406048989228) (lf 123158187999296)) (node (lf 774711505958748292) (lf 1925325) (lf 1925307) (lf 138553498501216)) (node (lf 8707709976289488486540) (lf 14430150857) (lf 3162443) (lf 8707709976289488486540))) (node (node (lf 110512261243017) (lf 106115288719513) (lf 60480052543558) (lf 11543273516)) (node (lf 12819112095) (lf 869299194036617376) (lf 130307497500845) (lf 15302418532)) (node (lf 127005875298467) (lf 14832738501) (lf 69826371108926) (lf 127005875298467)) (node (lf 12819226795) (lf 6510321755) (lf 3211631) (lf 12819226795))) (node (node (lf 2214731785) (lf 35738356244527) (lf 132506789388489) (lf 109963377180726)) (node (lf 123708011454623) (lf 117111478853765) (lf 140203907735787) (lf 138551887888456)) (node (lf 101716168335497) (lf 1712209) (lf 3211529) (lf 101716168335497)) (node (lf 62126769446957) (lf 69825498701915) (lf 13422878792) (lf 62126769446957))) (node (node (lf 152837887868951) (lf 96114251527134608856825886) (lf 62129722712165) (lf 13893058618)) (node (lf 1351717) (lf 8486430125394151096454) (lf 1085498367919587504) (lf 14363033686)) (node (lf 102816082665643) (lf 8855446076609906966728) (lf 3227943) (lf 102816082665643)) (node (lf 97318390276241) (lf 9371950412022486253726) (lf 1245251) (lf 97318390276241))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb0e161801486370c6c00a42cd859a00522c5c5910b15160e2c885828aef16442bb43178b6a0c5a024c5b5009100062da80008aa7170c2a9457f8b9215fa2bdc5c90af515ce2e485728b3717242cd45a78b9a1eb22b5c5cd0b71158e2e585628acf172c2de43858b5e0e1218bc5a7062d01262b580488ac7158c02445578ace0122000c5570001154e2a980008f3709043cd47db80121f6a2d0c3550b41202e165880a8f470b343d1476384861d8a3ddc46510411ed616787ba8f3308643da478188c21e623acc23d0f010e16164838489b30d5426c44d786aa135a26dc35509b50fbe1a983ee85af0b1416b42d5858a0b521b7c34f06dd0bae16682ea8083008c020438186ae0e021bfc35706fd06f60de8758828b009c0a244e986ba13a20a1c0270285051e013814687fb0d6c1fe42ed859a0bb2275c35d09d50ffe1ad83fe87f70d6c1fd4301859e0c0217ec2cf05f913b61ae84ec85ff0b3c17f485d899a163e209844085f70bec22445698ad201222a5c0010a9615c213ec58f04f915e628584268a8f000408885470b9615e242dc20703ea016a2d0c31709ae16842e685be90b30d141a3819e90af04e41194855804a009c11848238cfe208a429c5f5021a183a428c339068a140a427c4b3087121361f683e90edd212e2018305072510ce25984329093131c27f4847825208a22a4c5490b25163e2c780488ad3170c2b4484586da079c27b4843821a1932420c2130fad20fe342868f07c61a0a41ec4b90a050bbe16682ee9077096c15e483984860b0241bc2130ea910ce08c84328f3708d411980850f3520d604180949067096c418c4c70a7520be147828d00b520b608781090c5d1dfe109875c853f08243bf429d853a0a7c02d482b807201d2414c35d06ae1412413c36709f11f3601b87cc904b082c15f48238bae016a410c20d103f00f40b8481d87060f741c9481b85aa164c40cc5cb0a8e00022cac5c90b29205e0d384f48ac317242b0481589c211223c1c23d0f05204e0fe82b890230f1c29445a98b520c5a407c2130459057e11a815f0475153e2e487530a9e0404000480d86d20c32405c41908361d1a401c02b025205523d2c2f308851e5610181f300b5161e0f5858700911d3e26385028b4b14442d286168acb159402445a58a221bf428986cf0e161d3c3d288030a221b3c37e87a50e16169435487950caa145c3478809842a1d6a403c2f3100b104c21f479589821e522d2c5110efa1694394477d8a221bf428986cf0e161d3c3fd87a48b4b14442d286370a2e1ff434745a58a22144c28b868f0d9e1bf43d2877d0e161d3c2d248038e521fee17183888b4b17cc367838905ca0aa412d825d0ce6090411982350ff61692400c1d705551df6288870b0c2e144c28b868f0d9e1bf43d282150e9e0ea439080d70d520e241a082e30efa1ca412a875b0ca91ffe12d82be8ffb04343a947fb825204dc339821904ba08a23fcc1b903091fde09e82328feb035c15547f3868610da3f8c45308611fbe1b384088117022c11b45a38b460c5a3f6c1e505551fae04382348fd3096c11947e784aa14ca3f2c087048208d23f1c45708611f8604681688fbf119428345a5810600522aac1370465061e18b85550b4904ae095826f045103ee0de80fb030d1f7610a875c8fb71f2408d816f086210d41a0801905d51f6604382368faf04b411447d5825a05423e9c12d02a51e8e3d1833f0f49049e1e783888243048400381268fa303841048243057d0a0e02482830b1f15a42e1858e8f9f122c29347cd823605ba3e5c2dd08aa10d23e4c11b05d210d23e3c4a509ba13f23e2c4dd08911f0e042805a8f83032c15441f983f2016a3dfc4e1027a112a2cfc20f03f6016a2a4c5490b3e0c5a3dec413084d152e2e6854a8f770c0422e82fc8f4714cc25284b50f451ee6236847308491ede185806306111ed6139822a8f670eec1c441c3838605c23d8c2dd085d1ebe26684f28f5b168418b478784e61aa22adc577062e156c2d44287850e1e1a3d5c3e30a791ea614d82348f4f04e414b82308f4b144c3d1c515064d1e86149829500b51e7e0b880f702e51e7614282348f3704e402d4799840204640b94797822a05ba3cac2550ef91e4e25e84308f2312bc218478f840212dc283478d827a05ba3c5c4990a4d1e2620984288f0f0a2402d478382721e0a3c2c13704611e0e14682308f0307dc09c81708eff07dc02d477d8a66144c3a7477b8ef607f410086a48ef718f410586508d671acc00a47798bca1b9402d46798cf2175c00a47778c461b6423086dc8eeb082c282456f8b9615ba3b9c4bb086e0cfc2994771899e13243b7c049062e15942e685a08edb09a4153476b81ae10123b4c45708951d9e09684408ecb11f429347638416036c15f47618b3a15b6024855b0ad91d7e07f821e8ebb042410f475b821e087a3acc0fb028d1d5e10982288eab043410f40f98342067c07c81868143092429480a10551154600085510a9d1d4e10a821e8ea3084c10f474f879e0f5c193474d81ae0aa23a5c413021e109a3a4c24301c200e404a4747862e16a42acc0010ab615623a2c04903da161e2b185cb0b0d1d0e02485650a9b15342a580008e83116c09e8170864b0c9400a473f825a110439ec50b04511cee09884cf08811ce61b283c508111cde1df83dd0809) (ReplayFast.packedGroup 6 0x2ec471892a8aeb0aa406680d30e86154e0d581a708810876086861d020e03fc33b867d0d121e3c0e5821d0002154c2a8854d0bf616042ba87c705520334069856503aa069c345875708b6195c09e824102d51f1e344861d035204d40d4825b0bf6175c33e82fb0cae09a4133822d0d1e155c03f81e907161a2c17e845b10291e3e3fa8685084317ec1d48680882f084c32b82fb827a0b661208232832b19dc28584170f1e065433d8257043e10842a6855f061e00bc0698061055506562098689032a117412b861c832b24a4346850b032a1a1406b82570c3a0aa4155821f039603fc2fd803f02e6090432b82690a221a3a12bc50b0ea9065612b868b06f2065212bc78f08261a2420a850b0cee19f445c821f0b8203fc086841f0bf6187427984f9007e131c0d581cb03d20bec2ab84db02da1a0c1f688e0832b24a434684130d1219fc49681950f8e1afa0cac9290d1a0a8c25a83d50a0e14cc12b819505b124b649485150d191e3e34085fb0f1e0eac33d478f8d0217ec3c7836712570ea4342478f8d160d7c3c749298a16087c20f85268f1f104c344850b043e0434087841f0c3a18ec22d878f0a4e1a32493c1070a99249610f850b0851247e086891e9247087c490c1070aa1247e08781ec923b114c217491b89660464218491980c2018c27c491788a6205216cc2d90d01245645d839292271224293491185e60e62175c3bd0786169a08ec205096610bc2188507023a0cdc175490f877a14a2486c3c3092214b2485c5290a4e0cd41de85a29213078c483c0d9055524162bc821e920712142d1490187d221fa47fc26b04da1dba47ec4810a4d1a4e349852691f71344265876e91f30d9c47748f786ce1eba47ac129088923ce32e887691e3133c27b48ef85e60c32476c57300f92016266880491d7043421548e9899a201a473c3bb0a5115a62b4857500f923961f183e50505238e1b3840691c304f432b82690a79220e23f888291bf0b4c18448dd80560c323d6c36d0f59236e284843e91b30bcc21f48d786ce13da46ac67f119e129425a85150d7d234e31d82550d861a02468c20905811b0e46786c3095a2332467c5330a26233633f83cf07ae1afa3c8c4610f21232e13388c981a20aa2463c22d0452154c05b857500fd07e610681f88f870bd42cd85a2828308fc4178233046a05043e148c3890e230a41ec3830e8d0dde2d183eb0aad081e1038377107923161f1853885e30e4c17885388ee307140a1447388e6143a1b2c4f909ea0db41b2877084e309c413785569187105443948c1815602e420240a984c20aa40548248917f06ac2d048bd882a1092095c219025522ee28484429173105c2a848b783a609ac15348b588b222ce09f844a916306dc3b748af8aca22b6080854c8b7708643eb449f84e614ea18bc49f062e16ea455c15701da0552454c33309f1229e138822a914b1be400980090022177a451c2631143079415345ef8dca17ba363c5150a26181c00486c690bf227442f489f896e130444d489d895e12ec44dc6f500260024008801490bf1c9437784b50026002442f488f896e223a44cc651095e193244bc1db03ca18f2363c6070a2614543634895842a0922449c8870432196a448c34f06aa13da447c4bd0e4922361a78353080d222e0e9825f054d02be05680af0a7922261aa83530a71221e16482cb0a1d21ee1f3887a910b09d4268853a910712342d1488184c621b243cc25510f121fe266853890fb0d7c203487b84ee14f22f7c0090bdd21e616082bb051e1e52410c6991041210e084884285e30bc4263844890ef09ac136855690eb098c3d548738216109a2e5c6630026002400885ca90e30da41b0886290df0bc4184486d899a14ea17bc5570b360bda435c12d10d3104c22146bf80121afa433c2550d85219612a84b70a65218e1ef83e70edd21863228651096a1b3e00486ce90bf00442dc48218026004400485c88f6b00b43a146c38cfe1b0a3b0c4750092171426b46c38ec21b0a3d6c3650edd161623a817d800216140be47618a66144c28a84c100111b3e00880130b5d1b2e0eb82a68d8f004c00885cc8d8714cc289851509821afe00980110cf117be00985ee8b6716cc1f7417782ee1d0a35dc3510ec20be235bc1df09f11ace21a843106820baa356c6b90dd61d0a349c1d509021dba1e8c083010202543d3803900b50dc6142824f047e0adc3ca808504690d2e0fe8243056d00ee01d837b00e90b6616c837107a20d2a32ec2170aa119060198074870b0f7c1f185a9030e0e142ac84170a1d0206040809b00ed1806109822a8bdf00442e945eb859a0e222f2c01d008900562f780148bc717a432045df8be218022e6c5cf0b99172e2ea85ca8b9317642e445d38bca1aca2e1c5e70b8516f62f685bc8b7317ac2dc45b58be616d22d7c5d30b5d16462ef85908bbb0d643da43278bc60c9a167c029059d0b0e2ed82c2837b009c0de430186b20c0217ec35905f90bfe1ac82fe85f30d4417c42f786a20bda17ac35105e90be616382f885ef0b1c17b42f5858e0bd2193c5dd064d004e009832680130024193401180220c9a00ac6c70029190635d80148c031b2c00a45cd8c0200522e5c65d0029172634980148b871adc00a45bd8d8600522dcc6bf002916d636780148b5f190400a45918d5a0052167c2cf0029)) (q (ReplayFast.packedGroup 6 0x256e1088316918711bc23684850dde117c22986d111b21bca44cc0510dea0d5c1ad835d0a061514448c1cb12d5076602886f506ae0d7434c81d90c4e082c2814873810e0e6a431c21912cd21861c784428edb043442446bf86b20d6c4bc822a83b31a64303835706b61afc07284110776076429486f88d7f07640a986f883b31bd41ab805106ba140c102864506420c8c18c87dd039b145c35f415390221bb2085c3a10dc9016614282ba80a30c8423e897500b21bbc0288699039a19140858152839b25a437a41538dde11f41ac835d03ae1ef4379889902a1014637786f500a2016423e8321064625bc43089770eda1bf44ad86f308b21b94448810b0da21b94357835906ba1bb44618873085614241698451025205440a981cd03b20c1c431860707260e8437449778dde198c28886fd12ee25ee44886e492ef042c1ac835b06ba1bb43de86f308b221cc21586d10a161424228897702521ba4116897980f20e6a4bbc3e30f560e541c98227060e054a44cc12908a122461d486068edb0d6c1ae876c8a4b0f1c292405180b21bd44bb80510dde11f41ab835d0a0a072c10286450216224444c86f291231bbc322810b112204a40a848998f7a1bba028c6f50642016444c814900a125de23e832112eb223c29386f892e704340a940598dea01644b4c321113322643b2891a8edb0a442a242118b52041c2ac40598c4e191437a835706ba084434c820b12d21414377845b00b1084637a821108fa0c84191876d0dde217c29388a48edb191423e832306321074262876d1053144437e476d821e1ef4379845b027a20a433181cb0ed9016602c86f292e3084c134822884231914108896f8eca1be24b6c5450df9084637a896d0de60c84191885f00b311f43a5405180b201441ab835d042214124b6c45b112125ae12d82a692d311841058828928303144a0805a8a97152c03e480d805a20324b3c2730451172e1e783d70b9523ce15582a9043e078c47949658a0a0cec27f418d842a093410f818d0a4d258e2a8849d0b45258629e81b70a71171602485c492bf128c218495d82021542452c4b1094622924adc41310e5256611f82349253021c30a491d89ca13fa48dc4b9094e22921c2c88707090f4600583d08f870b1c3e1489186b20d74226438586a60e12349c1e90d250d9644883648aeb22342ba487186a621c2472c35311c923ee1aa88fa8f5b0d3c3d6437786a60dda426c35310990f4612083d090c70d4c43147c386a61f0a45cc00b117120f6229891a90370b1440d47db859220f23e6c7cd0fb51fce22b87f2808308f4020403788c600da44fc4631251218644c8860913b12bc48e4899895a227a447c4a911391f1e44788988d9f191436746bf8cfe1afa223c027088d179628f87c68bbb0d0c2f2402980521772180c02906010bfe01482fe92af0a9c155825f01b2155a4aac2f312a70d9c18448ad915a087a4a8c10103c61d0a4a7c2f311b7236c1cb4947827a251a4a6c28504651f0e1f183df0f851f3623187cc92970b74231842e92930ba421b494788ae113a4a2c25b0f5501063ac813903ee010400b816a85fb00a417e4041809e01043ac494380de01040b7494182720a5c119493f821e24f624787bc90270954409493b899a231249cc36901b2102249bc369080d24d620987a4818b08dc0628232803300640b44933804a009c11b493182d6005c0b8403383fe00cc497c11702e50b8645d8396806f00dc1708310925b040c2a8492b84d6135429d4929806e247e08d8172920709cc3d548e186820bba469c48b0f7922e641788b900b5233e23b84ec9173022411a4867807e05ca152c03d02e5069606c82a5048e03bc0d287428f4712bc3d18436888f111c17f406f82d601bc0b747f382360454167844e8f8f145c29088a486930d243f946c3890a149a2ebc2130eb5105e1df83df08090f76094816885f70d9c201419591721a3417d83bb032a19d420b83dd043d105e17d86810776142c20b842908430b441c4441791721a341dd81950cea0f7608788670c750bee2fd87c7032a19d433f85d711a6195c1ee8689082e00e441782fa882f175c33f81950cea1f1c469865707ba1a2409e867d08421a141218681075619ec3a081690d1603fc1b387ef043e100c0658417119e0a4441f467d848608240fb882f00b608e6042823887bb065433a868111721a341ee86c30c750f7621086850d0219dc33e810f0f7a1e2410f8333090e143410b881b0aa20f742d148d3832a19d445c868d0426087c08788d28d87095436148cf810e025245cc42110221a12425c3c10a51212610f82170a52154429383c10792240a3e3c5fb0c3a1a043e3868d102224aa40ac3bf07be100a3e3c257102a19ec340810d032a19d433b867d07521a1410f84270852143410b847d05a6154446782550c76230c2d183bf07bb1f1c1ee884a902b0434181867704ae087c2138429042e0ccc40d41958d0206541d585fa8f1b09043c6478f9092110216ac2410e81087619982d4832b1e3c10e81950cee087c214821705a2154434085fb0cfa0ea434280d705521ecc2bac1a90812101403480bb0aad087633d821d0d0215d43fa8685075217ea2bac681020e19dc000854d0bf616242ba806900c20c3417987c787421a0a2bac1950aa61a0408386770cfa159448f80cd0aea) (ReplayFast.packedGroup 6 0x22c612087a7004600d401c805b05321e143d585c28dcf035c154825b0fc918de34482630a7915a62b486370d3e1a6640886a68c6f1bdc31b87210e361bac35c862d1256262a31bc5690dce1b3431b873501ae0f1c3fa89070d311b9e479862507560e8416486e711620d5446248b18f6620441f189930dbd1896408870885930b1c16486b507c60e4a2b4c6f70442189434b86a90d3e1a8c4be869d07c61a6c1d5869505e6231449b839909aa1eac05b8568913b0f941cc4625931e1bdc31286cd0df618dc39780d7120e0aac154870b03c6074c1d083ab0aae1c5c37083e5016e2442312c89d0dee262431886250c4218ac31480d707c60eac3118937118a1ecc1548737039a134c4584989913a088437383e30f5609b406b87f5111a078c43b89910ae60b1c03e83988dcf1b9c35a80d70fea0aa44838988932724dc4c84985895e117c218489d8742145c4c247e99096244c40085a9019a034c2b646f78dee09043f486a90d3e25f44ca869c8fd31bdc09e87e90dd61ae44c9897905fa22744cb871c82a7085413181531333027c1244997848208dc119809104b60aa415381cb03aa05a44c380ff10e51fa637b813d0482035c3f482a8932b04f43f487aa9327090409e803f08ba05c40e587e9054d1bde37b86970d221aa430f869f10221a9c34d83a107561a7434a83e3126e264443d85170ce9264648389610aad24de06a89368def1bdc4c7c7210dd61ae4316898d916e262e483898705560aa44c4c1e310ed261e06680d30aad1ece13688c885ef0d4417b46f78f661bdc4a8c8110e691bde37b88f3902218d237bc81101ae1b2437b87ed11e6200439880ff021a1c9c18c87f08f67145c3d98637130e18723d9c7b30d9a1bec347874d0ea6222c3fa826112a11ece4c280d702a61fb40ca868b0f661a1a4c3c2630e9921d638a88750d19261637186b1034a1a021fec3fd0735260e09481cb02a1227609e845b089d16864b085a10a711ece44e85130f65260618587b7005d25fe1eb88bf8012004c45f497d87421a6a4bdc60d12f30e8438047a38f46087a4bbc3a10e1519f609e867c928704f433e81709283038406d805a91f3021c3ce479382321e4a45fc0110b9922e613281d5054d16e60048011002616e23a0c1f90e8121e627e807309fd216e09f844e905f24cc14e859e8f2f04dc3cb482983ca235a3e6c241027a08da3e3c46d117d1ece28a83268f470434381402988a200a422547a188b61384226479b895210da3cac3d70df108ee14d823a8dfb002400880130b851be600880090026178a379c7b30a510c9e17482e3064e004400982cc8ddf004400980090b791166270845909f91bb600985908dd304a4372c25b0461050e07b81428da320b442186188d3315d4154405180a2250214fc051053d19f6028867c8cff01443d1466380a222e20a0c051028107e602881f88c8b014443c400980a20022008c05100210f4602883d08c4f01443ca401380a2004a1b8c05106e1181e028882e853b014414e45e580a21e822cfc0510f350d76028885a86b701442cf428780a20a1a02dc05100b50d6625987b0865b115c3f987cd12850c86038807302e10c663e3865309661cc20e6c405065a101a0a9c263055101460288699039a054c37c85110a2e1bf4131867e839b1b9402886990552035c30383a90dd9042e06c81e9055501460a986f910520144303810b0dd101464bd805104b61eac376405182a60c6402885e50cfd014630381530df2189c331832104320734028860100f20d7412a821f0c8a043c1ad86ef0dca00ac01f83590da21bcc1d483a10dda23e4374435d80f20734121835b01260aea1adc1cd04860c841ad835d012a039437686e507421ba42a287ab0df9189e02881530df2144437e81cd047a189c37984cd12ee04a4222887f0c0e073411e86270de6054c37c85110dfa25e437483e305e61bb41d686d092f3021c4ac4977839a25d611e82328c4f1fdc0e6415392f6054a0e6c1cd0c4d25be12482a7015214a41da869286b30734313835906ba115c224496d85e60e4a4b5c0ed0e8525a61e48528920f2574439c65d043d1afe07f87528d5f12441a6c3c90a5907360e6860683b3149c24885a2839b073429483c703b10c8e249852686430d6c1ae825b04e625b20e6c6f906460c8418c81cd069a198c10986af0dfa09cc35f853d0c0e1ba41f181d983b21bb2357c5110df10d36483867f069a1a6437c80510d5e144437e8607047e21cc374897b0dda0f8c3d5825b04ea09dc11a8079072a23141c184cb0f5a101c053840290e70d641ad887292cf0db406a8406920f145c37c434d8df2241c28886fd00a2079415580d304da09ac357834d10ee159432e88ac920f228402846f583ca1fd21abc079073107661d486e482af020c11b405182ae014437a835706ba13f20abc1d902ae1be41ab805106ba1bd428181cb06420c8c18c85110dfa073413182a6918701a43b741a5842a21ec3a98263054e06941544899806215842ab47b583ba241a0abc1d91186191437a86af069a22643c586fd0dde118422f86270da222dc084875d03ae085c153815704da1ed2461c1d90a52054c37288990dfa149c200818910960cd437a86af069a259c10f865d0b62168c23688c30a7614e413683ee92cf0cd437a86af069a181c1d086e91186))) (q (q (ReplayFast.packedGroup 6 0x14a419a8929062d02d613b8249016a14f24bfc3cf12fd249e26489269347212c15382a9019a1a4a4d0c275048e06c429d41f1826e07c2374c4610dd11efe22d87be8bd7008c01a85ea8b7709742dd497183ae25c205cc0b90c011716071894101010d561aa85c509b1267e36f87cb0e59267613281cf054d266e2588506932f12ac218499588ca046416e884e92870c9c4a147a1827a1e824c9c11502d5254e16382c512a61aaa4c8c0ed0a8d263e24c874a876f0edc1ff47df86f61f7a447c213042a195a42fc88f10be12943924311807a0c424c5c29b04652626342825d0cd11dc612e8670843707e43b84179843605e41234771807a01d232ec5510cba040c10f46738ce6152438189890dc61ac429f82a70552034c06687710e89262638186b10dc6043c15382a910e6073c4c349778016000c2e6467384b609a433286090e0609ac1368673075a1ac437186090da6263431482410fca20fc3fb86ff01a61c1415582f30f6919ce29a82a30ce5095e0868257085125c60ef86328f8f149c294833507621f1a4b5c49d091216a24a8c5630b560dba4a1c4b1085d24ce2908326925311b4493c419087d246e094885c922b0ec447cc3830725078e0f1887491e7133421f485b88a61fc4217885b059b007c1664583896a1b1a079c21910c6091c29d81b508ea03cc26b85830b8d230e494871481e708640798862867704f412087d900510ce619c833b0a6522ee11e894280a324cc02841f1801a07c2417c241105d22c611f88f886b3114c1ac476b87a61daa18cc41d063122be25b891a914b12bc4524889807205a243ec1e910eb034c155453f854e0aa40f481d50a7d1bb600880090dd903ce12380f3026921462828507094a13b2152c46503f20a9402d409d813a01da3dac0690df7018418646f7858e0b2c21f46e98966141a0e0c859068e21440e080f88d5b06cc220467381021822235c3df0a790206235872112a211ac35480810ce61ab412e85170d1d1ab63a687208d3319843a84697820615343da85648cc30a9c154875700ca069c4b543518556241c1a8453f819a20fa235c46b0d3e020433482690ea225c415382a901da069c06680650d5911ae33086990dee0eac33086950cc2020432c86fb0d3a0f8c10986910d2e1bdc10f853f04f609e443a8937107e11ac37486a090eb0bcc1cc8393044e22ea29fc3e30eae180429f80ed00f606d42a689370ac91bee1d086f68cc3020433086fb102219c2330c6fb0cc120fe2b28557124e21ca330c0810cc2196c0d285170cad20860e582a68d6f123c1b386b68f2b03b409a478d85e6245217dc3e305f51e1625285ee8b1f04b42c74771835614ea3b5c3cf0f2911ae34b856d0b8e0f8c1dd83cf07ae0bec410846b09ae231237bc69b0dee1bee134874c8def020433246e98a2614541938388889f113c22480f70ee10bae17585648c6f222c45741ed85e607b21abc13d08ae1fcc3c641ed86ae07b22b4c0b70729152637186b113190f0e1f1839486cb085c199881a86a3078c2ab40918b7e1362040c0810d521c8437b856912ee1c5c397870b07561b841a8872f0e160eac37082f3103a090403c808501220e641cb88db07ca1434284844302521d7c39786e105e617cc37d86cd02d205bc0e581f90e66119c1b2895309921074199854905ad0d4617986cd0482088406b82a904b608c409484430a12106c1c9839707ca152a185c0ed088507c6089816903e207fc02d408181021a7c37b871b0ad20904110830b00f2021c042809106561c3434f85e90d72052436b82f3072e236c28484cd08861c7409481f902d203fc1a8430b8e3625e4185832b87561c02185c70d0d721bac120814904421b5c17981ed07d20fb41a883c305520a9c06580d3012a00ac186830b0656202c221855301da1ab21e1c25b0a6e23d41184351843e142c10b892b08860b262a6857d0265020604082c907c625f434e42c981021bdc35182c900f2021c34e869b0756244434a42c981021bdc3518569048225f434e869b07561a5417981ed8726142429e86e9088502062b481490dee0d44164808100f2021c0f683e310221c52164c3a507561bfc38286e30d621c241f1852907860ef429c887f12561ecc29384c709a61c1c23e876f08ca036443e84fc81030d442b486f70dce0ebc4c5814904420b240f680810ab72044396408184821e9c11080810f6601f42b982411162096c3c288550ed600d404a80cb111a101c155806910ed0b264c78637059221d43d985270a5214e403e8335077a2224269855a86a315a412086f711e601e4012808701060214047809106a20eac37f870507c614f443f825b0e0e11940fc81730f3e174c2cf801b00750d4628b883e83db0d4436086f10db61c4406b82ab072a1ecc154893711c6143413588770092087c2c4892d03d90d461648989072a0e641c183510a7a14e449580d704da134c1558407039a230a4c4c6d501ae24dc4c4483f931e20fc1a983e30d6a06924c7c6370a7a098c33d89110d05262e1f183df06a6090437387110d6a1b5406b82a904b609ac29b82310252110420c887108120f1440548f38ad2090406b88f305510206164800b07a20204065805b00ba2626154826d04d60734446856d082e14e426985a891e7096c11a476b8bd60eec3b548b1848222c43e0c7c10129) (ReplayFast.packedGroup 6 0x12621d80488077048401d45d58fc600ea177c2ef007517463df803a8b9f1e8401d42d585aa00ea2e3c7c5007516f621d88508b43216c01d433b867600ea2c4c7f7007515e64a3803a86af0d5c01d444f889e00ea2adc67d007514963b4803a89db1d0401d445988b200ea274c8bb0075139e3e6803a805300a401d435986b200ea196c32d0075138e3f9803a89c320f401d44dd8fe200ea26bc91700750bc6178803a8283050401d44af916a00ea254c8b3007511a63e5803a827704ec01d413f827e00ea233c4e300751176273803a88b7137401d413d827a00ea22bc45b0075115622b803a88a7117401d445188aa00ea0dec43b0379051621d8144889b10ec27441478876051a225c45100751126226803a8603112c01d42ff889200ea11dc4e1007502ae21d830080ab10ec27640538876119a025c43b05fd009e229803a804710ec234400d84161184283400b857a0aec0fe824480070034001800b0046174a012c0ab0551008e01183a90b9d008e00680030016174c01285f109ae0e842f3800d0006002c2f18023001a000c00585170cf2240c28885b4804b0034001800b1022178a011c04b0bb212a42ea8027004a014c118825b052217cc2f38023004a135c04a87ab01ca17a2029c5d5001a08fc4bb404b801a25dc01385d5004a08ec011800d0006002c02585e30ea603fc02985d1048205a4448823080a7085405485db0bc218da025c04b00aa014c1d4877889530034001800b0ba600341d0897684771754012802700a6012c02a8823047600342548285095d135e0068976895f12bc0408976895f003425783a912ed12be00680030016174a254c5d500a6012c02a882310aa0094013823b0be6176c2f0800d0006002c2e7823f048217244c685d084fb090c1288475057608241434059847e01620ecc84b11fa07620fac551130d00ee308803b0e360ea438241db83ea24720b2c1c709d900ee01d872b02ca18c40ed86f50d45076e13e83bb03b614a439641db82ca18c436081db0cda084c3ae821f0a221cbc43a84a883b700ec39581650c62184411f84af0c9e076c3ae87dd02120544286868902520a14458823113161c4403c83c30e5d12be11f86c10bda062428882550e5e145c3448215043e05f412d84af01b6189c15c44af847e0adc0e58627010a025440182308953145c344416582ca1c120c0c17d043d05960b2872303021a8c06b803b0e56184413e83bb0de21b0429f810b0fea06a44d5883f0e220f942024181895e1cb413e83cf07ae1bbc0b287230c2200ec39586c10bda090c1c3864f04aa07f425685110a3e1cbc3448215043e03fc0be819b04b606044a082b6870f1d6c087848f0af1059601d872b095e1cb413e8705079e0f5c37784a912961b6c1b3861107761fbc06580d70d46090c1c3802b061e0b440b2879a870f0f3c1eb86ef070e1e6c07f811502361d442de88350cd912be473827c89330eec23e852c84fb1c1430883a10e220eac13e86da85f70d9c40a82fb07c60f142038937019e23ec29c427d80761cac13e872306ce126439685110e5e0bec1f180a7080d126601d872b0916149213ec27d0ab50bae130825f05d614a2144c941011e1e0a13ec7050ff626c20b2c165085d07be01f824302e503ce16082bb04060a1a01dc4af007618c408680f30ea61a22079c9a90d4603cc128824f0e5a193c25781cd89321492079c1ef039a26a435185ed06b60a240fd80f3057507be4d486a30bda073423a8610839b1844257803b0c6226a4351823f106e19b20cbc24308e903ce4a0861080772044396803b0cda26a4351820b095e13bc30880f304a2095434488090c9d03ce12181490bda11d415c82c10d1203842f2872f04e603ca01dc03b0c2101261bd804f08ca141446787de807726a4351803b05221cbc1428689042a17b4303805d04b613bc3788247134202d43b0853a807726a435181930e5e01242f689a90d4608f410584af083a00fc23281730f3e1d644a082b7032e00ec0e64197832e006c09241cd8bda250402d80850129064e3e8882e809312bc36d89a90d4608f411084ef0de21b0438283a10e220f8c49b804907c624dc3d588c512c209f406780b7080e1cdc0e689a50b420c143dc4049829212bc4d486a309de1bc410a881110f6268439688c50ada012440985c70b12193c26b81ef021e11b40bd8192923f00d448f4993826e264a4dac215049912be39189b70c6211844d486a30416204439684af09fe131c4da87050c2223141d08710936f26a435189b7043e1d7407f864f0ab619fe12a867e936f085440886890a2e1cb231bc9090c6d26a61518401135226d639788110a221cb24d4c535135126ce22f87b09363145428986ee935f0b0415d828f053d26b612081371113222441749ab87421c12050c25d0432028234cc21901521a624d4c0810c211e3610a8527092225ba3a1c12d05e61e343d2844507ca106c39e81b70e850bbe01f845d02dd007600e834305dd1d0e406874288eb0b0415c80e1050d05de1248247013205da03fc22d045202dc03f417d9342091c29d847501de05f243ac9a104e6218c123853b01da1612349c8fd10961abc3b7869310e9269e447821e8f2b04a43ab4121824203dc014414d829a1e52499c51f12651f1e29e853b054e149c27887c6934b0f8c1cc49298a4e)) (q (ReplayFast.packedGroup 6 0x1b21eac40f00d90df61be806c87a71034036437986f201b21d4c3f700d90e9e1f9806c86eb0fc4036437387ea01b21a9c37500d90d3e1ea806c867b0f4c0364307874e01b20cbc2510416065a108c1190ba9044630286e3022207661d4806c82230d4c1a78403014e2232077c111043d023e0e587f480db1ae4375808f00da18b4077876d0e310636127847481f70dcc22c40ef8e020634077871d01f612cc26e8027085e03fc49987530d0907260e4878881f703ec4bd870c81f703ec20e86450dae0bcc04780ef031a062437586b9109624a207dc0fb0e3107263e9830710d503ee036862d011e1bac35c876c81df01b4316808f0dd61ae448381d88103179c09c87e10f0501b6047806d0e3a07243428149031a062437586b90a4e122c24884810a52212c2d1857b0ea6028c077811080db072434286bf0422063403684a70972146c37c406d80da020434f818d03fa0844306824303261f4401c866904b61e540b4406d80da119410880810d3e06340fe85db0c1a1d8c02d84e50a32140c07d833d070103ee10880810d3e176c0e4818d03fa067407d860d04860afc049816880db0844040869f039206340fe81db09fe141c26f806d0bb6016c3b1860c80db01b4038819d01f605b2108c1c901021a7c0c685dd04221c6408c84b30c1a090c2744211811e072434286eb0d72149c24b84850ea6212c10845dd8e421c74047818d0a4e212c35787cf08fa1c6408c85d50e021bac306880b07560e8436b870d05e623ca0e4c0810d3e063412781fd032e1832054c2190452091c094817503910206151860d0102147405445cf84820d0a012c2130ea20094115434381061ea2054c6850c1a1bac35c80a9048219a44c4869881530d0c38e808f0d0a1bac35c82150f1a02a412f869289af11944334343811e1a14306852708fa0d0c0c684e90e32085426b44e984021e04230895f0072213c0b585dd01f6067226bc08f109614a429383350dd61ae436185a30d72248a1a1c6bf0d0903be07789b4865706ec0a142f181c205020c6c64b011e173c32583430c1a0634195841d0cd21c8404082f109ae08fc273879d0c5a1f7434244d78e4202044bc86d70cd208fc04786eb0d721c340f6844987d2244c293849d0b4616544b5857707da01f417988db09aa112442642f1847e023c37586b900f2021c38682f10f160cac36b82f303da0fa446d84d309aa149c24e85a3109a1654224c2d70f6d0bc61788448894b114c26b4449894a1c62178c08708920bc226bc03f09d11126228808f0a4e11f43d8870085e31c3404786eb0d720bf43c587190af218b408483230e3a087c29380270a1a085c244849d05e20fa43a3418d8c1a0d0c334808f0c9611240c683230e3a0cac17e84d70b9f1e2c38c44a58f16023a1dac2410b9e13b401f82fc831b021c04786eb0d7212943d48685031a14a43a989130a4e0ed4081896288931124322c32b0c19112630683430cd2192c22484a58dd61ae411f82410d3e18b40eb81090d96241c40081e302a206cc066855688930d0c334860d0c96112438e8323011d11264bc86d7011e1c34179898f0e32112407f81090c5a1184252863788fa10c2252c527011d112610f87530a161a142218129131510ae09e823d0f7617842c443438c960d0c2158449094a1834316870108c21ae41d0870d07561b5c179875101fe040c2a6855f13020b4421a4631836e1362252c3430892023c3a8852701fe11f426e44498c96175c38c442b8efe192a1a1c71d011e0c8c325434185ba0e2206dc63101b60d6a0bcc4570891023e38f8515011d027622b86370b11023e047864b0c8a1c7c380809d0c5a1f74327409d8c961a7c04e82d10a261be41938341066e1c6408781790e3a082c283878908ad05e6087848f085505de22b820b094a116c27f412782f205da07cc5e10b3d0276289876b0711023e322869f0e3e1c0412a81270c5a144c3b5860d0a2a145c37c84c10712090c0fe8343033e068407c8113059a015c0df82b7011e0272268c27909a2205c3ab4127824e144c28b8685042a087c28a80ff021a1c641938436824f11f425e84ad09821c6437c812711d51916322871e8cdb11f44824661882606bc41f825f0aa60a9a327c5170d0906be13080cd055106460d78190824f0b4409346458a220a8c040860c8c6f082c2f08039048605c411787488c63181c15c828d0bcd189e12881968c23178415f41938522064a303c23f05760b0410785e08be7133417988f502c9127e266849e8be309042c442ef848204f41774025804a19822f6c13f095220cc1194061825a084c1168841016e1f544b981a900c2226223ac0f308ea036c2f145e9841220aa001c003135d09f6001827c8513000c14440f3800603ca0cbc003032d171600185c4859b000c1664475800611d210dc00304350a9600182a48b43000c2d0455b8006156a2f3c003128113b600184ec89d3000c274429f80060a7a0a0c003028107e600181f88bcb000c32245e38006189a192c00306490c6e001831a86e3000c1b845e18006181a14ec0030539176e00185e48b3f000c2cf435d80060d721adc00306b50a1e001828680b7000c02d45d985e6260221dc5270a5206341da896a87cf0f9c057840487fb021c1d183fc862311941bd831082cb13344a780790dca21b2090c43b02c9) (ReplayFast.packedGroup 6 0x29c2944279920e00941328267088e0d42078c0f10a2e1cc2078c6c504f210740a485470c260e4c1d586dd0ca211f410880f101da1e941e2c3a10e250e4e29683c703b109e610986c50e4a09e4398821f063b044429342798d8a078c111c5170d15032618e835300da03241ff413b902219f432582130b66221c3d5827904f609cc13483e30d4e1a3409d85d1049e087c32981030aa2047c1d589370dbd04ee2d987ab04d21a9c3258213110e09e413d83e30196179c2028407077e0d7c10f80ff078a1cc40fd813b04460e4c31a824309ae1b7c17987a5044e269209dc73103f603fc233813b0c6a04340848727063210f209dc1fb0486115c09d816a878b0f8c1b683c48ba316cc3d582690d4e19f43258213110e096c334821f01fe174415d82430c6a043439382fb133d174607f87310ba218d408681090e4e0c6426e46698b661eac13486a70cd2192a33ec5b30c4919a612d893b04461cc431a85d184861742325c8110b661852316c59b0289174610582b6887b009c280440383ee179a111c7ab07c6088a033c06708090f1646284cb11f61eb41e28402844704b41c9843d0a1a088c1ca443d8ba208b21c9c3e30a1210f41c945d190c2143a21ec43d118916ce3d582730a2e0654007868680cf019c201454981ca0afa274c26900490fe611e820b07f20ae20c3c1870b65139e0ea88f088df0a1c15e4111892e1214245884b02210d5e0da82c8853b149c130c46f08da23620edc1d90c2d024616d8090837f043c492417d9196242408f81d304ca0a9a050c681037e02840be870b03b618a405087070ea607941538261111621f4358825f92ba047a0edc60903b6096c12e85f10cc9076e1538753039603fc0ed8665027a090444441db8d6200920bec68109d2098c33986b1004a1994418817c81f7139c041835681431ac405080fb034a1c2a07dc1db01f619920edc6b103c503ee2e8862901f61f7432340fb8476085414e80fb09661ff438140fb81f6076c01387a2814313f438485490e1608ec05086650c5a1f74323829d06ea097c28c83530bdd097e325825f053918b62e886288a9313f438482a30a92098c31480a10cca14ec263817d0ce513f629185110cd21c2a12fc3a906b9078e12e8024837f06fc340821503c6266415441e38c121d4c0d7821504c6097412f870b0cca13f402e81e3105e18a227ec0ff0d6214bc1418703115a1534314810308c2191c100862c837f1a0438388810e1606fc2888708837f1a0438386b10a4e14a419a81be866f10bc19b84fc80930834024467987c607b21fcc5e101ce000a0edc23b03b621e402d83f905fa0bfa07dc0fb0a3614642f7458784c223220dfc1af0b46097c2c340bf817e06fa1aec35d0a05037e06f80e700b519a6384800f0ce5198625a87848c9f013c1c043d586fa0f54308464b8972129c2f7429d8a8a0a7428c82070a3617ba0dfc1bf00b5191609488dd02d11036232840c8c5b09040b9860d807220ba079c24f01e60ae407382868c0f0cd423682e68a93152434d440b81ce037c20546058aa2047a2f4c4c705fd0446088895a8bbb04443b6402582220092224c1110891049e08881268bb704443304061822201820fac11103e910ee088843a85d7044417545c582221d0a2d4c1111105169e08889288b47044434945878222268a2b6c11112dd1596088896a8ac704443a345578222254229fc1110a7d152e08888fe8a5f044441f452582221a5a267c1110e890d460888350897704443f44475822226320d2c1110349111e088898687fb04442c343b78222255a1d7c11110910d26088890a867f04443ed4271822209c218dc11110ed0c5e088876e85cf044418b41878222061a16dc1110b4d0ad608885a8856304442b6428382221592124c1110ac5051608885a2823f04442ab40f98222202a07bc1110505008e07b8144801f008c07f84750a2e03e410f4005800a003c08f408b8af204f404582fc82fb04f4292402388ea145428985ef08ea145c01180f9842a1a02011c4bb086e0b9c19b834902fa11d43be851700461a0430483fb01f20c6a011c4bb086e0b9c16d843102fa11d43be85110a2a145c3b986090d020cdc12483f705620acc15a85e702ea19940a082330046071428142498d020cfc19b8249063705d43324249863602140438248863708fc11a8237051e111c1fe8249876e0ebc03640b18162152a0bac79904e6218c03c8249048e04a404b817501fa01dc18d417d88ea1a6c26784750efa145c35886810c5208543a982630fba05f2274c6810c52228c38344cf899e11d434d44cf8f2211d43be85150a26145c2f786810e0e12ec44085d488eb144c28a832708ea10dc07f851707121d4c46644758a261454193852f0711036e06d8606844b142c112844288b3142c11287a488a3133c0e884f68867037c02d441188a21ec2207c34f0a6510361bc85068817016c1ad84670a09100618e89428103090c040409d8486027206dc23f01b5086e026821a87f703842f44003847a000a1fbc04f0b890fd62308432875f10041d740e9880203a21ecc40107b10e06200838086ff10041bf43f388020fea036c41100d9038e071806c81cf039c03640dd81ba01b206fc0df00d90f361e6806c87970f2c03640e581ca01b21f8c40b00d90e761ce806c87470e8c03643ad875a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ca408185590876003c39a40438072020c12080530469008601080290d2a020c12080430dc220bc11a803900a7096c3e04043810601dc04b80290d2a090429a80430cf60f441fb80328087098c44a403381361e9c02d40218da60294370860d01021b7401080ff0066164408a81130db224f432140338236045c04686d88043029437080290d2a0204120806b026e164441786dd00660ba401080430c86077c3fa81d880671b7402986d900660e1c321406b814a1b84120816900d6164407e882f131607fc28c87f880d70204120816f00a605a405286e105d20084035882e814b020436e86d307421b5449d81d8810300a434a84ef029202043bb86ab01ba1b8405280eb03221b7a075c6ab0a2e19ec10a82630301037629a86d303b220442d286de811f1d6c10b810f120a126c40d81be811b029432140818482020401c820d02e61e7c0b880ff0b2204a408d86d908261ef423e878e810300a434a82410102023c04280dd011a0252047c08100521a5412081f900b604e40b8808d811a20bc37081d90ce50206014869501021b64120808f014a190c01a8591026e044c0b54035806a24ba052c10f037e087c1b287bc810300a434a824101021644047891e811b0204120803500721644041808d01fe056411880770186016c14b87530cf5023601a80810b22020c03b815f0072090404680c302d604e402d408d848207e40ae80c48103090409b811501fa264c0dc81f904020214118829912be0612014c241005203c40408161011a0292014c0290eb209040d78085053e016c0b8822f0fa102ce1478238805302cc1d58029010202cc1d2846508c603ac0ad86ff0e0e1c0c1d6808101fe00a412087bd11a6123c38486470226174c28880830e16251411840eb822e0eac3838703127e191a059c08102c600a41208127016603ac07b811b0036014c0d78193010e1c2c37f867901ca15242f083d5105503de040815b02c600a412085d3022604543ec80530dfe064c385867901ca15242f0837d02a20fea075c08301f502ce093821d04460a2405981930b6902ce01483a1064a02040758113022a014c27781930caa1ca407b80b30d1d03de040816304820a1407b40b380520a8c1108149042a104c1798935087e06d4099857f0b1a170426c817b048e26d40598280864b064c38b42898446087401483a1024e020407f82890d6a170c0758113022a1924029870f0f161c540cb8683042a07644d0887b0f121ef41698487070a154449b811e8513076401482410cf1088e09381af03b201e40c983a104461c5c14480290326020408d872908260bcc08b86550d9a006c0b1824102920afc12d85e1050a0174320868f06be0854192833b06fe05ec123437f85e605142b0802f06190cee169849b08490c961c18396844700a4040811b00a6045c1d0816301fe090433c870f0c921e2c46187890f7a065c16984870d0608541c282890ffe14f2093c1270da5087604181ae824f064c37083a10daa02040ad824102ae049c2c8855504b61eac0ec41278102056c120894d0cf6085435581170c8608cc12d85e100ba049a0d7c2410f06179c04a40fb8f06179c120809501e3020412081590072178411840818482020407d80f1012905460238347019103c60788081048200e40ae861081f703c409c80fa81e30204001824101e20a7c157823881f7021411787d100b502062018080813b0bcc170403b80720f72014c241027a156c014803b02d100a6014803b80720502014c151009e03ec04e813d048217c43ec82910052044c01d847b09d500a609e82410fb217c414882370106096c0a880e1009e156c04e84a50052006c320833b098e13ac18f837f03b214ec3854029864a13ac01441518bc2156c12080f785120afa078c24102d20204052c0390c21005630984470c961cc438386c5014a184c00a80f701ae1fd43a681a901e2052423184550dba0e84389821d05e61ed426740f78fea054407b874c82a31c1c3098151014a005422a84630dba08740e786c50cde14943a840f78e0e184c0a880a5002a115423186dd043a078c0ee81cf044209041d087130cf203dc0d78752843b034415483a1016e02ec4888712835f1b1449641518d8a18cc4b8890910021d74365810902a2034410b81b30c09005632587310d8a035c3fa874d03520054078c63306a2161c1114015814a192c39880150f26194200ac0f10dba06bc00a87f503961d3406b87070d8a077408185510726078c2ba831b0d16232c1dd87330cde173c4d682410bd605ca0d7c1490e9a096c3fa81a90d8a1d4410f866f0a16085c3f285f105921e9438940158fea029436280ff0232046c08a87510ea621cc32880150cde1a2c0f185cf0f661cca078c3ab0e0d029639280f10bae19bc3ad82170a16043c36280d70fea1d3405288010352096c2ac86130592165c3f285f1037e109c3898935043903c6325873104461c943a687f5035203c433786c5034a06bc3fe86130e66133c319805d105d192e40882788ba3046c4a4444783b21c1a199c333065e0c2221ec84b0ac5038e07180dd00b50c763c58191863a0eba052c6c50c6625c436588010212241c0528191088d0e4e3a98587020615440f183b684f31c1c0ec861283c707740e7811e81e31c1c3a886c501e2078c34540f18d8a09e40788632814f) (ReplayFast.packedGroup 6 0x1794010408b811604f41964185840a00820c0c24f004105ce12181730bce0a4c0fb82b882f70954010417385760b0414a829e820b093c12a868c81ef104c0eb81cf02e604140c7842508260b1449a80f705e610fc0bd8181030a11cc22c8396830b14341c685510456099c08f418185e60e642a8807b023d05ee16982c5067e15441bb896c82e71e240b981cf03ae0bcc3de830d005e121c16982c50abe15840b28377070625b20b9c03703be0b4c1b785ab0ace16b416281cf05e6104c21f87bd0aae121c0b284d907d609b429e416f8c120e743054165890e126c16d4037806e1d320afc033074218aa01bc7f5039e035c400815f05a60b1435b8413006e05bc3d988cb0176101c1828869087e05943de848705b616fc3184165820a0b2201bc41302c600dc0b2416f82be0b143fa81cf03ba047c1698317090e1ef4082855082cb0c1421f416382ca102207ac3df0a7100de0b78315082605cc2bf816306aa14dc1348405080e0ecc182850f10d203d401b416388260f840b18405080e0ecc182850f01ea21a20b9c5c1063613620b7c93906d205961d8840682c702ec1338407060a00da0b0c0d101b20a0a0afc413021e10a20aec1b70d5904ce0d9813282b722b42b8807e82b309c43ab413f819e035408f4053827e12bc0294069899a0bd42ce81590f5e13d403482b104f621b20acc483092a1f0c29c415186d613e20a5c40304f904de277877b08ca13fa010c0210c8d04c639d813104ca1cf2018c03102a9049e29f887d1172099c297411b825a203a08ac09500f21802010c0210bed04461b384f303560c3448c814f005e1574124807b113903b623e842d0bd213ca071c425117a104c26d402181c60e8432480210c72144432a85b303b103ae1ed896c81c7194c062c81103b1030e070820f00e9028e43a8752813713d406284f280bf15c40f3814b050601fc03d822c8043017c04d8021050a18ec12d8655042a18fc0c04087827a114c043409b8042026c051865101c6194c00780210da217dc06d82510185038e010809b0a4e017c32a80a30c8e18fc30c80e30bba1932071c65108fa038c07582dd0de503ae20e864301d619241d085f681d718fc179826106660b9c1f488f881c7009c26e842f01fe1d4c499863a818b01a41fe40a38c8e017c32a80210146003c32680c50da208f406ec589123608ca062c51701871d4c31d40a38c7e194c0518619018a1d4c294852711fa04042488563077a030a062c0a30c32194c31f863b0a42147c367832900dd02b6357806e8147026c010406f9096241c47e814480bf191c28d85190a22194c02f864d064e1bca02fc0210a22194c31f85f70bba00a430c4021804201bc02f80a30c7a18fc23a80ac8147193431d80c50c7e14a4293884b07920b9c23880a313690316007865280bf008431e889700be22840aa81b311561fb431f81f480bf18f4010863f08ea017c31d80ad8a3a195202fc63f0c7a00843f6805f114202b4445825f0ea501be010863d0c7e177423a80eb0ca5008601085f6806f10fc22181b50265008606e861904820314326806f026e044401080370caa0d0c41785af041a247a01bc0ed022218640378139026e0374062864d01fa00cc120867901c6191c1e887c90b5d008603781290c3200cc06e80c50c9a03f432880370caa133443f8647088a0e441d58020806f18640378137025200cc1c580dd018a193407e80ab04820d0c41787a90b5e01e401b8020822301bc094861901ba031432680fd0066090423184610c86008432880790f5217cc32a406f8c320374062864d01fa00cc120898b0caa01bc23184610c860594328406f818a193430c80dd0482055c028803900de1e5c08d85ae81fb090422a813d02ae0144271806e81f7087c49283651209031606280ed8c860eac32340c58c3200cc12080dd044218fc07e850b0a1a085c2a880fb027a03b411b8051018a262c07f8079007213b432a8905072a19441f485a881fb186401982210c7e087c07f810701da104c07dc93501ef0d5c46c40ed8c32090406e863d027a17c4028825b007220840b440dd8c8e18ec10a86190c7e17dc019838b01da194c07b864d0756190c17e857901ba087a07bc63f032103c608883ae81db18ec31e863f01860694075c5110ca903764c8806a818707642fb40a5903a03e4221409b805217da04bc37b043502360468433057d023607382be803f096415c4019803e0062043c23d051e178414f881e810302d408f40738402135a029c2fd08950086019809d0041010e188801f054900ce01983a300861b9c0194043806600a44be403380e6010c389845708ca00ca021c0530e1e010c3e785110e2901ce0398033008620bc01c804d00a61c3c120813d076a05c438981ff070e1922029c05300e70eac37f405385fa15e4019c043005200cc34e4037913e01cc01b404380521a7438b86ff03b220440a987150a2e1a0a019c24100660e8404387a9014100ce29a8033105e1bfc28e86830c1a1ad4120805d009a07641c985db10221924387871503e212f42e885c2806700841208083008620bc02980330d1e1d4c36680830052090411081490e160e8403b871700d604a407682310592030c0d182a080d71e9449a841b0a8d014e021882f01060904029868f006700cc03b4053808620bc36688090ea6)) (q (ReplayFast.packedGroup 6 0x238212ec0150c650966230895e8367086446088a680c701140ce402180c6008205ec0bd0041046608c8020831306cc0104035806a008200fc189003d0416082802080e701cc01041c18382008212ac35d004103ce0798020800b0624002421184220082129c3590041002e0058020849f1ba40104249932e0082123c3f5004108e62708020846f22bc01042319026008208ec11d004108be0c48842845b0d2c010422b8bc60082111c8650041087642c802084370dc401042098f0200820f9c1f30041011e0c48046840f0624261419983320082102c4ad0041080e0c484c48307060c01041fd83fa00820cec19d0041067e0cf8020840312fc01041ff898200820cdc19b004106860d0802083f3062412c41f5894e00820f5c4b90041079e25b802083bf094c0104117822e0082089c11300410636100802082ef080c01040158c961cc430980150d4a052c0bb417f831a00820bbc17d02fe05da0dac8110e6105fe309868b04f21c1c40887310a221ccc13987ab0789024e04982be82fb005435241778cde00a4309415b82fe00820a5c14b0c4d03c60da81b70ead02e605d80b881831964019861e81230244408815b018204b407880cb0b8a1444384816587561b7a0adc0c1025a03c404888630e16032c2e283ab0dc103c616382cb08850306048881101821852048c09101e204e603e861481e3024409682190fae218c2dd8031098e03c409c85110d4d03c63ee802104b6086407281510a8a0ea42f182bd01e205560ec870882a3169439a409180620884449812d10c604ac056884b0a4e14a423683c9012104e612e87868197084c0ad403180620e2c09686f70195049638a800f0e1d00c601886b5025a032e3b3841b0426231a030c37908be141a018c061019600c40ec4063895612fc44d4061825a018401880cb075a1b4a030c2f30889017e0868060806300c43b3841b0dee15440be403180c61d9c20c841b0a1604b439f858f0dee087c4ae854d0ae201fc2e283490ae201fc09d821f01fe1d7401080310632017c09285110e61049609286df13661c22092c67f130a1a5202fc7350d5219fc3994031806206a402f40638b1e018c408872681d3145c34340638a2203a2018c8d702aa13d427b8063065e00c4250856b0abd03c612a875d004103a62c780cb0e5216cc06ec70f07421c0a065c0cb106e183a065c0cb0c2a17fc05680cb083a185410985ff0ece1d7442584190a4e25a417340cb8b1e03c2060c2130fae09cc0a8406988261334402873b01ea0bd4034859d0b36162c2d484f309ea0db40f5408f807a023c010800f0c1e17e428b85fb04321d6a05ec4c104aa08140e08864811f1b1c260851303ce1f9a025c0d30bf900f601e860880931f742fd403d807a145c2fd403d801e00f44298752807b003c04785fd047a01f428886170096180c01e85e10aaa012406081390cc6173416f80bd0c26082c23282bf0b7a032c1af838907761022060c5e112e9012611e8588807b012c301808f0bfa08f4104803d009204f422981708093023c2fe85110096180c02486130c2e01f405ec4cd0a720f8c1cf860a80930124215404b811e17f428b85fb0a22185c03e860f047a0374309820b0096017405e813d02ee115c4bf893102d617b44328124817b01f443d81490bfa17fc05e825b08d614f429d84d509a621c408f83170ac20b4c017830e817b01f443d85ff10260afc01080cb082e08543a5816513420a0a025c20b060608f42f082bf0b1203a40258679017a03041cd860a81bb144430b807d011e17f428b85fb0c1e21ec2ff888503be008406e848d08fe07e402e81f50252217409e41f986ce205418b41f583fa095411e85e104620adc05e80e881bb0d9c11e814909f20ff402e85e101b9077e03e83670bfe123c47b84f309f2132c0f082fb102a1aec15888df056905462888616816b0edc0ea811e810f021c2c4407d83be07d403e861303f2145c299800f0b4a17ec12a860f0042123c10a85ff134202d440487530c1e040c30483410a9a180c14181e102a107e600785170c1e1b1c2fd84c1101200820fac5fd011f034c2d2407d8a22185c03e85fd03be2194010800f0c1e043c047825103e31d4c2fd408f83be160c2994037806e023a0f3c97f0c11077e19e86088323009c258833682df081c01040d383ce034c28b861481e3003c30740d3902201f60f886150bfe01f4066c92b04d61f1a03ec5ff03e2185403e85290782149c30480cd055209b42d181df0bea03c43098527066a11f401085ff0c1e0b9c0c8816e819b07c430a85290782149c19a847d00fa008430485ff019a034c2d182b1062e184c2db848508da183c29c83ef0322077c2fa4191932a084414e860280fb07c430a85ff00fa17e4134899d055203340c8407d83e21854293849d0bfe01f42fa88b7097501f611081f10c2a149c3c5860f0a5218242ff83070c060e740b782fd0af21124179853d07322454136807d0aee15920f8c51703cf054c2fd41df8bfe11d20e7c2f3101906fe2598020835b09bc3ab81ad04950466231811903dd06e616b83088367081412782bc835f102c283806d074e0d6a0d2c01300120044167407182320082027c50512ca0e04190804f00e2068e3cf814683270f942b44191854e077448982b1109615941a682b480cf25840338282831f) (ReplayFast.packedGroup 6 0x1c541d080a082631dc43464117847e0504070817700c903e610782be819f00a43ee8634813f1d7431a406585220afa017c6df06ce00bc03286a70216035c3fa874d0c2a101c0ea80bb043900be36f8671005e1a9c08580d70262232c10e8614805f19c436f81490d92185409f868d0ea6027c40481030ab220642a8854d0b2e157411b82a501aa00ba04fc2130d9203e406780d5013e06b4297811f0a8e15cc20d812f04d103e610983670d92058c39c80f9020e24842b185a9022d03e61b381630e7203e430a86c9046e151c2c9812f0ade09a63d2807e843b1b2429782b10b2e08da09fc6df048604fc49f817e827f19c410983670d920874228821f020615642a88597027e08de38483670e7206e41d082f30e290876121817e84071b7c30a83ab0e1103de1d0871481a7185439380510d4e1b2401482430ce2084c3ad821f10ea05fc346406580521852028c0a101a61b24393861509d219c423a8635006609040288203082605940f6853711b1014630a86c909d219c423a8635048200cc0a9868d05520a9c03280510826154c0b280f711d207b41f684ce80a30a9c0e582a3048204f4028803905aa14fc0be420384b609a42f8867081a7034c10e82030db21af4151804b0e9a11d412d82690c5e19ac12080330cf21622101c51704050876151804b03b20282101c1530329034e06983ab0141077e0638154838f031c30a41a5835e0afa059c23f016602e20c1c3050c3d011e0fc8047050e0df41fd415b8306031c277849902b60a820d0c24f041a1bb20c1c0c7030612643844183879611f41dd81830a5608da0c1c0c7068a11e4101415b87961c22074c635006219c202ac1c700aa013401c80bc81870ad4063828b017a07e41be819907f502f614a829300b5025e23283790ee901262f0828d055e0df402a8504802f093c1068016808700242d2401d809217d200bc1a505fd004e02183110566007404b4009802e030c28b822302f6144c05e83cf11aa004c0088009042a0b0c45f80db0146172a061c00f01861f7407481238a2e0652061c0c3001e18bc0638017001e183c014866b02760e8438740c3821e175c06182510511030e061861b01b600f2061c08f029600a44d340178a2a005c063831f001e1c0c18b83d90445005e00785ef0e06198418b80bd03be088c0c2821d06720d1c283818302b6068422b8123002e182406185e704f90c5e2eb8665007a00a406d862904a206a2182c5fd060a1a9c408831583b20b22185c6910bb90c1600786a1021a145c3a98674822f132427941138226045c2e4430383ea095210cc4c7100e08ea0bac21902e9015629a805482a315140a842f587520542178c45d02a10a5614a815085270a4c0a8428b85160542148c29102a10ba6272815085bf137c0a8423b8476054216ec54302a10b3e2a0815085370a6c0a8424f8a360542106c51902a1019e1f3806681df084c0774043841a010a0eec587076d070618f81c0808300a4020408b84e6022a07bc1dd01ed021e11e8086817b0c7c05e418d831a093a150c41d054100860df8020816708fc05942c981421a6a139c0330af20e2c17e426d843e14b407f8636836306c42c2424b86ea05420f4c31f0801066e20d84408037066c00d804483c724b40f141d78a3a0542053c3ad0c11028605381510546147405040cd831a115c01a40a78ce61ac416780d303d2107416486b1019a14a405381d704e6096c13684750c52133c02e859e83af0b242938529066a1ac406681d7091207743148033109a14f4425824a814f029c16441e985921ac429384e9019a19940f482a704da168a0f4c2c90922120435881e503d213c43148539109a00ca167c4e90cc90b2e28b8708859313f438442c7842a221a160c37302a10ade0ec8702856b082c090417382e60542152c26f06ce026416b849509f1098e1c48702835f1784157837d0a0d0226217843108ce116c19383cb035e0df402d839d05fa113c2d08089077201da0a1c32b04c6050a150c85f114a1cc214ec76509b90a6638a813b0ce10a5e10980a28503106c185427d84a211ba117c62900521992063c0c7079a08bc111827d021e0a04144c75303290a0608782510cda14ca13ec07d001e1c0a117c51102a2003c11740c7801e14440a880c7045f08bc03ec1d900f908be339869a818f144c063412181ca20e2064c415090e109a063c12104fa0a04207825100fa0d3c007822306a61444072806d07460ffc06480c712b208bc4d3412185020d3c007827d081e094411183530242187441687528507076431441218a22082c283850308ae048403e82430a910a0603e81d90bdd09f603e81d90cc10286050869a8497152c24e852681730d6c2a440af817202bc47141e1891a158a0edc1fd02f60b020e8c8370cc9062e2e0811f09b6211204cc1d103c2062c13882830132092a031c1bd00c505460ed815084f70d8c27b40a7814e0aaa0edc529078e076c38541a98ffa06520d3c0f109ea069c0d4875684f313441fe84f881db0b4443780ec84e7149c29d853d0762181a137c367061d09ae0df84dc823307f408c42658202085c10f41f3847e05ec0c785e7051a07cc15c421b85e2086a131c64f0a01097e489865d0691068e1a9899a8083082c230823d008202320b8c0330ccd01360d18170808701343ef83110086))) (q (q (ReplayFast.packedGroup 6 0x17c2ee870900e6182202fc04d00be08dc384405f80fa0094026862903fa05ec090860880b7131c12a403b848607f4116825b050e00ec3ab405781ca00a411f818f0c6901360ec804c80a70a1c0c4404d809a006409c810d04ae05dc10f884b0d860b1410b8562809b076409c816f03b208d412e81d9038d00fe408803784ba009438482c90c52182400dc185048605ec0f3801a80130094000804d048600a4338865f001208c401f8465006d013600080250d4e1a5406081e707c604dc26385388037088c0cb81c10462076c07080bf0035009600c838704c601340128138809b098c01281df088d00e617b811f11da2692012c0010032043c3ad89250192241410b82c50936158c2a683df077e019a00fc0db01720a140fc4013821a072402f400b804a013402b805302a1000600f80190002075c0d440018026016c03285a50032002c30a807b020e03fc31a8615005219c4109824303fa1b24151817f0d1a00e403586df0a9a16642b880990e6200041b3807f05f21912035c45303dd00e631a8615020e03fc014867104261b241d586df0a9a15c401c812900d601fa01cc24303fa05a401c80bd012501ee2d280130c6a00a43a8867080eb0bc418040658e12182400c80650026016c039c1f303a10196009805b0c52090c0ed823101c202f202dc019021e075c1444053849e1fac1f9404d85d2009611f82910bce03e4042805a8027002c0098019004a07342d286a6806f070c0264013804a004c00580190b4a00dc3c58614806f043c3c580370bae19c4120813d0ea605cc34640258b4a0092000c2150ea2041c49080010b82160403281a700a604d4407822900f609c404d80d501c61ce440d406588fe123420f833f0a1d014e1b381a709f213cc09a811109b6203c1c784728067090409e815702260bba012c065002605240058019003e18541648075002a009433882410066014c04686df01f603fc039408d882604fc46c82a9054e06ac06c80d1099d014e019838b048208ec029813d019a055c2ef402584421b2401281d7026101d630a80970ce200cc03a808d02c901d608582410d9204f40b9868d00ea1d4a04bc6c9024d02361b384e701ae1b2429f808d02162394203408d842a042c10f80758b0e248405a4065803207fc35340138b4a004c31a81d50031004e00982c9003e1854364800b00321d5428680d70fea1d340e98351032603da00fc8110015004e00c861f06161a9a005c5a502aa078c03e800b047a05d403281fd03ae039a005c0c303c601f40b780150416075c005808d0a920afc02b82e902a20f4c00f820b0a06054412583030025002e00c807d03c605bc00a80a50186263c03e82430416002c06f82b305d205440fb824b03ea004e0f588be801701f40eb8243035a01f41058243001605440b3840d06f2056c036400b80fa029400c820b0486002c0ca83db00260ba404b860b0bf2180c05482f3126a089c1cc401385ea01f405280ab0486082c02d837d00ea059c183801282cf006430582190c0501d612a85050332059c03a41ad873a18220b7c7cf0031039e061807d03f20aea061c0c300fa02f407381e3052a0a7c0b7837d059e083a0b7c1e302de0062061c07d017a078c14581f1035a07e40f182dd049601f400c80c302df1f3c00a40c3852a0a7c05e837d0a0605bc18180c3117d08de00c86b1063907c603e81e300320ab4121829105ba02f407385f90f9e00542eb8236812f0ba404b41e380fa078c0f882670272067c338426784c607c60f1807d04d207c409c82670ce109a630d85f504cf0a4411f80e5045507c60f1807d0032099c2fc82910f9e184c0f880df05d20fc40a841f1803201f4148810d0f9e184c0c481f084cf01f400c82670f9e07643328707030a0372133c28b05221ff432b42638f1600620aac155027108de0c282bd052a08dc05e41e384c609440f142638c52094641b8018846f0df40b78303041e092c45f419f81ca08fc148819f057508ae032822b010b02144ac407d859201f418a8615046b17fc119c31d00310816245852c83ff1a4418e41e383b217d20eac621063905de1e484970a59006600c8727102205da0ddc65d0289000e11e817500ca000c0fe819f83ae07e20bac291047a215c06f4173853608ca05cc23f01b602e40fc80850f39037611f8548813b0a6c0cf823300f204a404e40a58416026622b81d480b300943a8826703c5006600c86a10a4601442d2401980b205dc00c860f005219ac09d80dc8033183c0bb805902ea11f401482430296223c343817302f614c438180990086082c25a83ab0db20e841c4870f05a20bb41798019061204a41b080a4813300a433586bd0e4a087c081854d0aa202641d58725104e1b6202cc60f03fe18bc02c82510409016631781ff0efe19ac11f805901c2179c2f082b9037608ca02cc059040b1f7434341ff82ea08140ff85150b7105d628987030a2e1a1c10a85150b720f5c2d2853302f6183c10f826301fe20b4172802902ea19aa10ec2dd00d9083e03684990a0507de15e83d30a05075611d896502b906b607388d0833f0a6c11a4177856e183a00dc01b033d058e0728039017a0afc105829f03ee0bd40a8820d0899057611d8016827f1854209815d0c6a096c364813f126a0bcc09482d90ce2099c3a88921023e1fd41b486fa827f) (ReplayFast.packedGroup 6 0x400c801f00a100660148001004a039411f8027006e06140d280da802f003c000801700321c2400080a1030600940258027005a01ea025c001014d009635880250c510066000870900020b2400b80190136000402e86090096011e121820b01860ad42a480a5008d01760fe8071013600043048243006a01fa00cc05d002a0c8c00c405d802e082c3b2806080a30c8c383402d805a1992025c0df0cc900b6109875d0c5100960568706803300040608608802f003c00840138cca0a5c340401180021892002c6090003003c00c80170022000400281d70306004c0be80250d9218d434681e50a9e0772012c001000a005c009817d0022075c0c18025021623f4486890f005a0854028402d8c3a19dc33d88a10fda0b6c41481b702c100060028017002200040eb802d007b00f431a402d800a00040eb80130646097400dc7dd0d15000600b8005022e000200bc019002e001400d86710026084c04f873104060d9c037821e8037005c00280130646036433740178002076400b800500ba1a3400d87310ce21b2402580250dbe18d41328213043e04ac48388ad0ab215f42cb802d04de019418983310366062a016c12b005a05340ac405d800a075a028c2c705d615b200dc08f0126006a026c2c70ced012e04d80710109004600083ab01a9001600880050002005c36486a702a61a3405784750c6900961d58000802300040028017002200940ec403d8fba1a32012c001005218d41d08715047e033c346879d00f20f0c286875c802300140008029002e18d40a0805d0d920e8410d80110d1a1cc44428215120e020200cc1d90001005e0628000800b019c32d8213110d0006028803d0bfe000430a80050646184c11d8027016a005a002c61500321d942fa808d000900660008051027a026c0388075049e017a000c5ff00a200f4028806b0c2a012c00c83230c26149c23e80008033012c01285f5003200160568612800302ac01280270112000402684a9000a0b32046c0270192013407f8753011a17ea028c00f00a101be07f806e80a3014430a406f81360342028c5ff0a4602e4028403380660052028c5f900de019c04c80510efe17d2028c09700a20e7417e40518136004c02882fe8133019c0648613013202b42fa409981360216127808480df17e4109875f04be03241098613078e02b4069809b0be9019e033806f0ce213a4353406f818a012c033c06f01c219c40ec813b01ed014604d809900ce11dc028820681c3031403740df8a4e124c06cc77f04b90216033808500f90066047801880df01bc30a40d181320344033406f80de02e607f87510bf101be03780010646184a037c61501b202e429483c90c2601bc2fa40b98eca02e206cc615011e204400c405f80fa22fc02f803e80030a7400040898112000206ac2730001034e1368000801b003400040d181da0002066c2590001032613580008187068c000404180820002038c0710001030608c80008013002409240bf801206e205cc211000101860308000816b0644000402180420002057c0fd000102ae20880008153002430340a5923e0002051c00901dd026e22a800081331754000409788d20002049c2530001009e0138000811f08e4000408d92660002045c0090b4d021e0c68000810b09240004083848e000203fc6b3000101f6193800080f70474000400f801e000203bc00905cd01ce104800080d3128c0004067886a0002032c00905ad017e100800080a30b8c000404d885e0002021c431000100fe21b8000807310e40004037837e0002019c46100010046000802703d2094c0df82fd0b42171c041807707720042012c001010e08f4045401b8002009c0df823b04d607a40a18300803300041838027037e061404484fe8027000401381e902b9002620e8001804a00640098009058a1a4400085ff0052188408681a90f12086a000c0130012196c2ff86b10002013409d83a10d69004e026800110220142004c01900ce00241648013045e006c16581a8802700240268001003204ec00d8033002600dc42e84cd00d204bc07a88f708fe0782019c21300321d5402680090592019c00d870900861c1c000813b0dfe0e943698367003202bc40a805f0b52166c17c830908461d4200dc009009a00641e385dd040a00fa004c067009a000400c80250036088401c803300ca148c28b81a90c3e0304120867912761a943bd800880cb006418e8064806700e4033801b044201340008019004a01cc28b81a90c3e030409e803307160f8c34a82fd0a72131c0bc82fb0d4901ce026881100c900e600d8067004a00e40f983a1047e013400080730cf220440b240738032057c2ee87148073019c00d8029044201340008019004a086c0d4819500e618d402183a104ba18ac1f187ab04ea09dc17d803880e72044026403992ce000401c804c8037006c32c82330d4e145c03d86748037006400d810d03520ebc03985170ce101ce128801b80ce0094039807d0c36006c12e804d00020eac32f82fb0742199a03ec0730032048c03dc001042600940514073809a000440880d30c6901ae408861480cf0004025808f00cd017e0268367000204ec01284f300be09e2033c019063a185202fc4cb00bd019600080510d4d017e48c804d06ce0064186826f05f20b4c316404d80320134012807d0d62)) (q (ReplayFast.packedGroup 6 0xc408800f0d4d001600182c9000e00142ff884b122614a41e481ba800f001400080070bfe002442588fd0d5e051443983070c060e74009860a801300042ff8007060e180c1ce860b05e6212c04540079022001600786148007002c0048003000a003c00840058016000c004800d002a001c1d18004800f002c00c8002800b001400780010dbe03a431a8715098e04b400340158016002400180010486005c14a829f0516223c12d816302920054121821f01fe211c0b440178002090c0b180e5057e0a7c17a83a302a2131c0ec809500f2001400086ff129e1b4a006c00b00060024006801709de07640124017864600041218163029203940fe82bf04b6045400ac1d9045d003600c800d002a1dfc14140158032000400b825b1082005200bc005002a005c00cc1d90cc9005e000812d0062131c0a8824b05820bd401080170dba001c389401784aa0d4c0d08007041a1bf200ac283001b03940198243002a0034412400780020bcc170822504521e9412d850901d60542001c00b0272002c0048523002e000c00385f50bfe02b200bc001000e001400586af11fa18241ce86030bfe17e4305875100270bcc140843c800f002c00480070026006400b8612803305240eb801c802f00040028265049e08842ff802103ae180c30485fb073a08543a9860b01fe0bcc00b83db003e0e640d880b10499005e148815105be01f401f4013801600240038149048a004c3bf85f88027000400285ff0c26061407989a70c12180c2fc8043073a04b420c87a50c15001e2fa825d0012002c003800505220102003c25d0416002c01980c3000e00640d685f900021d4407f81030bfe182430582f30a9a03342af88bf13020f2c210400d841602f41be800d0a0a056c10e40098016005c01480130002006c2668149000a003c36f80e9047e17cc1d180088037008c01587310a2e006a015c0c70212052401e877f0ce20a1406e89830165008e0078731030a003c072802b004619c2015c00101222104082883a802700a400b800b0002004c26686f70159004e0098109043e085c293849d091210f40ec86b0802700040028527109614a400986dd0d8a241c054808b0b6214ec29c82f301760fba009c52708fa03940c2802b0026008e01180dc802701340ec8012805706140c4805304b60df43a7853a8053002c09c80170bfe02b400b85ff0052149c244849d04ca10f2014c001000a00b42ff85270a52212c19a807704c2180a011c03704b60a3c2f0853b06fa016a00bc001001600140158045002e1334011804b002e00041218029099a039400286f7006a052c01c82f31202253c479886d124e111420d825b044e04cc15f857d039609ec16d40398002197c24f867a806b000426686df0ce20bcc4a7886d044e1112011c00b0056011400b83230069005e01a825d018e005c0238634802f000412e803501ca001401d862305e614a41dd89150a4e11f400b861b047e07b41ed806d06be0df41ea83090bc207ec27d82d10166008c01c403b8066082c121854904b6149c23e883109fd00d600080e5001e00d40248001099a001401d804b8c460bcc436894f088a089c30d823f0be500ee0008029099a001443f83e90dee23f435781450b2a15842bd80650076176432f403584ba0a0c0008185006e00cc0438029048601c401a80c306fa018c0b54045801604e4022832300950116025802b04ba17d400580330416011409c852708fa13fc263853907d217e400bc527093a244c1098751110e005a025c5f5001604e4000802b000e133437b887f07d223f435781450af600ec2fc8001000a08f42f9860280770004051812f033500ae000800b005613bc01680e5074618ac0b8849f0d0600ec06f814b0e2900ee03881810075012602b86350ce201c424f810500761a32016c0490c1500ae005825d005600b41d1862b008f031c0198046805b00ac005825d018e012435a87150c5600cc105802c80931824005839c808b001402083f90002012403481ae805b14a42938913066a11f427f84c70a7214ec1d880bb030d00ae000800b04ba00dc0c2800701ca0e8c315803300e200a412184ff005a0afa003c00b04ba00642fa8001030a00dc0198083010e01c427f80c305a20d7c1be830f005601cc0b6823d037a07140a3819d000e0112016c0cd00a9005e08185628017003c0058017000a00b4027804b12a6075c0008367102218d4346875302021c2440c83a10b261c54179895511de02fc0a788a8809f00b4005800512a617d40568614805b000400580050059012e00286df0d5602b4311402d902200ba005c00f002e01ac01681b5052208fc005402d802e00b400082a304ba1b143378031023621040488265016e06dc2a8858d04fd00b6000801700d6001401688110d921b7c3388635042604b40eb868d0fae241c06581cf04e1010e000895d0062170407884d8805b000400282430066082c016804f05d2179a016c001000a090c019820b057e013c16f8054804f00dc01980710085007e000896d0a12236200bc00f002d00660028602802f189400b806b0002001411f83a110221b7c33c8714802f003c312806b10220e8414c4005801e0012008c0e5047e0a440cf822a800b004400283ac80231824183800590221c241d5806a8003003c00082c9000a005c00080110e12) (ReplayFast.packedGroup 2 0x400182c8800300140ec8005000e00241d580d705560aa40e9800f000a000406b88110d921b7c1a880bb016e0e8448887148013003c00280010012204431a83ab005d002600780050002002400388110d9218d41d586df0fea0164338815f048219e404e83930d190026007800302fa20440138634800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h3 h10 h14 h26 h28 h30 h52 h58 h59 h60 h64 h108 h122 h125 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u61 := (R u125 Z3105 125)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z1221,Z2435,(R Z3947 u12 12)⟩,⟨Z520,Z1578,Z2755,(R Z4056 u42 42)⟩,⟨(R u26 Z866 26),Z1817,Z2908,(R Z4133 u42 42)⟩,⟨Z1053,Z2059,Z3505,Z1053⟩⟩,⟨⟨(R Z87 u74 74),Z1341,Z2551,Z3985⟩,⟨(R u14 Z656 14),Z1603,Z2778,Z4073⟩,⟨(R Z912 u90 90),(R u101 Z1895 101),(R u125 (R u121 Z3150 121) 125),Z4152⟩,⟨Z1128,(R u108 Z2253 108),Z3663,Z1128⟩⟩,⟨⟨Z189,Z1428,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4004⟩,⟨(R u71 Z740 71),(R Z1658 u128 128),Z2799,Z4093⟩,⟨Z961,(R u101 Z1937 101),(R u125 Z3252 125),Z961⟩,⟨(R u71 Z1171 71),(R u14 Z2339 14),Z3821,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1556,Z2686,Z4039⟩,⟨Z801,Z1754,Z2837,Z4113⟩,⟨Z1008,Z2022,Z3353,Z1008⟩,⟨Z1198,Z2386,Z3919,Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1225,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3951 u12 12) u42 42)⟩,⟨Z531,Z1582,Z2762,Z4060⟩,⟨(R u26 Z875 26),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z2926 57),(R Z4138 u42 42)⟩,⟨Z1076,(R (R (R Z2168 u74 74) u105 105) u122 122),Z3550,Z1076⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3990 u42 42)⟩,⟨(R u7 Z707 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2784,Z4078⟩,⟨Z917,Z1905,(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190),Z4157⟩,⟨(R u7 Z1137 7),(R u108 Z2262 108),Z3670,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z2641 u113 113) u123 123),Z4009⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1677 1) 37),Z2807,Z4099⟩,⟨Z970,(R u101 Z1941 101),Z3318,Z970⟩,⟨Z1177,(R u14 Z2349 14),Z3854,Z1177⟩⟩,⟨⟨(R u7 Z344 7),Z1560,(R Z2698 u124 124),Z4043⟩,⟨(R Z806 u78 78),Z1758,Z2855,Z4117⟩,⟨Z1017,Z2029,Z3386,Z1017⟩,⟨Z1202,Z2394,Z3926,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1229,(R Z2485 u128 128),(R Z3955 u12 12)⟩,⟨(R u108 Z581 108),Z1586,Z2767,Z4065⟩,⟨(R Z887 u2 2),Z1867,(R u125 (R u121 Z3132 121) 125),Z4142⟩,⟨(R (R Z1097 u30 30) u150 150),Z2188,Z3613,(R (R Z1097 u30 30) u150 150)⟩⟩,⟨⟨(R (R (R Z163 u2 2) u3 3) u12 12),(R Z1388 u89 89),(R (R Z2589 u113 113) u122 122),Z3994⟩,⟨(R u7 Z716 7),Z1635,Z2791,(R Z4085 u42 42)⟩,⟨Z935,(R u37 Z1910 37),Z3204,Z4163⟩,⟨(R u7 Z1145 7),(R u37 Z2278 37),Z3753,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z322 71),Z1530,(R (R Z2646 u113 113) u123 123),Z4013⟩,⟨Z768,Z1712,Z2815,Z4104⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 (R u7 Z1971 7) 37),Z3322,(R (R (R Z992 u28 28) u52 52) u148 148)⟩,⟨Z1186,Z2366,Z3900,Z1186⟩⟩,⟨⟨(R u71 Z367 71),Z1565,(R u37 Z2710 37),Z4048⟩,⟨(R u1 Z821 1),Z1765,Z2863,Z4122⟩,⟨Z1021,Z2048,Z3424,Z1021⟩,⟨Z1209,Z2411,Z3936,Z1209⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1248 57),(R u57 Z2499 57),Z3980⟩,⟨(R u14 Z602 14),Z1591,Z2771,Z4069⟩,⟨Z903,(R u101 Z1889 101),(R u125 (R u121 Z3142 121) 125),Z4147⟩,⟨Z1122,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3644,Z1122⟩⟩,⟨⟨Z184,(R Z1392 u123 123),(R Z2593 u122 122),Z4000⟩,⟨(R u7 Z723 7),(R Z1654 u128 128),Z2795,Z4089⟩,⟨Z948,(R u101 Z1933 101),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z948⟩,⟨(R u71 Z1158 71),(R u125 (R u101 Z2322 101) 125),Z3811,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1551 u78 78) u90 90),Z2679,Z4035⟩,⟨Z778,Z1749,Z2830,Z4108⟩,⟨Z999,(R u101 (R u71 Z1997 71) 101),Z3327,Z999⟩,⟨Z1194,(R Z2377 u78 78),Z3910,Z1194⟩⟩,⟨⟨Z493,Z1571,(R u125 (R u101 Z2734 101) 125),Z4052⟩,⟨(R u65 Z843 65),(R Z1791 u3 3),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4129⟩,⟨Z1028,Z2054,Z3488,Z1028⟩,⟨Z1215,Z2427,(R Z3943 u12 12),Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1222,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3948 u12 12)⟩,⟨Z522,Z1579,Z2757,Z4057⟩,⟨(R u26 Z869 26),Z1818,(R Z2909 u128 128),(R Z4134 u42 42)⟩,⟨Z1054,(R u57 Z2076 57),Z3506,Z1054⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1353,Z2560,Z3987⟩,⟨(R u14 (R u10 Z659 10) 14),Z1606,Z2780,Z4074⟩,⟨(R Z914 u90 90),(R u101 Z1896 101),Z3158,Z4153⟩,⟨Z1129,(R u108 Z2256 108),Z3665,Z1129⟩⟩,⟨⟨Z285,Z1437,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4005⟩,⟨(R u71 Z745 71),Z1659,Z2803,Z4094⟩,⟨Z964,(R u101 Z1938 101),Z3257,Z964⟩,⟨(R u71 Z1172 71),Z2343,Z3823,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1557,Z2689,Z4040⟩,⟨Z802,Z1755,Z2839,(R Z4114 u42 42)⟩,⟨Z1009,Z2023,Z3382,Z1009⟩,⟨Z1199,Z2388,Z3920,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1226,(R u108 Z2468 108),(R Z3952 u12 12)⟩,⟨Z535,Z1583,Z2764,Z4061⟩,⟨Z877,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z2927 57),(R Z4139 u42 42)⟩,⟨Z1077,Z2170,Z3551,Z1077⟩⟩,⟨⟨Z141,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3991⟩,⟨(R u7 Z710 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2786,Z4079⟩,⟨Z922,(R u37 Z1906 37),(R (R (R (R Z3183 u30 30) u58 58) u61 61) u190 190),Z4158⟩,⟨(R u7 Z1139 7),(R u108 Z2264 108),Z3689,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z2642 u113 113) u123 123),Z4010⟩,⟨Z758,(R u37 (R u1 Z1678 1) 37),Z2808,Z4100⟩,⟨Z971,Z1957,Z3319,Z971⟩,⟨Z1182,Z2356,Z3866,Z1182⟩⟩,⟨⟨(R u71 Z363 71),Z1562,Z2700,Z4044⟩,⟨Z811,Z1760,Z2856,Z4118⟩,⟨Z1018,Z2030,Z3388,Z1018⟩,⟨Z1203,Z2395,Z3928,Z1203⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 (R u26 Z1239 26) 57),(R u57 Z2490 57),(R Z3956 u12 12)⟩,⟨(R u108 Z590 108),Z1588,Z2768,Z4066⟩,⟨Z891,(R u37 Z1876 37),(R u125 (R u121 Z3136 121) 125),Z4143⟩,⟨(R (R Z1098 u30 30) u150 150),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3632,(R (R Z1098 u30 30) u150 150)⟩⟩,⟨⟨Z179,(R (R Z1389 u89 89) u123 123),(R Z2590 u113 113),Z3995⟩,⟨(R u7 Z719 7),Z1644,Z2792,(R Z4086 u42 42)⟩,⟨(R Z938 u3 3),(R u37 Z1911 37),(R (R Z3210 u122 122) u128 128),Z4164⟩,⟨(R u7 Z1146 7),(R u37 Z2281 37),Z3754,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z327 71),Z1535,Z2674,Z4015⟩,⟨(R u14 Z772 14),Z1724,Z2817,(R Z4105 u42 42)⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 (R u7 Z1973 7) 37),Z3323,(R (R (R Z994 u28 28) u52 52) u148 148)⟩,⟨Z1187,Z2367,Z3902,Z1187⟩⟩,⟨⟨(R u71 Z370 71),Z1566,(R u37 Z2712 37),Z4049⟩,⟨(R u1 Z823 1),Z1773,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4123⟩,⟨Z1022,Z2049,Z3425,Z1022⟩,⟨Z1210,Z2412,Z3938,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z1253 57),(R u57 Z2503 57),Z3982⟩,⟨Z637,Z1592,Z2772,(R Z4070 u42 42)⟩,⟨Z906,(R u101 Z1890 101),(R u125 (R u121 Z3143 121) 125),Z4148⟩,⟨Z1124,(R (R Z2222 u105 105) u123 123),Z3645,Z1124⟩⟩,⟨⟨Z185,(R (R Z1393 u89 89) u123 123),Z2594,Z4001⟩,⟨(R u7 Z725 7),(R Z1655 u128 128),Z2796,Z4090⟩,⟨Z950,(R u101 Z1934 101),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z950⟩,⟨(R u71 Z1161 71),Z2329,Z3816,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1553,Z2680,Z4036⟩,⟨Z790,Z1750,Z2832,Z4109⟩,⟨Z1000,(R u101 (R u71 Z1999 71) 101),Z3328,Z1000⟩,⟨Z1195,Z2382,Z3913,Z1195⟩⟩,⟨⟨Z512,Z1572,(R u125 (R u101 Z2740 101) 125),Z4053⟩,⟨(R u65 Z849 65),Z1799,Z2904,Z4130⟩,⟨Z1032,Z2056,Z3491,Z1032⟩,⟨Z1217,Z2430,(R Z3944 u12 12),Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1223,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3949 u12 12)⟩,⟨Z525,Z1580,Z2758,Z4058⟩,⟨Z871,Z1819,(R Z2910 u128 128),(R Z4135 u42 42)⟩,⟨(R Z1073 u69 69),(R (R Z2086 u9 9) u42 42),Z3524,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1355,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3988⟩,⟨(R u14 (R u10 Z663 10) 14),Z1614,Z2781,Z4075⟩,⟨(R Z915 u90 90),(R u101 Z1899 101),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z4154⟩,⟨(R u7 Z1132 7),(R u108 Z2258 108),Z3666,(R u7 Z1132 7)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R (R Z1444 u90 90) u124 124),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4007⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1666 1) 37),Z2804,Z4095⟩,⟨Z966,(R u101 Z1939 101),(R (R Z3262 u123 123) u128 128),Z966⟩,⟨(R u71 Z1174 71),(R u14 Z2344 14),Z3824,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z342 7),Z1558,Z2692,(R Z4041 u42 42)⟩,⟨Z803,Z1756,Z2841,(R Z4115 u42 42)⟩,⟨Z1012,Z2025,Z3384,Z1012⟩,⟨Z1200,Z2389,(R Z3922 u42 42),Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1227,Z2470,(R Z3953 u12 12)⟩,⟨Z577,Z1584,Z2765,Z4063⟩,⟨(R u26 Z879 26),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z2928 57),Z4140⟩,⟨Z1083,Z2183,Z3609,Z1083⟩⟩,⟨⟨Z160,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2579,Z3992⟩,⟨(R u7 Z713 7),Z1633,Z2788,Z4080⟩,⟨Z926,(R u37 Z1907 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4160⟩,⟨(R u7 Z1141 7),(R u108 Z2267 108),Z3690,(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z2643 u113 113),Z4011⟩,⟨(R u14 Z761 14),(R u101 (R u65 Z1692 65) 101),Z2811,Z4101⟩,⟨Z973,Z1958,Z3320,Z973⟩,⟨Z1183,Z2358,Z3868,Z1183⟩⟩,⟨⟨(R u71 Z364 71),Z1563,(R u37 Z2703 37),Z4045⟩,⟨(R u1 Z814 1),Z1761,Z2858,Z4119⟩,⟨Z1019,Z2031,Z3390,Z1019⟩,⟨Z1205,Z2401,Z3930,Z1205⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 (R u26 Z1242 26) 57),(R u57 Z2493 57),(R Z3958 u12 12)⟩,⟨(R Z593 u74 74),Z1589,Z2769,Z4067⟩,⟨Z894,(R u37 Z1885 37),(R u125 (R u121 Z3137 121) 125),Z4145⟩,⟨Z1116,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3635,Z1116⟩⟩,⟨⟨Z181,(R (R Z1390 u89 89) u123 123),(R (R Z2591 u113 113) u122 122),Z3997⟩,⟨(R u7 Z720 7),Z1646,Z2793,Z4087⟩,⟨(R Z940 u3 3),(R u37 Z1913 37),Z3211,Z4167⟩,⟨(R u7 Z1148 7),(R u37 Z2285 37),Z3756,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z328 71),Z1541,Z2676,Z4016⟩,⟨(R u14 Z773 14),(R (R Z1734 u2 2) u42 42),Z2824,Z4106⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u37 (R u7 Z1974 7) 37),Z3324,(R (R (R Z995 u28 28) u52 52) u148 148)⟩,⟨Z1191,Z2369,Z3906,Z1191⟩⟩,⟨⟨Z386,Z1568,(R u37 Z2716 37),Z4050⟩,⟨(R u1 Z825 1),(R Z1787 u3 3),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4125⟩,⟨Z1023,Z2051,Z3427,Z1023⟩,⟨Z1212,Z2414,(R Z3940 u12 12),Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u26 (R u10 Z1296 10) 26),Z2541,Z3983⟩,⟨(R (R Z649 u69 69) u78 78),Z1597,Z2773,Z4071⟩,⟨Z909,(R u101 Z1891 101),(R u125 (R u121 Z3144 121) 125),Z4149⟩,⟨Z1125,(R u108 Z2250 108),Z3651,Z1125⟩⟩,⟨⟨Z186,Z1425,Z2606,Z4002⟩,⟨(R u71 Z736 71),(R Z1656 u128 128),Z2797,Z4091⟩,⟨Z952,(R u101 Z1935 101),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z952⟩,⟨(R u71 Z1167 71),Z2332,Z3818,(R u71 Z1167 71)⟩⟩,⟨⟨Z334,Z1554,Z2683,Z4037⟩,⟨Z791,Z1752,Z2833,Z4110⟩,⟨Z1002,(R u101 (R u71 Z2000 71) 101),Z3351,Z1002⟩,⟨Z1196,Z2383,Z3914,Z1196⟩⟩,⟨⟨(R (R (R Z514 u3 3) u9 9) u12 12),Z1574,Z2753,Z4054⟩,⟨(R (R Z859 u89 89) u113 113),Z1813,(R Z2906 u128 128),Z4131⟩,⟨(R Z1046 u5 5),Z2057,Z3500,(R Z1046 u5 5)⟩,⟨Z1219,Z2432,(R Z3945 u12 12),Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1224,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3950 u12 12)⟩,⟨Z529,Z1581,Z2760,Z4059⟩,⟨(R u26 Z873 26),Z1822,(R Z2911 u128 128),(R Z4136 u42 42)⟩,⟨(R Z1075 u69 69),(R u108 Z2154 108),Z3545,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1358,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3989⟩,⟨(R u14 (R u10 Z665 10) 14),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2783,Z4077⟩,⟨(R Z916 u90 90),(R u101 (R Z1904 u69 69) 101),(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190),Z4156⟩,⟨(R u7 Z1135 7),(R u108 Z2260 108),Z3668,(R u7 Z1135 7)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R Z1469 u30 30) u61 61) u157 157),Z2630,(R Z4008 u42 42)⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1672 1) 37),Z2806,Z4096⟩,⟨Z969,(R u101 Z1940 101),Z3317,Z969⟩,⟨(R u71 Z1175 71),(R u14 Z2345 14),Z3825,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z343 7),Z1559,(R Z2694 u124 124),Z4042⟩,⟨Z804,Z1757,Z2843,Z4116⟩,⟨Z1016,Z2028,Z3385,Z1016⟩,⟨Z1201,Z2392,Z3924,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1228,(R u108 Z2479 108),(R Z3954 u12 12)⟩,⟨(R u108 Z579 108),Z1585,Z2766,Z4064⟩,⟨(R u26 Z882 26),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z4141⟩,⟨Z1089,Z2185,Z3610,Z1089⟩⟩,⟨⟨(R (R (R Z162 u2 2) u3 3) u12 12),Z1384,(R (R Z2588 u113 113) u122 122),Z3993⟩,⟨(R u7 Z714 7),Z1634,Z2790,Z4082⟩,⟨Z932,(R u37 Z1908 37),(R u125 Z3192 125),Z4161⟩,⟨(R u7 Z1143 7),(R (R u108 Z2270 108) u124 124),Z3703,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1528,(R (R Z2644 u113 113) u123 123),Z4012⟩,⟨(R u14 Z762 14),(R u101 (R u65 Z1698 65) 101),Z2813,Z4102⟩,⟨Z982,(R u37 (R u7 Z1962 7) 37),Z3321,Z982⟩,⟨Z1184,Z2361,(R Z3896 u12 12),Z1184⟩⟩,⟨⟨(R u71 Z366 71),Z1564,(R u37 Z2706 37),Z4046⟩,⟨(R u1 Z817 1),Z1763,Z2859,Z4121⟩,⟨Z1020,Z2035,Z3422,Z1020⟩,⟨Z1207,Z2404,Z3932,Z1207⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 (R u26 Z1244 26) 57),(R u57 Z2497 57),(R Z3959 u12 12)⟩,⟨Z599,Z1590,Z2770,Z4068⟩,⟨Z902,(R u37 (R Z1888 u5 5) 37),(R u125 (R u121 Z3138 121) 125),Z4146⟩,⟨Z1119,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3641,Z1119⟩⟩,⟨⟨Z183,(R (R Z1391 u89 89) u123 123),(R (R Z2592 u113 113) u122 122),Z3998⟩,⟨(R u7 Z722 7),Z1653,Z2794,Z4088⟩,⟨Z945,(R u101 Z1932 101),Z3231,Z945⟩,⟨(R u7 Z1149 7),(R u125 (R u101 Z2316 101) 125),Z3757,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1547 u78 78) u90 90),Z2677,Z4034⟩,⟨(R u14 Z774 14),(R (R Z1737 u2 2) u42 42),Z2829,Z4107⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 (R u71 Z1988 71) 101),Z3325,(R (R (R Z996 u28 28) u52 52) u148 148)⟩,⟨Z1193,Z2372,Z3908,Z1193⟩⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z1569,(R u101 Z2729 101),Z4051⟩,⟨(R u65 Z840 65),(R Z1788 u3 3),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4128⟩,⟨Z1025,Z2053,Z3430,Z1025⟩,⟨Z1213,Z2418,(R Z3941 u12 12),Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2548,Z3984⟩,⟨(R u14 (R u10 Z653 10) 14),Z1598,Z2776,Z4072⟩,⟨(R Z911 u90 90),(R u101 Z1892 101),(R u125 (R u121 Z3149 121) 125),Z4151⟩,⟨Z1126,(R u108 Z2251 108),Z3661,Z1126⟩⟩,⟨⟨Z187,Z1426,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4003⟩,⟨(R u71 Z739 71),(R Z1657 u128 128),Z2798,Z4092⟩,⟨Z958,(R u101 Z1936 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z958⟩,⟨(R u71 Z1169 71),(R u14 Z2333 14),Z3820,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1555,Z2685,Z4038⟩,⟨Z794,Z1753,Z2834,Z4112⟩,⟨Z1004,Z2011,Z3352,Z1004⟩,⟨Z1197,Z2385,Z3916,Z1197⟩⟩,⟨⟨(R (R (R Z515 u3 3) u9 9) u12 12),Z1577,Z2754,Z4055⟩,⟨Z864,Z1814,(R Z2907 u128 128),(R Z4132 u42 42)⟩,⟨Z1051,Z2058,Z3501,Z1051⟩,⟨Z1220,Z2434,(R Z3946 u12 12),Z1220⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
