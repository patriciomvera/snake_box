import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2080779 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 2031811) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 130303739076749) (lf 68725987057749) (lf 3408153)) (node (lf 11879456905) (lf 4362526773) (lf 108203214782563847118798918) (lf 3408225)) (node (lf 32437673631771) (lf 125907840311429) (lf 8855504637150434525356) (lf 16912539772)) (node (lf 11476967587) (lf 14295916691) (lf 16846119099) (lf 100067638165556))) (node (node (node (lf 9463472261) (lf 15436734566) (lf 9463472261) (lf 9463472261)) (lf 16040452263) (lf 139103053652125) (lf 3195179)) (node (lf 46731190509587) (lf 138001528627387) (lf 62129454243881) (lf 3408241)) (node (lf 10478164982626875768844) (lf 99135754527527676485877828) (lf 13577312605488242360368) (lf 125354526933016)) (node (lf 125905692565667) (lf 119311307415701) (lf 1153060609606910172) (lf 102266795671606))) (node (node (node (lf 40134925950981) (lf 2031830) (lf 40134925950981) (lf 40134925950981)) (lf 97318457409680) (lf 141302345490653) (lf 3350935)) (node (lf 117110136316053) (lf 1135011022429847708) (lf 16846266603) (lf 3539325)) (node (lf 12819095707) (lf 5436448781) (lf 1007667) (lf 16644276252)) (node (lf 100617059360931) (lf 999917328870719638) (lf 141304224686305) (lf 13087752250))) (node (node (lf 9961593105864873607174) (lf 3557072917) (lf 1876069) (lf 3539273)) (node (lf 118209782145171) (lf 4362592305) (lf 68726792429613) (lf 12214255623)) (node (lf 87046200935750735069642768) (lf 1827023) (lf 17181909224) (lf 16107044904)) (node (lf 10994736881380318601250) (lf 1008925627905638552) (lf 3227913) (lf 1753152)))) (node (node (node (node (lf 1597573) (lf 1753160) (lf 1597573) (lf 1597573)) (lf 8707709974640019669132) (lf 68725718556701) (lf 3277083)) (node (lf 1812111379) (lf 4362526745) (lf 128108608413863) (lf 3514795)) (node (lf 10404368998033204142098) (lf 1026937276495052932) (lf 7584211047) (lf 98966247473176)) (node (lf 15235080355) (lf 1744981) (lf 208915598884972) (lf 13087703092))) (node (node (node (lf 11074183301) (lf 16913129596) (lf 11074183301) (lf 11074183301)) (lf 62125695688745) (lf 6510338139) (lf 3457325)) (node (lf 83417800140907063963435012) (lf 9224227824150620029082) (lf 57731139051561) (lf 3506545)) (node (lf 8117414155484147122316) (lf 12175328519692063703106) (lf 141303419347177) (lf 138548666662936)) (node (lf 125905692565637) (lf 972894631594852500) (lf 1153060608667254972) (lf 12214403126))) (node (node (node (lf 40134926082057) (lf 138553498501216) (lf 40134926082057) (lf 40134926082057)) (lf 3959873587) (lf 1859683) (lf 3473729)) (node (lf 6641530511650192507012) (lf 4362592311) (lf 1941613) (lf 3441023)) (node (lf 14966841503) (lf 15906480325) (lf 13651140118577370775602) (lf 12482723880)) (node (lf 1035923583015338118) (lf 48933972287513) (lf 3227907) (lf 14362820666))) (node (node (lf 1302663) (lf 103915996881045) (lf 13134568224772871192612) (lf 3178833)) (node (lf 7896026205551422750854) (lf 565315) (lf 139104127639781) (lf 1105984)) (node (lf 123705863938201) (lf 62127843418185) (lf 1024123) (lf 100067101294636)) (node (lf 1053937981860438178) (lf 104576584825608357357961242) (lf 3211535) (lf 16107044928)))) (node (node (node (node (lf 1597587) (lf 16107044936) (lf 1597587) (lf 1597587)) (lf 7449468971) (lf 139103053766813) (lf 3522845)) (node (lf 10134659219) (lf 3557105689) (lf 1044962122311188646) (lf 3424613)) (node (lf 120409073868947) (lf 963883583311200390) (lf 7449927727) (lf 10201096216)) (node (lf 55528088969251) (lf 12544182333624451366932) (lf 141304224768237) (lf 116560312827956))) (node (node (node (lf 188423) (lf 126458065109076) (lf 188423) (lf 188423)) (lf 62125695672361) (lf 123710025162911) (lf 3522869)) (node (lf 99516339626131) (lf 103916399665309) (lf 136905372803303) (lf 3187075)) (node (lf 4228128799) (lf 1925325) (lf 9445818464106941382832) (lf 100066027552796)) (node (lf 1026919682161262724) (lf 119311441748119) (lf 7449862207) (lf 14362787894))) (node (node (node (lf 1155085) (lf 131956831289446) (lf 1155085) (lf 1155085)) (lf 12148170915) (lf 7181492323) (lf 3211591)) (node (lf 1237015) (lf 4228341807) (lf 59930565189677) (lf 10200743943)) (node (lf 53330676293663) (lf 8707854109071898083468) (lf 1859795) (lf 589864)) (node (lf 7046766629) (lf 136904298930391) (lf 3350935) (lf 16644522042))) (node (node (lf 1695919) (lf 846776247694688404) (lf 130307766132901) (lf 3473749)) (node (lf 119307280507029) (lf 1614019) (lf 132507057823917) (lf 1695879)) (node (lf 1008894837821472912) (lf 62127843385361) (lf 1007723) (lf 13892943916)) (node (lf 26941055082509) (lf 14967070875) (lf 3326223) (lf 1695811)))) (node (node (node (node (lf 1409392645) (lf 1753167) (lf 1409392645) (lf 1409392645)) (lf 11745452199) (lf 139103322218653) (lf 3227943)) (node (lf 7748434236364146507923) (lf 11585104751532957909034) (lf 62129454243941) (lf 3457383)) (node (lf 18143888236557) (lf 48933703852101) (lf 1076488969238724782) (lf 13892780056)) (node (lf 55528088969221) (lf 119311307530389) (lf 141304224653533) (lf 126455917625396))) (node (node (node (lf 1237127) (lf 15034138720) (lf 1237127) (lf 1237127)) (lf 62125695639569) (lf 12986944728738600517712) (lf 3277113)) (node (lf 99516339658901) (lf 139100905971885) (lf 7449976939) (lf 3416479)) (node (lf 6375858207) (lf 1925315) (lf 974931) (lf 14362574876)) (node (lf 56628003282983) (lf 999917878962176198) (lf 1720442135247568958) (lf 131953610063926))) (node (node (node (lf 9887797112474236461060) (lf 138554572243056) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12282388627) (lf 15369789603) (lf 3408201)) (node (lf 118207768879251) (lf 105015911309487) (lf 62129722662957) (lf 1105960)) (node (lf 35736342732817) (lf 778319) (lf 974951) (lf 1753128)) (node (lf 32438747504683) (lf 123709622493337) (lf 3482023) (lf 589888))) (node (node (lf 5436088337) (lf 104465887019174) (lf 1044961022799544484) (lf 3490139)) (node (lf 972861642219094152) (lf 1613893) (lf 139104127590605) (lf 15301927012)) (node (lf 2885984291) (lf 6107603027) (lf 16980599019) (lf 125355869110316)) (node (lf 11068532859376786243596) (lf 53332555816989) (lf 3211543) (lf 1753283))))) (node (node (node (node (node (lf 1106053) (lf 16913031292) (lf 1106053) (lf 1106053)) (lf 6936768500368374268044) (lf 53332555767837) (lf 3424537)) (node (lf 14026940553) (lf 3691421737) (lf 108203214782563847118798886) (lf 3440993)) (node (lf 32437539397651) (lf 125908377182341) (lf 9298226494919463764140) (lf 85772107743256)) (node (lf 12013838499) (lf 14698602707) (lf 1135045110511911098) (lf 102266661453876))) (node (node (node (lf 10000343173) (lf 16107823216) (lf 10000343173) (lf 10000343173)) (lf 16040583343) (lf 9298167940976811278492) (lf 3244331)) (node (lf 46731190542357) (lf 138001528610971) (lf 57731273269289) (lf 3441009)) (node (lf 121506572230805) (lf 99135754527523827993837576) (lf 13577312604388730732592) (lf 126454038577176)) (node (lf 125906229436579) (lf 121510330671253) (lf 1153060609606910140) (lf 12214337590))) (node (node (node (lf 22541666230281) (lf 16913186940) (lf 22541666230281) (lf 22541666230281)) (lf 131953275027600) (lf 141302345490593) (lf 3375425)) (node (lf 99516339626117) (lf 1135011022027194524) (lf 16846282987) (lf 3359103)) (node (lf 14966579355) (lf 5167947789) (lf 811091) (lf 11543085096)) (node (lf 127005875298467) (lf 1777753) (lf 141303956250849) (lf 12482838586))) (node (node (lf 1302673) (lf 1387137825643986964) (lf 13134568226422340206660) (lf 3195211)) (node (lf 118209782210711) (lf 4362592289) (lf 59930162339885) (lf 12214919222)) (node (lf 88521357631641) (lf 1958095) (lf 17181909208) (lf 2031656)) (node (lf 102816082665643) (lf 6376104027) (lf 3178765) (lf 15033172032)))) (node (node (node (node (lf 1204359) (lf 15033172040) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 68725718491165) (lf 3326235)) (node (lf 1812127763) (lf 3691323417) (lf 127008828350631) (lf 3539297)) (node (lf 10404369013426501148690) (lf 1630279) (lf 62129856897071) (lf 100065759117336)) (node (lf 12013887651) (lf 46734814781461) (lf 208915598884956) (lf 12080185396))) (node (node (node (lf 13221666949) (lf 14363033684) (lf 13221666949) (lf 13221666949)) (lf 62126769446959) (lf 6510338079) (lf 3522861)) (node (lf 86321931657363) (lf 9224227824150619963546) (lf 62129453998121) (lf 3359091)) (node (lf 8117414157133615890572) (lf 1695949) (lf 9445818464107210014928) (lf 10469310492)) (node (lf 125906229436549) (lf 990909030104334484) (lf 8255299679) (lf 12214460470))) (node (node (node (lf 79791760533807327459983364) (lf 126459138850916) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3959840803) (lf 6913040483) (lf 3506497)) (node (lf 7822122132367603810436) (lf 4362592303) (lf 62129722712165) (lf 3473791)) (node (lf 1318945) (lf 13758931085) (lf 2056419) (lf 524328)) (node (lf 1035927981531652230) (lf 53332287234073) (lf 3252619) (lf 123157785346106))) (node (node (lf 1433735) (lf 103366241173668) (lf 13134568226422339960868) (lf 3375445)) (node (lf 1253401) (lf 581699) (lf 130307900350637) (lf 1597575)) (node (lf 123705863905425) (lf 62128917192781) (lf 8389615723) (lf 102266124582956)) (node (lf 1053944579064430763) (lf 14967087323) (lf 3244303) (lf 2031680)))) (node (node (node (node (lf 1597603) (lf 2031688) (lf 1597603) (lf 1597603)) (lf 11879702695) (lf 123709890928845) (lf 3178785)) (node (lf 10403094675) (lf 4362412057) (lf 1071984270166769830) (lf 3457381)) (node (lf 981871590655615122) (lf 1035941177349128326) (lf 110620845065368920025317422) (lf 13087473688)) (node (lf 29140078370853) (lf 12544200348022960848916) (lf 141304224768221) (lf 14362771508))) (node (node (node (lf 319495) (lf 131955623329876) (lf 319495) (lf 319495)) (lf 62126769446957) (lf 1008928926708908190) (lf 3424567)) (node (lf 117108525670547) (lf 139100906021045) (lf 136905372803301) (lf 3219847)) (node (lf 6375612447) (lf 1794255) (lf 9445818463007429755056) (lf 10469507100)) (node (lf 1026919682631049348) (lf 119311441649815) (lf 1720442135784570974) (lf 123157516910646))) (node (node (node (lf 24740957921293) (lf 16644882534) (lf 24740957921293) (lf 24740957921293)) (lf 12148170899) (lf 6913024035) (lf 3227975)) (node (lf 17044108140563) (lf 4228341791) (lf 68726792478765) (lf 10201653272)) (node (lf 18143888220177) (lf 1695823) (lf 1859763) (lf 647208)) (node (lf 89464347790445215167578120) (lf 123709622509721) (lf 3416479) (lf 138550948364346))) (node (node (lf 927837191354318982) (lf 103366241058964) (lf 128108474179749) (lf 3490133)) (node (lf 119307817394327) (lf 1630403) (lf 139104396091597) (lf 14228185172)) (node (lf 1008894837687255184) (lf 62128917192721) (lf 1007707) (lf 116559775957036)) (node (lf 59926672416805) (lf 14698569883) (lf 3358995) (lf 1695939)))) (node (node (node (node (lf 4630618117) (lf 1753295) (lf 4630618117) (lf 4630618117)) (lf 12819226795) (lf 139103053717709) (lf 3309863)) (node (lf 1220629) (lf 11585104751532957909018) (lf 57731273498697) (lf 3211631)) (node (lf 51129505521691) (lf 44535120437257) (lf 1974385) (lf 116558433779736)) (node (lf 55528357404677) (lf 121510330785941) (lf 141304224653501) (lf 131953475846196))) (node (node (node (lf 1368199) (lf 15302574180) (lf 1368199) (lf 1368199)) (lf 62126769446929) (lf 12986944728738600517664) (lf 3326265)) (node (lf 117108525703317) (lf 139100905971869) (lf 7315742763) (lf 3441021)) (node (lf 10805829783) (lf 1925339) (lf 974899) (lf 123155772080156)) (node (lf 56628540153895) (lf 999917878962176150) (lf 1720439936224313406) (lf 16644489270))) (node (node (node (lf 95118293082253) (lf 16913465468) (lf 95118293082253) (lf 95118293082253)) (lf 12550824099) (lf 15772475619) (lf 3424585)) (node (lf 100615985504407) (lf 105015911309471) (lf 68727060930637) (lf 11543830572)) (node (lf 53330676293661) (lf 909391) (lf 974903) (lf 15033172008)) (node (lf 58826892337187) (lf 136903762026649) (lf 3514795) (lf 647232))) (node (node (lf 5436219409) (lf 104465887019158) (lf 1062975421309026468) (lf 3318163)) (node (lf 972865490711134344) (lf 46734412161093) (lf 139104127590573) (lf 16107233392)) (node (lf 3422904355) (lf 5704933395) (lf 16980599003) (lf 126455380754476)) (node (lf 130303739125925) (lf 68725718605909) (lf 3277079) (lf 15302418532))))) (node (node (node (node (node (lf 1204357) (lf 1695816) (lf 1204357) (lf 1204357)) (lf 8707655931444491223180) (lf 68725987057693) (lf 3522841)) (node (lf 11879587985) (lf 3691421721) (lf 108203214782563847118569510) (lf 3473761)) (node (lf 50029725442067) (lf 954875284410613892) (lf 1957999) (lf 10200875032)) (node (lf 15235063971) (lf 14430134419) (lf 2072701) (lf 12080119860))) (node (node (node (lf 11074084997) (lf 2031695) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 9298154428528259072156) (lf 3309867)) (node (lf 46730922074117) (lf 7010609527555859234970) (lf 62129454227529) (lf 3457393)) (node (lf 121508719763613) (lf 99135754527527676485877768) (lf 141303419363565) (lf 131951596797976)) (node (lf 99517413499013) (lf 990910679573217476) (lf 1153060609606779068) (lf 12214362166))) (node (node (node (lf 40133852274697) (lf 125359358771296) (lf 40133852274697) (lf 40133852274697)) (lf 1466419) (lf 141302345474209) (lf 3408193)) (node (lf 117110136348821) (lf 1564735) (lf 16846250155) (lf 3383707)) (node (lf 12819095703) (lf 7315496973) (lf 811059) (lf 12080021544)) (node (lf 127005875364007) (lf 53332287332425) (lf 141304157569248) (lf 13893058618))) (node (node (lf 1433745) (lf 103915996995749) (lf 13134568226422340206628) (lf 3244363)) (node (lf 6715326495144419672198) (lf 4362477601) (lf 139104396091627) (lf 12483354682)) (node (lf 123705863954585) (lf 1712209) (lf 16712007896) (lf 16912449576)) (node (lf 102815948431523) (lf 6376087579) (lf 3293453) (lf 15301640256)))) (node (node (node (node (lf 1335431) (lf 15301640264) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 123709890978005) (lf 3391773)) (node (lf 3422773267) (lf 4362510377) (lf 1071984270166999238) (lf 3375461)) (node (lf 102815008792731) (lf 12027628456416746422278) (lf 7584210991) (lf 102264782405656)) (node (lf 8338730055520019054755) (lf 12544200349672429731908) (lf 1711436586065690716) (lf 12080242740))) (node (node (node (lf 13221798021) (lf 123159530176596) (lf 13221798021) (lf 13221798021)) (lf 35737416605737) (lf 12913153249393756454942) (lf 3424565)) (node (lf 99516071190675) (lf 9224218816401005428890) (lf 132506789404901) (lf 3252619)) (node (lf 2214846491) (lf 1679555) (lf 8892402629997261095088) (lf 94568469331996)) (node (lf 1026919682631049378) (lf 990910679573102740) (lf 7986864191) (lf 13893025846))) (node (node (node (lf 79791760605864921497911300) (lf 131956697071716) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12282405043) (lf 7181475939) (lf 3522881)) (node (lf 7822230218758660702340) (lf 4362592287) (lf 68727060930667) (lf 3506559)) (node (lf 18144022470681) (lf 15906611405) (lf 2056403) (lf 548904)) (node (lf 26940786663461) (lf 136903762043093) (lf 3293443) (lf 125356808634426))) (node (node (lf 1433759) (lf 103366241173652) (lf 128108474425541) (lf 3391829)) (node (lf 1677893641) (lf 680003) (lf 139104127639725) (lf 1105992)) (node (lf 1008894837821505688) (lf 62128917192777) (lf 8389615707) (lf 11543248940)) (node (lf 1053944579064422562) (lf 14832853147) (lf 3260687) (lf 16912449600)))) (node (node (node (node (lf 873787397950718084) (lf 16912449608) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819243183) (lf 139103322218709) (lf 3424547)) (node (lf 14161191059) (lf 1405152774043533336) (lf 1071983720075411622) (lf 3506533)) (node (lf 981886983952621714) (lf 44535120453701) (lf 1080995317913600174) (lf 10201137176)) (node (lf 55528357437477) (lf 12544200349672429617172) (lf 141304224768189) (lf 123157382692916))) (node (node (node (lf 581639) (lf 16644735060) (lf 581639) (lf 581639)) (lf 35737416572945) (lf 1004422578034032798) (lf 3473719)) (node (lf 117110136283283) (lf 103916399599773) (lf 131957033582820) (lf 3375485)) (node (lf 6375596059) (lf 1925327) (lf 1007735) (lf 13087506460)) (node (lf 1368103) (lf 118211661586583) (lf 1720442135784570942) (lf 125356540198966))) (node (node (node (lf 24740957888517) (lf 138553901154406) (lf 24740957888517) (lf 24740957888517)) (lf 12550856883) (lf 15504023779) (lf 3342663)) (node (lf 10256632915856606773254) (lf 4228309039) (lf 68727060930661) (lf 10470088732)) (node (lf 35736342732825) (lf 663631) (lf 1728691) (lf 1695784)) (node (lf 1400875) (lf 136903762043033) (lf 3424517) (lf 548928))) (node (node (lf 1187857) (lf 1499191) (lf 1062977070778040516) (lf 3539285)) (node (lf 720660063086346376) (lf 1728707) (lf 139104396091565) (lf 1753095)) (node (lf 1335331) (lf 101553310987325458780586000) (lf 1007675) (lf 14362705964)) (node (lf 59926403915789) (lf 1810525) (lf 3391763) (lf 14228676692)))) (node (node (node (node (lf 2483200005) (lf 15034081376) (lf 2483200005) (lf 2483200005)) (lf 16040452267) (lf 121510330736797) (lf 3408169)) (node (lf 46730922074131) (lf 11585104749883086422042) (lf 57731273498665) (lf 3285391)) (node (lf 51129237069837) (lf 48933166948361) (lf 13577312605488510992464) (lf 14362542104)) (node (lf 88253503491431971867082756) (lf 117112149942421) (lf 141304224522429) (lf 16644472884))) (node (node (node (lf 1630343) (lf 15436791910) (lf 1630343) (lf 1630343)) (lf 132503030849709) (lf 12986944728738332016672) (lf 3359035)) (node (lf 99516071190661) (lf 139100905906333) (lf 7449960491) (lf 3473789)) (node (lf 12819112095) (lf 1053962173398220994) (lf 1007715) (lf 126454307012636)) (node (lf 88858040197222780681601030) (lf 972895731106496662) (lf 141304224751857) (lf 138550679928886))) (node (node (lf 95118293049477) (lf 12550824083) (lf 15504007331) (lf 3457353)) (node (lf 118208171548823) (lf 105015844126878) (lf 68727060930605) (lf 12080021511)) (node (lf 53330676293657) (lf 1712335) (lf 141303956185305) (lf 15301640232)) (node (lf 58827831877675) (lf 136904298930329) (lf 3547567) (lf 1695808))) (node (node (lf 9731940489) (lf 100617260679318) (lf 1062977070777794724) (lf 3342687)) (node (lf 972865490711117960) (lf 55531042054213) (lf 130307497500845) (lf 2031623)) (node (lf 87650737709102135901454371) (lf 14430150867) (lf 16980598971) (lf 131952938975276)) (node (lf 130304812884139) (lf 68725718605853) (lf 3326231) (lf 16107724912))))) (node (node (node (node (node (lf 1335429) (lf 14227767368) (lf 1335429) (lf 1335429)) (lf 8707709976289488486540) (lf 68725718556749) (lf 3195163)) (node (lf 14027202705) (lf 4362526761) (lf 128108608643271) (lf 3490145)) (node (lf 50031738724379) (lf 1026932878448541828) (lf 7584211051) (lf 94568200896536)) (node (lf 11476983971) (lf 8043744303020015894674) (lf 1711436586065690716) (lf 12080144436))) (node (node (node (lf 13221568645) (lf 2031823) (lf 13221568645) (lf 13221568645)) (lf 26941189365801) (lf 1826911) (lf 3440941)) (node (lf 46732801155093) (lf 9224227824150620029098) (lf 62129454227497) (lf 3482023)) (node (lf 8117414157133615939724) (lf 99135754527527676485861384) (lf 141303419363505) (lf 16644243480)) (node (lf 125906229502117) (lf 990910679573217428) (lf 1139548160517701820) (lf 13087719478))) (node (node (node (lf 40134926016521) (lf 16644833376) (lf 40134926016521) (lf 40134926016521)) (lf 3959857203) (lf 8302034753247350751392) (lf 3440961)) (node (lf 117110136283269) (lf 4362592315) (lf 9224444023324234498218) (lf 3408255)) (node (lf 14966579351) (lf 14832738501) (lf 679987) (lf 12214255656)) (node (lf 819750800901554310) (lf 53332287332377) (lf 3195139) (lf 116560715481146))) (node (node (lf 1695889) (lf 99517816152213) (lf 13134550210374361710628) (lf 3342667)) (node (lf 7895918115861830975622) (lf 1441187619047604256) (lf 132507057873069) (lf 524295)) (node (lf 88521223381137) (lf 53331750395977) (lf 2056315) (lf 98967589650476)) (node (lf 129205167038635) (lf 6107586587) (lf 3162383) (lf 15435874368)))) (node (node (node (node (lf 1335443) (lf 15435874376) (lf 1335443) (lf 1335443)) (lf 4228243499) (lf 139103053766869) (lf 3490077)) (node (lf 82814444134824463330082835) (lf 4362510361) (lf 1071984270166999206) (lf 3391845)) (node (lf 120409073885339) (lf 12027736546106338197510) (lf 7449960551) (lf 10201071640)) (node (lf 1351717) (lf 12544200349672429731860) (lf 208915598770268) (lf 13893009460))) (node (node (node (lf 73735) (lf 125358553464916) (lf 73735) (lf 73735)) (lf 26941055115281) (lf 123710025195735) (lf 3473717)) (node (lf 117108257235091) (lf 103916399665325) (lf 136904835916005) (lf 3449251)) (node (lf 2214846487) (lf 1794253) (lf 9445818464107209818288) (lf 98966515908636)) (node (lf 1026915284114751620) (lf 119311441748167) (lf 7986733119) (lf 116560447045686))) (node (node (node (lf 79174032212100) (lf 16644866148) (lf 79174032212100) (lf 79174032212100)) (lf 12550840499) (lf 6778806307) (lf 3547567)) (node (lf 7822230220957683957892) (lf 4228341815) (lf 68726792478821) (lf 3539327)) (node (lf 35736342749213) (lf 15906480269) (lf 2056371) (lf 1597480)) (node (lf 3288670245) (lf 119311441764505) (lf 3326211) (lf 131953878499386))) (node (node (lf 1695903) (lf 99517749035156) (lf 130307766132933) (lf 3424597)) (node (lf 84628054144109948558278664) (lf 811075) (lf 139104396091621) (lf 1695751)) (node (lf 1008894837821505680) (lf 53331750363153) (lf 8389615675) (lf 13087637548)) (node (lf 1417261) (lf 16846151899) (lf 3293455) (lf 1597512)))) (node (node (node (node (lf 1089541) (lf 14228774996) (lf 1089541) (lf 1089541)) (lf 16040468655) (lf 123709890928797) (lf 3309861)) (node (lf 10403111059) (lf 1531963) (lf 1908841) (lf 3359079)) (node (lf 1286173) (lf 48933703852103) (lf 1080995317645164718) (lf 10201194520)) (node (lf 55528894308389) (lf 119311307530437) (lf 139105067180221) (lf 125356405981236))) (node (node (node (lf 1122439) (lf 138552693194836) (lf 1122439) (lf 1122439)) (lf 62126769446953) (lf 1843297) (lf 3227961)) (node (lf 86321931657349) (lf 103915996946589) (lf 136355549880548) (lf 3391869)) (node (lf 6375596055) (lf 1794243) (lf 974947) (lf 13892812828)) (node (lf 56627600613411) (lf 122609976533143) (lf 1720442135784439870) (lf 126456051843126))) (node (node (node (lf 42334217805837) (lf 16644964464) (lf 42334217805837) (lf 42334217805837)) (lf 12282388643) (lf 15772459235) (lf 3375433)) (node (lf 100615582834835) (lf 4228309023) (lf 62129722662989) (lf 327687)) (node (lf 53328528777241) (lf 647239) (lf 137454121795762) (lf 14227767336)) (node (lf 25841543503907) (lf 136904298930389) (lf 3449251) (lf 1597504))) (node (node (lf 5435957261) (lf 93696104730988573316399126) (lf 1062977070778040484) (lf 3359067)) (node (lf 972865490711134356) (lf 1859779) (lf 132507057627309) (lf 1753223)) (node (lf 2617548835) (lf 1728595) (lf 8255266875) (lf 123156845821996)) (node (lf 11068532859376786292772) (lf 53332555817045) (lf 3277077) (lf 1753155)))) (node (node (node (node (lf 78582687194285503361908741) (lf 15302516836) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12819226791) (lf 139103053717661) (lf 3522857)) (node (lf 29139004465171) (lf 105016045559979) (lf 62129454243913) (lf 3375473)) (node (lf 10478164982626875818004) (lf 48933703852041) (lf 13577312605488510992432) (lf 123155503644696)) (node (lf 99517413499043) (lf 121510599237781) (lf 139104127525053) (lf 138550545711156))) (node (node (node (lf 1122313) (lf 16107880560) (lf 1122313) (lf 1122313)) (lf 132503030833297) (lf 12986944727638820388896) (lf 3522875)) (node (lf 117108257235077) (lf 1135011022429913260) (lf 16040960235) (lf 3506557)) (node (lf 10671579287) (lf 1679437) (lf 1007699) (lf 131951865233436)) (node (lf 88859811120685952352403462) (lf 999917878962077846) (lf 141304224751841) (lf 12482773050))) (node (node (lf 112711552966797) (lf 1482805) (lf 15772442787) (lf 3490121)) (node (lf 118209782161559) (lf 105015575691422) (lf 68726792429645) (lf 12080701492)) (node (lf 53330676293649) (lf 1695943) (lf 140754200363224) (lf 15435874344)) (node (lf 10994736874783114616866) (lf 1117015867454570708) (lf 3178761) (lf 14227767360))) (node (node (lf 10805715081) (lf 104465886920854) (lf 1892455) (lf 3375457)) (node (lf 1269787) (lf 125908377247941) (lf 139104127393965) (lf 2031751)) (node (lf 11208532131) (lf 14698586323) (lf 16846250171) (lf 16644407340)) (node (lf 130304007577765) (lf 53332555767885) (lf 3375385) (lf 2031683))))))
set_option maxRecDepth 524288 in
private def p2080779 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5f200fc6af003d196e357865a8bcf1ae42f345eb8d1217aa30ac6890cbd17d635386a48be71a9c34c45ef8d4e19721f4c6c507d1023e362808e87d319dc1f445eb8cf20fa20bec61502f9023e2f9808e8bcf17d404740618bde01822eac5e700c117362f58060803f175400f40018b9a00022e7c5cf000121a6008886883c709540f1432986b60ca24a2c2ef128905ce1788172843b0d8c10e48df84a2237a026c02f0099237612a827a837f00cc0df41bd806606f2216c3590859012e017804a861f00d4187430d806a0c321bac35506e9035601880d488af0d8c22b430584a22372027c2f1060900de01b804e81cf00e407340e9807203a2072c03901c9072e01d81ca839300ec0e441c78076071a219c36108650e1e17a8386860f0bc4183430985e20c2228ac3630a29145e1b18516886b0d8421a431185e60c42189c2f3062523fe09188fe82870d840a1496f86c20d744b749718a12112c24145f99282162a155c2ab00c1171e00085c70bf125be223881c8c7f193c31f463d8d8a18f2466c0851199177e2a28464847f1b142ef423d847e08f4039469b82120a72331c1e5054d144e2bf82a686530ca428986630d661a6a4b6c427077125ae071827a927f24fc2c5496981be0efa0f3c2550afe079c1534967832e21324b2c2fd08c5184e30980608d3b141424a46138bce1ac430940dd81ba10c41df45ed8ad2162a212c32b06661092155c69d0bd90a96155854f0549258e2a1838b08cd036606c83ba89270d8c1af849292c3035c07a495f8a6e11924aec58b0a7e0e324adc4e109ba21324acc36d0a45146622a848c88af115422b851892af091c13149558ad216da4a9c05b02ce04aa2f0c6ad0bc125461de83bf070610ca4a7c3d1077525362b784050b15199e333832884e3093c1578270919709f413d821f1195252e4a1866f0b1525261378555075115062a085450b1a251e3498464928b1144229862c928710041c749418a7e0e3a48dc2fd123524fe337838e927b0f442b1493b8d22118a49cc589126f225429149358d26118a468c5870d272344349493387962482302c4d50b11180e35786028bbb177430245e98bd20182498c44b090124be062826c925b017c104466980c219a435885e6925719d4494c64d05cd21a62a7800f012221a413e821f04f5249e2a7826a924b228421f49238a9e15842ca826c92430db421f491f81c209f2332c6650651247644c890c9237112c23149038af2152c2b0848d092216f448149198a9a245e06f83bc922b0bf4252846a822b025c08a491387aa1592488c4031219243e2338543072124361e282fd0729242e162827892130f542b1490787ba158a482c0df04f5240e1108514822b04fc08a416b849a09f20b2c16502d50c96255836d0649240606f827c91db0a7c16041b388ca14f42c4417382e6168c1a388ec835b06b400381b291ff024c1f68112885f10bc1c183b891d70dfc1d24873889611922e3c6b30b8d16ee2b4858887e3091c13188730b11087625f85150446087415341738b52169427284f311d505b60b6806302e5050e0a183f1086516e62dd85350b7123f62ba829891f71e740cb884e91f321bc173466f8d76183e357866e83c7078c039810d05b60aa20f1c1e30c1d23de1bc83fb072523d633183288c1f0b6415345db8bb6183a479c24d04d923c63f284ef0fd123be0f282ac8bfb107c1be83a68ba317f419485d10ccd23b62bc88eb8af60cf2474c88f0d69239e200843e91bf136426a88de91cb142424148e388aa11d2470c19f04e1237e3b2874311bb067c46d460d8d72183246dc2b904d523662b484e10b11235e204856f0b15235629f858a91a716f42b0462983f218a42c448d18d4e1af2467c6930d4e19c2466c215119704f403946118bba1842314c6bd0d4e18a2464c52308d6231e350868f8d721a3a462c25104d5181e359860691870f0c2b24899887e19b644c866c9183094c45fc0ad04d922f627d85a28c431acc31045d38d1e174c35085229177093c13547f58fea0052313c6270d231abc34847c18f821b9400a48b9895e157a361c6c305cd22de447867e916b094c13648b388b211e2458c3cd0ac522be03083290bd21acc33148ad8676108a455c27904fa051407348a9882e0e9a453c4b30abd22961eb8415074d228e25785609143192c343c6890d0d227e2ae8473075122761ed8564913710ec35bc6b711331ae4340489786fa0ef244ac86d0d4117662ec86a51111224e28f85b31123223c34f488384a602d413646c391061b0a447c6c50d852236126827a911715f42ab48898a12147a319c6af0c65218e4318394910f0f342b2488586fe155a441c6c50c8518c62ee86308d570df41dc45498a92162c35586c50d6922060578381074d21fe204858a82d705ac03945df8d561522026c061009a179c35885de90fb031413846558caa17c603085d10be121ee02d807290f3101421d487789e2069c23b487587aa2022439c5d70d7519ce2ed867290e30f44404486f8c8a21b635c86b690d70f6c2b146978d8a1a5a434c0150392024413e48678242047c02a81030202172e00080610b8e1acc2f445c98002172c2e448658d4e1a4a326c5dd0c99218e32288618d7219b2316c0010652172435686648baf175c316485f8ade162219cc3390029217614082890e11) (ReplayFast.packedGroup 6 0x4a1a2c59b130626543c289950f46146c02086c50ac6158424b811505761db439982310fc21efc05187db0faa0f0c1e887e30fb2055c201804906da10fc34586850c2217742fa811f024203bc291852101160404083834501aa12e42e841158ac209342d485a50da609b42bc857b08e200a428081af069e003c0bf80cb04fa0454093497f8f1e25fa4d1c19508c9268613c827d028a267e04880e6933b05740aa873a93331eb4009800900221a9a2cdc983008216f42cd82930fd1166e4c180410b36231e14987be8b37260c02089950f461e142cd87e10fce142425087ef078e26643f2844b133a0ae43b68231032a136423288c70a3d267612686d304da063c04d8029133a2324162888d04f203840bf86a4933b1b1c430868f121e0bf43ec499b81c610cc1dc49998fce1424250824d0fde0f1c3ec836d13261b4c46d82bb0eda1ccc118815708061aa63548520932709340d181ab0d4a03844c9459b8b361f824cbc0b10d4926461e380a308060e3a2cdc59b0fde0f1c4c880490fb1166e126818f0da6236c2cd876d08ee06543f249918fde1f641b684ab049a26443f282fd09ae0c9c3b6865905722184347826d0136243a4c8c7ef0fb20db4255824d0dd21f7422a84af120615941d983af132209f42ab8661036a165430f86d303a6069c118876c932b0a4c020499384f609f4492c21f039111de22a84af08ed23262ba898c8da709341354651834e236a0e8c48d0922088428a404183a201022fbc4b30ac1135e11884d906da23220e8c28d0e1d0106385870d0e120744020871c81531a3c350888880831c242b084970ac60f0c12683d10e3e1c5426b8725096212cc391872105fa112c36984670d1a1a5444786150ce61a1c38784970e2e1b443888575058e15642db85b50a22143c020804786de0d9c4c2404188560bf4193804700820aac4c285f707fe24341c6843f06f6056c05444d7924a1c3c1268561092e158c38a83d10e3e0db426b872111461c8c28d86508d531aa4343843e8ca315d4163865089af135c3698523118e2452492c231046e1b1438346d3831e065446d870689af132426c85a905721c1a0e8c70b0e1a1c3c2ba82c70e3a1c3c2de8725046e16fc12686510e46135c0c781d111b609bc383809b032a1b4c39046518e1e1c9411b871f0a1212844c686cb0bea14841b6871489af1c3c2de8725046e16fc38f824d0e2a0db41e284d7013609b415d87030806056c49282e689af16fc38f85bd0e461c541e2872506da12ac38782370e2e1b4438886d30e420bf418786a90d2a1b342918521121e119c25c84d70a1a19c429b85ef0b6e0c9c0238984861f0bf41e2836d0c2a19cc190890d121e0e4418783f707fe1a3429c8651111e16d44c7c5070c9d1b4e2df871f0b7a1c541e2872506da093438c86d308aa12bc2b2898f0ce2240c1d983af04fa155c0e185950b22248c135847500520be435783950162100c3814903895e11542de824d1206124424685570386071428a838505ea12fc0d5847693230c2c1d783210aae0be42c88474931f11542f785f50a461484264850508ea123417c830b064126362ac85090b69262e32d86a2931312a417e890e930f0ffc4c247f380121fca4c2c429085622ba4c1c78905161c3a117c22f00a607e23fec7710efa13cc00487fc8cf3004433c498186f60e3a4bfc0130022002434c497d8026004400486a490d312ac3ec46c5857216942bd85a909fe13b43ee886900261b122afc3d10abd25ee26c891492f309444bbc19f04d525d612980b104d925ce1b588ae91eb000431281de90d316942d485790af613fc00448038b7a200625885608ffb0044009865e8ff7223c2da47f98026004435747f58026004433d432580920f2c19246db80261b6a3f9c01300221ab23f7c5bf0fc51f5e0ec85ca86af0d5c32a830e8f4f0f1438a4789850e0a24382476f897e14523a7c4af08aa1cd623c84770692013a389c5bd0e0312c42af46fb880a056c08f46f98ea61d342e546f7856a016c10146f38a9a0e9a376c22b099a22ba06dc0db11b9144e0f285130025097612e825b066d0b6e08682db05490fb63ae84d50ec104461f6858102221bae12d82ac8dbf15341d441118b020cdc088825d0559044608883368db7004435946d5840e080c27384f1002600240d846c580221a9235cc00b10d1078e15a81e287e315bc1f840158df60052358c7010d611abe36986ae8d5b1bfc35646a78dc61a9a352c6e90d491a6636f86988d671bcc3fa46898dee1a2233dc6d50cf519e637c86788cef1b6433b465f8db6197a32ec6ed0cb90cf6378833c85e700f4179431186be0c42189c35f062519063788640861f0d5c187430d86ae0c32187c2eb061d0c36175830c867b1bac19e401380260cf2004c00906790046008833c802b1ff400a46b190060052357c71300291ab640080148d4f1e9c00a46a58fae005234cc78900291a263fc80148cf71cd400a46798ff6005233bc74f0029197e3b780148cbb1fbc00a46418fe6005219bc33700290bce179801485eb0bd400a432d865a0052178c2f100290bde17b80148b9f19042e7463b8c8218ea305c6410c15018633d8060800319ec00045e58cf6179231bc6ad0c6d186635686188ca71ab4329464f8d6623d22eac6b10ba9187e327861e8c57193c315417d8d5e)) (q (ReplayFast.packedGroup 6 0x14ae2a1846888af14cc295821708ad1b160cb86c493ef00b402749f593d61c32463c8c70e9127ce14387a093e30db44f6c3c5087d231e46389ec93df21841c749ed8e1a158c4f5c3d50f9127a61e5836d123b028c0ab84031239279e467838c93a316fc4e849e587ae158a277c5bf0abd05ce27785a302e6152c23a49e3924a22324f0c4150b7e1692342c24d04da16742b145ef8bde1a124efc26f1292094c128830305e1277617385230c9317d4324486f84661374173886f0b11276e4cb876c8d570f34355497f92fe0a34187490b85fa12a448688cf08d5195610c86548cc7096c3314655830e07a2240c1b512150c36241848103721954186498393061d924ecc02b060d134636f83470de504de268813693af037c44b49d584ae096417849d38b76225644a851e93a324f43e449cd844213844b1c8650d7a162228ec589112a1472267c1a7056e1b4a1fbc3c5072a0fdc17d88ae847f0f14200858b0d761a4430786b505fa12a448689cf139a0e3426f84cf0a8e14e41bd89630cce08fc0cc85ce9377028c20489bb11ad088627089a2838f08840e349cf85fa12a4305c4630a860e3225dc299053612ec084860b0ccd27361bc83fb1372162a4e5c4dd046224e24e4c26d04e6094c12881a70356197a4e3c73101861a9a4e2c24d04dd265e15b899693870a2c14987a2938304040a6811e937f0f241b6815711cd265e12686d304da00a40cf8996885b0934369826d034a067c21649bd878e250a4ddc6bb0c1e0e524dcc6bb0c1e0e324dbc45510ed04de22689a2825f04bc09b843a936b1134231469b8cca113c2e442d58a8e0dec34d40458c9e0b5402288ae8ca71994329830c936318842f449ab88ba070c24741bf837e074a3bbc37907191cee39d82b70eed269e20384db0b0d263e12986a6930f0bb4174838c8ff3113c3fc466988b211ea1bac66906e924ae28f8505098d249e4148013001200443584923884e16da36dc8170db519d62bd85790e32002433a49038af215ec4be4679920619e2431c97d09e61fa227ac4f509fe218a481c4ef09f2218e41180130012004400a4679909a207c2798013001219e216bc231046e1db216ac2d705aa17a23fcc19108c919d638c85790af61fe21d7c523075e0dcc2f4466b8162030c357465185761cca2e3c2b905761cb217bc2f505ee155a216c0b100290f8e216837907c60e3a099c37b0b8e0352098c131026616da2c8c35b06b216ca21ec5750856269a11fc191089e258c11f43af8a46147c1b5898e85a315d416880458a1a16d2020c0410eca1d8c022874b0f121d1a187c755136107ce0d28272808b1d543ab87050e9226bc3a2824d075e01143b085bd0ac2158c3a58497096612c43a8875d0ebe0bf4225830f087a0aec3958591058e07ca2c8c3c3072a1d641e884030eb510f62de8561096609342d486d30b4a09b427a84e509e615ec0148013035d07ce33a86710c9a2194173846308ce07cc21e430f82ba26aa022c749135e1d143ab8705061e1d2c4d787450ac615841268045135510f63a1818f11b501163a883c30eae1c140ae83af0dae0112187c7490ea21d2c2df875b02ba0f1c12683af0dae0c3c2b28045887a1d74022866a887b0b1c257875f135a1b3c32682e7046619443a143af8136028c13682bb0e550c3e3a585bf0eb60db40ae83c70eb20b1c126874d0dae1d4c1d783770a8e01143ae85910ebe127c4d685090d9e1b34365864d0c7e1a1c2fa82e711fa10f421f830f0a3916462ae85bf0eb61d2c12687550db2240c22a83b30aae09f42ca8591124e248c0e184750356069c17c82f10e8602c4119872b05ce100c43140458a86151c1b682c7078e05743a686d70ea60bf42528045135a1b3c36386cd0c9a18fc430868f0d0e0b9c47e890d08c610f4187c23b045612ec4c34045894a0bf42a1836d058e15d41e3815d0e9a1b5c3a9804505ce08cc3a188db031e119c1878694808b14e42a385750c86191c31e888f0cb623f414d85b70b6a0c9c1908211026a01141ab43af8aba16fc3ad836d0e961d6416386d70cd61d741d7875f093e26b428486cf0d8e1b2c32688610bea0b9c1c8851d04660be42648743034e11f21d7c55d0e9609343aa86d9120611541d785570b2a16444938475034e0be43a18391046624aa335c36d058e0bf425283910cd619d43388861111e19342f78681135a0b9c190843d047608ac2158356935f26bc38249b3858e16da4d8c0090026004433b49af851e1d2a4d6c2c7119126ae3ad83d10eb1010602089830e511aa60ab840306da1aa24c1c2930fd925662558958808301044c149a98a1215642d944cb8996113423243f786f20fdc1c749a785a616da4c1c8910fd5224e250850911252246149872680db01b40318242822b224428f40418082045236dc0090db5045638d82930fbd01064c18041052204524bec7dd12f926264c487d8934b1254410499b8fc60f443f04989879226223fac0090fe9166e4cd83bc868b0b2c16685cc822b260c020859b068a04544cac2930f091b16225849d08c9045602089950f461b142b18561092e045415d87e90eda1ccc25984b101461f943f3844b032a12e43f045d18d1e196225cc3d10fc61f64201890d069f0bf4338886508cd04562b0824d0d8a16a42d286d304da045427284f30af611c401481af0fba) (q (ReplayFast.packedGroup 6 0xf2435444d78956135a023c359008d0d6e1ad889a92370d544b948938ab2224a465c3591309194e1ac865290e70f2448e431f894221ca076c31f01d904ce01881328df31b5c37c451384b6144a35cca59119510b615b842c800b001435c43578936246a13bc55b04ed00d601a83568ffb13d43fe4a73948a1f8a335c0b90cd513d627684f48fe7209c3f94a39807628e2189c03d062527be0c381c88cb327bc32c413b827603a24eac40d0826004a4cac44b09361192455c2fd0721194e21486528b3703ac51b899488db1aac23683eb0b3511b644383cd06fa1aac2cd83a507de11b418189d511091dae1fa890c89872964455439788aa12340e88331097e1daa188c45507c20c4424681d1098612fc23a8303072d26563a28291132929c62aa83b893b31aac2cd832f07d628544ec83a494df028c4884a6d91d22322535c8cf122929a6198830694cf050416e4a65870a03841e0415f86de057c21f4a638aca29861e6871c90bb09f40a28278850b0a1442e870e94a31a4435d82b114a125760ae836d13b91ade1e5836d0d6d182e2c686bb0c1e1a443054261894a0bf43078691143e098448a42e586da0f1417248e790c221b44ae42e5880224dc2c782e50d7e1a1c4734a5f884e1aac38e4a5194a2162252ec86d07ea163a52dc3a9074e0d1c1834a59807200ec13e46b782ae101435b843e94af126c22582fd0c1e1a444868467013629560c7826e94a713544b1846881cf13742dd4097812e039a4ebc5590a12135424c8a130a3e0b1434f82790d2e06d44eb45118ab20b2c28885b48f97056c20187ca942715a426a8a1294a315bc2994a4f89aa274a526c2b104d9292e0518409127d0aa62be824f05660aa23e7c2e30f9d292626a88c708d1291e3f485bd0fd929162e187e894870e9c1d280b505e11fbe3f7884888d31354520438b8b0e1aec348846907161522520c44b093211923e5c7cb0875217642e870a947f13743b44a3d8ab228f23e8c2b704e50a163e882850f451f4614787d0947b142435a869713ad09de12482cf04ed275e225849909050a163c282850e1d1f4642e87808aef0bb4174839282130aac30488af021215dc14d413f85661f4416387ea81cf04fc07348c384ae070c13e46f7806e03ea372c3c3050228dc3b18a2d11861b9406f83c30aaa095c12c891707760bcc4fd8757078a1d6c221802381ee008c07d46e5892e1d2c3b18281146e037c12f86d90eaa09f413d821f14721f1c4eb83bd077e16fc2e186e5088610c41c287650ec203dc07d80730046020433b80cf02fe070c0c3875f0dee28ee3fd84dd0e8528e624483128ff715a42ac85090b76274c35a82e10ff5177e34885df04c528de4d78a35851a28ce148870e850328c43a582810e8d28c61468a2f85061e8a516c751051a1f62515c25705e528a6002800f0361289e01e8310923f10143e7490f84b2247a3fac2fd094a148435088610d1e243a39bc7370fe915ce2b98438944b209c27984e50fe5288e10d821f031923160d188c4944325042c3487d856e21f250fc391143b150c23143f987f210a421d4a1b86da10e234dc44d0d3526de06f83cf112d251e4a388d88adb0ff42b6413b81fa04ec07c44ad895a26da50cc42109e6169a50bc5330fa128561be83cd074d284e24c8a0a937b13542dd48d590da218420088d513791bb611d84db0dd903960a380e491530e0445448b78b6e22dc21d45e386fa0f3435588970bc6051c1d38a1187d610ca2afc5c30abd283e06288a8941b17142b04115822a16d24c5c52313160c9a505c98d0a120452299c5330e91281e474898c8ba3118c2e883209407163c2a1893493e710042c5456d8ada162a4f7c861071914ce3df853313e527ae2578564914f170c453494b8136063c4e2487389aa065c4394937926e163a463c691118d0d3e225834e918f1aec2dd4397872e27542ab456b899a15ac2c4489b8a1a141c45747d38802252a3e7c89b0b151f3611182dc81db0c6c07683948a6714cc3df47cb93de1a023e4c4d5094a24e23e1c2fb06411ade35b858e8f830f442b245338a661f02372c3bd077e15542188a068a6714cc1ee8a030f7d14ce4f587cb0f8a1b942b287c901be1efc46384970a661f4c25884af0f9e1f0c3e6874906da135411b89390a6615a43e94a0989621592498c4990ab214244984971893225c2501c5650f92037c50183bd077e1554218827b140f09f4502c21f05b9280e3728313091205ac3a4828d0f05280606081a713bd27de21b85c493eb0fd42c549d1938a063c23286930b1d25ae20285ec916712cc45949518a12274a463c3130f8d14a62d285290b4d22fe22589cc8bc70ef41dc814701220392299c7bf0a661e8414387488a6727443df88c70bc614cc3e486e5062615743e287c701be1f023e3c3bf077a25442aa814912d514ce2b285330f7d178e3e187bf0bc614ce29989f48f8314cc386476b88ee27dc23a45e3918e16f43e787bf13a21f2c2b28497095e1f343a48293051a0a1c38687830f4209343e0876b032a135c17c82fd0f8e030434283ac8bab17542f180588f83236c0d28305057222fc3e0466d865e0c1a1d9c3b3092115ce336838c8ae315c42b949ff86fa0e922b9c573115d27f605c826c88b7116c2ab49fb817e0ea401380f893f3103c1d3497386e625ca299c2930e91) (ReplayFast.packedGroup 6 0x6340cf86d504391a8e3ae87570ec21d444638914843b125410e8515044609e20f3c1e5056a081c12d845d038606340cf818f0f2e1e6c0f38744897f070c13c43098d8e16d216fc05b00be063c0c2819f056a0034003810f03ca021c0ff86d508e2079e264825b03ce28d44808279144e0b643b7849483cf129c3c2879109fe1e2c48a86910d460a4c28f87090a0a049e48084be810f017c15a800d000e043c0f2805b083e067c0c2818f014e081c1128127091e263c25381e70ad20b7c10a8243010e1e4426a80070f160c2448a80130d2215fc351892a85bf096c13c41e783ca063c0c2819f040e263c112825b03ce0b7c24a8a27120228d20f3c4a709aa15fc0f384c7058a141428f85690d420454347895e931f1e6c14687e88a4f079402d82b5040e0034003810f10f6144a1a8c87b054d0c263c884d506121e2c1a8891507ea2342247c19f08e328c43c28419850e1e02093c1850962123c2938560814f016c0f2800d000e043c15a80a708e20824103819f047a049c16d857d083125b625380a90d8910663b284190f3d24c61ee844688330a0c3de40a7856a016c0068007021e029c27681e5126210641014931800e003408780a709da07fc3b287ed056a0a343cf825b04d51fd634b888f126226a4185896c8a2b15fc28a40a7814e0ad402d81e5041210663b287ed033e0a343cf42df842e1452053c1e5001a016c15a82070412067c0c2817f00be001c087825b001e15f415382ad042a050420c80a70f0a1d2c16f8557070e2404519441983ca016c15a8207001a082412d857d054e08541568141033e06140bf805f000e043c007879b0ec20b7c2ab838712020a4439240a7856a15f42d382b503ca003402d82070afa082412d82a7042a0ab40a08225033e06140bf818f00be001c087841f001e10642108013098e141416f8557070e2404053872105261d72053c98f0e0a1d443a287570eb60f141b680a70fe911c62768378812f1eec14387ea80bf096c04b887d0f3a267c04b847080b70034003810f056a017c02d8512933f025c3b14967844a08f43b088cd8a12293a238c28d0fd511a63b089670f35105e427885709aa216a0f1c569131a282c36382370d1e11a43f241718fd20a1c3dc41238eba1d84509875e812f0ad40068007021e079412d809707ae048c2a682a700b6107c43e81270aa2105c23881e302e1107e0d082010411078e12d81e5054e0ab40a0800d086a078c4668215088e021c03941e383ca096c103820302fe078a0b8c3d70545025e12d887d03ca0034003810f056a025c05d83db024615442a682a7055a016c0938171040e080c100817f083d13fe3cd82370e89107e1ed81e3054712d42b241718282233410a8073010203f2093c25b03ca0ad415382ad0282016c0068007021e08f436a4097856a049c12d887d08e20794152809702e10a161b687c882e309ec1424127856a016c0f282a3041205fc0b8800d119a049c0a0821508e2096c00784c305bd0a8e0b8800d00b623340938141047a0a8c20f8007021e0ad410084ff0b8a267c25a8560933f096c22e81c303c513fe12d887d050911c61be83cd0245107628d880d094a1d72093c1e5001a001c08782b5024e194c20e8012840313ac4e3417180b6096c43e81e5001a001c08782b509fe081c10186d508e205fc0c284b50402004c20e834902e2019403181e304b6153409183ab05be0f344cf827c82e3078c1518127027a05c20f1c557043a078a25fca27092908062bf84bf0aae078e24a837d144d016e0f2800d000e043c15a825b00be016c009845f0ca615fc0a081e305be288c1118201098d13fe20f825b10fa07940068007021e0ad427f82db05b201cc02d86d5141913fe510841f801a001c08782b50afa107c2d384ed89fe13b40094a218ac2096c43e85c503ca0034003810f056a1b5402f801308be194c2bf84e70282131c11182de8dab081c27b86d490fb067c43e49c789fa004a496c75d0eca1d84524875e90f7085416f4811902221ec42584a1109921ee24e84a710a120463ae876109321d7a268c25b14460b7a091c1e5001a001c08782b504b6134409181a108b2288c40882ff002613ac3298209028221ea408c45903420e9423d841d09d6004a091c4d103ca0034003810f056a296c40883a5083a048c32980129023079415a825b001a001c1838349068e0d2c4968207030a233409382a30aad13460068007021e0ad4331851309a202ec0628981131e28dc3a2480d9022129c255880c902321342548810931f0a4c1468708930b13542354981946e1e12477c3d5144d22b62d1834d0b490cc6127826c84bb0cc4456410f856a043c2c0825d11dd25ce04e898092df1da43d4892785fa0bb248ec27304d609444e348ed89c2065431444578966115c23a489b84a2263a305c4e105fa182a375c86110da2882329c57f0dd517ee162829881b30e1406c40d5855617ec06a461385921ed2212c42512dd15de1ee8269017a02e4056824d14b215dc15783390386117410dc85d04f2063410d82dc86730bdc19c83370b0515de52c857705ea0bcc48b86888aef070c22e827911da063226bc0b914990586309816086f313dc2738926808b156c02242d586f20b52176c19509ad0bae175865282670bb409940458b2201121fbc57707ed0b5629f82d48d53)))) (q (q (ReplayFast.packedGroup 6 0x7f612784d683d30acc13641e3834e09c20c5c19f034a1902054c8270eaa208c054881f096607a2066c1d5066601c42b2824d111a09e40e4800f08b205fc23c855704de0e841d8838681531d540548823066601c40378335065611840f185030b7a07f4258812b031609342b180cd03fe165c16e888d04f20724007818902fe155c13783b107320e1a0ffc24d08c201c403786d304da00a40d7817f05ba09e2066c57d056614a406682ac83171e3c148818a83fb118419a832b11a6140a0f1c75510460ccc27a81e283f71004468835683db153c36981a5033e09b4002864083c70ccc1bc84c903c507ae11a82e683c716ec35d869103c607a63ee81e790360a4c489871883c70d7c1b084b1104220141ab81cb8396205a0eac35f06c614620b8ca651035043613e80910c81033647f826c8153208c1998071066a075406684f50ffa19e40f581e9030202a4038806706ba0d8c12085310b7a209a054c755099202a441081710219062e38c8909103505c615987dd0f1e1b1431381e2819b208c19a832b105203340b88503066a01c40f486550fba07540f3878f0eaa062c462829f050e09e43d641e78ee21f7426485bb0d8218ac3aa81e3845a064c0fb41cb8d56206a0b8c82303fa07ec06687dd0eaa0a3445d878e821b1d54086812b8f5a043e14387dc821b0ccc19a832b0fba1b4c4bf40cd83aa01c419a87c503da07ac0c58181030e07f408680cd10410436278810d1052091c40f856f09921d5414186c50f5a1a3431e85fb04f10436135878e819b124c054c4b1104d029e21084110025021e0da8900810b12941b685d280db221c513405f87a2289a02dc25b056a016c16f805f12ee1d1202fc05f00b60b7c0f3806d010e13dc042879b03fe1e12042c2b504b625da036c3b500b5017e15a825b12ee016c16f879c80b70ad40368123014e0ad40f2806d001a016c0f382db02e2072c003810f083e02a400681e5056a001c087805b083e029c03682db03ce05c440881cb0406017c08682c50cc6152c12d800f031e082410b834d010a04ac06681e311f5080e3ae89670ebd078e46e80f1054502a611288110b0a24b40f18203051a02a43cb42038daa078a054c79909aa02a452041e38fca1f9c3f482150f09072e15a800d03ca016c0f3806d05b605c408682c504b6080c0bf827882e308f427b8206821b0ad402d81e500da0b6c053800d000e043c20f810d0247067c369410d8b0a0ad4091892d021a1324103822502e21f943f38a130fd105c636a84d5051a1e5a091c2b5031e11a4101822502e2175c425410d90221614496810d04862134428876f0f3504363f381e30fd101b6006810d056a016c003810f03ca107c05381e700da048c27b8209033e0a043a24123856a072c11282c50245072e0f2820709ee18ba086c06d03ce029c2c282b5001a001c08781e500b6107c152810d0e961d1c1648171040e080c27b86a282e3089411e812280db079415a800d0396084c03682a5021a08f40b84213856a079402d848f040501b60f382b503ca016c036848f041101b627b806d10f5072e15a81e500b6096c28d8471033e080c03681cb031a152c1a841cb8426072a10ac4d512d9079e15a800d000e043c0f2805b0026144c22f86530afe04342168207098e08f410a8517085a079415a800d000e043c0098653021a079c293442d885a1d2c12d81e5001a001c087801308be139c0cf818d056a144c02d8203044a194c086842d096e107c05387e509a2096c0e189d70fcd139e15a805b03ca0034003810f085a12dc463841f1096139a463c2b5001a001c08781e500b6107c25387e490971f940cb878489cf12dc21684c9056a0034003810f0a260b1405381e500b6107c3c282df03c61f9a25bc42d001a001c087801309ce1fa2216c00d000e043c00984e7096e0ad402d81e50ec2029c20f884d099210b43cd82df10a21dbe46386c4885b0ad40f2800d000e043c0098653021a144c22f819f085a134236ac28d050e1e6c21687b8896f0034003810f0026139c15a805b03ca194c086851308be107c05384b70c5e079c16f8745033e1342317c5850c5e1a8e0c7892c8c5f0b140f28203044a048a25bc0a7001a001c087801309ce132415a805b03ca144c162845f083e096c11b81ff102212dc0c68a2303961b4c12185d78bae0a3450987968baf212c0cb8798896f0ad402d81e5001a001c0878013083e139c0ff8811014e132428982c5031e067c121c1e3051a1e6210bc203031a084c12141ff856a079402d83b505be079c0ff8203033e085c3ce41ff801e045c0ff8287123a1e021dac2df056a0034003810f03ca016c20f825b12ee1e5a16fc1e70501087631785d710ca1aec0d9408780b6079415a820902fe021a10bc17f05bd079e15a81e505b600340f3823d04b611740e1818d033e001c087805b083e085c10e87970f360b7c3a2421d842e0ad40f282db001a079c11e825b08ba070c0c681ff00be001c087805b083e063c053821d010e1f941478721120220ea10ec3ed0d45085e15a81e505b600340f3823d04b611740e18007021e016c20f84b71356124410b8a270a2a155c1da827c83cf096c0f2845d038606340cf82b500be0034003810f00b6107c36a821d144e096c0e181e7120228da10ec1e500b60ad4103800d000e043c12d845d0386) (ReplayFast.packedGroup 6 0x12c42fe85d70eb6202c416873b108a212425482fd09c2236430bc69308d517f625b89c5049a296422a81ab091a0ce406b888d01ea1f342fdc063006d17661cb88390baf15d437a88190fee1d64404882b108608fc41d43b1879e21021ccc399076101b6036879287630ec43c94397895e0e5a079c0f30bad0e661ea83990f39175e0b382a48ba715942b184b10b89116e2bc845a896f117425b45d1818a17f22e5c8c5060a1c844938706866b003c19a4531816a031c17b452f8fc214a614987588a4f00843c944d18012004c2684519813624fa28bc4dd126d06a618181a908f5144e2ad87bc8a07156442a44f786fa02ec27ac0fd09db0ea4273c02714b5134600886ae898f14d44f944c38a7214dc23188cf072512de0e184908927026c3e9416f80ca05ba14fc3c5053d123e44a85888043008414044698a720bf41e2838c88bf15642ad87b68867156c3d1442d8ab61ec2212c55b0e15107e17e8934804300841ccc7eb051a1d8a141c11b053500860108a3707ba0a0c2b1432b9202122448b428380420e6451b83dd0a6a170c195874b148a1fb42ac87e713d61f9440684d512c60a0a195c55906560a343af432b8732008451b83dd0b8601b44f5835f145a0a343b087570eba1b943b283ed0656098435d435f81be0d7c44343b38b861c021ccc021047a16fc49e81d507ba1c72010c0210ac628dc151c3d50761008611e8399004217142588a3712260ec20a4c9b90bd901b61468758804308f42de806d00420d841b183d50545008603685bd0b0a28dc1d883d501be159415a849706161224480827f03fe155412c83bb13f6050c0a482dd086601941f5802302de02dc07c802102520af41d983b58e961f7c3f78a470fb21f94493876c876702dc07c802102520af429b8a2d051a1d6c3b087570eba1d0c372836d05fa13642e843b18eb20a343f0435f86fa26dc4fd848904b22402036c5bd047a0e644f584af00da0d7c51b439986c20d8c1ea837981be0c4c15a43638ab220f21b0c5590e450d7e477839680db27ac1ed806c86bb0e142ab425984b228aa1abc2f911c50d4e004801100261a2217fc30305fe0cf4008801305e10a0e29b828286a311642ab43358386130a199c7e909ca218a01ec039007a0ef2195c5350c090c9e01c803b04fd0c4617c8326860f106c4be40e588de1682053c0e50771019e03380a680b7019c02d42df80ce13b2100c06704010b6e03389d4856b019c3e3417380ce05ca004c0670011004603380108027019c00942a580ce1ae20b2c06702c901ce0338072853f14e429a8401040d0a0e0cb84d508c909c6148876284b7009c1834247874a00ac1d34243881e106c3f9424190ca118a11ec0eb146d08d6257875c842f12a4409406d88aa12bc4f5888700da0c4401d8490842b0ecc13e42038a6e080a109c4a708c9080e26c84a7134507fe12a827c83cf16fc49e41d58b7e158a0e5c2bb00dd067630c834483170954482417189322332000c0010c2e0672095c4dd04662542087c2330425043604485ca80cf1d54033882681a70adc03740cd89b6102c2c7408f8be2034c047406f817223ca033c0670f1e0a4414187190f5a206c1af836107aa25a2033c20300ce0ccc19a832b0fba08dc086810f104201bc41482bb0b7e0acc39b881d0f8a056c054c2c70d862322037c067021e2084250810d0fba08dc10186f106660cd4195812b103e01bc15882af0e6e1dc426e82930e3201c440b84090b1e176435e407181820f6c44e89df113e068c0d5838105e901be3e2812b103e1614033810f1042128408687dd046e080c378833300e201bc19a80a90b060b742848287058e23244e987ad05261b3c26e80cd0e3219343b8855d05ce0adc500814b084902a62b78067021e208425080a903ce1dc2054c10d00ce1f7411b8333066a0cac15b873702b6253414386c10f5a193414982e70e320b14054888c8257019c087882109421f7411b88cc821f043403387dd046e01c403781d5103e129c095877105720abc41487c509aa043c2b789390f5a0a4c38c880506da20742bb82dd138a223406b818a8257075440f806704060d7c1b0812b105216fc0e5881c8257075440f819500ce136425387dd046e0d7c1b185690b1227344e586c10d76112430f8691092a11ac0da81d306362012086c7dd02e2043441481ff00e20934369856904290436038821703aa04ac12686d3118a09b40d5810c842f080c2df881d02e21dc4033835f06c2207c0e5c805124e072a0b8c7dd03fe0d7c1b086d302e2062a0f3c1e7139508564798029042a0754462810d8392043210ac18f00ce0d7c1b1881f035e294c0bf81851349084e26e89d2840f0bf426a838d0cde161a101c56310360f5438c82930fb907b615d89fc83ab12bc0ea41e786da2012033c0670fb902a606f881a80cf209c4118333066a0cac0f384b10eaa25fc14387ad00ce080c4144067904e02a4411807100ce0d741b185bd0a5e090415c81ed0b45080e3aa82930e3220142b488270eaa080c40f88230fe21bbc1af835306c2081c2e1881d047e072a103c569104e080c40f87f10dde0d4c4358907102e08fc40e41e7904e079c3aa420386660cd419587dd12fe019c054882306ba0d8c41384b30a5a01c412087550fba01bc43b81a70a96154c13582af05ba03340ffc2870f59)) (q (ReplayFast.packedGroup 6 0x12cc11f87b48f4315a43e787a08f5b0f143d441738b7a05ca3d0c9550d8e21b42f6478f81720aec1398975070d1e0e05680bd0ced18be127857d0c5e07a20b9c4b302e51dc60cf86a48edf093c2be82b303d209ac15380ad017a060435247558aea1f2c299809b09211cee0d3826a870f068c1c347198d320f543f0806f0d320f54380c7590de30a1c3d8469980de19c604b87628caf0a1c3dd4491849e07a20e3c491091a05fc0e3464180f20582313c24f111517f62d288ad0b461044272830e848319c429e82408b5706ac0d18676870f06ac353430985920b1c3d042358356068c35641ff94b600b41d4406b8d2e223c241853d135101a605680d701f100ee01c803b00d201ac19381ff05b9013e004804e80df08d40378309070e1ae441c438786261bc441c4309846a1d6c3f1828d0f2908d634c806f046a09342b28a590ac60c242e985c509660c4c3788387018209b413785d90aca125c42185690b55176615781a5033e296c1c083388b57210c3ac883d107622fc3ba438790862024415875910321bd43fb85fc86131a640378235027a0e1c18486b90fc104f60e5824d14b2030434281e904de0eb41d3802d07020bd40bf885d04f20b7409e8065006e03f21c3c69900de08d400385330ac616f40e5838713d61ae43ac882b10121c642ec83050b550e1e18986f10eb20b1c41e883f0e7226b411b815b0d85001e12680070c820acc2be8379001e1b4c0c28181070d08d634c82350c4e195c435889d0b8a12c418989b70fc1195e11a86270e961a6403787df0cae27ac3f287d90fda15a437387d50fb608fa32bc2350e01189e11a869900de195c31387e08e0301bc1844657846a1f7c34c806f0aca16142b18a47061227ac3f287d905fa0f141b686570fc10c261bc87e0846b1a6411a806f0c4e1d6434c823500de0c24313c35f0c4d08d611a87010eb10a1611b82848e030c2411ac06f0d321c0411a890914121712380c06f06f21c043ac4737846e275a380c06f0e010c261468792846b1a6403785630aca16f418487570ec21cdc11a875105fa0f141b687590caf125c06f86f1061628e4190827f04fa07fc32b82c50aaa14cc44783bb0aea248a39bc3790eb10c2634c806f0aca158c2de870113d60a343c8878b0f361e5c17e83c506da1e4c24b80df0de20c2c51c832104fa195c44783088e3320ac41f883b1012249c3ba4701851a0de43c946f181be0ad234cc6990fd50c1e20783068d73093406f82a5056a230c05680bd05e51a6634c806f10a61bbc42083f3849a037c15288c30bf5001e1268641056615f4135800f000e11740c086b9070f155c15683f3070d1bbe3b186d5851a1e7235cc0df056a230c179469988fe01bc1bc88408cdf0acc135466390820a9606f80f900ff03dc03f82a48c4f037c18988968613155412a83bb0f06109c184416f8aaa096448b413d827a05bc16e45cd827e216a2d5c0ad017a1a22287c0bd04dd12062da85110a1e232a1ccc53d0b56120a184c575136503c616080d70d1901be35c806f0d3203c2079c44b05fa279c23340f1908e01be337839900de0c241ea866301e20f5412683c310861bd440c87f7107a20242b48401094617b411f86b50d7e20ec34b888f0d0e1444079873902b621e421f804708a2143c2e68481090503ce1ea824d017203cc4e281ab03461a2406b888d02d6087c31340f18d8a285c163857503960f541e186f50fee20f4404873902b6100c45b80f105721dd411682e70c86192c44786870a2216d421f850f008d03c61ea824d04da09ac05680bd01e21bbc34443098daa0c22377c17f02d51b5636a8399049a01bc1e188250dfa214c42d88410ad2100406f881302d609ec10f82c50bda072435a86bb0d7e05fc447860f0d0e14444aa85b502be09bc215850f01360fda36ac39900de072c3a0840303961d040ad88530dfa1ffc412824d0786210406f88130d8a05ac13d8a17043e0b142ba82dd039218640ba830501361dfc11682e70c861914325888f0c1a1a1c288815f10cd1b1612682b304da09ac078816b02fe190235cc7eb0d470f543f0469987aa20e2346c25503fe249413d466f8ec60f543ac466390820f6c4154219843227ba32ac3db07aa20aa329c15b123d186630c826e8c83093452c82b30afa23cc317c0ad017a0bda313c0b9049a09ec25b80f48b9b16d42b4884289af02dc34c443b829e05642e6415182a210ea1efc1e910b501be1cc806f09ae1d0418488470fd6056c3b1824d0712100c1ef80df02d609ec0e281c3058a17ec136826f0c320b7415982af10b61dfc2b4858b045a23e230cc063027a03d401280368bf702b405e86ac8baf2484494868a89af0e6403783090712093407980b907be037c0b5827b01ea071425bc0b909ae09bc16e80250bf50c261d8883480df01bc2eb83d5107223bc40183db07aa0f0c184882b07aa1bd440c87f70eb2186440443098962158425b8803049a296422a848d0a0a149423b88e303560be417880d7111a0b1441587391086100c2b488e70611175e1ea883907aa20241ed83d5105623bc1ed839707aa175c2ec86f510321fdc3ac8619908617f641d8569047d1766126826d05721d643ba883f124e20ea2ebc3d5015a02f4078816b03861a22037c3db11de0f54126811700de02e415d82b101e62714299818f0bb2) (q (ReplayFast.packedGroup 6 0x1b4c01485cb0bfa1cac2eb8761016215ec2bc85bd0cee019c21e80128bfb0a2414987470da623cc149872b016216ac042c75d010a1d422e5c7430e8e1cac18285cb11e5173e47980930b9d175e3b0872b0b7a17f22e7c6d3007600a40c082f68b9702c406186768ae710ac0a888b70d0221844a0452b85261d8a279c4f30ec513de1f5874509e70a4c25dc0350e0a00d438f87a70975134604889e3121d12ee01a872707d61c24210809b03d21c7c2c284bb05760ae4159816d0e061c1c020815b045a167c2ce82e70c8a192c43086870e2a2444390840308af0e5421f89f105f20d9422b8724897700d41f58709050e1c2c1268727084207a438f858504d600a41f2816d0e06032c0b1800f01220254213888d04fa1c7410f83c10392122c24486270aae15842c9804087cb1c7c33583e50e4a172c38a44218e0a1244299857503d21c7c36887110b0a0a1c38588f305760ae40b687030e0e01040ad8403045a1a1417383c30c86192c0b1888f0d0e10fc38a836d02be0d9c392848110061c8a1f2c5bd07ca19d4210843d89e616a20f4c2c505920b1c3858533049a223413c82b303d209ac048817f00521aba211c0350e4d10462da84110b6d0ffe1ff836b087d1046215835a87d700d451b43e58b7a28642d285a30822139426843bf8b9e19f21dac0b90fa10ebe12980ad04dd09de1bf89f884931aec348860f0a560e320f9c4d914150546215815082cf08cc2eb408589b208cc042897a824b1cc415d8975123900d601a87e30eb601bc14387b2806b07cc0b3803504921ba438c87130f0a1f84060812504ed051e3f08a1506261aac1de814714210e0e1be87e082cf07cc3f08035049207cc0b3874a84931fac0f9c0350e3201bc34c81f304920a043a280c107061d6413bc37d142a0ea42e98347062609dc2114383806a092403782810e8a1a6438c83830eb10e662aa83810b5609ba1c1c37d007a0492179c6b50b1509260f980350d321c64037828708e2030412487b106fa28541d485d304ba0d1c189899904ef0fac355424980de1b8c3d8812581760df450a88b100e207fc27b812504e5082e23f831283e71a6401a871900de07cc1408745005a1d620f9c06f03e61bc20a0c2a702820ab20f9c699006a059e38c806f08e200b61be803d0182158c50a83a90b3a09cc441826d005a0944178404593d61eda01ac0350fbe1d2c37387d50fb61a6438c80450fda15a40b3820b0fd1074605e877082cf01140b341c7895e11540e381d109d211da022c035008a0b1403787a3059e1efc3b784710e9501ae284806a808b00d40f987e90fbe01143f685690e961b9c3ea87db0d321c64105c5650fb212cc11f87e483f712a43ec41f3808a059e34c87190a3617142b140458d32161401a87df0dd21d2c03787a30e32011408b87130f0a07ec0b384270fc203642b185650112125c3df820b0fce27ac1da82b9060a07cc352420b884e06ec2848399119209dc36580d10be60efc185848483f7291c2b141678806045c3f086e901121efc2ba85b70d9a1a1c3ec83c5143502261c1800f0c5d011634c8585006a1c6439987130f0a02e4328827312ea27f412885630d4a06940d583b4806b1a6438c806f0ae61d1c3ab82c90112100c1408745006a1d943ac896b0d6a1aec2b185650ba6223c2e284b30ea21d7c18989550eba109c5388a56806b1d5c201815b022e1b5c3a6878f0ec2059c213842908561d6406c8565092e07ec29987510aea092416483c506da27c433f868b0d0618f4447864d0cb623f44c685b505a20b9c25e823b008a00d43e141fb849e07a41c180bd001a19da0b3c757059218d40b1c40302b622dc29f8754811301bc2b9874705921d5c3a687530d321c6439581630eca15a420082810e8a07f429982490b161ad435d85630aca174c31e888f0c1e171425987510ebe0a6c4aa843d0eba07ec48683e50112137c25d41638ae61cac037874705921b5c3a687530d321c643d68427085210ac3ac80d905021d1405c82bb0ac60bcc139826d0aca16f40a5816302ce16ac2aa8251092e1d843ae803d0cee01cc0d2820b0e86136411982e70c920eba190c4a505fa1964190457186b615c42da47ad8d3215cc395806f0e8e0b2438c87130e8a02e40fe82bb04e625d4136853304a215d42b186770b6e16f40d280250d9e1d843a180fd0c9a08cc0a582e68e2701bc1404635878a1d422b9c2870c6a1a6438c806f0dc21e943d587af0ae6109c214842b0f6203643e384030dc6056c08b82810f02158c2de87b9046e0e0c29983090aea1e9437082e70c86192c44786870b6a0b44283891b13da1ea21c1c57d049e0acc317826b030a06042ab82a7055a0e0c0a0c141022515ce03787190ae61ef42b487ad0ca515ce14087810ae60b1418486c38afa093c15981e9054e09ac05680bd03021a9a2b9c40302b61b0c3db871313d61ee43da87a9078a0db417e88b70a7e15ca361c6c30f721e3e2de85628d87056c11b85090d8616e20f9c0bd03e518d6143878e85e702e44fe827301fa0944538802505e518ce4f58312873318cc36486350be606ec250839913191f1605c80f68f1f1a6438c806f0dc21e943d587af0e6211c42b285630f1e1ef42e285690f891e3e05c82bb0f1e16f4139826d0f6a1ee444d81a512dd1f1e3de85690aca158c2e287c58f52) (ReplayFast.packedGroup 6 0xd12085c2c50cf61cfc25f84dd0ff61cf2025c04701da0f742b28497120e170c162824d04f206d444680df0ad2013417082e3059a0b2c16384090b161ad436086bb111e184430f860f0b22048408f805500a6057c4f5804b03a607d441f87fb1079012e16682cb058e00bc1a285e90bc2181c025810b071e0c741c9415f8812162c35d86910d82187c315895b107605760ca81370ff2074c0fb81e1005e26c2076c72702ba0b1c3868389009a03b41588703049e0b2438582e105c60b1413c81b502fe1c1416282c90e1622340af86af01c21c720afc18f0ad210242c586bb0d22183c360861f0c56184438b87110da20b3416582c7008e005c0d5872111da138402981f7068a17a42f0860702be02842e4844f02f60e2a0afc11f02be042c2b28393092e0bf402581d282bb15a4163870d0712013407682b10e0610242c586bb0d22183c360862b0c22011c0ae872682170f9c1bd810a82bb1024164870b0e2e1b4412f82e105c60b3416582c7138a026c0908053068a17a431b8621052a0574390819509c207dc0af8565092e04dc0b1c7f903c1057e1e189cf10e1057638e83d10aca27ac45384970e4604ac39240ed858e1c34164870b058a22ec048c24f111a23cc13c8091005210f4065404d85920b1c026807b01da0c24157876881db0b1c50b82c5055e223406f877480f71c341578706809b0b2416382c5009a01ec07680970e8d03b607686d282a31d0c0d2819f0ced03b63bf819f0bf623ca03dc2c5058e0b24393804d8a66093c136826b0052013446080670d4e067c3b440679182093c136826b0052223413c80df02fe1a22026c0290e161c1c446819f01221aba023c0470eb6011c01a82930e3d011e01a83eb069e011c3b18047006a2242023c15100f603b40338047031e00d40ae82890e8e1b4c3b282bb02da1b5c1e382890e8e1b4c0b38163085214cc1ac89c50136093446d8743009a0f1c1c4816702c6100c1448747049a14cc2ba874d00821d842ce88030bee1d7c3a8875d14ae21cc364836f06ce12020aec151006a1c120a8c07b01da019c023818f006a0e2414981cf050e1ca43858421049a1b4c04d88db05761c1c381816d032a056c20180410e420b9c2ce859f0c8a192c2b188610d0e0f0c22b871480f7019c023818f006a093c03d40ed806a011c03380ed058e285c0c7885b021b093c33740ed858e14cc127818f00f709ac15981dc80cf0fac1ff80670a56108c033c4010ad2011c0c7806702ba0f1c14482930f421d1c1ac842b09e6271404d85ed11aa24fc35d86450c021a04363837b0c1e0b9c21f85b5041a01ec018875101da03ba033c4010ad2011c0c780350da21c4438b85ed0d6a1afc31e888f0d0e1c541e2815f0f42054421480670a660b1c2da81f101360074137824511fa0a6c1088179021907c620085ed0d6a223c2b482c70b6a10a41e286bf0d0e057c35d860f0c7a250c1ca854705f623f42088481042212f41944067880217b435f868702a21aec30786c10c22193438b86d1031e0a5c127826f04d6026c15782b112861c1c381837b02b61bec08581210c1207c415582cb05cd011e1c48067008e00d40ee424b856e09ac13689750052067c19c41dd8e5203561498764808f0e2417483eb00ce0ffc01a80d50e0a10042b4858b0d7e1a1c38a83c502a21e840af86c10c9a1ad4447871d0e2e1c443688389050e08fc3858721049a011c2da850503b614cc125815b0e06133c38380990136030c33581dd034614443a787228133093452c826f0356068c19c80e1121e0e1404c888c83bb17a430383c50802162c35d860f0d6a18f449f83f703ba0b52125c3c505ce27c421f8225045a1c941b28707096613c429641db82121c1c11682e702b61c0c158826d118a19aa023c2870e16093438885690da21c5c11f8721078a10042c586bf0d0e057c360862b058a0b8416382e305960d1413c8a17087e10f4023870302121c1c26981f903ee01540ed85c901420dec49f4109855e1cea06ac4010ad20ba41f583ff05120a4c0ae83c70e8e1e841268359085610a4279858b0d6a1b0435d86bf0c7a223c32685dd0c1e1a1c2da82e7130e25cc21f820d00f61d440768367006203bc25d80a3014a14cc36b86f904960422018c03101a913ce14482930e8e09341e3815d080215a416282c704f6285c2c580d10d821aec35f85dd0c1e1a1c21f84bb8ea203b4077809b014609b4245c2b10e5510f615888f30da605fc33543ff806a0d3e38482930e890ba6295842284930bf4124858682e714cc126857d05660aa42e782a680cf019c25d82930eb5019e27b84bb006a0f1c0ae806705760ae4159816d09e614cc2ba82c702ce028c20188b706b210a41498743009a028c159858500821d842ce880311a617dc3af84970ea21d741a7891082cf0aec149872a8133026410f8a6680cf12ec1e384f7006a13cc14482930e8e093447986d3013600a403381170196003c048888d04fa0b1410f8163084e0d64214843d0a66122c0f7804d035e05cc3b0404d8aea0f1c0ae84030ae608cc0b382e70c861914323864b111e183443086030d0e0b44090839507fe015402982e90822013401880ee8917003c0e4848b10061d82245c743034e1d744f48750887b23cc048824d04fa025400786270d1a14bc2458a6480cf0a24149874711e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac397887f0d6a1b0435d87c9111e1934307836906e20b9c47b814f0ae102ae05584d680b7021c3778047009a0f740ea805b00db1e7c146876480b7021c3778047009a0f7416a8565092e158c4538313007600fc1c4806d01be25a448c8917084e110c2188555070a255407b8023120209ec36382f7019e087c43682dd00b603b4146876101ce1d0a16ac6ef008e0b2e1ee82ab8aca158c2e184b4852b0f744f541f58b7e241a043c03f009a021c0fa824d008e0a541e980df054a02f4056880f1186197214ac03f009a021c0fa880884ff09341e980df054a230c3c141f583ea011c13f820d849a0f742b2803b03aa2154106884283eb011c0fa827f0ad2093402383dd13d60c4c41e82a512d202e4213873d12aa23a443f41f5808e07d413fc85310820f4c1f9421791b213840ca861683eb093402383dd0076241c2b285c3096a07d4106c901054a0cac0e180f483eb011c2c283dd0aca241c2e184b503d6063c24b856903ea0834479416983d600ec1ee824d03fa05a43e280fd01ae009401b833900ca070c25b827884230bf426a89631309083641d883f03e20bf426a8a51130907d605c81f190761ce441f82fd10fe1a4c4c241eb8da615dc4e240f5817a02b417a408788fe0c4c07a8087049a0134023885b0dfe072c0f5884101be02244b4816b04f610c450241eb87a621020bcc2b9060a17ec13640f5807e013404381f10ad211fc023817910fe09343a08169017209bc11a81a30356035c07a803700ca12dc0e4827e82f311fc189803f009a021c0bc804682b305640f541f1909e15a402381f110fe23644fa87410efe05a405c83b5056e06940cf89530d5a00dc4b041f188fe0c4c0bcc6b5111e2554213884102cf0f4c4b440d38efe034c3a040938b0a105a043c047009a0f742b28497120e170c0ea847f049a00fc04988590eca142440a831302ce14f40bc85b90d9617cc043848282f3011c1ee842712d2210a0b3c2370a12011c1ee81d5131a1b1c36588610be617d42908843054a240448b809b036a0ddc2428315062e0e42049c03f009a024c02389070b8611fc2b48167109a0c4c0bd873f081205e4179417b920e170c1ee816901721f144e280d7034606ac00a4179920e170c1ee888f12aa109c4b4883e82cf15a401f804d04be09d44c686c710da05e402389070b860f742b2847f02ce12d20bcc9a7046e162c2b5874d0ea60a541fd863b0ccd059e2b4898d0d9617d4284804707ba159424b8a0b0a4213741b286c710da1b3c3268569008e0f74126858b05ce0fd4204814b1262058c152890101be10c405c888d0e5a087c08482dc82c71ce406987748127011c1ee8565120e170c23f84610969021e0438842809b1c9c02280470e0a01340498728809b1c5c38886d1007e011c2b4804d0e461c540828725046e12ac38e83d113d61c8426a82fd0f92293c2dd837106d2143435a86c10d76223c326860f0d220b9c48a8131031e15c44e2810b813623da082c5c3100101362b48585049a00ec01f8047009a1c9411b898d0942142408289d30d8e1c3426e886d11ae1c1c1258702820b08dc50984a10e421fec08484dd0e0d01362e1804c812716fc026c93d0e3900fe01f82c9009a0a043c0404d807e013404982c7142e0b140c5884081db1e643b3812b0f35024e16282c70a66095413d80df00d9023626e8950809b00fc022ca370e1100fe16482c5007e0114184870b0d861ef2022c03f058e0b14023824d008a013404685cd142e09341ef885b0bf615f40c082a6811b0c9c126888d07ba09e448381d501ae15940bf85c30d6202f40d5802501fa05940e284b4809b1c343948491056615f41548029054e024c0c086ae808b093401f82c7058a011402685cd04d50136299888d0da60acc06f8842808b1c340868728807f013416480ed007e1d1c184824f0ad20b8c1648047012e07f439884090b161b0435d862b0d220114137818f0095019e26e84a10ff5012e1648309012e07f439883dd0f561b8417082cd05960b1c48385650b86125c3dc84dd0ff6274c11781f70f6e141c2f484af0c42058c3da40458ad20b2418481fd0e6210242c586c10c22011c1ee87a50f561b8416682cb013602f4056811f02421a9c02a805700a605d41a285c906f6041404688af0a92113422880450c2500fe076803f058a0b1c0338a16807f03b42b4804d05c20b3416582c9058e0b14023804b007e042c3b1415f89161d22085c18f04be14cc44681fd052a241c06b86390b861cac36b87530b560aac1f680530c5100fe134856905c20b3416582c7058a011c50b82b1007e1d04204858b0d821aec315861f0d22042a0aec44b093a268a085c825049a09ec13c80d7036a05fc35681ab109e23b42708053042e057201fc327049a223413c890701be035c2e1803f0b16162420484dd0e7d00fe1ee8565092e241c2e1817f036a063c360861f03a600fc07e8165038a12d40d5868880970b1c50b82b100961d0412680ed009a0b8c13785690812162c3608611104a1bf43ff824d059a0b2c162809b0bf6048408f8175097e015402b805310a60d142f885c906f60414046866708a21522025c24d01da15a4026825f05c60b241628047111a0f744e2890701be035c2b2809b017a170c24b810b0812012c2c582950d6a1b0431b888f0c22164409080530dea) (ReplayFast.packedGroup 6 0x146c11b80ab142e039c3cf86d50f321e3436e81e30f2e13542538605139a293c49c86b50d821aec283850d0c7a1934348829b11fa0b9c3fc812d03be01e44d840e78a6e14d428d80e70f7a117c32b81e30f6a20343d484d5083e1812073c2370a360934073884110a6241406f816b118607142fd810b828a0b72073c0e703c620340f1824d007614dc29a810b031602e40b183d50549058e4218163139a20ea0f1c8a3052a1712085c24d022e042a073c24d06c6241448083d5043e158c16e85c506260372055c237004214e429a80e70f3e1b543c087990a4e095406f83d5118627ac1528797013602ac26a84a70e5e102449f893909860c643c540e78a6e14d407387bd08be195c21681fd07aa1cc42b289eb0f5221fc24b87b50d76135417e893a81cf14d4073885b1082214c1f980df07a6230c42388130bf60a7c1b684ab109e078c4e5877e81cf00ec12781fd0316039c24b84ab10ea15920c5c7390e7a03d606f83d51186159415280f50421039e0fe824f046e146c073810b8a6a042c0c582e70c8a21b443f88148317052c40480df07aa230c07b8023015a1972085c10b10860f5410685d2821700ec29a887f0d821934173814b02b6042c06f83d5118603dc0118565015a0bd4108410b8a6a0e245138839072e07ac0c781f081cf093c29c85350a060d8c204887f01be24041ea86bb0d1a0a94307817f013609ac1c78393055e1dec40783191395036e04880010ab6008429b85350a761ca438586d106c21c9c38487150076093406d8117021614cc125870701ce21bc35a863d053623f409681d90e0a137425589cb05ca08ea06dc70301b61c12085c2b10da623cc0c7866b02c2231439040db895608dc28d838910fe1b0435d864d0d220b9c0ad871f00be1c8426a8964812300042ad8021058a0b1c50b809103d2042c06d8471085a1b8c0fe808881b7036c0c542a9920a149a0f4c72703d21c22048c001058e285c162855b01221c14085c74704aa24143ac409180020b1c50b82c50ab6008404884ab0e2a042c3c0818b8316149a085c24f101224143d4409180020b1c50b85ad05c20b142ad80210712024415487bd08e2117c32b842d0dc2042c166c3d50ba50aa62ac802104aa241413d8279108621043c9883d01ae070c4e9810f149e1a2426487751076069423b4091942e1ca43858709021e01ec04842a788aa0d7411a42658e82072c3ce401d849a0ae400e88da8437069c10d402f86aa00ba079c49b01e5086e13285d8828b051430c404384ae086a017c02f008508ee1aa864080d71564035422b8b8e172a10bc2ef0d3508461ea832a837b095c19a417987aa0d7a0bbc9c30e8d03761e980dc815702e4055411384a221f2078c24d1135038e3bf81790f39036e0e582550afa0acc15488f3054e2304193810d017a060419b80db022500e601c80e300e502962848a4f046e00ca04ec3c905fa129450f8463013a029434d40338932142426a85690b7629240b8851d0d6a08ec11583550d2e223c4b885b5006605dc16480f0833b181439440e98b86241a031c06301d1066e1ee88a681230954384809104d5042e1ee82c90f4a0b1c29982cd0ad2093c0fe82950aca1cc43da84970f5221fc26a8a4f1272084417e86bb06e20da40c7860f06b6042c1374043808601241ba4199849e0abc136826b118202f40cc4109849e04220bdc811117e2132078c19d0379005600a817b01e106660cf80148323093415583dd0e0a011e39487250e461cdc3904001800214ac023800101db0a4c1478744808f011c00081910b7e03b20c8c0010142011a0b0c4a50421028614982890e8e0e243b28569014204143a883c90262017e1cb805f13d504c63a887610eba0fb420e82fd042216240c786bb138a183c348809b143d028614982890e8e02842e180ed927a14ba050c75f0ec202843fd849f0ea102863b08569049a0fb426e8743099e0424395853310fe0b1c536404d838a070c0b281af004a03f2000c04d000219c201fc6bb0c1e1a4450e83928003011c16a804d00b60f740ea83b3052a03b403680870ad2159417184970332000200ec8c102a1000601f804d00b60644143874d0dae0bf42b484d505d20a042dd82110d76183c34884630a86113c0988743076a09842048393003a028400041318ad213542dd86b5111e16d428686bb0c1e1d4c3a686d705fa011c21b823310de066c3e4813106e20da437c816106b6028447b419185fa15a426a86e10f561e943a38237042e04543b4850d032206660c78210832308dc17e856909aa0ba41da85bb0422098436086bb03220664204864d0c1e1a4417384630876150c2e480a107250b56026803f00b60ba416a867085d30a04238874485c71ea4143875085ab011c1ee80cf0e0224f40ea85650556170c043849700da15a43fd84dd131a1b1c436887f04c202e44e482b70ed20a1c3a142618e620a1c39540ed8f6a0a1c3ae40cf8f6e0a1c3af40878eca0a1c3de406d8f720a1c3b0405b8f121c2a026c087009a00fc02d806d0ea201b4146878a80db011c37783dd07660a540ea806d019e1d143ae83ed0ec216ec35d82610eb21b9449e40cf808e1bbc1ee83b3052a07540368569051a20343cb879b09fe135408a850d0f26037c46180cf054a03dc2aa894f0886158a067c2fd0f1a1e1c36e85690136)) (q (ReplayFast.packedGroup 6 0x19e023871f049a296411b8a610e3a0df42e8870302b602a4386810d0922222c2be81850a61011e1eb81d4802b097c0038585002a011c0338069106a01ce4298841079e0fca034c0e9006a02ac32a85d280cf011c00a858504be001c03385c500d220d44298841079e1ae2034c6550ac5019e02380150b0a093412f800700ce01cc41a80c107b201a41374073849a296448381e300e220c2033c24d008e005412f800700ce20d406083d90cc5019e12683dd00ce0304152883b049a0f7406082a504de09b452c85690b0a0b2c0b481ff0436289c2a8837f009a0b0413c885d092a0b1416c8073086a14140b280fd010624c41fa858b0d6a1aec44786910b6a20fc101877480cf0f742b284970ad216141268833105e20c411b8a4f09aa141449c8589100e07ac36086bb031e187c348898504260c6c22481d3036a049a023c01504be001c38d87270e46011c2588a62808f15a42c28725008e1c7c2e288a30e2a0a143904047846e15a42c2824d07ae1c544f584ab0e42293c26a87c9033a1414283850d06ca0da41b886b50d8218f4326804704de07fc1be871c808f1c5c38886d1049a031406380b50e061abc0e188c308ba06f413c849506fa0b141db855705ce052c0a78447115e0fd416d857f0e1a010c083818f0a820a6a00ac56904be001c2ac8047006a00540748835049a030413783d90b0a019c3bf8079109e01a611a80d700fe01a203cc49d117d019e1268a59018209bc13683d9043500560448559008e00d423f8585049a097c003807900f609b413781a3034e06ac00a806701a61cb432f877307b622a200ac01510ad022608b804708fe1614126825f000e296403c807b04da09bc0d181a703560b0434680d7046a0bdc17886b307b61b7a03dc25f000e011c03c824d14b2156401a847f0ad21614408807b0112285c16380b70a1208dc08a8a4f0152024c417877902960f6c4e281a501ee067c06b8338816f064442b408988fe20440448509046e293c3bc82af11e502260cc877c80f711fc2b4806702f501e62ac803508fe093406080bd015a1acc419823713ae019c417877303461164084831300860704415890501ba0b72023c5690b0a093412f80070e361c9c0238703018a24bc15882b70e0e1c5425188bf0e42026438e40478e221b442ac847f0ad2011c38a83130946017438f840500f223cc53184b30e42112c4e888bf0b16137c03d86b50d820b1c447864d12aa056424040798ab215a406380b50d5e022439088bf0b1601e435a82c7111e297c4aa4089896615941d081a3116501e6383807b024501762e189e4808f156423f85690b0a093402387250942142411b812b0e0e069c08489c50e1a031c05a82c7119202a435786cf0d8e1b2c22c80430c7e21b42f981b509061514141858a800f000429a85590ab6001c3ce872710821bfc42987bb01be0fcc1e9824d118605ac13d884710261d8c2fd81c500ba213c03c885b039602240854079904a1ffc37e823e80bb0514137826d05ba0a8415340078002156c2ac801d000e01743cd88030f310176073803b00ba200c05540078002156400e80070e121e6c29380790f31001e000855b0ab214e429a8007003a039c01d805d015612c408285650ac20f0c05b88ef07aa1d6440488390fee1bd440c8843047e1004263883b0d761154307848d071a14941ab40b7849a14e429a871d0e521c7c38a8401098e24fc36086bb0136193430784690e4202640ed870481570d841b183d50ac6170c1bc405d849a1c9441f80f510a1001e00082c9003a039c1638a17058a095406d82c7142e09542d782c5003a0e240558905016e2104003805c815716bc1638a17058a00740f4836101560172073c4250f76117c21687b900f30f54504405d84aa036c12a827900ba01e4482843d0e7101e621e870280bb09ec02e80790a6a039c48288411072174c1e1865281cf14d438a871f078a194a06dc2a90e1102de03c80ab120a2104082883e81571c94082872680f30d84482836280bb210c06f8728803b01742cd801c80bb01e402e8001010b156c3a3407980ba1d8c13a805d00f200740008539015602dc08b82bb12ea08ac36985ab031e02143ad40b7933a1d443ad872b07920db44c88403113102ae0f38758813b0b14163817280f30004010807900ba1d12048c4d50792081c203809c80f3007403c80010ab605da03cc07900ba1d8a03cc51b000214d400e838900ba01e43b28751079204c4451805f0b8901e602e80010ab21d7a02ec293003b00042ad85590042024403c80db003a21043ce88530f760fcc132824d07a6038c4238813046602aa00ec05d01ce1d1c0968233003a1d0a02ec1f5004214e407887810f32149c3ca80df07aa1e2c15a856513d60f141b6830b09121e5c1908901124e0fd4201855502de1d9c39783bb016e017415e8143025103c611b81f5025a117c21687b307aa1ea44f580ab0f6a0984092892703da1da40d280f0825b07d401d824d0396062c09680df07aa0ad435c8312825b20e40558808800f1b140ea800681b71c1400080790e3a1c9c0f3871f0e2a0084384855b0e16024411b80ab0e060aec1f288f28157100c0ad82e7114227c203cc0010ab6156406d80790156039e010874481571d8c3a3875f0eb209fc166407981b60244000855b0ab2008429b85350a76) (q (ReplayFast.packedGroup 6 0x221c3f040a5800e1db2050c7e50fda1db43df84e110bd027627081b2812f04ec07c40938fca1db40ca874a811306ac0d182f4810f03041ec80fc80ff05fc0c1827880f3135435b4031825e00c2039c5870a7a084a034c3e10ac500ee201811e805b0fec3bb40158afa0acc2d3400f801e1342003c0010a56001a000c015000e03ac03c802d00e600043ab83cd00fe01a41e6803a80ff0f342df84ef082a27fc02580e480d318cc01e402d800e03b40398007002a00b403c81e700021d5c03485bd116101a63a88761083a0df41e6875b0eba1b6404288871162093401984b5090e28e42ab890f0b2a164c369804d02a2237c119895c8003007400087610ab2200c3af404b8a9a15e42bd804a805b00540168006807727ac18985e2805b021404e80ec802b001c295801500e61d9200ac03b002a00b4003807f010a14a4034803d86fa00f4236407f802a01fc00340838b020bfa03fc3cd0a5101c6038875f0956203a038c49f09421d4201dc007010a020c00a83d7005a001c45380ed142e0b1c00a8569005a001c2b2824d007627ac24b80730ea61b5c3a6875f0ec201fc2ac8509131a133c0d380710d9e1b1c365872b018e02d4326863f10da17cc0aa867705ce116402181b5090615143fd856d053604043764085851205da041c015005a001c1eb88a7010501fe03f876081070a4c076856513d61d84084849700ff28ec3af407b80420faa00ac07b005a001c03f80150002156c0bb80010a7215a414980ed0a5e1d4404c875b0792124a03fc0150002156c0bb80010a720a5c2b4829301da1d443ad83c90802292c49f815f013623ca03dc007052603b40508756805b001c1478007005a0352026c247148500b60038073005a0a243a3402d80e600b4003807900f601b41be83cd0ad21d7c02687450ec201fc1628083141e21bc0aa872a810709341e6837d007a1d0c03880c7016a19dc0a8845d03861b4c157804280ff22c41e68565049a0df4446827901c2070c51c86770d561104123407b88fe0c4c1e682ab006501e63ac80738526001a036c3cd006601a62e98312809b0f5c1d94033879a0df44ec402d806600b4026800701d60774003853905261d743a8875b07920bf42008148805b00b4003404d802a001a022c4e1128d00ce0038033008a170c082893d06c50116003803300020132019c03305261d82019c01d002900b6000801585261d5a003c007002a1bba003c033000e0054016806905d201140108035052a0c4c4db883c80d30054016800700d20ba423f8313136e1d62034c015005a001c019828d0089016e2a6857f0b02012e17f83a4808b012c01a8045052a1e62022c74508fe0a1c3c08313136e1e4a019c015005a001c022805b00660ba4010803510d616fc03d4033802a00b4003804508fe008401a80330555016e00a802d000e011402d828d0eb9016e00a802d000e016c034875f05d205e43ac4069851a011202dc015005a001c0228021006a016c033c5c310d5016e23f804500422044052828d0ec101163cb804b006a01143cf804b006a1e4c2df88b0809715642ad85270f3205e43c040458e8a106407484ff0f3605c43cc81790f25001e003802100020a343ab4007802a001c3c8403387aa0f742938034805b0054022402785be169a00ac0270ec6009c00a8096804f00cc00a805b005a009c02580850069012e0fa8764804f0f6c2c2806700ba1d8402e85690b0a0f6c01381e300961d7c50380c10db20e6450083a70e860fd426e858e804f012c060858507b61b644358069004e1d0a034c56910de052c3ac80fd06fa13b2025c2c90e8d00b6019805b07b600540258069006a10b4016851280d307d40434027804e01c2025c03300b60f6c00a85850096019e01a85d308bd012e019805b0b0a005402e80670096078c067404b80ba012c03640278aaa0e9c1d48a5b088a009a025c0c100ba012c11b828700d101c6136821b04dd01a62b483db0f6a13542c486c10c9a1ec4173837d029613d2013c02701f9012e2b483090592184c12787b909aa09b41378589055e063c36086bb0ed218ac348804a80cf00cc02d83db002a019c034806d0ad20a1c11b84a10dc6282c5008a3e80d300540368287046e284c3da406781820c24164824f0f7209b413782370942142415781710ed21ed426e83870a3e220452e86a080b7097c00380150eae0a1c3d7404d8b8624f4415403380b6005600a876300ce005412f800700661d5c1ed8765008e04f2019c24d14b2097c0038067002a16142b48757018221ac1ed889d04da09bc1528071092e063c3ae806907da1d842e2858900661aec3af869108ca086c51384490e86013434e810e80cf005438240338ab200ca00ac24d04be001c00a806700f220d442d80c101c609b41378491027e285c2ba8073045a03042ac803507b2105413b86f3110208d4427849d03e6215c2e08a250b4101e6033801504be001c03c807f03ea020c1ed813c810720c441583d50d7101fe12f8007002a019c03c883700f721540bc884280f3093452c847f0ab200d448383dd03ea20dc03882aa80cf097c00380150e361c9c394809d008e1c7c033872310061c9411b871d079a174444389eb0e06125c38a872102b60db403d80790d0a285203dc3050e0e13644ee4079818e02d4357406780ce1c942de88b10e39) (ReplayFast.packedGroup 6 0x1fb201dc03f017a0f7414a819b0aca1f9c3f48569092e1d2c284803b08121ccc044876d05ae13742474089834e0ed201dc03f017a0a5418987d90fce066c3f4850907ba1d2c2b284970ad215642f686b50d761a5c447860f0b66109c01d87e10dd2059c06c83b914e21e8c1bb808904de06ec04d8485062a0e4a01dc0bd007e0a543f3819b0fd214242b485590bda1ad444785b30b6a04e435e85f50d76183c1ee874b0aca125c2c286e70fb61f5405d851d0a4200ec0d384c909b613343df80b901660b3c17c88f70fc21e8c04d8098817b00fc3f184010fb20f143f083d513d615943a58313092e12cc3f4836d017600ec0d383b50f7e1ccc2b788d70d7e1a1c21c8427077229c41bb851904dd02ee3b682d70a2d02e61d7866908f61a942a9850e816708e411488ae807f1f6401f80ad017202cc3f640b98fca1f6401f80ad07ba0bf437387d50ad2241c2b28a45092e058426a89bd031e1ad435d826f138a0ebc31e888f0d220914127825108661e8c3528463136a1efc1678017089e0b4414c829b0e96024c0ca83b511ea040c39940ad806a1f8421983d5049a0a9201fc0ad017a1a94128803f006a15643f084330fce070c480403f81721ccc04d87e505fa0f7405987ed0812158c2b28a45092e17b426a803e816716fc051c93d0fc100ee12782af04da09ac46081d0806308f43c280310c1e1aec4b5403181460f1c204839502ae25042c586c10c22048400d80b30d0210fc03b8879007604d435d899112e61fac0ab83c70d0221e42138409087e1804051803101a203bc18d87d880631f8417c85430a8e0ddc1e3843f0fb60f0418987d906da0bf418d87e90fca03bc2598455095a1d2c23c876d13860a2c0c7824d04fa00c409981b503ae05f2059c86110da17e2057c4a7091d02ae169829b026a16da047c4e10491022e2a5854d0af2240c18384f90756009c23d406f8b7e01ea02dc1f5049a161402d851b00de0e245138035072e0d8a037c1f507aa240406f856514720ad202dc7e9148e17da013c7eb00b61f9401380150052022c03780af01761a940d082c2811700543c28a37002a1e14010802e80df00544c0405b8e9600543c280210136063c0378981006a00bc3f681fb00ce016c3f4406f802a063c3c28021130200d424b8021013610dc01787ed00ce29cc48340678ad21354302821d0bbe1aea013c0270fd200543a580618f0a00842388a350fd6019c037405b8abe1f8202bc5a50b4622b420784e912f9014e2df8034808f0f343f04027804e014c00a878500421fac4f080351301009e0298027002a1e14014818f0fda015c3528459034206040c1876d09ba026c44283f10f7e011c0a04057802a1e140578a3680a7009c02987ed0fd6159c2a680150f0a0084014809b031e015c360863112ae28dc3df80af07b615fc352805b05b600d202bc0290b16162403084dd0e66015c3b6406187ea10143f183d70aca11cc1d240578166068435240538a9615e42bd82ff12fa106c27c804b08ea16a42ae87ea804f1d2c00a87850052063c3f281ad036228a40c081850306009c023c0bb146d009e3c2809b01921fac0238557110a0e6c0a080270f7e1fb426a83f0808f129c0108567005e1fb426a8605043a1aec13186910a8a084a017c1f500690056014809b031e03041348267016a0314352873302ea068c0cf8181030a1db4045851b002a0fd41cf839b008e00bc20d840f12fa15e42ab402f8eda1efc3a582d70fca1364253870f0dce1f6c3ea87ed0ade02ac06e858d029a054c36086bb0d7a18ac30f86910bea07dc0fc8a410a46076402b8061051600bc30d81be808f1a9437481110282034c2be82db0b8a158c3f540158e9600a405a86a5033e063c1348267034605fc0c081850eda022c16b851b0fca031402387bf00a61fb400a857d02820cbc19d850080a7023c4de4047831e026c06080c50e6600a405a86a502ea068c0cf826904ce05fc0c0876d0116014c3a587e50e1e1fac4e1804713421f8c1be83cd074a0be417687d8811f13643a584a70d761af434885f5148211ac28f87e705f214143f58495144e01561e689fe80a71db414b874b05ae1f9426c84a70e1e1b9c3ed87d50fda15bc05587e30fd60f5c4e9804500aa028449c86290a0e14342a180dd0d7e0d941a080530296053408c8447115e109c2f540558fda102c1fe856f0fca1db414b84d90dce1f6c3ea89d3008a141c28680a10c5215142a186650cce1ad40298055023a023c2e440ab82ae035a045c7e5016a1a940ba874b018a1ccc060870f01361b9c3ed87d501aa1f8c0ab80db01161efc05587ed01af101406e40ab8b0a02aa045c70f0fc61d2c04587ed0157035c067408b8e66055c202808b0b020ab407f811f0bb61afc4b5408b8e66101427081570dce1f6c0a080d30ace25f42c6833f0d821aec35f85dd0c221a44343811f024201543ec83cb009202ac1fc80ef0116085a06dc6a502ea1d2c04d86e907ea0e7c06d87bf022205042b3857d0fda13842c686bb0d2205743f385d30fd5036e1fa870f0e661f8c0ab874b0dce1f6c3ea80db01ba0c1c3f640dd89c215bc2c686c10c2218ac117886703b2089c0fb40db8fd2097427285790b0a168c06bca470fd503563f4805d0fd5034e2bf8140819f16a42d2857b066502de01a80210f0902ae25482208153)))) (q (q (ReplayFast.packedGroup 6 0x12e0038784800315ec2bc854b05fe000423d84f9000e25f2000c5790af60bfc2a6810f0222106c1d580010096068c05a80d28097012c3ce40018002022a088c5790af60bfc08780110026023a087c57b0af21534014800908360eaa025c2710e4e15e412183b10095043605880c3014a0adc00389790d4901ce26a8072815715d40554033894200ca085c43707c1041621b816c81d310340744101888603a207fc41301d103f61ee80e881f30f4407440f787ae03a207ac5bf01d103ce00387da811715ec2bc82ff011503c617e83930a8600d2076c0bb11de019a04bc0970aad03a600387e281cf06544bd40e5815e095c2ab40e3841626da070c9330bde0c92026c37d0aad000e001804c81bb000c29840db80060ce206cc00313bd035e00182f681ab000c17a40d380060cb2067c097014611e2053c0a70779002e20084a505fa1354501800a801f11fc0074067872e019a064c45b00cd03160de8066818305e403340bf88fe086205ec21500cd02ee4f58066817311fc4c9400588fe001205bc1c300cd02be22e8066815b11fc25a40a3895e019a04fc47f0391027624a8066812f1154033400d9146019a005c2fd078a100410382410719000e00680030016023e00386a480e71afc34a807280e329ac53740698d2200d2033c0070fcd017e100866880b321b43478195013900d626a84a508c500663f6856900ba008437387d5032608c426e85890c5228dc36086bb0d7a00d431586910bea07dc02f87e5094e019c05784cb0ff200f403489cb0032143414b807703c2188c31285c90bca027c02c405f80ba146c02f87e700e2222203dc4a500ba1faa031c021085e00d202bc575053623f408081030fad008e01186f6807f0cf4009800900220bc417a83a4807b138c0fc834308d500de1ea89010aaa245a019c50b03721212013c565004e10542df804b0b42015c27c84e908de167c475897c804f15942578033006e017428d874b038e009c513403780c600fa019c313007a1f82013c0630e1e0a2c1e6837d00ba146c3d180270fca22e422a84af007a01ec2e2855704b2091c181859908e9009e3d18063079a0df43748461006628d43c28563006e025c2e98565004e031c159859d090e28e40218a42811313f4275897c80f7017428d806300f622e418987e1007a178a03dc5c50b26012a034c0690fbe1efc2b7819704be294c3f382e9146e05e43f040698f7e15bc0cb81610fb1017e4f583d700bd017602e856301461f9c3a587e900f612cc3f28089004a1c3c3f088b107a21f8c4e187d90fbe0bf4012870f0896128c03489c511e6063c04784670fda1a54328867314dd022604487e0814720043f4408f8fbe1004012870f0fb20f1422582fd0952119c07986950a7e19cc5378733011e265c305876c811f009404340898e961e1414889090e1d01ee02e856080d31f64034809b00ba1fa403d87e30bee1f94051808f0fbe0bf42b0849709621f9c22586a30e1e28dc1f080830f0a003c06581170111028e02e8562811f01740594089932e024c04484670fda1a5432886730ed6033a034c0690fc601ee02e80a280d300ac014809b086e023c3f680ad00f6009406380c30e1e1ccc04187df004a118402e87e90ac21b4c03485631006125c15c87e70126112c25c40b391621f82056c7e90fca23c4259847c811f023c3ef80c7017e2602047c07b004a030c030870e81131db420084b30e961f9404987d909c2242a03dc43700f61e12036c25111c10186018873280bb2914031870f010629143f480630e1e291c53980610e6600c43ef85bd00b9018603089970111018652280630e1e020c52287e90b7a018402ec05d00da1f82030c089148a018c38780610eda29cc52387df011e00c4054c2b10e650266136802704d50226522898100c7009405b40618112018c3f4876d0e96023c04b8060811f291c2b48a73148a1f7c03d8401078e00c43c287330da623cc4ba818f00521f6404786a5118a1f9204bc6d3002a23ca044c74b148a02cc043c9c30e1d018e3f485bd057e009438780630107270c3a540638fd216f416082bf0eda291c03187df00ba03143ec87e5138a138446c818f0d761a444ca87e7096202a2031c7e90b7a0afc012870f05821db4523856914e60e2420083c700c61f8435d860f0fb2020c3f2890d1296023a041c5bd0966026413480b101861a9422c873480c71fa42de8a470142162c02e84010fbd01763f484b30151016e2bf8082806f271401b838303fd00fe18985e30fc100de01b86e913be27ac0d181ab0d4a0e040a340378dd200dc4ef81a303561a941c083a908e61f043f0403787061d2c3f281fb004a01743f4870f074e0ea445283f505f21fb42b484d50b0e1aec3488985031e27144e1402580761f7c02d802500ba1fa2012c05b00761f7c1ed80c1006e1f94012893d142a0df420984450752096c0434037807e1fb42b4803b0fbe0f6c3748a0113d61db43a587e709ba08c42508509091d009602d803f0fda022401d87df137a1aec3488907113a125c23083db0182009417c8985031e0ebc13780970aaa139a012c0c112920eb41d484450702021c07b802500c600da044c03b0fbe0f6c060824d054a1f8202dc03b0fbe0304056403f80761f7c06081f5015900ee01f803b0fda016c04480b3886600d2044c03b03ea) (ReplayFast.packedGroup 6 0x600a800b005e001c001805d020e007c00087e500720434021400b802a000c0058007002e00fc017805d049a276c00f826b0e66045401d8110807f001c3d1403d81d6005a005c00b002f001c083400b800e017400b804f000e00e4005803f0186010c001403b93d21f62015c00700c1005e13a800b007e013c08880070242000c00b801f04d5005e01c802b0242033c00183c7000e030c075809b0aa611e423d855d04161324093803d00ba005c20086eb0d021ce44df880880170054005803a809f0054017400b8016001c12980030222007c08a826a8017001c01c80b10006002c52380438fb20db443987328017000c003805d00161f6201fc0eb0072005408680ca8073001c00a8003020e1f7c00f806d0072048445a86a48073000c08380150fbe09cc00fc11d023e01843f64015802a047404f808f018e048413940158072007c08a80070fc200541e681fe807300e4127812504d500e601f8007000600e439989db003900e6083805d0fda00942028157007209343f083cd007a0c2c3a580e10fb100e601c826e807f001c00181130fda1ccc3a5805d020e00fc03c8110807f1164202805d020e055c3ec83cb009224cc25586b706da1a0c08c865b062100e606380b501b5007e0908123014d005e4c187288007000c00380139336158a007c40900d1000e0018a17049e0494003800f01321f7a007c0f5000e1fb42b48003142e1d2c0838125049e043c084833104d6044404d810d031e1354399840900e6161c33986bb0d222622001c007003e026c08780f5004a041c3ea86e70fda15a401c87a313b61ccc001838911ae102435a86c10d761a5c44786110c1e1a444e087e101f2159424b8013022202ec007855913521d2c3ec80cb017a0f2400b80a8802703c43ec4003849a15a408780f5005e000c07b80b5018e004c06b855701a603940c4811101aa268201cc2750039007e00f89c511e6063c08a81210246047c08880070e66041c3a5810f094e03d43f684d50ad226f435d8691042626142a182f900720f0c07b8a4b0fbd00e62b487d902c200bc05383a8803f001c00ec083020d004e2aa8013003a029c090826e803b1554091826e80270dfc2aa80dd073a048c02f8111000e0df42aa81070106031400e874a8007159c2a6854f0a96001c39981070fbe03dc009874b003e044426a84a700060fd407480ff0b0e25f435d84c50d2200e41d48015016a031c352818d016e270a01cc54f05f20e8c52a846a8007001c2a683a7074a091c00a866d14d215341d28003007e160c1a4834b024a04bc095401f81ee02ea009c0f7000e15343a580130982007c4be83ef04161aac3f0401f86920d341d24013800e041c2a780130222270c00ec9d7149207340554013800e041c2a5811508f6029417c805b04161f6406c809b016a1a940ba8a170942001c37387d50ace152c4e18043036a061c0e0852f0d56109c03586b50ad61284355842700d61ad42ac850913521b2c2f984830ada150c2a280cd0d921b1c44b80d10092007411281cf0252014400f80870bce004a00ec049094214242ac88970d56034401c842700ea224c4d4806b09b61b3c36585ff0d3e1ad431f85f30a42120c2428545062e162c2b680ef0236013c0a6829b003a0a72052c1a90149022604480a480db01b405240a183de0282049c1ef0125042608480a48227044c052413183de0b5a097c1e5014904b60f781ae825708240524129840a0292093c4fb0149049615780a48247067c0524121834a029208fc2b70149000600080a480bf017c052411d8572029208cc4c909ba11ec08ac1a70149027e18280a480671284284836d06e60dac215809f08a2232c17580328223001c3f2410f800e0172000c001117901e603c87d8820f0094387408f9106023a05ec4530179040e2b480fd8802161a034c2fd0ad2135410385870a8601a435d4027808e009a04bc001012d035630287f50d69034e12b8350817b06dc472401b937a1ad436086bb0c561a4400d40ab947a26f2054c973077e0f8a053c38101a901de05487be80af0acc3df403d8aaa094c053401d841e007200dc88f0c7a15a426c81950462129c4e589cd11da080c09b87f9007a11ac4e985450a8601dc168801b01560d6c0698057010e0ff42d883e8810f040c083810e80770a2c3ab402f800e1f7a004c0f9144d001612685568003001c3a58005005e069c04380070012063c000854f0a9603f402e803b0fb2146c16b84ab0e1e01241e481110146019c23a830b144e0be419186610c3e074c4e181b5017a1592088c0fd010e001c002802f00761c3c14587a301721f8207ec00700021f7a017c0070e9600bc3c240f381fa158a02bc0f300ad043e079862c812303cc04840d381e6175204fc0f30619013e079864e803b03cc2f4401381e62512008c17f013d00262bc857b08c219e427c80110012004c00086db003a1a92002c57b0af20014043806f009e13e418782910cea24241a9404f80020014043806f01a615ec2bc854b08f616a41a3804e81a70014043859501a626bc484875881a70014017c087004200bc51a408b8546158a043c0070fd5001600380050f0a001c00087eb0fbe1d2c01d8086800b001c02587eb0da600142ca800c800b156400380010af615e42a586d3138a165c15d800508f600bc4be83010195)) (q (ReplayFast.packedGroup 5 0x6c22487bf054201343f0400d800a011c0174009800600140178027000a00bc00580090fc20f34056856480131f84083800901ea1f641e5805d06da1f9403d800109b20014017800b06fa1d2c00c80491316008c17c824d00aa03241834009800a02cc0174005800a000e3c28003146d0016007805d000a002432887ed0002137408186bd0bea002c00a874a8013003c00b8009000a041c0128389006e00ac01287ed056600342ce8040801f002400b80388013041c000805d0fca13640048093001e1f640388012801f01743f287d50dce00043a580050ca21fb400d807680131f940028107000201743ea86e70012194403b80210fda15bc05086bb0c1e1a443ec83c905fa00d40168543012100263f287d9000a041c02e83c90066015c00787ec800b005c083800100ba002c018809b003a093436980090fca0044057807f02fe1d2c42e84a70fb20f2402480e705fa1a5430a8673064622ac1858377013a0014111851505b90046014812c801300c400e86d30052093400b8107034602ec00886a50012025401580970fd900ce02e82fd13d226ec07a87ec8063041c47980228023004401886a4802f002c00b8565007a02b200bc74b13360074000800b0032017428487d9093e041c01283890faa1b9c49380170d52042c3f280330fd900f63a5801d0002002c00c805d0a121f6424f81070ac600f407a86a90fc200ce01980b90da500f63ec849f007702343f64039814600242b24037822e0412008c0c3002100ce15d8010806302c4008402b800e00c2011c085010500861588010803f21a43f440158fb200543f64019845a04c43f44015802a1fa2001c10f000e0064001806f004a012a001c01f00060064010808b009600044848809124e1d62010c0f501e5006600387ed003e000c26a803d0096001c4de86bb0d221d2c0cb89151459000e00180070d45005e118856909ba03f400b88928007007c1c4800b000603b40884003804200ac00387e50416161400380250fc21e143a580190502158c001810112d1000e01287850416018c06f8037011203ec01180bf00ca01f40408002805700842c2800b13ee158a010c02b000e00943c2806f0ac5007e00380eb003e041c025401f803e0084015c0070fd90086017886b0042014a00fc655000e043c3ef8007004a1e1400f87e5137a1aec348802b063e11c406087e08057001c3a5401f800e1d2c05d8007004a1e14517800701c61f8200bc4a10a12156435a86bd0d2e17d40198520802b08c426e89588013002c07b800900cd004600387328017146c0874003802204a2000c007000600043f68107002a00bc01c810d0055) (q (ReplayFast.packedGroup 1 0x64004803a800b002c00f80010016006400487ed00ba041c0068005005e1f543738023017609343ec87e50126026402480590c3a074c0da8279008a) (ReplayFast.packedGroup 0 0xe1fac001874b000a017425080010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2080779 : (runProg 6 (evenMask 217) (s2080779,get4 s2080779 0) p2080779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h43 h58 h60 h63 h64 h84 h92 h96 h100 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2080779 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4098 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1121,Z2341,Z3433⟩,⟨(R u71 Z366 71),(R u28 Z1395 28),Z2615,Z3759⟩,⟨Z602,Z1757,Z2802,Z3936⟩,⟨(R u65 Z843 65),(R u121 Z2100 121),(R u121 Z3150 121),Z4017⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4123,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1174 71),Z2375,Z3519⟩,⟨Z447,Z1477,Z2654,Z3827⟩,⟨(R Z678 u30 30),Z1839,(R Z2884 u64 64),Z3954⟩,⟨Z897,Z2158,(R Z3205 u122 122),Z4034⟩⟩,⟨⟨⟨Z157,(R (R Z4144 u43 43) u60 60),Z157,Z157⟩,(R (R Z1229 u84 84) u96 96),Z2464,Z3613⟩,⟨Z482,(R Z1550 u96 96),(R u101 Z2734 101),Z3879⟩,⟨(R u71 Z745 71),(R u37 Z1909 37),(R u57 Z2925 57),(R Z3977 u60 60)⟩,⟨Z954,(R Z2222 u123 123),Z3304,Z4052⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u28 Z1302 28),Z2541,Z3660⟩,⟨Z535,(R u28 Z1611 28),Z2771,Z3905⟩,⟨Z780,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z3995 u84 84)⟩,⟨(R Z1049 u5 5),(R Z2271 u100 100),Z3353,(R (R Z4071 u43 43) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4106 u43 43) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1127,Z2348,Z3446⟩,⟨(R u1 Z392 1),(R u28 Z1400 28),Z2630,Z3763⟩,⟨(R Z621 u5 5),(R Z1762 u100 100),(R u63 Z2811 63),Z3942⟩,⟨(R u65 Z853 65),Z2117,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4021⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4129,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1189,(R u63 Z2385 63),Z3531⟩,⟨Z461,Z1496,Z2663,Z3831⟩,⟨Z703,(R u37 (R Z1888 u5 5) 37),Z2896,Z3958⟩,⟨Z909,(R Z2167 u122 122),(R Z3210 u122 122),(R Z4038 u100 100)⟩⟩,⟨⟨⟨Z161,Z4151,Z161,Z161⟩,(R u57 Z1248 57),Z2488,Z3617⟩,⟨Z487,(R u63 Z1560 63),Z2753,Z3883⟩,⟨(R u71 Z751 71),(R u101 Z1937 101),(R (R u57 Z2929 57) u58 58),(R Z3983 u84 84)⟩,⟨(R Z966 u84 84),Z2238,Z3321,(R Z4057 u43 43)⟩⟩,⟨⟨(R u71 Z327 71),Z1331,(R Z2566 u58 58),Z3689⟩,⟨Z545,(R u37 (R u1 Z1666 1) 37),Z2784,(R Z3910 u96 96)⟩,⟨Z797,Z2023,(R u63 (R u57 Z3106 57) 63),Z4000⟩,⟨(R Z1072 u69 69),Z2299,Z3384,(R Z4075 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4110 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1145 7),Z2365,Z3458⟩,⟨(R u65 Z415 65),(R u28 Z1408 28),(R Z2644 u123 123),Z3778⟩,⟨Z644,(R Z1813 u100 100),(R u63 Z2824 63),Z3946⟩,⟨Z868,(R Z2141 u58 58),Z3186,Z4025⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4135,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1195,Z2415,Z3570⟩,⟨Z472,Z1532,Z2678,Z3866⟩,⟨(R u7 Z713 7),(R u101 Z1892 101),Z2910,Z3963⟩,⟨(R Z914 u84 84),Z2200,(R u63 Z3231 63),(R Z4042 u43 43)⟩⟩,⟨⟨⟨Z247,Z4158,Z247,Z247⟩,(R u121 Z1270 121),(R u57 Z2499 57),Z3644⟩,⟨Z493,(R u63 Z1568 63),Z2760,Z3895⟩,⟨Z768,Z1957,(R u121 Z2942 121),(R (R Z3987 u84 84) u100 100)⟩,⟨(R u28 Z985 28),Z2255,Z3328,(R Z4062 u60 60)⟩⟩,⟨⟨(R u71 Z332 71),(R Z1339 u122 122),Z2580,Z3712⟩,⟨Z576,(R u101 (R u65 Z1692 65) 101),Z2792,Z3920⟩,⟨(R Z809 u96 96),Z2030,(R u63 (R u57 Z3116 57) 63),Z4007⟩,⟨Z1088,(R u101 Z2317 101),Z3390,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4116 u43 43),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1167 71),Z2371,Z3501⟩,⟨Z436,(R Z1469 u30 30),Z2648,Z3789⟩,⟨Z654,Z1829,(R Z2858 u127 127),Z3950⟩,⟨Z880,Z2147,Z3198,Z4029⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4140 u43 43),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1201,(R Z2456 u64 64),Z3585⟩,⟨Z478,Z1544,(R u37 Z2703 37),Z3875⟩,⟨(R u7 Z725 7),(R u101 Z1899 101),(R u57 Z2921 57),(R Z3972 u43 43)⟩,⟨Z924,(R Z2217 u123 123),(R (R u63 Z3235 63) u64 64),Z4046⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4163,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u121 Z1277 121),(R u121 Z2523 121),Z3653⟩,⟨Z523,Z1590,Z2766,(R Z3900 u84 84)⟩,⟨Z772,(R u37 (R u7 Z1973 7) 37),(R u63 (R u57 Z3010 57) 63),(R (R Z3991 u43 43) u84 84)⟩,⟨Z1025,Z2262,Z3335,(R (R Z4067 u96 96) u100 100)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1389 u92 92) u123 123),(R Z2591 u122 122),Z3739⟩,⟨(R Z596 u92 92),Z1712,Z2796,Z3928⟩,⟨(R u1 Z817 1),(R u57 Z2070 57),(R u121 Z3136 121),Z4011⟩,⟨(R Z1102 u30 30),Z2333,Z3424,(R Z4088 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4100,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1123,Z2342,Z3434⟩,⟨(R u71 Z367 71),(R u28 Z1396 28),Z2616,Z3760⟩,⟨Z605,Z1758,Z2804,Z3939⟩,⟨(R u65 Z845 65),(R u121 Z2102 121),(R Z3155 u127 127),Z4018⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4125,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1175 71),Z2379,Z3521⟩,⟨Z453,Z1489,Z2657,Z3828⟩,⟨Z685,Z1842,(R Z2885 u64 64),Z3955⟩,⟨Z899,Z2161,(R Z3206 u122 122),(R Z4035 u96 96)⟩⟩,⟨⟨⟨Z158,(R Z4145 u43 43),Z158,Z158⟩,(R (R Z1233 u84 84) u96 96),Z2471,Z3614⟩,⟨Z483,(R Z1552 u96 96),(R u101 Z2740 101),Z3880⟩,⟨(R u71 Z746 71),(R u37 Z1912 37),(R u57 Z2926 57),(R Z3980 u84 84)⟩,⟨Z958,Z2223,Z3307,(R Z4053 u100 100)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1313 u30 30) u58 58),(R Z2562 u58 58),Z3663⟩,⟨Z538,(R u28 Z1612 28),Z2772,Z3906⟩,⟨Z785,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3101 u92 92) u122 122) u123 123),(R (R Z3996 u60 60) u84 84)⟩,⟨Z1051,(R u37 Z2278 37),Z3372,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4107 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2349,Z3449⟩,⟨(R u1 Z398 1),(R u28 Z1402 28),Z2636,Z3764⟩,⟨(R Z625 u5 5),Z1765,Z2813,Z3943⟩,⟨(R u65 Z854 65),Z2126,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4132 u43 43),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1191,(R u63 Z2392 63),Z3534⟩,⟨Z467,Z1497,Z2666,Z3833⟩,⟨Z704,(R u101 Z1889 101),Z2906,(R Z3960 u84 84)⟩,⟨Z910,(R Z2168 u122 122),(R u63 Z3225 63),Z4039⟩⟩,⟨⟨⟨Z163,Z4153,Z163,Z163⟩,(R u57 Z1253 57),(R u57 Z2490 57),Z3618⟩,⟨Z488,(R u63 Z1562 63),Z2754,Z3884⟩,⟨Z758,(R u101 Z1938 101),(R u121 Z2939 121),(R (R Z3984 u84 84) u96 96)⟩,⟨(R Z968 u84 84),Z2241,Z3322,Z4058⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1336 u92 92) u122 122),(R Z2567 u58 58),Z3707⟩,⟨Z546,(R u37 (R u1 Z1672 1) 37),Z2786,Z3914⟩,⟨Z802,Z2025,(R u57 Z3110 57),Z4001⟩,⟨(R Z1073 u69 69),(R u101 Z2304 101),Z3385,(R (R Z4076 u60 60) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4111 u60 60) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1161 71),Z2366,Z3469⟩,⟨(R u65 Z418 65),(R u28 Z1411 28),(R Z2645 u123 123),Z3780⟩,⟨(R Z647 u69 69),(R Z1814 u100 100),Z2829,Z3947⟩,⟨Z875,(R Z2142 u58 58),Z3187,(R Z4026 u43 43)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4136,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1197,(R Z2432 u127 127),Z3575⟩,⟨Z473,Z1533,Z2684,Z3868⟩,⟨(R u7 Z714 7),(R u101 Z1895 101),Z2911,(R Z3965 u96 96)⟩,⟨(R Z916 u84 84),Z2205,(R (R u63 Z3232 63) u64 64),Z4043⟩⟩,⟨⟨⟨Z261,(R Z4159 u60 60),Z261,Z261⟩,(R u121 Z1271 121),(R u57 Z2503 57),Z3645⟩,⟨Z494,(R u63 Z1569 63),Z2762,Z3896⟩,⟨Z769,Z1958,(R u121 Z2943 121),(R Z3988 u84 84)⟩,⟨Z993,Z2256,Z3331,Z4063⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1340 u92 92) u122 122),Z2583,Z3713⟩,⟨Z579,(R u101 (R u65 Z1698 65) 101),Z2793,Z3922⟩,⟨(R Z810 u96 96),Z2031,(R u63 (R u57 Z3117 57) 63),Z4008⟩,⟨Z1089,(R u101 Z2320 101),Z3401,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4117 u43 43),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1169 71),Z2372,Z3505⟩,⟨Z440,(R Z1470 u30 30),Z2650,Z3820⟩,⟨Z656,Z1831,Z2859,Z3951⟩,⟨Z883,Z2150,Z3199,Z4030⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4141 u43 43),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1202,(R Z2458 u64 64),Z3587⟩,⟨Z479,Z1545,(R u37 Z2710 37),Z3876⟩,⟨(R u71 Z736 71),(R u101 Z1901 101),(R u57 Z2922 57),Z3973⟩,⟨Z926,(R Z2219 u123 123),(R (R u63 Z3236 63) u64 64),(R Z4047 u60 60)⟩⟩,⟨⟨⟨Z287,(R Z4165 u60 60),Z287,Z287⟩,(R u121 Z1279 121),(R u121 Z2525 121),Z3654⟩,⟨Z525,Z1591,Z2767,Z3902⟩,⟨Z774,(R u37 (R u7 Z1974 7) 37),(R u63 (R u57 Z3012 57) 63),(R Z3992 u84 84)⟩,⟨Z1030,Z2265,Z3337,(R Z4068 u96 96)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1390 u92 92) u123 123),(R Z2592 u122 122),Z3756⟩,⟨(R Z597 u92 92),Z1723,Z2797,Z3932⟩,⟨(R u1 Z828 1),(R u57 Z2074 57),(R u121 Z3137 121),Z4012⟩,⟨Z1109,Z2335,Z3427,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4104 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1125,Z2345,Z3439⟩,⟨(R u71 Z368 71),(R u28 Z1397 28),Z2619,Z3761⟩,⟨Z606,(R Z1760 u100 100),Z2806,(R Z3940 u84 84)⟩,⟨(R u65 Z847 65),(R u121 Z2106 121),Z3158,(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4126 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,Z2380,Z3524⟩,⟨Z455,Z1494,Z2659,Z3829⟩,⟨Z694,Z1843,Z2887,Z3956⟩,⟨Z907,(R Z2164 u122 122),(R Z3207 u122 122),Z4036⟩⟩,⟨⟨⟨Z159,Z4147,Z159,Z159⟩,Z1235,Z2477,Z3615⟩,⟨Z485,Z1553,(R u101 Z2746 101),Z3881⟩,⟨(R u71 Z748 71),(R u37 Z1915 37),(R u57 Z2927 57),(R Z3981 u84 84)⟩,⟨Z961,Z2234,(R (R Z3314 u96 96) u127 127),Z4055⟩⟩,⟨⟨(R u71 Z321 71),Z1319,(R Z2563 u58 58),Z3665⟩,⟨Z540,(R u28 Z1623 28),Z2781,Z3908⟩,⟨Z791,Z2011,(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z3997 u84 84)⟩,⟨Z1054,(R u37 Z2291 37),Z3378,(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4108 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1139 7),Z2356,Z3452⟩,⟨(R u1 Z404 1),(R u28 Z1405 28),(R Z2641 u123 123),Z3775⟩,⟨Z628,(R Z1787 u43 43),(R u63 Z2815 63),Z3944⟩,⟨Z859,(R Z2138 u58 58),(R (R Z3183 u30 30) u58 58),Z4023⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4133,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1193,(R Z2404 u43 43),Z3566⟩,⟨Z469,Z1498,Z2674,Z3854⟩,⟨(R u7 Z707 7),(R u101 Z1890 101),Z2908,Z3961⟩,⟨(R Z912 u84 84),(R Z2169 u122 122),(R u63 Z3229 63),Z4040⟩⟩,⟨⟨⟨Z164,Z4154,Z164,Z164⟩,(R u121 Z1265 121),(R u57 Z2493 57),Z3619⟩,⟨Z490,(R u63 Z1563 63),Z2755,Z3885⟩,⟨Z759,(R u101 Z1939 101),(R u121 Z2940 121),(R Z3985 u84 84)⟩,⟨Z971,Z2252,Z3325,Z4059⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1337 u92 92) u122 122),Z2570,Z3708⟩,⟨(R u28 Z560 28),(R u37 (R u1 Z1677 1) 37),Z2788,(R Z3916 u100 100)⟩,⟨(R Z807 u96 96),Z2028,(R u57 Z3111 57),(R Z4002 u96 96)⟩,⟨(R Z1075 u69 69),(R u101 Z2311 101),Z3386,(R Z4077 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4112 u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1163 71),Z2367,Z3481⟩,⟨(R u65 Z422 65),(R (R u28 Z1418 28) u60 60),(R Z2646 u123 123),Z3782⟩,⟨(R Z651 u69 69),Z1819,(R Z2856 u127 127),(R Z3948 u100 100)⟩,⟨Z877,(R Z2143 u58 58),Z3188,Z4027⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4137 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1199,(R Z2434 u127 127),Z3577⟩,⟨Z476,Z1534,(R (R Z2696 u84 84) u100 100),Z3873⟩,⟨(R u7 Z720 7),(R u101 Z1896 101),(R u57 Z2919 57),Z3967⟩,⟨Z917,Z2211,(R (R u63 Z3233 63) u64 64),Z4044⟩⟩,⟨⟨⟨Z264,Z4160,Z264,Z264⟩,(R u121 Z1274 121),(R u121 Z2516 121),Z3651⟩,⟨(R Z519 u43 43),(R u63 Z1571 63),Z2764,Z3898⟩,⟨Z770,(R u37 (R u7 Z1962 7) 37),(R u121 Z2944 121),(R Z3989 u84 84)⟩,⟨Z1023,Z2259,Z3332,(R Z4065 u96 96)⟩⟩,⟨⟨Z334,Z1341,(R Z2588 u122 122),Z3715⟩,⟨(R Z593 u92 92),(R u101 (R u65 Z1703 65) 101),Z2794,(R Z3923 u43 43)⟩,⟨Z811,Z2033,(R u63 (R u57 Z3118 57) 63),(R Z4009 u43 43)⟩,⟨Z1095,Z2329,Z3403,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4119,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1171 71),Z2373,Z3509⟩,⟨Z444,(R Z1472 u30 30),Z2651,Z3823⟩,⟨Z661,Z1833,(R Z2880 u64 64),(R Z3952 u43 43)⟩,⟨Z885,Z2152,Z3200,(R Z4031 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4142 u43 43),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1212,(R Z2460 u64 64),Z3589⟩,⟨Z480,Z1546,(R u37 Z2716 37),Z3877⟩,⟨(R u71 Z739 71),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z3975⟩,⟨Z938,(R Z2220 u123 123),Z3301,Z4048⟩⟩,⟨⟨Z290,(R u121 Z1280 121),(R u121 Z2529 121),Z3656⟩,⟨Z526,(R (R Z1603 u96 96) u127 127),Z2768,Z3903⟩,⟨Z777,(R u101 (R u71 Z1988 71) 101),Z3095,(R Z3993 u84 84)⟩,⟨Z1032,Z2268,Z3339,(R Z4069 u96 96)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z1391 u92 92) u123 123),(R Z2593 u122 122),Z3757⟩,⟨(R Z598 u92 92),Z1726,Z2798,(R Z3933 u60 60)⟩,⟨Z833,(R u121 Z2093 121),(R u121 Z3138 121),Z4013⟩,⟨Z1111,Z2339,Z3430,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4105 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1126,Z2346,Z3443⟩,⟨(R u71 Z370 71),(R u28 Z1399 28),Z2623,Z3762⟩,⟨Z609,(R Z1761 u100 100),(R u63 Z2808 63),Z3941⟩,⟨(R u65 Z849 65),Z2112,(R (R Z3179 u58 58) u64 64),Z4020⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4127 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1183,Z2382,Z3530⟩,⟨Z456,Z1495,Z2660,Z3830⟩,⟨Z702,Z1844,Z2894,(R Z3957 u60 60)⟩,⟨Z908,(R Z2166 u122 122),(R Z3209 u122 122),Z4037⟩⟩,⟨⟨⟨Z160,(R Z4150 u60 60),Z160,Z160⟩,(R u57 Z1242 57),Z2483,Z3616⟩,⟨Z486,(R u63 Z1557 63),Z2748,Z3882⟩,⟨(R u71 Z749 71),(R u101 Z1936 101),(R u57 Z2928 57),(R Z3982 u84 84)⟩,⟨(R Z964 u84 84),Z2236,Z3319,Z4056⟩⟩,⟨⟨(R u71 Z322 71),Z1322,(R Z2565 u58 58),Z3670⟩,⟨Z541,(R (R Z1630 u30 30) u64 64),Z2783,(R Z3909 u96 96)⟩,⟨Z795,Z2022,Z3105,Z3999⟩,⟨Z1058,(R u37 Z2294 37),Z3382,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4109 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1143 7),Z2361,Z3456⟩,⟨Z410,(R u28 Z1406 28),(R Z2642 u123 123),Z3776⟩,⟨Z635,(R Z1791 u43 43),(R u63 Z2817 63),(R Z3945 u96 96)⟩,⟨Z864,(R Z2140 u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4024⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4134,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1194,Z2409,Z3568⟩,⟨Z470,Z1531,Z2675,Z3861⟩,⟨(R u7 Z710 7),(R u101 Z1891 101),Z2909,Z3962⟩,⟨(R Z913 u84 84),Z2198,(R u63 Z3230 63),Z4041⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4155 u60 60),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u121 Z1268 121),(R u57 Z2497 57),Z3620⟩,⟨Z491,(R u63 Z1566 63),Z2758,Z3886⟩,⟨Z761,(R u101 Z1941 101),(R u121 Z2941 121),(R Z3986 u84 84)⟩,⟨(R u28 Z981 28),Z2253,Z3327,Z4061⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1338 u92 92) u122 122),Z2579,Z3710⟩,⟨Z568,(R u37 (R u1 Z1678 1) 37),Z2790,Z3918⟩,⟨(R Z808 u96 96),Z2029,(R u57 Z3112 57),Z4004⟩,⟨Z1076,(R u101 Z2316 101),Z3388,(R Z4080 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4115,Z35,Z35⟩,(R u71 Z1165 71),Z2368,Z3495⟩,⟨(R u65 Z424 65),Z1447,Z2647,Z3784⟩,⟨Z652,Z1823,(R Z2857 u127 127),Z3949⟩,⟨Z879,Z2145,Z3193,Z4028⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4138,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1200,Z2435,Z3583⟩,⟨Z477,Z1543,(R (R Z2699 u84 84) u100 100),Z3874⟩,⟨(R u7 Z723 7),(R u101 Z1898 101),(R u57 Z2920 57),Z3970⟩,⟨Z921,Z2214,(R (R u63 Z3234 63) u64 64),Z4045⟩⟩,⟨⟨⟨Z267,(R Z4162 u60 60),Z267,Z267⟩,(R u121 Z1276 121),(R u121 Z2519 121),Z3652⟩,⟨Z522,(R u63 Z1572 63),Z2765,(R Z3899 u84 84)⟩,⟨Z771,(R u37 (R u7 Z1971 7) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3990 u84 84)⟩,⟨Z1024,Z2261,Z3333,(R Z4066 u96 96)⟩⟩,⟨⟨(R u7 Z338 7),Z1367,(R Z2589 u122 122),Z3733⟩,⟨(R Z595 u92 92),(R u101 (R u65 Z1704 65) 101),Z2795,(R Z3924 u43 43)⟩,⟨(R u1 Z814 1),Z2064,(R u57 Z3123 57),Z4010⟩,⟨(R Z1098 u30 30),Z2330,Z3417,(R Z4087 u43 43)⟩⟩⟩,⟨⟨⟨⟨Z61,Z4121,Z61,Z61⟩,(R u71 Z1172 71),Z2374,Z3515⟩,⟨Z446,Z1475,Z2653,Z3826⟩,⟨(R Z675 u30 30),Z1836,(R Z2881 u64 64),Z3953⟩,⟨Z895,Z2156,Z3204,Z4032⟩⟩,⟨⟨⟨Z141,(R Z4143 u43 43),Z141,Z141⟩,Z1224,(R Z2461 u64 64),Z3596⟩,⟨Z481,(R Z1548 u96 96),(R u101 Z2729 101),Z3878⟩,⟨(R u71 Z742 71),Z1905,(R u57 Z2924 57),Z3976⟩,⟨Z943,(R Z2221 u123 123),Z3302,(R Z4050 u96 96)⟩⟩,⟨⟨Z293,Z1288,(R u121 Z2532 121),Z3658⟩,⟨Z529,(R (R Z1604 u96 96) u127 127),Z2770,Z3904⟩,⟨Z778,(R u101 (R u71 Z1997 71) 101),(R (R Z3099 u122 122) u123 123),(R Z3994 u84 84)⟩,⟨(R Z1046 u5 5),(R Z2270 u100 100),Z3351,(R Z4070 u96 96)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1392 u92 92) u123 123),Z2594,Z3758⟩,⟨Z599,Z1755,Z2799,(R Z3934 u60 60)⟩,⟨(R u65 Z840 65),(R u121 Z2096 121),(R u121 Z3149 121),(R Z4014 u60 60)⟩,⟨Z1115,Z2340,Z3432,(R Z4097 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2080779 ok2080779)
