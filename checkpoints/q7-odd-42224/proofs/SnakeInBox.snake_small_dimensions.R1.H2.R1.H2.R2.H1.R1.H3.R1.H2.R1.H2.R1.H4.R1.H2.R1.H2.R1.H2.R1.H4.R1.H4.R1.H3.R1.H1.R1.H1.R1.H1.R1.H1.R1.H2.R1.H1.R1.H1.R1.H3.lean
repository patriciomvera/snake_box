import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 100617059377319) (lf 14967070931) (lf 3277151)) (node (lf 1204243) (lf 62125695672361) (lf 1062977070777794724) (lf 1204243)) (node (lf 10330573015638421438472) (lf 104465551409306) (lf 62129454063665) (lf 10330573015638421438472)) (node (lf 123708011454623) (lf 6241755205) (lf 3227927) (lf 123708011454623))) (node (node (lf 7231862348606289805445) (lf 8560081976655523119240) (lf 123709890928797) (lf 3408231)) (node (lf 46731190542357) (lf 106114751766697) (lf 62129454243881) (lf 46731190542357)) (node (lf 10477894764999764770828) (lf 1581121) (lf 1859795) (lf 10477894764999764770828)) (node (lf 11476983971) (lf 15101206733) (lf 3424553) (lf 11476983971))) (node (node (lf 15944059559941) (lf 11068532859376786292772) (lf 1843297) (lf 3416479)) (node (lf 117108525703317) (lf 12282388643) (lf 1941613) (lf 117108525703317)) (node (lf 6375596055) (lf 55531042021381) (lf 17248952545) (lf 6375596055)) (node (lf 55528894341157) (lf 1531274456747122708) (lf 3424567) (lf 55528894341157))) (node (node (lf 1433745) (lf 11879702695) (lf 15369789603) (lf 1835104)) (node (lf 1252017190694215698) (lf 1499191) (lf 15906676909) (lf 1252017190694215698)) (node (lf 53328528793625) (lf 15638143175) (lf 3383707) (lf 53328528793625)) (node (lf 125906229502117) (lf 1108007568218308758) (lf 3162443) (lf 125906229502117)))) (node (node (node (lf 10872832132) (lf 127005875298467) (lf 1810525) (lf 3408225)) (node (lf 12013707411) (lf 35737416572945) (lf 1612345848116068390) (lf 12013707411)) (node (lf 972865490711134344) (lf 4362592303) (lf 13577312605488242360368) (lf 972865490711134344)) (node (lf 106113677893777) (lf 15906513101) (lf 3424537) (lf 106113677893777))) (node (node (lf 1188963496839159812) (lf 1400875) (lf 14832804045) (lf 3195245)) (node (lf 29139004465157) (lf 132504104607917) (lf 16175145191) (lf 29139004465157)) (node (lf 10478164980977407000588) (lf 1441187619047604256) (lf 2023655) (lf 10478164980977407000588)) (node (lf 8338730055520019054755) (lf 15101206673) (lf 3391789) (lf 8338730055520019054755))) (node (node (lf 9887797112474236461060) (lf 130304007577771) (lf 12986944728738600517664) (lf 3441023)) (node (lf 99516339626117) (lf 1482805) (lf 1639371844329504812) (lf 99516339626117)) (node (lf 12819112095) (lf 13758931077) (lf 141303352131776) (lf 12819112095)) (node (lf 99517145063587) (lf 990910679573217476) (lf 3375425) (lf 99517145063587))) (node (node (lf 1140957193) (lf 12819226795) (lf 1053968771944571042) (lf 1140957193)) (node (lf 10268893331) (lf 105015642742935) (lf 1957999) (lf 10268893331)) (node (lf 53328528777241) (lf 1044953874094915720) (lf 3178765) (lf 53328528777241)) (node (lf 1368103) (lf 1777877) (lf 3178833) (lf 1368103)))) (node (node (node (lf 10000343173) (lf 1035927981531652258) (lf 51132995575837) (lf 3539297)) (node (lf 1220629) (lf 91880723694654925561987088) (lf 9076870068535266394278) (lf 1220629)) (node (lf 10671595675) (lf 12953575607) (lf 132507192107185) (lf 10671595675)) (node (lf 123708011454617) (lf 14832738445) (lf 3391773) (lf 123708011454617))) (node (node (lf 92919001325701) (lf 11611234467) (lf 8265136760400524181660) (lf 3441009)) (node (lf 86321931657363) (lf 132503030800529) (lf 15638241449) (lf 86321931657363)) (node (lf 990879889489084564) (lf 106115624206496) (lf 17181802716) (lf 990879889489084564)) (node (lf 29140078338083) (lf 14295916691) (lf 3375413) (lf 29140078338083))) (node (node (lf 95118293049477) (lf 792728653582860428) (lf 141302345490653) (lf 123155772080156)) (node (lf 6641530511650192507012) (lf 169328347742228) (lf 15906726117) (lf 6641530511650192507012)) (node (lf 14966579355) (lf 117111747289221) (lf 3252619) (lf 14966579355)) (node (lf 125906229436579) (lf 14967054487) (lf 3506497) (lf 125906229436579))) (node (node (lf 3288604689) (lf 16040583343) (lf 1603338648727093284) (lf 3288604689)) (node (lf 100615985488019) (lf 1107986125593821334) (lf 132507192090855) (lf 100615985488019)) (node (lf 35736342700049) (lf 1925325) (lf 3244303) (lf 35736342700049)) (node (lf 56628003282983) (lf 1777817) (lf 3391829) (lf 56628003282983)))) (node (node (node (lf 11074117765) (lf 10920940888539839889416) (lf 14832853205) (lf 3457381)) (node (lf 46731190509587) (lf 132503030849709) (lf 9076870067985174806694) (lf 46731190509587)) (node (lf 14698143899) (lf 106115691372703) (lf 9445818463007429755056) (lf 14698143899)) (node (lf 2617548835) (lf 62127843418129) (lf 3522847) (lf 2617548835))) (node (node (lf 10268844169) (lf 15771984035) (lf 15101321435) (lf 3252619)) (node (lf 117108525670547) (lf 1482931) (lf 15906726059) (lf 117108525670547)) (node (lf 2214846487) (lf 1153027620231053472) (lf 17181802716) (lf 2214846487)) (node (lf 55528357437477) (lf 1744981) (lf 3506485) (lf 55528357437477))) (node (node (lf 918828891648401540) (lf 1062946280693858444) (lf 8302034753247350751392) (lf 1474612)) (node (lf 1237015) (lf 12148162708) (lf 16175177933) (lf 1237015)) (node (lf 1318945) (lf 1630279) (lf 3449251) (lf 1318945)) (node (lf 99517145063557) (lf 999917878626533526) (lf 3162439) (lf 99517145063557))) (node (node (lf 10805715081) (lf 62125695688745) (lf 1062977070778040516) (lf 10805715081)) (node (lf 1253401) (lf 12752142506) (lf 1974385) (lf 1253401)) (node (lf 106113677910173) (lf 5436448837) (lf 3490065) (lf 106113677910173)) (node (lf 10847144907794660253730) (lf 15101272217) (lf 3539285) (lf 10847144907794660253730))))) (node (node (node (node (lf 1204357) (lf 127005338443943) (lf 14967070875) (lf 3318163)) (node (lf 1234000593027235859) (lf 35737416605713) (lf 1892455) (lf 1234000593027235859)) (node (lf 7969714099905612644488) (lf 1564735) (lf 13577312605488510992464) (lf 7969714099905612644488)) (node (lf 88521223381137) (lf 7315497029) (lf 3277079) (lf 88521223381137))) (node (node (lf 1122313) (lf 1044928033423917192) (lf 15101305037) (lf 3424615)) (node (lf 29138736029701) (lf 97318390276241) (lf 62129454227497) (lf 29138736029701)) (node (lf 85837127537679366701088780) (lf 1441187619047604256) (lf 1859763) (lf 85837127537679366701088780)) (node (lf 12013854883) (lf 16174948557) (lf 3457321) (lf 12013854883))) (node (node (lf 24740957921293) (lf 90673421184014633310388236) (lf 53332690018385) (lf 3359103)) (node (lf 99516071190661) (lf 12282388627) (lf 62129722662989) (lf 99516071190661)) (node (lf 6375858207) (lf 1459221259950268420) (lf 17248952513) (lf 6375858207)) (node (lf 55528357404677) (lf 1531272257522401300) (lf 3473719) (lf 55528357404677))) (node (node (lf 1433759) (lf 12819243183) (lf 15772475619) (lf 1867876)) (node (lf 1252030385236402194) (lf 170428463505446) (lf 130307497500845) (lf 1252030385236402194)) (node (lf 53330676293663) (lf 1044953874766020804) (lf 3178761) (lf 53330676293663)) (node (lf 125905692565637) (lf 1777753) (lf 3195211) (lf 125905692565637)))) (node (node (node (lf 1409359877) (lf 127005875364007) (lf 53332555767885) (lf 3440993)) (node (lf 14161191059) (lf 62126769446953) (lf 128108608643271) (lf 14161191059)) (node (lf 972865490711117960) (lf 4362592287) (lf 13577312604388730732592) (lf 972865490711117960)) (node (lf 123705863938193) (lf 14832738501) (lf 3490073) (lf 123705863938193))) (node (node (lf 1188972292932182020) (lf 25841543503907) (lf 121510330736797) (lf 3285391)) (node (lf 46731190509573) (lf 132503030833297) (lf 15638257833) (lf 46731190509573)) (node (lf 10478164982626875768844) (lf 1441187619047604256) (lf 16577781943) (lf 10478164982626875768844)) (node (lf 1351717) (lf 16174948497) (lf 3440941) (lf 1351717))) (node (node (lf 9887797121270329483268) (lf 130303739125925) (lf 12986944728738600452128) (lf 3473791)) (node (lf 117108525670533) (lf 169328347742228) (lf 132507057873125) (lf 117108525670533)) (node (lf 14966595743) (lf 15369674949) (lf 3187075) (lf 14966595743)) (node (lf 125905424130211) (lf 990910679573217428) (lf 3408193) (lf 125905424130211))) (node (node (lf 5435957261) (lf 16040452267) (lf 1876069) (lf 5435957261)) (node (lf 100615985504407) (lf 855784546461073558) (lf 7584211047) (lf 100615985504407)) (node (lf 35736342732817) (lf 1044953874766020744) (lf 3326221) (lf 35736342732817)) (node (lf 30239321546787) (lf 14564368537) (lf 3211601) (lf 30239321546787)))) (node (node (node (lf 11074084997) (lf 1384489) (lf 123709890978005) (lf 3375461)) (node (lf 29138736029715) (lf 91882494649641645491191824) (lf 8781695141208057757862) (lf 29138736029715)) (node (lf 10537361555) (lf 12953575599) (lf 141303419347177) (lf 10537361555)) (node (lf 123708011454609) (lf 15906480269) (lf 3490077) (lf 123708011454609))) (node (node (lf 10268778629) (lf 15772000427) (lf 1826911) (lf 3457393)) (node (lf 99516071190675) (lf 132504104607889) (lf 16175145129) (lf 99516071190675)) (node (lf 990879889489084556) (lf 140750441922736) (lf 2097388) (lf 990879889489084556)) (node (lf 55528894275619) (lf 1794259) (lf 3391797) (lf 55528894275619))) (node (node (lf 112710479093893) (lf 1062946280693907620) (lf 141302345490593) (lf 1277980)) (node (lf 7822122132367603810436) (lf 169328347742228) (lf 15906726061) (lf 7822122132367603810436)) (node (lf 12819095703) (lf 125907840311429) (lf 3260675) (lf 12819095703)) (node (lf 99517413531813) (lf 14564253847) (lf 3522881) (lf 99517413531813))) (node (node (lf 5436219409) (lf 1450033) (lf 1603340847750348836) (lf 5436219409)) (node (lf 12282159251) (lf 1107989974220062870) (lf 132507192058031) (lf 12282159251)) (node (lf 53328528744465) (lf 1925339) (lf 3260687) (lf 53328528744465)) (node (lf 56628540153895) (lf 15101272277) (lf 3424597) (lf 56628540153895)))) (node (node (node (lf 11074183301) (lf 10920940892388331913224) (lf 14832853149) (lf 3506533)) (node (lf 46732801122323) (lf 106114751783081) (lf 1908841) (lf 46732801122323)) (node (lf 14698111123) (lf 12819292335) (lf 2023651) (lf 14698111123)) (node (lf 11208532131) (lf 62128917192721) (lf 3227943) (lf 11208532131))) (node (node (lf 11342585993) (lf 1053937981860438178) (lf 123710025195679) (lf 3449251)) (node (lf 117110136283283) (lf 12148170915) (lf 16040943787) (lf 117110136283283)) (node (lf 4228128799) (lf 140750441808032) (lf 909407) (lf 4228128799)) (node (lf 55528894308389) (lf 51133264076821) (lf 3522869) (lf 55528894308389))) (node (node (lf 253969) (lf 3288719399) (lf 9445746396616225063072) (lf 1490998)) (node (lf 30238247673875) (lf 99517749035156) (lf 16175177901) (lf 30238247673875)) (node (lf 18144022470681) (lf 2670663) (lf 3482023) (lf 18144022470681)) (node (lf 125906229469349) (lf 1108007568621060246) (lf 3211591) (lf 125906229469349))) (node (node (lf 11879587985) (lf 62126769446959) (lf 1062977070778040484) (lf 11879587985)) (node (lf 48929945346057) (lf 12752142490) (lf 62129856946225) (lf 48929945346057)) (node (lf 123705863954589) (lf 6241787981) (lf 3424531) (lf 123705863954589)) (node (lf 96218610196643) (lf 14967087323) (lf 3211609) (lf 96218610196643))))) (node (node (node (node (lf 1335429) (lf 127005875314855) (lf 14698569883) (lf 3342687)) (node (lf 10134659219) (lf 62126769446957) (lf 1612349146718330950) (lf 10134659219)) (node (lf 972865490711134356) (lf 35738356211743) (lf 13577312605488510992432) (lf 972865490711134356)) (node (lf 106113677893785) (lf 14027432133) (lf 3375385) (lf 106113677893785))) (node (node (lf 22541666164741) (lf 1044931881915957384) (lf 123709890863261) (lf 3457383)) (node (lf 46730922074117) (lf 132503030833321) (lf 15638257893) (lf 46730922074117)) (node (lf 10478164982626875818004) (lf 175926223028272) (lf 1728691) (lf 10478164982626875818004)) (node (lf 15235080355) (lf 14027432081) (lf 3522857) (lf 15235080355))) (node (node (lf 24740957888517) (lf 11068532859376786292748) (lf 53332689952801) (lf 3383707)) (node (lf 117108257235077) (lf 1466531) (lf 62129722662957) (lf 117108257235077)) (node (lf 86441664369572614550798358) (lf 14295867589) (lf 17248821441) (lf 86441664369572614550798358)) (node (lf 55528894275589) (lf 1531274456545656852) (lf 3522871) (lf 55528894275589))) (node (node (lf 11678236816) (lf 16040468655) (lf 15504007331) (lf 1884262)) (node (lf 87421443301523) (lf 170428463505430) (lf 15906480301) (lf 87421443301523)) (node (lf 18143888220177) (lf 972891882010476680) (lf 3211529) (lf 18143888220177)) (node (lf 125906229436549) (lf 53332287332377) (lf 3244363) (lf 125906229436549)))) (node (node (node (lf 4630585349) (lf 819750800968704162) (lf 53332555767837) (lf 3490145)) (node (lf 10403111059) (lf 62125695639569) (lf 127008828350631) (lf 10403111059)) (node (lf 1269787) (lf 4228309039) (lf 141303419363565) (lf 1269787)) (node (lf 106113677861009) (lf 15906480325) (lf 3522841) (lf 106113677861009))) (node (node (lf 92918464454789) (lf 163830319898658) (lf 14832803997) (lf 3375473)) (node (lf 46732801187861) (lf 106114751733905) (lf 16175145189) (lf 46732801187861)) (node (lf 121506572230805) (lf 175926222913568) (lf 2023607) (lf 121506572230805)) (node (lf 24741763391523) (lf 1745107) (lf 3178801) (lf 24741763391523))) (node (node (lf 95117487743109) (lf 130303739125901) (lf 12986944728738332016672) (lf 3539327)) (node (lf 117110136348821) (lf 20669964324) (lf 16175177963) (lf 117110136348821)) (node (lf 10671579287) (lf 14295801989) (lf 3195139) (lf 10671579287)) (node (lf 99517413499043) (lf 972894631594852500) (lf 3440961) (lf 99517413499043))) (node (node (lf 3288473609) (lf 12819226791) (lf 1603340847951945796) (lf 3288473609)) (node (lf 10671562903) (lf 1107989974220161190) (lf 62129856897071) (lf 10671562903)) (node (lf 53328528777233) (lf 1044953874766004360) (lf 3162383) (lf 53328528777233)) (node (lf 56627600613411) (lf 1843417) (lf 3342673) (lf 56627600613411)))) (node (node (node (lf 13221568645) (lf 10920688686960707141640) (lf 15101305051) (lf 3391845)) (node (lf 46730922074131) (lf 97318524526761) (lf 9076843046387410583718) (lf 46730922074131)) (node (lf 14698127515) (lf 12953575583) (lf 9445818464107210014928) (lf 14698127515)) (node (lf 8264866511433774596240) (lf 1712209) (lf 3522845) (lf 8264866511433774596240))) (node (node (lf 11342520453) (lf 11745452195) (lf 6510338079) (lf 3482023)) (node (lf 117108257235091) (lf 8855301943827497287824) (lf 16040960235) (lf 117108257235091)) (node (lf 990878240020267148) (lf 140750441922720) (lf 2097372) (lf 990878240020267148)) (node (lf 29140078370853) (lf 1728659) (lf 3424565) (lf 29140078370853))) (node (node (lf 112711552966797) (lf 1062946280693907596) (lf 141302345474265) (lf 1376296)) (node (lf 7822230218758660702340) (lf 169328347742228) (lf 16175177957) (lf 7822230218758660702340)) (node (lf 14966579351) (lf 125908377182341) (lf 3326211) (lf 14966579351)) (node (lf 95119098552453) (lf 14966907031) (lf 3547567) (lf 95119098552453))) (node (node (lf 82209907429036952849055752) (lf 35737416622125) (lf 13134568226422339960868) (lf 82209907429036952849055752)) (node (lf 12282224791) (lf 9076653868811560468630) (lf 131957436268718) (lf 12282224791)) (node (lf 53330676293657) (lf 15705260236) (lf 3293455) (lf 53330676293657)) (node (lf 56628540137507) (lf 123709622493337) (lf 3473749) (lf 56628540137507)))) (node (node (node (lf 13221666949) (lf 97318121824421) (lf 123709890928845) (lf 3539301)) (node (lf 15944596496389) (lf 132503030849705) (lf 62129454243941) (lf 15944596496389)) (node (lf 981871590655615122) (lf 12819292319) (lf 2023635) (lf 981871590655615122)) (node (lf 11476967587) (lf 1513262256791060496) (lf 3375401) (lf 11476967587))) (node (node (lf 11342651529) (lf 1417261) (lf 14967070879) (lf 3187075)) (node (lf 86321931657349) (lf 12148170899) (lf 15772442795) (lf 86321931657349)) (node (lf 2080595991) (lf 1613893) (lf 7449862207) (lf 2080595991)) (node (lf 55528088969221) (lf 51132995510293) (lf 3359031) (lf 55528088969221))) (node (node (lf 148437157003280) (lf 4228259887) (lf 15504023779) (lf 1572928)) (node (lf 30238650343447) (lf 99517749035156) (lf 132507057627309) (lf 30238650343447)) (node (lf 35736342749213) (lf 1892551) (lf 3514795) (lf 35736342749213)) (node (lf 125905424130181) (lf 1108004269683425430) (lf 3227975) (lf 125905424130181))) (node (node (lf 14027071633) (lf 35737416605737) (lf 1044961022799544484) (lf 14027071633)) (node (lf 10330573015638421454868) (lf 12752076954) (lf 62129856913489) (lf 10330573015638421454868)) (node (lf 106113677910169) (lf 7315529805) (lf 3162391) (lf 106113677910169)) (node (lf 100616656707747) (lf 14832853203) (lf 3211615) (lf 100616656707747))))) (node (node (node (node (lf 1335443) (lf 100617059360931) (lf 999920078253867162) (lf 3375457)) (node (lf 10403094675) (lf 62125695672337) (lf 1612349146718330918) (lf 10403094675)) (node (lf 972861642219094152) (lf 4362592311) (lf 13577312605488510795824) (lf 972861642219094152)) (node (lf 123705863938201) (lf 14832771277) (lf 3408153) (lf 123705863938201))) (node (node (lf 22541666230281) (lf 1044931881915941000) (lf 15101304989) (lf 3539303)) (node (lf 46732801155093) (lf 106114751766673) (lf 128108608659625) (lf 46732801155093)) (node (lf 10478164982626875817996) (lf 175926223028256) (lf 135255098540210) (lf 10478164982626875817996)) (node (lf 15235113123) (lf 16175079633) (lf 3309867) (lf 15235113123))) (node (node (lf 42334217805837) (lf 11068532859376786243596) (lf 53332555800609) (lf 3408255)) (node (lf 117110136316053) (lf 1466515) (lf 62129722466349) (lf 117110136316053)) (node (lf 10805829787) (lf 15369609413) (lf 141303419248833) (lf 10805829787)) (node (lf 95119098552483) (lf 12544200349672429617172) (lf 3350935) (lf 95119098552483))) (node (node (lf 1187857) (lf 11745452199) (lf 15772442787) (lf 1966192)) (node (lf 100615582834835) (lf 170427993604118) (lf 8855504637150434525356) (lf 100615582834835)) (node (lf 35736342732825) (lf 1044949476048404616) (lf 3227913) (lf 35736342732825)) (node (lf 8412490009117514285188) (lf 189121973354520) (lf 3342667) (lf 8412490009117514285188)))) (node (node (node (lf 2483200005) (lf 1035923583082487970) (lf 53332555702301) (lf 3514795)) (node (lf 7748434236364146507923) (lf 62126769446929) (lf 9076870068535266394310) (lf 7748434236364146507923)) (node (lf 155033153003538) (lf 4228309023) (lf 132507192107217) (lf 155033153003538)) (node (lf 123705863905425) (lf 15906611405) (lf 3277083) (lf 123705863905425))) (node (node (lf 9731907717) (lf 11745468587) (lf 14832738461) (lf 3408241)) (node (lf 46732801122309) (lf 132504104607913) (lf 132506789388457) (lf 46732801122309)) (node (lf 720662262378037388) (lf 141300197744801) (lf 17248919773) (lf 720662262378037388)) (node (lf 55528088969251) (lf 14698586323) (lf 3211569) (lf 55528088969251))) (node (node (lf 95118293082253) (lf 130303739076749) (lf 12986944727638820388896) (lf 1245208)) (node (lf 117110136283269) (lf 20669964308) (lf 132507057873069) (lf 117110136283269)) (node (lf 12819095707) (lf 15369543813) (lf 3227907) (lf 12819095707)) (node (lf 125905692565667) (lf 990910679573102740) (lf 3473729) (lf 125905692565667))) (node (node (lf 5435957257) (lf 16040452263) (lf 1603340847951945764) (lf 5435957257)) (node (lf 12282175639) (lf 1107989974220161174) (lf 7584210991) (lf 12282175639)) (node (lf 53330676293661) (lf 2703436) (lf 3211535) (lf 53330676293661)) (node (lf 30239724216359) (lf 15101272217) (lf 3375445) (lf 30239724216359)))) (node (node (node (lf 10000375941) (lf 10920940892388331929636) (lf 123709890977949) (lf 3424613)) (node (lf 29139004465171) (lf 106114751783085) (lf 9076870068535266164902) (lf 29139004465171)) (node (lf 10671579283) (lf 106115691372719) (lf 9445818464107210014896) (lf 10671579283)) (node (lf 1335331) (lf 62128917192781) (lf 3359007) (lf 1335331))) (node (node (lf 92919001391241) (lf 15772016811) (lf 192420978090014) (lf 3539313)) (node (lf 99516339626131) (lf 12282405043) (lf 15906726115) (lf 99516339626131)) (node (lf 990879889489035404) (lf 1153027620231053472) (lf 1933532) (lf 990879889489035404)) (node (lf 24741763391493) (lf 14698569875) (lf 3473717) (lf 24741763391493))) (node (node (lf 918820095555379332) (lf 1062944631225090188) (lf 9445746397716005191888) (lf 1409068)) (node (lf 7822230220957683957892) (lf 12148162724) (lf 132507057823917) (lf 7822230220957683957892)) (node (lf 14966841503) (lf 1026937276964839556) (lf 3350935) (lf 14966841503)) (node (lf 125905692598437) (lf 1108007568621060294) (lf 3178821) (lf 125905692598437))) (node (node (lf 10805715085) (lf 62125695688749) (lf 125909316706469) (lf 10805715085)) (node (lf 819742003801809042) (lf 12819194011) (lf 131957436235950) (lf 819742003801809042)) (node (lf 88521357631641) (lf 1679437) (lf 3326223) (lf 88521357631641)) (node (lf 56628540203047) (lf 14564368537) (lf 3490133) (lf 56628540203047)))) (node (node (node (lf 13221798021) (lf 792726454291169416) (lf 15101305045) (lf 3359079)) (node (lf 29139004497941) (lf 132504104607919) (lf 57731273498665) (lf 29139004497941)) (node (lf 1286173) (lf 864796144030826654) (lf 2023603) (lf 1286173)) (node (lf 15235063971) (lf 1513271052884082704) (lf 3408169) (lf 15235063971))) (node (node (lf 1155085) (lf 11068262641749675245580) (lf 123160269373598) (lf 3219847)) (node (lf 99516339658901) (lf 1499315) (lf 1071986469458690218) (lf 99516339658901)) (node (lf 4228112407) (lf 55531042086981) (lf 210014103650366) (lf 4228112407)) (node (lf 29140078338053) (lf 1531274456747122756) (lf 3408183) (lf 29140078338053))) (node (node (lf 1302673) (lf 7449485359) (lf 15772459235) (lf 1736788)) (node (lf 30238650327059) (lf 12148048020) (lf 15906676941) (lf 30238650327059)) (node (lf 53328528793629) (lf 15637995717) (lf 3547567) (lf 53328528793629)) (node (lf 99517413499013) (lf 1108007568620961942) (lf 3342663) (lf 99517413499013))) (node (node (lf 7674638256168252833928) (lf 26941055115281) (lf 1062975421309026468) (lf 7674638256168252833928)) (node (lf 10330573015638421454856) (lf 11946770586) (lf 62129856913457) (lf 10330573015638421454856)) (node (lf 123705863954585) (lf 5436448781) (lf 3211543) (lf 123705863954585)) (node (lf 127004935774371) (lf 14832853147) (lf 3244383) (lf 127004935774371))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x223bfc5cb0efb19c4346475d857a02dc16c4645872e1a8a31fc27d064918f636c86648c7713941ba463983de07ac39e46358502142a319c04f04a118ae15f8231038e07f40d4851b05e20bb4075831b00ca00dc151821e8c4b0c443148331052e16b407586248c530a841984625857e0bac177852b05f208c4107460f823610e4203460388be149a2ecc5d905f510ee1d78119082610ea2f1c297054e178a072c2c70762039408b808e8bc71b3c032811105f9177616282fe8927124c28d84968bb3046c00445c784aa133c1ba45558b8e15522b5c5c70ad50176301805c800318ac000459b8c72166a2c0c6390b01175631c85dc8b4b18fc2f142638c7e098a2ccc63f0c5115b631e856c8b2f18f42ec41458baa05122bdc5d50b49020e31d808280eb183c03a45798c6a18ca2bac6350c4915c63228570828b16640a245718b2e0512041c57b010501d62bc807480bb15d402e456d8ada01722a9c57100b900062a980008aab15540004707857e1c1a019c3f70065095e26982568b270afc2c946df85761b7a345c2670d1509ae135875c8e4304b4390477b8a521de61ae848e8e1f160c2b9c57300b91a86000870f0afd153628d847e86df0dbc35085fc84c71534000402d805a087a03dc07b04c50aae07982ee85330aac14c80648eef08c417c47758a5a03d41774773857e08cc17c47718346149a3b7c11d05f50f7e274849887b30f6428e83de8edb14a41ae83de8ae718ac2b9476b87fe0bea2d1c2d10b46085a3b4c0e907b51d9e10082ec8ecb12d41ba476387fa0fec1eb438787160e1c1b1476186320c5c03246c3855a1b0a3afc0ef02111d7625d823a8eb708c40d44759822604c23abc04f030604da3aac03d0449159e31c85668ea7119429347238a6a14cc1fe87228ea30f741ef874f876610fa3a6c01305bd1d2e167869507811d261c880568bcf179c1b7474785720b723a2c1bb0946086a3a1c4c10a6d1d061d683e907951cfe21083f3079d1b2617882ef04da1b2239ec0dd01b61542362c1bb05a1168e36285a28b5b0a9c14b806485230a442d6805c8b1b05a422745898c7616222afc55f0b1915be2b7805c8b6716cc08045c18b9a1704395455b8ab6168a2d0c63b0b411cee0f082dc8e7303cc17845e58bca0dba39bc3e502ea03f239ac0ef05dd1cce25985188e6307f417641b7836e086a2c5c60f0b1519de22f86770a611cbe1a7847c8cff19fc2c442578466095a348c17f0d211cb622e852906ba129424a472b83e60b8a394c49f03e6085a393c0a705a91c9615f831105f51c8e1c784b906e91c8604383ff02391c7e2f4839c8297052c38ec07b00c91c6e21c83b307ad1c6607580648e2f0c1c1924715875e0f2214ec29d00c9132e265847988be11e2389c0c5079900ce019834d06d11786159829f00c9099603d826500c9152e2a585e106dd1c46077835d07b91c3e31f854c8e1b12d427a827104d60be2385c5210929100e0a88403087d19ee33d82cc8e1319640dd86628be718ec2f946f785421bda383c59300ca1c16088831d05f5164e11785928b5716ac121470384da0892380c34b08f11bfe27585028dfb14b417746fb86ba0f822f1c5e306dd164e18d82f88abb15742c946f9856e0b6237bc1c7043d1bd611882fe8de70304378c42d075a0f2a367c3130d9d1b9e0a382fb05fe052437346ef8a420f2a376c2250336089a375c31105dd1ba616382c500111b9e13480648dcb072c11146e389d6121a30cc4710c32156c2db82d48dc3117423c46df839a0b72320c4e108f5164632085908dbb0b2c19646db89aa11ea0edc1db05ad1b661ae852907b91b5e15081d3044d1b561a5847c8da707f416082f08da30944129839300ad1b3e18a80648d9b186431a85f48d8f0804363831705e7147c17946cb83fa0b04175426384c61b260a480648d8f0c5c17546c58ab616da2cac55f0b291b0e14d80648d8318bc30ac6410c291afe0e482d68d7b0aec16b46bb8576073416b438586d60da41c283568d4f148423086a707991ae61ae84948b5319042d445b58b6a18ec2d546b7857a02cc16c46878d0e185235ac4e10a650c8e19182cb85961ace33885ca8d630fdc05a8106887710ec20346af8d0e1642356c2b905ad1aae1fc866088b70e9c22d46a987ee197a353c0b50011185e31d86168afb18f42be46a58d0616722dec5bd0c8a1612351c05d06de15bc350c63f0bc515862de85610b920c9a34fc42107951a7621685348c1b183c3064643857a02ec16c46238c76188a2e2c55f0b8905363228642811b053404680f68d3713ac282469982ce0cb22e0c63b0b8116ee2af85ba8d2f0eb41eb45b38b6619042c346958bee16e2349c0b507620f2a348c18f00c9158e02e802b0ada18f42b1468f819a0b722bbc5df0aaf01742ab85768d1b06d4166468b8342084226bc4d703c211ea344c1bb059917de2ae85f68d0f19042e5461f8c8a187a342c5c90d0719142de46818006001c0f3467f8c7617322a8c00100ba153431f856e8a9f00042a8854e8cfb11bc33dc5b70cf318d430c45d38abe174a2f8c6410be119de20a842306e919d6000836f0a9e18e42f24673883e14c22acc5590b6919c632085b28b5b15b431e85ac82f7062c0bd80648cdf067400444ed83ee13b4243466d872e103c227466b86960f22334c2850649) (q (ReplayFast.packedGroup 6 0x1b062628261093a1b02449c2610c2e18c442bc49d0d371314142869a8f13215c42e80648eb704fc07e46f58f122102352c6a50e51178e25a87b689bb14ac10482ec84e3137400286f510e609c429b435f86be1262138c23104e209542f184270e3f15242994719814e193a2eec54b0e3d09c613887768b8f07fc3ad44dd858a08c417c82ff029e09c400286f505321372138c231000a1bd41628055009e0dd436784670bba053c383831f0e3209c412784be89bb095426e85c69123027c0b386dc911f1eb438b4689864a1acc344438f8a660e3c29a488d85720b6237ac1150dd21bd2445c0950781222618982fc910f08e42ee4885822a04ca441c173004e03fa440c313046e0be243fc4ad08f507360e6800890fb045417d487b89720be243cc4cd0a651da61da87688eb302cc0c387588b7b16f4172475b858a11940e3875a90ef171430e44cf8466133c27884be90eb045420347118a5a1c4242dc52110b51e6629687988e230fc4388402d854600b2427c4b1109d183e1da860e8dcf017c37347398a5a1ce2419c4a9106521ce269863a8f0f150c3c340e5816a0392438c4a10516085a0ecc0c303b20b6a437c23305fd21b626985328ac31584171467f8cfe03f2435c1e705b921a60a7872090cf206c1e4484786960f321eac3ad0cbd0f461ea83d106c91d3e0ab874e8bb30c4c17f819d0475046e08d82c7000e000c1b985d9108e0bfa078c52d0962219407887750012148c3974865855a20f2431c4e104b1217e065800890a30c4415f82ec805b075401646b9895614ac102835d0d721254156829b10bd0d861f0836107b51ae610284ab0d72148c28d820509562142430c34b08f312c423c485f8a461dd2402c4c5100a09823bac7610eea019242ec2bf04020c6c176485b87920f2c00e8085001109860e084c51081088e002801104460074113847d04c211741084859822604d242bc2f102a60bb242ac1c903b20022429c1d5044d1cc6160873090a30bb4112803b0ec1213e01a81dd044d20960b7840d10491afe15d86be909b0e341ab484b82f20cc2424c3cb01760022423c269047521161888332908712e411d4841893a11ba412c825089103c6161876100ca03c4177483f807a089a41ec03b044d20ee082801102111ce6161873885e70ae417d42eb85e60baa38ec1470e3920e626c84cd06e9125e29484ab06ba125a38cc26904da06a235ec1d10d790ede1db8087080d116e1f9845a812706ec04982d08c3314ac38c425f87960f24048833d0c31050e12e844f089201cc0a1855284b7097c12d8486838b06cc0e28263012e0b3a41bc1bb08e920d621784d90a6d05e60c48178906713c4231877a8b2f165c2f4417982f20192418c06d00de142a417c175065920b60f781eb0aa103de0aa80f69057033434f4829812a029413145b38b660b52413c4ef0d45088e008801b04452096403860890470eb43354821893a13ac242481f893a1b8a40ec1df0011206e19e846c90330f741eb8155010a03da3a8c8090f950f661ec83dd0ea214940ab8774902f074c16b4815861209ec1954813875a0f22408c4eb0f0a14fa407c0bf05b1005606283cd002a041a406c4190795202e1a683c88e270d343894645873619123d0c1bb0f41202635982ce900f17c41e048058c2e18c437f4803855a0cea400c1f30b451fb605387ec8b830a2c18385c10e2d1fae25081f309d60b9c3f584868fff05a407e47fd89aa14ca342c72b0d0a0caa36dc1cf03c60022257c4af0db51fee1fb83cc860b0c143fcc163064d060e08481070306035a3f9c2670fe51fde0e282d08eef0b143bb47f5858e044c17d47f3834208ea14ec2b105391fc618382e48fdf074c3c846eb857e1baa3f6c1bb0c3115de243848503e215dc1ad47eb8aea170a04ec025013a040238cc76105da0bbc10587188fd30b0416180088fcf031c3a347e5869611f429083cc8fc7162430547e185520cea137c26f04191f7e07983b50db11a6614586988fbb0af415d80088fb7013c09b41398272050422447d98bca17541ad47d7895212462958465041212423eac2bd00110d0e08083c7004a0d0a3e9c45d094a11ea37dc5290df506de01281b6835b06b40f582168fa30b8c31c82e48f9f118423f47bd8f7a130c2d247cd89d21dea3e5c175064d1f2614583248a6313542984165804e059408047c782da113a3e0c50b0f820e6c2b747c582de0c9a1e1c37b06f20f1a1c0c3c107020f0a3c6c529094a1e323e1c4e10a6d1a8635080e28f83142c1cb85a48f7f0d0413147bd88ea0cfc2d243df83d20f7a3ddc1df05bd1ee626185e48f6f0d7424c47b588ca19923d9c02302011ec626885368f5f08a412247ad8d660b323ccc79907b91eae2e4814d0a7d1ea62ea835b05a212143d3c5750b6d1e960da86dc8f470c2418585528f43127c237479f873e152c2f4479d89be13441ba479b837211ba328c17502ce1942360c6c10a091e6607a843f07ad1e5e1f280a1081a0f023cac26d041d1e4e003800501a51e4615b82d683c3078416b478f891e125427ac26f09e91e361ae845d0e5a123c13784f5041a12d40cd847a8f17102c2f347898c2a18bc34d478789b614e23bcc66308ba1de23c2c4350d451e0e013817302011de6294849b0ef11e0608080fd004e1cf213fc27f0086091a05bc0c9016e) (ReplayFast.packedGroup 6 0x1a1239ac6550e6a001432d830705921dfc0b783270b9619c438482cc8eff03041f886f30ca51cd61f880c1075a0014379865b060e194c0b783270b9619c41678091108d1c7e413853e829f053c08e46e5851613ac3d5832a8dbf030c3dd4359894606e426281ad0f7e11d2058c0b1058e044c3fa82ff046608bc1ac812f0262015444b46d3858e044c43783748183030432e4487889e01ac0914383876604720ecc1f3090d030632a838307e20e4c18386d30b921a0c0ec866505ca036406046d3860e1f12358c65f0cb202b4324c809064d0e0e1c18652870b20e42a44383901e0e0a1b4c6df10390bbe1c2801f06d106f60de82ee89131a0c3b6840381b20b921c1c3830ca90e2e32c836d86da195a1c1c393060e0e2c32f86590cc61c241b6865708060e0c3324403860e07cc24f872b0b7e170c30a857508e2122419f87d887bf10cc290853f07be0b8a060c76d0db2100c29280c08c5b02f4457438b860e19641b6865704ce1ad444c854908be21fc1c586da8c470d7429484a508ba1e34137887e871702c41c544cf857211de48382d8888702b41674393800a196a1c5c2c701d207221c1c9091132118c26984cf0e3d0db63bf863e86b3052418f4357822a243a137c495091e066c13743298572149a02cc1370a6e0e4c02c42ef868211c20ecc6830e5507460f281d1001107261da890080531594014401583820b52002c005007a005203cc0c705b607640e48008802b14b41f88005002a0bbc07780790da62412177c0b301ce041a00ac6610cba0fc40028015040a14ac077873911fa1b4c4708008834b14d4299887b1131005629680148297195c29984d311a101ee0628008802b196400282ef01de0fc445b81e9029611ac0d2835900f21994329803d01de1b4c00a865f081a244c084815901220afc39a86c900f6019c03e84770652089c1b6801b06ae21341c585368653126c25984890cce189c310861f0c4613ac2e985f10c5a192429f8329088609ec1e2878507061bfa23bc40d0122209421983db076a00241e0801b0bde089c30f849b09110bbe002803d07e22454486414b800a1b941f880790296198a00ac0ef075a1ac400a414b807a03bc084814b00f611dc42786b10305052e01e80ef02120bbc17585250fd208041ed814b109d11de258803d01de042415f87350d9201ec03e884f044e0db406b84770116149a372c00507e21b94331490d81de01e436980bd00111b9601e84b10dca243248ac0e70162041a486c8e900f1240e11984bf88be12fa3cac7ad064d1d3e33882cc87b30eac1b541a581de0f62002c0050cca0fc40d24207836a0b2c31f41a581de0afc388876d080603063a782fa800b198432e8005121a031c06080c5016a1954329800902de240a0c1c2bf0a5a03bc1d688b700120694293400589060fc415f852d01de1e5445b82ef000e0014103819b063a019447182d7030524361f88079857e14b40778107020a01e436449038cb202443d2865704620afc48185cb0eee0bfc338831d0e420b5413387089207243448141a1857e0682489c3030e691e5615f88b70f2a0bba488c671059d099e29b853509aa15220d0c1a104cd21fe26a887e8f9f13843e741a185ea068417c490f883604c2133c2f505f2099c107490d84fa0cb2485c15d02d6154a1bdc37b0b491fe618587f8921314d429b84db0a91014e029813682c7058c22449078166241606180089207195c193832d06060a2c3b988bb11711e9613e87a489c70b0c1da80f309c6023a472c6bf05b223ec16b46f188ca2392067c0cd0de102ee05d80cf00112406089808e802b03bc1f5801500112096056882491ff119424c48fd840a0baa47dc01b001123e61aa88f783c611fa47ac18d02fa0192479c0ef0dd523c644c865291df0d241ba48ed83ba072c004464183ae1902475c105021603b401b806491d302f4473c0b100111b3623686cd0789107620e837491cb082424a466b87ee19aa372c1fd0dc9238e01c806491c300c441d810700f6006c10f48df875a1c4246ec4231195236e060865291b31fa4155800890bf02e442f48d789a211fa46ac1d70cad234e1da852686a310ac1a848d18a6a0e3c20c837490470fb420f8822919f0d341e7466b894a1174380879d075e1064335482f850a20ba07bc0f707ad233633e82cc89c7100c1ed435389c60d4a1a8c0cb06a20f3a1a9c1e306a61202465c76b06e900b601680088743081425583ed0fbe0d7438d849508c611941ba83a100110e1e41984a906ba1a5c1c383fb06e923261dc83d507d219aa43ac3b310e9231e2a18534918b128c23748c38a6a108c20a886d06e90e861a483a106c522d61f686608f33199432d83d50cbe0d7445a86970f320fec29383c9079600743f448c183d21cb6332872d0cc522fe32f88bd885a194a1bdc44906f6113245dc41908520dd245cc6570cce136c29b48b7857e0bc245ac4650a420d741f486d90d2e1e641fd885a91670adc0ed47358a5a0afc39a47c787361f1a458c1850c5122be02881348bb3176417d48ad83e6207a176c52d05d922ae05f86f891530ec400448a78a5a1cd2407c2b9101d229601485670aa5228e13e87289143075400b8258913f0ba424c40138026007c1b3489d8376086244dc30705c516d62da8240913310bc44bc41b06e9225613081c10cf5))) (q (ReplayFast.packedGroup 6 0x42201bc0370215099e473865284c70e541b241df8652053c20282fe839b077c0e6410587f21a44082810b01d6238a123c6bb08ed090e26a8677095d022e19486ad111a022c47d422b810e0bea10ac3730edd07260dc84c50de9050e42a8654804f0c841dc8143004e19620d8c7ef1142096412980d30722015c117808700be0c7c1794027804e0ae40d582d682c702dc32940a58cae058c329402786420ee40134025814a00920d2c3b501e60f6a0b1c271016d04b62178446812b19fc1954027804e1982025c49f08e9009e0138307060615440258409081a196c32982b705e6069429b81150709012e02584df02ea009c184830b060e0c0c2a8865b056e0bcc08680ff0caa09f404a8067025a194c0508122825b0be40d28705022a15240328835046e0dd207fc2b7111a021c472409585f208a4179810d02ea0f9407f81230ca606943fa81150a9220d441c83750a6e08e409686a300120b740f280950cc5048e19686af024903fe2b782f904520f9404880a110520b7432981970fea00240f286630d46025604a833f089e06c43054095848e0dfc1be85aa8097012c20481c48097137c0ba802706120c2c183830307ca154432d86570ee60bcc484810d07fe2264218865306ee0e3c050854909f21fbc32a804b02ca161c2c485910c16121a025c5570ada17b42b4839f04c6157c2ca809d0093012c0914027804e194c20684df01420f943e288070b95009e26f80270a92199c04a8657050a047c0ba832b0092102429a404987ca05d42e8860d060a172c2f885a9050a058c227839b0d46222c29983c10bce1304052856b0aaa01241158242812b14d44368898804f154401380950812242429b88390572046c472409589be009c2a8809502ea13e41f2844f0f96172c2e685f10b1203fc1e18091111903fe0ba83e50f3e01bc08080ff0122036415c81c910aa0b72013c65509be009c04ac6110ba61f2a013c4df02ea0f942b285cb0b9a18542c480270812102c1338663012a1e0c1de874308e5025627c8095086614dc2b08838812b11341cf837b0bd5009e26f85650b9a05d41f284f9089e009c14482470f3d009e26f85650b9a0f940ba84490866113c2c485a109f2025433182470f3e009c441821b042a036424d849f03d21994294835d0e161bea123c3790361025626f85650b9a0f940ba844f02c615442e486830b1216842e585a909f211ac26b82470f3e1e0c0138883014a025410a81e90e5a1cac0f686a0848f0dfc1be824689af12b432b826709ae117c44c45658f96137a2b0c41b10e915460a1865889c714b427144df800a193a223c4df0a6d050e0a1865c804b009408043e78aae181421b43bf89a608cc12943bb883622121c9c33f078d0c162058397089d0a0e217827589ca14da131c611089d095e33882d08287001432786610cbe050c204840b04ce198c12b81c10389095e330817507ca029c16a86dd0b7215642c585cd02021fe43e5806d06121a8a10fc2630aca00aa0a1c0050c9e198432f83e5014e05d448885cb0b0e18243fc87cb065a1cdc18381430b021cd407141c7818a1a9a0dfc1f310e105be352872a81c305740df40c189d6187c24240a9838e07fc110409788be235a002c0050cc101e61d7880c800b197400280c1043e025c1d6868500f20aec3898008812f1964070821f07260c1c00280f90de6194c0b787c50ac2172c33883b9059a0b3c0cc80970152098c2fd83e681c3087c1c98005060e03e41d686f30ca605bc2b083070f8a172434187f10ba218342e58671059a0b3c0cc800f0122025c13183cb0afe10240b180e0843f0fac00241c59212195a0dfc56f038a0b320d8c5f3077d05de05f8652813718b432c40058cbe1974060862d0009020601e821e800b19641c983070aa2194c1f880c104ae001432b80810776111c32440058ca60304002802081030c1c04085b10b920b3c182809b0361020618380f90d061fc4040866303820b342dc85590bee173419283050e1e0a0c13a809b078a0cfc35140818d06226c0f487f101b2053401e830701f211ac258872d010207d416682cf035606fc048809b0442098c081857f02ee038414e84350cce13ac29f42578726030400280f904ae1ac20b1c43502c51ac632b83070aa2008432940af815e0d043588695078d095e18382570cc6070416685b10b72156434185f70b9a1fc419283050e1e0a0c13a809b07021a8a12bc46b04ae10241334257860e1cd412b85c9060a06c212bc735060e1a0c3f8889b0e1e172c2e889110c1a02bc12b470f864a0c1414182750e1e038212bc1e904ae07d4396473581361d2a358c0af0fed18b635f89070b070b7c16c82bd10a9095e2aa80010b0603843c58138804300f413880b1001207540288257113218b408a80bd11de00822a8c16f0d6106c62d885c9059e0b3419280af03620a0c13a855081030c1c2d885590d0617343f8889b060a0c940f481f704e60a0c2a982210b0207740e580e101020022360c4eb0d811a1605980e9007a041a060c661018219720a7c2f9029e0bfa1b4c465058a149a072c4030db1030632a80c107e21cd400286f3075a196406383cb11760394332852908c60ca2072c4190ca605bc32d83070efe195c439868504e622ec06387e7057208cc1b481df05f2095407287490f1b018418f477f84fa) (q (ReplayFast.packedGroup 6 0x3fc1794059804e016432d85c10cca01a432984270ca614a427c82b90d5a223429b80b70e1a11940cd87b680d317043328529060e00a4145816706561724341814d06ba0fb424483df01c9016602c8027056e13e4041831d063601940348653084e05ec29b870d00d614ac1d4835d07da1f7c22c871b09321604290846500120dd436c8349005e0f42035c209016e2232034c31b0a56047c1ae83ed0fbe1c6c0a780690a6614dc211845106ea1db423184bb113d01a638684b906ea13943f988ff04750166332806f004e00a4034831d0636019403580590ca6109c29b879d0872158202cc4a109d60adc08f816700b21b9429985370866108c20a8455034a0dd408e81d1110e002404b801d05b901ae03384410516198c0e4865700d6194c052842702f61f6a035c4a109d600a41458167065617242e780c10af20d6c2cb837c80d30adc145806b05e60434034406f80de0c0c0138083856e0be4179852b09f2020c32987f5084e21f429b887b0e1a0dd41418389071a1fcc1ae83ed09320d942328009016e1d32041c52b023e0d741f687df0e36047407a81510ed901be1818027056e0bcc086806906060a2c035c2130a5a068407980f505e60adc33286630392195c3bb8773039a11a400482dd065203241c1406980520a2c33284eb0942014c329816700b2028429b8409024501763b9865680b30a2c26085050c6e174c34c4053884e21f409687b106e900b60e687468053014c014802d082e009c190864f0ca6061c213809b00b2195c33485cb0ce20b3416781c10122198c1ab844680a700a40168027082e0c843278653030e109c029838b00b302c413888e907f1014e213818705721d6405f805905f214dc1ab82dd06ee014c0ce884280b30ae405f8537026e0b740988019049e04443c680588053030c2e58671088600a201fc683020900a6016865b0cb2026c2e0866505160ae43278417018617240a685cf0af217342d085cb0b221a0c08f8027088200a432b80b31186198c251803f00b6057409e83ef0a52017404882dd0356073410d80e90ed2008c229810280bb049420484110a6e152c26085e9073a142a01fc027023e02cc33184a305160ae401f8091013202ac16e81ab042e086c0f5882d00de153c3dc850a807f009c08f80b30cc6128c082828b0c5a0ae4190805d02d600fc20485370982142c037806b043604840d5810d0e8e077c17f403f80ce13e4092812b021a00fc035806905fe142c10d822f098206ac15a825880bb128c07384a68053105c06185c90d0600b432d8659013604142e0866505160ae42e685a10b9618542d4859103f201740ae813d0106024404c80ab05ba06ac06f866309460d64014821a81bf14a422e88d303a1020e2d084f90332020c0928129008a102429b870d01be128c3bc40df835a19d2041c0df010504f6341813d05c907e615c816b0086066404882dd035609fc11f84c1045214dc17f8409021a049a0ccc12b02421024086853705fe13043d7405d8cca193c316865b00ba128c311866280bb17342d081ad00b904160f782e280bb172c2d4805d0b4e1a8c2638047045a0912073c4110d45030e20b81050cd20c9419387c902ba09ec14780ad005a009c22084170cb6195c167890b0ade155c2d885b70b361814341814d0cf2226c06184ff0849030e0a6865501ce19940fc80c303321ef43314595867e0f12059c2b90e761f0c0598907082a08c40a744a7894e1c7c19f84c30d99129e22083e683bf08c44834105882e0c94145809a81cf13ac212409b8caa026c32740c3894e030a016c64f03be00b420b80270ca622ac0c384270cb2039c32b819f0cd202442e583570c2a04143328261088e198a082c52b10ba04120efc4f903bd00b627c802c86b30a041ac458188c6178a2b6c28103910e1e1f483868ad7150c3fe4565839e1f3a2a8c52d11e5137e24e86f4870f14a41c344dd8a5a2362111c1dd0445135e24e880485131504144439f893e07621b6c3f70e250b0616084dc834b14b40d242478a561bc20efc02d082e009c32786550ca6109c455865906da039e138870711d21d5a061c45d0c8100b620b864f0186009c3168659015a067c32b8593005a13dc1cf86630f861384211841512060dd2016c62b057e081429588b70f12039c016419f901219a2061c0c3057e195432b828b064a172c338824708861962061c11f050a135c37c80c30d6e1ab415f8655120e0744337819f0cc6077c0e4852b0cc9135e32a8659015a081a257c4090f850df6282850906fa0e72243c0f500c904a620880470251105e20b864e888f1e7429b42378b760b3a029c235046e23a4004805306e910be0b380a101f9109621b853e882f0c1c489865a82e305c4147832a86ef09c443e82f90fea08bc119800902f60dd4028837687f304dc1edc05100110f0e26d8532812b059c0508094877b12dc23443a188da1414281833f051e17721cfc0ad01c217e416785590b9a0c94193828f04f60574351833f08220f12070c5d30b760c94193828f04f603821c2c2b905fe053c0018007010e21aa1bfc7c90d661c9a1bdc11302620de620b84250da5078615c81e0839312840e44377884a04da178c2b705e20214472430b89660a7441e8064861314b439888d8860b14ac1d042898a6a105441c85328487150412140ed81da) (ReplayFast.packedGroup 6 0x1952016c02d05160a1432a87ef0cad00b6331802d056e009c1f9841f001a059c19585cf0af201a432b87ef0a6e195426084d309ca128c1ba8505075e13ac03d86650a5a1d4a034c00d02ce198c016832b0b9616a401383f3083e198c262823d023e02fc32a81b900d6090419e822907920ebc1c2402d856e009c0068303005a01a432b8655050a13140dc869905f2172c11485a90481009e013865e816f0e1c332408384e2217c39f834d01060022059c421016609c418d885f02f602da02cc2b90c86073416b402d87e60c0c3b980590eee01ec1d880bb0059029615c80a481bf0d141ba40d58a42119403d40c9875a0afc296852705f2069c25e826b1176234423487f30a6e152417a851310b60f4c24940c783821e5205fc2b7017d007600e82de818b12e417f40c3813e16ca060c2850382224205bc271026e0dec1ed40b3816e09c4215805506a202ca05fc64311c902de15f877310fa0dd2059c00901722162052c0a505b1020e1bc80828157059c04f8648812b059c04f82cb064d01ee405884880df108434f880b01720022006c00d01290166209841c804302d403d400d80de06ac32780590cb20c84002800d07ea107c34980b7001202ac32a80750cc6070405f86570cb60c1c190800507ea107c05b86930012171c01085370cca194c2608873093a03841d7861d10cd02ae32c8709036a0d2c2b2865680eb0d2c25886d5038e1f92037c64f0642001400683f5083e1a4c03780b7007a002403a86670a82116c0bf80c080eb016432c80bf0cb60c1c0558663011a195c327800d0642001420f83f50d2602dc004806f00ea171c24e86648157193c0068321000a107c05580b18f86195a055c06f00b21964190864f000a003420f83f50d2602c400481cb0486199c05f865b050a223a03ac0590cb20034190864f000a107c16685b70cf214dc260846e80df02fc32d800d0642193c002841f0caa01bc331866b0cca1704059866680df193c00680590cb20c84002841f07ea195405f865b060e030c33383a70a8201bc22d80750122056433284a901560c8a061c0590cb20c1c1458688818312cc14e86ec817f193c0068321000a107c1fa8693030602de06288ce8167150429840b186aa03141e740ab84e609f428c809989b6195a006c65f001a025633383210c9e0a24002408d8f5a19a203ac49f0376107c339825f09b213341d7837480df01e42a088390ce501ae25181b9098a18fc343847480b3009c327865f018e2232029c1cd05b5009e013800d00530a24333400d80a60164006802901f20ee419080270cb2194c053806b00de067c32b406f884e09c403780830012014403a82a3052a01940bd81110265020e16381130fea0bfc134823302f60c7c099837b02ae01541db837480eb075402883bf04a2096411784e502f60eec1ba406f884e1c1c037818b009e0a8c099813702260bdc06a801b0c6501ae01380590ca6109c014800d0cb2029c0298655040e195c3e1870906fd014e183830300b2003401480270cb2194c32d80a7057e0be402982290cc601ac03a806f0cae070426285b505a901be15f887d0fea1c1c13883770ee60a8c0374075857e21f43fa8273050a195c13883770ee601be004863b114101ae33183070cb61964181865505161c2425182ed03d2168a02cc0290142003432c88090052059c193802902ce0cb414787a3005202840068659060e196c18182850cae08dc31385d5004e01643b982bf06b60c1433288210cc623743e1405980b2172c3388029001a0284167865880b300a434c8654808f196432a87a50cad00ae25e81a708d1003602c80410052059c08f800d00d6196c013830700b2195407c83b9008e0cac2e48683029a00ac1f184ab0912039421985210f9a14fa023c32104e60a1432b81d311861d1c04c81d3077e1d1c2e385290a6e13941ba860f08720ecc20380090652023400883e1091a122c110402b805202840b3806b0cb60c1c19585cb0be200ac29b8409078100ae014806b0cb60c1c04a80d9001a009c015865709a613941ba843907661bea015c02900d6196c0b380a1060e0cac2e685890202172c2d48591012a037415c8027088201640cc8043008e011438f84370bfe159c015400d80b20034020c06f0ca500360148167023e01ac332865b060e016432a80f907720c8400680410c9a192c2e985c50aea05c4195881504e60a1432b81d30e8e0b9406e85570bbe0d6c41086630f8613840d840418052059c08f84eb00d6196c0138441060e016432a80f90a7e020c17282e301ba036c07d81f503ee10dc2ff85fd0c02153c2d2857300820e64147817100ea1742041c44107720c842df85c30d0618542bc85c9065609cc142865703a6230c3a38083013314bc0d840838a6e1f0c2608663093a0e82006c0290142059c3328083051e09ec142865701321934323864b0abe17c42ba842f020203742ab85df0ac60d6c0068821078e12bc331409989d6009c2208307005214fc04c80dd07cd02662de842e810700a4050816709d6009c2208307012a0cac06e85c90b9605342f8853f086e0e041b7406f8caa1afc3ae80b702860b7a035c029056e016432a806b0ca6059c03487ef0cae0a14013832b0b9214b40a6806f040a0bc4446406f856e1994275853f086623941f681a480d71d7447240698606)))) (q (q (ReplayFast.packedGroup 6 0x9f62a18236832b11040ca427b888210c2138c441087d09be22b86608327064c330418183021982134c4390cc1098e20a866083230644330425f874e198212ec4230cc1093e21386608493151c3304247883e1982122c5410cc1090e2a2866084830fcc330423f89a21c020d4c17f030e05620abc157035212d40d342378002197211ac34b07ee1a9a116c17f030e20620e5c52d10a1059e39c831702cd02d6258872e806f063401b4075869601d40e581dd00120eb405a83cc845304b4293421b82fa1782067c187019d085e1f4863c842321141888725066a0a6c38e420f89a22182105c6cf05f502fe14080be84131664264413f83e60b9c395813f0e52227412e806d1149043608680c902fa16b2006c2c5046a0032103c007046209c40a74205875a05fc29342038d9e0194373833083ff1fa4077883a83f70fa41eb41f9813e1ffa02cc4b30756016207bc0f707b900ae241802a81c30384332407b80f6199206ac0d50cc907de24183bc815302a433241f584de19920efc6230cc9076646f86648393091c33241c7858219920e2c6b90cc9070e37d8664837f1c4433241b7892e19920d8c77b0cc906a63c78664834f1b8433241a5906619920d0c6190cc9067e3ef866483371f4c3324199841619920cbc2030cc9063e0ff866483170824332418786ba19920c1c4f30cc905fe294866482f712ac3324175894a19920b8c4a90cc905ae241868a82cf120c107415d890608420adc4930cc9056624a866482af123c332414b890613da09dc4630cc904b622e86648147028c3fb41298936206a093c0c9066a0ab43674125807a03bc08786c711e9048e312859311e9048618882bf05f1043e1f8875e821b0cec19a82a70d9d041619a833b02070acc36740ff850206da01fc30d007d03ee06e815b01f9039e15c888d0d5a0c5439080c50bb10396206858c818705a406140e1895213c428b40cf876a03a41ee40c986760ccc0c686ce818f07a417140c18502168a05fc1b5042d02ce14682790d4501ee29483ad0a4e0aec03d40ab8d9e21ea04ac23905f10246043808910dd01161408044811f187c27584a103b1023629f825d0d4500a615b8028800b063c47a800481070b0c155406f90f22342035c3ab0e6501a6205839280b300ec1b34047871e1d942994045894606e410b402d82761d6a014c0f30df9008e0118262804f12ec3f9400d83f606a2000c0270002198c1a580290cb60c1c006802d083222ec20f842d0f3a117c04b88610ca21c040d58655064e12b425285cd0cce19942d081be805b009c00088c90cc5000600680290cb60c1c01383b9000222fc20f86610156196419088bb005a195c26985330a920e1c33287cb0b921a0c02282a503a60efa022c65b0e561952016c027001a00a432d83070002107c33083e907720f542168651117e10243e285c90b96173434185910b4200b433280470caa01140958127012204341e6834d00b2027c32c40598fba0b7442a8403011d011601383b90052196c0068307083e19841f488bf0f8a1724341802d0cca010c022805385c60b940fb81f50e79011e0dc88a2800300a432d8307001a009c1dc80470cc20f541f483cb012200043a886588003009c1dc80290cb6003418380470cc20fa419089090cae033c32987c50b921a0c2e586150b220f5403d8197102614dc26083cb01220cf40ba847303860b9406d80dd0aaa00042c7810f024a103c2f340478052196c183800d004e0c841448667008e1964055865300a6020c32b405383820232025c0590cad011e013853707e6011c32b84d309ca0dd41d786bb00f5011e01382890cce0fcc014865b060e0ee414287170b92173c341857910ae1994016c3d501c900a601383210052208c023865709c200b445d845f0d6a1c042568548808f00340138029104619840ba83b9047a012c32c802d083222ec45f879d013e2184023404b804e00a41dc82b7005a22ec1ea852d0c0500b601388c90053009c1dc8321005222fc01681c5005a19840068175004e0ee401488bf0ca6198c190804b0cb20afc34e85370a9220e443e8303018d012e0148653004e0fa4067402d804e00a432983f3005a02cc32b402d804e00a43318653005a1964144866707e6224c332852d075a0da4037402d804e0fcc1dc8029117e194c33182b70512033441580bf0d1e14dc333873f0dde14741d886550356130419e8345069a014c00484a308ea139c32b819b0c2e12d4318869b0cca0d7c24840298cc6009c0068029005a196402584f900d2195c45c88bb0ee60c0c18e8095053206ac1df40698cc600a40168659001a009c190823d0382025418180c88097009c00683210cce1524060814a805b009c1dc8321056e012c32b802d121222ec1ea852d0a4e119c05d84e300a5012e03482b7001a059c01383b9005a02fc32a827d03720cb42e58615009622ec1ea852d0a4e119c05d84e3079a0d34004404b817e195429a8537098220e428683af00f60f243eb833d00961992034c027064215240a586610cce00b417080270772003405f882f0caa173c25185790d3614b43cc402d87d2009a014c029004e0fcc20f800d023e198c07c802d0cb2030432b82bf0a6e164c46184d309ca0dd41d780790876202c0688065076e021c1d4845305f60bfc181824d0492025403f87090076) (q (ReplayFast.packedGroup 6 0x892003c0ef0936089400383f7030e035405b81b1087a060c47180e0800f0894102849b042603bc1d7818707d2035405b81b1035210f40c1806507560dac01780f7000e067c10640f7830e03dc0a18008844b081424d86670946198c1a58224840b081428d849b093e1284331866709aa1c02122c41b0ca5080e1a78202844b061c0ab41ff844a0914131825f04d207fa112c237048a21e441c827f06e903360668652828f0eb41f488468153061c14f85110362056c3da820c802b02b400a4039807a1d540548197028e0022002c0390009085e0f980bf0efa167a10ac173106204020a3c8f50211040e1248103028d068645487fa831b0eb410b40eb857214b418888510dd6068435b8199031603ac17c818d042a08ec15241d7850a075a10dc1b9118908461198254838f1ba417d41058622071a081c6cf03260412064c21102060322108c33504360322005c49f001501ae108822480b3153c0b08552803f017c0358059003e213200bc0170cad075e0eb8656847b0a5432b41f7847a07da0fec1fd0cad0bb6431865684eb09d432b42eb8786195a086c10d0cad0b9636f8656840f081c32b40a98152195a073c23d01cd0b6e43686568247048c32b40918122195a16ac23d0d010b3e4398656859721bc32b4027847a009a0e6c1cd0cad07860f0865685870efc32b42c18c82195a15dc8a10cad0ad611e85d8823708f408d42b3902e195a155c23d0fe50aa636d8656854f16b432b42a58c4a195a151c5930cad0a8637b8656853b1b5c32b404f809e195a126c24d0cad0a5e14b8656846708cc32b429989a6195a125c24b0cad0a4611e84e680a3014432b42318462195a142c2a10cad079e11e81e6847708f411d425584aa195a02ac0550cad09f6272865684a7094c32b425984b2195a139c4e10cad07560ea865683c7078c32b41d383a6195a12ec2a70cad019e18180670d9d0946031817d11d5049e1f58126845f08bc32b4127875a1a4c40580088063049c064401784a20b8c173830301b222c4314818d0da200c400b8106806705fc067818702f603c4019800880e30e6c2848071089504260848085021508d6290836d0469002e0f9839f0376189c2dd85c50af61b14005813e848f131431a422b8d76195a102c51f0a3608120ebc4b103ae20fa0cac4a109d60e5c30f87d90909054e25084eb073610d42bb4119862a0462070c3d900c901f624d81f30002197411586630946199c123865704ba01f432782a90f0e136c07085170a32060c1d183ab11ea0dd4032833707fa0fec0a981c280fb000432e82a901f209cc3c384db0666038428c81491132097c03e819484e700043f0865c84d7148c3da847684bb000432e822b0cc6128c2a18666848f08f411586630946199c000865d093607cc0f485430352061c29187b502b609ac12382ff07fe011a123c001118e197205bc7b50a420fa410b80b710b50906131825d06e908ae23581f31181073e0e78656843b1af435b890703a20b7a10cc7b500110846376815c840723dc32b4157825a055a100c2a90cad07f629283b3076a0be43bb800904660d4c1ba41918322090c19a41fb8006196a04ac2c50129014e2b1830d00a5053e29283b3076a1c8c0a741f7827614cc1c784e6824f08ac09341ed8d861d520a2c161061e05120e2c09d0f01063e1d6822d00f203ba0bcc243048d03be0bf80ee828b037409e84350289003e13e85308017002c007821880e714140398502828f092419a81470665055635581fa828f06042f040ef875a0fa4077407380e60a420a1c18b0f6a05c40d440f182f6063a077c1870c7a1a5c03bc15504e101360f686e28057106438a40298caa190c35f814301760b7a001c003056e195411b831100522392001c655053a0714078823704e6000c015865f04fa01ba001c655053a0714078823704e600ac32f866700060c4419883ad0612196414e864f0caa09cc100823702f2194c04f81c501e200ac32f81fd03d2013429180770532198a03bc81f0f4e0b3a026c52d03aa03bc03b804d10c607dc293400384020c4442582bf05f60cc409081470fe608540018308805700ac13e82108057193c32c80a7077207f410081e90cce0c4415f884b043a0cc4101812105f601dc120823b0546218c12c802b10e614b414242a38356075c12b86630c42207a120c311057e0dc41b9887b04f614da10ec243043a090419c4273839608da10ec19304860ce2078c2370caa071436183190542195c157829b04e60a8c36582eb043a0a940788662854b199c36087910cb10a8e07a86c2838b08dc0e28654853b19540928236803f016400f830a8533138447c42958062214a0c7c7b5031e06a208cc11905f908ae14d88f483bb022411540b583ba02d208bc03d07ee042a087c2c70416045c032404d854e013412c40ef8a5a1d843b38774800b043c07780050d91019e0338052851f0ccc19a81810d8509be0bf81870ec507fe45a826e807700ec11041fb81de064408481ff007300e43b088a681bf0eb40bf818703f605c406f428382c21a8a06ac17f075a0a0a03dc0d500f50a2e38c865e84ff090c13f40d1823e0342144c4010a4d0a1620285268483060403240df84be09041348187034a037c1b14283830e07ea13fc25d0a71091e123853480eb0fdc03a40cf87e2033a002c0610009) (ReplayFast.packedGroup 6 0x214020856d02ee193c063865b0df204140b140c7802a198c26280c70c26086a063c0150cc60a04262803f018e187430b81450c621f02063c0150cc613143cd408589460102011c02300c7018c042408d87ca1fb41a086c50b4616e40f781eb0b1617dc0f381610f01021607c8659002a198c0e084c50cfa070a031c0230cc6005424e84a3093603e432c81c1098a197c14581fb038619541f285b10b7216dc341814d0b1617dc30686790af2061c0348473067a021404680c70a0e0e542228062810b0f9404280c909fa0e6c29f830d061e1a8a064c3e50a0e113427781730505031e274853d018e06da046c277050e1e12042c2870a0213fc22681610119008e32780150192198c0c980850caa00543318659030e0fc414081c1098a1a340cf80d30b6e0cf4318855b0286008c3a2419389461952064c085018705ec02b40858cc619640e08015098a135c42083970c26187c3ec882080fb16942ed4057830e193c000865d07e2007401e82ee802b00540ff8666802b0054333405386760ccc0ab86ce802b014c32780010cba00540378543040a0f940d2807d0426021402b865a810b001c1648543034a02840f98085060606fc2df82e280fb000432e85430caa0abc073833280a7199c000865d0a860322021c1d90c9d005600a8001040a197200ac6590326198c000865d0cce07fc0038043002a16e42fb80530f2e193a029c0f90aa201c432d40438cc6199c0ff86590326000432e8007081a02b40e0865503f60b442d885b90d06162c2ae82070c9e0f9407d807d015e030c0218052840f150c01842058cce01bc32f41938002197407bc0f70ccd04be32f83d507d208b2065c0cb0011043e12e82a7052e04440878193025d079e3c180690d45074e32a81d30d59077e07e80db0e7a153c3dc8214827f07cc25181bb0d8a168c2d885b70c3e19e41cf84fb118901c6056849f0d8a16c42db86830ab619e40de813e80b3222c03880590891072e1f2849d05a216e42fb80690f5217920bbc1771119070e32c828b05a106962998535048a20e208bc8db022d01ae381806a832f0b1c0c540bd817a099a0c9c0510011063e10981fa830714cc1c7829083030cd4199818104c905c6054864e82b712dc25a81b082b30b140cc405584fa0152099c115034e04cc3678149849a0bf2073c53501ce14ca08cc20b0222019203fc1931005015e15b801e80330954129801900ad00be01783a500fd03d61da80b5001103561d6836d01de0354067817f0dd2086414440cd917a03343a0407b87d201ec13780ee81a71564166409987d2063a031c7b306cd011e1b980630476046200fc2d705b20b5400d80d2800f061c0bf80470a8614d41fe83fb0132007c0a48007038603d417485e10665001e2a18171000e08320a4c7b50ee1007e04c854300de1ff40cb8149003e01920a4c2af0a860524157854306650266023854302e214cc0ad853507fe0564291809906e61ed40c1823b05fd05260a4833a808f150c0b881a506ea0e8c26c80470a2901be2a1806e8393045439241bf8a8614d42048806834f013c099419f837619ec41b4199846204dc08a82fe80ef01dc1ee40d981b21faa0c5c1130595015602a8258831300fc0e2411f823e09ea069c11f01a5035e08f80d680af047c02b411d823e0472097c12f0ca504ce0998652826b04d43294185849e194a027c04f0ca501460288652817b02f432940cb8196194a0abc1890ca5053e0c28652817302e4329405580aa194a08ac1150ca5044608886528227044c329413f837604fa00fc2b1003d01f6206807c8287128c12340e587ca039209ec30f027904de16282068263117c11f40eb84c603aa067c17f019d020e29680828257134425f40b78942196c32f8659015a02da081c42904e903b614982090b5d03ae121853481bf23d41f5802111d502de0da8281100101f605081690255007601e83f1107e1b0c0be80ec802704dc32940058936084c00080b70cba198c24f80130c9e0074002865901d601f2054c2e50d6e08ac004407d84d605fc0c381f50d59001e14f8333030609b40ad4005803a194c009864f016e198c2518667093e001c32f80010cba02b4002865b00fa1b142d8868305ce03641f88543029e18f2002c52d000a14940df401d8002197405b86630946037c33340138002197405b86630946199c06f82130936000400380b70cc6127c251866701520074009865c810b196415c85430a6a14cc3b588388027196415c80f9020605fc0c3814302621b3c18a8313075608340d4852105ae0b64009800903ce021404381c305fe09c412583fb0a6d050e3da879303ea0b7a098c2b905ae0b6400d81dd0011007632c865d0a5a0c4437581cb0332062c0c3848709ba0eac0178013003a0d9a07bc65301bf150c43c80f6815302dc33180f90946199c24f80010cba06942a180df015103de2a188990a69037e15f83110a6a0e3c46540a9842602dc33184a30cce000432e8543000e0a2c24f849b0cb601f436285b10d060b8c181853301520cca05bc0b701be084c0ef40df893602dc06f40e18262194a06fc52d025a061c0e480df00121fa446940df825a06c40c3834f02ae069c23e850f002502de2508667000215ac32e400f8c9e0f940fc40078936001c24f84a10cc6199c1a584cb1176003a003c00701be))) (q (q (ReplayFast.packedGroup 6 0x4102813f09d6027c00540018002193c32a802d002a08dc0818031002208141428013006e184c01c88bb083214bc11981370032018406f4039875a005411b803d00221aa41428663024e14dc1e486ed098204a201bc663093a014c11b8015050a187c410881f06b607a42ea80810f7206ac0224001805a00a4029801302d2198c00a82370022081424e8655050a000401c85b10b6e187c2bc882106b617543dc8037086a0c3c06e813d0ae100e61f483ad0026196404f80f90cc6005411b8011040a127405182d103560b0c45d85370e820f2440584c101a20cf40ee846d10ee019a016c02d0c9e0354029402d80d2014a014c0150095004e11b8013002a22f429a853702b20b3c0148133022a0cbc0a481348027197c008c0010cba00540278039002a000432e80110cb21e440e68311010500460298663002600b41dc8011094605a4050840d00720b841f280f90376095c2c38609001e11240a080490f2e1ef42fc857f0b76024c07140398002197400a8039009f199c2a182ea8073196c02983b90022004c016840d02d20284331804f07ca00e40d783c10bde17e42af8188809f012402940398cc60284029840d07ca0f0446285ef0bf2130c2af803880930f9430d85f7078100b600a80010cba00b4017c2a302b21c9415f83110392044c088811900ba0024153804f02ae00bc1ba402d8002197407b8015005a029432c402d80a60ee400886630946004c32d83e501f206ec145808d0fda1b1413c828d067e0d042d885b90d06162c3e8802d0d45004e00a864f00021974091801502e2196400980ad00a610341dc801100021974331865b00e21b1400385b10b7216dc333803f0aba17dc30686790af2128c0de85950a9615a4028805b02be04f402440518cc6128c02986a3016619140b685090a76112a009c64f0002197400a80130246196a009c64f0772000432e814f002a05c432c805300221c2433180130cce08040038543093e07cc19b830302de1cac2df85c30c2a156c2ba87a108e2227412d833f00da03b2009c0530772004400a81710cb21c24000865d0e9e193c0a780150cc6188445680cf02b202f40048013021e014447882990421004e00980e100a2044c08a8137001101560cb800880a70054000865d0083090c16d82410a6900e60b2803f01f61a8a01bc01509d613b403940338df208ac05d40298172032a00bc76300ee0f5a008c6550052000432e801502f6005c32c85830d7e0acc14e80110fa9005e000865d000e199c32f80170c9e0f940fd8663014e00cc20680af006e06cc3cb81690bf217cc2af860b03f204043e380db043d00de05382d10b7217dc3cb403380021974078817b002a00cc0ea800902260b1c0c5820b11e2055c0d34033850a0154113886505860dd401a86cf022a071a014c0290cce13ac00a80010cba005c32781fb0cbe0a1433180370066074c32c4033881a02840b483e5039602bc0d98032806f13ac32780150cc6010432c80a7039606ac02a8053058623c41ba81150766101c29b843d0266055c1978065045e0bf2019c797093a17bc2fc85f50c3e157c2bc84ed03bd00a6000865d0a86005417540178caa197c00b80f90185005e1f880010cba00e420680150152196405682850052005c3318033035602040f4881f100e188200bc0f90caa030c000865d07c600540148033024a005414283e30cc606ac0c7808103d205ac40f86270b8a005a019c03d0002197401c8015005200cc05480450982015c1288037020e019436780e9045e0bf429b83ff0239015e08682850576035c0ee832f0211011633188410c26185c30f863110421bfc1ad839700f900e632e8015029e00f408580bd0542068c0cc4033802a00a4331849b093a1954142823d007100a63338655000608042598543000e00f40358332804b01e440580d08047221c4348094803f090c0738190802b0054000865d0066007c03d8178802b0054014856d0cc5007e000865d006600a41098023002a13e400f824301d60ae429a8533030602ac062805f0e42047416a82dc803f000432e8033002a00a414086630372084c01184c509be0ae4012865b0df2007c0828906804b00cc331802903720054262828109be197c01180010cba009402b864e804b10340b480a107ca201c2c3859f0f0603f401286390089015e0bf82b904d61adc35684cf0a4e06741d982f905fe0c5408e40338cb200a43318015098a06e4063402980ae00a402b80010cba05e432c800300c600cc034c0f9013100ce32a865900c600cc3274063802a225433140578caa008c000865d0cbe015c164809b00c6090c073828e80c7028432a80010cba0f94031817f0d7e223435682b90116215409d80870569018e00a86550cc6131444686ad0356215426f884103ba09dc14386130c360c0c0a685f700d2204202bc65f004600543318659038202b416985b70cf2098402b80010cba090c32a817b002a13e40fb807f03621b3c0c040578caa005433186590046070432f80ad05a616dc33c826102f6018c02b40238002197401180c98486061429a40858362056c27a81a8804702140668022810b198c32c81c100460ee400a84c5117e0214063c4a31199021632c83b90002197400a86630006021407c8895025e1d02042c6550c9e053c08b40238cc60054000865d0046) (ReplayFast.packedGroup 5 0x2ea001c01b00120b8432786590006197c145802500da199c0178001081a05a41f28195072e16142f786070092003c44585d7027215f4071402f81ca2444304402580020f9432c800300da199c27584a1005e06d414080250a6e102412b86210b3e1824317804d017e03fc28481f1032a054c2f78058804b07240224009803600ec32786590cbe0a2c1f280250011009e00084a102d2187c0ca803f009a113c3f181c4804b10341f2874a8013000432c865b0516002432a84a103e6002c0da80c08017020403c815911e2009404d80548013002c01380090089009e00a86590516197c29b840911e200940288033067a06ac1e386950385002e00a805700f2009c122800a807701b4333401b8076005c1d68053002214b420c842900160dd4293805b00361fa201dc00100de00ec00b80530022199c023849b1176196432d865500b6085c0488082808f014c214841900d20dd201dc0931176014a010c021034100e60478000806b005401c40298caa00f400a83f1021201dc00e400d802a07b2004c11b00ee000408a811b06e60054006804700121b0c01a822102ba0aac444400d822a0dcc00a8029001a0b1408c82ad00760aac17f400785720dcc0034027812a005413e8070801700941ba4001846e000415f831100ca14b42938061024206c4005802700e9012e12180eb008a14ca003c115056a1ab2000c237000e012c032806702fe03c40008063001101c600c802c80c70b1c038404b810a018a01cc0390d7e160c15e804b0011021603280610109018e0bf806500c2061c0fa8062800303d4000409b8406000204cc12b0001025e0f18000812b23540004093841e0002046c1d70001022e11a800081070aa4000408184e6000203fc21d000101f60f0800080f7073c00040798162000203bc8ed000101d60fe800080e70bb4000407184520002036c56b000101a6098800080cf02d40004065825a0002031c19b000101860ba800080bf22cc000405d83a2000202dc0970001015e160800080a72324000400b80161cb2028c4790001013e35e80008097088c000404980160d0a022c79d0001010e2a680008073076c000403783ca0002019c47b000100c623f8000805b1204000402988c20002012c45f000100661a38000802f0d2c000401589620002009c075000100460a38000801711ac000c0110cbe002c00082370022081402986630006127c00a80330cb206ec02284c10025002e0008043000203e40054013802a08dc15f83110a6e017408188ca801714b400a80330026014c1d6818d01de061c1f4801701e60092000c0110cbe196c331802d0052196411b80130022)) (q (ReplayFast.packedGroup 3 0x41c035816b010e022418040058cb200ec32d80050cbe000c040808d00f2195400580ad007216c42f782d10356002408f8019072200c403985210a460974153800702a2082a004c40907fa0fec003833d0789001e000802d008603641b040058002000c00b801307ee022c03786550056199c00280450062085c04b807b0041000e02580030c9e001c02f8791009e00dc02e800102ce1372003c00100da199c004865f07ca196c0038169081a028403e80350caa128401382810b0a1674303809d01fa06b433680db0ce9001e000806d0572029400380450a6e23c4440814b013208e40b1888c8013014c00888bb0046) (ReplayFast.packedGroup 2 0x46e000c0028041003e000c0028155000200140ff866702f203240208007016e1952002c00300fe00142a88002800b000432d86590076001400386550942085a003c001000600f400a821307e20074014807711ea05f4074829b001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h43 h58 h60 h61 h63 h64 h92 h94 h100 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u63 (R u61 (R u57 Z3106 57) 61) 63)
  have u53 := (R u63 (R u61 (R u57 Z3116 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3117 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u93 := (R (R (R Z4062 u29 29) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u107 := (R (R (R Z4144 u43 43) u60 60) u124 124)
  have u126 := (R (R (R Z4165 u60 60) u62 62) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z948,(R u101 Z2313 101),Z3754⟩,⟨Z387,Z1195,(R Z2593 u122 122),Z387⟩,⟨(R Z572 u28 28),(R (R u93 Z1499 93) u125 125),Z2878,(R Z572 u28 28)⟩,⟨Z794,(R u37 Z1910 37),Z3425,Z794⟩⟩,⟨⟨Z87,Z1019,Z2368,Z3786⟩,⟨Z453,Z1219,Z2654,Z453⟩,⟨(R Z673 u30 30),Z1606,(R u121 Z2942 121),(R Z673 u30 30)⟩,⟨(R u65 Z849 65),(R u100 Z2048 100),Z3510,(R u65 Z849 65)⟩⟩,⟨⟨Z258,(R Z1098 u30 30),Z2435,Z3875⟩,⟨Z479,(R u121 Z1276 121),Z2753,Z479⟩,⟨(R u7 Z723 7),Z1732,(R u126 Z3304 126),(R u7 Z723 7)⟩,⟨Z882,(R (R Z2140 u41 41) u58 58),Z3575,Z882⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1161 71),(R u121 Z2523 121),(R (R Z4150 u60 60) u124 124)⟩,⟨(R (R Z515 u3 3) u43 43),Z1341,(R u126 Z2797 126),(R (R Z515 u3 3) u43 43)⟩,⟨Z765,(R u100 Z1852 100),Z3341,Z765⟩,⟨Z908,(R u107 Z2222 107),Z3661,Z908⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z958,Z2329,Z3759⟩,⟨(R u65 Z421 65),Z1199,(R (R Z2618 u49 49) u59 59),(R u65 Z421 65)⟩,⟨(R Z597 u92 92),(R u63 Z1562 63),(R Z2884 u64 64),(R Z597 u92 92)⟩,⟨Z798,(R u101 Z1934 101),Z3434,Z798⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),Z1023,(R u126 Z2372 126),Z3811⟩,⟨Z457,Z1223,(R u100 Z2679 100),Z457⟩,⟨(R Z677 u30 30),(R (R Z1630 u30 30) u64 64),(R u121 (R u107 Z3039 107) 121),(R Z677 u30 30)⟩,⟨Z859,(R u100 Z2055 100),Z3528,Z859⟩⟩,⟨⟨(R Z269 u5 5),Z1106,(R Z2458 u64 64),Z3883⟩,⟨Z483,Z1288,(R (R Z2777 u53 53) u62 62),Z483⟩,⟨(R u71 Z739 71),(R u100 Z1751 100),(R (R Z3315 u124 124) u127 127),(R u71 Z739 71)⟩,⟨Z892,(R Z2164 u122 122),Z3614,Z892⟩⟩,⟨⟨(R u7 Z335 7),(R u71 Z1169 71),(R Z2537 u97 97),(R u7 Z335 7)⟩,⟨(R u107 Z523 107),Z1384,Z2806,(R u107 Z523 107)⟩,⟨Z771,(R u100 Z1868 100),Z3372,Z771⟩,⟨Z917,(R u107 (R u100 Z2251 100) 107),Z3689,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z969 u67 67),Z2347,Z3764⟩,⟨Z440,Z1203,Z2642,Z440⟩,⟨(R u93 Z628 93),(R u93 Z1580 93),Z2889,(R u93 Z628 93)⟩,⟨Z803,(R u101 Z1940 101),Z3452,Z803⟩⟩,⟨⟨Z181,(R u93 Z1054 93),Z2377,Z3828⟩,⟨Z467,Z1227,(R u100 Z2689 100),Z467⟩,⟨(R Z701 u94 94),(R (R Z1653 u92 92) u94 94),(R u126 (R (R Z3205 u122 122) u125 125) 126),(R Z701 u94 94)⟩,⟨Z869,(R u121 Z2100 121),Z3563,Z869⟩⟩,⟨⟨Z290,(R Z1123 u94 94),Z2464,Z3973⟩,⟨Z487,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u126 Z2784 126),Z487⟩,⟨(R u71 Z746 71),Z1756,Z3322,(R u71 Z746 71)⟩,⟨Z899,(R u107 Z2203 107),Z3618,Z899⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z1175 71),(R (R Z2565 u49 49) u58 58),(R u7 Z342 7)⟩,⟨Z531,(R Z1391 u92 92),Z2833,Z531⟩,⟨Z775,(R u101 Z1892 101),Z3385,Z775⟩,⟨Z924,(R u107 (R u100 Z2258 100) 107),Z3708,Z924⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z994 u28 28),(R u126 Z2361 126),Z3780⟩,⟨Z447,Z1212,Z2646,Z447⟩,⟨(R u93 Z641 93),Z1585,Z2911,(R u93 Z641 93)⟩,⟨(R u1 Z814 1),Z2027,Z3467,(R u1 Z814 1)⟩⟩,⟨⟨(R u100 Z185 100),(R u93 Z1067 93),(R u107 Z2409 107),Z3854⟩,⟨Z473,(R u121 (R u93 Z1268 93) 121),(R u101 Z2736 101),Z473⟩,⟨(R u7 Z710 7),(R Z1657 u92 92),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u7 Z710 7)⟩,⟨Z877,Z2117,Z3569,Z877⟩⟩,⟨⟨(R Z296 u69 69),(R Z1128 u94 94),Z2483,(R (R Z4031 u60 60) u124 124)⟩,⟨Z493,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u126 Z2793 126),Z493⟩,⟨Z758,Z1765,Z3333,Z758⟩,⟨Z904,(R u107 Z2218 107),Z3642,Z904⟩⟩,⟨⟨(R u71 Z365 71),Z1189,(R Z2588 u122 122),(R u71 Z365 71)⟩,⟨Z546,(R (R (R u93 Z1495 93) u94 94) u125 125),Z2859,Z546⟩,⟨Z787,(R u37 Z1906 37),Z3397,Z787⟩,⟨(R Z940 u3 3),(R u100 Z2267 100),Z3715,(R Z940 u3 3)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z950,(R u101 Z2317 101),Z3756⟩,⟨(R (R Z410 u25 25) u41 41),Z1196,Z2594,(R (R Z410 u25 25) u41 41)⟩,⟨Z594,Z1553,(R Z2880 u64 64),Z594⟩,⟨Z795,(R u37 Z1911 37),Z3427,Z795⟩⟩,⟨⟨Z141,(R Z1020 u92 92),(R u126 Z2369 126),Z3787⟩,⟨Z454,Z1220,Z2660,Z454⟩,⟨Z674,(R (R Z1627 u28 28) u30 30),(R u121 Z2943 121),Z674⟩,⟨(R u65 Z851 65),(R u100 Z2049 100),Z3512,(R u65 Z851 65)⟩⟩,⟨⟨Z261,Z1099,Z2440,Z3880⟩,⟨Z480,(R u121 Z1277 121),Z2765,Z480⟩,⟨(R u7 Z725 7),(R (R Z1735 u33 33) u36 36),(R u126 Z3305 126),(R u7 Z725 7)⟩,⟨Z883,(R (R Z2141 u41 41) u58 58),Z3577,Z883⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1163 71),(R u121 Z2525 121),(R (R Z4155 u60 60) u124 124)⟩,⟨(R (R Z519 u3 3) u43 43),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2798,(R (R Z519 u3 3) u43 43)⟩,⟨Z768,(R u100 Z1865 100),Z3351,Z768⟩,⟨Z909,Z2223,Z3663,Z909⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z961,Z2340,Z3760⟩,⟨(R u65 Z422 65),Z1200,Z2623,(R u65 Z422 65)⟩,⟨(R Z598 u92 92),(R u63 Z1563 63),(R Z2885 u64 64),(R Z598 u92 92)⟩,⟨Z799,(R u101 Z1936 101),Z3437,Z799⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),Z1024,Z2373,Z3823⟩,⟨Z458,Z1224,(R u100 Z2683 100),Z458⟩,⟨(R Z678 u30 30),(R (R Z1631 u28 28) u64 64),(R u121 Z3040 121),(R Z678 u30 30)⟩,⟨Z864,(R u100 Z2056 100),Z3530,Z864⟩⟩,⟨⟨(R Z270 u5 5),Z1109,(R Z2459 u64 64),Z3884⟩,⟨Z484,(R (R (R Z1309 u25 25) u28 28) u30 30),Z2780,Z484⟩,⟨(R u71 Z740 71),(R u100 Z1752 100),Z3318,(R u71 Z740 71)⟩,⟨Z894,(R Z2166 u122 122),Z3615,Z894⟩⟩,⟨⟨(R u7 Z338 7),(R u71 Z1171 71),Z2541,(R u7 Z338 7)⟩,⟨Z525,(R Z1388 u92 92),(R u63 Z2811 63),Z525⟩,⟨Z772,(R u100 Z1869 100),Z3380,Z772⟩,⟨Z919,(R u107 Z2253 107),Z3690,Z919⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z970,Z2356,Z3775⟩,⟨Z443,Z1206,Z2643,Z443⟩,⟨(R u93 Z631 93),(R u93 Z1581 93),Z2896,(R u93 Z631 93)⟩,⟨Z804,(R u101 Z1941 101),Z3456,Z804⟩⟩,⟨⟨(R u100 Z182 100),(R u93 Z1058 93),Z2382,Z3829⟩,⟨Z469,Z1228,(R u100 Z2692 100),Z469⟩,⟨(R Z702 u94 94),(R (R Z1654 u92 92) u94 94),(R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126),(R Z702 u94 94)⟩,⟨Z873,(R u121 (R u107 Z2102 107) 121),Z3564,Z873⟩⟩,⟨⟨Z291,(R Z1124 u94 94),Z2471,(R (R Z3977 u60 60) u124 124)⟩,⟨Z488,(R (R (R Z1313 u25 25) u30 30) u58 58),(R u126 Z2788 126),Z488⟩,⟨(R u71 Z748 71),Z1757,Z3323,(R u71 Z748 71)⟩,⟨Z901,(R u107 Z2205 107),Z3619,Z901⟩⟩,⟨⟨(R u7 Z344 7),Z1182,(R (R Z2566 u49 49) u58 58),(R u7 Z344 7)⟩,⟨(R u107 Z535 107),(R Z1392 u92 92),Z2839,(R u107 Z535 107)⟩,⟨Z776,(R u101 Z1901 101),Z3386,Z776⟩,⟨Z926,(R u100 Z2260 100),Z3710,Z926⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z996 u28 28),(R u126 Z2365 126),Z3782⟩,⟨Z450,Z1213,Z2647,Z450⟩,⟨(R u93 Z644 93),(R u93 Z1590 93),(R u121 Z2936 121),(R u93 Z644 93)⟩,⟨(R u65 Z840 65),Z2031,Z3501,(R u65 Z840 65)⟩⟩,⟨⟨(R u100 Z186 100),(R Z1072 u69 69),Z2412,Z3861⟩,⟨Z476,(R u121 Z1270 121),(R u101 Z2742 101),Z476⟩,⟨(R u7 Z713 7),(R (R Z1658 u92 92) u94 94),(R u63 (R u61 Z3225 61) 63),(R u7 Z713 7)⟩,⟨Z879,Z2130,Z3570,Z879⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1135 7),Z2487,(R (R Z4047 u60 60) u124 124)⟩,⟨Z496,(R (R Z1338 u92 92) u122 122),(R u126 Z2794 126),Z496⟩,⟨Z759,(R (R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39) u43 43),Z3335,Z759⟩,⟨Z905,(R u107 Z2219 107),Z3644,Z905⟩⟩,⟨⟨(R u71 Z368 71),Z1191,(R Z2589 u122 122),(R u71 Z368 71)⟩,⟨Z555,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2863,Z555⟩,⟨Z788,(R u37 Z1907 37),Z3405,Z788⟩,⟨Z944,(R u101 Z2304 101),Z3726,Z944⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z952,(R u101 Z2320 101),Z3757⟩,⟨(R u65 Z415 65),Z1197,(R (R Z2615 u49 49) u59 59),(R u65 Z415 65)⟩,⟨(R Z595 u92 92),Z1559,(R Z2881 u64 64),(R Z595 u92 92)⟩,⟨Z796,(R u101 Z1932 101),Z3432,Z796⟩⟩,⟨⟨Z155,(R Z1021 u92 92),Z2370,Z3789⟩,⟨Z455,Z1221,(R u100 Z2676 100),Z455⟩,⟨(R Z675 u30 30),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2944 121),(R Z675 u30 30)⟩,⟨(R u65 Z853 65),(R u100 Z2050 100),Z3515,(R u65 Z853 65)⟩⟩,⟨⟨Z264,(R Z1100 u30 30),Z2444,Z3881⟩,⟨Z481,(R u121 (R u93 Z1279 93) 121),Z2766,Z481⟩,⟨Z728,(R u100 Z1749 100),(R u126 Z3306 126),Z728⟩,⟨Z884,(R (R Z2142 u41 41) u58 58),Z3579,Z884⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u71 Z1165 71),(R u121 Z2529 121),(R (R Z4159 u60 60) u124 124)⟩,⟨Z520,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u126 Z2799 126),Z520⟩,⟨Z769,(R u100 Z1866 100),Z3352,Z769⟩,⟨Z910,Z2236,Z3665,Z910⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z964 u67 67),Z2342,Z3762⟩,⟨(R u65 Z424 65),Z1201,Z2636,(R u65 Z424 65)⟩,⟨Z599,(R u63 Z1571 63),Z2887,Z599⟩,⟨Z801,(R u101 Z1937 101),Z3439,Z801⟩⟩,⟨⟨Z179,(R (R (R Z1049 u5 5) u29 29) u53 53),(R u126 Z2374 126),Z3826⟩,⟨Z459,Z1225,(R u100 Z2685 100),Z459⟩,⟨Z685,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 (R u107 Z3041 107) 121),Z685⟩,⟨Z865,(R u121 (R u107 Z2093 107) 121),Z3545,Z865⟩⟩,⟨⟨Z285,Z1112,(R Z2460 u64 64),Z3886⟩,⟨Z485,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R u126 Z2781 126),Z485⟩,⟨(R u71 Z742 71),(R u100 Z1753 100),Z3319,(R u71 Z742 71)⟩,⟨Z895,(R Z2167 u122 122),Z3616,Z895⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z1172 71),(R (R Z2562 u49 49) u58 58),(R u7 Z340 7)⟩,⟨(R u107 Z526 107),(R Z1389 u92 92),Z2813,(R u107 Z526 107)⟩,⟨Z773,(R u100 Z1870 100),Z3382,Z773⟩,⟨Z921,(R u107 (R u100 Z2254 100) 107),Z3696,Z921⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z991 u28 28),(R u126 Z2358 126),Z3776⟩,⟨Z444,Z1209,Z2644,Z444⟩,⟨(R u93 Z635 93),(R u93 Z1582 93),Z2906,(R u93 Z635 93)⟩,⟨Z806,Z2011,Z3458,Z806⟩⟩,⟨⟨(R u100 Z183 100),(R u93 Z1060 93),(R u63 Z2392 63),Z3830⟩,⟨Z470,Z1233,(R u101 Z2729 101),Z470⟩,⟨(R Z703 u94 94),(R (R Z1655 u92 92) u94 94),(R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126),(R Z703 u94 94)⟩,⟨Z875,(R u121 (R u107 Z2106 107) 121),Z3566,Z875⟩⟩,⟨⟨Z293,(R Z1126 u94 94),Z2473,(R (R Z3996 u60 60) u124 124)⟩,⟨Z490,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u126 Z2790 126),Z490⟩,⟨(R u71 Z749 71),Z1758,Z3327,(R u71 Z749 71)⟩,⟨Z902,(R u107 Z2214 107),Z3620,Z902⟩⟩,⟨⟨Z360,Z1184,(R Z2567 u58 58),Z360⟩,⟨(R u107 Z538 107),Z1393,(R (R Z2856 u103 103) u127 127),(R u107 Z538 107)⟩,⟨Z777,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3388,Z777⟩,⟨Z932,Z2262,Z3712,Z932⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z997,Z2366,Z3783⟩,⟨Z451,Z1215,Z2648,Z451⟩,⟨(R Z647 u69 69),(R u93 Z1591 93),(R u121 Z2937 121),(R Z647 u69 69)⟩,⟨(R u65 Z843 65),(R (R Z2033 u36 36) u39 39),Z3508,(R u65 Z843 65)⟩⟩,⟨⟨(R u100 Z187 100),Z1076,(R u107 Z2421 107),Z3866⟩,⟨Z477,(R u121 Z1271 121),(R u101 Z2745 101),Z477⟩,⟨(R u7 Z716 7),Z1712,(R u63 Z3231 63),(R u7 Z716 7)⟩,⟨Z880,Z2135,Z3572,Z880⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u7 Z1137 7),(R u121 Z2516 121),(R (R Z4076 u60 60) u124 124)⟩,⟨Z499,(R (R Z1339 u94 94) u122 122),Z2795,Z499⟩,⟨Z761,(R u107 (R u100 Z1799 100) 107),Z3337,Z761⟩,⟨Z906,(R u107 Z2220 107),Z3645,Z906⟩⟩,⟨⟨(R u71 Z369 71),Z1193,(R Z2591 u122 122),(R u71 Z369 71)⟩,⟨(R Z569 u28 28),(R (R (R u93 Z1497 93) u94 94) u125 125),Z2865,(R Z569 u28 28)⟩,⟨Z790,(R u37 Z1908 37),Z3422,Z790⟩,⟨Z945,(R u101 Z2307 101),Z3752,Z945⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z954,(R Z2325 u125 125),Z3758⟩,⟨(R u65 Z418 65),Z1198,(R (R Z2616 u49 49) u59 59),(R u65 Z418 65)⟩,⟨(R Z596 u92 92),(R u63 Z1560 63),(R Z2883 u64 64),(R Z596 u92 92)⟩,⟨Z797,(R u101 Z1933 101),Z3433,Z797⟩⟩,⟨⟨Z158,(R Z1022 u92 92),(R u126 Z2371 126),Z3792⟩,⟨Z456,Z1222,Z2677,Z456⟩,⟨(R Z676 u30 30),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R u121 Z2945 121) u122 122) u125 125),(R Z676 u30 30)⟩,⟨(R u65 Z856 65),(R u100 Z2054 100),Z3524,(R u65 Z856 65)⟩⟩,⟨⟨Z267,(R Z1102 u30 30),Z2448,Z3882⟩,⟨Z482,(R u121 (R u93 Z1280 93) 121),Z2769,Z482⟩,⟨(R u71 Z733 71),(R u100 Z1750 100),Z3310,(R u71 Z733 71)⟩,⟨Z891,(R Z2143 u58 58),Z3613,Z891⟩⟩,⟨⟨Z334,(R u71 Z1167 71),(R u121 Z2532 121),(R (R Z4162 u60 60) u124 124)⟩,⟨Z522,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2802,Z522⟩,⟨Z770,(R u100 Z1867 100),Z3353,Z770⟩,⟨Z913,(R (R (R Z2247 u36 36) u43 43) u60 60),Z3670,Z913⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z966 u67 67),Z2344,Z3763⟩,⟨Z436,Z1202,Z2641,Z436⟩,⟨(R (R (R Z625 u5 5) u29 29) u45 45),(R u63 Z1572 63),Z2888,(R (R (R Z625 u5 5) u29 29) u45 45)⟩,⟨Z802,(R u101 Z1939 101),Z3446,Z802⟩⟩,⟨⟨(R u100 Z180 100),(R u93 Z1051 93),(R u126 Z2375 126),Z3827⟩,⟨Z460,Z1226,Z2686,Z460⟩,⟨(R Z699 u94 94),Z1642,(R u126 Z3198 126),(R Z699 u94 94)⟩,⟨Z868,(R u121 Z2096 121),Z3546,Z868⟩⟩,⟨⟨Z287,Z1121,(R Z2461 u64 64),(R (R Z3957 u60 60) u124 124)⟩,⟨Z486,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2783,Z486⟩,⟨(R u71 Z745 71),(R u100 Z1754 100),Z3321,(R u71 Z745 71)⟩,⟨Z897,(R Z2169 u122 122),Z3617,Z897⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z1174 71),(R (R Z2563 u49 49) u58 58),(R u7 Z341 7)⟩,⟨(R u107 Z529 107),(R Z1390 u92 92),(R u63 Z2815 63),(R u107 Z529 107)⟩,⟨Z774,(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u45 45) u53 53),Z3384,Z774⟩,⟨Z922,(R u107 Z2256 107),Z3707,Z922⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z992 u28 28),Z2359,Z3778⟩,⟨Z446,Z1210,Z2645,Z446⟩,⟨(R u93 Z637 93),Z1584,Z2907,(R u93 Z637 93)⟩,⟨Z811,Z2025,Z3460,Z811⟩⟩,⟨⟨Z184,(R u93 Z1064 93),(R (R (R Z2404 u39 39) u43 43) u45 45),Z3832⟩,⟨Z472,(R u121 Z1265 121),(R u101 Z2732 101),Z472⟩,⟨(R Z704 u94 94),(R Z1656 u94 94),(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126),(R Z704 u94 94)⟩,⟨Z876,(R u121 Z2109 121),Z3568,Z876⟩⟩,⟨⟨(R Z295 u69 69),(R Z1127 u94 94),Z2482,(R (R Z4014 u60 60) u124 124)⟩,⟨Z491,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2792,Z491⟩,⟨(R u71 Z751 71),(R Z1763 u97 97),Z3328,(R u71 Z751 71)⟩,⟨Z903,(R u107 Z2217 107),Z3632,Z903⟩⟩,⟨⟨(R u71 Z362 71),Z1186,Z2577,(R u71 Z362 71)⟩,⟨(R Z540 u67 67),(R u93 Z1487 93),(R (R Z2857 u103 103) u127 127),(R Z540 u67 67)⟩,⟨Z785,Z1905,Z3390,Z785⟩,⟨Z935,(R u100 Z2264 100),Z3713,Z935⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1017 u92 92),(R u126 Z2367 126),Z3784⟩,⟨Z452,Z1217,Z2651,Z452⟩,⟨Z652,(R Z1604 u127 127),(R u121 Z2938 121),Z652⟩,⟨(R u65 Z847 65),(R (R Z2034 u36 36) u39 39),Z3509,(R u65 Z847 65)⟩⟩,⟨⟨Z247,(R Z1097 u30 30),(R (R Z2432 u103 103) u127 127),Z3868⟩,⟨Z478,(R u121 (R u93 Z1274 93) 121),(R Z2748 u125 125),Z478⟩,⟨(R u7 Z722 7),Z1729,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u7 Z722 7)⟩,⟨Z881,(R (R Z2138 u41 41) u58 58),Z3574,Z881⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1139 7),(R u121 Z2519 121),(R (R Z4137 u60 60) u124 124)⟩,⟨Z505,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u126 Z2796 126),Z505⟩,⟨Z762,(R u100 Z1847 100),Z3339,Z762⟩,⟨Z907,(R u107 Z2221 107),Z3651,Z907⟩⟩,⟨⟨Z386,Z1194,(R Z2592 u122 122),Z386⟩,⟨(R Z571 u28 28),(R (R (R u93 Z1498 93) u94 94) u125 125),Z2866,(R Z571 u28 28)⟩,⟨Z791,(R u37 Z1909 37),Z3424,Z791⟩,⟨Z947,(R u101 Z2311 101),Z3753,Z947⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
