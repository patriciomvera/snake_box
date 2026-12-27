import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s2480544 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 109962437656616) (lf 286725) (lf 286725)) (lf 100617059377319) (lf 647239) (lf 16040943787)) (node (node (lf 647185) (lf 117661166649416) (lf 647185) (lf 647185)) (lf 8781505959783715651750) (lf 9076798002144061472918) (lf 2056419)) (node (lf 118209782145171) (lf 12953575583) (lf 121510330736797) (lf 3285391)) (node (lf 14966579351) (lf 98531217785703672605851654) (lf 486445941139456068) (lf 11274616839))) (node (node (node (lf 2483200005) (lf 14228553812) (lf 2483200005) (lf 2483200005)) (lf 468400752277372936) (lf 15101206729) (lf 69826438324271)) (node (node (lf 2214731789) (lf 17047347326) (lf 2214731789) (lf 2214731789)) (lf 134152768102564) (lf 5973385289) (lf 7986798647)) (node (lf 119307817394327) (lf 106115691389089) (lf 140202833862871) (lf 3326231)) (node (lf 123705863938201) (lf 119310502125765) (lf 61029942616135) (lf 14227767303))) (node (node (node (lf 1630343) (lf 126456051843126) (lf 1630343) (lf 1630343)) (lf 1342130966160039970) (lf 14698569875) (lf 16040960177)) (node (lf 11879587985) (lf 105015642742935) (lf 123709622395033) (lf 2089211)) (node (lf 14698127515) (lf 680003) (lf 436899747296051232) (lf 3342661)) (node (lf 15235113123) (lf 12175328519692063703106) (lf 9076870067985174806694) (lf 12886147096))) (node (node (node (lf 110512261111941) (lf 1597519) (lf 110512261111941) (lf 110512261111941)) (lf 3288719399) (lf 1098999269653364932) (lf 974947)) (node (lf 30238247673875) (lf 864792845495992488) (lf 16846119067) (lf 140203773386943)) (node (lf 4228128799) (lf 97926681115943859833552900) (lf 9445746396616225063072) (lf 3277151)) (node (lf 125906229436549) (lf 7315497029) (lf 15638257833) (lf 1278019)))) (node (node (node (node (lf 1335429) (lf 117659019165736) (lf 1335429) (lf 1335429)) (lf 127005875298467) (lf 1695943) (lf 1941613)) (node (node (lf 9961593105864873607174) (lf 139651399532616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783081) (lf 48934106603593) (lf 16443547861)) (node (lf 7896026205551489900678) (lf 140200686117047) (lf 53332690034775) (lf 3211529)) (node (lf 53328528793625) (lf 8486430125394151096454) (lf 486445941139210276) (lf 12214255623))) (node (node (node (lf 13221568645) (lf 15436513382) (lf 13221568645) (lf 13221568645)) (lf 128104447402149) (lf 8265082710607389065360) (lf 16040943847)) (node (node (lf 5435957257) (lf 126458065109076) (lf 5435957257) (lf 5435957257)) (lf 1499191) (lf 53332287234073) (lf 17114783927)) (node (lf 972865490711134344) (lf 106115288670369) (lf 9371954918371161194702) (lf 3277089)) (node (lf 106113677861009) (lf 128107132035269) (lf 61029808136231) (lf 15033171975))) (node (node (node (lf 40134925950981) (lf 13423345736) (lf 40134925950981) (lf 40134925950981)) (lf 15771984035) (lf 46734814781461) (lf 16040730801)) (node (lf 1543675923) (lf 1107986675685179542) (lf 1008925627905540248) (lf 893021)) (node (lf 14698111123) (lf 1728707) (lf 141302345490649) (lf 3162443)) (node (lf 55528088969251) (lf 1925325) (lf 57731273498665) (lf 10201194520))) (node (node (node (lf 110512261243017) (lf 14362894422) (lf 110512261243017) (lf 110512261243017)) (lf 4228243495) (lf 47834326425623) (lf 1007667)) (node (lf 47832447000599) (lf 12819194011) (lf 6510321755) (lf 9445881521099197104318)) (node (lf 4228112407) (lf 125908377215173) (lf 6778806307) (lf 3211631)) (node (lf 30239321546787) (lf 14832771277) (lf 128108474212521) (lf 1695900)))) (node (node (node (node (lf 1335443) (lf 139649252048936) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 53331750395977) (lf 7315693645)) (node (node (lf 1695889) (lf 14362992726) (lf 1695889) (lf 1695889)) (lf 12953460905) (lf 6510288983) (lf 1040503)) (node (lf 13745439023113) (lf 12819292319) (lf 69825498701855) (lf 3260687)) (node (lf 88521357631641) (lf 40136939708425) (lf 130307497435301) (lf 1597447))) (node (node (node (lf 1105927) (lf 13087719478) (lf 1105927) (lf 1105927)) (lf 6789194545579406164104) (lf 5704933395) (lf 16040911023)) (node (node (lf 2951695242168969035784) (lf 126458199326806) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 34638307581975) (lf 119311441764553) (lf 2056315)) (node (lf 972878685320454280) (lf 1153027620231119024) (lf 1843297) (lf 3309863)) (node (lf 8264866511433774596240) (lf 7969930299079227113608) (lf 4353927054535982366758) (lf 15435874311))) (node (node (node (lf 40134926082057) (lf 14362869846) (lf 40134926082057) (lf 40134926082057)) (lf 401421) (lf 396363501956268052) (lf 15638077617)) (node (lf 10403111059) (lf 101717107974297) (lf 14967087323) (lf 69826438225983)) (node (lf 87971467575436) (lf 55530505183301) (lf 123709890961617) (lf 3293515)) (node (lf 55528088969221) (lf 1925315) (lf 7047258185) (lf 123155503644696))) (node (node (node (lf 7379454317793297612932) (lf 15302418532) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879702695) (lf 4353827965996922093590) (lf 549504032302579762)) (node (lf 84023517546408279781031942) (lf 16778608794) (lf 6241820749) (lf 17249067201)) (node (lf 10805829787) (lf 125908377182341) (lf 15504023779) (lf 3342703)) (node (lf 56628540153895) (lf 15906480325) (lf 7449976939) (lf 15302099044)))) (node (node (node (node (lf 1089541) (lf 1597620) (lf 1089541) (lf 1089541)) (lf 216195324652584968) (lf 12396644407632502292496) (lf 15906676941)) (node (node (lf 1695903) (lf 15302516836) (lf 1695903) (lf 1695903)) (lf 3691405347) (lf 5973401625) (lf 8523800679)) (node (lf 396330512580509704) (lf 140200551833775) (lf 105785658223678075989245982) (lf 3277077)) (node (lf 123705863954585) (lf 3837319124235667931144) (lf 9003056068993060733092) (lf 13422878792))) (node (node (node (lf 581639) (lf 116560447045686) (lf 581639) (lf 581639)) (lf 8560118009301034123400) (lf 14698586323) (lf 9372022478413690945710)) (node (node (lf 14026940557) (lf 139653010145376) (lf 14026940557) (lf 14026940557)) (lf 531454995955236886) (lf 119311441666201) (lf 8523833451)) (node (lf 10671595675) (lf 1153027619828400288) (lf 53332555735073) (lf 3277119)) (node (lf 11208532131) (lf 8560262142083443753096) (lf 9076870068535266394278) (lf 10470227992))) (node (node (node (lf 84122371432581) (lf 17047224446) (lf 84122371432581) (lf 84122371432581)) (lf 7315169293) (lf 9003002018649834406084) (lf 1153052362329948336)) (node (lf 46730922074117) (lf 106115288703145) (lf 14967070931) (lf 572024230268092478)) (node (lf 120956816408716) (lf 55531042086981) (lf 8302034753247350751392) (lf 3342673)) (node (lf 125906229436579) (lf 5436448837) (lf 15638257893) (lf 11275567144))) (node (node (node (lf 112710479093893) (lf 17047249022) (lf 112710479093893) (lf 112710479093893)) (lf 12819226795) (lf 9076798002144061571270) (lf 2007251)) (node (lf 118208171548823) (lf 69823216672799) (lf 121510733455517) (lf 3195139)) (node (lf 10671579287) (lf 8412670172895966150788) (lf 15504007331) (lf 10200743943)) (node (lf 88859811084653856798556166) (lf 15906480269) (lf 16040960235) (lf 100066832859176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11274936360) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 778319) (lf 15772442795)) (node (node (lf 385055) (lf 123158724870216) (lf 385055) (lf 385055)) (lf 1450033) (lf 9076798001593970114710) (lf 2056403)) (node (lf 118209782210711) (lf 17114341567) (lf 1008927827197329612) (lf 3326211)) (node (lf 14966841503) (lf 98531217821735768159698950) (lf 486445941139456036) (lf 11275395112))) (node (node (node (lf 4630683653) (lf 14362771542) (lf 4630683653) (lf 4630683653)) (lf 468400752277356552) (lf 123709085524113) (lf 69826438291503)) (node (node (lf 5435957261) (lf 117661971955796) (lf 5435957261) (lf 5435957261)) (lf 16376070325) (lf 48933972287513) (lf 7986667575)) (node (lf 119309428007063) (lf 141300197744825) (lf 123710025162911) (lf 3277083)) (node (lf 106113677893777) (lf 128106595147973) (lf 57731273252903) (lf 14228185172))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (lf 11745452195) (lf 1744981) (lf 17248936169)) (node (lf 14027202705) (lf 855785096552431766) (lf 1008925627905638600) (lf 2056427)) (node (lf 10671579283) (lf 811075) (lf 123710025212121) (lf 3211591)) (node (lf 1017906985415508131) (lf 1695949) (lf 1908841) (lf 10201096216))) (node (node (node (lf 92919001391241) (lf 14227767363) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 1098999269854716100) (lf 974899)) (node (lf 47830433718291) (lf 833265998702641304) (lf 9224371956933029675162) (lf 9445881521099734106334)) (node (lf 6375612447) (lf 117111747322053) (lf 1859683) (lf 3318163)) (node (lf 810740302977712260) (lf 7315628109) (lf 128108608430249) (lf 1597596)))) (node (node (node (node (lf 1597573) (lf 123156577386536) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 1827023) (lf 7315742821)) (node (node (lf 1187975) (lf 14227767375) (lf 1187975) (lf 1187975)) (lf 11879702697) (lf 5973401685) (lf 16443547829)) (node (lf 7896026205551422750854) (lf 140200686117039) (lf 69825498701915) (lf 3162383)) (node (lf 53328528744465) (lf 8486466157489704943750) (lf 130307497681093) (lf 12214919222))) (node (node (node (lf 11074117765) (lf 17047126142) (lf 11074117765) (lf 11074117765)) (lf 97318121824393) (lf 1728595) (lf 17114718443)) (node (node (lf 3288604689) (lf 139652204838996) (lf 3288604689) (lf 3288604689)) (lf 34638307680295) (lf 6510288921) (lf 16577781975)) (node (lf 972878685320454294) (lf 141300197695665) (lf 8265145767599913156766) (lf 3326241)) (node (lf 123705863905425) (lf 128107668906181) (lf 4353927054535982596166) (lf 15033491552))) (node (node (node (lf 22541666230281) (lf 1572943) (lf 22541666230281) (lf 22541666230281)) (lf 128654538793122) (lf 51132995510293) (lf 17248919785)) (node (lf 3422724115) (lf 1107989974220062870) (lf 1008925627771322520) (lf 8188166236)) (node (lf 981871590655615122) (lf 1859779) (lf 123710025179297) (lf 3195211)) (node (lf 6778298403) (lf 1794255) (lf 7047274569) (lf 13892780056))) (node (node (node (lf 6198790635083801870468) (lf 15033172035) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468967) (lf 52232641372183) (lf 811091)) (node (lf 47832446984211) (lf 12752076954) (lf 6241869909) (lf 9445881518900173848766)) (node (lf 6375596055) (lf 117111478853765) (lf 7181492323) (lf 3244399)) (node (lf 56627600613411) (lf 15906513101) (lf 15638012073) (lf 14228357204)))) (node (node (node (node (lf 1597587) (lf 12215287862) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 53331750395921) (lf 893029)) (node (node (lf 1302663) (lf 15033172047) (lf 1302663) (lf 1302663)) (lf 11879653521) (lf 53332287348761) (lf 974951)) (node (lf 18143619768329) (lf 17114325175) (lf 69825364451415) (lf 3293455)) (node (lf 106113677910173) (lf 44535120453641) (lf 9003074085041039229124) (lf 1105987))) (node (node (node (lf 73735) (lf 109963377180726) (lf 73735) (lf 73735)) (lf 8560118009301034123428) (lf 6107619411) (lf 17114718383)) (node (node (lf 9731940489) (lf 139652339056726) (lf 9731940489) (lf 9731940489)) (lf 279253416822489110) (lf 119311441764505) (lf 1040507)) (node (lf 1269787) (lf 1153027620231119008) (lf 53332690051153) (lf 3326247)) (node (lf 2617548835) (lf 8560226109437932765320) (lf 135805324288167) (lf 15436144742))) (node (node (node (lf 79790579942186610048679940) (lf 15033958496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 892977) (lf 414379549934518292) (lf 1153052362330144976)) (node (lf 14161240211) (lf 106115288719529) (lf 14832853203) (lf 572024230805094494)) (node (lf 990879889489084556) (lf 55531042054213) (lf 141302345474257) (lf 3342667)) (node (lf 6778298373) (lf 1925339) (lf 7047258153) (lf 125354526933016))) (node (node (node (lf 1155085) (lf 15435874371) (lf 1155085) (lf 1155085)) (lf 12819243183) (lf 4353854988144777674774) (lf 2023669)) (node (lf 100615582834835) (lf 137451705548954) (lf 12839366271999406669900) (lf 141304358772929)) (node (lf 10805829783) (lf 8412670172896167502018) (lf 15772459235) (lf 3252619)) (node (lf 30239724199971) (lf 13758931085) (lf 7449960547) (lf 15436316774)))) (node (node (node (node (lf 1409359877) (lf 13423247432) (lf 1409359877) (lf 1409359877)) (lf 468400752277372964) (lf 123709085556937) (lf 130307833233612)) (node (node (lf 1695919) (lf 15435874383) (lf 1695919) (lf 1695919)) (lf 3691405331) (lf 53332287332425) (lf 8523800663)) (node (lf 396334361072549896) (lf 140200551833759) (lf 123710025195735) (lf 3211543)) (node (lf 123708011454623) (lf 3837319128084159971336) (lf 9003074083391570215076) (lf 1695751))) (node (node (node (lf 1122439) (lf 117659958689846) (lf 1122439) (lf 1122439)) (lf 8560118009301034107016) (lf 14295916691) (lf 16040960233)) (node (node (lf 10805715081) (lf 126459138850916) (lf 10805715081) (lf 10805715081)) (lf 531458844581478422) (lf 123709622493385) (lf 8523833435)) (node (lf 120407194837147) (lf 1597507) (lf 436900847076180048) (lf 3350935)) (node (lf 11476967587) (lf 647245) (lf 8781695141208057757862) (lf 92369177608216))) (node (node (node (lf 92918464454789) (lf 13422362691) (lf 92918464454789) (lf 92918464454789)) (lf 892941) (lf 990910679573217476) (lf 1153052362061512880)) (node (lf 1243006692703223812) (lf 106115288703129) (lf 16846151899) (lf 572022031244836926)) (node (lf 120957017759884) (lf 55531042021381) (lf 9445746397716005191840) (lf 3277149)) (node (lf 99517145063557) (lf 6241787981) (lf 128108608659657) (lf 1474716))) (node (node (node (lf 112159850864772) (lf 13422420040) (lf 112159850864772) (lf 112159850864772)) (lf 16040452267) (lf 8191327264458147414166) (lf 2056439)) (node (lf 118209782161559) (lf 1432213954964602910) (lf 123709890928845) (lf 3227907)) (node (lf 12819095707) (lf 1630279) (lf 15772442787) (lf 10201653272)) (node (lf 96218610196643) (lf 8707854109071898083468) (lf 15906726115) (lf 12886278184))))) (node (node (node (node (node (lf 1106053) (lf 13892911144) (lf 1106053) (lf 1106053)) (lf 127005875314855) (lf 909391) (lf 16846250155)) (node (node (lf 647199) (lf 125357748158536) (lf 647199) (lf 647199)) (lf 3288719401) (lf 1777753) (lf 1859795)) (node (lf 6715326495144419672198) (lf 106115691372719) (lf 995415378645057692) (lf 3350935)) (node (lf 8191210140627843104918) (lf 127008023060679) (lf 468429893160960036) (lf 1474567))) (node (node (node (lf 4630814725) (lf 15033860192) (lf 4630814725) (lf 4630814725)) (lf 97318121824421) (lf 14027399313) (lf 13503516619794991923246)) (node (node (lf 2214731785) (lf 123159530176596) (lf 2214731785) (lf 2214731785)) (lf 134152768102564) (lf 5973385241) (lf 17114783975)) (node (lf 119309428072601) (lf 141300197744817) (lf 140202833862815) (lf 3178785)) (node (lf 123705863938193) (lf 110514274869385) (lf 61029808365639) (lf 14362001415))) (node (node (node (lf 22541666164741) (lf 1572931) (lf 22541666164741) (lf 22541666164741)) (lf 129204361715875) (lf 51132995625029) (lf 16040927441)) (node (lf 7674638256168252833928) (lf 1107989974287311014) (lf 1008925627905638552) (lf 2056411)) (node (lf 120407194820755) (lf 1614019) (lf 123710025212113) (lf 3227975)) (node (lf 1351717) (lf 1679555) (lf 7047274597) (lf 13087473688))) (node (node (node (lf 110511187435657) (lf 14228676692) (lf 110511187435657) (lf 110511187435657)) (lf 7449485359) (lf 1761367) (lf 1007715)) (node (lf 30238650343447) (lf 864792845495894168) (lf 1810525) (lf 9445881521099734106302)) (node (lf 2080595991) (lf 125907840344261) (lf 6913040483) (lf 3342687)) (node (lf 1026913085091496068) (lf 3984911095072614285324) (lf 15638241481) (lf 13423050824)))) (node (node (node (node (lf 1204359) (lf 125355600674856) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 1958095) (lf 7315742821)) (node (node (lf 1302673) (lf 14228774996) (lf 1302673) (lf 1302673)) (lf 12953460911) (lf 48934106603545) (lf 16443416757)) (node (lf 1253401) (lf 140200686117023) (lf 69825498701911) (lf 3211535)) (node (lf 1297054836638023696) (lf 1646665) (lf 130307766132901) (lf 1572871))) (node (node (node (lf 13221601413) (lf 12886392886) (lf 13221601413) (lf 13221601413)) (lf 97318121808009) (lf 5839167571) (lf 16040943791)) (node (node (lf 5436088337) (lf 123159664394326) (lf 5436088337) (lf 5436088337)) (lf 34638307680279) (lf 5973286937) (lf 16577781943)) (node (lf 972878684850667656) (lf 141300197695649) (lf 9371954918371161129118) (lf 3211559)) (node (lf 123708011454617) (lf 128107668971721) (lf 4353927054535982596134) (lf 15301640199))) (node (node (node (lf 40133852274697) (lf 1695936) (lf 40133852274697) (lf 40133852274697)) (lf 352293) (lf 414379549934633028) (lf 15906709681)) (node (lf 5570207763) (lf 106115288719541) (lf 6376104027) (lf 2089087)) (node (lf 88521223397517) (lf 1613893) (lf 123710025113761) (lf 3244363)) (node (lf 2751766533) (lf 1925327) (lf 7047274537) (lf 116558433779736))) (node (node (node (lf 7379382255801213173892) (lf 15033983072) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449600047) (lf 4353854988144777773126) (lf 811059)) (node (lf 47832447049751) (lf 16778772650) (lf 6510321749) (lf 9408965512754617893054)) (node (lf 6375858207) (lf 125907571875973) (lf 6913024035) (lf 3285391)) (node (lf 30239724216359) (lf 14027432077) (lf 1049465172316979368) (lf 14362574934)))) (node (node (node (node (lf 1597603) (lf 1573044) (lf 1597603) (lf 1597603)) (lf 26940786663433) (lf 53331750363153) (lf 893005)) (node (node (lf 1433735) (lf 15034081376) (lf 1433735) (lf 1433735)) (lf 12953460881) (lf 5973401673) (lf 974935)) (node (lf 18143619751945) (lf 17114325167) (lf 69825364418591) (lf 3326223)) (node (lf 123705863954589) (lf 3837319128084159971396) (lf 9003074085041039229092) (lf 1597575))) (node (node (node (lf 188423) (lf 12214460470) (lf 188423) (lf 188423)) (lf 8560081976655523119240) (lf 5839151123) (lf 140203773485287)) (node (node (lf 10805715085) (lf 125359358771296) (lf 10805715085) (lf 10805715085)) (lf 531458844581576742) (lf 123709622509769) (lf 1007723)) (node (lf 155033153003538) (lf 1153027620231053472) (lf 53332690051105) (lf 3309867)) (node (lf 6644097059) (lf 8560262138234951729288) (lf 135805726941351) (lf 17046683655))) (node (node (node (lf 79791760533807327459983364) (lf 15302393956) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 303117) (lf 119311307530437) (lf 1153052362330144944)) (node (lf 115459056910483) (lf 106115288719513) (lf 16846135515) (lf 572024230805094462)) (node (lf 120957017759898) (lf 46734143692805) (lf 141302345441441) (lf 3178833)) (node (lf 99517145063587) (lf 1053962173398220994) (lf 57731139051561) (lf 126454038577176))) (node (node (node (lf 86321394720901) (lf 15436636262) (lf 86321394720901) (lf 86321394720901)) (lf 16040468655) (lf 122610110882003) (lf 2056437)) (node (lf 118207768879251) (lf 1564735) (lf 123709890978005) (lf 17248821441)) (node (lf 12819112095) (lf 7822338331541218279556) (lf 15369789603) (lf 3187075)) (node (lf 56628540137507) (lf 15906611405) (lf 7449960491) (lf 17046929534)))) (node (node (node (node (lf 2483101701) (lf 1474639) (lf 2483101701) (lf 2483101701)) (lf 3837138962656239321096) (lf 14027432137) (lf 1957999)) (node (node (lf 927837191354318982) (lf 15436734566) (lf 927837191354318982) (lf 927837191354318982)) (lf 134702591025317) (lf 6510288981) (lf 8523800631)) (node (lf 396334361072533512) (lf 9371810785588483047582) (lf 140202833862875) (lf 3227927)) (node (lf 88521223381137) (lf 3837319128084159954952) (lf 9003074085041038983332) (lf 1105999))) (node (node (node (lf 1237127) (lf 123157516910646) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 14698602707) (lf 17248936173)) (node (node (lf 11879456905) (lf 139653278580836) (lf 11879456905) (lf 11879456905)) (lf 105015777091735) (lf 123709622493337) (lf 17114816747)) (node (lf 10537361555) (lf 565315) (lf 436900847076180000) (lf 3178821)) (node (lf 15235063971) (lf 745551) (lf 9076843046387410583718) (lf 12080840728))) (node (node (node (lf 92919001325701) (lf 13423370312) (lf 92919001325701) (lf 92919001325701)) (lf 486415150853947404) (lf 1098999269854716114) (lf 1153051262549885104)) (node (lf 1243039678052057092) (lf 101716973658265) (lf 14967070875) (lf 141304358756543)) (node (lf 1302559) (lf 97926090784102505085681668) (lf 9445746397716005126304) (lf 3211615)) (node (lf 125906229469349) (lf 7315529805) (lf 128108608659625) (lf 12215091254))) (node (node (node (lf 112160656171140) (lf 13893173320) (lf 112160656171140) (lf 112160656171140)) (lf 12819226791) (lf 9076798002144061571222) (lf 2023651)) (node (lf 100615985488019) (lf 12953575607) (lf 123709890928797) (lf 3252619)) (node (lf 14966579355) (lf 56630687899719) (lf 1876069) (lf 1277959)) (node (lf 100616656707747) (lf 1695823) (lf 16846266603) (lf 11274838056))))) (node (node (node (node (node (lf 1204357) (lf 116559507521576) (lf 1204357) (lf 1204357)) (lf 127005338427555) (lf 1712335) (lf 9224444023324234498218)) (node (node (lf 647215) (lf 126457259802696) (lf 647215) (lf 647215)) (lf 3288670225) (lf 53332287348821) (lf 1126035163149254866)) (node (lf 7895918115861830975622) (lf 106115691372703) (lf 1826911) (lf 3178761)) (node (lf 1318945) (lf 7896134315035445444742) (lf 486444291670442020) (lf 1474695))) (node (node (node (lf 11074084997) (lf 15302295652) (lf 11074084997) (lf 11074084997)) (lf 92919941079177) (lf 15101206673) (lf 13503584176538449985582)) (node (node (lf 3288473609) (lf 125358553464916) (lf 3288473609) (lf 3288473609)) (lf 16376045732) (lf 6510288969) (lf 17114783959)) (node (lf 828750302635278472) (lf 141300197744801) (lf 140202699612375) (lf 3244321)) (node (lf 123708011454621) (lf 128107668906183) (lf 56631493189671) (lf 14362402902))) (node (node (node (lf 40133852209157) (lf 1597632) (lf 40133852209157) (lf 40133852209157)) (lf 15772016811) (lf 51132995624981) (lf 16040927409)) (node (lf 1204243) (lf 1107989974287310998) (lf 977398781112287384) (lf 1007725)) (node (lf 14698143899) (lf 1630403) (lf 123710025212065) (lf 3342663)) (node (lf 2751766563) (lf 1794253) (lf 57731273498697) (lf 109961363914776))) (node (node (node (lf 110512261177481) (lf 14362001475) (lf 110512261177481) (lf 110512261177481)) (lf 7449468971) (lf 52232641470535) (lf 1007699)) (node (lf 47830836387863) (lf 864792845361676440) (lf 53332555817045) (lf 9445881521099733975230)) (node (lf 6375596059) (lf 112713432342661) (lf 7181475939) (lf 3195235)) (node (lf 1368103) (lf 14027432133) (lf 15638241449) (lf 1278031)))) (node (node (node (node (lf 1335431) (lf 126455112319016) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 1712209) (lf 893035)) (node (node (lf 1433745) (lf 14362001487) (lf 1433745) (lf 1433745)) (lf 106114751733905) (lf 53332287348809) (lf 2023543)) (node (lf 18143619768341) (lf 12819292335) (lf 53332690001951) (lf 3244303)) (node (lf 1297089471455674384) (lf 44535120453701) (lf 128108474179749) (lf 1572999))) (node (node (node (lf 13221798021) (lf 12214362166) (lf 13221798021) (lf 13221798021)) (lf 101716705222793) (lf 6107603027) (lf 17114718439)) (node (node (lf 5436219409) (lf 125358687682646) (lf 5436219409) (lf 5436219409)) (lf 30239992635415) (lf 123709622509781) (lf 16577650871)) (node (lf 7969822190145161576584) (lf 869299194036617376) (lf 9371950412022486253726) (lf 3227943)) (node (lf 123708011454609) (lf 8560262142083443769540) (lf 4353900032388126785574) (lf 15301927012))) (node (node (node (lf 40134926016521) (lf 14228652116) (lf 40134926016521) (lf 40134926016521)) (lf 401445) (lf 414379549934632980) (lf 17248886961)) (node (lf 3025491222364862709779) (lf 101717107974313) (lf 4501428942933745877018) (lf 69827243663423)) (node (lf 121506840682651) (lf 46734412161093) (lf 141302345490593) (lf 3260747)) (node (lf 6778331173) (lf 1794243) (lf 57731273269289) (lf 117657945423896))) (node (node (node (lf 7379454313395251101828) (lf 15301640259) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702699) (lf 4353854988144777773078) (lf 679987)) (node (lf 84023517438318590189256710) (lf 16778772634) (lf 6510321741) (lf 17249067233)) (node (lf 3468267126628559306774) (lf 125908377247941) (lf 106993846205060452603936802) (lf 3309935)) (node (lf 56628003282983) (lf 14832738501) (lf 1925227) (lf 15033663584)))) (node (node (node (node (lf 873787397950718084) (lf 1474627) (lf 873787397950718084) (lf 873787397950718084)) (lf 57727112241161) (lf 12396576851988690042896) (lf 15906726117)) (node (node (lf 1433759) (lf 15301640271) (lf 1433759) (lf 1433759)) (lf 864788446912512144) (lf 48934106505241) (lf 974903)) (node (lf 396334361072549908) (lf 17114325151) (lf 105784551419033653416149022) (lf 3195157)) (node (lf 106113677910169) (lf 3246987285079943315464) (lf 8707908163813707907236) (lf 13422362631))) (node (node (node (lf 319495) (lf 13893025846) (lf 319495) (lf 319495)) (lf 8560118005452542083208) (lf 14430150867) (lf 140203773452463)) (node (node (lf 11879456909) (lf 126458870415456) (lf 11879456909) (lf 11879456909)) (lf 531458844581576726) (lf 123709622509721) (lf 1007707)) (node (lf 155037179559963) (lf 9445602264933327044768) (lf 53332689952801) (lf 3211583)) (node (lf 3615787041520735256611) (lf 8560262142083443769480) (lf 9076870068535266394310) (lf 17046757502))) (node (node (node (lf 79791760605864921497911300) (lf 15436611686) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 892965) (lf 121510330785989) (lf 1071986469257216176)) (node (lf 46730922074131) (lf 101717107875993) (lf 14832853147) (lf 572024230804963390)) (node (lf 990879889489084556) (lf 55530236715013) (lf 9445746397716005191888) (lf 3211601)) (node (lf 125905424130211) (lf 1679437) (lf 7047028777) (lf 139648178307096))) (node (node (node (lf 112710479126669) (lf 17046683715) (lf 112710479126669) (lf 112710479126669)) (lf 11745452199) (lf 122610110881991) (lf 2007267)) (node (lf 100615985504407) (lf 69823216672815) (lf 123709890977949) (lf 3187075)) (node (lf 14966595743) (lf 8412634141899923931268) (lf 15772475619) (lf 3219847)) (node (lf 56628540203047) (lf 14832738445) (lf 4501501009324950700074) (lf 12080971816)))) (node (node (node (node (lf 4630585349) (lf 1695924) (lf 4630585349) (lf 4630585349)) (lf 468396903785332744) (lf 15101206733) (lf 69826438324327)) (node (node (lf 1187857) (lf 17046683727) (lf 1187857) (lf 1187857)) (lf 12349513892) (lf 53332287332377) (lf 7986798679)) (node (lf 88520954929289) (lf 106115691389105) (lf 123710025195679) (lf 3277079)) (node (lf 106113677893785) (lf 114912455614661) (lf 1892455) (lf 1695879))) (node (node (node (lf 1368199) (lf 125356540198966) (lf 1368199) (lf 1368199)) (lf 7181000739) (lf 14430134419) (lf 16040960209)) (node (node (lf 14026940553) (lf 139653412798566) (lf 14026940553) (lf 14026940553)) (lf 135802505339063) (lf 119311307448473) (lf 17114816731)) (node (lf 120407060603027) (lf 581699) (lf 436900846807679008) (lf 3227973)) (node (lf 11476983971) (lf 876623) (lf 9076870068535266164902) (lf 100065759117336))) (node (node (node (lf 110511187370117) (lf 1695811) (lf 110511187370117) (lf 110511187370117)) (lf 1433647) (lf 1098997070630109380) (lf 1007735)) (node (lf 1237015) (lf 106115288604825) (lf 14698569883) (lf 140204578824415)) (node (lf 2214846487) (lf 97926681079912863791333380) (lf 9445746397715736690848) (lf 3244383)) (node (lf 125905424130181) (lf 6241755205) (lf 15638257865) (lf 1573020))) (node (node (node (lf 253969) (lf 116561655005256) (lf 253969) (lf 253969)) (lf 16040452263) (lf 9076770979996205891734) (lf 2023635)) (node (lf 118208171532435) (lf 12953575599) (lf 123709890863261) (lf 3260675)) (node (lf 12819095703) (lf 98530627489893313900199942) (lf 59930162520133) (lf 1278087)) (node (lf 127004935774371) (lf 663631) (lf 15906726059) (lf 13087604776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f3a460c36908b1 0xada461c4910956 0x11c2462c46f0cde 0x231e35180e90926) (w 0x7c42d6866d0569 0xf461e880169193 0x8e2465c1bb0496 0x272466c5e1040a)) (q (w 0x1c0a467c1a5032a 0x1d32381c0030e0a 0xc1e086fb0ee6 0x120a469c35911a3) (w 0x1bf437d48d5887a 0x1ddc38646fb8006 0x1bf600180890df2 0x235e003801103c9))) (q (q (w 0xa4c11d80bf0cb9 0x73c2c148d98bce 0x157246ec56511b7 0x1a8446448df884e) (w 0x2386141865c9193 0x272471c1f10569 0x842472c19b035e 0x1c1438a48e7837e)) (q (w 0x1c563a387058112 0x1a842d6866d0571 0x23ae09c82ee91d3 0x190410d81c50b29) (w 0x221a323c2830c8e 0x10ec22e48ed8b9a 0x23c621b847891df 0x16b2479c4991101)))) (q (q (q (w 0x5ec27148f583e2 0x23e628386d291ef 0x23ee0bc80d10209 0x23f60f885cd0435) (w 0x11fa47fc37108c1 0x13f422e4901886e 0x1a1422a85989207 0x24161a6845e88ab)) (q (w 0x241e38687770e95 0x52a484c0890782 0x15ec343490b82fa 0xb6c16e87fa921b) (w 0x24462f28826921f 0x272489c43b01a9 0x116248ac7a3111a 0x17142c249178d0a))) (q (q (w 0x219400b49198aca 0xb7416f881490cb 0x24761c285bc9237 0x114248fc1bb03c9) (w 0x117a490c48b085a 0x6b409449238d0a 0x249e21c845c924b 0xa82494c30305dd)) (q (w 0xa2404e492b83aa 0xa241008238925b 0x24c618282c2925f 0x9cc499c1750139) (w 0x24c61008930926b 0x1b9249bc3010139 0x166249cc3090d52 0x215249dc68906d2))))) (q (q (q (q (w 0xbba49ec8571232 0x2506163893f8cf6 0x11fa4a1c43b08bd 0x164a4a2c3850d56) (w 0x1a9c23f49478ae2 0x9e404e4949886e 0x253617a82ee9297 0x2724a7c28b0471)) (q (w 0xbf416349518402 0x8e40dc823a92a7 0xc2c186809c92ab 0x2566342845c92af) (w 0x252a4adc5630b09 0x252e17782f102ea 0x143436b495d82e2 0x24de17f893692bf))) (q (q (w 0x258629086a70dcd 0x258e18a83170139 0xa924b2c6a9058d 0x1d2c1e0496783ba) (w 0x25ae2ba859492d3 0xb1a4b6c677054d 0xda42c9496f8d5e 0x25ce13e823892e3)) (q (w 0x25d609c831105dd 0x6860cf81a110a5 0x25de319828b0cb5 0x25e633186690dad) (w 0x197e36d865f0db1 0x1b661cc80a90729 0x14b236dc42d08dd 0x16024bdc17d09ba)))) (q (q (q (w 0x16f24bec5f10be6 0x25fe1c289450d0a 0x11fa4c0c5650b05 0xf024c1c0fb070a) (w 0x27237bc6f70e92 0x2723a4c0c104ea 0xa3404e4985884a 0x1a043724987852a)) (q (w 0x262e2b985929313 0xa2c04e498d8c2e 0x26460eb8594931f 0x16da4c9c0f70139) (w 0x16624cac6290aee 0x265e34481df06e2 0x15c41b485db0b31 0x266e1b784589333))) (q (q (w 0x26760bb80c10139 0x1ce24cfc1df046d 0xa824d0c7110eda 0xcda4d1c68b05b6) (w 0x26960d4828f05be 0xbba4d3c4d70295 0x173c10f49a985fa 0x5e40a549ab83e2)) (q (w 0x26b617682eb0d8a 0x26be2e481f10435 0x26c601a80370571 0x16f2471c6a111c5) (w 0x15c435583850bb6 0x26d607d82c89367 0xdd24dbc0fb0255 0x16542cc83f10052)))))) (q (q (q (q (q (w 0x265e4cb81df046e 0x26462b885dd1321 0x16624dcc6650b05 0x12b408c49bb86da) (w 0x12c422c49bd80a2 0x26fe341867506c6 0x1c061e087010e9d 0x734111474f8eb6)) (q (w 0x270608f82308eb7 0x4724e1c5dd0b29 0x271e25189c580a2 0x114a4e4c0fb058d) (w 0x114224dc49b06a6 0x45a4e5c5850cd6 0x15942c049cd8a6a 0x2746216844c939f))) (q (q (w 0x210a3a6c74d0781 0x40416449d38d2e 0x275e2ec859493ab 0x27660ee82d90541) (w 0xb124edc42d089d 0x15942d549dd840a 0x1c36386808893bf 0xada4f0c37d0b5d)) (q (w 0x273a4f1c0e90d46 0x38437e49cf86a6 0x1a2c4ec49e581ca 0x279e333844e93b3) (w 0x23424f4c4ed089d 0x118a4f5c56b0ada 0xa9222dc45b0cf2 0x184c46e44638d1a)))) (q (q (q (w 0x27be34582a693db 0xa9a4f8c6850b81 0x1b0c4d449f38d1a 0x27de30e865a93eb) (w 0xb24163827d1265 0x27e620a839a9267 0x27ee21b84b108b9 0xf024fec43708bd)) (q (w 0xb6414f47538ea6 0x116c21b84c893ff 0x241c0444a0188c2 0x24c61698930920f) (w 0x54426983f70a05 0x18bc2db4a0382aa 0x38408c4a058d4a 0x28260348238940f))) (q (q (w 0x241e1e08161120d 0x1b5a39fc7730e7d 0x19a43654a0b8d66 0x10cc284846c941b) (w 0xa4c0338238941f 0x80c31885b89423 0x552509c6730cee 0x18041254a15827a)) (q (w 0x28662b88a04942f 0x164a4cfc061133d 0xf4c2814a1b8bca 0x287e2168470943b) (w 0x165e2ce86770b2d 0x196a2cec6670899 0x1ba2510c40d080e 0x11c2374c6eb0cf6))))) (q (q (q (q (w 0x4ba375c42d06fa 0xc6c04e4a2381f6 0xa3c4964a258632 0x1e0c2eb8798925b) (w 0x28a629286e8944f 0xeba476c8ed1001 0x203a515c345068e 0x23b647685d70b96)) (q (w 0x28b618383050139 0xeba517c61d11f1 0x11e2518c3ef07d2 0x272519c4d309a2) (w 0x187436a4a3582fe 0xf5251cc2f5146f 0x196c32e83f50bf2 0x28f610082c49477))) (q (q (w 0x26de25c82d5136d 0xb1c16280f712a1 0x28fe07a847c92a3 0x112633584490b09) (w 0x1132520c2f505d9 0xce2521c42d0916 0x18cc3744a4585be 0x151c0d788e512ae)) (q (w 0x291e0c3833491cb 0x29262ef862f0cb5 0xcd2525c3030669 0xd141bc4a4d85ea) (w 0x28ae5158a3a86f3 0xbd450587b7126d 0x293e37a83389477 0x294626a84d705dd)))) (q (q (q (w 0x1f42529c13902a1 0x274a52ac49d094a 0x262450249d38d22 0x177c42049898c5e) (w 0x296623585ae94af 0x222388c76d0e21 0x1cf24d0c2fb1342 0xe142404a5b8dee)) (q (w 0x19fc2404a5d8d56 0x18d4372447b88f6 0x297e2ec88568903 0x1c9638587750e49) (w 0x2002530c089031a 0x1aac2e04a638ba2 0xe3c2364a658ae2 0x1c94044438f8a76))) (q (q (w 0x1bc431786548e4b 0xc0c475898694cf 0x112422648eb8d82 0x1874304865894d3) (w 0x1454289890894d7 0x29be18186e894db 0x292a538c14b05dd 0x109c32c4a7391d6)) (q (w 0x17fc1764a75852a 0xfd432c4a778d86 0x1a40984a7987d2 0xf401f82c294f7) (w 0x29fe07d847a94fb 0x2152540c0190df5 0xbf41974a838ba6 0x1edc35482ca950b))))))) (q (q (q (q (q (q (w 0xb1a543c03d007e 0x1f3a544c6af0206 0x92a545c48b094a 0x1ddc3b44a8d8792) (w 0x1d2e1e086250e96 0x155a547c5070dad 0x1484548c421096a 0x2a5608082c69527)) (q (w 0x160a54bc6b30d95 0x30449a4a998cda 0x2a6e1a98588926b 0x1b2a54ec3530729) (w 0x7c410f4a9f89da 0x2a8e1a983989543 0x2a7a552c6b3153d 0x1be40014aa78c12))) (q (q (w 0x2aa607482b88df3 0x11ba388c7110111 0x16da555c42d01d2 0x16b2556c6ab070a) (w 0xf447d4aaf8aca 0x25ee205897a91f7 0x1c250bc27b142d 0xd1c1c440718076)) (q (w 0x18e620686388713 0xe2a1c3c347070d 0x102c294438b868e 0x14ae205852a8a53) (w 0xdda297c40b0a5d 0xd141b94377868a 0x14b6205852c86e7 0x832108c03f0421)))) (q (q (q (w 0xfc107420d807e 0x239e13b88e6841f 0x412084c03d0211 0xf40854105807a) (w 0x41e01e81068217 0x1b2214c4070851 0xec035406d8076 0x1be01d806e80d7)) (q (w 0xa8a1bac34506e9 0x102c4ce4ab18d1a 0x26663448998933b 0x284a3a4c40d0e91) (w 0xd40774a138bc2 0x3c601a80f081df 0xdfa20cc3ff0831 0xe41c0437f8072))) (q (q (w 0xe0e01c83828703 0x152029c03300a5 0xcc02b40558066 0xd7619e835c80af) (w 0x145a1b0c33d06c1 0x100c28c45178806 0x189620286248a33 0x105a1afc33d06bd)) (q (w 0x1014313441787fe 0x15be1a1856e8c4f 0x24ba0fcc03703f1 0x17144c0492f85a6) (w 0x28462f58a109303 0x2aaa4bfc6ab12fd 0x172446e4aab891a 0x257604c895c9567))))) (q (q (q (q (w 0x27aa55ac48b13b5 0x10143a549eb8686 0x239637a88e48e97 0x27924cbc00b132d) (w 0x288451549e5806a 0x254616b89509443 0xa1c7c48f071d 0x1c3c04440038dfe)) (q (w 0x1c2e38580888dff 0xf02044c7130111 0x1d9c2b743c18ea2 0x1c2e3ba870a8adf) (w 0x1be2387c7770e2d 0x1ddc4b446f98eee 0x15be3bb856e8e27 0x1c7238bc7730e89))) (q (q (w 0x1dcc397471d8ee6 0xe3b680028e5f 0xf02044c7630111 0x1cec39043c18ec6) (w 0x1cae39d872a8e43 0x5a399c73b0e65 0xd1400b434b8696 0xf161e28016868b)) (q (w 0x5a1a4c349002d 0xd1c00b433b8676 0xf3e1e78016868f 0x5a39dc791002d) (w 0x217400b474590c2 0x1d8e3ff80168ea3 0x5a3b3c879002d 0x1f8c00b476d90e2)))) (q (q (q (w 0x1dd643a80168ee7 0x5a3bbc869002d 0x211c00b47919032 0x1ffe41880168fc7) (w 0x5a3e2c7c5002d 0x4c1ea401790da 0x2e00583d48027 0xf5200ac01507a9)) (q (w 0xcfc1bf43d58f2a 0xe0619f838086ff 0xdfa1c1c33f0705 0x10041c0437f8802) (w 0xe0e20083828703 0xe1a1c4c4090711 0x10241c543878812 0x1e5601f88e68717))) (q (q (w 0xd1a19dc7930675 0xc439d43478082 0x1d163ce87448e77 0x1d421eac79f07a9) (w 0x1e0c3b147518f32 0x1d9e3db87668ec7 0x1dca3b6c7af0ed9 0x1ecc3ba47738efe)) (q (w 0x1dde3d387768eeb 0x1e423bfc7a310c9 0x1e3c3f147918f0e 0x1e8e3c587fe8f3f) (w 0x5a3e2c77b0f89 0x1a8c55540178f56 0x1ffe049895c8fc7 0x118240cc6f114e5)))))) (q (q (q (q (q (w 0x4c3bf4831868a 0x21760a483ce908f 0x16ee2dd867d0b7d 0x16fe33a868308bd) (w 0x24dc04e813905d5 0x2196360892890c3 0xc4c434c6c105d9 0x1b1442e82ee90db)) (q (w 0xfd41f8846090e3 0x21e61f9846090eb 0x239e0a086c51351 0x1a1a460c6891181) (w 0xe224aec6890ae6 0x25a623d847d0d56 0x28ae25584a70f8d 0x28ac3e884ad1105))) (q (q (w 0x125425687ce94e7 0x2aac47987c69557 0x1f5c256888891e7 0x138e36284e29557) (w 0x230c45684990fa1 0x5c25587c4956f 0x20f425587be9573 0xc0c180852c9577)) (q (w 0x1f1424c8776957b 0x2b0633a82ee957f 0x2b0e43e84a71129 0x4f400986c305dd) (w 0x1f2a562ca510a02 0x2562563c8950956 0x1d1437e49598cee 0x1a0c22e4ac98676)))) (q (q (q (w 0x3440854acb8cea 0x174c405410b82f2 0x18d42db4acd916a 0x73c1114acf8d4a) (w 0x16541f8837495a3 0x1c541c14ad38b32 0x71c10f47158802 0xa141104ad583d2)) (q (w 0x114a56bc9e503da 0x7a44f2435586aa 0xbd428386e695b3 0x145a56dc9e30fc6) (w 0x7b456c4add8ec2 0x211e00a884695b3 0x2b7e00a80130ee5 0x11ea570c68508f1))) (q (q (w 0x17545514ae386f6 0x4c005879e9547 0x2c3c84ae5802a 0x113a573c0150026) (w 0x3840674ae98862 0x27c42414aeb8862 0x12c0c5811c95db 0x142c288890895df)) (q (w 0x2bce0de868695e3 0xe0257ac5650b5d 0x257a57bc6ff0e2e 0x1044578495f8d36) (w 0xd4c2c24af9882a 0x2c00987a295f7 0x2b9a57ec837002a 0x1bdc3aa4ae7903e))))) (q (q (q (q (w 0x18742db4aff882e 0xcc08c4b0186f6 0x2c56f4b03806a 0x2c162e0889c95bf) (w 0xb2a572c84d15c9 0x211a583c1e701be 0x79c2dc48478016 0x2c262c1821b0ac6)) (q (w 0x2c2e1b285db0b25 0x113a50dc3651435 0x261a586c42f09ce 0x4c3b14b0f860e) (w 0x2c46402800b002a 0x2c4e228835b0df1 0x2c561a083430ce1 0x2c5e20284030da5))) (q (q (w 0x1b5a392c725031d 0x133a58cc16102c6 0x2c6e21784e70a16 0x2c7621784cd089d) (w 0x114258fc75d0a2d 0x145a590c341067a 0xf7c2284b23963a 0x88a592c713089e)) (q (w 0x14fa593c045004a 0x1a1a594c3ff0806 0xa8a595c3490696 0x15b42d74b2d859a) (w 0x139e273853c965f 0x882598c051043d 0x45a599c21b003a 0xb341504b3582d2)))) (q (q (q (w 0x2ce60e48582966f 0x2cee17c82f70e19 0x1c34288818902dd 0x204a59ecb3b13ca) (w 0xa0c19a4b3f8d2e 0x2d0e210855c9683 0x15725a2c6950db5 0xa1c1114b47883e)) (q (w 0x211e44688469693 0xb1a5a5c61d0c0d 0x2d3635482cd0612 0x1aa416683090589) (w 0x2d462f28374969f 0x2d4e15a8ad9056d 0x2d560e381e90435 0x2d5437d80450eb5))) (q (q (w 0xce458783328eb7 0x10f43434b0f859a 0x21bc3d6890896ab 0x2c844844b57912e) (w 0x176c2ca4b599606 0x15a459c4b5b8ae2 0x114c022835e9673 0x1e221afc9c7023a)) (q (w 0x296c1af49b19362 0x11321afcb21161a 0x87a52dc341067a 0x14ea088c2b90222) (w 0xe6a590c3ff0806 0xc244b24b5d80a2 0x13ce3a784f292cb 0xe623a7c4ad10fd)))))))) (q (q (q (q (q (q (q (w 0x39408d4b5f80a2 0x21dc4844b618312 0x10bc2264b638f6a 0x2d9e055811c96cb) (w 0x272a5b4c68b1659 0x16224e5c35b03a2 0x24225b5c29f038a 0x8242dc4b6d84da)) (q (w 0x177c5b7c6ad0af2 0x2c64072811696e3 0x2dd6158822096e7 0x2dde3be87e11211) (w 0x2de63a685690df5 0x2dee31586bd0dc5 0x1d2a5bec66b0b5d 0x99410d4b7f84ca))) (q (q (w 0x10c43384b8184d6 0x234e59c88d29707 0x22b25c2c56711b5 0x15825c3c883070a) (w 0x22cc5c4c421096a 0x1b4a5c5c8b91112 0x28bc3294b8d8c3a 0xe7c3294a2f8d22)) (q (w 0x2e461f9815a971f 0x14f25c9c6790b25 0x14344f4846f021e 0x2e56276842d0d36) (w 0x276a5cbc5f30ce1 0x1bd45c449db891a 0x1604335844c9713 0x2e6e13f820c9733)))) (q (q (q (w 0x1b4a5cec61311b5 0x2c0634d846d1602 0x2e7e34d850d0da5 0x1664491c6771245) (w 0xaea5d0c68906d2 0xa6c37c4ba381d2 0x38c37e4ba58532 0x9240e14ba781ce)) (q (w 0x1abc07d89009753 0x10cc21a88d09757 0x2ebe16882c8975b 0x264a5c2c60d1709) (w 0x28b416282c70416 0x19a436a499385aa 0x16fc1f78aca9763 0xa4e149898e8b7f))) (q (q (w 0xbba4c7c1bf0495 0x9dc4c74bb3827a 0x1be43a1837e931f 0x5a438f80ee976b) (w 0x2ede15c82b50006 0x16f25dcc0510739 0xfbc2cb4bbb8ae2 0x2aa60f88aa8977b)) (q (w 0x2efe0d1828f0671 0xdd25e0c37d0b55 0xdec2394bc3805e 0x194c13a8638978b) (w 0x19bc23742758cba 0x2f1e074849313c6 0x1b4a5e4c36b08bd 0xa40964bcb8d76))))) (q (q (q (q (w 0x15dc3434bcd88be 0x2f4633585aa979f 0x24225e9c0df08f5 0x10dc22c4bd58d76) (w 0x2f66216846c97af 0x164a5eac6b917a9 0xe940944bc39786 0x2f760e282a697b7)) (q (w 0x2f7e35682090595 0x3c25f0c6650d95 0x2f8e08e811b01ae 0x11825f2c1e70b61) (w 0x139422e4be7869a 0x143c284890897d3 0xbd40c3832e97d7 0x2fbe266874a97db))) (q (q (w 0x1be25f8c4e90e99 0x4645f9c0d701b2 0x1a8407486ea97eb 0x182c0e488d08dd7) (w 0x2fe6337847097ef 0x14f25fdcba50e19 0x2ffe24f8bfd89da 0xdf4238866f0571)) (q (w 0x300635080e9092e 0x2f9a601c1810209 0x7a437e4c0589ca 0x62408d46fd83da) (w 0x30265be846c980f 0x302e05480a50a7d 0x1a9437181830dc9 0x1a244b84c0d8c5e)))) (q (q (q (w 0x2eae1c28baa92e3 0x261250cc5d91431 0xdd24c2ca49181a 0x2e6c5564c0f87e6) (w 0x1b92608c5711366 0x1a9437886c112ae 0x30560c9809c9827 0x305e31485770b71)) (q (w 0x306614882d90465 0x306e31485771559 0x1bfa60ac1a31829 0x150429e80af02da) (w 0x5cc0964c1d84c6 0xc2c3724c1f8262 0x18ac49c46378c6e 0x264e35689929843))) (q (q (w 0x304a31bc6a50c6d 0x1bc4524862f084a 0x1abc25989009827 0x159c5bc4c2381f6) (w 0x1144335858096f3 0x279e4f386ca984b 0xd1c01e86a711a9 0xa8a613c3cf0eee)) (q (w 0x7641504c2985b6 0x1a9c5aa4c2b8d16 0x1ab41074c2d8d7e 0x1fa456f4c2f841a) (w 0x75c1a385bc8fd3 0x8da56fc57103be 0xde2618c233017a 0x8241644c338052)))))) (q (q (q (q (q (w 0x147435f86e6986b 0x30e625f845a986f 0x30ee2dc83a70b81 0x8ea0bcc179020d) (w 0x12344284c3d80ce 0x103420586e2987f 0x1c3428886d69883 0x1b92621c69d1676)) (q (w 0x311e1858c458c66 0x8e2624c2fd0661 0x92a625c03b007e 0xe141da4c4d84f2) (w 0x314660a832e989f 0x1d9a629ca170dd9 0x197262ac1d503b6 0x19c5164c5787e2))) (q (q (w 0x312e62582c50472 0xb220bcc0d102f1 0x2df42384c59840a 0x80418c82c496fb) (w 0xf401f82c898b7 0x11741f7837698bb 0x76c1a44c5f88be 0x10ec1528c6183aa)) (q (w 0x1b8c0c1852a98c7 0xc2c60a4c658dca 0x1b4a633c3390662 0x60c2414c698d66) (w 0xb240bf82c498d7 0xd441ab88d098db 0x171c2b289e086a3 0x31be09e815893c3)))) (q (q (q (w 0x31c621f81010905 0x16e257ac5c715e9 0x3052639c57903fe 0x31d619883330512) (w 0x16e147805b0475 0x8ee100830f0589 0x31de618806d046d 0x2a265168a890139)) (q (w 0x31e6047806d125d 0x8ca1c3c041070d 0x8041448c79004e 0x17745dd4c79925e) (w 0xda42f4898a9777 0x31ee2f485929317 0x19f410285e31895 0x267e2f4899e9897))) (q (q (w 0x8142f18c4b1239 0x120c1d3847c923b 0xa3c1448a88874f 0x5e248ec6ad123a) (w 0xbf41624c4b8d5e 0x31fe1478c3c98fb 0x2eee10286ad1775 0x320633e86730b29)) (q (w 0x92a5e8cbd108e1 0xbc2641c2f105fe 0x1c1e98871189a 0x92a0a4c1490022) (w 0x21c617f82f10376 0x228400a80130ecd 0x32160f88c00989b 0x1ba643c36908bd))))) (q (q (q (q (w 0x76c1524c898176 0x15942e38afa9917 0x3236268852e95f7 0x2fee025804517f5) (w 0x3132647c1bf041d 0x1d9a626c8a10016 0x1041c44c91827a 0xe2e020838a8713)) (q (w 0x306a567c577159d 0x1abc6384c1b8bbe 0x275635789d498e3 0x1c523ffc08d0ffd) (w 0x122c5a247158072 0x286e30c8a1a968b 0x2c6a585c5711615 0x1a2c1514b1b8d76))) (q (q (w 0x275e2b889d69927 0x311a62dc6a918b5 0x171c4e74c478de2 0x262e344898a939f) (w 0x2baa0a4c6c50291 0x176c6084aeb8536 0x262635289889823 0x31e2375c4890dd5)) (q (w 0x177456f4c7985a6 0x260e25c898295bf 0x24ca4cbc99f132d 0x1f9c5bb493398ba) (w 0x2d8e44f8b62933f 0x2eb25bbc6890549 0x1a3422e4bad8682 0x2476169891c992b)))) (q (q (q (w 0x2bc25e8c69f17a1 0x1cec5644af18806 0x325e34d86d29593 0x2e9a536c40314d9) (w 0x1a8c5d14ba7806a 0x2f1e3518bc69747 0x231237ec0370df9 0x100c5f548c58d46)) (q (w 0x2be62018af897d7 0x2fea1a8c33d06a1 0x121c5ca4bfb8066 0x30765948c1c972b) (w 0x3266204840d0b75 0x326e01f80410b75 0x5225d4c57b1751 0x35c5754149801a))) (q (q (w 0x260e357898295d7 0x49a64ec6731851 0x248a64fc2df00c6 0x2e4a491c369097e) (w 0x5042714b938d0a 0x1b0c2ff82f29943 0x328e0be815085e7 0x2b42652c14102b1)) (q (w 0x25e44714ad18baa 0x32a616a82c6994f 0x15e449c86370419 0x1a942dd85b70d02) (w 0x32b62e48b9c9957 0x28d251fc43f147d 0xce41998273017a 0x139454b42738076))))))) (q (q (q (q (q (q (w 0x32be54f8838946b 0x1b140a08c8314a1 0x1d40ad4c8387a6 0x118465740758346) (w 0x2802658c6750d06 0x174c46e868d14ae 0x2a7c3fc865b1072 0x237641e82d9065a)) (q (w 0x2374151868d195d 0x32c41768a17107a 0x14aa52bc83d0012 0x32be62386e90d4e) (w 0x32c6362814105dd 0x32ce28084f915f9 0x2d4265ac6170b29 0x2d462cd859507de))) (q (q (w 0x32de27b84ff15f9 0x2ecc17682490f45 0x24dc12382ea9973 0x32f612382ec9977) (w 0x1b9a65fc6c3126e 0x2ee44194cc18d02 0x103c2e1834d0752 0x24240e28b808753)) (q (w 0x1441ce83e1054e 0xea422f83ad1066 0x170c20785410316 0x187421b86550cb2) (w 0x1b5441d850b0a22 0x2a5c304895f1416 0xb643df8abb0ff2 0x1e24417833905b6)))) (q (q (q (w 0x210c359868d106a 0x2ee617a89d3107a 0xa7c0a8802b00f5 0xa54661c31f02f6) (w 0x1e2c41b8bb9130e 0x140427e881309ca 0xa9a662ccb30bde 0x1b0c65c8cc783c2)) (q (w 0x331454b8613107e 0x32cc409868d09ca 0xa544ab4cc59086 0x3312664c3390666) (w 0x33163c588371032 0x30540d1814f1975 0x32cc3c58837198a 0x32f617f8cbc829f))) (q (q (w 0x184c41f4cc58d86 0x32e454b81e11997 0x1b0c15182a70646 0x2243b74ccd8d1a) (w 0x1bc46668842999f 0x204c2728cb3029e 0x20fc30986ca829f 0x1a2c6654cb383c2)) (q (w 0x2a5c666c2a71997 0x204c2728cb319a3 0x12c08d4cd38d66 0x13946684cd58316) (w 0x4f43d14cd19026 0x20fc1fb81d902a2 0x204c52886130a06 0x1b4a66bc4e5152e))))) (q (q (q (q (w 0x241a66cc6d704da 0x241e29e86d70316 0x335a665cccb0545 0x3346668814f19a6) (w 0x2a5c66883231995 0x2f8a665c81309ca 0x2bc43a680a90e3a 0x97c28585110a1a)) (q (w 0x30542a0853d0f7e 0x18546658187033e 0x1e244178a970c1e 0x13943c58837106a) (w 0x20f40a78839093a 0x13946598ccc8e3b 0x184c54b4be39026 0xbaa668c4e51997))) (q (q (w 0x3054190865904f6 0xfa407f8151130e 0x10fc28180d507ee 0x2e5441d8c83027a) (w 0x76416d87a30f7e 0x20fc34589ef0546 0x2a5c3048be319a2 0x204c272878b106e)) (q (w 0x1acc38e814f1072 0x64c4c3471d907a 0x319e3788c671992 0x23ae3c5883711d5) (w 0x1ba42688a790a05 0x1bc419a8c150c66 0x1c7442188eb0606 0x53e0a7878b106e)))) (q (q (q (w 0x69c3c588371031 0x29d449b471d829e 0x2a5c30486d50c3a 0x1c7442189d30d66) (w 0x1e2c41b833505ea 0x53c0d386f509ca 0x2f8c03d8a528e3b 0x261c14a84e5152e)) (q (w 0x13fc38e88370f16 0x210c359814f034e 0x23ac3158a2891d7 0x1c744c382951986) (w 0x1bd427f81a7196e 0x1e2c41b8813029e 0x1bc431586e8829f 0x23ae09c81548e3b))) (q (q (w 0x32fc04e4a29829e 0x2bf2529c8370f16 0x53c0aa8a530282 0x7641534a299452) (w 0x20fc0ec8ccc94a7 0x20e454f86131026 0x20f433a868308c2 0xcd412186f505da)) (q (w 0x261c04e87a30d66 0x24dc09c813d1086 0x5543c588371032 0x53c0ad807907e6) (w 0x12846124a299452 0x282a53cc5d106a6 0x320e2838be385ea 0xa5437a88df066a)))))) (q (q (q (q (q (w 0x32fe3098a9e996f 0x30ac346883f1072 0x1e8c4098cc38546 0x32e2666c6b3027a) (w 0x32e60a08afd0d86 0x13bc2e98b811211 0x2ee441f850b0a22 0x17bc0ec86d51416)) (q (w 0x2bf43d182f50646 0x20bc0a0813d1972 0x274c04f88350f12 0xa9c0e282d90ff2) (w 0xa5466688130d1a 0x1dc36686b3107a 0x53c03a815502b6 0x29ac54f4bb99452))) (q (q (w 0xbd419188390daa 0x274c6668cb91772 0x2e403b8075052a 0x53c0aa8a2902b6) (w 0x29ae41e86b30d9a 0x53c53589d3196d 0x210a514c6cd1452 0x1e2c41b8a291032)) (q (w 0x196c31888409453 0x2372535c5c30b8a 0x260433288410c62 0xb643fc81cf173a) (w 0x23761968a6b1026 0x1acc52b8cc30f45 0x4f446e8c671086 0xfc41f58619107e)))) (q (q (q (w 0x29dc57e814f0c12 0x261c0cf81a7107a 0x20dc5148c150326 0x237640981410f16) (w 0x118450085e51725 0x13b46594a578d12 0x330c34687a31072 0x1acc409829f0546)) (q (w 0x69c41e8c671086 0x4f4514878b106e 0x1c7c0788cd494d7 0x2e5406b851115e2) (w 0x2c6c1af89070e02 0x1a4430986150c1e 0xd7e2768a970d66 0x1c7e31986c1195d))) (q (q (w 0xea422d83ad1401 0x2aec3df86590caa 0x26fc1c484828753 0xbb441d86830cf6) (w 0x9ec3188b9f15fa 0x1a341d4861d0c5a 0xb643fc835f1072 0x1e244178abb1026)) (q (w 0x20f43df8187106a 0x23ec099898704be 0x210c359897b033e 0x20dc60a81410e3e) (w 0xcb40c981a70f16 0x53c46e8a2914d6 0x196c1f5865486bf 0x1c7e3608c4687d7))))) (q (q (q (q (w 0x1e263c588371295 0xea641c88750751 0x56430483ed0cb1 0xb643fc83a9153e) (w 0x1ac43628afd1026 0xcb43c486750d06 0x69c41e819f029e 0x90c50b81a31976)) (q (w 0xd7c0c9898705d6 0x1e2c41b8a29182a 0xbbc33a82a2829f 0xd7c0a788130753) (w 0x20dc51481a3126e 0xbfc175414f8f16 0x1e26181886886bf 0x160c417c1c5053d))) (q (q (w 0x2376276886997c2 0x272a483c0d715d1 0xf2450e49cb81b2 0x56405a807a943b) (w 0x1b442364a2982aa 0x238c2d785b10cd6 0x7c41be86a3092a 0x13c4fc4a6b8b9e)) (q (w 0xd8c280845893f3 0x2ba6359895e9577 0xad257ec3df0e95 0x11c25dcc66d0cc2) (w 0x872633c42d01d2 0x229a10ec26b04ca 0xaca657c8070ba6 0x1fda159c2bb0cc6)))) (q (q (q (w 0x27215dc8270ba6 0x31d2659cc6d0476 0x1fa263acbbf126e 0xf2c1e683c3033e) (w 0x32e63428482996f 0x3102576c6ab15d9 0x38415c4c418d4a 0x10345374cbb8536)) (q (w 0x19cc1534a6f8816 0x33364f7881e9987 0x13943f481a70ab9 0x101c20583c30d96) (w 0x334635983cb079a 0xa8218ec6cd0639 0x77460c4cd3859e 0x276440f4cd78bce))) (q (q (w 0x21341e683c30c36 0x32415c4cdb900a 0x337e18486e899bb 0x2602670c2cf053d) (w 0x1a041784ce3838a 0x29be3788a6e99cb 0x7c410d81c51999 0x2cb440f4ce78b9a)) (q (w 0x3332673cce7106e 0x32642db8c2f0372 0xa0c673889d0ae2 0x26c203840d0cb6) (w 0x56a04dc2130812 0x7841968c2f80f6 0x207c3f482a70546 0xf341e186cb09ca))))))))) (q (q (q (q (q (q (q (q (w 0x1acc04d83cb0122 0x244345881e8123 0x24453788a08123 0x24666d8609109a) (w 0x26e1e683c30c35 0x103466f40918122 0x7144f94c998816 0xac41c8821e99b7)) (q (w 0x14344af846f08da 0x10dc06f848299bf 0x22340f388910572 0x19ac1a985c119be) (w 0x2b0c2b1866d0cca 0x177c46d858910fa 0x103444a8981113a 0x73c2e184090816))) (q (q (w 0x16346664cdf8d2e 0xcca048c0910136 0x1fa40cf809b85fa 0xf361e583cd0786) (w 0x14f22c6c68d1659 0x2fb6286895f17da 0xb5435780fb12a5 0xbd465b832e999b)) (q (w 0x224465bc6b312be 0x193c37888a1199a 0xf32327c89505aa 0xf32327c64f05aa) (w 0xf3616a864f0dea 0x21f402882570445 0x334430988990bca 0x1bd464c88a10506)))) (q (q (q (w 0x19641e687cb0b86 0x101c048840d0dea 0x21342c6881e879b 0x226430988dc8c9f) (w 0x22341668b2d0d16 0xf3444a864f103e 0x2bb21e6c5c3109a 0xadc44e81e701be)) (q (w 0x102c20688e3056a 0x1443e5464f8812 0x207c2f289a310fa 0x8840e281cf1132) (w 0x268e14185c30436 0x207c66f8c9d0f95 0x21f43098ad100a2 0x22742ec85df1132))) (q (q (w 0x228414189a303e2 0x67c5384c9994de 0xbd42e0832f0d02 0x31c448864f0d56) (w 0xb6c5d286f9196e 0x14402787cb1886 0xf2c04c840d0092 0x217c3cd840907fa)) (q (w 0x19dc614464f8d66 0x32dc44886ab0b82 0x337e204840d05b6 0x10342e085631739) (w 0x2a041bb4ce78812 0x11bc22f86ff086a 0x1434074888d19aa 0x1aac44884c9172a))))) (q (q (q (q (w 0x2d8467386730cfe 0xf0c3278cdf0f96 0x1a5c42f879b07fa 0x226453788a1106e) (w 0x207c2988ac310fa 0x7b444e85d90bbe 0x32640f381e903e2 0xf3441b85310b86)) (q (w 0xb6c65b43c3909a 0x2a0623485ae8c9f 0x29bc450864f103d 0x193e42685311932) (w 0x102c33986790905 0xb6c151840b8812 0x67c0a583a89587 0x3d415982f5065e))) (q (q (w 0x207c16d8ac301be 0x326404c864f1122 0xf3441b85310796 0x8408c4099909a) (w 0x310c5fd8ba5043e 0xacc66a82f705f2 0x217c3cd83fd0572 0x714153881e8753)) (q (w 0xea444880df0816 0x213453788a10d66 0x184c4c043cb8b86 0x179444e889907fb) (w 0x87c028887d0bbe 0x1a5c2988ac70796 0x1f2c1e688370b86 0x2b1c1d480e90132)))) (q (q (q (w 0x1acc1e180990f96 0x21342e18a6f1142 0x14c41e688370d2e 0x22740f889a28133) (w 0x22821d4c8370bb2 0x26bc44e8c4119a2 0xea444c8613039e 0xea614186f5106e)) (q (w 0x10340f381f11609 0x268c33d86810812 0x1bd432c88370752 0x10341e68099112a) (w 0x2664268091080e 0x24640e289ff103d 0xb6455843a986a6 0xea4446881f0787))) (q (q (w 0x27fa1d4c805109a 0xea443e43cb838a 0x17842f58899113a 0x26604c88050bce) (w 0x3521d4c1f10565 0xaf609e8bb3057a 0x27221e6cae10b81 0xb4415144098d5e)) (q (w 0x193e27281548817 0x21323cdcc931131 0x24404c86530dea 0x1e6a3e5c40d080e) (w 0x2ac44468a9f0c26 0x1bc4450881f0d66 0x1f2c44a884d0656 0x24404c86530cae)))))) (q (q (q (q (q (w 0x11ca048c40d080e 0x6fc106409981be 0x78421d8348880f 0x67c197440d83b2) (w 0xb0a3e5c2d50f37 0xbba402c2c51896 0xc8c150481f90e2 0x21361be846c906f)) (q (w 0x14fa42fc7030e8d 0x116a1edc53d07b6 0xdec1cc487186d2 0x22360d2815a90fb) (w 0x1a1a448c4b11181 0x30c11c44db89b6 0x265c63b4895817e 0x22662ee857115be))) (q (q (w 0xd9e0308367189d 0x233a44ec4e90e25 0x24404e48a18122 0x233e0488936813b) (w 0x261a49bc0911295 0x244499494b8122 0x254604889509267 0x20624c3c0911475)) (q (w 0x24447248198122 0x255e048895691cb 0x28924b1c09112c5 0x24449a49978122) (w 0x268e0488a2c926b 0x218200ac0910029 0x24456248618122 0x4e0488012935f)))) (q (q (q (w 0x2c3a005c0910015 0x24414949c98122 0x264e04889928527 0x2612512c0911829) (w 0x24454449858122 0x28ee0488c12945b 0x3322537c09118a1 0x2444964a898122)) (q (w 0x2476048891c925b 0x32ca139c09104e5 0x24463a4ac38122 0x224621b88908123) (w 0x2b162a084cd0a31 0x16e2563cc0308f1 0x103c32e4adf8c5e 0x6e41064ae18506))) (q (q (w 0x2c3e0bc82ee960b 0x79c601c2f50585 0x305627281529827 0x11fa620c1690235) (w 0xe62625c03d0082 0x543a84c4f8e2a 0x31d6360868698a3 0x194a63bc5df1409)) (q (w 0x288264cc62f0bbe 0x32aa659c295084a 0x1bc41c2862f0bbe 0x32de2ba86869957) (w 0x4c00a800b0ee9 0x1bc431789389993 0x4c00a83449273 0xdc41b783d519a3))))) (q (q (q (q (w 0x339e20b853a99bf 0x2212674c00b03c5 0x5a675c5d70ba6 0x33b6009800b002a) (w 0x2c00980150eed 0x33c625a855e99df 0x2aea679c43f0d0d 0x166255dc4370962)) (q (w 0x53c3ee4cf599be 0x1bc4148833099ef 0x18d42bb85c099f3 0x178431785ba99f7) (w 0x1d3e252874e99fb 0x33fe42c869d1059 0x4c2680c0650139 0x141c3744d0380b2))) (q (q (w 0x2542682c2f50c3a 0x16f24a8cc5d132e 0x30c32a4d078412 0x2332684c6530187) (w 0x13e466f48cd8526 0x4c00a876c9a17 0x67404e4d0d8016 0x3e4031809c9a1f)) (q (w 0x1f12688c12b0262 0x149c3714d138026 0x103c1ce4d158d7e 0x6a40cb809c9a2f) (w 0x346e3608bb29a33 0x117a240c6bd0901 0x241ba4d1d86e2 0x34763448d1c9a3f)))) (q (q (q (w 0x348635e86bf0029 0x344e00580151a25 0xd1a03bc07702b5 0x3ec2598c23179a) (w 0x348e09e80d4979b 0x3496455869b1145 0x349e013802f0765 0x31c2683c5791a0d)) (q (w 0x10fc08080d512f6 0x6760ce89329a53 0xc3c1654d2b824a 0x272696c6ad0416) (w 0x3282696cd2d12ea 0x34ac5014d2f8872 0x280e079813d01aa 0x1b4a0cec1210339))) (q (q (w 0x1ba698ccd90e96 0x2340ba8127004e 0xd4c534849a80df 0x30d63568c3494d3) (w 0xd401c8a1f0f49 0x2bde2008af69a67 0x1b5269ac50d17b1 0xf3c2814d378d66)) (q (w 0x2cc02c815b078a 0x49c62e8d2d1406 0x19d435682d1033a 0x3ec2598c350546) (w 0x2c0202cc81505a2 0x10b420586770bbe 0x1ab4242884f0986 0x214c428850d0d66))))))) (q (q (q (q (q (q (w 0xb4442c80591562 0x13b45344059902a 0x34e62868b449407 0x1f7a69dc68d0815) (w 0x7843cf405980b2 0x9dc1074d3d83b2 0xbb269fc2cb05da 0x34020dfc2cb037e)) (q (w 0xe42394d018076 0xdf43f24d41806a 0x6fe0df8d3e9a87 0x19c2393c7270319) (w 0x11b269fcb9f0b4a 0xd044338d458a1a 0x302c1114d47867e 0x352e0568a609a93))) (q (q (w 0x336429e853b1632 0xb1413b8c8e9a9b 0x25ec1784d4f85da 0xa8433a86790906) (w 0x9f4647820f0372 0x12e45d782c70712 0x16435782d101f6 0x76400b420f902a)) (q (w 0x14346a642a183c2 0x1acc276820f10a2 0x1e344258485021a 0x2ac4427420f90a6) (w 0x2054168820f175f 0x31ac04e420f90b2 0x49c02e80630692 0x67469481fd04fa)))) (q (q (q (w 0xb5c62e82c70592 0x343a02ec0fb0d5e 0xd2441841918322 0xb262598822833b) (w 0x19ac36b8c130b5d 0x2142418c46d0cce 0x19cc6954c13968a 0x1dda635c2a3024e)) (q (w 0x1dfa647c1d503b6 0x1f7a687c1d503b6 0x83c25c838900ba 0x300c36b405d80b2) (w 0x11b457a866703ce 0x1a3415281dd10aa 0x121442484c306fa 0x31aa57ac85105ae))) (q (q (w 0x2bd43ef82d700d2 0x83c02e88510a1a 0x16602c8857102a 0x1760ea81db0f3d) (w 0x304c427868d054a 0x3ec07988510a1a 0xb5c40a805901be 0x76c00b4059841e)) (q (w 0x164429420f83aa 0x2bd60d985ae80b3 0x300e21a80c908e1 0x2caa02cc05910b1) (w 0x142c2734c138372 0x195c207854089cf 0x34a63448c8698d7 0x2052695c0af0a7d))))) (q (q (q (q (w 0x14342374d5185a2 0x4ac05d89329aa7 0x2ee35780fb025a 0x35561b485e5075d) (w 0x2ff2656c5651959 0x2d1406f812b030e 0x2ff605d88510922 0x355e4278ab11029)) (q (w 0x2ec428850d17fa 0x352202ccd5100b2 0x1644294bfd850e 0x347621b8d1c80b3) (w 0x2ea6a4cc0b0441 0x10941db40bb85a2 0x26604c88309aa3 0x21fa418c5eb1aa1))) (q (q (w 0x4b26acc47306fa 0x17a41da4d5b8076 0x2626aec06906d2 0x356204cc5cb06fa) (w 0x16442c4d598db6 0x357e2768a4280b3 0x315414f4d6186a6 0x2bee57d88bc9ac7)) (q (w 0x317e62f802f08bd 0xa9a691c43f1a45 0x246269ec68b1a7a 0x34f442a8353039e) (w 0x35963fd884f1a46 0x1d8e0f081d90ec5 0x48c1c68d650985 0x21426b2c05905c2)))) (q (q (q (w 0x215c6b288490972 0x2ecc34180d49acb 0x1b3c2d64d67827a 0x21542b28d698ce2) (w 0xbd41568d671a7a 0x17342168ca70db6 0x20b43fd884f03e2 0x1641708123090a)) (q (w 0x359642b8d650a1a 0xad26b5c35b0b09 0x79c2dd4d6d974a 0x73c5014d6f8c3a) (w 0x12146918d3d10aa 0x12e442485d7109e 0x7b43124a038246 0x25e432f86b9056a))) (q (q (w 0x34aa6b8c50d12be 0x34f45414d2b8156 0x302c6958d670442 0xbd417b82b115ee) (w 0xe0438b876b1ae2 0x143436d8d3501da 0x280c2618851071a 0x1e3441687fb109e)) (q (w 0x1641708d650b3e 0x2962170c123090a 0x173465383a91772 0x6e45cd46db83e2) (w 0x1622501c5bd0b6e 0xb844294a5987c6 0xc38c80da85c3 0x7240e8843101b7)))))) (q (q (q (q (q (w 0xd4c534849b089a 0x217e42f83808937 0x348a534c4ed0935 0x352c29d4d6581ea) (w 0x1acc65f4d4b8a7a 0xa8c34588551ae3 0x214c170884f102a 0x35ce016837685c3)) (q (w 0x24226baccdf08c1 0x34f442a8bfd170a 0x27cc09181c51ace 0x13bc27488151562) (w 0x33646a682f505f2 0x14342eb86b315d2 0x20b43fd88511092 0x43442588450f1a))) (q (q (w 0x12fc259848500b2 0xaca091c85305c2 0x1f7a170c035006e 0x18741e641238246) (w 0x19a44bc86d50a0e 0x1aac15982b703ce 0x7640f08774879b 0x37c1e64bfd854e)) (q (w 0x35aa1e6c38514ba 0xdec2d741d183a2 0xea452ec0df08f6 0x35ae2b285c903e2) (w 0x20526bbcbb10569 0x14344288d651a7a 0x35ee3ef8a0b1af3 0x215c1e68a691091)))) (q (q (q (w 0x141c28688511ad6 0x35ec42a85d31416 0x20b43c68845021a 0x29a64278059093a) (w 0x4342768d791a95 0x213c24e878d1096 0x29a417b82f90fbe 0x16441681230ff6)) (q (w 0x2abe0f88aae9ad7 0x19e415385df1405 0x1aac1c284790d0a 0x126c4248aaf10ae) (w 0x14343688851102a 0x174c2768d4b0a0e 0xbe417b8d6b10aa 0x212c091810d14d2))) (q (q (w 0x1274416878d108a 0x126e42780590ff6 0x17341d48bb914b9 0xdec5e94a5d83e2) (w 0x7c42e685b111d2 0x2f4e1b6859694d3 0x1d2c3b884130e09 0x1acc58a44138c4a)) (q (w 0x215c1e68c5e962b 0x359452e8d3d054e 0x1a3421b8a0b0a0e 0xbc12388ca879b) (w 0x359436182a705da 0x13e457283cd05ea 0x1a3422e845f0a02 0x1e3c4168437102a))))) (q (q (q (q (w 0xbc48f43cd8ff6 0x2ecc15382ed1a7a 0x2b2c22d88150d1a 0x2ba46a682f509ca) (w 0xf34428850d0922 0x126c091810d0d66 0x1f7c02c878d1096 0x48e1a6858880b3)) (q (w 0x123c2e7837d1811 0x126e62f829e879b 0x21f202cc05910a5 0x8de11b85bd0086) (w 0x277a43ec2dd12cd 0x32fc42a48cb8b8a 0x246c40a82a30d16 0x247e42780590d66))) (q (q (w 0x2ac24efc68d18c5 0xb741514a5d85ba 0x317e52e88149813 0x247e4298059123e) (w 0x1bf2631c7430701 0x318c50f4d4b809e 0x1036206845e98c7 0x26626a6c36913e6)) (q (w 0x19c2206c369081a 0x1b1e59c85690d8e 0x1a0c36286c31ae9 0x247e48f88589acb) (w 0x29562558a550f99 0x1b5a52cc3df14b1 0x15a6b5c6bb0a16 0x47202bc6f90e12)))) (q (q (q (w 0x302c08d4d75808a 0x35ee30e86569af3 0x1c14578875919cd 0x18e613d86388eb3) (w 0xd0c19e858710dd 0xe742e5838299cf 0xb3c1514397872e 0x35fe0f68bfa9afb)) (q (w 0x1b2a6c0c3dd0a81 0x182c3654d838c22 0x1442eb82228c17 0x10fc080847c9b0b) (w 0x35d606c8d749b0f 0x1d2a6c4c02d06e9 0x7644b54d8b8be6 0x277635689dc92d7))) (q (q (w 0x29c23b1c1dd0ec5 0x26b2538c3d30d86 0x12244264d8d84ee 0xd0c2d54489885a) (w 0x6f41a54d8f867e 0x36460318130837b 0x17ac1498c3d0139 0x364e0288220987b)) (q (w 0x1bea6cac26b0e95 0x325a6cbc1cd038e 0x325e44784050806 0x31426ccc2830ca9) (w 0x194a628c0130016 0x1abc4da4d9b8c12 0x360e2788d82936b 0xada583cb070235)))))))) (q (q (q (q (q (q (q (w 0x40c04e4d9d974a 0x9dc2034103807a 0x35ce1f98d72880f 0x341a6cfc2db053d) (w 0x1a9467d4d078d5a 0x1206352848099f7 0x23b268ac6a71a29 0x1a2c4b54da18426)) (q (w 0x29562988a5492d7 0x29d26c3c6af1b0d 0x6a464f4a758dea 0x31d63548c74993f) (w 0x2eaa22ac68908a9 0xb746454bab8962 0x278634f89e09b47 0x2f22418c0671061))) (q (q (w 0xe457b4bc9897e 0x21f6345887c8073 0x2a22244c69f0911 0x178c1b34a898de2) (w 0x254616b895086cf 0x2aba57bc69b1a69 0xb4414f45c98b92 0x2b0e62e8ac2955f)) (q (w 0x1ba5e6c4371799 0xd0c5bc406f82fe 0x2de634f8d588687 0x301a206c6890819) (w 0x1a7c1e640e781ce 0x1b6e34d86da879b 0x1d62209c4050825 0x1aa44a847599642)))) (q (q (q (w 0x301e2438af692a3 0x39a2e4c6a10b91 0x174454d40e78926 0x29a63508a688927) (w 0xada62ec42f099d 0x34d60b3816512f2 0x57c58c8669056d 0x35660808d2282bf)) (q (w 0x369600580151655 0x46c028804b0071 0x278a6d3c48d143e 0x25ba5d8c69d1762) (w 0x1ab462c496f859e 0x4e40ab4c59859e 0x36ae30885809b53 0x36b62e585c51109))) (q (q (w 0xd126a5c0491a95 0x164c6838daf805e 0x36c62b885d913ae 0xaca65ac5731969) (w 0x35be0748bb11ade 0x11ba6d9cd7302b5 0x2fe44f14db58866 0x36de6b9845a97f3)) (q (w 0x337a5fcc0e917f1 0x1b143434db98d8a 0x36f630c85929b77 0x1d4a6dfc6c312b9) (w 0x165a6e0c6150c1e 0x17fc1784dc38c32 0x141c06f8cb89b8b 0x371e016815a9973))))) (q (q (q (q (w 0x41a6e4c6851929 0x1a0c21d81bf12ea 0x1ac0138ba0820f 0xda41da83af017e) (w 0xed62868bc6804f 0x34c26e5c2d10811 0x2c7e58b8713163e 0x373600680050f89)) (q (w 0x2d926e7c5eb0cb5 0xe144114b6589d6 0xd946e14dd19052 0x35ee6bd86d29b87) (w 0x36225e1cbc30b29 0x7144f74d8987e6 0x37560ec89ee9ba7 0x34c26ebc1dd054d))) (q (q (w 0xbd46584dd98a0e 0xa9a6edc5071416 0x2fdc2c04ddd8cea 0x2fde5b283430b0a) (w 0x70a6e2c6c31b89 0x1acc58b4ddf83f6 0x378628387e2962f 0x317635b84eb18b9)) (q (w 0x6d633081b50571 0x24226f1c601131d 0x331a3d2c8670f4a 0x13fc03b4cc78d16) (w 0x92400a88a1013a 0x137448540778486 0x242e34a8bd89143 0x223a4b7c10112dd)))) (q (q (q (w 0x1e926f2c40117b2 0x58459a47a5911e 0x379e2018de4966b 0x37a60be84dd0a55) (w 0x36961ea80131b49 0x14f40be81771829 0x2d1a60ac5070a56 0x18ac6d28b4789fe)) (q (w 0x131c2ad4deb8dc6 0x17943294ded9686 0x2fcc5894def8c32 0x37c63158da49627) (w 0x1bbc210852119e1 0x2a4e3778a9299e3 0x2fe26f9c0670765 0xe9c1c44bf98d46))) (q (q (w 0x258c62243a78906 0xe0450f4963813a 0x22ec3458828988b 0x37de18982e49beb) (w 0x1bb26fccbe10b05 0x37ee18a82ed04f6 0x5526fec2e50545 0xf5205ac159016a)) (q (w 0x1e9a6ffc4ff09ee 0x19e433980410906 0xc5412582f09c03 0x140427c8cec9c07) (w 0x8ce0eb82329c0b 0x36f267ec20519f9 0x342c22e4dbd99be 0x13e46524d0b88be)))))) (q (q (q (q (q (w 0x381e0a08154994b 0x11c2704c6190cb9 0x206a1a0c33f0682 0x333c3134e0b9ba2) (w 0x1a344814ccf880a 0x383621b84af1207 0xb12620c1611881 0x172c2d74e0f859a)) (q (w 0x247a708c69506fa 0x3542709c1ab1a32 0x6e41624e158bca 0x386625e81309c2f) (w 0x2f3a70dc68d1af9 0x180c4364bcf8d7a 0x7640f0834690db 0x13442304e1d9332))) (q (q (w 0x1bb42808df09c3f 0x2bce6908af29be3 0x37c2436c86d0d0d 0x1aa41898df189f2) (w 0x13e427e852b0d1a 0xb2c0158c129c43 0x5f40c081511226 0x24c18d8df102ee)) (q (w 0x1aa434686c11c42 0x21b46d2431b93e6 0xc6c21b84f90d82 0xc6e34686a90a02) (w 0x21b63ba85c50ed9 0x314a609c2cf1915 0xbb44ba81bb0a56 0x10e44f986a90626)))) (q (q (q (w 0x2bcc0f24c8b8d06 0x13241b5836313e6 0x1a34645846108ba 0xb44167831b0d52) (w 0x2a1c01781bc95e7 0x1b044f98c751766 0x1a3423086cd0626 0x73c6c241bd8636)) (q (w 0x21543fd87c11092 0x2bcc21b81bc98eb 0x34b4015888c95e7 0x41c03b8179033a) (w 0x25d465881bd150e 0x27cc17682ef1766 0x2bcc70683130d82 0xc6c354868d0d9a))) (q (q (w 0xd2203bc2d1059e 0x331c543810783b2 0x1b044f98bb3037a 0x1de03b86cd0626) (w 0x41a0cec4bb08b9 0x1dc151410783c2 0x18bc2e041bd8d1a 0x21540e787fa8637)) (q (w 0x2a1e01e8d5a911b 0x380a18dc6a50635 0x2bce3608bb3027a 0x19c2547ca8f0abd) (w 0x6c06e80cd0196 0x2e72065c1170236 0x3b401c40cd8baa 0x217a645c46f08da))))) (q (q (q (q (w 0x10b45a2846d01d6 0xe04238485f8916 0x1d34468871701d6 0x122c216885f0a26) (w 0xf1c1e9861a90bf 0x92c13c82ee9a5b 0x2b7a13cc6810ae6 0x17444244adf8d4a)) (q (w 0x37c612482ec9ab7 0x29da4b3c2cf12cd 0x134464a4e03919e 0x251447881810a5a) (w 0x2adc3558437070a 0x14342394ab7890a 0x388e21b8c949c43 0x196a712c6c30d0d))) (q (q (w 0x1ad43054e27884a 0x216434c80588c17 0x33fe67f891e80b3 0x1f8a6dcc6c31b71) (w 0x34142394e298a1a 0x34160748bf917a2 0xd526c9c5cf1b25 0x2f41d9435581b2)) (q (w 0x12c5fa87429c57 0x7b40b680390702 0xae44f181e903e2 0x3a421684710fc6) (w 0x9b436882fa97eb 0xe041d485c902da 0x2fd45d287430e6e 0x174c4e587e308e2)))) (q (q (q (w 0x126434b878d108a 0x2b7a716c42d01d2 0x79c0f888570ae2 0x215464988149c5f) (w 0x43410982e51c5a 0x28d42304e2d905a 0x355a719c6091c63 0x43410982e51c5a)) (q (w 0x11de23b83869aaf 0x46a716c5330735 0x113271ac04d0316 0x2acc42a4e3789e2) (w 0x334271cc7fb10ae 0x3ba668c36b06c6 0x3be15c82b502d2 0xce419881a9119d))) (q (q (w 0x1be4024839a9c77 0x27e4484870d0822 0x372e1848dca9c7b 0x38fe21f80f508fd) (w 0xde202dc1df00b5 0x2342016c02d07e6 0x2f4a720c1c7039a 0x24341a24bd38bd2)) (q (w 0x12cc22f83a31c7e 0x334469084371792 0x23c471f85270f3e 0xe8c5e4878f0d4e) (w 0x10dc259845f06c6 0xe8c66588588747 0x10dc22f836910aa 0x270a1d1c4e50966))))))) (q (q (q (q (q (q (w 0x122c485490d8ae2 0x332e3448d649387 0x21444248437190d 0x1a242428491094e) (w 0x260c5678cfe990f 0x223448c4983870a 0xd34668898310ae 0x117422f84f90746)) (q (w 0x21444248855086e 0x12442538c870f82 0x84c3c784850956 0x321e40a868d0a62) (w 0x21544c18cad10ad 0x117c29883690746 0x117428084f915ca 0xe8e40a868d0966))) (q (q (w 0x2b41368161199d 0x14f429d88e90566 0x11fc0f8850701be 0x1b34353882d11e2) (w 0x215c1c480591846 0x12cc29882130f1a 0x33fa02cc8490bae 0x1643558531179e)) (q (w 0x13e457285ef0746 0x12cc22e84e50a02 0x2ec64388150d1a 0x2f3a02cc8150966) (w 0x336c49e40bb8d4a 0x2ee42088b6c8747 0x283c1ca85b10a1e 0xdf41e68e1113f2)))) (q (q (q (w 0x7c41d183691092 0x17bc05d88570b9a 0x140427c834d15ca 0x212c422845d08be) (w 0x6f4416868d0f1a 0x214434a8c87102a 0x9b40758e3c8747 0x15b42b58bb90572)) (q (w 0x283c2d8850f0cda 0x7c41be83cd1c22 0x36ca1e6c5d70d2a 0x2ac434381250ae2) (w 0x1a3427c86bf08c2 0x56a49ec6a5097e 0x118455883f3024a 0x181a4c1c68d0a02))) (q (q (w 0x33ec63284070c96 0x1af42bb8635159e 0x24f431ac6a515ca 0xe1c1e688571306) (w 0x20b41d184bf1092 0x214434a891f037a 0x1e34425884500b2 0x321c40a85310426)) (q (w 0x1e40dc81e480b3 0x27cc69e815b0636 0x10ec34281250a02 0xe1c21c86351562) (w 0x214434a891f037a 0x162203cc531086e 0x215444681258c26 0x1e422d834d06de))))) (q (q (q (q (w 0xf3442b86350a02 0x211442483870bae 0x10e4109878d1096 0x14c448f81bd105a) (w 0x214434a8c87102a 0x37e203cc059086e 0x215444685d30c26 0x2054109878f081a)) (q (w 0x21521d1c079097e 0xe8c42b8cad1a7a 0x1e421d8c3909ca 0x49202cc81500b2) (w 0xda442a888d0ba6 0x84c03c8059069a 0x21641c08d4480b3 0x1c4c17280770e86))) (q (q (w 0x37e41ef84e91562 0x32b43098b850b12 0x211442a888d0ba6 0x1a5421588151096) (w 0x164643843710a2 0x20541c68d3d0426 0x10ec69e40798876 0x1c3452c889c824b)) (q (w 0x2e1414382851bf2 0x215463a888d0c26 0x175c02880e7024a 0x10dc42880791092) (w 0x20543c6884b108a 0x1e610980590f82 0x184c6fc8c050b11 0xaf2073c855111a)))) (q (q (q (w 0x216454b84e51996 0x1e7c15182e500ee 0x1a344f781d903c2 0x7141298d8480ef) (w 0x1a34073807713de 0x16403c85d70f82 0x1de4248213102a 0x1824092c5e512e1)) (q (w 0x21640de8d568747 0x2b942b983a3152e 0x139428084f910a2 0xda422f84610962) (w 0xe343e088150d1a 0x21542e980e68c6b 0x1a3403c80770c6a 0x1661098059102a))) (q (q (w 0x1de2c48c05152d 0x1e66c1835317ed 0x12c2a080af0445 0x95c6c240e78316) (w 0x192e3e0863584a6 0x33fc0f88a5f1c5d 0x95c205821b105a 0x2154345853104a6)) (q (w 0x205432585d70c26 0xf2450e8a288c97 0x34f46638af3027a 0x2276345840b19fe) (w 0x17944b580590a62 0x215440a864b1092 0xaf249ec6090c26 0xd342c98b930d02)))))) (q (q (q (q (q (w 0xb946ac88511486 0x24f46638c930f3e 0x192c42485e512d6 0x182430988550d16) (w 0x213c27688150426 0x37dc68d42bd80b2 0x234a325cd3d1926 0x36432588550ba6)) (q (w 0x1adc4f38907089a 0x216454f86670d6a 0x212c42287c1152e 0x127440a82130f1a) (w 0xaf402c884f09da 0x234e5f08b9c8c97 0x13b415e893d8ba6 0x227215ec059109e))) (q (q (w 0x215434582a703b2 0x14c402c864b057a 0xdf46824059902a 0x14ea15ec6930b96) (w 0x1062247c48f082a 0x71410f86fd0312 0x21cc08d80ad054e 0x2b5a20cc0511136)) (q (w 0x1864005464b95aa 0x2f74111489d8c2e 0xd3c20c864b050e 0x2a8c1cc839b1bea) (w 0x35c3a187570706 0x21cc3d880d917e6 0x2b5441484651136 0x221c0288da1094a)))) (q (q (q (w 0x19d46144419901e 0x1b143618cc88c97 0x157c0cd89a68eaf 0x260e45084211522) (w 0x269e6d181d50ee9 0x215a52fc1db0ee9 0xbf442b4a91965a 0x2b5e30588d09547)) (q (w 0x2bce42b82cd053d 0x385c3ba81db1a9d 0x19d45518a9515e6 0x215c16686af1522) (w 0xccc183892c9523 0x19cc5964aa38672 0x215c17e82cd1a9e 0x3cc4d38aae95e7))) (q (q (w 0x31f416188050ce6 0x215c4d482fd059a 0x297c55749a795e6 0x19cc163817901e6) (w 0x2bcc4d381fd165a 0xbf454882cd1352 0x19d459649a790ae 0x269e42b89a714bf)) (q (w 0x22da137c26f0495 0x206445f4a918dea 0x1fcc3d98cbf0d66 0x2abe19988a91522) (w 0x2abc579cdf50545 0xa341984aaf9562 0x301635386e496db 0xcc41468a250fe5))))) (q (q (q (q (w 0x22fa63acaaf0f66 0x22a463a86f11ae2 0x69c3f94c759562 0x2abc63a88b7190f) (w 0x37d46144aaf95e6 0x22a43ea8cbf18eb 0x33fe15186b30d1a 0x1ecc67f8a89117d)) (q (w 0x2a465488aaf064e 0x1ecc67fc3011295 0x1acc18188be9a0b 0x6b468283389a37) (w 0x348665f88b69a0b 0x22a45488d1b1a0a 0x1f5463a82a30d1a 0x7a456b4a91955e))) (q (q (w 0xad444d88730f62 0x2b5e34b82f50cde 0x31d636a860b1b29 0x19c36e83a70471) (w 0x1a9c4ab892d177e 0x203c63a88bf061a 0x221c06f81e715ae 0xd4c1ad82b7056a)) (q (w 0x10ac337842f06b2 0x2ad422784531162 0x346c17a88730f66 0xe9e2528697120e) (w 0x1ecc1858a251511 0x19c45d287688dbb 0x182c2bf826b0c4a 0x1b7445f8a970daa)))) (q (q (q (w 0x346c17a88730f62 0x1a5c22683a701b2 0x184c54c457f894a 0x714224857f056a) (w 0x2abc17a83a7053e 0x210454886970fe6 0x25e445f43a7934e 0x2c4c3ae83030a2e)) (q (w 0x39407080e90532 0x21cc3d882b3056a 0x1126252869705ea 0x2fdc0b1844b022d) (w 0x9ac0fc870d1396 0x22fc04f86d512f2 0x2c4c3968303119e 0x1ec414c829b055e))) (q (q (w 0xbd444d88730f66 0x13ac22484f11a36 0x58e252869709da 0x23441ad80d908a1) (w 0xadc2b4856701c2 0x21cc3d881630ce2 0x1a5c68d82f51136 0x58e27584f1094a)) (q (w 0x111c22286131849 0x210455783a702c6 0x58e54884a5134e 0xa4469081a7149d) (w 0x1fcc0b185d3101e 0x22a20b1caaf1a36 0x1c520b1c1631562 0x58c579426184c2)))))))))) (q (q (q (q (q (w 0x33c44728a9282c7 0x111633e8cc0874f 0x22fc223c6f312c1 0x112635886b31a36) (w 0x111e18186c1088d 0x145e3ab84fb137d 0x235a2bfc0ab0e49 0xbbc4c182a71a9a)) (q (w 0xb6417a85170dbb 0x383434684850dea 0x12b444384a51152 0xb6c3ea84991162) (w 0x1b72396c7b302c6 0x121437a82d90f66 0x221c28b8e0d0d1a 0x22c425288a9095a))) (q (q (w 0x58c16d87d50932 0x1bd41908a8e8a2f 0x22fc39685170842 0x221c22487b3074e) (w 0x1f5424c88b1095a 0x210434b848505b6 0x26f21d3c163134e 0x221c4d388410832)) (q (w 0xb6c3ea82d9101e 0x321c19a441982c6 0x106415882210506 0x1f5444388ed00a2) (w 0x1bd416c880f05b6 0xbd40b189a71082 0x157c291894a8833 0x12d421086f5066a)))) (q (q (q (w 0x1ecc20c8c870a2f 0x38343f9441985ea 0xa9a20cc4191152 0x36140e281cf1bea) (w 0xcd428b8283110e 0x203c16d87d50f66 0x145e0b182d90dea 0x139436ec609152d)) (q (w 0x145e64385168e5b 0x233c46f872d14e9 0x141c30e85170642 0x22fc20c8a0b0daa) (w 0x1a5c3d98449088e 0x1bd40b189a71082 0x1ca40c7811a8833 0x27c28a871117f6))) (q (q (w 0x7b418188cf117e 0x1ec44f182b3118a 0x3a444d88730f66 0x1126298880f05ea) (w 0x141c4f98b451151 0x1d5c1258b470376 0x218409c82ef0d86 0xcd414682951296)) (q (w 0x112437a87b3034e 0x22c407483a705b2 0x210416d87d50832 0xe9e3f98163134e) (w 0x346c53b8a511991 0x106630484e50d96 0x1b2c68d8cb10fe5 0x50449444498c12))))) (q (q (q (q (w 0x27cc2c88d2c8a2f 0x22a4346843908c2 0xe9c45b844909da 0x29da224ccc90832) (w 0x1ca630486cb1a36 0xa1446fc07304b9 0x310c0ad86d504ce 0x27c0d182f5038a)) (q (w 0x1acc70182ed13e6 0x22a43898789117e 0x1ca427684ef09d2 0x17bc2fe85ff0fe6) (w 0x1ecc3d884190892 0xb64407889b10e6 0x58c34b83a7116e 0x99e30489a71082))) (q (q (w 0x10dc45880e91aa5 0x22a434688750856 0x22dc25586b3153e 0x1a5c16d87d5074e) (w 0x18244d3884102c6 0x10dc2958dfa8833 0x64c512867f0d06 0x1fcc346815b10ea)) (q (w 0x22dc3d984ed1152 0xfe41fa83c7074e 0x2ff220cc419117e 0x2ecc49e88bb1bea) (w 0x346c35882d9101e 0x18240b184190d96 0x2bfa133c2670fe6 0x183c31a825701ce)))) (w 0x2a5c2e184198956 0x21cc207853304ea 0x142c1eb83c91136 0x449917e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(19,574473397201542202150809305240),(22,125358554259597),(28,3763460089245669244944),(41,9740061028098951421956),(42,9740205143287027277828),(43,1460496911638618596537382763282436),(44,105563653152809),(45,70126147015730145602445445),(46,864790645600198802),(53,756688309946753156),(54,900803498022609028),(55,60453338465722317271195801),(56,900812294652502148),(58,990898031430869125),(59,604179122219364580645621506084),(60,1360487031358295631337547246395140041548546052),(68,14942214005766452543494),(72,9445602261633785372806),(76,3732416491514034475475223639154761),(77,1153027619828457632),(78,95668115996806),(90,120956816408721),(93,1148552061170540754),(97,9445804952208547651729),(101,5598247143644374306629473311858710),(102,55531914469417),(109,19948530510336330769154052),(115,257520848017082000808675057681),(119,688330328327437770552456183826),(120,10256777044239291965458),(129,968374536876777616),(130,819742003801809042),(131,8449559144797226287238),(132,963870386419859607),(133,117659959255191),(136,2393581841383643347899954636202005),(145,887268507200036900),(146,1062975421309165769),(164,1794195),(167,106115087179830),(175,4686004453566807547935),(177,1035934029516808294),(188,117658147291287),(200,783714856385847430),(206,9003024538846994514121),(208,88521223381088),(218,445886603035172886),(222,1148535015250239645),(223,75566940559930968700682390),(232,3837377684775725506565),(252,10847144907794660253730),(262,819750800968704162),(263,8264956589474239889504),(264,1035927981531652258),(270,4095645584566042001416),(281,70126146975193350909771939),(283,2743307479841811935775876164741025327001182276),(285,1107986675685253289),(304,30830781559936236193562640),(307,1067479568477495398),(311,128654740119714),(313,9445602261633181343881),(314,77380624464303882124443856),(316,1031449120714539162),(329,97318121750662),(336,8449617691592382103648),(345,34088551759894),(349,125356406538345),(350,633902372935540777143270563865),(356,977398229208604758),(368,4161200135),(377,130307900031130),(397,1148544913740710054),(398,7084410011900531949695),(413,89070240825411),(416,531473140380360726),(417,250093812170447533423001124868),(418,887298196832829572),(419,109412279795844),(420,950348591616016516),(421,1022406185653944452),(424,2150185509078721673959301611405318),(426,3394597273063909433349),(430,11953868503918762827780),(431,106114617524378),(432,11953940565911115702276),(435,69823436044571310682349701),(441,1026937276964864197),(442,954875284611965060),(443,1026932878649892996),(444,1026937276964839556),(447,179226167279687),(448,179227241021511),(449,179227241136199),(451,14362935495),(452,15436677319),(453,15436792007),(455,292183169190877664491053064261),(459,98530701312902803938115592),(465,1031448573777617005),(467,1035951622306832486),(468,463904850170945558),(474,4685909891718998056985),(480,14942340130748496445506),(481,117110941851817),(482,923326993851793540),(485,106115020169253),(486,17115778057366090004492059910343041030),(487,986377388634980484),(488,1058434982672908420),(490,128657491853447),(493,436900846807654432),(501,1153052362061488304),(510,6913040420),(515,100067035119783),(516,968378385838825625),(517,134152700993689),(518,69823915664425224804671622),(521,18445188629502782599727253331441336326),(523,1513254010118275088),(524,148380393909095913701639284617153582800921),(532,1008921229187940496),(546,1153061707574919358),(547,140202833797313),(548,348491351503125338506537616804477495746585),(554,8560320693827207323812),(557,120960776315076),(561,117110337872036),(571,122610110759111),(573,999917878962077846),(576,1153061708111863998),(580,463922444504834121),(583,3579091739247999787025),(585,486444290798067748),(589,604183655912936430039031283893),(621,9076897086833958805714),(625,999920078253867162),(627,4685909893919766388768),(633,262472305979671137239970709570),(651,1148555358631370909),(652,12913288357382577635358),(660,1144037465621479638),(661,1008928926708973726),(662,1144037465621479582),(663,1144036915530088606),(695,14499618279578013556770),(703,29017097583528271606431750),(710,117110941868213),(715,1062977070777794724),(718,553993337607725124),(733,1071984270166769830),(735,138003206545613),(740,495452590638030889),(773,7181475932),(786,1648378493627318318),(787,1648386740300103726),(794,59928282996761),(795,9445881521098727104687),(796,1144045712696983723),(803,604186980938614244832480403494),(805,138001662779545),(807,87971467575389),(815,69826371108926),(867,35667149056307537937506339),(876,3837319124235667931153),(877,4685936913316762279977),(878,15905841244),(884,1153061708313116862),(885,3800421139085892444185),(891,14352044320389790793794),(892,14499438098204019703812),(893,14647012050793696116740),(894,1582191373794258791636246970105860),(895,14610172612439680614406),(896,14794766178158820032578),(897,15089733908562725355524),(898,15089787958356128956422),(901,14351918195407746891782),(902,14462598659850004201478),(903,3219733),(904,14794640053176776130566),(905,14499618272979467206722),(906,3763523139640452431888),(907,3252551),(910,1148547112495489214),(911,140204242903215),(912,3350807),(914,29017097570010325697298438),(915,1783443596394037264),(917,3350817),(918,15906611327),(919,3252519),(921,3350823),(925,89070240825351),(927,3252549),(930,89070240825423),(932,1076457628526428294),(933,33551602663466231138893870),(934,14610298737421724516418),(935,116561655046169),(936,900808995714924616),(937,15053020595190753755202),(939,138004145995878),(940,1416241615949024695872086655212401595296907270),(941,8052374124127189899089050991738886),(945,1031423831544315944),(947,1144003375592931454),(950,1026909785281298532),(953,89070912028804),(954,1035916984536039526),(955,963859390498111574),(959,954852191243370580),(964,17114341546),(968,98966919331972),(970,126456052408487),(973,7121298997547969519769),(975,105563989098628),(977,819744202422255670),(978,529870376669163829950157144080),(994,729666712316706840),(997,7121298996998213705881),(1009,423386199433338905),(1012,128657491853468),(1023,16778535071),(1026,7010591510957521068184),(1036,1148524018590261382),(1039,1126028562656436378),(1047,12349513765),(1048,972888033719558289),(1051,9482725438311479287972),(1059,1053962173800874068),(1062,35667112131297494145056841),(1070,986377389238960260),(1071,95043462222458291947203576251559880482925205348466692),(1072,7121226932256075022470),(1074,17114341530),(1076,6789217030038277103708),(1078,8486529183691675041897),(1080,1031445275444158665),(1084,9003002017000365596813),(1086,125906229469337),(1094,125357211844645),(1096,1031445275377049801),(1098,8560230603689764896913),(1100,40878710350326970631920519491712385170),(1102,130307497607301),(1104,122606016749714),(1120,8449599696438547857609),(1121,117657945514073),(1122,3468384250457521315862),(1123,3579060208551909056537),(1124,4058752127206357917737),(1125,531485236082286662),(1126,69822255308815611099938950),(1127,106115691053190),(1128,2150158270771006118228631549427716),(1129,486445941139406889),(1130,9076798003793328914582),(1131,125355601207443),(1132,77379960349964539169898641),(1133,486445941139456041),(1134,55617265910073566033616981),(1135,635066924308709412),(1136,1153051262549884977),(1137,463904850171019305),(1139,120409476751517),(1140,4058752127205888016406),(1141,120957017776285),(1142,126457260343401),(1143,1098999269854716051),(1144,9076798002144061595846),(1145,117661167190105),(1146,35667370430758769427669033),(1147,75566055071195379099230367),(1148,1004372544080232558),(1149,100065961246871),(1150,463901001410486308),(1151,9003042553245503996037),(1152,9076770979996407218326),(1153,8302007727800892956829),(1154,1098997070630109253),(1155,414379549934166035),(1156,2150158270771006118235229424582662),(1157,423386749323616326),(1158,9003074084491282948260),(1159,101716973527080),(1160,128106594992228),(1161,117108324352147),(1162,954858789118541908),(1163,9003033546046450606276),(1164,56631627382820),(1165,12416524441),(1166,69823399088026170202333318),(1167,1144037463540572278),(1168,47834460618772),(1169,1031449123533430937),(1170,8302007716801951219848),(1171,1098999270056067285),(1173,1098979476296245411),(1174,869292046204256390),(1175,8560158545546373832840),(1176,869295345141883030),(1177,9076626847212655263888),(1178,105015240040582),(1179,1125988427864604806),(1180,1148555359436677303),(1181,8560320698775009566884),(1183,16577446042),(1184,855785096552333462),(1185,1098997070629994643),(1186,8523368657784919367830),(1187,9003074085041173471428),(1188,9408812373323179147414),(1189,106114751643782),(1190,16778477631),(1191,8560118008751278309512),(1192,1148518521636069520),(1193,1107991623554752662),(1194,8560118009301034098824),(1195,1148524020670529670),(1196,124809335472341),(1197,1022374296796299300),(1198,9224480051571094888658),(1199,572024229395619902),(1201,77380661420849016429740166),(1202,1148524020201087126),(1203,1099004215442186409),(1204,67103352950441143751065734),(1205,1062977070777671843),(1206,15235195044),(1207,7932955736241769619603),(1208,8707908163813708046537),(1209,70124745022643749386526856),(1210,137451235696797),(1211,9445881511201578803369),(1212,69825297104947),(1213,139653010940059),(1214,499958389490360388),(1215,70126220906306276448059542),(1216,59380540940324),(1218,633902378359527612239668691078),(1219,9371815289185559822430),(1220,9445881511203122495678),(1221,8707921674611717644457),(1222,1099007517265797316),(1223,15704875175),(1224,9003074084491282948259),(1225,8523265057397478129798),(1226,1108014716520554694),(1227,1148522920622030982),(1228,1040457422299799716),(1229,73752924596188818204934349),(1230,1004400035360940166),(1231,47152018080079915230937104),(1232,38084041293688384998473734),(1233,869299743725060230),(1234,9445602264932320223377),(1235,126456119599206),(1236,137451906982042),(1237,3800358072196287201288),(1238,855777398158975122),(1239,995412628389208211),(1240,100063477383175),(1241,1040457422434017446),(1242,968375087236694169),(1243,7933005281335362977945),(1244,554002134774620196),(1245,73753035317191153861034117),(1246,328785314464317460),(1248,455615133428830169469295992983),(1249,51682885673030),(1250,3246955742287815188500),(1251,3136275277845557878804),(1252,9445602261084834889862),(1253,31435797948646747076239365),(1254,29319956425911907836411924),(1255,486445391383535689),(1256,414379550068875332),(1257,17047142519),(1258,968375087236694163),(1259,1099008066954502308),(1260,125907034874025),(1261,414379000178352148),(1262,1040435979876753577),(1263,7859263336088862007430),(1264,463926292795432998),(1265,391847256133091353),(1266,1582191373794443236556237485244420),(1267,486439343197167636),(1268,436897548071485460),(1269,255045572327589054522597621764),(1270,57181517684777),(1271,15369412772),(1272,9076870067984168173734),(1273,14295670948),(1274,129205569773722),(1275,1153049061915754607),(1276,31435650374687562276347921),(1277,1098999269787607241),(1278,1098997070764351684),(1279,106115020169380),(1280,73752740128746430969446552),(1281,609136625549358428175966994597),(1282,1148545463832297670),(1283,3246874668697624141832),(1284,70125113957525223174881433),(1285,69826907979838),(1286,7248511027),(1287,4353868500592994476102),(1288,905324691513983121),(1289,134705677983913),(1290,120957017759891),(1291,16040419490),(1292,140203236565190),(1293,1099004218328064201),(1294,129207650459860),(1295,4353827965997123420182),(1296,633895425966095133300089233584),(1297,65289927187904618030112904),(1298,869290396399935622),(1299,109962438172777),(1300,990904078744895620),(1301,109961364119641),(1302,64986884076261718455615622),(1303,77379960363496781145694330),(1304,8560284664479895593158),(1305,9076793500193768792262),(1306,14832099436),(1307,1076430138118160446),(1308,1076465322825826422),(1309,9408879919619665952902),(1310,9076653869361651900585),(1311,9076798002144061104275),(1312,16778608703),(1313,50583374045252),(1314,9445602257235738886297),(1315,1153027620231053345),(1316,9445881510651823202480),(1317,1153061705292841120),(1318,1153027619291398207),(1321,134155788001443),(1322,116558433886297),(1323,71335072974976157388144792),(1324,468429892825489444),(1325,50583441154115),(1326,117110136447129),(1327,138001662795957),(1328,23575750731575332173905926),(1329,900812291498090536),(1330,8781690636508180562086),(1331,9408902454662783312048),(1332,67103352950386161659338793),(1333,38387195193896963911598121),(1334,2576128491667288936085706539925510),(1335,58337681387912967446831238),(1336,1058450376641183890),(1337,123158725328985),(1339,15906726078),(1340,486444290798067732),(1341,7969898764534040232089),(1342,104465954168967),(1343,8191327264457341984921),(1344,292185285143130405016711774231),(1345,125357211328553),(1346,869295895434625184),(1347,118759605084295),(1348,1148524020200898694),(1349,117657945448533),(1350,112711620190370),(1354,9076766462650938220691),(1355,8523710556),(1356,486445941139071012),(1357,3984965149813551734820),(1358,31435797948646749693878342),(1359,67077457846357),(1360,3837386668332527419400),(1361,77378373727311667160940678),(1362,69826236915797),(1363,130300315967573),(1364,35667112099754152328241177),(1365,1144024266716463193),(1366,8781695141208057897161),(1368,14295695541),(1369,59380540940329),(1370,50583374045204),(1371,628943363688156646739169968217),(1372,8264871011734195830873),(1373,9002979499001893167261),(1374,1008928926708801727),(1375,7895936130260004798553),(1376,16443228314),(1377,9076626847213192265872),(1378,7099155351487940967603626408411166),(1379,4990007617582793537179848369430674),(1380,3286111874179291240596150509764612),(1381,138003475005653),(1382,1026943871617933408),(1383,1148547113166889158),(1384,454903697760395272),(1385,604184865318429938479321612420),(1386,468404600568045576),(1388,1582191373794258791633498526580740),(1389,5192928283521803088329183917916185),(1390,14757827656764711682078),(1391,1148545463832297638),(1392,1153051262548844593),(1393,999917878961684551),(1394,128657491853504),(1395,128657491853492),(1396,69825498636350),(1397,382836206641291283),(1398,71939609662749817773015190),(1399,3579064689608527872017),(1400,2576128492272046993798200480104454),(1402,35667149065323534627414051),(1403,4685909892270431838278),(1404,2576128492272047016320048250077190),(1405,76775201828336747751743524),(1406,274854729019128883985483579438),(1407,262470492148165809933201719312),(1408,40878466961410817424006821977403351122),(1409,48380189507591),(1410,819750800968704165),(1411,609123930056743459323696586760),(1412,40878588658345829868817308748528033828),(1413,9003074084491283243209),(1414,436899197540278292),(1415,1126017567338725527),(1416,1053962173263708200),(1418,69826907758642),(1419,8523792463),(1420,572024230804463647),(1421,572010485097603098),(1422,427891998285537300),(1423,172883715516359266756832274683508545830942),(1424,53332488683599),(1425,866587045224714681586307809300),(1426,7971249444727512928366731219976212),(1427,3837233542096906035205),(1428,53332220174368),(1429,75566940622965967837773956),(1430,134153372098741),(1431,4353900032386247475235),(1432,3837251552646923583513),(1433,468400752277372933),(1434,396351403905458196),(1435,1098984424232886436),(1436,486445941138989091),(1437,118479416146543790589607942),(1438,35808206343969747867618013822442468038230304407556),(1439,12215287927),(1440,1153027620230922289),(1441,9445746397716005068960),(1442,51682885672982),(1444,468396903650959368),(1445,9224435015574619504751),(1446,1148524020133961878),(1447,1148524020133961894),(1448,604186074244249558057103949956),(1449,19607695129203419520865495694713159684),(1450,9224480056518695936215),(1451,564532698138107373520033136656),(1452,144294679174493007316924108101138809782288),(1453,9003074084491283210404),(1454,31435318297265438485454873),(1455,31435318265738591692202009),(1456,3579064697305511960584),(1457,628911625031406149845175746576),(1458,50033685340228),(1459,3246847647099859902472),(1460,125907034890421),(1461,6789217030038277103684),(1462,1153027620231119023),(1463,1071984270166646947),(1464,1071983718397567139),(1465,314473646569812784415519219732),(1466,31434395847458016481959944),(1467,1031441425005715620),(1468,64080447601127274652033046),(1469,1153061708850094302),(1470,292185285143085369019565654038),(1471,33551602663466231138893873),(1472,499956736397221924),(1473,4501537032622934736915),(1474,58830852235305),(1475,8523404677778193956936),(1476,8302025743298310185120),(1477,633902075020948267349203140680),(1478,1076430138118160478),(1479,77380034168492421826535621),(1480,990904631185113245),(1481,1062977070777917636),(1482,572010484829167641),(1483,4501537039771236974642),(1484,32644834507276465109377092),(1485,1076460377775333538),(1486,57181383442473),(1487,572024230268117079),(1488,8560320693277451428004),(1489,391847256132993049),(1490,14499438109751106387972),(1491,1764762774112797123438590556241924),(1492,129203757678755),(1493,8523364153085176242329),(1494,262469585527588075253608267780),(1495,105565465780308),(1496,4685968438514153873433),(1497,137451705442451),(1498,212947450041573385342862540804),(1499,160627567726412864958653021312499385942020),(1500,54429986775078),(1501,1040457421293019305),(1502,8707908163813372436644),(1504,35667370430758769427931209),(1505,604186074354943536047022768328),(1506,7342335617775384059926),(1507,3579091736497542848537),(1508,9002970490153102155909),(1509,572022031244836955),(1510,604179726793211598816805068946),(1511,9408947497256395530450),(1512,33249297426088779860983830),(1513,8707894637617837539461),(1514,2576170576490284032236265043787782),(1515,9003002018649968648388),(1516,4353854988144777797702),(1517,65289410746632245154619542),(1518,16376045605),(1519,1040435979809480854),(1520,7248568412),(1521,105011884245086),(1522,6161744005855139651654),(1523,1098999269653364805),(1524,1098997070630109277),(1525,2150175607069896720337866078683142),(1526,3914960668636651497293875316981847),(1527,274854729019137892834475524142),(1528,119687567288492211101597762),(1529,118780098020886115820675078),(1530,160627900459416695916788569122126245863430),(1531,1159776239023060614091099775593485391796158468),(1532,3247018808627530489881),(1533,1582191373794627758048966672064521),(1535,436900846605959193),(1536,3800421132487614578713),(1537,4353827965996116385811),(1538,9445881521099197046974),(1539,572010484829167686),(1540,134152566677657),(1541,436900846807162889),(1542,1153061709118496927),(1543,954873085386924164),(1544,69823915659915026832359586),(1545,1098978926540431493),(1546,4543811938369848537169740828442656),(1547,1108014716520554662),(1548,8560158544446459527332),(1549,129208120172745),(1550,980477830959744093445263982598),(1551,972878685253345416),(1552,9445881521098995540151),(1553,968391031162069145),(1555,77077212341178725563400278),(1556,134153372082329),(1557,125906430894243),(1558,1148552060566462679),(1559,8117486214727653785732),(1560,8560118005452542083217),(1561,1026937276964839561),(1562,1040432681274597526),(1563,9445881518899301408958),(1564,990909029500354713),(1565,74357719596934553291792550),(1566,60755311621173496046141574),(1567,963875879346937881),(1568,396351403905458184),(1569,7951019038277249810684646955024390),(1570,807172572689278726433300611094),(1571,1148555360443310255),(1572,1153027619828457648),(1573,1108004270019068039),(1574,1144042962843959422),(1575,17282032968886920331012282139814264840),(1576,1053962173263970376),(1577,77078245480477031539237026),(1578,9371761233896812986494),(1579,9445777915215808602288),(1580,1040432131384615062),(1581,1148519072331587753),(1582,51683154108442),(1583,117110874644633),(1584,7785341243557791547526),(1585,970580657874948922719985008662),(1586,633902378359595186578265948374),(1587,35666558697448435058401305),(1588,69826908110942),(1589,589330793883280211041428635680),(1590,1107986675685179551),(1591,120956816351372),(1592,999917328065290387),(1593,9076870068535265927331),(1595,1148544913740734662),(1596,70125077104573321095487640),(1597,73753182891143743537709225),(1598,1107991623554752678),(1599,70125113998062017867710609),(1600,1112518865903722660),(1601,122608365330550),(1602,3800421132487614603289),(1604,900812295256481924),(1605,19608181976366408559500213862661472272),(1606,1144036915731415198),(1607,7896021708000048857174),(1608,9371675658906151977086),(1609,15369437365),(1610,990910679573217461),(1611,117656267997263),(1612,9445881513402145833161),(1613,130857454854279),(1614,135802639523993),(1615,869287647083937937),(1616,999920078253867165),(1617,1004390688505438348),(1618,120410818715788),(1619,4685936917165052977193),(1620,9076667383459068715158),(1621,9408879927316784357544),(1622,6913040425),(1623,1026937274548166740),(1624,14698397853),(1625,633895425966095133299619405969),(1626,1099007517265797284),(1627,9224480056518897189027),(1628,9076820519591300816919),(1629,531454995149824019),(1630,137454725636271),(1631,67076988084309),(1633,16577372324),(1634,15772164271),(1635,15369412741),(1636,1053968771273293926),(1637,138004079018197),(1638,118210453495961),(1639,38085258972452033805811718),(1640,8634058128326315778182),(1641,1098978926540431524),(1642,3579064689608527888401),(1643,1031430429688012966),(1644,572024230804963375),(1645,14295670821),(1646,4353679326865300561939),(1647,1053968221517553861),(1648,100617462030500),(1649,90716957892709),(1650,15235104922),(1651,125351573872676),(1652,70730204146705235390537890),(1653,125357748199465),(1654,1053965472738410592),(1655,1053962173935091798),(1657,9224480056518695903379),(1658,604185469892033728732838142116),(1659,12953501750),(1660,1148524020603748521),(1661,1148547113099509926),(1662,1148544911861538985),(1663,106115691323526),(1664,905319193217540233),(1665,7969822190145161535621),(1667,1044962120432017571),(1668,1153052362330144913),(1669,73753109104161951946784925),(1670,1053967671761666148),(1671,7822234731705210650708),(1672,534855083523274103454310801542),(1673,1053962173263577112),(1674,1153061708313092311),(1675,7711207445555250233352),(1676,869290396399902854),(1677,1035934029986095206),(1678,1031443076353794181),(1679,954875284611965091),(1681,118208037306515),(1682,1144031967324332116),(1683,8560226109437932511365),(1684,1031443076219551945),(1685,436900846807425041),(1687,999920078253891741),(1688,2576168112700570624422408457125954),(1689,963835197349601287),(1690,4686004453566807531547),(1691,69826908110910),(1692,572010484829167638),(1693,117110270763161),(1694,125906967765138),(1695,2576168112700459921436119235354674),(1696,531476438982516743),(1697,900805694293991495),(1699,7895778485578060464195),(1700,257520848090868980952139612177),(1701,1582208708279871308746537518120969),(1704,8560262138234951311496),(1706,8449581680390435315910),(1708,118209782194323),(1709,109964048539749),(1710,69218973125754597615673497),(1711,53332153114692),(1712,454916894517534793),(1713,9371774751293033300094),(1715,104464141959315),(1716,2576158204948905274243567503949862),(1717,572022030372397118),(1718,973056536625236998777043206148),(1719,574474000999981850562608422937),(1720,69825767153749),(1721,125357748953229),(1722,3247009785483343634437),(1723,4686004479955556556838),(1724,29319919509874975954878481),(1725,584377823914875376269286883422),(1726,134152700993705),(1727,1582191373794627735529869023584265),(1728,4021827107815978278944),(1729,67076987985997),(1730,328789163828871193),(1731,999917878961954963),(1732,116561655931021),(1733,33551455076002842580369454),(1734,7010550969764110590098),(1735,531485236149411907),(1736,7969822195093433688209),(1737,3800358068347996520473),(1739,14647012054643261980678),(1740,1153052362330144817),(1741,1153052362061512813),(1742,973056536625236998775969464324),(1743,106115020128409),(1746,9224480056519232798924),(1747,19608181959034339802322495421376831510),(1748,990879889623326860),(1749,468429893161033796),(1750,125357748199527),(1751,887299847174111366),(1752,604186074318050032504494243974),(1754,4353854989794112364566),(1755,8412706208291128672397),(1756,138004078960837),(1757,1108019663920128210),(1758,604185469892033728732838142157),(1759,1108014716319080658),(1760,1837528577391312962),(1761,1044961021390299300),(1762,15906726042),(1763,990900230655549573),(1764,1022438076189417653),(1765,9408807857626910466201),(1766,89070643503128),(1767,9445804936813304217769),(1768,905332938588864598),(1769,15369412645),(1770,15369412771),(1771,134155788001449),(1772,4523291815260892398415288331763778),(1773,1004423123963994230),(1774,16845807780),(1775,8338716544721338269859),(1776,1004350551364132889),(1777,16040419495),(1778,7895737939986670592079),(1779,963835197349601359),(1780,123160269340827),(1781,42540468498610616692500909568696778909),(1782,633893310382813301946463813784),(1783,9445804948358646309065),(1784,137454725611683),(1785,70125372288515545213771921),(1786,134705610276964),(1788,486445941139406884),(1790,9002875899166422532248),(1791,1053966022695166087),(1792,1103503964563890262),(1794,8634085154322931490912),(1795,120960977207453),(1796,9445777926760882086064),(1797,896315288739037256),(1798,1013428127954018461),(1799,9076667383459068944550),(1800,463924643527991334),(1801,76773209737630265895862390),(1802,8449581673792694001800),(1804,8301994201055736569992),(1805,117110270763177),(1806,69823915650907828718575762),(1807,9003015531097983959236),(1808,38387748641263419956707350),(1809,990910679707459765),(1810,1108019664524165330),(1811,9445804950007443751057),(1812,4685909891720541560857),(1813,70125372288515545213837457),(1814,257520848127785009090075869192),(1816,9002970490152766398572),(1817,9003078578194030821503),(1818,3579064707200713932817),(1819,396363501956341828),(1820,1035953271507058796),(1821,9445602261634255102086),(1823,9076770979995400216723),(1824,2150158270771006118232481115291654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480544,get4 s2480544 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480544 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95c10d81ed1211 0x15040c582530c1e 0x226c43987b1152e 0x22dc25582d9101e) (w 0x58c16d87d5074e 0x1ca61eb89a71082 0x2aec230836f0bd9 0x13b4454868d086e)) (q (w 0xb642e1872909ca 0x1fcc1d388b702c6 0x22a43468a0090eb 0xf9c476872909da) (w 0x21d413a83e9083a 0x144428588b10892 0x22dc16c880f0a1a 0x58c16d87d5074e))) (q (q (w 0x112645f83c904ce 0xfb41948da91295 0xf2413a865507d2 0x1944523853e84eb) (w 0x32fc45d43ed881e 0xca40aa46519152 0x2d44328472982c6 0x70433a872913e6)) (q (w 0x92c17780090376 0xa544a588610272 0x9d41f68659051a 0x282c63482f50c3a) (w 0x22dc25587b30892 0x1a5c16d87d5074e 0x99c4d3884102c6 0x22fc35987f30792)))) (q (q (q (w 0x1a9c60a86e884eb 0x68c0a6896304f6 0x21940c38193144a 0x206436087890606) (w 0x1ecc1e387f304ea 0x1f541d388b70956 0x252a0a6c16305b6 0x1ecc18f82ef0272)) (q (w 0x9d60a6875702c6 0x1c542cd81c50439 0x1a2c2b9839b069a 0x221c2f68051073a) (w 0x19642e1840f084a 0x2ba4288861d0caa 0x22fc04f8a0b0daa 0xbd468d8303119e))) (q (q (w 0x1ecc65e8a25066a 0x22dc25582d9101e 0x1a5c16d87d5074e 0x99c4d3884102c6) (w 0x87613a814d0eae 0x19642128635110d 0x10f465084e5152e 0x282c57485071162)) (q (w 0x22fc17a88cf0c72 0x50428b8cb105e2 0x1d5c13a821d1992 0x22dc16c880f0f66) (w 0x1a5c16d87d5074e 0x99c4d3884102c6 0x234a0a6c7f3029a 0x99e2e9821d8c26))))) (q (q (q (q (w 0x331c03a88bb09ca 0x2ecc09c8775013a 0x32f417682490fe6 0x203c3d9875705de) (w 0xf240a6832305b2 0x62c382427582c6 0x104c3a584ef0a82 0x18943b8850b0a22)) (q (w 0x1adc27486ca87db 0xf7428584188893 0x226c43985410a7a 0x1bc445f82d9101e) (w 0xe9c45b84ab029a 0x145e0b182db0faa 0xf5c30786350eb1 0x6243f98cb11992))) (q (q (w 0x21cc3d885170316 0x9d419182d9101e 0x12ac0a686f1117e 0xb6c3ea83a7116e) (w 0x44c6c0451782c6 0xa64599822111a2 0x142c2f8826501c2 0x336436a82b3056a)) (q (w 0x1ec428b82f703da 0xb64407889b10e6 0x53437888bf0d66 0x1f541d388b70956) (w 0x21040b1869705b6 0x286c3ab4265934e 0x5043f945178d02 0x18e432b841d1992)))) (q (q (q (w 0x37d428b82ed05de 0x170c2e988ed1176 0xc8c16c880f04ca 0x53437882750656) (w 0x996364860902c6 0x11840dd868305d9 0x332409e83f30eea 0x56c658802b02aa)) (q (w 0x22a43f9868d13e6 0x99454b8a9f09ca 0xcb419183a7116e 0x22fc359827502c6) (w 0x124a0a6c14d0de2 0x53442b41638c26 0x5040158a28829b 0x1172132c3c7194a))) (q (q (w 0x8ca13ac4370966 0xbf43e541fd83fa 0x1bc44d289508467 0xccc67f83388657) (w 0x28944678b6c874f 0x20a228bc3a70346 0x12e4511414d829a 0x194625f8d5c8c73)) (q (w 0x48668c81211261 0x2ba406f82f51951 0xbb2364c50d08de 0xa4419a472985fa) (w 0x1dc645082ee8eaf 0x285c17647758022 0x1b9437387750f63 0xb343c347758d82)))))) (q (q (q (q (q (w 0x143cf47cb8f16 0x1f2c3eac00f001a 0x2d0a3e5c78b14fa 0xbf43cf47f38dea) (w 0x3c002800d0f96 0x176464d478b8f16 0x1dec492878e8f97 0x1dfc24e84a50f56)) (q (w 0x3c002803d001a 0x24923bdc4850076 0x1e3c242803b007a 0x1e1c70687708f57) (w 0x141c3db8a0b05ea 0x240423d867b0d4e 0xf400687ab157e 0x1a5c020800f000a))) (q (q (w 0x1dc63bd84850f16 0x1a9c29684d104e9 0x1e9c480847b0ce6 0x1dc400b8ab90922) (w 0xf400684850ef6 0x24c020800f000a 0x2a1c16d879e8ee3 0x3c002800d0f0e)) (q (w 0x1eae27680168ef7 0x203e3f180e91399 0x1174414c68d0f0d 0x245429a846f0856) (w 0x22c074880f022e 0x1e2c34b80950126 0xbd449f480f89ca 0x1edc4bd8a0b1083)))) (q (q (q (w 0x11ec28389010d4e 0x1dfa42bc041007a 0x5c42b887389da 0x215e0078005001a) (w 0x21d6339867908fd 0x2452443c6f10dcd 0x24c04584ed1052 0x221c3b34829812a)) (q (w 0x1174215846f0a1a 0x1400684ed122a 0x254049808b001e 0xbd4414879f09ca) (w 0x1e9c07480930a56 0x373434b877110ae 0x3400b878b0ef6 0x21ca44dc00f000a))) (q (q (w 0x20a4272889b124e 0x3c002800d002e 0x3456588729137 0x22a6272800f000a) (w 0x3c002800d0f55 0x6c001871901ba 0xa6414d85350236 0x1e4c01889e3178e)) (q (w 0x5c3d3878b01d2 0x1eae0078005001a 0x226c33f845d10e5 0x203c41488a90f56) (w 0x5c27288570f4e 0x1dec6e68005001a 0x1e2c34b8771001e 0x143437887668f57))))) (q (q (q (q (w 0x3c002800d0fc6 0x3702407c78f0f16 0x19a414c86cb0e06 0x1e2c3c9879d0062) (w 0xb640f887829053 0x19cc35282a3029a 0x20a415c8adb10af 0x35c06c80e9101e)) (q (w 0x276c3c3878f0a12 0x1a5c3f1850d0ece 0x3c002800d0f16 0x215e42b878a901f) (w 0x14006880f002d 0x3c3bd8dcd0f56 0x16f41be814c901f 0x794438858f0f32))) (q (q (w 0xa8c15388c705b2 0x116c22e842b0cfe 0xfc007800512b2 0x21ce346878b0082) (w 0x1e0c1d482f50e39 0x5343c582a305b2 0x1c76020803f19f6 0x140427c83d50a56)) (q (w 0x3400b877310e6 0x1e2c0748465000a 0x1a34007877b1b9a 0x254049880f122a) (w 0x17bc20948738116 0x135c28085a907aa 0x1dcc22e82b9173e 0x19bc333843305de)))) (q (q (q (w 0x14ec23782f50856 0xed471082f905ee 0x1a3443987b70a1a 0x3400b87930062) (w 0x1eac34b8771000a 0x1dec6e6878b01d2 0x24c4078915001e 0x1eba219c08b012a)) (q (w 0x10cc3c3480f8bb2 0x13440aa44338f1e 0x87a439c97b0a5a 0x1e0c1d886fd144e) (w 0x7141a68023022a 0xa9c226844f05b2 0x19e421589070546 0x1a9c480847f0efe))) (q (q (w 0xec3c9879d10e6 0x6240c581870126 0x1dcc3c7853b081e 0xf423d85070a7a) (w 0x1e2c3b887ab0082 0x3c00b877b1b9a 0x1e9c3c38005001a 0x16fc1ea41158866)) (q (w 0x14343f189150d8a 0x1e2c04a80930116 0x19ec23f87a70d86 0xec60208683007a) (w 0x4541d886c10ecd 0x3400b877b1b9a 0xae208ac00f000a 0x19bc0a683b18b52))))))) (q (q (q (q (q (q (w 0x388430e846f1876 0x1b043db8b9f0a1a 0xfc340867b0d62 0x1e0a219c78b01d2) (w 0xe464d8cd50bc6 0x2e7c2d4861d0f66 0xbe433786670572 0xed4710846f05ee)) (q (w 0xe343c580e90a1a 0xeac33b8e1e8b7f 0x1bb464d8c3b0a56 0x18bc3528093007e) (w 0xbd408a87b30757 0x260401285808ef7 0x226e0c58d788f57 0x2cd4620801b00ad))) (q (q (w 0x1e3a02bc7930062 0x16143c387af13b2 0x7600e801f1153 0x46401080231151) (w 0x226c02b8ac9003a 0x168c0f881f50f06 0xe3423284730ef6 0x45421985bf0ece)) (q (w 0x3c002800d002e 0x9a421a866b0856 0x19bc4f180e90572 0x763c586970ee2) (w 0x1e7413480311341 0xeae1d5811480af 0x25f42c083e31759 0x11841a683690f5e)))) (q (q (q (w 0x2f4430e86ed0ce6 0x19ac215879d0062 0xda423043e389ca 0x7d41f1886d0d12) (w 0x150427283ab029a 0x45c08d801b0152 0x143c23380570316 0xae417a801d0a0e)) (q (w 0x1194215866f13c6 0x10cc2df876701d2 0x140068017022a 0x1e2c34b8771001e) (w 0x1e4c3ce8d7e803b 0x92c3c440578f16 0x1e3c3c3868d0e3a 0x25400e846f0a0e))) (q (q (w 0x16fc3b384c501d2 0x373408a84650992 0x1e2c34b8771002e 0x760078005001a) (w 0x4d454b8b1b1b81 0x1c8c38287931342 0x62c01882690e22 0x13b448381890f3a)) (q (w 0x454258877f0ee2 0x5c6e6801d0f4e 0x2a60078005001a 0x1bc418d86811809) (w 0x1aac24188730c5e 0xf0c3c181f10f66 0x24c020803f007a 0x1dcc3c781870f16))))) (q (q (q (q (w 0x10dc002800d001e 0x132c3c3831b8f4e 0xadc15c82f50152 0x743c58697022a) (w 0x1ebc4d987b28153 0xa442f582388757 0xf8e01f803b05b2 0x1ecc4e589b30f5d)) (q (w 0x1e7410f81f115b2 0x10ce3c5803f0f26 0xfc2e985cd0755 0x19ac2b58b248757) (w 0x1c343a3837f0b5e 0x7c411082630e0a 0x1e4c3ce803111c6 0x98c11044678f16))) (q (q (w 0x72437e8b5313ca 0x1ecc4d987af1396 0x1e0c1d5843308ce 0x12c43bf8b0d07c6) (w 0xfc3c9879d071a 0x1e9c34b8771022a 0x1e3c0c4818b003a 0x384002800d002e)) (q (w 0x2a4089810f0f16 0x7263c3800f1b9a 0x14040ad83f31401 0x2af424143e38d1a) (w 0x87c3d9831b0d56 0xf44f981c51356 0x1e0c21b87990082 0x1e9c3c583c3144e)))) (q (q (q (w 0x1e3c08a84cb003a 0xc6c27c8c2e8637 0x1e1c0e484cb07c6 0x61c3b980a90226) (w 0x454002800d0116 0x87a054c00f1b9a 0x1446c289ab04c2 0xe6420a8cdb0393)) (q (w 0x289c0288b61073a 0xd341bb89d90f06 0x1400680171402 0x1e2c3b8800f1b9a) (w 0x1e9c08a84b10f32 0x9861e3868d003a 0x174418dc7630f5d 0x1e7a1f9c00d0bae))) (q (q (w 0x3c002800d04c2 0x98427c877284c3 0x9860078005001a 0x1e0c219c0511541) (w 0x7141f982d908cf 0x1aac15382a3029a 0x139429e85070906 0x1e6421b8041007a)) (q (w 0x743d381150962 0x1e2c3b88dcd0d1a 0x3c002800d002e 0x1d8c1fe87ae898b) (w 0x34355814d0866 0x168e1f981c50f16 0x3421989190635 0xc6e1f981c50f16)))))) (q (q (q (q (q (w 0x28642e0895b0f5d 0xd3418d87b30c5e 0x168c241852d1402 0xfc01e81c507e6) (w 0x1e6421b80930082 0x743d381150962 0x13140078dcd0d1a 0x98405489f3098b)) (q (w 0x442130c7870faa 0xeac20c41118dfa 0xf7415182d90f06 0x1e4c3ce8a970a16) (w 0x44220cc4ed0f1e 0x1e0c0738b5302da 0xecc0e282d90b86 0x3641a682a70546))) (q (q (w 0x120c215844f089a 0x380420c87670d4e 0x15044838507081e 0x1e7401e84ed17fe) (w 0x1e9c020803b0f26 0x45426580a9003a 0x1dc4130877f0f1e 0x5c6e6878b0d2e)) (q (w 0x1e1c0078005001a 0x4463b889e88153 0x2b2459d8b810da9 0x1e0c1d584ed01ce) (w 0xa9c15181c505b2 0x1e3c08880d917e6 0x1e7401884430996 0x1dc46e681150f26)))) (q (q (q (w 0x19bc33487a70d2e 0x2a43c3829b0532 0x3400b85110f16 0x141c700800f000a) (w 0x372073c03d003a 0x27ca06ec0030e32 0x119a088c0230636 0x1e3c4f983c3038a)) (q (w 0x1e64355814d0b96 0x245421b84b10906 0x10401e850701ce 0x1e9c0078dcd022a) (w 0x2543c58787003a 0x2452073c0930116 0x7c3cc84510962 0x24c0458119008e))) (q (q (w 0xc6c6274261812a 0x12c44f9879907e6 0x36400d8023122a 0xab444d8ac904c2) (w 0x39c66c86d705f2 0x454002800d002e 0x1a5c3b8800f1b9a 0x19bc334801d0f4e)) (q (w 0x2a43c3829b0532 0x24c04580950f16 0xfcc2c287ae81cf 0x4443d989f30ae2) (w 0x1a1c06e80210046 0x132c22184370d1a 0x4543c980310f32 0xa6c14c866d1b9a))))) (q (q (q (q (w 0x743d386a70f0e 0x3407387670d82 0x1e2c054800f000a 0x13b4267882881bb) (w 0x10401e84830a0e 0xa6c06c866f0cd2 0x11d462941118f16 0x1e2418181330222)) (q (w 0x12c43bf878f10ca 0x373408a801701ba 0x1b0400e87a70d4e 0x1400680e70ece) (w 0xf5206ec0a9001e 0x1314301818707c6 0x1dcc4f987d50f12 0x1a3424186870a4e))) (q (q (w 0x27a448a84370962 0x1d9c35386c101ba 0x2a4337878701ce 0x10401e801d0f4e) (w 0x1dc404a80930116 0x3c002800d002e 0xb6c558401d822a 0x86c053821e8153)) (q (w 0x1e1c16d8126814f 0x3760cf803b007a 0x1400e87730faa 0x289a00ec00f001a) (w 0xa4411c40e78fe6 0x170c01f803b05b2 0x1ecc31485ba8223 0x39c2e68dff022b)))) (q (q (q (w 0xfc2e181110f06 0x141c00e81a70082 0x1dcc06e8dcd0fc6 0x1e2c0078005001a) (w 0xec21083b28223 0x1bac08a42618082 0x10401f82610f32 0x203c3d941158f16)) (q (w 0x9863c586eb06a6 0xc45fa866d1739 0x1e0a18dc78b0f26 0x17943d7831b0bd6) (w 0xd3408a82610f32 0x4442728dff1486 0x343b980dd1b9a 0x1dc400e800f000a))) (q (q (w 0x72088c78b0d2e 0x141c23284431bda 0x1e2c0078dcd0fc6 0x37408881a70dea) (w 0x14006800f0ee6 0x34002879f003a 0xb6c09740dd801e 0xec01e84b7035a)) (q (w 0x10401e88748223 0x1445ba89bc822b 0xa0c16c8783144e 0xe343c583350666) (w 0x1e9c0888dcd0dea 0x3c3b981a701ba 0x745058005001a 0x27c2130c78b0d2e)))))))) (q (q (q (q (q (q (q (w 0xfc01e89450d56 0x95c54b431b8082 0x7c410d8b8909ca 0x1e0c1d5831b029a) (w 0xcd4199828305b2 0x9843cc84b50dea 0x1a5c28386d30c3a 0x69c3c580dd0f4e)) (q (w 0x14006800f0ee6 0x364a130c01d0d66 0xa0c148878303e2 0x743c586f5066a) (w 0x1a0c3d885c08637 0x1ecc35584830d0a 0x11ec25a87990636 0x10401f803d04c2))) (q (q (w 0x3743d381111b9a 0x340078773034e 0x1eca130c01d000a 0x1c4c3d7861f0f96) (w 0x2b41cb834f06a6 0x1e4c3ce804d023a 0x1e6430e8771163a 0xf4283847b096a)) (q (w 0x1d7400e87a70082 0x35b218dc75f0e2e 0x1c4408e826b008e 0x1d94395831b031e) (w 0xc4591875d0ec2 0x1acc3c586970daa 0x14c43b8879d0f26 0x141c23d84b50f32)))) (q (q (q (w 0x743d38041007a 0x98417a8a0b16e6 0x37343b886970d66 0x7406e87a70222) (w 0x63e3c7800f0f16 0x1e9c0c784470ecd 0x34007801d01ba 0x37aa0c7c78f000a)) (q (w 0x380461384830d06 0x1d9c29086a70de6 0x3c002803d001a 0x9860d387a70082) (w 0x10401f803d15d9 0x1a0c52086d48637 0xc6c241861d142e 0x289c21987b30d56))) (q (q (w 0xf423d84b50f32 0x1acc15381c50082 0x98415182d90f06 0x3743d381111b9a) (w 0x1dcc3c58697003a 0x1e3c002800d001e 0x1453281e48637 0x796020803f001e)) (q (w 0x173410d86f51681 0x18740f2814d03e2 0xc6c28386d3130e 0xb640e286b30f06) (w 0x1b3404582a3054e 0x343b981a704c2 0x1e9c3c7800f000a 0x1e2c34b801d01ba))))) (q (q (q (q (w 0xb6403c878283cb 0x261c3cc83330ba2 0x141c25a85490d66 0x1a2c70081150f5e) (w 0x36413086cd03ca 0x1dcc0d3818f01ae 0x343c781111b9a 0xc40078005007a)) (q (w 0x1a5c04587930f3a 0x1e9c00e87710f16 0x261c49f40dd81ba 0x1a9c28388a10f1e) (w 0x10dc2578c4b08f6 0x10401e800d1c1a 0x245400e878b0d2e 0x22c04a809301ba))) (q (q (w 0xbbc302824a807b 0x44604a800f05d6 0x13f40d3887902b5 0x1384361814b07aa) (w 0x2454346800d0d06 0x45604580950126 0x69c0ad8a8d00f5 0x22c007800509fa)) (q (w 0xbb43b9814b812a 0x344c38111022a 0x1e2c34b800f000a 0x24c06e8915003a) (w 0x1dca088c08b012a 0x16002800d001e 0x373415e819d0f31 0x1dc43c5800f035a)))) (q (q (q (w 0x24c06e89150d1a 0xf43d3808b012a 0x1e0a006c01d0de6 0xb6c16c8dcd1552) (w 0x278a0c7c78b001e 0x38641998dcd05ea 0xec007800d031e 0x37448a878b0d2e)) (q (w 0x1e9c04580950126 0x3600e86f3007a 0x63e0d682db1c31 0x35cc61b8cfb19bd) (w 0x3423088570f66 0x13f40d3815b0976 0x10401f80051206 0x10ac08886f30d1a))) (q (q (w 0x19bc15c88c505ea 0x3a434b877108de 0x37448a818f1b9a 0x7404580950126) (w 0x1e9c3c5800f0076 0x15fc111400d807a 0xacc5c080570236 0xbd428a89e31762)) (q (w 0xbb43c180e70f6e 0x4540e282d90f12 0xc44f98ab10296 0x55428387710f3a) (w 0xf43d380e9001a 0x3c01d818f1b9a 0x1e3c0d3878b0a62 0x37448a800509fa)))))) (q (q (q (q (q (w 0x7404580950126 0x179c32e40058f0e 0x185c329400d8522 0xc0c3608c04801f) (w 0xc62ec814c803b 0xe2a01dc59f0711 0x15c40a6403d8b3e 0x1062bb814c807f)) (q (w 0x53202bc5b50299 0x16dc0a6408b8c5e 0x2562de814c8127 0x53206ec5b90299) (w 0x17040a640e78b76 0x4562cf82108223 0x5320a5c59f0f29 0x176c0a6418f8bbe))) (q (q (w 0x796356814c833b 0x532108c59f0bd9 0x17740a642618bc6 0xc6e2f0814c857b) (w 0x5321c4c6ab0299 0x16cc0a6438b8d4a 0x816102814c872f 0x5321d5c5790299)) (q (w 0x18c40a643d58c52 0xe161c2814c87c7 0x532104c2090299 0x80c0a641ff83fe) (w 0x82e105814c8407 0x532103c2070299 0x26cc0a643f3928a 0x111e4bf814c8833)))) (q (q (q (w 0x532233c9990299 0x28140a644759322 0x133e524814c898b 0x5322a4c59f11d9) (w 0x2b3c0a645719426 0x15e6584814c8aef 0x5322bfcb6f0299 0x299c0a6458596e2)) (q (w 0x16ce5ad814c8b47 0x5322dacb0b0299 0x264c0a645b7970e 0x16ee580814c8b73) (w 0x5322deca190299 0x275c0a645bf981a 0x176660b814c8b83 0x5322edcc1b0299))) (q (q (w 0x2f7c0a645dd9822 0x17864c4814c8bbf 0x5322f1caad0299 0x28ec0a645ed930a) (w 0x18a631b814c8c0b 0x532317c91d0299 0xd9c0a646319132 0x18de683814c86cf)) (q (w 0x532352c9390299 0x31dc0a646ab9956 0x1bb664c814c8d5b 0x53238cc9470299) (w 0x23340a644818902 0x1d7661a814c8e3b 0x5323afcbab0299 0x167c0df47659406))))) (q (q (q (q (w 0x8de11b814c837f 0x532206c40d0299 0x27740a647719776 0x1e0e62c814c8ef7) (w 0x5323c3cc730299 0x35bc0a6478b9b62 0x1e4e4ca814c8f1f 0x5323caccfd0299)) (q (w 0x2f3c0a6479995be 0x1e9e70e814c8f3b 0x5322cfc59f1c71 0x2adc0a640bb8176) (w 0x536486814c8f5f 0x1ec6319830b0dd1 0x2523d9cac708fd 0x1ede18d81e5040a))) (q (q (w 0x1f2e2f584251be5 0x14f23eac4b108f1 0x20b23f9c5111632 0xdfc597480f99ee) (w 0x2fd438b89e51053 0xa145fd86ff0572 0x17340f8821b043e 0x73c24948578d42)) (q (w 0x21b6138820c90cb 0x233a04ec0050139 0x1449b4873800a 0x2266002899c90eb) (w 0x1d22450c0051295 0x1440c4749800a 0x22a600289569033 0x24d2458c005132d)))) (q (q (q (w 0x144d148b7800a 0x22fe00289689177 0xf12430c00510c1 0x141a443c5800a) (w 0xf4600283d08693 0xd2a1e7c005079d 0x141a2434b800a 0x2176002885c868b)) (q (w 0x2caa463c0051391 0x1414948cd800a 0x16e600285b88527 0x17b2467c0051449) (w 0x1451645ed800a 0x1816002860491a7 0x29ba472c00518c1 0x1454448ed800a))) (q (q (w 0x2436002892c9207 0x242317c0050c5d 0x1438e4091800a 0x24560028d108e3b) (w 0x277a48cc0051a31 0x14206491d800a 0x1e2e002878a881b 0x38ea492c0051879)) (q (w 0x146d74929800a 0x6460028190925b 0x41a49ac00519a1 0x147094107800a) (w 0xe9e00283a6926f 0x48228bc0050a2d 0x145514121800a 0x2743ff832e800b))))))) (q (q (q (q (q (q (w 0xe24343493990e6 0x794165493d886e 0xe3426484588597 0x11bc44d80390856) (w 0x3a417b82f908e6 0x25162868531076a 0x251e10f824f0441 0x2724a5c2431bbd)) (q (w 0xccc13881730182 0x67c6c689188183 0x15fc51c82c492a3 0x3dc04e457f8412) (w 0x256607b82c292af 0xc9616f8325121a 0xcaa04dc2d50135 0xc1448c432b8612))) (q (q (w 0xbba182c09b0662 0x2464097495b90e6 0x258e25883f292c3 0x1b8a4b4c31b01cd) (w 0xe1471f497b8116 0x65e0cb88a092ff 0x41c22a4305860a 0x22c37249838876)) (q (w 0x115423049858716 0x115634483691742 0x337c30c850114ad 0xfc3cc498799da) (w 0xb7c50449898062 0x264e6168cde9323 0x1dea4cac4f9130d 0x8141698a111176)))) (q (q (q (w 0x266612483d0932f 0x254a4cec8cf1031 0xb4641282d1193a 0xb4407b88a10465) (w 0x247a119c8530fde 0x8cc41e86970152 0xd6c42f42d1904a 0x1b1c5c28589195a)) (q (w 0x184c54c8d8310ca 0x71434588b5159a 0x22942168d9f0546 0x21ac3d488ad05a2) (w 0xb6c45c86b31126 0x20f44058697123e 0x1d92168c8250466 0x220c2db86c7831e))) (q (q (w 0x22d430988651302 0xa8c45286770d16 0x367c64e8ab1038a 0x202c34b891f05b6) (w 0x11944128233107a 0x28740aa42d185a2 0x83c558813d103e 0x1fbc0d08d9f0c96)) (q (w 0x1a5c48f82db05a2 0x8ce4128233107a 0x1fbc42981a11031 0x9c458242338466) (w 0x262401f85a30b2a 0x17b645085ec85a3 0x1afc325cc470b7e 0xfc1c58a1b19da))))) (q (q (q (q (w 0x268e68a8386923f 0x185c48f861919da 0xfc04584c505a2 0x6a445444c58062) (w 0x364248fc9030662 0x10e463241a98352 0x48a4d2c683086e 0x13246854123839e)) (q (w 0x195c3b283d50712 0xe741cc840f06f6 0xc401f834d0b22 0x26344ca8a008b23) (w 0x1446c282830b22 0x1f444418a730bae 0xc4405868d0466 0x2094150843b038a))) (q (q (w 0x26344ca84608b23 0xa8421d859106d2 0xc4412868d0466 0x20922c8c82513e6) (w 0x10cc441499593e6 0x185c2b98125134f 0x1a3423084f9130e 0x20942e682330fa2)) (q (w 0x261c1b489a6930f 0x26540e282a10876 0x276440585910b9a 0x20943f7858d101e) (w 0x338a2c8c2330fa2 0x261e2c888b50c26 0x27fc4d3cab31015 0x22d43098825130e)))) (q (q (q (w 0x48c23049878b22 0x22c4d2879d1c0a 0x261c34686f10716 0x22d43098acd1016) (w 0x48e41287ef0b22 0x1ebc26685bb1159 0x13cc33f8437031e 0x139452c84611402)) (q (w 0x1b2c2b1866b069a 0x1acc46d8b850b12 0x202c56681231172 0x1a34221889310d6) (w 0x22d43098233104a 0x26540e289870b22 0xa8a091c8250786 0x1e76412859185b2))) (q (q (w 0x220c5fa86ab1159 0x184c0e78a9910ca 0x1bc426288b5159a 0x2294252886b0f52) (w 0x8cc3e8880b0246 0x2fd2262c83d0d2e 0x1a5c54c87af90ca 0x1d94420878e930f)) (q (w 0xa8401f8031027a 0x209441e82330fa2 0x184c56689869083 0x11c41bd8841116a) (w 0x1ea421680e90fde 0x1f4440584a510d6 0x71441e86970466 0x16dc2b186c69083)))))) (q (q (q (q (q (w 0x184c43288db1106 0xe2440588b5159a 0x186438c46c7915a 0x1441cc8ced069a) (w 0xdec2db86c30bae 0x10fc0a487650d0e 0x1b1c150803f0062 0xa9c42088ad0712)) (q (w 0x229425284c51172 0x1f443ce880b0246 0xa864128b2d0466 0x187445c86f10039) (w 0x3941d488e905f2 0x8cc3e885cd03e2 0x1c7c4ce8774898b 0x12c37f46c78de2))) (q (q (w 0x215a38fc75b0442 0x87c21980a7008a 0x1ea426282a7038a 0x17340f8889310d6) (w 0x12943ce880b0542 0x8cc3e88123114a 0x13164128b2d107a 0x1b4445c86f10dd1)) (q (w 0xea447482f50c3a 0x22b43f180e90a0e 0xa842e681f1098a 0x1e744058b2d107a) (w 0x1f444128123114a 0x20bc4c042a18466 0x184c559880b05b2 0x2094150868b116a)))) (q (q (q (w 0x2a5c30288b8898b 0xd6c1ac834309d6 0x16242c180c71106 0x27fc0e2820f0926) (w 0x48c45288930f52 0xa8434588b50c26 0x1dd614884c5104a 0x233c09e864f152d)) (q (w 0x184c30287ef1172 0x220c26285710522 0x1a2c45a87750ba2 0x20944ff820f0542) (w 0x2cd417b8b588c0b 0x112c36a80a709d6 0x79c3598a9706b2 0x22e45c285890c3a))) (q (q (w 0x63c35585e3012a 0x261c44188ad0b6e 0x202c56681cf10ca 0x1ea434b84c50c0a) (w 0x2294252889310d6 0x19dc11987d10246 0x1a2c45a86130ce6 0x272119c8250542)) (q (w 0x15fc00b827700ea 0x235c3948c7d12ea 0x220c14f87ef031e 0x73c54b849309ca) (w 0x19cc09188a51016 0xb3434588b50c26 0x1a9445c86910d66 0x8cc41e82a10cea))))) (q (q (q (q (w 0x4041074017904a 0x8143db8c19070e 0x5c18d8783132e 0x20f41508677104a) (w 0x18144d340178466 0x1a2c45a8613002e 0x31f200bc8250542 0x5c429407583ca)) (q (w 0x40601f8124802f 0x48e05a887502a9 0x5ce0b981711281 0x246410089c11261) (w 0x8ce378891e841f 0x35d44e380d700f1 0xa864c68c4c80f3 0x131620884ef0a81))) (q (q (w 0x2ca460e84ef17e1 0x100420285aa8aff 0x18162768b208b6f 0x2132327c88b093a) (w 0x12b45ae46a5892a 0x1e0e14889908eeb 0x14fc0c388190fcd 0x1244236479d87fe)) (q (w 0x16da3d4c4030802 0x2a723dbc46d0cd6 0x171e20083ff0b8e 0x227a3bac5d70ee9) (w 0xe1404a47d1962e 0x2c3a247e78712 0x2ef23f7c0150026 0x746f4480b87ea)))) (q (q (q (w 0x1b040d1895b0c66 0x69c37888cf0f62 0x234430401d9032 0x12ec00b4819812e) (w 0x69e0d380168977 0x5a379c6f3002d 0x1bd400b44bd897a 0x150e2a180168deb)) (q (w 0x5a0d2c1a5002d 0x1bbc00b44fd89fa 0x106e20d80168ddf 0x5a27fc4ff002d) (w 0x107c00b44fb89f6 0x14862908016883f 0x5a28ec51d002d 0x149400b451f8a3e))) (q (q (w 0x153e2a780168a4b 0x5a291c523002d 0x151c00b45458a8a 0x108621080168a8f) (w 0x5a211c423002d 0x109c00b454d8a9a 0x15462a88016884f 0x5a2a9c553002d)) (q (w 0x12d400b44c18982 0x12de25b8016896b 0x5a2aac555002d 0x152c00b44af895e) (w 0x6b60d680168a97 0x5a27ac4f5002d 0x146c00b44f789ee 0x66e0cd80168a37))))))))) (q (q (q (q (q (q (q (q (w 0x5a0ccc199002d 0x6bc00b4195832a 0x6ae0d58016835f 0x5a2b0c561002d) (w 0x156c00b45578aae 0x15762ae80168ab7 0x5a2acc559002d 0x14c429440178abe)) (q (w 0x14ae298852a8a53 0x10a2296c5310a59 0x14c426444298a62 0x140e29885028993) (w 0x132a0d8c5310361 0x14c426144cb8a62 0x14c604789368987 0x1ec22afc4f91a5d))) (q (q (w 0x10746f747b18de2 0x161698004904b 0x6a2417c4b912fd 0x5d40b941a985be) (w 0x5d62f5878282e7 0x3882254c4a91c69 0xb5418247838d36 0x1b1e18186c6860b)) (q (w 0x34d2107c2df041d 0xf1c6de483d8d3a 0x99627c82649083 0x1a92219c5cf0865) (w 0x5840af484d8d3e 0x5860b08a6082bf 0xb42429c32712a1 0x1a8c64542d18062)))) (q (q (q (w 0x26634c809890af 0x21ae26081ad0ac1 0x27445083e30cb5 0x15840bb81af10eb) (w 0x10044e148838aae 0x174454e48938806 0x128420083ff114b 0x22d659b884a915b)) (q (w 0x197245cc5210f49 0x10043db491f8842 0x1f523dbc69f0806 0x12ec2064937870a) (w 0x1a542de87d0881b 0x25042e587b69283 0x25462e887b69283 0x14441a87951005))) (q (q (w 0x2c5c1cd80e9113e 0x225c2e8895108e6 0x21ec1c386951282 0x12f425d888f0f92) (w 0x10041ff8485095e 0x10ac48249418806 0x10041ff846d072a 0x125440e868d0806)) (q (w 0x25d64a085d1120b 0x25fe20f84fb0aad 0x1f424c3c43708b9 0x261c27a87ef16f6) (w 0x2044ba87a50712 0xef41dd8087010a 0x2074346897f077e 0x25d643d88971282))))) (q (q (q (q (w 0x2dec0458d150fdd 0x1a4434a889f0f4a 0x21404089750d1e 0xefc1de83bb010e) (w 0x1f42347c94112fe 0x22dc44786e90d2a 0x1fbc51085db07aa 0x10842ab801709ea)) (q (w 0x25044bf868f031e 0x159434985b68d1f 0x225c34789758b8a 0x26463488b168d1f) (w 0x155c4c684f50fdd 0x25fc21083690bca 0x1a3e34786891282 0x265621c84f51929))) (q (q (w 0x172c44784950f6d 0x1fbc5bd838b0d4e 0x25fc4c8889f132a 0x1a3e347887b1282) (w 0x227a4a0c1d90e89 0x1a3c40e497f9322 0x20740ee8b768d1f 0x207416c884a932b)) (q (w 0x22e444f4995932a 0x21404086910d2a 0xefc1de83bb010e 0x10041ff87749173) (w 0x12543db85bc933b 0x227c290888f070e 0x175c1c688b9162e 0x1ede34789951006)))) (q (q (q (w 0x116626884d908b1 0x1fbc27d89171435 0xda42f2898d08b2 0x21ea48bc6890976) (w 0x1ede34789170f6e 0x20d248bc8a11441 0x37c074889f169a 0x100c2008473162e)) (q (w 0x15942db49958932 0x200c0e785788b6f 0x22c14182930c12 0x63c26786ed0716) (w 0x2c5c44f85250b6e 0x22e43db88970842 0x6b409546ed8d1e 0x1bb4482887a934b))) (q (q (w 0x1bb6447868f1172 0x3a444f87951069 0x26744018473162e 0x11dc3e4887b12a2) (w 0x1bb424284bd0976 0x225c2018401111e 0x11de34788b90f6e 0x11dc376c5210fa1)) (q (w 0xeba23bc68f1172 0x146c1c285db126a 0x39a3cac4210976 0x1fba482c65b0456) (w 0xf8c1ea809d0a3e 0xebc1db8363120a 0x108425d868f1062 0x1fbc27d856086c7)))))) (q (q (q (q (q (w 0xe9404e845902ee 0xe9625d868f00ce 0xee449a84d1124d 0x1a3434783e3074a) (w 0x11661b184210976 0x147c1d289350771 0x116432d82930516 0x108425d868d0d1e)) (q (w 0x14943e8436386c6 0xd8c1ea865b0526 0x1714401887b0842 0x11dc2e185d30ba2) (w 0x1a3c45c87b7112e 0xfc4c94363903a 0x227a05dc4370176 0xd8e1b189910dde))) (q (q (w 0x172c05d83870b79 0xe541b4887b0d12 0x21ec2538b17113e 0x10041ff834d06d2) (w 0x11b444740bb86c6 0x1394230842b086e 0x100c20083ff0a76 0x27f43d243a586c6)) (q (w 0x21404084850922 0xefc1de83bb010e 0x11de1d2845986c6 0xd8a05dc6890176) (w 0x139461c468f9642 0x16de2e285b68f6f 0x212c20184ab0f39 0x1e7658b889f06c6)))) (q (q (q (w 0x20c640e868d0749 0x1e743e487b70d1d 0x207434684588d1f 0x129c41844598d1e) (w 0x1a3e1b1845910f6 0x223c22e842b0f51 0x63c35685e30742 0x227c43d84e50116)) (q (w 0x16dc63483950a76 0x100c202840107fe 0xd3405d889706c6 0x212a1d0c68d0d1e) (w 0xe842e988030786 0xe8640e80bb112e 0xe142ed8a331269 0x11742db86ad8712))) (q (q (w 0x2ec44b881d0d1a 0x1a3c253887b090a 0xe8424887a5086e 0x2141dd83bd06c6) (w 0xe861df8081010e 0x16dc25886ad1b91 0x20741d080bb112e 0x11de1d0867708ee)) (q (w 0x12fc47784e51641 0x2654425468f86c6 0xeac3a2868f0f92 0x11641b5881d0b6e) (w 0xd8c23b888f0922 0xe8433b80bb112e 0x11de1a6839488b3 0x21ec25385d1074a))))) (q (q (q (q (w 0x225c1d0867708b2 0xd8c20083ff0176 0x20d40de899e8177 0x1a4434b881d113e) (w 0x21c04280810176 0x2ee1df83bd0776 0x6f605d86051115 0x212a1b1c6ef0fa1)) (q (w 0xe86348889f0de2 0xd8c1d2c0bb0c9d 0x108c1db43638742 0x12e4291809d1a02) (w 0x11662458bd88743 0x193e05d88931115 0x1e9410986ab1095 0x2141dd83bd0c9e))) (q (q (w 0x25fc1df8081010e 0x1ab634b8b168d1f 0x10fc1a483670fdd 0x15dc2908479087a) (w 0xe9425a86ad113e 0x106431781ff106a 0x193c3d28389070a 0xeec04380850102)) (q (w 0x212c0ce83bf077a 0x22721b3c68f1006 0x227c04585bd1346 0x16544b388350d5a) (w 0xd8c15e81dd15a6 0x207434580bb007e 0x7844a042bd86ce 0x18be01885988aef)))) (q (q (q (w 0x14841a68a3f0aee 0xe2c6f38395096e 0x26741d2889f0f92 0x10041ff86970d5a) (w 0x2ec44584a1007e 0x200c2eb881d0d16 0x193e1b3887b057a 0x2074347c68b1169)) (q (w 0x10041ff84768e8b 0x175c05d888b0942 0xd9c43d82bd1006 0x1a1c35f897e857b) (w 0x164c30c87ef0882 0x1d142bb82bd131a 0x193c41a81e50062 0xaf601f881d0d16))) (q (q (w 0xd9e05d88ad1115 0xe1425a8421075d 0xe1425a83ae8883 0x222c2018de508ef) (w 0x6f4210818f0176 0x127422087a48c9f 0x21c04280810916 0x222c1df83bd0776)) (q (w 0xfaa220c18f0176 0x1fbc458841d1c56 0xe142ed8d150bc2 0x227c3d288350116) (w 0x20434886950d2e 0xef41dd8087010a 0x1d160c78363077e 0x12d42b088990aad))))))) (q (q (q (q (q (q (w 0x1acc64b88ad10f6 0x197404583e3113e 0x222c1f783f10ca6 0xaf444b83630176) (w 0x1ea6485888e8f3b 0x100c20083b7070a 0x1ea23dbc0bb1116 0xdcc61987b7096a)) (q (w 0x222c20184010f3a 0x21ea1b9c2bd0176 0x6f41b9818f06ce 0x21ea0dec2bd112e) (w 0xffc2e1818f153a 0x225c05d888b0802 0x366c2c04373857a 0x21ec04585d106a6))) (q (q (w 0x19843488745113e 0x225c1b180bb1116 0xdce1b981bd057a 0xd9e15e8367112d) (w 0xdcc1b3864f10f5 0x181421041bd837a 0x6f60de80bb1116 0xffc0de88a510f5)) (q (w 0x225c05d888b0802 0x148c3a441bd857a 0x155c2b086530cba 0xedc61983ef07e2) (w 0xe140c784210882 0x127425087a510f6 0x2040de84850916 0xef41dd8087010a)))) (q (q (q (w 0xd8c05d888b077e 0x108400b41bd857a 0x15dc2db8896857b 0xd9e0de881d0d26) (w 0x2d5a1b9c9750379 0x2041b383730d1e 0xef41dd8087010a 0x12d46c3881d077e)) (q (w 0x108c0d7801686cf 0x106c0cd801686e7 0x1afc23e87ef020a 0x227c37386830d7a) (w 0x20d425a83630d5a 0x3e448643ff86ce 0x1a40d6812f066e 0x18cc04e441b896a))) (q (q (w 0xffc341847d01fe 0x227c35386e70dd2 0x207416c841b0d5a 0x12d41b98367106a) (w 0x7c42d840ff86c6 0x1a4c20284010b9a 0x22a43e843ff837a 0xdcc1ff880301fe)) (q (w 0x12d40de869306c6 0x3fe4258367106a 0x10142008be519ad 0x171c5ab85cb103a) (w 0x222c0de86930942 0xeec1de80850176 0x2061df8081010e 0x1f2441a84b714fd))))) (q (q (q (q (w 0x204401899d07fe 0x3fc43d803b1096 0x6f434986ed037a 0x20422c888e8103) (w 0x100420180bb1116 0x272040c1bd0d26 0xe9404040858336 0xc0c16c8cf88103)) (q (w 0x30c44958114810f 0x22a4185830905b2 0xae205dc1dd0d16 0x3a433884710b4e) (w 0x3fe34b84a5085a 0x6f626f84e10d0d 0x15621b1c4d909b5 0xabc70843678a3e))) (q (q (w 0xabc2d743a58cda 0xc1404d43bb8cda 0xc1600a8ce88137 0x1dc410289d5070d) (w 0xefe1b28c7a877b 0x46003801103c5 0x15721ffc41f0ac1 0x2044f244018a46)) (q (w 0x101604089ea8807 0x1d3220dc0810dfd 0x20456c44418102 0x11f6040870a88b3) (w 0x1c32044c0810111 0x20438844d98102 0x137e040870489b7 0x1c4a2bbc0810ea5)))) (q (q (q (w 0x20438045a78102 0x171e04086f68b6f 0x13ca1e0c0810781 0x20448444f38102) (w 0x193e0408b3a8c0b 0x1c92347c0811679 0x2045d346ad8102 0x1bde04089a08ddb)) (q (w 0x310a37ec0810df9 0x2041a846ff8102 0x1c060408bfa86a3 0xd0a382c08114c1) (w 0x2045ea43438102 0x1c360408d4a8e17 0x3702388c08111a1 0x2045fb47138102))) (q (q (w 0x1d160408e408e4b 0x5823a6c08115fd 0x20442f41618102 0xf3604083cc8ea7) (w 0x1c7a1f6c08107d9 0x20403c471f8102 0x20605286ac80f3 0x1102052c6fb0835)) (q (w 0x1e961ae879d8e7e 0x1ea61c48437126d 0x566514887902b1 0xcd23dbc38b12f5) (w 0x3a3e4c1af052a 0x794343400f87aa 0x1f540c787948fa3 0x1e5621b8389070a)))))) (q (q (q (q (q (w 0x1f5627d84f51899 0x1fbe1b48891131a 0x200e21c84f51181 0x20763448cb519e9) (w 0x1bd40d7819b10e9 0x20ac3458a1a9063 0x5c2b084d1189a 0x20d642c86f50842)) (q (w 0x15841db8a311865 0x12d41c2883108ee 0x231a425c421031e 0x1374296485f834e) (w 0x28cc0cc836690eb 0xd9410380151a02 0x11dc20c85dd076e 0x10842ed8389070a))) (q (q (w 0x20d2103c18f0982 0x10840c7803f001e 0x1a3416d849a86cf 0x21e616d812a906b) (w 0x102603288bb0811 0x21640d686f506cd 0x2634182487b8982 0x200c233840d1436)) (q (w 0x222e01f868906d2 0xe1423d820b0741 0x81c26080fb0832 0x440dd892c840f) (w 0x263430b86c30c0e 0x4601f83d5196a 0xe8636186c5108d 0x223e451861d0bc5)))) (q (q (q (w 0x48e36281410245 0x211a3b5c76b0c49 0x196a449c6170c32 0x19c11a48978526) (w 0x1a9c29086e69133 0x22962f5891e913f 0x22b60d384f70ab9 0x211a458c1a70669)) (q (w 0x32c45d982ed1332 0xa1c20148b585ea 0x364c56a81cd050a 0x22e60f880510866) (w 0x30a43e68bdd0865 0x2082468c82110fe 0x5a468c8d10d16 0x32b445348ef884e))) (q (q (w 0x272468c8d1120b 0x282a484c19b035e 0x147428d88ab1a4a 0x3a4474491f8a0e) (w 0x28ca49bc1f10b9a 0x11e24a0c389070a 0xfbc28249518a42 0xccc0cd890c8a0b)) (q (w 0x124bac2d90662 0x25d24bdc8bb035e 0x24ac13749758606 0x5c433a86c305d6) (w 0xcc4199890d0ffe 0x143404c417185b2 0xfa400b4099892a 0xa4451047ff8ab6))))) (q (q (q (q (w 0x17ac4bb492b8bd6 0xb6404887ea92ef 0x25fe4038091909e 0xdcc3d88085002d) (w 0x25fa042c4210a42 0x145c3f54373920a 0x4424bfc2db120b 0x1b1a4c8c1e70ac6)) (q (w 0x26561b989938716 0x4e411e88df02ad 0x1fac19484e510c2 0x201c0e789050d96) (w 0x2284148828d052a 0x1acc45386130506 0x64c180833482af 0x282c0f68bee90c3))) (q (q (w 0x1acc34882b50daa 0x3354064875a91bf 0x18142208aef050e 0x22c42558449133b) (w 0x237c17a82f905ee 0x2e14365866d14b2 0x201c65781cf173a 0x1fac16682d91072)) (q (w 0x184c3d08863120a 0x1acc4bf87cd114e 0xdcc4ca88ab02ae 0x107c4704157909e) (w 0x71443f8bc31b0a 0xc4345803f0b2a 0x247c456437382ae 0xe8400788b5108e)))) (q (q (q (w 0xc43458a1b0842 0x28a2470c157007e 0x764272884710ba 0x18d454b86190c2e) (w 0x238443f8373054e 0x1fac663884f0d16 0xf8c1f5437382ae 0x218405a8a29013a)) (q (w 0x1dfc2728283027a 0x7140ec86cb0446 0xa9c2eb863500a2 0x213c018868b10fe) (w 0x2d60ab87eb198e 0x22d436a895f111d 0xdcc05a8a1b0742 0x1a4435987eb198e))) (q (q (w 0xfc018868b1156 0x1c6205ac80702ae 0x22c2de8031171e 0x16fc31485ec86e7) (w 0xdcc30b88470d7e 0x55c01f868b1436 0xa3416688d286e7 0x224c2d182d11a12)) (q (w 0x22c1b983871a2a 0x1a2c42780b50b7a 0x2d604881570062 0x1f32168c51d0f6d) (w 0x4c205ac0b512fe 0x2d442743738342 0x168e213865a816b 0x24122dec9ef02ad)))))))) (q (q (q (q (q (q (w 0x17b642785bf859a 0xe84314c87305d9 0x197420e8a17084a 0x10cc141887f0caa) (w 0x5243e688930436 0x17b441c81f11852 0x7140ec81e10efe 0x17340ab868b0b7a)) (q (w 0x213c05a8091100e 0x24446888068743 0xe842f2884f016a 0x5cc450409182ae) (w 0x2d616688c71892 0x20e20abc4e50ab9 0x24642780910b7e 0x179c14880bb066d))) (q (q (w 0x1ba422286468177 0x21625a808482e7 0xe862c983e70ca5 0x2721f3c2db1925) (w 0x172c5e04445834a 0x8144da88b28b7b 0xb74349869513a6 0x184c1e585888b7f)) (q (w 0x22f41e5c5d106a6 0x216452e88ab10fa 0x21f430988bc8bdb 0x22f416e8b6a8c8f) (w 0x1c723dbc64710fa 0x22ca38ec20518da 0x130425c84ed13a2 0x223e101894e90bb)))) (q (q (q (w 0x307c09885310139 0x22f42e2888f0b7e 0xb7403485c310fa 0x22ac3db885d0b7f) (w 0x1ede2f6888914ba 0x31541fb81490a05 0xb7414f815502a2 0x49c085819114ba)) (q (w 0x1c7444787f50322 0x22f416e85c30b8a 0x12e4260806910fa 0x23720c8c5ed1112) (w 0x21f445e82dd0c8e 0x24ca323ca5d1156 0x64432345318a62 0x6462f688890982))) (q (q (w 0x14c631c80fb0a61 0x22240c885bf0c8d 0x10841dc45bf8bda 0xd340c885bf0bd6) (w 0x17b444480690f6e 0x12741b987f48323 0x22240348191090a 0x297445582dd0bda)) (q (w 0x6443398c088323 0x9ac4be8cce8323 0x27842d586d902d6 0x15941a98489143e) (w 0xf2c42c437386fa 0x69c37a8b8a8797 0x114c49084e509da 0x19ac71b834288a7))))) (q (q (q (q (w 0xa7c0e286130b0e 0x2d9422980d901ae 0x1f5c42c82d90f6a 0xf2e1e587f50322) (w 0x2162229c59110b1 0x178c08445bf93fe 0xbc406a83010c02 0x98409e8bb3103e)) (q (w 0x16fc0e28c551302 0x19d433c87f50c26 0x222442c84530cee 0x4260c883cb06a6) (w 0x216408489d91179 0x4260c887d7094a 0x216408483c31155 0x22ec51e88d28213))) (q (q (w 0x3446b141918d5e 0x26a4596867312a6 0x42452f8109059e 0x1a34669410990b2) (w 0x114e2f4893a8797 0x16fe28084f91899 0x4c22f6c0c50139 0xd6438846019232)) (q (w 0x1b2c332858103a2 0x2720e8c60b1672 0x20a20a1c95b0286 0x39420d84030e2e) (w 0xd9c555463981d2 0x81403a4367890a 0x16dc56e407585a6 0x20408c416b82d6)))) (q (q (q (w 0x1bd44bd4081822e 0x191c37a83308c8f 0x34aa323c2d30522 0x6b419b46d98a1a) (w 0x2464197471d8dea 0xa4418d80e70406 0x35223dbc61d05be 0x87a414c50d0db2)) (q (w 0x106c29f83931b2e 0x1f642eb88290e0a 0x11bc07582b10f6e 0x125408686a508da) (w 0x1f841c68465070e 0x1a442868cd90efa 0x257c17c82f5173e 0x1bec0e381b68727))) (q (q (w 0x19ac2fa89470092 0x1c2c5cf83930c4a 0x22420d83db0ede 0xac43dc88290e0a) (w 0x143407480eb055a 0x1df43f083cd0bae 0x1f7c17b82f90922 0xc45c287f08093)) (q (w 0x1df4044876f0c4a 0x1d045ce8360836f 0x88c1ef80250e06 0x105436c848f073a) (w 0x1c3430e80e7036e 0xae45cf81e703d2 0x19bc333866b086a 0xbdc024846f168a)))))) (q (q (q (q (w 0x175c286869705f2 0x12443be87e1079a 0x96232838d070e 0x14ec024cafd0739) (w 0xad4135870d0826 0x1aec35c80ed01d6 0x257c462865f12f2 0x1f842eb83cd004a)) (q (w 0x143424886970efa 0xe0438b876a804b 0x197c33386b908da 0x6de286849112be) (w 0x14fa1c9c0ad0a75 0x122050c0a10146 0x39c2e181b71816 0x14ec0f3861d06f6))) (q (q (w 0x199c23685a90826 0x3b44bc82b504d6 0x351c32f86b9118a 0x257c35d82e108ca) (w 0x12628686970922 0x1c34029800103f1 0x1c1c39883df073a 0x11f404488570e16)) (q (w 0x104c2e1853b0092 0x9ac1bd85a901ce 0x187415a846d03ce 0x3ac33386bb0d72) (w 0x257c32f897901da 0x1a5c1708d47118a 0xed4286849108ca 0x206c32888268003)))) (q (q (q (w 0x12641087bd0fee 0x14e33285a5173d 0x11b2044ca811ad1 0x28e286866b00a6) (w 0x11ba044c0890571 0x1652076c66f055a 0x2f1407341b7807e 0x14f2170c1e70562)) (q (w 0xb643dd43938726 0x215a1dac90f0f82 0xe4c216844d071e 0x104e25f88c0871f) (w 0x1a5c61c89450f79 0xda4344849108ca 0x28c076808888db 0x124434b81f10b9a))) (q (w 0x2e7a247c0010a1a 0x3a407684730762 0x1a5c01e848f0092 0x4286849108ca) (w 0x498d66 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,572010484828979255),(1,14794586003383372529668),(2,1153027619761234080),(5,128657491853445),(6,9445795941159391469737),(7,9445791439210440949862),(8,73753146011168042858643558),(9,128657491853459),(10,128657491853475),(11,9445732883617782431840),(14,17114341533),(18,47152792874862257549795369),(19,574473397201542202150809305240),(22,125358554259597),(24,15638241382),(28,3763460089245669244944),(29,13423403111),(30,14362927207),(31,15369789542),(32,15772442726),(36,3651148196560808803688771016523831),(41,4685936919916181119047),(42,9740205143287027277828),(43,135805726416998),(44,105563653152809),(45,70126147015730145602445445),(46,864790645600198802),(53,756688309946753156),(54,900803498022609028),(55,60453338465722317271195801),(56,900812294652502148),(58,106115154387046),(59,604179122219364580645621506084),(60,166075077070104447184574686371290256973830),(64,237711085608060111137947156486),(66,9445881501855260352608),(67,140200686035113),(68,21103888014941432006625822990829764646),(69,17114718310),(72,140751716917332),(73,9076870068534930620518),(74,9076843043636752203878),(76,55617339782617703767531593),(77,140750441865369),(78,11678236816),(80,436900846807162893),(81,38387748668291065706119255),(82,163421989087109479419942584324),(83,468396903785332753),(84,117110941851801),(90,140750441865397),(93,5192928277172987617382515602620519),(96,77378373754333815217905815),(97,9445804952208547651729),(101,5598247143644374306629473311858710),(102,55531914469417),(109,19948530510336330769154052),(110,9076870068534930358374),(115,1071984267951915110),(118,35666780062882018242256947),(119,688330328327437770552456183826),(120,10256777044239291965458),(127,36876037919385274512982041),(128,1062975420436652134),(129,968374536876777616),(130,819742003801809042),(131,1031440325292630162),(132,139650124816510),(133,117659959255191),(136,9076870065234516426854),(138,819750800901554279),(144,8006756223334684565657),(145,14765744285),(146,1062975421309165769),(161,1126006021392851088),(164,1794195),(165,100067035111527),(166,9003074083387744747622),(167,106115087179830),(171,9445732879216514170973),(172,73752592523266991747973252),(175,572022027553349663),(176,2324496937013815148550),(177,55531042054180),(181,262472306053458114634186244119),(184,1153027620231094441),(185,42540468483750197474528594119073538086),(186,905329639316308121),(188,117658147291287),(199,15638012006),(200,7932969247590541762704),(202,88521357631584),(203,106114751668377),(204,88521357598816),(205,106113677910112),(206,128108474212454),(208,88521223381088),(210,88521223315552),(211,106113677893728),(212,972883633726759057),(213,88520954880096),(214,106113677860960),(215,106113677795424),(216,5940563246247708852321),(218,445886603035172886),(219,9003074085041038721126),(222,1108019663920128155),(223,75566940379783134308384871),(228,17281708413190526589696146536373886992),(232,17946687563786840608220213351240843270),(242,16577388646),(252,10847144907794660253730),(254,70126146975197199670255779),(255,92919941062758),(257,96218610196582),(258,100616656707686),(259,574473397164594652662899458144),(260,100616522457190),(261,100617059360870),(262,819750800968704162),(263,58337423097463289532391577),(264,1049464070926041191),(270,57181383393321),(281,1148524020201029785),(283,2743307479010192540067842427035027538925133892),(285,1107986675685253289),(304,128106594902118),(306,120410818781341),(307,6778748969),(311,128654740119714),(313,9445602261633181343881),(314,1098999269787607193),(316,1031449120714539162),(329,11879653534),(336,628947292992290366404771217534),(345,34088551759894),(349,125356406538345),(350,9445732883617312669792),(356,977398229208604758),(357,855784545655636070),(360,9445881521097921052768),(368,39549238685813974754560784183375355943),(377,130307900031130),(386,8634058123377103929509),(397,15637749862),(398,7084410011900531949695),(402,77680605177708426292412569),(405,1148524020133863577),(413,89070240825411),(416,531473140380360726),(417,30529029805961730265759748),(418,108312768168068),(419,109412279795844),(420,116009349562500),(421,124805442584708),(424,262473817026188621641226010630),(426,3394597273063909433349),(430,11953868503918762827780),(431,106114617524378),(432,11953940565911115702276),(433,1108019663920160987),(435,5192925801291691417367671831527513),(441,20937734515468317633197828346332389382),(442,954875284611965060),(443,1026932878649892996),(444,1026937276964839556),(447,179226167279687),(448,179227241021511),(449,179227241136199),(450,118210990497894),(451,14362935495),(452,16577650790),(453,17114783846),(455,19608181983795862368436388039028564014),(457,436900847076179985),(459,135805323763814),(464,633899053370824349284533289165),(465,1031448573777617005),(466,3800421132487614685207),(467,140750441873568),(468,463904850170945558),(469,15235047526),(474,101716972601368),(477,35667149065308140458106903),(478,69218382699329952165290086),(479,73753182891143743806185641),(480,1824016129241743426),(481,117110941851817),(482,112710814679172),(485,959367338091946148),(486,2089328376143321511229624991162374),(487,120407396073604),(488,129203489095812),(490,16040943718),(493,436900846807654432),(497,16040452198),(499,125907034874009),(501,1153052362061488304),(502,172881887584466242222178526794604179824646),(505,7969961829224621981798),(510,6913040420),(511,9445723876418326364256),(512,77379369991116979216572512),(513,163424709612943488351884935172),(514,31133492715769044853112836),(515,100067035119783),(516,64987179264699844814643337),(517,134152700993689),(518,8449568162992670687328),(521,8449599694789079015577),(523,1513254010118275088),(524,1031442525658071142),(525,1783450743219552262),(527,14027432032),(528,14027399264),(529,114912455172192),(531,14026940512),(532,941364485729419361),(537,3800358072196287201305),(544,1783483732595408962),(546,783714856452989024),(547,70125667499472766603804774),(548,7248552027),(553,8449626716386238996644),(554,8560320695476474683556),(556,163424709428498565612926271492),(557,120960776315076),(561,117110337872036),(563,1031441426146426982),(566,38053614036879232128772257488581615671),(570,9003074083387744739430),(571,70125630574459423805980768),(573,999917878962077846),(574,1751925545827958790),(576,1153061708111528038),(580,463922444504834121),(583,4685936918815998140457),(585,486444290798067748),(589,604183655912936430039031283893),(596,436889297707253777),(599,119311441764448),(602,119311441666144),(603,119311441272928),(605,119311307448416),(606,119311307055200),(608,119310501748832),(609,977398781112287329),(610,436897547534540832),(612,977398780306587745),(613,977397680794959969),(615,9445881498006969516134),(620,1765436344710070278),(621,1805968741356404742),(623,1841997538375368710),(625,999920078253867162),(627,4685909893919766388768),(633,32040076413534074370097218),(634,121510733455456),(635,121510732996704),(637,121510330736736),(638,121510330343520),(639,121509793472608),(641,995415378645057633),(642,995415378645000348),(651,140750441873565),(652,12913288357382577635358),(653,122610245099616),(654,140202699612256),(655,122610244640864),(656,140202699579488),(657,122609976205408),(658,140202699120736),(660,1144036915530088545),(661,1004422578033639521),(662,1144036915529629793),(663,1144036915530088606),(664,5152341170814031918944748594856054),(673,122610379333728),(674,122610379268192),(675,122610378874976),(676,109962437927015),(677,122610110439520),(678,122609573568608),(679,141302210764896),(680,121510599204960),(681,141302076940384),(682,141301808111712),(683,9445732885817342951520),(684,8191345279406278180960),(685,9445732885817342558304),(686,9445732885816805687392),(687,122060489269405),(688,9445723876418527690848),(695,14499618279578013556770),(696,134701919838310),(699,1837526928123854914),(700,40878588658308655252281199112474664996),(703,8032096675654088038385333802631174),(706,1071967224515027046),(710,117110941868213),(712,134153372082345),(715,1062977070777794724),(718,553993337607725124),(719,1026926279431913575),(721,9445804950005765775456),(723,1769972933713297474),(729,9003074083389892231270),(730,9003074083390160969830),(731,1806001730732261442),(732,869295343665283174),(733,40878466949001495932560044426695204946),(734,4353927053985891147849),(735,9371999953267587260542),(736,1099008066819752038),(739,1751958535203815490),(740,495452590638030889),(748,1108014716520022118),(749,129207046316134),(750,69218936178212807294337126),(751,855784545454309478),(752,9445881511200907837542),(753,8781695138458540515430),(758,62870636657588969543925896),(768,7969862735737356755080),(770,262470491963644309505084358662),(773,7181475932),(786,1648378493627318318),(787,1648386740300103726),(788,137451906875536),(791,9003042556542897651814),(792,40878710345366445172223426327276044390),(794,59928282996761),(795,1044943977483362406),(796,10779734354274032176319467837779868041422905065476),(803,106115154387040),(805,77380661420849019315822694),(807,14462819345579271913478),(839,4371118938472626196593694367759398139850702852),(853,9408807862025627959398),(854,3541982045879048208390),(867,17114775745),(868,40877675828571968341237801912606842962),(876,4685909892270431543313),(877,4685936913316762279977),(878,15905841244),(884,1153061708313116862),(885,3800421139085892444185),(886,215421515808933400127878594564),(887,17249067104),(889,141304358510688),(890,17248559200),(891,4648863258642112184326),(892,14499438098204019703812),(893,14647012050793696116740),(894,163424709428498568361369796612),(895,970583378695953333385852747782),(896,163424709797464981081071755273),(898,1697249090063267135494),(903,3219733),(904,262470491963644302907209203716),(905,224307687669826),(906,3763523139640452431888),(907,3252551),(908,9003074085041038983270),(910,7121298997547969486944),(911,141568431885727010705488292658911910182918),(912,3350807),(914,141574247927619703263784386341938000871428),(915,1783443596394037264),(916,137451906982058),(917,3350817),(918,15906611327),(919,3252519),(921,3350823),(925,89070240825351),(927,3252549),(930,262470491963644306756775067654),(932,131403519107230),(933,33551602663466231138893870),(934,32039854998554296940249104),(935,116561655046169),(936,900808995714924616),(937,11601985134577428216211373449534982435462579273732),(939,1153027620230996128),(940,1416241615949024695872086655212401595296907270),(941,8052374124127189899089050991738886),(942,828762947690086502),(943,7933059328928937877606),(945,1031423831544315944),(946,609136625364764877852272533606),(947,1144003375592931454),(950,1026909785281298532),(952,1031433178601300070),(953,89070912028804),(954,360328107062009881),(955,963859390498111574),(957,855785096552456294),(959,954852191243370580),(961,4685909892270431715350),(963,9076870068531105128550),(964,17114341546),(965,73753182891128349166551142),(967,574464024742419781414476505113),(968,98966919331972),(969,1108014716520284262),(970,968391031362732128),(972,1148545463496261734),(973,7121298997547969519769),(974,1463728159052103746),(975,105563989098628),(977,819744202422255670),(978,262470492258837264976979705860),(979,69218862391245859177250918),(980,999917329072070758),(981,3984965150914137309189),(983,1315890985479105125023766742865457248991387654),(984,140202632290479),(985,609131789255712101706524459154),(994,729666712316706840),(996,1153027620230799456),(997,905332389907341457),(1000,9224471039422762508390),(1002,9371999953267587006560),(1009,423386199433338905),(1011,8560307181928007909478),(1012,128657491853468),(1015,5152336224192842668082035069796448),(1017,38387896309796549945917471),(1023,9445732883617581105248),(1025,8449595192838920413280),(1026,7010591510957521068184),(1029,1044961022464073892),(1031,1490998),(1036,106114281889949),(1038,8560320698775345209508),(1039,1126028562656436378),(1042,1153052361860161737),(1044,314468205628861285081289113617),(1047,9076766468696171503718),(1048,8560226105037402456160),(1050,564565947767651436615567843481),(1051,9482725438311479287972),(1054,571991241227755547),(1056,73753109117679898526916813),(1059,1053962173800874068),(1061,633894216818887559941291032672),(1062,463922444504809545),(1065,77680605105642035087597714),(1071,9445602261084834865248),(1072,1153027619291390109),(1074,486444290798067753),(1076,6789217030038277103708),(1077,77379369959587935748825184),(1078,819752450236145826),(1080,1031445275444158665),(1081,12953575568),(1082,1144036911503073377),(1084,7969862734087149789334),(1085,76775239059622357766029408),(1089,633895425929192633554361434208),(1091,9408965512753543913662),(1093,574473397201542202148795498592),(1094,125357211844645),(1095,8560118008751278063718),(1096,1031445275377049801),(1098,8560230603689764896913),(1099,9445804950007913455774),(1100,70125113921492577663877265),(1101,3579091737044815364113),(1102,130307497607301),(1103,9445881521097653338208),(1104,12953460894),(1106,9445795925764081000544),(1108,140200686117008),(1110,77379443796107674778837088),(1112,9445602264932790018144),(1115,12819243169),(1116,257522660704736076456588943383),(1117,106115691372688),(1119,8191327264458147430550),(1121,117657945514073),(1123,1153027619761332384),(1124,4058752127206357917737),(1125,531485236082286662),(1126,9224480056514400370820),(1127,106114550341789),(1129,7932969247590541803664),(1130,9076798003793328914582),(1131,125355601207443),(1132,77379960349964539169898641),(1133,486445941139456041),(1135,21103644621071404903138862566130204713),(1137,463904850171019305),(1138,950359038520238226),(1139,120409476751517),(1140,4058752127205888016406),(1141,120957017776285),(1142,7121298997547969659037),(1143,9445732883614561083488),(1144,9076798002144061595846),(1145,117661167190105),(1146,35667370430758769427669033),(1147,75566055071195379099230367),(1148,1004372544080232558),(1149,100065961246871),(1150,463901001410486308),(1151,9003042553245503996037),(1152,9076770979996407218326),(1153,140200686059680),(1155,414379549934166035),(1156,106114550341728),(1157,423386749323616326),(1158,106114751733918),(1159,101716973527080),(1160,128106594992228),(1161,117108324352147),(1162,65289927187899670831825049),(1163,5192871329514251331994331001659550),(1164,106114550341785),(1165,12416524441),(1166,959382731456159913),(1169,1031449123533430937),(1170,7416419875631530279070),(1171,1098999270056067285),(1172,1153027619828400281),(1173,633892101309401717029830402217),(1174,108312969625746),(1175,8560158545546373832840),(1176,869295345141883030),(1178,1053962173867958469),(1179,4058747614810167648281),(1180,9224241332749740654736),(1182,9224471039423098298470),(1183,16577446042),(1184,8154447287659701805158),(1185,1098997070629994643),(1187,57177356419080),(1188,9408812373323179147414),(1189,1017909734395904163),(1190,16778477631),(1192,77078097771412606093410400),(1193,1107991623554752662),(1194,8560118009301034098824),(1195,824254399589310608),(1196,7010591510957521100953),(1197,137451906744464),(1198,9224480051571094888658),(1199,572024229395619902),(1200,65289115531160426537730184),(1201,7933059333877948137574),(1202,1148524020201087126),(1203,1099004215442186409),(1204,1071965574308085862),(1205,1062977070777671843),(1206,15235195044),(1207,7932955736241769619603),(1208,8707908163813708046537),(1209,70124745022643749386526856),(1210,9445881489759290073184),(1211,9445881498006969508009),(1216,59380540940324),(1217,8560320693827207323829),(1218,1153061709118160998),(1219,1098999269854732501),(1220,140203101831270),(1221,8707921674611717644457),(1222,1099007517265797316),(1223,15704875175),(1224,9076870049834910638119),(1225,17114341478),(1227,905329640255856742),(1228,129204093075588),(1229,73752924596188818204934349),(1230,9683608118112069390819707958078816019730158264326),(1231,47152018080079915230937104),(1234,7969862735735947444320),(1236,137451906982042),(1238,855777398158975122),(1239,995412628389208211),(1240,100063477383175),(1243,7933005281335362977945),(1244,554002134774620196),(1245,73753035317191153861034117),(1250,3246955742287815188500),(1253,31435797948646747076239365),(1255,486445391383535689),(1256,414379550068875332),(1257,17047142519),(1258,968375087236694163),(1260,125907034874025),(1265,391847256133091353),(1267,486439343197167636),(1268,436897548071485460),(1270,57181517684777),(1271,15369412772),(1273,14295670948),(1274,129205569773722),(1275,1153049061915754607),(1276,31435650374687562276347921),(1277,1098999269787607241),(1279,106115020169380),(1283,3246874668697624141832),(1285,69826907979838),(1286,7248511027),(1287,4353868500592994476102),(1288,905324691513983121),(1290,120957017759891),(1291,16040419490),(1293,1099004218328064201),(1295,4353827965997123420182),(1296,633895425966095133300089233584),(1300,990904078744895620),(1301,109961364119641),(1303,77379960363496781145694330),(1304,8560284664479895593158),(1305,9076793500193768792262),(1306,14832099436),(1307,1076430138118160446),(1308,1076465322825826422),(1310,9076653869361651900585),(1313,50583374045252),(1314,9445602257235738886297),(1317,1153061705292841120),(1318,1153027619291398207),(1321,134155788001443),(1322,116558433886297),(1324,468429892825489444),(1325,50583441154115),(1326,117110136447129),(1329,900812291498090536),(1332,67103352950386161659338793),(1333,38387195193896963911598121),(1334,2576128491667288936085706539925510),(1336,1058450376641183890),(1339,15906726078),(1340,486444290798067732),(1341,7969898764534040232089),(1345,125357211328553),(1346,869295895434625184),(1349,117657945448533),(1354,9076766462650938220691),(1355,8523710556),(1356,486445941139071012),(1357,3984965149813551734820),(1359,67077457846357),(1362,69826236915797),(1363,130300315967573),(1365,1144024266716463193),(1368,14295695541),(1369,59380540940329),(1370,50583374045204),(1376,16443228314),(1377,9076626847213192265872),(1378,7099155351487940967603626408411166),(1381,138003475005653),(1384,454903697760395272),(1385,604184865318429938479321612420),(1386,468404600568045576),(1392,1153051262548844593),(1393,999917878961684551),(1394,128657491853504),(1395,128657491853492),(1396,69825498636350),(1397,382836206641291283),(1400,2576128492272046993798200480104454),(1402,35667149065323534627414051),(1403,4685909892270431838278),(1404,2576128492272047016320048250077190),(1405,76775201828336747751743524),(1409,48380189507591),(1410,819750800968704165),(1411,609123930056743459323696586760),(1415,1126017567338725527),(1416,1053962173263708200),(1418,69826907758642),(1420,572024230804463647),(1421,572010485097603098),(1423,172883715516359266756832274683508545830942),(1427,3837233542096906035205),(1430,134153372098741),(1432,3837251552646923583513),(1433,468400752277372933),(1435,1098984424232886436),(1436,486445941138989091),(1439,12215287927),(1442,51682885672982),(1444,468396903650959368),(1445,9224435015574619504751),(1447,1148524020133961894),(1450,9224480056518695936215),(1455,31435318265738591692202009),(1456,3579064697305511960584),(1457,628911625031406149845175746576),(1458,50033685340228),(1459,3246847647099859902472),(1460,125907034890421),(1467,1031441425005715620),(1468,64080447601127274652033046),(1470,292185285143085369019565654038),(1471,33551602663466231138893873),(1472,499956736397221924),(1473,4501537032622934736915),(1474,58830852235305),(1477,633902075020948267349203140680),(1478,1076430138118160478),(1480,990904631185113245),(1481,1062977070777917636),(1482,572010484829167641),(1483,4501537039771236974642),(1484,32644834507276465109377092),(1485,1076460377775333538),(1486,57181383442473),(1487,572024230268117079),(1489,391847256132993049),(1490,14499438109751106387972),(1492,129203757678755),(1495,105565465780308),(1496,4685968438514153873433),(1497,137451705442451),(1498,212947450041573385342862540804),(1499,160627567726412864958653021312499385942020),(1500,54429986775078),(1505,604186074354943536047022768328),(1508,9002970490153102155909),(1509,572022031244836955),(1510,604179726793211598816805068946),(1512,33249297426088779860983830),(1513,8707894637617837539461),(1515,9003002018649968648388),(1517,65289410746632245154619542),(1518,16376045605),(1520,7248568412),(1521,105011884245086),(1523,1098999269653364805),(1524,1098997070630109277),(1525,2150175607069896720337866078683142),(1526,3914960668636651497293875316981847),(1529,118780098020886115820675078),(1530,160627900459416695916788569122126245863430),(1532,3247018808627530489881),(1535,436900846605959193),(1536,3800421132487614578713),(1537,4353827965996116385811),(1539,572010484829167686),(1540,134152566677657),(1541,436900846807162889),(1543,954873085386924164),(1545,1098978926540431493),(1552,9445881521098995540151),(1553,968391031162069145),(1556,134153372082329),(1557,125906430894243),(1561,1026937276964839561),(1564,990909029500354713),(1567,963875879346937881),(1568,396351403905458184),(1570,807172572689278726433300611094),(1571,1148555360443310255),(1574,1144042962843959422),(1576,1053962173263970376),(1579,9445777915215808602288),(1581,1148519072331587753),(1582,51683154108442),(1583,117110874644633),(1585,970580657874948922719985008662),(1587,35666558697448435058401305),(1588,69826908110942),(1589,589330793883280211041428635680),(1591,120956816351372),(1592,999917328065290387),(1596,70125077104573321095487640),(1598,1107991623554752678),(1599,70125113998062017867710609),(1600,1112518865903722660),(1601,122608365330550),(1602,3800421132487614603289),(1604,900812295256481924),(1606,1144036915731415198),(1607,7896021708000048857174),(1608,9371675658906151977086),(1609,15369437365),(1610,990910679573217461),(1615,869287647083937937),(1617,1004390688505438348),(1619,4685936917165052977193),(1620,9076667383459068715158),(1622,6913040425),(1623,1026937274548166740),(1624,14698397853),(1625,633895425966095133299619405969),(1626,1099007517265797284),(1627,9224480056518897189027),(1628,9076820519591300816919),(1629,531454995149824019),(1630,137454725636271),(1631,67076988084309),(1633,16577372324),(1634,15772164271),(1635,15369412741),(1637,138004079018197),(1638,118210453495961),(1642,3579064689608527888401),(1643,1031430429688012966),(1644,572024230804963375),(1646,4353679326865300561939),(1647,1053968221517553861),(1648,100617462030500),(1650,15235104922),(1651,125351573872676),(1653,125357748199465),(1655,1053962173935091798),(1657,9224480056518695903379),(1659,12953501750),(1664,905319193217540233),(1665,7969822190145161535621),(1669,73753109104161951946784925),(1670,1053967671761666148),(1671,7822234731705210650708),(1673,1053962173263577112),(1675,7711207445555250233352),(1678,1031443076353794181),(1679,954875284611965091),(1681,118208037306515),(1683,8560226109437932511365),(1684,1031443076219551945),(1688,2576168112700570624422408457125954),(1689,963835197349601287),(1691,69826908110910),(1692,572010484829167638),(1693,117110270763161),(1694,125906967765138),(1695,2576168112700459921436119235354674),(1696,531476438982516743),(1697,900805694293991495),(1699,7895778485578060464195),(1704,8560262138234951311496),(1706,8449581680390435315910),(1708,118209782194323),(1709,109964048539749),(1711,53332153114692),(1712,454916894517534793),(1715,104464141959315),(1717,572022030372397118),(1720,69825767153749),(1721,125357748953229),(1722,3247009785483343634437),(1723,4686004479955556556838),(1725,584377823914875376269286883422),(1726,134152700993705),(1729,67076987985997),(1730,328789163828871193),(1732,116561655931021),(1733,33551455076002842580369454),(1735,531485236149411907),(1737,3800358068347996520473),(1740,1153052362330144817),(1742,973056536625236998775969464324),(1743,106115020128409),(1746,9224480056519232798924),(1747,19608181959034339802322495421376831510),(1749,468429893161033796),(1750,125357748199527),(1754,4353854989794112364566),(1755,8412706208291128672397),(1756,138004078960837),(1757,1108019663920128210),(1759,1108014716319080658),(1761,1044961021390299300),(1762,15906726042),(1763,990900230655549573),(1765,9408807857626910466201),(1767,9445804936813304217769),(1768,905332938588864598),(1769,15369412645),(1770,15369412771),(1771,134155788001449),(1772,4523291815260892398415288331763778),(1773,1004423123963994230),(1774,16845807780),(1776,1004350551364132889),(1777,16040419495),(1784,137454725611683),(1788,486445941139406884),(1790,9002875899166422532248),(1795,120960977207453),(1796,9445777926760882086064),(1797,896315288739037256),(1799,9076667383459068944550),(1800,463924643527991334),(1802,8449581673792694001800),(1805,117110270763177),(1809,990910679707459765),(1810,1108019664524165330),(1811,9445804950007443751057),(1812,4685909891720541560857),(1814,257520848127785009090075869192),(1816,9002970490152766398572),(1817,9003078578194030821503),(1823,9076770979995400216723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480544 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x674236872d12e1 0xe342218049007e 0xa4419740498afa 0xe2236c91b0763) (w 0x34fc248890b0726 0x10b427680ed180e 0xbe428684910d2e 0x1696359800105ee)) (q (w 0x2a5c1c986110eb1 0x3a438246118c16 0x105c1c0853f0f06 0x18143aa87470c3e) (w 0x105e286847d09be 0x1ef461c81231269 0x63c17082b901d2 0x187407685ef0c3e))) (q (q (w 0xac42d484728247 0x3b405185c50112 0x1a5c248850d0002 0xbdc091874a88fb) (w 0x13bc3ed847d102e 0x2e7c30884e509d2 0xbe428684910d2e 0x209c359800105ee)) (q (w 0xe342d288210092 0x2462024c8170f0a 0x36d430241238512 0x17c4382841101d2) (w 0x2a5c29e83930a76 0xbe428684910d2e 0x209a208c00105ee 0xc6c01887f7019a)))) (q (q (q (w 0x17cc30f82b905c2 0xbe4382860501d2 0x3b43c2881705ee 0xc417040cd8c3a) (w 0x175c5688829104e 0x1ef423687f714d6 0x33460586d90316 0x3b440a82f5030e)) (q (w 0x13bc274861d0a1a 0x1acc5cf80010822 0x12440d86970922 0x195a066c8170f0a) (w 0x228441383f90062 0x4e42eb8b8515ce 0x56c0aa87f70282 0x17bc40a819f08da))) (q (q (w 0x1ef407480ca85c3 0x1c3c2f9861f05c2 0x103c20a864f0c0a 0xbd428680cd0a7e) (w 0x13a427287db0c3a 0xbdc20884ed09de 0x1acc5cf800105f2 0x12440d86970922)) (q (w 0x1f62024c8170f0a 0x1a5c63440cb82e2 0x5c616d879a819b 0x201a066c50d0199) (w 0x358442a42e19562 0x11f65588c93109e 0x1044346842b17d1 0x3a4714884f08de))))) (q (q (q (q (w 0x11f448787c10992 0x1e3442287df00b2 0x143424884650d2e 0x19c223ec0cd071a) (w 0x1174215884d1b16 0x104427284e909de 0x11946a386cf05ee 0x143400080ed1a82)) (q (w 0x33434686970922 0x119423e82db0992 0x8c37e45a5871a 0xae429c8435073a) (w 0x46408d889b08de 0x10442eb805101d2 0x351c17c88070f9a 0x40768d4108ca))) (q (q (w 0x14e634b84910a1a 0xe3a012c0250fb1 0x169429c848909da 0x124434b82db05b2) (w 0x33400082f70a1a 0x2e143a5438f88fa 0x324c2eb848f114e 0x13b427484ef05c2)) (q (w 0x33400082f70822 0x35042328d47071e 0x1046248850d0d2e 0xa8c0748b790ae1) (w 0x233c5f684ed0f9a 0x10441d88291033e 0xe3417a850d0922 0x11f400080cd0d9e)))) (q (q (q (w 0x3361c78ab1071e 0x35c4208cab10fd5 0x33401289d90fe2 0x222012c47d071e) (w 0xe405185a10b52 0x143407682f705f2 0x3a444d84730113 0x73437c40a38a1a)) (q (w 0x17c412e81b303f2 0x1d1c2d387330bea 0x10d42d483810e86 0x3366a0846f0572) (w 0xe040d9c7170881 0x11a433880530be6 0x1b6427784e9019a 0xbdc04483930142))) (q (q (w 0x351c3598049004a 0x31a400080ed08ca 0x14e34b850d0922 0x1f7a044c9f30f99) (w 0x7643e2405980b2 0x20a420b40a1998e 0x1f4c30885d309de 0x1ee40448d670142)) (q (w 0xac41da805905b6 0x14c3c18a0f01be 0x351c6a08c690146 0xbd424884650d2e) (w 0xbe4024802505ee 0x1f32012c50d0002 0x4e445040a19562 0x213c33a817105de)))))) (q (q (q (q (q (w 0x28e2088ab10546 0x28407480530f05 0xbd424880250146 0x242a000c0490002) (w 0x1244286800100a6 0xe4c382853c8003 0x1262108652804b 0x2e5a029c14705d5)) (q (w 0x6a443940a18d72 0x3361d387de8147 0xe3e0d681718dea 0x1f7c3ed800105b6) (w 0x10462608a7a876b 0x2fd420bc2990e21 0xb643ec86350c1e 0x144c06c83e10546))) (q (q (w 0x1f8c55a8907089a 0x1df43f08697085a 0x139436584990fbe 0x10d61da87b90d66) (w 0x4943ec86350fc9 0x184c3f889d90ae6 0x13ec27a87e90c12 0x139436584350fd6)) (q (w 0x1ee43ef86b30002 0x16443ec4435876a 0x144c3d784f288d3 0x2a6452c866b08de) (w 0x174c0e78b9d170a 0x1a5c3098a9708d2 0x12643be87e10002 0xed43dc80e90fbe)))) (q (q (q (w 0x11f614386ac88d3 0x2fd417b8d851b4e 0x434b89e301fe 0x1264074877d0fc2) (w 0xed43dc87e30a2a 0xa1c356811a81ff 0x123e6c28051050a 0x14e617b8b811761)) (q (w 0x1c0408d847d0445 0x1f8400080ff0a72 0x1acc24c80e90efa 0xed43dc87e30a2a) (w 0x11f6418855c81ff 0x170c2e686f50842 0x2f7424780ff0fca 0x43f185070a2a))) (q (q (w 0x1f6421a84990efa 0x3a423487f113b2 0x10d63ef83b50f72 0xf4013c5e5004d) (w 0x123a29cc40d0976 0x14408d815f17ba 0x10d43f585390fca 0x11a43f889d90fb2)) (q (w 0x423286970fbe 0x1ee407484990efa 0x61c0b8415f876a 0x45e3ef80e9022e) (w 0x27fc1a181c50b0d 0x45c22580d901ae 0x416c8613152e 0x1fc46c184990efa))))) (q (q (q (q (w 0x144c3ef86b30d16 0x57c34687eb0fc6 0x3fa08bc3b50f72 0x174c34687eb039e) (w 0x1a2c3f881170fb2 0x1bd43ab40ff82be 0x3fe07f87da822f 0x109c2ae8e070a5d)) (q (w 0x69c430833510e6 0x22820afc6f509fa 0x13f40d3815f11d6 0x5c626e815482bf) (w 0xed625d84210ac1 0x131a21ac42710e5 0x11a62ae855b0842 0x7fe1d581ff0fcd))) (q (q (w 0x131e21d836b0691 0xd22211c4230139 0x66404e45398876 0x17a422a41998356) (w 0x10dc353895088ab 0x2643b34587895e 0x49a2c8c7770ea2 0x22ec03182310582)) (q (w 0x3dc11581268b43 0x48416b890d064a 0x8ac2d0832e8457 0xcba090c12105ae) (w 0x8c4115c0631176 0x8c616b8325041e 0xb5c0d489570255 0x48411882011232)))) (q (q (q (w 0x6a63498b7c8243 0x4840028123041d 0x4862f38826800b 0x89c03188bb0585) (w 0x49a031c00505ae 0x48e16b89311232 0x48a093c93112c1 0x75440d420f81e6)) (q (w 0x76c40d4231800a 0x1410782310ea2 0x6b425e81308463 0x208c04c882a8587) (w 0xb5c0ed832b0586 0xec6118231000a 0xb5c04c432580ea 0xb0e16b82c300ea))) (q (q (w 0x141618c8f1045 0x1d401d8c230462 0xcac41542c3841e 0x1d9a2d0c00503aa) (w 0xc9416185a10656 0x264323420f841e 0x27544b288a31156 0xb0e03a82d701e6)) (q (w 0xb0c0028d0f1041 0x141148231041e 0x49e16b8126841f 0x2562107c5eb041d) (w 0xb041974229860e 0x48c07b890d0472 0x83c497891905ae 0x246416b832e841f))))))) (q (q (q (q (q (q (w 0x89409182c10402 0x130c3234231800a 0x8c4107844302ea 0xb0e0d681308583) (w 0x2222183c2c105ae 0x26457d43259a72 0xc9c1404325864a 0x26c32181311232)) (q (w 0xb5c114890d0472 0x140dd82c10462 0x76c19288228453 0x7140ba832b0b22) (w 0x37c1188075000a 0x83c183812701e6 0x5d616082d70452 0x5d40ee81df0f21))) (q (q (w 0xb0409380f3000a 0x3ec09141278452 0x47c1154123824e 0x48c11682d700c6) (w 0x1a346094005800a 0x47e002885080c7 0x2052091c4bd08b5 0x35643ef4127800a)) (q (w 0x14093829f00ba 0x1e6208fc11f05ae 0x442093c5c30b9a 0x22c0c78175870e) (w 0x12bc711420f8f32 0x8ae28380168453 0x2402116c805127d 0x242419b4231895e)))) (q (q (q (w 0x12f44d242818dea 0x121c28685ba8583 0x13f44c342d7885a 0xc960c0852c860f) (w 0x23c2020c0411c49 0xc961c283f3064a 0x33641c987f30e09 0xcae28586bb09ce)) (q (w 0x3552243c6ef1309 0x108425d840d007a 0x114e2ba84528987 0x155a0ffc26103fd) (w 0x63c3f342618842 0x116a2c8c2090756 0x239415244c7898e 0x168621d868d059e))) (q (q (w 0x169621b84af08b9 0x1bbc26745bb8d12 0x121e3608486899f 0x30822f9c4af17ad) (w 0x19622fac6f10d7a 0x1bc436f85251142 0x190e6dc893c8c23 0xf761f083dd0739)) (q (w 0x1bd40d384fd0769 0x10dc25883248ca3 0x197e37a88a4864b 0xcba337c4270ab9) (w 0x66c45046a59142 0x30606083308337 0x1bd4199819b0661 0x30637880c08337))))) (q (q (q (q (w 0x22c235cc5d71661 0x228419a46bb9142 0x6b416d89028d9f 0x1b7e14d8b828db3) (w 0x1c0634b85cd11e9 0x1572381c8a11499 0xbd45058507086a 0x1c1e37989748e0b)) (q (w 0x87a385c29b19b9 0x1c9200dc01b0042 0x8633584311b56 0x1c3635a86b70881) (w 0xe1a118c6a70461 0xc6c37485e10a42 0x21322f0c6ef0116 0x6e4153470f8a0e))) (q (q (w 0x1cce08382a68e63 0xc1a317c03f0c5d 0x1cbc20d4307895e 0xd4402383988e5f) (w 0xad41c182990df6 0x9ac31187171976 0xbdc28586d50882 0x174434b800115e2)) (q (w 0x5f443a4047894e 0x1a9617a86a484d7 0xd74011801f0239 0x20f4288816e823b) (w 0x12ec401416f81ca 0xc961c4832486bb 0x156c2b085250845 0x67438c44239212)))) (q (q (q (w 0x5f4295474186d2 0x194300452b89ba 0x28cc4fd460185b6 0x1aac1c283250712) (w 0x3b607682b88d57 0x1304161474b9746 0x62417c816e8587 0x1d5620382ec82df)) (q (w 0x66a3abc6fd0571 0x1b0c6f8476b90e6 0x1e0e21b84c88eef 0x118421d88e513e5) (w 0x1ebe47d84828f37 0x1e0e230878308b5 0x1ede40980011045 0x20e2401c5070ab9))) (q (q (w 0x207a402c8a30002 0x43e748298282 0x114a42bc7d7107b 0x16140ba445383ae) (w 0x5d61d5820903ca 0x4b60958c890259 0x1112061c0c30851 0x10bc3884445832a)) (q (w 0x2f2a218c44d0862 0x12bc3e7485d8a16 0x12bc47848618f9a 0xe6c056811a90eb) (w 0x1e741b040ad809a 0x63c23b4361867a 0x16244c0834d0737 0x10841cd44778842)))))) (q (q (q (q (q (w 0x214400088588737 0x11240e8487d905a 0x193a0e8c4ed120e 0x33643ac4893974a) (w 0x13c41a147598726 0x84226489b81ae 0x175425183531396 0x175627f8ae68043)) (q (w 0x1bf415988930571 0x4645b080d901ae 0x144251869d0952 0xef410286308d3b) (w 0xd340f48430877b 0x94c12b87190432 0x10c6304860f0c2a 0x18c634885150dad))) (q (q (w 0x206c25586510fb5 0x20542528821095a 0x209c2e8881a8dfb 0x22c60cc80169127) (w 0xb7c0d686f3066d 0xf141e78502916b 0x23064aa8114878b 0x10a444a808f017e)) (q (w 0x22f420c8888817f 0x22c07348959166 0x262444288af070a 0xd1a462c5d70b86) (w 0x5400588cf8026 0x237621b8d0a91a3 0x39a445c4bb1115 0x17641ea8389070e)))) (q (q (q (w 0x187449f80dc91c3 0x141c5058c6905ea 0x2282475c55f0282 0x20c432e855d0a3e) (w 0x1c42f648f18dea 0x15842ae84bd0a3e 0xf8c320863f1212 0xe1c0af80e700fa)) (q (w 0x1b1437a83c7127a 0x13d421c88ff09ea 0x17b601f868906ba 0x462435c42110d5) (w 0x38ca08cc0e9091a 0x33bc09283690872 0x1a2c3f38a1b1146 0x233a246c5d9007e))) (q (q (w 0x1b1438c889d002a 0x2204420893d1b72 0x2542ec848d10fe 0x174c46288950b86) (w 0x175c0f3868b007e 0x23ac3f6448d83e2 0x286c092861719de 0x12341c488811146)) (q (w 0x174c46288950d2e 0x175c0f3803f0d16 0x22b2246c5c303e2 0x1bd421087ed1bb6) (w 0x182430b8a9f19de 0xa5432b48ad8d66 0x39c0a1839f119f 0x52467783d5197a))))) (q (q (q (q (w 0x32044b58719125a 0xe244408a1b115a 0x231444a86970cf6 0x123401f868b0ba6) (w 0x170c0f885d703ce 0x6f44a686d491d7 0x286c67786b30d8a 0x231444a86970fce)) (q (w 0x175c2ec868b0ba6 0x79c47580dd0c3a 0x23d62e181f1007e 0x285c175813d0fc9) (w 0xbd40f081d9068e 0x23d435986d5054e 0x23ac04a80dd0c3a 0x1a5c2e1803f0d16))) (q (q (w 0x175c2e988c5112a 0xbba1a3c1e703e2 0x1b4c17a85070f5e 0x1a5c15486b30daa) (w 0x4342eb88c5112a 0x1f9c34286810712 0x22bc1c280e70c3a 0x7c41a38ceb0ba6)) (q (w 0x22ba1a3c1e70b86 0x1ebe2e98ceb070a 0x25244ac5d3104d 0x170c44a803f1c16) (w 0xd1c0f381f10bae 0x22541c48822912b 0x21421a3c1f1068e 0xd1c54188490832)))) (q (q (q (w 0xd1e0f381f10bae 0xd1c3e383e71035 0x7c40f384190bae 0x175c0f384191092) (w 0xf9c411489583e2 0xd1c44a88510f9e 0x17c6a8809c912b 0xeac1f1876d01f2)) (q (w 0x1f9c0738e3f088e 0x22bc3d784b90712 0x174c2e18ceb0fa6 0x79c1a38895088f) (w 0x134400b434783e2 0x1084260883110d6 0x19044b58a16912b 0x1b5417a833505da))) (q (q (w 0x242437a86b30d2e 0x41f1861d1092 0x25433d881b1112 0x11942eb838701ce) (w 0x79c2e18799068e 0x357a462c1f1007e 0x40438c8091069a 0x20a415348eb8d16)) (q (w 0x185c62686c50fea 0x20ac3458a1b11d6 0x1d0a414c03f0002 0x287c08c838117e6) (w 0x22ac3eb836701d2 0x7a401b887710f6 0xd1c2eb8697042e 0x222c01f81e70f32)))))))) (q (q (q (q (q (q (q (w 0x84c0f885c3118a 0x3a45f98c6286cf 0x1134011843090f7 0x2542728673152e) (w 0x287c283837b0aba 0x170c0f38037168a 0x7c401f8697042e 0x85e1a3848b085a)) (q (w 0x284312856f0ed1 0xac415786d50ce2 0x2ad2050c6b30d2e 0xd0410b850702ae) (w 0x10b424580a1168a 0x1a5c0f881e903da 0x20820abc3470ba6 0xd9c0ab82178122))) (q (q (w 0x20a444584211062 0x170c3cc83470426 0x23140f8803f03ce 0x20ac0a487a682af) (w 0x185c31e8c4d01ce 0x1e6434481251436 0xf9c41542af807e 0x10b44f4887b10ae)) (q (w 0x443b82af1156 0xdc0ab86f50922 0x11942eb869703d2 0x79c2e18799068e) (w 0x55e46281f1007e 0x79c2e1879910b2 0x138a157c1f1007e 0x2b94521814709ca)))) (q (q (q (w 0x1c6450d809d069a 0x18f4339867f013e 0x25401c83e307aa 0xdec283851501ce) (w 0xabc0508a1f168a 0x170c0f481ed03ce 0xfc2e985d70d2e 0x10b40ab88c503e2)) (q (w 0x22c201cc3470916 0xaac5fa87c10982 0x39c30e83e30daa 0x2d141a0837b0a0e) (w 0x1acc21080a1143e 0x7b40f380370002 0x1a5c2e181f103d2 0x122c21685d30bae))) (q (q (w 0x1e6401c8859068e 0x7c401f81e70b86 0x222a01cc157118a 0x55c01c884f10fa) (w 0xaa41098799118a 0xd1c23285c303ce 0x192a01cc1f1007e 0x1a0442a838b0de2)) (q (w 0x170c0f881e70f32 0x28601c8ceb0ba6 0x15743e98de1195d 0x1bd4210886b076a) (w 0x183c3a941478002 0x290c1f08ab50046 0x194a0abc697152e 0xf540c1817d05e6))))) (q (q (q (q (w 0x13d400b8d0d0a5e 0x55c65784bb09f6 0x1bd4418814709ca 0x22f4000842110aa) (w 0xe4675886f0142 0x175c2e9834708ca 0x7a401b82130b86 0x27e426f403983e2)) (q (w 0x20d2050c511094e 0x14a0a3c4b7086e 0x108445840538602 0x7a634988ca82af) (w 0x1182155c4f515cd 0x133427940d381a6 0xd642ce8d82855f 0x7840ce89ba85e7))) (q (q (w 0xd9e0c785e2868f 0xc41d0c6190741 0x10c62c387cc87c3 0x14461dc84b50079) (w 0x15be210818f1061 0x178c0f3861d1aed 0x18961c28389012a 0x1842325c1e10f89)) (q (w 0x242462387b10a9a 0xec25084308a9b 0x10c637a80850f8e 0x2a2c47984c30f99) (w 0x1acc47c8a688ea7 0x1d4c21887d70ed3 0x12142e487d30d2e 0x1f1c21b8d288863)))) (q (q (q (w 0x10c425388c314aa 0x10c62e487d3090a 0x1a9c23f843f0e65 0x29a42838c690fae) (w 0x37c2e487d30d16 0xdec380866d0572 0x1a5c2e681f10b62 0x6c3858bb48ea7)) (q (w 0x132c276844f071a 0x1e663bc87c30f9a 0x1e9e12b82530435 0x294c3e2482997c2) (w 0x11840778371018e 0x13a427785a70e36 0x1e6421b882909ca 0x1a2c3e184650ea6))) (q (q (w 0x15b433585c90fa6 0x19b40f885b10ad6 0x1a5c2e684310e02 0x139439984608ea7) (w 0xe8c5f047998d16 0xe8e1b485630f32 0x139410d825317c1 0x10ec1538461038a)) (q (w 0xe8e1b4868b0746 0xe4c00d86fb0e4d 0x1f34276844f0a7a 0x3ac23587c70746) (w 0x1f0c3a987cf079a 0x19ac2e487d30ef2 0xae40b485b10ada 0x1c0433688e303e2)))))) (q (q (q (q (q (w 0xe8e34b85cd0862 0x113c00d870b01b5 0x1a5c33587790f86 0x1c9e37a833481b7) (w 0x3ac3888b330506 0x1ee43a181a706fe 0x36c27584f10b4e 0xae43bc87c3071a)) (q (w 0x181206dc6970cda 0xe441108263050e 0x1c6c07780c908a2 0x5a427584f10b4e) (w 0x173447181f10572 0x2eda3a9c37d0d2e 0x1d4c227801b0e16 0x1a5c2e681f106fa))) (q (q (w 0x113c06d87c6889f 0x15b433587790f86 0x238c0f882f50ad6 0x9a06dc5cd0cda) (w 0x23e43eb47538976 0x1f3c430858714d2 0x1f343a987c706fa 0x16c41bd83a301b6)) (q (w 0x1f4c21887010cca 0x173410986970b92 0x36e3de87c103e2 0xe8e6c98b331769) (w 0x1bd419a81a70fe1 0x16c41d1828305ea 0x15b43d688e901d2 0x7c465d886f0e02)))) (q (q (q (w 0x215434b85cd1192 0xdfc00d89c48863 0x12ac2bf87170df6 0x15fc08989468aff) (w 0x15ac07483a30862 0x232447485b10ada 0x21bc3d68cbb0e02 0x7c42e686970b92)) (q (w 0x173445c411381b6 0x11400d8b668863 0x1d0c3a386f909be 0x98c072843106fe) (w 0x17340f880350746 0x10842f283b68863 0x2aaa2bfc4850e9e 0x22fc11885070da6))) (q (q (w 0x9c24288f3086e 0x6404f806b0afe 0x1d0c3a386f909be 0x10c424284ad06fe) (w 0x15b41bd83a304c6 0xd406f80e50cca 0x363c38085b11192 0x84c34b8cbb11d2)) (q (w 0x36c08981f10b9a 0x15b421888c88033 0x12ac2d88cbb0e02 0x1a5c6c789370032) (w 0x7c42e688e901b6 0xdfc22788a68033 0x209c17d80010152 0x1d1c39c8855021a))))) (q (q (q (q (w 0x363c00c84df09b6 0x5a401a86970b62 0x173446481f111d2 0x15ac2b6866b0cda) (w 0x209a013c5c90e02 0x86c06dc1c51b3e 0x29a089c85504c6 0x64089802701b6)) (q (w 0x21542e688c903e2 0x71405340278b92 0x1a2425988dc81b7 0x27a441087db0eee) (w 0x19ac00c88230f22 0x9c46482f50e02 0x173447480c9018e 0x71401389ef03e2))) (q (q (w 0x20842598d1c8227 0x64663882313d2 0x44c01387010cd6 0x17340f888e90192) (w 0x363c00c810d176e 0x173447480350d2e 0x1c042b6866d03e2 0x302c02a4027839a)) (q (w 0x3ac23586f90e12 0x4340e68027079a 0x1a5c2d88d8f0032 0x1c042b688e9006a) (w 0x9e2e681f1128e 0x23a40b480350ded 0x9c10d8263014e 0x1562e688c903e2)))) (q (q (q (w 0x2be41c884ef07c9 0x2174369837f0aee 0x137c3a380550002 0x29c131825304a2) (w 0x363c4a380270436 0x5a401a86970b62 0x173446481f111d2 0x9e380856b0cca)) (q (w 0x232201acac50a7d 0x41c22f40558b9a 0x3ae34482db08c6 0x228c44083691046) (w 0x127424288af10a2 0x1c8407780c70b92 0x129c2d8837f0e8e 0x19b434b8019021a))) (q (q (w 0x173401384910e02 0x1a9c41540ef83e2 0xdec24e88211202 0x173447485b101be) (w 0x29a428386d303e2 0x1a5c013848501de 0x2162089c7010cca 0x44a0b4c84f1292)) (q (w 0x1b4c0b4801907ce 0x1c043328a690a0e 0xdec47480df01de 0x1a5c2e681f10b62) (w 0x44e0138485093a 0x44c45389491179 0x3bc53485070da6 0x23a4332837b01be))))))) (q (q (q (q (q (q (w 0x1a5c38085c90b62 0x127424281f10b9a 0xdf42d840ef804e 0x5a6411881b0227) (w 0x8c621085e50cb9 0x232417a82db0335 0x9462e6801901de 0x66a131c82310a2)) (q (w 0x5c481852f0306 0x5c26886f50842 0x2214260842110d6 0x98c08982db0b92) (w 0x6b434b85cd03e2 0xe4607786f50032 0xe461c885c9104d 0x1414450807b1945))) (q (q (w 0x2884518805f00ca 0x5c1db83af09a2 0x10842f2886b0986 0x208202fc1ad0dea) (w 0x3554272834d1486 0x1304210886b075e 0x1bd412881691222 0x173434b83910afa)) (q (w 0xf4077801903e2 0x5a640a806584c6 0x11345b284f10809 0x6c33689b10e16) (w 0x122c216870108a2 0x7c42e686970552 0x130c1d7834d109e 0xf407784210bca)))) (q (q (q (w 0x6e0b4806504c6 0x17340f881131091 0x130400d41138d2e 0x98c07780190226) (w 0x172442a401b80ca 0x1bd200dc0650036 0x1a5c3b4406581de 0x64077801b096e)) (q (w 0x1afc1f48ae68227 0x227c2ad80170d7a 0xbd4089882b0a42 0x6b400d84b700aa) (w 0x2054032801901de 0x4bc06f88e880cb 0xcdc14182210086 0x7c42e6805505ea))) (q (q (w 0x3bc0d6801b096e 0x216400c806505b6 0x6c25b86970ed2 0x29a202ac01901de) (w 0x148400c8113896e 0x156077801b00aa 0x6c25b852114d1 0x6a097c01901de)) (q (w 0x44e00c80ef0226 0x1994369887910b1 0x1a5c15c80df0e02 0x6400d84b703e2) (w 0x153c283812f00ca 0x6e02a80ef0226 0x6e00d866d0e01 0x1563dc80e90fd9))))) (q (q (q (q (w 0x19622484ef133d 0x24b2077c6fd0f79 0x21e45bb80f503b2 0x10dc22f81ad05b6) (w 0x1c0c36b41138d1a 0x4be37a85070a46 0x5a6416811f0ff5 0x70a128c34508bd)) (q (w 0x70e2bd81fb048a 0x7ee5fc837b0f1d 0x1d0c08c80450df1 0xa6414d838110f6) (w 0x4660748bf5143e 0x251a06bc0d7140d 0x310420d424580a2 0xea414382850df6))) (q (q (w 0x22e46c98ad5039a 0x98e0f880510866 0x1f8c368816d05f5 0x1d0c33685af06fe) (w 0x1c7a14dc26d0e6e 0xae40728403050e 0x73437c826d0536 0xbee0e381f11976)) (q (w 0xacc2d780e906fd 0x1be43a182fb1772 0x7c465d81cd038e 0xae45d2829a838f) (w 0x2e0402286390752 0x98c0e3821f014e 0x173465d801b094a 0x2d22053c69703e2)))) (q (q (q (w 0x2b8c1dd41c78096 0x73647183a901be 0x193a131c4c708b9 0x1c446b584e70316) (w 0x32d214dc49f0df2 0x42441542fb8bce 0x27da1c8c81106ff 0x230411c43a3884a)) (q (w 0xccc0cb8928879b 0x24a414a887287cb 0x33640b043e587ca 0x14344af853d0726) (w 0x31120b0c4ed0d66 0x6bc1d3439381c6 0x1d3429f43e990e6 0x1a243f7440397d6))) (q (q (w 0xf430c85b4880b 0xd74202898d189a 0x1a242f283691aaa 0xa0201ec4bb0842) (w 0xa442f382d318f2 0x106e20f8e08880b 0x10c643b87b5014d 0x14408d8459128d)) (q (w 0x176c626444f8bae 0x2e2c45984ff09ee 0x21dc3da88890232 0x1bd40d38431094a) (w 0x374c45e445190b2 0x18d42278865038e 0x175c2528d7510ee 0x217c4e9884308a2)))))) (q (q (q (q (q (w 0x22ac3fa88590dea 0x113e41581091022 0x14444486511bf9 0x43415480e90236) (w 0x13f42d288b30932 0x424408844f0d1a 0x163442c44599056 0x20ac22784591086)) (q (w 0xe34264444f8fea 0x116c39f8437023a 0x1a341a6844108c2 0x162422484e509de) (w 0x74436588ab170a 0x21dc3da810d1372 0x20440e785d30956 0x184c415844f0212))) (q (q (w 0x7146c2888888b3 0xae2231c5c10e82 0x11410a8cbb082e 0x1ed45b180e516c2) (w 0x94c22440e590ee 0x764648881e842b 0x13944f98ccb198e 0x1ad454f86cb1156)) (q (w 0xa8220bc5ef0c1e 0x113445583690abe 0x141c1ec86670bca 0xf6c2a086cb1112) (w 0xf5c27784c50c2a 0xa1410a80e48543 0x1772072c4ab050e 0x100c15388b303b2)))) (q (q (q (w 0x2d8401380511112 0x20443da84df0c4e 0x210c34584ab0212 0x21dc1e0876f0aee) (w 0x3a414c82b8804f 0x1d3402280350e22 0x32ec3a28d850432 0x1ed4013808303da)) (q (w 0x274c25581091022 0x21dc2db87611086 0x2ffc2468218804f 0x38428c87450eb6) (w 0x1fc0258cd501d2 0x11042db8761004e 0x39425588770f6a 0xb344e98843082e))) (q (q (w 0x204442c868b0546 0x23f42ee40278212 0x14242f288b312d6 0x14f430482571112) (w 0x9c27484490c6a 0x210c20b82a101ca 0x1fd415182cd13a6 0x116445e868b10b2)) (q (w 0x12ac41581091022 0x2cdc4214027889e 0x118c1ea8d98806b 0xe7203fc6170062) (w 0x7141a68d8515c2 0x15cc30b881d131a 0x22ea041c5d700a2 0x117c19b8551018a))))) (q (q (q (q (w 0x1c429c8843059a 0x7642c7843300fa 0x1a2c08681c503c2 0x13ec27e81091022) (w 0x187400c40719112 0x2cdc20788430cb2 0x1c42cd834d073a 0x1442b98617030e)) (q (w 0x2aac041807f0bae 0x1f5401e8889021a 0x1a2c084881109ea 0x9c42c86f51056) (w 0x7c40e2803480e3 0x1c41418d930446 0x222402885d700fe 0x1a2c37a803d0faa))) (q (q (w 0x216441581091022 0x274c2288842806b 0x42440886f510be 0x216441587f500e3) (w 0x2f0a03ec0351156 0x185c2b984310062 0x13dc42f8c4d1086 0x1f41c687f509fe)) (q (w 0x1a2c40880351156 0x216437a882b0212 0x1c645c88bc2806b 0x1f601f80310d16) (w 0x764514813f0ecd 0x371c317408383c2 0x185c626808315a6 0xc401f807d0c32)))) (q (q (q (w 0x217c40888430862 0x9c0c381090d16 0x216437a8443006a 0x1f63fa838d1056) (w 0x1fd403e80711055 0xd3468b407190b2 0x1f625785f30ac2 0x17b432d805706c5)) (q (w 0x1574478851f1142 0x11841a6839d081e 0x1fc4208c4d0872 0x22cc6428031007e) (w 0x204402885d700fa 0x9c0c386f506fe 0x2aac4448689006a 0x43403888ab007a))) (q (q (w 0xb94558882a806b 0xe44154810d0426 0xd603888ab006a 0xd44218b691055) (w 0xc1c0af403590b2 0x35c392403d8d1a 0x144278874f1396 0x11441c683530042)) (q (w 0x274c421803d1156 0x174c43b87b510be 0x204442c86f5117a 0x863fa803506fe) (w 0x20aa01ac6f50169 0x7b410d40218042 0x2d8c2c682851086 0x7446fc83df1156))))))))) (q (q (q (q (q (q (q (q (w 0x73c3098b850b12 0x174c25588770f6a 0x112201ec8591056 0x6240c5803d0c26) (w 0xf61c88021004e 0xbd419183a900fd 0x28544d780df0b7e 0x7643b3813d1226)) (q (w 0x210c0c389f303c2 0x22f434582a3059a 0x204441587f5007a 0x1c6013885906fe) (w 0x222408c85dd1165 0x274c304863512d6 0x21dc4088843014e 0x19a43ab407d8f6a))) (q (q (w 0x279c365810f01b2 0x241c053803100fa 0x1ed403888ab09da 0x62c0c484ab10ee) (w 0xa8c166884313a6 0x20ac01e88bd0d16 0x8442c837f1022 0xc042964021804e)) (q (w 0x1a0c21e826b05de 0x1f6a013c47f08f6 0x14743f4403d8db2 0xa042a687b10c32) (w 0x5ca038c6f3066e 0x1a2c03888a10a4a 0x1f642e68cad0fe2 0xc245a781e7010e)))) (q (q (q (w 0x1f6c16685f50d52 0x1c1c3ec40718de6 0x1ee403887dd014e 0x1f6c3f0877d007a) (w 0x1f7405387b8807b 0xb6416682db0fb2 0x1f6c3f080718efa 0x1f843be80a680fb)) (q (w 0x25ac04b811480ff 0x179c66b88d90362 0x1fc437880bb03ba 0x21a2041c6090c26) (w 0x20c4ec87f10b8a 0x1f6c154807f0fb2 0x1f43fa803d09da 0xc24060403d821a))) (q (q (w 0x1f43ee8965169e 0xf63fa87db007a 0x1fd448181970465 0xf601e87b900fa) (w 0x1fc203ec6130fe1 0x1fe3ed86131926 0xf43598a9f0335 0x21e17e808380fe)) (q (w 0xc040e289250fc9 0x20c4c089cf05fe 0x29c3ec89d90fe2 0x1f743ed87e10efa) (w 0x20e03f87b9010e 0xf43598a9f071d 0x21aa01ec08300fe 0x1c43ed407f8dea))))) (q (q (q (q (w 0xf63ef87e1007a 0xe243fa80ff0fd9 0x13b410e40718716 0x73c0b140838ba6) (w 0x1f942b78334810f 0x2ee37a803d010e 0x4dc4258055019d 0x112c16d87dd0686)) (q (w 0x231c00f87230fca 0x16dc24985890336 0x574336866b0446 0x73c5c286131212) (w 0xa0c14688a1173a 0x110c3f0877d0176 0x1bd42e9857d007a 0x33200fc4eb09e2))) (q (q (w 0x282a05dc31f116e 0x21cc3fa84271006 0x231c3ee86971496 0x2ee37a80bb05ea) (w 0x12943fa86b300f1 0x15bc3dc88a90fca 0x2ec0c381ad035e 0x20c13384e5003e)) (q (w 0x1f6c01e87e10efa 0x1fa200fc5d30fbe 0x1e64c284810d7e 0x37413e8b05054d) (w 0xf401f82a900e2 0x1a4436a861d0d16 0x1f72041c6b305ea 0xc0c3fa808305fa)))) (q (q (q (w 0x1ee2041c03d0062 0xf9c3f281c50d72 0x1fa430c85b50b82 0xbac17684e10d86) (w 0x1a2c10981e7080e 0xac434e848e8177 0x1b543dc86b905f2 0x18741f384a1038a)) (q (w 0x106406e87e5054e 0x1c407f87ed0176 0x1acc3488b690fba 0x1a2c01f87e10efa) (w 0x84c041803d0062 0x1bc41f080788177 0x20c05d87f50116 0x7c3f8803f0d16))) (q (q (w 0x1f6c109803d0fbe 0x196c213876a803f 0xbd414040798dea 0x1acc30e83e30daa) (w 0xf418d80790d22 0x1e600f87d90522 0x1f6403c82d90fb5 0x276403e4079803e)) (q (w 0x2a7c3ed801f0fb2 0x1fd200fc6b300f2 0x1f7c01e801f1326 0xf621b8962803f) (w 0x1b4a038c0710fb9 0x7940384079899a 0x1f6047860080e3 0x3aa041c43b020d)))))) (q (q (q (q (q (w 0xda434484bf1286 0x10442087e88177 0x1a24038803f0062 0x2832038c01f0fd6) (w 0x18e423082b909ca 0x1f94022825306d2 0x71c4a3821b1702 0x17340f880190866)) (q (w 0x1dcc29c814900e2 0x1f740e281d903c2 0x1f843be858d054e 0x1ee44ec87d90d12) (w 0x1f6c00f87eb0152 0x2cb43ee40198fbe 0x1f7c34b87db00e3 0x30600f87eb0d12))) (q (q (w 0x31637a83e90335 0xea00cc0c10031 0x22a042c587010a 0x1f6429286e9195a) (w 0x643f882911142 0x3063ef83090de2 0x1f7c18486c1110d 0x242419a40cd8d52)) (q (w 0x1f7c06083090de2 0x2acc105820e819f 0x311c34086110c12 0x1aa400c87f1019e) (w 0x14743f4841f0a42 0x3363ef85f5019a 0xc241698c5b0501 0x33c06687d8819f)))) (q (q (q (w 0x121a060c7df0182 0x643f88303195a 0x12ec15e40cd8fbe 0x7a404287ed1a86) (w 0x1ba4484861d0116 0x1fc400f87eb0f62 0x2163ef86f10032 0x10844bb892b0845)) (q (w 0x1782067c6f10976 0x126423980cf1a86 0x147429087ed00aa 0x22d43dc80850a0e) (w 0x1f7434b801f0fd6 0x3343ec82910182 0x1563ef83030fbe 0x21635386c70fbd))) (q (q (w 0xc0c374852b05dd 0x2143ef86f10d82 0xc0c065405580aa 0x1bc45a787dd0b92) (w 0x15942d681e70fbe 0x187404287ed0d2a 0x1fc402a808b0b8a 0x1faa02ac7db0032)) (q (w 0x2163ef801f0786 0xbdc17c80650be5 0x1f8407f88df0fda 0x29646568b8509ca) (w 0x2e7433686b30d96 0x1f7c05487b9038e 0x184c0e78589069a 0x1a3404287d90ba6))))) (q (q (q (q (w 0x1fac02a87f50fb6 0x1c400c87f1003e 0x7c3f587db0d1a 0x243c3fb40198fbe) (w 0x843eb401f85be 0x1960d3801880ab 0xb0c09586f504e5 0x1540d382db0982)) (q (w 0x236c3328859153e 0x42440885d30c26 0x8405487d680e3 0x22f403888ab0043) (w 0x22aa038c01910b2 0x222445e8021010e 0x2164084881100e2 0x15461488588043))) (q (q (w 0x8641580210d16 0x5a02ac4fd0031 0x62038c561191a 0x102429840858342) (w 0x30669382a68153 0x82065c0011011 0x108426740cd85a2 0x372c35780a8819f)) (q (w 0x10dc2588d288153 0x366079812c81af 0x51a072c37d16f9 0x12b440487bb0226) (w 0x16e2075c801092a 0x129c075407d80fa 0x743fd40eb9002 0xbd45d9401d8032)))) (q (q (q (w 0x2e432c40ff95d2 0x3714191831f02a2 0x207c49f81a3142e 0xb9409e895b05e2) (w 0x6407f88090d5e 0xa9c33d81d90ec6 0x14040ac40ff8d16 0x10bc17b86048213)) (q (w 0xa640da82b70ce2 0x20041aa84a90536 0x13b454f860f1436 0x4c1eb8109100e) (w 0x1e043fe8cf30d86 0x4f406386b30d22 0x37c21f816f0292 0x6400088091a46))) (q (q (w 0x3392063c68b0956 0xb343fc80c704f2 0x78400c813d0ff6 0x3fc4f781d90ec6) (w 0x298c03b40c78f76 0x44048437064a 0x201c16682650ff2 0x2a7c4c080190ff6)) (q (w 0x71401086b30c26 0x32fc40340ff853a 0x3fc40686b313e6 0x7401080c7101a) (w 0x31e02c87fa803b 0x219a07fc6f50d75 0x2082084c33f1216 0x2062087c6b3153e))))))) (q (q (q (q (q (q (w 0x44e07f828d0496 0x1c72096c4f70ba9 0x18342c14147803e 0x6b4522415d8ace) (w 0x17142e6880c82e7 0x65e28f88f68313 0x69e55989cf1001 0x6c621382950cb1)) (q (w 0x266a0dac56d15e9 0x6420e8c68909f6 0x388c077419185a6 0x1d3c08688f3090a) (w 0x83e255874f00aa 0x85616a8d030b71 0x36fc42086c518a1 0x2634677421d8d12))) (q (q (w 0xda433c8a1b0872 0x8ce27c80188447 0x1182132c4391b75 0x12fc03e426b89aa) (w 0x794364842d114e 0x1a442488001107e 0x3e435282b280fb 0xf94013885301be)) (q (w 0x12e405481e7107e 0x1ebc2238389105e 0x1a442e6807d115e 0x1f4c16d85d7110a) (w 0x174c42a82130576 0x12c435540278042 0x163441f8001115e 0x175c44285cd0d1a)))) (q (q (q (w 0x84c15d85d310aa 0x349c14f407d8042 0x141c2128c710eda 0x18741f186d311a6) (w 0x1acc59686770bc6 0x2e5445787af0b22 0x1a442e685c3059a 0xaec2e985d7110a)) (q (w 0x1d52054c213195e 0x19d431287e705ea 0x1d9415342738cee 0x304466427d8712) (w 0x9f434083ab1766 0xbd46588d0d083a 0x3062ed83890032 0x18941598cb90dad))) (q (q (w 0x9cc1c486b30182 0x1a4441f8001115e 0xe4060c0010f5e 0x9c03e80a9107e) (w 0x17342e182130576 0x174c42a85d7110a 0x194400c40278042 0x1c40c0812a80fb)) (q (w 0x1bd426082db002e 0x4640a740718842 0x1f4c054c01910be 0x1eb4010869100e2) (w 0x22142b786f510de 0x212c15d88af0916 0x9c37a807d195e 0x175c109888510aa))))) (q (q (q (q (w 0x17a013c5d30b9a 0x286c260889511a2 0x1084007803f0d16 0x2d43d1405f8dea) (w 0x344c19d873b0232 0x8434880150026 0x1bd405440718916 0x37543e240a98916)) (q (w 0xab45fc40b58292 0x2c541a0885f029e 0x2d40548019067e 0x1a2c01f83470d22) (w 0x17c37a80910916 0x17c0388d3308ca 0x8434884650916 0x1a2c50d83470122))) (q (q (w 0x1bd4210800f007e 0x1ac4a08cb280bf 0x12d410383b70ac2 0x10842b786f5070a) (w 0x1c627b801880d7 0x33bc03888ad11e1 0x244010869100be 0x1bd4210800f1436)) (q (w 0x1a2c01f834700d6 0x17342eb85c30426 0x30a43e3405f804e 0x1a2c34880a900d7) (w 0x1bd4048885b0f2e 0x2f0c30b8c50816b 0x20c41f784008233 0x106c20f87191142)))) (q (q (q (w 0x1572095c6f50c32 0x109c314414f80e2 0x18fc06e898f0d8a 0x146c1c486f5029e) (w 0x2f0c08c861700ca 0x17c05a88810256 0xfc34585d70042 0x17e01385c30b9a)) (q (w 0xfc3458aa71785 0x6205ac6b310fe 0x6dc496811998de 0xfbc345871912d6) (w 0x6dc38c81e1181e 0x1a2c01080b50c32 0x195c1cf80e6816b 0x233a095c28d04ee))) (q (q (w 0x4ac0a14207884a 0x1b0c1ea82070c0e 0x25ac38c83450026 0xfc3458a1b068e) (w 0x211c55280208257 0x286c09586090c2e 0x20e2095c03f0d16 0xd9c451800116d2)) (q (w 0xfc55282170c7a 0x5241e741438c12 0x9c345803f068e 0x4ac0a1896b0b9a) (w 0x842e1805f016a 0x17e2e680270bae 0x16ca05ac8e70031 0x2a7c411860904e6)))))) (q (q (q (q (q (w 0x1a4410988130002 0x46e8412b8d66 0x1d9409541439026 0x50c00088230712) (w 0x4ae01f82131026 0x1ca213ec6b305ad 0x31c43c58675142e 0x2a7c3048c690a0e)) (q (w 0x24c30e827d1046 0x1acc01f86910c6e 0x2bdc6e8427d83ca 0x1274095827d06f6) (w 0x175c01085c31036 0x17c41080270b9a 0x282c17a80fe8257 0x1574283851f0032))) (q (q (w 0x1a4430c8ae700e2 0x1bd4210800f0ade 0x177c17140ff8042 0x6040c181130a2e) (w 0x15bc109855d10d6 0x4b445086f50842 0x3c07f82310032 0x4ac40d84210dea)) (q (w 0x17342eb85c300be 0x5c42ac405f804e 0x13dc21084c10342 0x25ac3cf40ff8fbe) (w 0x44e54b86090292 0xbd40f28a3701b9 0xbc465882e5131e 0x1a4464986c50282)))) (q (q (q (w 0x1f7c07f86b3007e 0x286c57280210426 0x44a07fc03f0d16 0x1a2c01f834709da) (w 0x213c0108ae501fe 0x3fe01f868b1436 0x290c272813d1451 0x25ac1a6879f0fbe)) (q (w 0x176c30b898d10a2 0x1a2c1a38a1b01fe 0x212440a884f007e 0x17342eb85c300be) (w 0x31c1ae405f804e 0xda450d898d15ca 0x3fe344803f1092 0x44e57380bb1a25))) (q (q (w 0x13540f181e5196d 0x2ec2098bc91026 0x2ee21c84670d12 0x2ec3df826b0fa1) (w 0x286c4c681130872 0x2ee1b48689007e 0x10e440981e51b75 0xda44c68467060a)) (q (w 0x44e01f86891436 0x50c41183890ec9 0xfc08982a90002 0x14e4718411388ce) (w 0x1824089834703b2 0xfc1b4846712e2 0x1734013805f0d12 0x44e10985c30042))))) (q (q (q (q (w 0x139400c813d02b1 0x190c440412b952e 0x163438c88330002 0x1d4429c812b0c12) (w 0x3fc34481e103b2 0x84c01085d700be 0x44c2e68027007e 0x206c02f89f30b86)) (q (w 0x62089c1130bae 0x87449e412b82be 0xfc0958389025b 0x7840ec85390d12) (w 0x84c2eb80ff0226 0x170c2e6802700be 0x13d4114812a8287 0x44c0a1803f103a))) (q (q (w 0x84c2e185cd01fe 0x206c2eb802700be 0x17c089888b0bae 0x84c2e185cd004e) (w 0x19ec0cb8280804f 0x35202fc76505c6 0x7943c580fd037a 0x12f4257838700be)) (q (w 0x192404e851f0ab6 0x10e427a88f1084e 0xf8c1ea890919be 0x1a2438c81b7007e) (w 0x1bd4425405f8dea 0xc7c1d186d481fb 0xf9207fc2f510e6 0x109432b411385b6)))) (q (q (q (w 0x50e0ad80188257 0x10e425e84f508b9 0x30e061865282b3 0x56e14886f502e5) (w 0x23b44d68a71131d 0xb3470782c7152a 0xbf414a808d011e 0x57e42a88270d5e)) (q (w 0x6c20b8c6f50f91 0x139430e8a970c12 0x4bc17a855d0daa 0x1bd421381af0f92) (w 0x50a0b9c6b30d22 0x37c6ce41978172 0x188c1aa847b09b2 0xc6c44284cb0076))) (q (q (w 0x1b5430e86570bd6 0x209c16c88ed05ea 0x4343d6886f101a 0x215414a808f013e) (w 0x1fcc54f86090886 0x1acc252869109da 0x2c6c3ad84408343 0x4cc307861504a6)) (q (w 0x1eb4437802702aa 0x129448380190d9a 0x4ce27686b3153e 0x1b5c28381970341) (w 0x209c16c88ed05ea 0x1a4400c8133101a 0xa5404788af0d66 0x57c41f413390aa)))))))) (q (q (q (q (q (q (w 0xe62099c8af0266 0x5bc0e380510392 0x8401388850002 0x6ec3bb8789126a) (w 0x12ac0e2834d125a 0x2dfc32786d482bf 0x1b2a0cbc5a7050e 0x20fa0d0c4f10c2a)) (q (w 0x209c01088af1b96 0x6be34886950d2e 0x87a0d8c5210041 0x82019c033006e) (w 0x10840678657171a 0x210434281d0806f 0x17946aa898d11a2 0xd7425d83690842))) (q (q (w 0x1bbc01040cf8d12 0x6f629a82ae836f 0x72634483c91081 0x820e8c41f18ad) (w 0x111400c41e38a3a 0x1dc42328386843b 0x19cc22e4229823e 0x243c152426b8cfe)) (q (w 0x3a43a5427d8ce6 0x6ec13742818932 0xa763578a948537 0x2f4a150c68b12cd) (w 0x17946e142a583be 0xabe29c8c94855b 0x223a158c4a306a9 0xc400742b78636)))) (q (q (q (w 0x9e0938026801f 0xd1a093c2910cbd 0x70413c42b9807e 0x9e633183ba8383) (w 0x1e920abc4c102ad 0x1e5407e42bb867a 0x46018801081fb 0xef215ec69f0b79)) (q (w 0x13c417942298452 0xb4637a88948587 0x392172c0050809 0x1a1411140e58d3e) (w 0xbce37a847c8447 0x1b4a003c00701b1 0x1a8c07640d98d22 0xa06351828081db))) (q (q (w 0xdca183c5650f55 0x2c0c04043258d3e 0x58634d81608103 0xda0e6c6a10399) (w 0x1a8c43d4037831e 0xd0636080208677 0x821a3c6a90041 0x1af401043558d4e)) (q (w 0xd9e35f802086bb 0x821b9c38b0041 0xc4c010437f8de2 0xe2e37080208627) (w 0x82045c08b0041 0x18cc010438f8c56 0xc2618480208723 0x82181c3030041))))) (q (q (q (q (w 0xc64010439f8a4e 0xc2e18580208633 0x82186c30d0041 0xc540104317862e) (w 0xe8e3798020862b 0x821ddc5250041 0x1b9401043bd8dd2 0xf6e373802087af)) (q (w 0x14ba010c6e30041 0x1b3429443df8d9a 0xf96366852c87c3 0x6209ec13d0031) (w 0x4e400c413f827e 0x4ee09d80188273 0x620a0c1410031 0x67c00c43e98a02))) (q (q (w 0x68e0d18018833f 0x620c9c1930031 0x69400c440189fe 0x6560ca8018834b) (w 0x620aac1550031 0x54400c415382a6 0x5465088ac28033 0x100e0db808b0ca5)) (q (w 0xaf2202c3910139 0x102630e808b0aca 0x373a209c39107ad 0x7443e544178526) (w 0x1442211c2930bd6 0xa4c211806703a2 0x19e2f58421013a 0x2b920a7c1a5029d)))) (q (q (q (w 0x4e40c241d18802 0x122442841858622 0x2142188c5070362 0x30fc1bd838518ce) (w 0x18741de4423870a 0xf960c083e4884b 0x249a217c05508b5 0x13d449344318466)) (q (w 0xdf424b83988867 0xc54189820c888b 0x111e02a845c841b 0x63c024444b897a) (w 0x1d0c1c988508093 0x21242d3834308ee 0x32b4161849309d6 0x5745ce8613152e))) (q (q (w 0x1e342e981cf1396 0xe4e2528691108a 0x389a227c08b12d1 0xb7c4944451831e) (w 0x118e0d1815488b3 0x1162235c14112b6 0xf943d444598522 0xeac343403d807a)) (q (w 0xebc61983b68757 0x25c125805287cb 0xc0c1eb405387a6 0x22c1bf837308ef) (w 0x2344049447b8682 0x1a041b3835d08fb 0xa542d1447f86e6 0xe5c02b84070c52)))))) (q (q (w 0x15e37a81e50cf6 0x60c0ab806f053d 0x10840c783b880df 0xd1c18483da872f) (w 0xa3403788a08773 0x1be0d6819b0672 0x66e345803f0fa1 0x82203c6f50135)) (q (w 0xd746864481868e 0xe441de448786ce 0x12060db8480891b 0x11fc066837308f9) (w 0x60c44b40cd836e 0xdcc01083d70a8a 0x1838636 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69825498636343),(1,14794586003383372529668),(2,106115154387097),(3,65289373785582407280435347),(5,128657491853445),(6,9445795941159391469737),(7,1153050712592744550),(8,9003069579788855607398),(9,128657491853459),(10,128657491853475),(11,9445732883617782431840),(12,10738679948),(13,60480052191273),(14,6826110551174266232872),(15,106115288473640),(16,9445859000902036996222),(18,240188780772721968736582696966),(19,124255954870313),(22,125358554259597),(24,15638241382),(25,57177356402695),(26,106115154485344),(27,584368453558938542846748917854),(28,57728051781671),(29,13423403111),(30,65894390228326215200850017),(31,15369789542),(32,1108019664524034150),(35,11602029736067659326807038243826720089420366741510),(36,9445804952206466400352),(41,120409476579487),(42,14832803936),(43,9113560859510785753184),(44,12885696553),(45,70126147015730145602445445),(46,864790645600198802),(47,325349159708378895057096490936897555447904),(49,959367338091946117),(50,12953329760),(51,633887264978744787379294101600),(53,9002911934010754662424),(54,900803498022609028),(55,77378373727310567582146656),(56,14832853088),(58,106115154387046),(59,604179122219364580645621506084),(60,4686022498755334086747),(62,117111478820960),(63,990902431893364832),(64,29017466504890150285393940),(65,1031441426817654949),(66,10805780576),(67,55531042054185),(68,815241702708772888),(69,16040050790),(72,140751716917332),(73,9076870068534930620518),(74,9076843043636752203878),(76,55617339782617703767531593),(77,140750441865369),(78,11678236816),(80,67959357408044335892045904457857572870),(81,972883635203285145),(82,163421989087109479419942584324),(83,31132976098837046600343558),(84,2152268295700037873923610707881163199890006022),(86,31435318265738588806365201),(90,14698422455),(93,4706086068967896597405394794889240),(95,38551851406509712621966464366888673377),(96,173623839128518585695128134519621342272747093595856934),(97,77380034168492422027870305),(98,12953518176),(99,12886278241),(101,7895963138110584709160),(102,589330189420595642534363709536),(103,125908377215072),(105,9003002016999425663123),(107,125908511531209),(108,69827176546398),(109,743151115872550929),(110,9076870068534930358374),(114,31435871735624143573663766),(115,1071984267951915110),(117,534854479650745681488955252776),(118,28413003779748564375486486),(119,12080840793),(120,10256777044239291965458),(126,8412683682045311631456),(127,5192871323468699784114859615928438),(128,1062975420436652134),(129,968374536876777616),(130,819742003801809042),(131,1031440325292630162),(132,963822003210068035),(133,117659959255191),(135,954862085572755553),(136,9076870065234516426854),(137,140750441848985),(138,819750800901554279),(139,869299193029853280),(140,14765154444),(142,802211744924353257518410235929),(143,100616656592982),(144,128105185615972),(145,990909029164458080),(146,1062975421309165769),(147,1062960025931423840),(149,8781713156154645151889),(150,334878395210160960879506289910290819366984),(151,552186244405247747142592675936),(153,37887460406167546563457895905624760345),(156,1302683),(157,14698143899),(158,1269907),(159,14698111123),(160,1794203),(161,14765260940),(163,7121298993148379004968),(164,1794195),(165,100067035111527),(166,9003074083387744747622),(167,9445732885267049750624),(168,9076703408957552926886),(169,120957017735308),(170,14765260954),(171,9445732875369163464800),(172,1098998719897084000),(173,106114214731872),(174,58830852235300),(175,20828829403145319193336231276941968594777663676441),(176,38386973837479377618796550),(177,55531042054180),(180,864775246866464808),(181,262472306053458114634186244119),(183,572010482681241625),(184,106115623952480),(185,968380032488562784),(186,1071974371340607590),(188,117658147291287),(193,633900866759486182592355287136),(194,999899733328912534),(196,125355600715879),(199,15638012006),(200,968380035039043728),(201,12953329823),(202,10805829728),(203,1416263397510015113270156088878962461257310214),(204,95668317397088),(205,9224403476630446973030),(206,128108474212454),(207,12953329817),(208,8187977805),(209,12953329809),(210,10805715040),(211,7379454293601759830101),(212,31435871735624143372337174),(213,88520954880096),(214,106113677860960),(215,1026926828181184612),(216,122609975935072),(217,1472735358306844738),(218,4353900032386247467043),(219,17248010336),(222,32040039520042627879157793),(223,75566940379783134308384871),(224,125909316493466),(225,1058442131042238627),(227,468396903651024913),(228,1044961022799683789),(230,549710667369536414716009046057),(232,1053963823470870624),(241,122610244370528),(242,16577388646),(244,60480052568134),(252,10847144907794660253730),(253,574442565386721367666364702745),(254,70126146975197199670255779),(255,968384432145981542),(257,96218610196582),(258,100616656707686),(259,8781713156154645291153),(260,100616522457190),(261,100617059360870),(262,860279899013005438),(263,13422501913),(264,1049464070926041191),(266,65289115526649130328825958),(267,17181605972),(270,11678261344),(273,70126147110321683514859606),(276,609140252252913194481826996326),(277,9445705857618749947999),(278,9113547357509070930072),(280,9445795941158921568352),(281,14832853205),(283,2743307479010192540067842427035027538925133892),(285,1107986675685253289),(290,468414496172720153),(296,73752444949314402407039108),(304,9445732885817342894176),(305,9003002018649834332322),(306,1108019663920128213),(307,6778748969),(309,135804451750101),(311,128654740119714),(313,40712313422316067925738117700619386935),(314,1098999269787607193),(316,3837386676579804274711),(318,1112488624769933352),(320,423386197419933721),(329,11879653534),(333,128654740119717),(334,968378385838825619),(336,125906363785385),(338,1062975419631083653),(341,8634071639125399076960),(342,125907840344228),(343,8117540287061851127940),(344,414377899861417989),(345,34088551759894),(347,828758550046113894),(348,9003042542797995417702),(349,32039855012065095822385156),(350,495452590436966473),(352,7859182271293690134624),(353,55531243479117),(356,977398229208604758),(357,855784545655636070),(360,70125778116882415158607968),(363,4990047234985534171455083749498965),(368,828761848513462312),(370,69218382739866198042026080),(377,70125888882923499357519968),(381,1099007517063979172),(385,12953575550),(386,8634058123377103929509),(387,486445941273698309),(388,106115691372670),(389,106115691307134),(390,106115691176062),(392,67404698560750065298350153),(393,12819292286),(394,12819226750),(395,12819095678),(396,105015642808446),(397,15637749862),(398,7084410011900531949695),(402,2555841132721848326258724927250438),(405,2576158202832879230026447457550342),(413,138849828976476634255132594237695913533446),(416,2056318),(417,30529029805961730265759748),(418,108312768168068),(419,16577388670),(420,116009349562500),(421,124805442584708),(424,262473817026188621641226010630),(426,16577650814),(430,16846250110),(431,106114617524378),(432,32040223973972566092587012),(433,1108019663920160987),(435,16846119038),(441,16576921702),(442,954875284611965060),(443,1026932878649892996),(444,1026937276964839556),(447,17248559230),(448,179227241021511),(449,179227241136199),(450,118210990497894),(451,14362935495),(452,16577650790),(453,131406606360702),(455,16040943742),(456,16040452222),(457,58033125269413267239149593),(459,7969898771128894931040),(461,968384433957421152),(463,122610245099646),(464,77380255538428507475165389),(465,141300197212256),(466,3800421132487614685207),(467,140750441873568),(468,463904850170945558),(469,9224480056517621735526),(472,869299194036560032),(474,9445723874768790487136),(476,9445858987704877244542),(477,122606217838688),(478,1153052361390276734),(479,73753182891143743806185641),(480,1824016129241743426),(481,117110941851817),(482,8154415732770865184865),(485,959367338091946148),(486,574459795531526292528778248295),(487,120407396073604),(488,129203489095812),(490,16040943718),(491,9445859000902036734078),(493,9445859000900962992254),(494,4021858630813608386568),(495,1004422578033639551),(496,1004422578033385569),(497,16040452198),(498,574473094970082798742581878982),(499,125907034874009),(500,14832804045),(501,1153052362061488304),(502,172881887584466242222178526794604179824646),(505,7969961829224621981798),(510,6913040420),(511,9445723876418326364256),(512,14832738400),(513,8707908152262124159072),(514,131402243899518),(515,106115154255968),(516,1076429586952806473),(517,134152700993689),(518,8449568162992670687328),(520,7416419872882147139680),(521,9445859000898815385726),(523,9445804936813304160414),(524,1031442525658071142),(525,9445777926760680521824),(527,14027432032),(528,14027399264),(529,497712046936329903452184829977),(530,1153043563149246575),(531,14026940512),(532,941364485729419361),(535,118761551593568),(536,134155117199573),(537,1098998720098902112),(538,114911918678112),(544,1783483732595408962),(546,31435871731112847029248008),(547,1098997070630109280),(548,7248552027),(549,1098995421160874080),(551,891805646093008998),(552,9445804932963335544934),(553,1031441426146468003),(554,8449599694788474773668),(556,140750441750681),(557,120960776315076),(561,120959232327825),(563,1031441426146426982),(564,633892403614634591978979000416),(565,137453719216321),(566,869299193029853337),(570,9003074083387744739430),(571,9445859000902036758654),(573,12953043046),(575,9261337509270549151846),(576,9224444015624162623584),(579,1130528864486801508),(580,463922444504834121),(582,1153043563149647998),(585,486444290798067748),(589,604183655912936430039031283893),(596,436889297707253777),(599,119311441764448),(602,119311441666144),(603,119311441272928),(605,119311307448416),(606,119311307055200),(608,119310501748832),(612,977398780306587745),(613,977397680794959969),(625,999920078253867162),(627,4685909893919766388768),(633,32040076413534074370097218),(634,121510733455456),(637,121510330736736),(641,995415378645057633),(655,122610244640864),(661,122609909063777),(668,117112149655684),(673,122610379333728),(675,122610378874976),(676,109962437927015),(677,122610110439520),(681,141302076940384),(682,141301808111712),(683,9445732885817342951520),(684,8191345279406278180960),(685,9445732885817342558304),(686,9445732885816805687392),(688,9445723876418527690848),(695,905329638778912864),(696,134701919838310),(700,40878588658308655252281199112474664996),(706,1071967224515027046),(710,117110941868213),(715,1062977070777794724),(718,553993337607725124),(719,1026926279431913575),(720,959382731389051049),(722,1098999269787607136),(723,1769972933713297474),(729,9003074083389892231270),(731,1806001730732261442),(732,869295343665283174),(733,1031445275377049696),(736,1099008066819752038),(739,1751958535203815490),(748,1108014716520022118),(749,129207046316134),(750,69218936178212807294337126),(753,8781695138458540515430),(770,262470491963644309505084358662),(773,7181475932),(788,137451906875536),(792,572024228724326431),(794,59928282996761),(795,1044943977483362406),(803,106115154387040),(805,69217681637475212269338648),(807,14462819345579271913478),(823,9445732885813584339040),(839,4371118938472626196593694367759398139850702852),(854,3541982045879048208390),(860,328785315336847385),(871,1153027620230922398),(877,4685936913316762279977),(878,15905841244),(879,4501537032622934777875),(885,3800421139085892444185),(886,215421515808933400127878594564),(890,17248559200),(891,4648863258642112184326),(893,14647012050793696116740),(895,970583378695953333385852747782),(898,633891798155496993303129145440),(901,531454995149791251),(902,217711557312578),(903,1004359347591594057),(904,262470491963644302907209203716),(905,224307687669826),(906,3763523139640452431888),(907,3252551),(908,9003074085041038983270),(910,7121298997547969486944),(915,869299193499615328),(916,137451906982058),(917,3350817),(918,15906611327),(919,1328587180855132166),(920,134152566661283),(921,1099004217321234578),(932,131403519107230),(935,116561655046169),(940,11602029752402043706506979018667421191080977350662),(941,8052374124127189899089050991738886),(942,828762947690086502),(943,7933059328928937877606),(946,609136625364764877852272533606),(950,1026909785281298532),(954,360328107062009881),(955,15772139683),(957,855785096552456294),(959,954852191243370580),(961,73752592523261496807063649),(963,9076870068531105128550),(967,574464024742419781414476505113),(968,98966919331972),(969,1108014716520284262),(970,968391031362732128),(973,9003002016999425876137),(974,1463728159052103746),(975,105563989098628),(979,59930363371558),(980,999917329072070758),(985,609131789255712101706524459154),(987,963870387896049761),(997,905332389907341457),(1009,423386199433338905),(1017,38387896309796549945917471),(1023,9445732883617581105248),(1026,7896161326732772384852),(1029,1044961022464073892),(1031,1490998),(1038,8560320698775345209508),(1039,1126028562656436378),(1042,1153052361860161737),(1051,9482725438311479287972),(1054,7895891080516546781208),(1059,1053962173800874068),(1062,463922444504809545),(1076,6789217030038277103708),(1078,819752450236145826),(1080,1031445275444158665),(1081,12953575568),(1082,9076798001594171441248),(1089,633895425929192633554361434208),(1094,125357211844645),(1096,1031445275377049801),(1097,125357748813929),(1100,70125113921492577663877265),(1101,2048768510207443320906212068868100),(1102,130307497607301),(1104,12953460894),(1106,9445795925764081000544),(1119,8191327264458147430550),(1121,117657945514073),(1128,128657491853511),(1129,7932969247590541803664),(1130,9076798003793328914582),(1131,125355601207443),(1133,486445941139456041),(1136,1058473469204021350),(1138,950359038520238226),(1143,9445732883614561083488),(1145,117661167190105),(1148,1004372544080232558),(1155,414379549934166035),(1156,106114550341728),(1158,106114751733918),(1159,101716973527080),(1160,128106594992228),(1162,65289927187899670831825049),(1163,5192871329514251331994331001659550),(1164,106114550341785),(1165,12416524441),(1166,959382731456159913),(1169,1031449123533430937),(1171,1098999270056067285),(1174,108312969625746),(1178,1053962173867958469),(1180,9224241332749740654736),(1182,9224471039423098298470),(1183,16577446042),(1189,1017909734395904163),(1193,1107991623554752662),(1197,137451906744464),(1198,9224480051571094888658),(1204,1071965574308085862),(1205,1062977070777671843),(1206,15235195044),(1207,7932955736241769619603),(1209,70124745022643749386526856),(1216,59380540940324),(1217,8560320693827207323829),(1221,8707921674611717644457),(1222,1099007517265797316),(1223,15704875175),(1224,9076870049834910638119),(1227,905329640255856742),(1228,129204093075588),(1230,9683608118112069390819707958078816019730158264326),(1236,137451906982042),(1240,100063477383175),(1243,7933005281335362977945),(1253,31435797948646747076239365),(1255,486445391383535689),(1256,414379550068875332),(1260,125907034874025),(1270,57181517684777),(1271,15369412772),(1274,129205569773722),(1277,1098999269787607241),(1279,106115020169380),(1285,69826907979838),(1291,16040419490),(1293,1099004218328064201),(1296,633895425966095133300089233584),(1301,109961364119641),(1303,77379960363496781145694330),(1306,14832099436),(1308,1076465322825826422),(1310,9076653869361651900585),(1313,50583374045252),(1322,116558433886297),(1324,468429892825489444),(1325,50583441154115),(1326,117110136447129),(1333,38387195193896963911598121),(1334,2576128491667288936085706539925510),(1339,15906726078),(1340,486444290798067732),(1346,869295895434625184),(1355,8523710556),(1356,486445941139071012),(1357,3984965149813551734820),(1359,67077457846357),(1363,130300315967573),(1368,14295695541),(1369,59380540940329),(1370,50583374045204),(1376,16443228314),(1381,138003475005653),(1394,128657491853504),(1395,128657491853492),(1396,69825498636350),(1397,382836206641291283),(1400,2576128492272046993798200480104454),(1404,2576128492272047016320048250077190),(1410,819750800968704165),(1411,609123930056743459323696586760),(1415,1126017567338725527),(1416,1053962173263708200),(1420,572024230804463647),(1423,172883715516359266756832274683508545830942),(1427,3837233542096906035205),(1430,134153372098741),(1436,486445941138989091),(1439,12215287927),(1445,9224435015574619504751),(1450,9224480056518695936215),(1455,31435318265738591692202009),(1458,50033685340228),(1460,125907034890421),(1474,58830852235305),(1481,1062977070777917636),(1482,572010484829167641),(1484,32644834507276465109377092),(1485,1076460377775333538),(1492,129203757678755),(1495,105565465780308),(1505,604186074354943536047022768328),(1510,604179726793211598816805068946),(1512,33249297426088779860983830),(1517,65289410746632245154619542),(1521,105011884245086),(1523,1098999269653364805),(1532,3247018808627530489881),(1536,3800421132487614578713),(1537,4353827965996116385811),(1540,134152566677657),(1553,968391031162069145),(1556,134153372082329),(1557,125906430894243),(1576,1053962173263970376),(1582,51683154108442),(1583,117110874644633),(1589,589330793883280211041428635680),(1592,999917328065290387),(1598,1107991623554752678),(1599,70125113998062017867710609),(1601,122608365330550),(1602,3800421132487614603289),(1609,15369437365),(1610,990910679573217461),(1615,869287647083937937),(1619,4685936917165052977193),(1620,9076667383459068715158),(1622,6913040425),(1623,1026937274548166740),(1629,531454995149824019),(1631,67076988084309),(1633,16577372324),(1634,15772164271),(1635,15369412741),(1637,138004079018197),(1638,118210453495961),(1642,3579064689608527888401),(1644,572024230804963375),(1647,1053968221517553861),(1648,100617462030500),(1651,125351573872676),(1653,125357748199465),(1655,1053962173935091798),(1657,9224480056518695903379),(1659,12953501750),(1664,905319193217540233),(1670,1053967671761666148),(1671,7822234731705210650708),(1673,1053962173263577112),(1679,954875284611965091),(1688,2576168112700570624422408457125954),(1689,963835197349601287),(1691,69826908110910),(1693,117110270763161),(1694,125906967765138),(1699,7895778485578060464195),(1709,109964048539749),(1717,572022030372397118),(1721,125357748953229),(1725,584377823914875376269286883422),(1726,134152700993705),(1730,328789163828871193),(1732,116561655931021),(1737,3800358068347996520473),(1746,9224480056519232798924),(1750,125357748199527),(1755,8412706208291128672397),(1757,1108019663920128210),(1759,1108014716319080658),(1762,15906726042),(1768,905332938588864598),(1770,15369412771),(1771,134155788001449),(1772,4523291815260892398415288331763778),(1774,16845807780),(1776,1004350551364132889),(1777,16040419495),(1788,486445941139406884),(1790,9002875899166422532248),(1800,463924643527991334),(1802,8449581673792694001800),(1805,117110270763177),(1814,257520848127785009090075869192),(1816,9002970490152766398572)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480544 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2e186830b0139 0x314223ec0650671 0x128400b84d11442 0x1c4572448f890a) (w 0x123a24bc3f50bf2 0xd2412841998332 0x1a3400580150026 0xcd2005c4f5097a)) (q (w 0xe444848a970606 0x18f430484e5152e 0x11ea128c4970c82 0x123e30484e5152e) (w 0x125e3a784a10f8d 0x242224fc72d0605 0x123637a8547091a 0x102251c35507b5))) (q (q (w 0xe5c1bc868d08ae 0x83414b8009017a 0xf5c06e82710a86 0x63c1b9865b0042) (w 0xd5443a420d8842 0xc0c1de42718362 0x6c41aa802086f3 0x13945cc8216872f)) (q (w 0xd4c10b44578c12 0xef222bc1b708ae 0x5c31f84270616 0x228c42781ad0362) (w 0x83c24a84a10f9a 0x1540db8457090a 0xd9c1ae8c5088af 0x18fc1c88198895b)))) (q (q (q (w 0xe5c31d85f90c82 0x6dc24584971102 0x6661fa84ad10fe 0x115c1fa807118a1) (w 0x6dc66180208987 0x1c8c0b28134898b 0x324388800318ba 0x72c262850708de)) (q (w 0x10b43cb885b038a 0x8c0db83971102 0x123c424400386b2 0x2ad430480031302) (w 0x1a54272887f13a2 0x12b412883971102 0x17bc22b8199036e 0x206c02a83f50986))) (q (q (w 0x60c400400388ae 0x1744675808b08fe 0xfd400185c31b5a 0x123c42a4003836e) (w 0x1bec38686ca8193 0x20fc1d282b503ea 0x300c1de848105ea 0x12241be850708e2)) (q (w 0x2744011834f0192 0x22bc34a8ab5085a 0x6dc30484e5072e 0x2214250886f0f5a) (w 0xc2438055114e 0x85a001c25107ea 0xc0c42740238556 0x6dc26884f5077a))))) (q (q (q (q (w 0xc406640c984a2 0x32402a8846826b 0x3261fa80030c2e 0x2134283837915c9) (w 0x32412881b7085a 0x185c1fa807118a2 0xc2408240c98006 0x12dc1de817f15ca)) (q (w 0x6c41aa84790906 0x4d20b2c01311a2 0xd240b28cef0192 0x227400a80130696) (w 0xc30b825100e2 0x2b92001c1b707ea 0x150c05e83bd0616 0x196c1a283af0766))) (q (q (w 0x227446880150026 0x6dc1fa86170bca 0xcd205ec0030842 0x186a064c49f091a) (w 0x32209ac0bd07ea 0xf5a064c64d036e 0x167a0b2c3470632 0x18240c785eb0192)) (q (w 0xef2064c0bd0006 0x1fec20b83bb062e 0x5fe0018421036e 0x6dc1fa820d1029) (w 0x84c2fd85fd0006 0x60c65688548307 0xeec1de417f82fe 0x5fc14a88a10616)))) (q (q (q (w 0x6dc09a80c90cb6 0x1c405e80030842 0x195a05ec72d04a2 0x32605e86550aa6) (w 0x196426883df0715 0x55209ac0bd002e 0x754153417f827a 0x1946db81428307)) (q (w 0x8ea0ccc055095e 0xcda0fac201045a 0xf5a100c3090746 0xcda106c08b06fe) (w 0xe1a116c29506fe 0xf6a128c093072e 0xeec48642ab8362 0x7ac0da821e868b))) (q (q (w 0x3c607886fb06fa 0x22c185847f0419 0x14dc6bd41b586e6 0x142c0d941eb881e) (w 0x6ce3ba853b0706 0x5a10fc7f30eb1 0x209a1a5c1ad0dea 0x33c410434f995a)) (q (w 0x124424a848b1036 0x3dc0c24359869e 0x204c2038814830b 0x194a1bcc6db15d2) (w 0x19437a855d017a 0x15f44888421102a 0x2c9c07180f0874b 0x110405780ad0e36)))))) (q (q (q (q (q (w 0x11141ec8a6d0b4e 0x206c1be877500a2 0x188c2838513074a 0x34dc36b861d0c3e) (w 0x205c31886db15d2 0xd3c2e686930f0a 0x38e1bc87bd06b2 0x1fdc574815b1029)) (q (w 0x1a4438240e381c6 0x228409c815481e3 0x3c41a7c065066a 0x3a4239435980ca) (w 0x34da1bcc8130f7a 0x1c9c17a830b0d22 0x208a1d2c61d084e 0xaf41dd83670946))) (q (q (w 0xe3c2b2809d15ce 0x1bd418581b50722 0x1a4451c42bd8c3a 0x209c15e86b3066a) (w 0x206c32284270dea 0x2bc59342bd8842 0x11141ec83610c0a 0xb943fb80510eea)) (q (w 0x15ac13482f51026 0x16c469b80e9104e 0x144c5e881e90b56 0x172c1be80d90a2a) (w 0x1acc3488785102e 0x51427140af9036 0x53438c8475125a 0xaf404e868900be)))) (q (q (q (w 0x109c32486450c7e 0x8c573855d0872 0x2bc1f183d51212 0x121425d84bd0f7a) (w 0x208c221861d0dea 0x2424011855a80bf 0x51637a83e307aa 0x1bd400b86490749)) (q (w 0x8c13080ae83d3 0x6b431687bd01de 0x17c0a281e91212 0x208c221861d0dea) (w 0x1874359869111f2 0x76c0ea876c8047 0x51618d840280bf 0x7561a38313058d))) (q (q (w 0x21520edc1a30139 0x64c45041e98606 0x98642a83310666 0x98443981a3074d) (w 0x3254453426190aa 0xb1e2838424857b 0xb9613086f510a9 0xd864ad81390139)) (q (w 0x4ca1d2c13d0031 0x207c19383c90a06 0x52409e82ef12b6 0x9ca099c8a710aa) (w 0x18d44428273831e 0x4cc02f880d014e 0x1eb40008a97115e 0x19d434b82a910de))))) (q (q (q (q (w 0x21541bf88a709da 0xb9413082a31562 0xc0c1764133853e 0x2cb43398c7c85cb) (w 0x4cc41f88550372 0xac0d18142864f 0xf241e888d30a06 0x9dc0bc80d10282)) (q (w 0x31f44a989a9131e 0x2cb433986750e52 0x20fc08688550b1a 0x1bd414f83270266) (w 0x14aa068c85504c2 0xd041de83d706aa 0x9863618d0c8267 0x57c1e389fb06ed))) (q (q (w 0xa9c23088d7005e 0x229c457868d086e 0xb3441f8a9f0002 0x215406882d9101a) (w 0xd3c42a402f8d66 0x139401786f502bf 0x1b3a017c855152e 0xaf213bc13900ca)) (q (w 0x19fc1b9854b014e 0x12341c883d7077a 0xdfc43787ad1212 0x22a15ec8550682) (w 0x1b3a193c61d0036 0xef409983bb057a 0xdfc1a082ef064e 0xa6c6ee42bd90aa)))) (q (q (q (w 0x2c21a7c6c305d6 0x71c143804b04b2 0xf8a12cc53f15e2 0x103c32c861d0036) (w 0x64c04e825f04b2 0x182419a81870346 0x4e41a741878956 0xa34450829506c2)) (q (w 0x185443787ad030e 0x203415e802f0c1e 0x2154166883f05b2 0x1004130418781a2) (w 0x5c40af836100e2 0xcd20afc18710aa 0x57c146817180ca 0x87a0afc18710aa))) (q (q (w 0x61e35984e90a16 0x1d6a12cc4ab1339 0x96414281ed1976 0x61a12cc6970882) (w 0x12ac0b782590c6a 0x1854307815f0dea 0x21bc3d682bd005e 0x20fc34b82d9101a)) (q (w 0xbe42a80d1059a 0x57e25881cd0f51 0x183c38a8e2d152d 0x7b443983ed013e) (w 0x2214028824503e2 0x203443787ad02be 0x34dc0b784ab05b2 0x1b5c2838001115e))))))) (q (q (q (q (q (q (w 0x1a5c359802f05ea 0x215406882cd107e 0x1441ee81b282bf 0x203443788850422) (w 0x7340c741b38956 0x195420781b3075a 0x2a7c30485f10cb2 0x20340af88a709da)) (q (w 0x22bc18f832305b2 0x141c69b861d0002 0x1acc01782f50dae 0x344166883f0d2e) (w 0x57e01781e910aa 0x6ce2ae80bd0cb1 0x73642a8303005d 0x6ca108c17310e5))) (q (q (w 0xc8418f8323086a 0x141c69b861d02be 0x1acc01782f50dae 0xb3441f8697039a) (w 0x3b2017c85501a2 0x229c15984bb0456 0x22bc24c80e90152 0x1bd421080fd0ade)) (q (w 0x33ac34b886f0f5a 0x20fc40680390bae 0xb640178189059a 0x302054c85501a2) (w 0x203401c8ceb0b86 0x2a416c802f0312 0x215406882cd107e 0xb6440682bd005f)))) (q (q (q (w 0x215406882cd107e 0x44a017c02f03d2 0xbc3e980a986fe 0xe2c2ae40c190aa) (w 0xce418688a081a3 0xd82076c19f0666 0x1f4c16d82a30cea 0xa3414a8855005e)) (q (w 0x67c19740fd90aa 0x1f4c42a80fd05b6 0x4f406a40fd805e 0xa7c02f80f5087e) (w 0x1441f8001115e 0x215401787d305b6 0x1fcc302405f8182 0x183c10d81ed1ad6))) (q (q (w 0x9c54f82530c2a 0x2c1433b84ed093a 0xa8c41f88a7013e 0xbf4558887305fe) (w 0x1acc0d7886f0f5a 0x203407e82f50182 0xb6c14f81c500be 0x31442a802f0fa6)) (q (w 0x215401787d305b6 0xbe09a8560804f 0x209a02fc30307b5 0x79c0724027804e) (w 0xc4c0ea82c501be 0xa3c19740c1868e 0x35611d83610346 0x220a072c3bb02ad))))) (q (q (q (q (w 0x10840c78049017a 0x44e1dd855c81fb 0xb4c1a38a3d1211 0xfac0da41358612) (w 0x55e1bf818f08a2 0x57e1a083150825 0x156c09481b10215 0xe3c55980488217)) (q (w 0x1c420080bd15ca 0x212426084210ac2 0x184c04281b702c6 0xe3c0b24129804e) (w 0xa4572809d0216 0xddc1dd81e3084e 0x6dc1ff855b0ac2 0x2b2c0428d7302a6))) (q (q (w 0xa625e842f00aa 0x15401481b70769 0x1fec4468129109e 0xc641de4029810a) (w 0x196c14185788217 0x21242108129831e 0x2acc1b9808b010e 0x184c2e981cf109e)) (q (w 0x264446d4163836e 0x1a342d283870d72 0x2acc40a83730116 0x184c2e981cf1092) (w 0x5963e0816300aa 0xe442cf83730251 0xed40ca81a5013a 0x58c02a81650842)))) (q (q (q (w 0x174c0e78613036e 0xa63fd8029004e 0x37f204bc09701c9 0xe4408540e58d1a) (w 0x2e27d800a8217 0x1042094c18f01b9 0x58e1098085121e 0x5a20b2c90f053d)) (q (w 0x1c2a0b4c6950d2e 0x158c1a1823703ce 0x1604278827d0636 0x2e6453c8b65139e) (w 0x7140e988151236 0x17441a984a10926 0x184c10981690f1a 0x58c40a4169804e))) (q (q (w 0xa40b4884902c7 0x25a20b4c82d109e 0x17441928409040a 0x9c3c68849070e) (w 0x58c0c4c48b08ca 0x213c0148169023e 0x1e4c1f58ae4823f 0x58e1b9831b0116)) (q (w 0x47e08f8c5f0051 0x2e642c081d31135 0x184c5b2849314f2 0x5a61a985d1094a) (w 0xa4c51041af8f1a 0x5c2ab819500e2 0x6c425a85eb0842 0x2b941c78652802f)))))) (q (q (q (q (q (w 0x6ce0388401017a 0x6540d28405082d 0x10846f081b308d2 0x212400b88510bd6) (w 0x1f04416884f035e 0x5e0138029023e 0xd6c0e586b70e21 0x2e646fc860b0d96)) (q (w 0x12941618613120e 0x5e0db8016839b 0x11cc149837d02c5 0x58e28383bb03c6) (w 0xacc1be81e712d1 0x58c1de82f517f2 0x1a5c42483870812 0x58e42880e90932))) (q (q (w 0x24d404e81c3055d 0x69421d88e506d6 0x249c22e845b032a 0x16940b184bb076a) (w 0xa401388150d1a 0x15408f882d0f82 0x11a200bc1b7002e 0x186a0b1c1950776)) (q (w 0xe3c1c8808b00ce 0x58c1498417114a 0x6242f584210366 0x5c08f802910a2) (w 0x6bc4274067909e 0x12d40d9855682c7 0x58c42485eb0842 0xa401380670362)))) (q (q (q (w 0x752033c11f0f82 0xc4c1a082cf161e 0x19e0db8066823f 0x260420f83f10289) (w 0x11840e284bb06ee 0x18c2d083cb08ba 0x5c01488150d1a 0x9c309806700aa)) (q (w 0xa60d588ee802f 0x111a031c0850821 0x9dc17740678d1a 0x5161d183410606) (w 0x48a02fc34100bd 0x73c02a8589069a 0xc2419941238c26 0x58e1d181ad05aa))) (q (q (w 0xba0c4c34105d9 0xc2c21380290362 0xa60d683a3061a 0xa2017c4fb07fd) (w 0x32a2014c30d1142 0x51400b40f781ee 0x6961aa82aa802f 0xe8c1dc83450401)) (q (w 0x6be06380168357 0x13bc2b3879d0239 0x11246fc85890b06 0x2c1c35c41b38956) (w 0x7415141c380a2 0x180c12541d58d1a 0x1a1c17782f1062a 0x4aa0f4c341027a))))) (q (q (q (q (w 0xc5c125809d0bfe 0x37456082f1044a 0xd0402e8677027a 0x22c3c3829f1812) (w 0x243c03482b706e6 0x17142e888490426 0x184c27688690b86 0x243c5d78213121e)) (q (w 0x6bc0138213102a 0x5ec178412b802e 0x80c4c7809d0312 0x108c22787930f96) (w 0x11342e2834d06e6 0x199c42481cd0bd6 0x1e3434b8a9f02d2 0x13b42558613108a))) (q (q (w 0x17414f417b8682 0xb3c08f831312de 0x1f0440a817b105a 0xdcc0f4411f909e) (w 0x71402e89810876 0x1a343098183054e 0x9c0958815023e 0x24d202ec1af002e)) (q (w 0xf3208fc4bf0862 0x3dc04e412b92e6 0xc241a38919045a 0xa3419b40f785aa) (w 0x6261bf845882f7 0x1740138cad0fee 0x76a0d7c05d0152 0x57c19a83db02ee)))) (q (q (q (w 0x57e1bf83410606 0xccc19881770e91 0xd04181847707b6 0xd841218a1682ef) (w 0x24fc0d182ed0266 0xc0c1a0815f066a 0x7a6148815f86fe 0xd041a382d301a9)) (q (w 0x7a43fb40d58606 0x5c01383fd039e 0x68c185420180ba 0xcca101c3310672) (w 0xa3c486830b0326 0x732101c2d90406 0x1eec00e82e109da 0x171410187fd0f02))) (q (q (w 0x6bc02e801706fe 0x9c65680270402 0x3b61bf80ec802f 0x6be40380051071) (w 0x8320c9c19303b5 0xdcc02e83410606 0x13bc12c4017802e 0x19844d8834280bb)) (q (w 0x720e6ca990b06 0x13740aa401d85b2 0x4e445041db8466 0xec2100c33505de) (w 0x1eca0fac1f50326 0xe14258803d0292 0x11b2101c4370712 0x441184b30146)))))))) (q (q (q (q (q (q (q (w 0x67c3fb80051026 0x28e3598a9f1042 0xd3428682c908b5 0x13bc5c285891a62) (w 0x260454b84e509d2 0x208405181cf0ba6 0x184c40b8691153e 0x205400b86b3004e)) (q (w 0x171410188928147 0x204c0008823004e 0x187c2fb4225802e 0x7dc254868e8457) (w 0x1c8c65d80e1026e 0x16dc2d382bb0e22 0x16040e5824d0456 0x2a7c2b283fd060e))) (q (q (w 0x13bc27486910d66 0x9c3098017152e 0x11c07084a8846f 0x15a46988351008f) (w 0x9c2c1815d0b12 0x1c4211dc0170d22 0x1a440138d31008e 0x12a43974047802e)) (q (w 0x38665d80e103f2 0x62c02684150161 0x188407080a4809b 0x11c02685670bee) (w 0x74c1278255049a 0x80c40d823b0396 0x5bc4118225046e 0x205c3c288130002)))) (q (q (q (w 0x13a43598a9f1042 0x1ef43488a9709de 0x9c30980170146 0xbf416981f4808f) (w 0x28c3fb8047014b 0xe0c3ba4047902a 0x14d429987170366 0x2e1469884410a1a)) (q (w 0x11c0e785d31566 0x2a7c54b84e909de 0x9c30988170d22 0x28c3de80170d66) (w 0x1bd427280f0808f 0x8f40e7825c8147 0x54c17587f700e6 0x5c413b81170506))) (q (q (w 0x205403286f50146 0x9c3098a9709ca 0x9ca023c047002e 0x4dc57540a38552) (w 0x2c62db87110e46 0x7140e7801d053d 0x1acc65f802681c3 0x356c2c440f1802e)) (q (w 0xa9c42881c513f6 0x1e6c1a6880f0002 0x184c6be8a9709ca 0x5c023868d004e) (w 0x4de078884f018e 0x228c07a8c9f10e5 0x67c0d7846d0002 0x84c00b87cd1a1e))))) (q (q (q (q (w 0x3d616c8ab113fe 0x86c12e81ed0481 0xf040cb80730e6a 0x13bc0ae8b390286) (w 0x260454b84e509d2 0x5c35986130d22 0x201a039c027039e 0xa54542418b93da)) (q (w 0x1cc407818b0b72 0x1e8440382db033e 0x9c65787cd10c6 0x11c078813701ea) (w 0x1f3c21b807680e7 0x3843dd80010ba6 0x1a342c68c290f7e 0x184c00b80f500e6))) (q (q (w 0x11c09b80f1004e 0x4f4231893880e7 0x19d42b88a9709ca 0xa4416c8d0f0546) (w 0x3841fe8ab113fe 0x9c309801705b2 0x434023813701e2 0x1dd408e40f580e6)) (q (w 0x14340de85330706 0x171c69887430e7a 0x13bc5c285890b4e 0x218c4038a9709d2) (w 0x1acc3098691195e 0x9c25583fd002e 0x2a644d88258823b 0x62e30985d3170a)))) (q (q (q (w 0x62c0cbc01d05c1 0x13a4277816f19ce 0x4742c6880f152e 0x1cc08680f501c2) (w 0x11c30980f1026e 0x1ce00b8691004e 0x18e02382dd00c6 0x38601389cf1091)) (q (w 0x1a3425e891d0935 0x18c07080f1909e 0x184c039804705ba 0x22344c040e1804e) (w 0x386013861301c2 0xd4c2c481c502c9 0x184c02388490ba2 0xb7403180f1004e))) (q (q (w 0x18e03980470426 0x2145c28dd90ab1 0x2a5c27284eb09e2 0x1a44359861300e6) (w 0x1fec01385d3002e 0x130403180e1108a 0x2f6a078c0730842 0x47c1ef87930302)) (q (w 0x154217826b0ab2 0x63c21084c1010a 0x3d634681590f2a 0x213a08ec5d30ff5) (w 0x38402380f101ea 0x213a070c01700e6 0x3844248a9b0246 0x18c08e888d0ff6)))))) (q (q (q (q (q (w 0x9c30980730f82 0x1bd4148847c80c7 0x1cc02380e185b2 0xb6c03740f180c6) (w 0x3c4031806f8dea 0x1eea07ac073008e 0x9c07880f5195a 0x141c5c28d30823b)) (q (w 0x139427584f105e6 0x5c34886b304ce 0x3d43dd85d30f86 0x63c210802701e2) (w 0x47e0398063023a 0xbc27a83d51a25 0x85c25d83b501fa 0x18c37a856f023e))) (q (q (w 0xbe08e80f500e6 0x4e443983df0cdd 0x35cc230843904ee 0x1540cc814302aa) (w 0x2a6c10b868d00ca 0x174c00b802f0f8e 0x3c407a87bb039e 0x18c37a80270c26)) (q (w 0x20b2017c04700e6 0x8ac38886df19c2 0x72c0e984eb09e2 0x260454b824d038a) (w 0x1acc30980470aca 0x1fec3c688450d22 0x5c01380730726 0xf8c20b4063805e)))) (q (q (q (w 0x3c6210821d032a 0x1c402483d515c9 0x18c03980bd0802 0x79410281508093) (w 0x1f8c41680f5859e 0x157425a850710a2 0x11c07880490ac2 0x1cc1c987fb0842)) (q (w 0x18c0178017004e 0x141c10e85588093 0x8bc32b803707c6 0xf941d783b707e2) (w 0x2a5c41684e50846 0x110c2108691059e 0x50a01bc5eb002e 0x1f8c428839b005a))) (q (q (w 0x1dea016c443105a 0x1564283802d17c6 0x18c01b84210d22 0x1acc01783930ff6) (w 0x1cc0138613002e 0x15c415140f1808e 0x1fec0318037043a 0x5c359802f0726)) (q (w 0x11c03980270c26 0x9c3098a3501e2 0x8fc2fb4037802e 0x2042d3833b0ace) (w 0xe0417b86d10e86 0x13c421184710f1e 0x2a5c07485130a2a 0x1a44359882d005a))))) (q (q (q (q (w 0x1e3442284a5071a 0x1fec0318a350bd6 0x5c01386130726 0x214421680490aaa) (w 0xbc0398037096a 0xe4c3fd804701ea 0xbc00b802700e6 0x60c2cf402d80c6)) (q (w 0x1a34309805504c6 0xb442784bb008e 0x176201bc02700e6 0x116c33f89350e62) (w 0x15403382630866 0x213c25d80470d1a 0xdc0c78073005a 0x1e340b48848805b))) (q (q (w 0xde016802f004e 0x11bc66c81c70dd9 0xd5c2b484cd0ff6 0x13cc215843b11ca) (w 0x1dc2c4858314b2 0x214415381c502ba 0x1acc03980550b4a 0x2114023884f0d1a)) (q (w 0x5c34885d1152e 0xdc42480270c26 0xb6017802d041e 0x1bd417a827702a9) (w 0x2e1458f403780ca 0x202417c85d31566 0x141c08487e31416 0x13ac2b0855d096a)))) (q (q (q (w 0x129454b82c309ca 0x38403e880f0122 0x184c023803500ca 0x1bd401786b3004e) (w 0x1a440398421005a 0x1e040b44049802e 0x59c05840639002 0x7343cb8d3115d6)) (q (w 0x2ce44e58ce7170a 0x18c0e785d3010e 0x1acc0d384eb09e2 0x2a5c01a880f0d22) (w 0xb407080270c26 0x83c00b8073008e 0x13ca017c02f0092 0x57452c861d00f2))) (q (q (w 0x1d940dc85c30222 0xac67389810692 0x1a1433f82a7038a 0xe1c6b9846101a6) (w 0x1a342d281550286 0x2a5c272802f042e 0x11c01a806501c2 0x1bd435980270c26)) (q (w 0x5c3488073005a 0x12940fd40178092 0x12840758806804f 0x31c2015c38d090a) (w 0xb02016c29d1906 0xf8c094402f81e6 0x208a023c1e50416 0x8cc6894049999a))))))) (q (q (q (q (q (q (w 0x386c0ea406387d2 0x1c3ae8bcc80cf 0xb54259875f01f6 0x15f400b4005800a) (w 0xf41198890800f 0x1b14573403d802e 0x1a244ec8dbf0d0e 0x65c3fb4073802e)) (q (w 0x1e64ec801680ef 0x208c21b838900e5 0x110c000807700f2 0xfc01881c9021a) (w 0x1541ac407d802e 0x11ec03e80818dea 0x1b1449e407d99ee 0x4411801115ce))) (q (q (w 0xfc01881c90d12 0xe7c40e4011802e 0xa542288b05070e 0x3740498021011e) (w 0x22c1bf81b508fe 0xfc01881c906e6 0x440404087802e 0x5a008c813010e)) (q (w 0x84c00840818b76 0x18241118e308023 0xda4080819d007a 0x4b201ec0170d12) (w 0x10dc018803f0d12 0x2f9a069c0170712 0xdec46883990466 0x9140f388e1012a)))) (q (q (q (w 0xe2406985d700a2 0x7242558689086e 0x34e00b8031007e 0x91467781e711c1) (w 0x132444084310bae 0x1a2401881c901a6 0xf400b810d007e 0x84c40780870002)) (q (w 0xa9c0418686807b 0x20e00b86890682 0x220413b82f50f1d 0x5c37a8031070e) (w 0x24b409f8cde81a7 0x25433f82a708c2 0x175c12281e711c2 0x375401f803101a6))) (q (q (w 0x16941c3806502aa 0x5c206868900aa 0x34c1b9808281a7 0xf400b803f101e) (w 0x375a008c07d0022 0x1fec01ec0170d12 0x1f410980e480fb 0x460088815021a)) (q (w 0x1f61b3835d15cd 0x10c41f48dbf15cd 0x10dc1c4868904ea 0x5c00088230966) (w 0xe1c01887928107 0x21c433f836f15ce 0x112c217843304ea 0x5c25e868900aa))))) (q (q (q (q (w 0x21a041c8130106 0x1ef440a80830312 0x18c66540838022 0x10dc1c486870082) (w 0xfc34480010f9e 0x192a000c0170f7e 0x55400b8089027a 0x110c02a80651baa)) (q (w 0x5a000c001002e 0x44000806387ce 0xf0c04340018106 0x34e6498016810f) (w 0x60418001010d 0x322043ca5d018d 0x2c47083d510da 0x20740f081d9055e))) (q (q (w 0x12f452e803f0062 0x5c3448159081a 0x4400087c1010e 0xb4c11440018106) (w 0x2e00b81e5132e 0x119c4c682650609 0x7240f2868906d2 0x4600b8031007e)) (q (w 0x79c470826515cd 0x4440d85d7048a 0x1ef43fb81e50d12 0x5c018803f0392) (w 0x4600b86890016 0x20e00b86890f05 0x36430e80310125 0x1434359803f070e)))) (q (q (q (w 0x2ea043c0171046 0x7941548087033a 0x1a24002810d0016 0x8c0ba400b802e) (w 0x5c01f80310392 0x6b401782150f22 0x1416a800b097a 0x832002c0170d12)) (q (w 0xfc01881c900fa 0x440028309002e 0x1640a800103ca 0x5a005c689002d) (w 0xda400b40118bd2 0xbe1b280168047 0x5a043c68b002d 0x179c00b40bb83ba))) (q (q (w 0x3962b980168193 0x5a075c575002d 0x166c00b40f18b2e 0x3d62ca801681e7) (w 0x5a07dc593002d 0xdbc00b40fd86e2 0x4262c580168203 0x5a088c619002d)) (q (w 0x179400b411d86da 0x48e0ec8016823f 0x5a094c1e1002d 0x75c00b412d83be) (w 0x4fe2cc8016826f 0x24420a8c617002d 0x257400b4159800e 0x5965b4801682bb)))))) (q (q (q (q (q (w 0x5a0b3ca1b002d 0x2e4c00b41699856 0x6064c5801682eb 0x5a0c1cd3d002d) (w 0x27bc00b418992d6 0x6565e180168317 0x5a0cbc825002d 0x70400b405b80b6)) (q (w 0x67615080168333 0x5a0d3c2a5002d 0x385400b4107820e 0x6ce6658016835f) (w 0x5a0dcc89d002d 0xc400b41bd8b82 0x7060fe80168063 0x5a0e3c419002d))) (q (q (w 0x16cc00b41cb8bba 0xfe01f8016839b 0x5a0a6c14d002d 0x202c00b41cf877e) (w 0x496092801683a7 0x5a0eaccc7002d 0x260c00b41d7931a 0x1e003812083b3)) (q (w 0x5a090c455002d 0x207400b400f801e 0x77e1d0801683bb 0x5a0f0c453002d) (w 0xae400b41f58e66 0x7ee118801683f3 0x5a0fec923002d 0x106c00b40d781ae)))) (q (q (q (w 0x8166ea80168407 0x5a105c2fb002d 0x33c00b400d801a 0x7260e48016819f) (w 0x5a10ac2ad002d 0x163400240178336 0x4a409f419b8002 0x19a111c00b01fa)) (q (w 0x1540d9405980b2 0xc41118539002e 0x77200bc059007e 0xfc005812304ca) (w 0x5a02cc03103ca 0x7d200bc0591a76 0x66c00b40598876 0x138a000c001000a))) (q (q (w 0x1621c814103b6 0x206a00bc1eb0a75 0x4f449f4067894e 0x76e2eb8b5e8337) (w 0x20a0eec83d0f7d 0x83c0ed40fd81fa 0x7ae19e833f10b6 0xfc04a8b9b0125)) (q (w 0x32e06587f883eb 0x2d520fac3ab03e9 0x88e3628389007e 0x1edc111867508d5) (w 0x69c0ff83c48447 0xc0456041a78002 0x132c45f8195020a 0x7d2082c001007e))))) (q (q (q (q (w 0x4141c281a70146 0xe2434888130062 0x134c1e381490f6e 0x88c26b84d109aa) (w 0x41611184e50dba 0x3e468081af0139 0xe140e383f304fe 0xfc25c818f0bc6)) (q (w 0x3c468f824a81f3 0x2b0440f82f105fe 0xfc0a08031032a 0x1b141e983c70002) (w 0x4143db843d01f2 0x1824000810e81f3 0x28a07cc0f9020b 0x107410a83b3044e))) (q (q (w 0x176c573802f02ce 0xc401f8385038e 0xa640f982b48147 0x169c30280b10c9e) (w 0x142c00b84e68163 0x1fdc14880178162 0x206c31a804d0562 0x204c3c280310146)) (q (w 0x94c307825b0f7a 0x68454f8a5b0fe6 0x2954359882109da 0x69e07c86910002) (w 0x27c30e818d18d5 0xa4417a88731a6e 0x1fcc0cf810d08da 0x28204fc6910d66)))) (q (q (q (w 0x1fdc2eb821b03da 0x1cac38b8383013e 0x1c4c69884411036 0x95c19580310146) (w 0x2a7c129860f0c2a 0x205c3c2849d09da 0x1a4400088211026 0x3e4359810d08ca)) (q (w 0x1cac04f40a1834e 0x1a4454f832b0e26 0x13b424e86b3021a 0x1edc08280a0813f) (w 0xdd41f781188143 0x4a449681cb1b12 0x6f40c480fb0176 0x21c000803f0062))) (q (q (w 0x2ec0a640a38142 0x10f46dd40f9810e 0x2a7c0888151108e 0x21c000803f0d66) (w 0x28c30483890142 0x12c02280b08147 0x61c12c80390432 0x94c30786351076)) (q (w 0x7745ca81a104ae 0x1acc3f98d331a8e 0x182407c80cb0d22 0x201424e84ed152e) (w 0x21c0518c290002 0x3e406340398142 0x213c3598a9f0c12 0xe4022c8150002))))))))) (q (q (q (q (q (q (q (q (w 0x27409d81528073 0xe423d404b80f6 0x65c14a81b48073 0x63c045837f02ae) (w 0x13b42ce8a9e813b 0x3d41a68609093a 0xe440a40a1827e 0x213c01f80a08147)) (q (w 0xe418d80bb0002 0x31a051c0a3010e 0x140a01cc0a30072 0xd3407d40a383a6) (w 0x45c37a80fe8163 0x19418d86b3018a 0x27440a8039167e 0x5cc41140cb902a))) (q (q (w 0x45c17a8873004e 0x1ef400088210636 0x56c01c80651026 0x942013c8150072) (w 0xdcc01f808b036e 0x6dc0ef847e81f3 0x3e433a803f0116 0xc6c065802701f3)) (q (w 0xb8c06240278072 0x2b9a065c0270072 0x1084168800f0802 0x32c0c786f500fe) (w 0x652082c8150072 0x1ffc13b80bd1582 0x5cc09788730ab6 0x194000803f096e)))) (q (q (q (w 0x45e37a80310d66 0xfc049805701cd 0x1d9407a40578062 0x5c449f8ac10c82) (w 0x187469b82f504ee 0x1bd408b838700ae 0xe4065803f0062 0x20540828027167e)) (q (w 0xc404e80f8804f 0x9e01388150072 0x10840cb800f0199 0x22c01881b701f2) (w 0x2ec0c54057807e 0x85a049c0270117 0x276000884f0dea 0x9dc0b8829b05d5))) (q (q (w 0x1bd421080ff001e 0x4f40a9400f818a 0x6544968d890802 0x32e000803f01f6) (w 0x4e40b983df05e5 0x55403d80b90282 0x32c05e81110286 0x1acc3488087001e)) (q (w 0x62c094812300ca 0x62c01340b98062 0x3360438dfc8197 0x139405e80b11485) (w 0x21c3cf885102fe 0x100402080128163 0x5fc0a48389087e 0x1e7c043803f0162))))) (q (q (q (q (w 0x33404280138062 0x2e406581230252 0x24c0138039013a 0x156a013c03900ae) (w 0x208201cc1e300e2 0x378c39440418002 0x1e4408e80fb0cea 0x1874369850718e2)) (q (w 0x37442f181c70c6e 0x18240c7803f1046 0xfc3598a9f05ae 0x1040c7869103ca) (w 0x206a049c027102a 0x2a7c3de87f70c6a 0x9c03a80410d66 0x2b9a020c8150126))) (q (q (w 0x474394813d1332 0x3c433a8ac1005e 0x2d417e818f039a 0x1a44359818f001e) (w 0x29dc0888ae6801f 0x9c05a82fd001e 0x9a4356400f8082 0xdec30e80ad0daa)) (q (w 0x79c01f809501ba 0x37c08d80311632 0x14412281e70596 0x1fdc40d86b30bae) (w 0x1a440f287850f7a 0x1d4410849705fa 0x2c6435640758002 0x1a446c281c30156)))) (q (q (q (w 0x9c00780748127 0x832007c8150082 0x3c18481e50682 0x122007c815004e) (w 0x79401f803105ae 0x9c35980011042 0x3c0138407001e 0xb5411685b88083)) (q (w 0x3c0cf80410612 0x112007c815004e 0x106013800f02ca 0x18f40258363029d) (w 0x6245d48015017a 0x4c09182090b0a 0x10840238167043a 0x442781e5007e))) (q (q (w 0x21c0fc818f02ca 0x4fc0e280928027 0x34dc1a682f504d2 0x3741bd861d03b6) (w 0xc412281e7012a 0x1a4404381e5007e 0x4c42485d70d66 0x1294020819d0ff6)) (q (w 0x59442787c10f1a 0x102c00780270002 0x6013800f010e 0x3c0ce8165018d) (w 0x60008057004e 0x14e2007c2fd0401 0x4e0908461025a 0x1eda00ac0d71185)))))) (q (q (q (q (q (w 0x2c009402781ae 0x7a2009c1e10046 0x2a5c06a4031804e 0x8cc57381810c12) (w 0xc400984e507d2 0x1a040728da48027 0x143c13686f68063 0x3a41408cd50752)) (q (w 0x1fdc41181f10036 0x440987850f7a 0x4c01380d7007f 0x6e40924013802a) (w 0x9e34284390a72 0x143454b8615043d 0x10600086930d66 0x1041a3807d02b9))) (q (q (w 0xfa41198ae70bde 0x208c013846109ca 0xe3440b878501ae 0x5600a80230016) (w 0x44d48179037d 0x59c57340278682 0x2c17e80b50eee 0x4e009801501d6)) (q (w 0xa0c09286dd02bd 0x173440781f10436 0x19f401840158002 0x13941f48233002a) (w 0x714094853908c2 0x8c0058077054e 0x562c68079040a 0x4a018c00b00b1)))) (q (q (q (w 0x19d40b34013802a 0x4c41040158d02 0x207c41b82ee8083 0x21c1e986c50282) (w 0xcb40bf877e808b 0x21c15382a30252 0x85442340478122 0x48c0b483230eee)) (q (w 0xe943bf40498122 0x140c1fb8129065a 0x21c02382a70546 0x1140248091008a) (w 0x4e00980410122 0xa3c44c898f05e1 0x44075894b06c2 0x1060a086c507a6))) (q (q (w 0x8d408a898f06bd 0x14c1e7890d00c2 0x5241e980110082 0xf3a020c0010282) (w 0x5240208137025a 0x45444c83608083 0x4457386c3198a 0xfe40a140458002)) (q (w 0xd82023c02f01e2 0x1143618289051e 0x116020821515ce 0xb9419186b301fd) (w 0x2b9c63f82490eee 0x50c33a804700f6 0x244a580a10326 0x44349804501d6))))) (q (q (q (q (w 0x110c05180010082 0x81a004c0410022 0xd841788045942e 0x11e3618cc51b8a) (w 0x19d43588aa7039d 0x11c573881f0d02 0x1040088791027a 0x26004812d026e)) (q (w 0x1e143de80a70fed 0x460008813102e 0x3c2004c0130012 0x29dc09e8791023a) (w 0x85457389f50eee 0xd82023c0b505fa 0x331453b8729008a 0x11617e87770d86))) (q (q (w 0x6ec50b826f0cad 0x44420e80150e52 0x5640238045060a 0x2600480a5016a) (w 0x742e68033014d 0x203c0c581c50546 0x13b424e8a5b010e 0x94c54b40338002)) (q (w 0x71410d828302be 0x42e684ed0316 0xcc3df87bb03e2 0x21c596800100f2) (w 0x11e19482008067 0x57c1bf83030682 0x4c01980088093 0x11b4148812a8013)))) (q (q (q (w 0x408f82df00d2 0x75c2188ae68027 0x8c25f81fd0392 0x8e08f88210016) (w 0xf8419781851141 0x67c66682fd016a 0x1fda019c2d501da 0x2a5a009c19f0026)) (q (w 0x12e00085cd0f4e 0x12c024c04901d9 0x13b40098cf703e2 0xdfc0bd40138002) (w 0x58418482d501ee 0x4c4db87851046 0x8c24e819f021a 0x2600480630012))) (q (q (w 0x544088804115cd 0x191c00487f7024e 0x2b9a009c0090fee 0x2d4022800f002a) (w 0x33c37a88210022 0x4c109806502b2 0xbc1fd400f8012 0x1b0c00a8b108023)) (q (w 0x1acc07f82010d8a 0x1a4c03280c5028a 0x408f86f501c2 0x54c0dc807a8027) (w 0xa542ae817d0a3e 0x194c32d80bd1142 0x203c00d861d032e 0x19421086f5023e))))))) (q (q (q (q (q (q (w 0x3c01a80130002 0x2f4517400f8012 0x108437a811f0696 0x4e35984c100fe) (w 0x108408f8097122d 0xe41d184c100fe 0x4c03284c10746 0x6aa004c009001e)) (q (w 0x1182007c13505a6 0x1ddc1e840138062 0x5540808ae7027a 0x2404180fd000a) (w 0x1cc0cd892c8047 0x75c072820b0eee 0x8c1f4823315ce 0x1c0058323065a))) (q (q (w 0x4ac05988728047 0x414883b10286 0x18a40a58238805f 0x6cc01781a300da) (w 0x4148800901fa 0x285c09e82f0805f 0x195c01ac137125a 0x182410581d70d86)) (q (w 0x8cc54b80bf15ce 0x8c01784e507d2 0xa443db84370016 0x8e0008009000e) (w 0x34dc07281511695 0x55417a8ae705d2 0x6cc34c8201000a 0x9ec32d40058002)))) (q (q (q (w 0x68c0c984290c52 0x20c0d98101000a 0xd406140058012 0x182410581d70d86) (w 0xfa41198a9715ce 0x14003800b09ca 0xa4400380090046 0xe7457c8024800b)) (q (w 0x10c12f87f30bde 0x13941f48ae7069a 0x10c422f8131122a 0x2c34c819f04ea) (w 0x206c2e58785102e 0xb7c08684370012 0x1edc00280010966 0x208400480670d66))) (q (q (w 0x1ef40f88244800b 0x15243fb88131036 0x14003c0010012 0x96272804a8047) (w 0x1edc005827503e2 0x441087f71026 0x642002c023000a 0x208c016879100b6)) (q (w 0x2401d881b0132 0xb4c14881c10d32 0x8e00280010192 0x362016c635152d) (w 0x76c1ce85a90a66 0x20a017c00100a2 0xb4272802f069a 0x1fdc2a486b3048a))))) (q (q (q (q (w 0x2440d87bd01de 0x208a011c0230002 0x308c000881b0132 0x400482d50076) (w 0x1641080050046 0x183c12d804d002d 0x32414881a104a6 0x5bc1588609000e)) (q (w 0x1ef408786b309da 0x205c3c288131036 0x1424e84430012 0x1fda003c0010d32) (w 0x13b454b8635014a 0x14004881b0f7a 0x32404f4007800e 0x1fdc0f8804a802f))) (q (q (w 0x18240198cf7002e 0x205c3c284ed152e 0x1600380050002 0xb8c01f835502ed) (w 0x28ac002837f03d2 0x11c0bb40078012 0xd1c184834102be 0x124002800706fe)) (q (w 0x8440b84005800a 0x208c3fb82910dea 0x1b440574007800a 0xdf43758bf906f2) (w 0x1a4c40d87bd1026 0x4004846511e6 0x1c3fb80050c8e 0x1c7417a80e2802f)))) (q (q (q (w 0x1fdc00f82910d66 0x1400380170002 0x5e0f587c2800f 0xb427286f506b1) (w 0x1c40d87bd000a 0x942ad401f8012 0x6b434984b7025e 0x204c0f886f50d66)) (q (w 0x19b470840238002 0x7c4011882314d6 0x4004881b1026 0x882011c6f50136) (w 0x7c43278287009e 0x1401140258002 0x17a003c01f000e 0x7e1d181b106aa))) (q (q (w 0xde45e882f5058d 0x208c1be80e917f2 0x1f40078813003e 0x172c06482910406) (w 0x206c3fb80ef0f7a 0x1c1d186930012 0x342007c001000a 0x109c006865b0006)) (q (w 0xa441d180090616 0xd1c18480268007 0x107c0888658801b 0x208c1cb828300fa) (w 0x7c464283271b26 0x440d87bd1026 0x14003800f0746 0x694006401f8012)))))) (q (q (q (q (q (w 0x3c10983a30682 0x1c00f8309000a 0xa440018146801b 0xe0d682130192) (w 0xbd4335870f0779 0x6a413c82b51c22 0x172c349837d092a 0xa41de400f8002)) (q (w 0x3c41181b1096e 0xc3fb81f1064e 0x204c004881b0746 0x1400680070002) (w 0x14003800d02c6 0x172002c0790007 0x187c0b7804b09d2 0x1e5c42d85490036))) (q (q (w 0x24002880103e2 0x21c004806b0002 0x1e00488330006 0xc00e80d30005) (w 0x340318002801b 0x1bfc06d8088801f 0x13bc2d382450ef2 0x188c30f84e909da)) (q (w 0x2400d80170096 0x7c400385cf0d66 0x40078003101e 0x2002003c00300c6) (w 0x2fe2002c009000a 0x1694404837d006e 0x384015808700aa 0x3e00080050006)))) (q (q (q (w 0x5c413b834f0401 0x1bac404817310e6 0x1bd43dd800f100e 0x1940018cf701c2) (w 0x18c0008005000e 0x24b423040058006 0x5fc1028031054e 0x1f1a007c08700aa)) (q (w 0x760008797014e 0xea465386db02d5 0x741228779004a 0x24427581a10b4e) (w 0x1acc00186f50096 0x7c400480170b9a 0x3c000801b0c3e 0x1c0018065101e))) (q (q (w 0x1bc0014009800a 0x1c00282130012 0x7dc0b686f6800b 0x30045fc8473015a) (w 0x340a2400781d2 0x4cc1774009800a 0x141bf83030682 0x4004801b0c3a)) (q (w 0x2667b8005028a 0x2400280a90005 0x2054001c00302ca 0x1404580c6800b) (w 0x22c00240098006 0x11141a68012801b 0xb4272808110a2 0x172c00687fb00a2))))) (q (q (q (q (w 0x33c00280871092 0xc00087c10012 0x540cc82f0801f 0x33cc058401382ce) (w 0xbbc12382bf043a 0x2b9407286c305e2 0x21c0a4813d0026 0x60c0948003023e)) (q (w 0x21c0c582a3040a 0x1f0400480a7105a 0x213c00687fb0f1a 0x4002800f108a) (w 0x24fc04940138006 0x4f40bf821d061e 0x60c0e280030f1a 0x1e34053882d0316))) (q (q (w 0x129401684e5108a 0x4c424824503de 0x1f0435980050b9a 0x343fd8009109e) (w 0x260008003001e 0x3e00482e70181 0xc063803d0009 0x1a4c3c680068027)) (q (w 0xc000837d0b96 0x2c0ba8460800f 0xa4c10e8112802b 0xe54207865d0516) (w 0x172c0db8015069a 0xec138885106fa 0x402a80cf1092 0x42423040158006)))) (q (q (q (w 0x2b941b384390d0e 0x32400a811102a2 0x1f04067820f0016 0xc02a8009068e) (w 0xc2e5800e802b 0x18ec010400f8002 0x2134083850701e6 0x10ac341843b03b2)) (q (w 0x3c230845b0d0a 0x543fd81db069a 0xd1c1be800b00aa 0x9c44288007105a) (w 0x33c10788490076 0x243e08013036e 0x282003c0030002 0x1404380bb12da))) (q (q (w 0x213c00180c70192 0x53a005c003000e 0x1004008400f83c6 0xa5c05b800f15ca) (w 0x7ec329838f0722 0xc210811f036e 0x15741c8821c801f 0x2b941b381e30902)) (q (w 0x3c05e811102a2 0xc00481b70842 0xe3c1ae8480801f 0xc03881d08023) (w 0x40c46a8ae48027 0x15742348427083e 0x42c10e80110026 0x3c424803b0622)))))))) (q (q (q (w 0x1fec053882d068e 0x1f043c68845001a 0x2c0db8007109e 0x1e00080030012) (w 0x60a004c0030ff5 0x6c000400b8006 0x3e00180c68003 0xc72008c085000d)) (q (w 0x102c00340038006 0x196400181b6800f 0x23421380b705de 0x187403d86c3011e) (w 0x6405e80130802 0x203c09e817f0002 0x21c0ea80070016 0x240078011000a))) (w 0x1a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h22 h28 h30 h56 h58 h60 h62 h64 h74 h89 h93 h120 h126 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u62 (R u30 (R u22 Z1515 22) 30) 62)
  have u26 := (R u62 (R u30 (R u22 Z1518 22) 30) 62)
  have u14 := (R u62 (R u30 (R u22 Z1520 22) 30) 62)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480544 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3987,(R u1 Z6 1),(R u1 Z6 1)⟩,Z948,(R u37 (R u7 Z1971 7) 37),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z306 7),Z4106,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1177,Z2221,(R u121 Z2939 121)⟩,⟨Z535,(R u93 Z1582 93),Z2373,Z3324⟩,⟨(R u71 Z749 71),Z1788,(R (R Z2562 u58 58) u178 178),Z3899⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4025 u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z995 u28 28) u148 148),(R u120 Z2054 120),Z2821⟩,⟨⟨(R u7 Z336 7),Z4131,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1336 u89 89) u94 94),(R u60 Z2237 60),(R u57 Z3014 57)⟩,⟨Z579,Z1638,Z2414,Z3430⟩,⟨Z797,Z1846,Z2600,Z3921⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4045,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1049 u5 5) u29 29),(R u121 Z2109 121),(R u120 Z2889 120)⟩,⟨(R u71 Z368 71),Z1384,Z2267,(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u93 Z635 93),(R u37 (R u1 Z1677 1) 37),(R (R Z2461 u64 64) u176 176),Z3641⟩,⟨(R u65 Z856 65),(R u37 (R Z1888 u5 5) 37),Z2646,(R Z3945 u32 32)⟩⟩,⟨⟨⟨Z183,Z4083,Z183,Z183⟩,(R u7 Z1135 7),(R Z2168 u74 74),(R u57 Z2920 57)⟩,⟨Z496,(R Z1442 u124 124),(R u101 Z2322 101),Z3257⟩,⟨(R u7 Z713 7),Z1737,Z2487,Z3754⟩,⟨Z910,(R u37 Z1911 37),(R u120 Z2680 120),(R Z3966 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3991,(R u65 Z22 65),(R u65 Z22 65)⟩,Z958,(R u101 (R u71 Z1997 71) 101),Z2753⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4113,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1213,Z2225,(R u121 Z2980 121)⟩,⟨Z544,Z1586,Z2383,Z3352⟩,⟨Z765,Z1814,(R (R Z2567 u58 58) u178 178),Z3905⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4029 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1000,Z2059,(R u120 Z2833 120)⟩,⟨⟨(R u7 Z341 7),Z4135,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1341,Z2241,(R u121 Z3038 121)⟩,⟨(R Z594 u74 74),Z1649,Z2429,Z3472⟩,⟨Z801,Z1856,Z2613,Z3925⟩⟩,⟨⟨⟨Z157,(R Z4067 u32 32),Z157,Z157⟩,(R u93 Z1067 93),Z2126,(R u120 Z2895 120)⟩,⟨(R u1 Z389 1),(R Z1391 u89 89),(R Z2274 u124 124),(R u62 (R u30 Z3178 30) 62)⟩,⟨(R u93 Z644 93),(R u101 (R u65 Z1703 65) 101),Z2467,Z3661⟩,⟨Z868,(R u101 Z1892 101),Z2651,Z3949⟩⟩,⟨⟨⟨Z187,Z4088,Z187,Z187⟩,(R u7 Z1146 7),Z2185,(R u57 Z2925 57)⟩,⟨Z503,(R u93 Z1487 93),(R u62 Z2332 62),Z3261⟩,⟨(R u7 Z722 7),Z1752,(R u57 Z2497 57),Z3820⟩,⟨Z919,(R u101 Z1933 101),Z2689,(R Z3970 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3998,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,Z2022,(R u62 Z2770 62)⟩,⟨⟨(R u71 Z322 71),Z4117,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u120 Z1226 120),(R u60 Z2229 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z548,(R u93 Z1591 93),Z2392,Z3386⟩,⟨Z785,Z1822,Z2586,Z3912⟩⟩,⟨⟨⟨Z88,Z4037,Z88,Z88⟩,Z1017,(R u57 Z2074 57),(R u120 Z2839 120)⟩,⟨⟨(R Z360 u136 136),Z4142,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1358,Z2251,Z3105⟩,⟨(R Z598 u74 74),(R Z1654 u94 94),Z2435,Z3505⟩,⟨Z806,Z1866,(R Z2619 u179 179),Z3929⟩⟩,⟨⟨⟨Z161,(R Z4071 u32 32),Z161,Z161⟩,(R u30 (R u22 Z1090 22) 30),(R (R Z2141 u58 58) u170 170),(R u120 Z2904 120)⟩,⟨(R u65 Z424 65),Z1423,(R u101 Z2304 101),Z3231⟩,⟨(R (R Z699 u74 74) u94 94),Z1724,Z2472,Z3668⟩,⟨Z880,(R u101 Z1899 101),(R u60 Z2661 60),Z3953⟩⟩,⟨⟨⟨Z191,Z4092,Z191,Z191⟩,(R u71 Z1161 71),(R Z2194 u171 171),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z519,(R (R u93 (R Z1498 u89 89) 93) u94 94),(R u62 Z2346 62),(R u120 Z3299 120)⟩,⟨(R u71 Z733 71),Z1758,(R u121 Z2516 121),Z3825⟩,⟨Z926,(R u101 Z1937 101),(R u37 Z2703 37),(R Z3974 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4021 u26 26),Z35,Z35⟩,(R (R Z991 u28 28) u148 148),(R Z2035 u56 56),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z331 71),Z4121,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1250 57),(R u60 Z2233 60),(R u57 Z3010 57)⟩,⟨(R (R Z570 u28 28) u140 140),Z1597,Z2408,Z3417⟩,⟨Z791,(R Z1842 u164 164),Z2591,Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4041,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1021,(R u121 Z2096 121),Z2858⟩,⟨⟨(R u71 Z364 71),Z4152,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1365 u28 28) u155 155),Z2258,(R u57 Z3116 57)⟩,⟨(R u93 Z628 93),(R Z1658 u94 94),Z2450,Z3610⟩,⟨(R u65 Z840 65),Z1870,Z2642,(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z178,(R Z4078 u32 32),Z178,Z178⟩,(R u22 Z1095 22),Z2164,(R u120 Z2909 120)⟩,⟨Z455,Z1431,(R u101 Z2313 101),(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R Z703 u74 74) u94 94),Z1729,Z2483,Z3696⟩,⟨Z899,(R u37 Z1906 37),(R u120 Z2674 120),(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z291,Z4102,Z291,Z291⟩,(R u71 Z1169 71),Z2217,(R u121 Z2933 121)⟩,⟨Z526,Z1572,Z2362,Z3319⟩,⟨(R u71 Z742 71),Z1763,(R u121 Z2529 121),Z3895⟩,⟨Z940,(R u101 Z1941 101),(R u101 Z2729 101),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3988,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z950,(R u37 (R u7 Z1973 7) 37),(R u101 Z2745 101)⟩,⟨⟨(R u7 Z314 7),Z4107,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1182,Z2222,(R u121 Z2940 121)⟩,⟨Z538,(R u93 Z1583 93),(R Z2376 u126 126),Z3327⟩,⟨(R u71 Z751 71),Z1791,(R (R Z2563 u58 58) u178 178),Z3900⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4026 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z996 u28 28) u148 148),Z2055,Z2824⟩,⟨⟨(R u7 Z338 7),Z4132,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R Z1337 u74 74) u89 89) u94 94),Z2238,(R u57 Z3015 57)⟩,⟨Z582,Z1639,Z2415,Z3446⟩,⟨Z798,Z1847,Z2604,Z3922⟩⟩,⟨⟨⟨Z141,Z4049,Z141,Z141⟩,(R u93 Z1060 93),Z2117,(R u120 Z2890 120)⟩,⟨(R u71 Z370 71),(R Z1388 u89 89),(R Z2270 u124 124),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u93 Z637 93),(R u37 (R u1 Z1678 1) 37),Z2462,Z3644⟩,⟨(R Z859 u89 89),(R u101 Z1889 101),Z2647,Z3946⟩⟩,⟨⟨⟨Z184,Z4085,Z184,Z184⟩,(R u7 Z1137 7),(R Z2169 u74 74),(R u57 Z2922 57)⟩,⟨Z497,(R Z1444 u124 124),Z2325,Z3258⟩,⟨(R u7 Z714 7),Z1749,Z2488,Z3756⟩,⟨(R Z911 u86 86),(R u37 Z1913 37),Z2683,(R Z3967 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3992,(R u65 Z23 65),(R u65 Z23 65)⟩,Z961,(R u101 (R u71 Z1999 71) 101),(R u62 Z2758 62)⟩,⟨⟨(R u71 Z319 71),Z4114,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u120 Z1215 120),(R u60 Z2226 60),(R u121 Z2981 121)⟩,⟨Z545,Z1588,Z2385,Z3382⟩,⟨Z776,Z1817,Z2573,Z3906⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4033 u26 26),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1002,Z2064,(R u120 Z2834 120)⟩,⟨⟨(R u7 Z342 7),Z4139,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1352,(R u60 Z2242 60),(R u121 Z3039 121)⟩,⟨(R Z595 u74 74),Z1650,Z2430,Z3475⟩,⟨Z802,Z1858,(R Z2615 u179 179),Z3926⟩⟩,⟨⟨⟨Z158,(R Z4068 u32 32),Z158,Z158⟩,(R (R Z1072 u69 69) u86 86),Z2135,(R u120 Z2896 120)⟩,⟨(R u1 Z395 1),(R Z1393 u89 89),(R Z2275 u124 124),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1704 65) 101),Z2468,Z3663⟩,⟨(R u22 Z871 22),(R u101 Z1895 101),(R u60 Z2655 60),Z3950⟩⟩,⟨⟨⟨Z188,Z4089,Z188,Z188⟩,(R u7 Z1148 7),Z2188,(R u57 Z2926 57)⟩,⟨Z509,(R (R u93 (R Z1494 u89 89) 93) u94 94),(R u62 Z2335 62),Z3262⟩,⟨(R u7 Z723 7),Z1753,(R u57 Z2499 57),Z3821⟩,⟨Z921,(R u101 Z1934 101),(R u120 Z2692 120),(R Z3971 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4017 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,Z2026,(R u62 (R u22 Z2771 22) 62)⟩,⟨⟨(R u71 Z327 71),Z4118,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u120 Z1227 120),Z2230,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z551,(R u93 Z1592 93),Z2394,Z3388⟩,⟨Z787,Z1825,Z2588,Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4038,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1018,(R u57 Z2076 57),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z361 71),Z4146,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1362 u28 28) u155 155),Z2253,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z599,(R Z1655 u94 94),Z2437,Z3506⟩,⟨(R u1 Z814 1),Z1867,Z2629,Z3930⟩⟩,⟨⟨⟨Z162,(R Z4072 u32 32),Z162,Z162⟩,(R u30 (R u22 Z1091 22) 30),(R (R Z2143 u58 58) u170 170),(R u120 Z2906 120)⟩,⟨(R u65 Z431 65),Z1425,(R u101 Z2307 101),(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z700 u74 74),Z1726,Z2475,Z3670⟩,⟨(R u22 Z883 22),(R u101 Z1901 101),(R u60 Z2662 60),Z3954⟩⟩,⟨⟨⟨Z247,Z4093,Z247,Z247⟩,(R u71 Z1163 71),(R Z2195 u171 171),(R u121 Z2930 121)⟩,⟨Z522,(R u93 (R Z1499 u89 89) 93),(R Z2351 u14 14),Z3300⟩,⟨(R u71 Z736 71),Z1759,(R u121 Z2519 121),Z3854⟩,⟨Z928,(R u101 Z1938 101),(R u37 Z2712 37),(R Z3975 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4022 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z992 u28 28) u148 148),Z2048,(R (R Z2804 u86 86) u126 126)⟩,⟨⟨(R u71 Z332 71),Z4122,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1251 57),Z2234,(R u57 Z3011 57)⟩,⟨(R (R Z571 u28 28) u140 140),Z1598,Z2409,Z3424⟩,⟨Z794,(R Z1843 u164 164),Z2592,Z3918⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4042,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1022,(R u121 Z2100 121),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z365 71),Z4153,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1366 u28 28) u155 155),Z2260,(R u57 Z3117 57)⟩,⟨Z629,Z1659,(R (R Z2456 u64 64) u176 176),Z3613⟩,⟨(R u65 Z843 65),(R u37 Z1873 37),Z2643,Z3940⟩⟩,⟨⟨⟨Z179,Z4079,Z179,Z179⟩,(R u30 (R u22 Z1096 22) 30),(R Z2165 u74 74),(R u120 Z2910 120)⟩,⟨(R (R Z461 u14 14) u26 26),Z1432,(R u101 Z2316 101),(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R Z704 u74 74) u94 94),Z1732,Z2484,Z3746⟩,⟨Z904,(R u37 Z1907 37),Z2676,(R (R Z3962 u14 14) u26 26)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z4103,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R u71 Z1171 71),Z2218,(R u121 Z2935 121)⟩,⟨Z529,(R (R Z1577 u29 29) u32 32),Z2366,Z3321⟩,⟨(R u71 Z745 71),Z1765,(R u121 Z2532 121),Z3896⟩,⟨Z944,Z1957,(R u101 Z2732 101),(R Z3984 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3989,(R u65 Z19 65),(R u65 Z19 65)⟩,Z952,(R u37 (R u7 Z1974 7) 37),(R u101 Z2746 101)⟩,⟨⟨(R u7 Z315 7),Z4108,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u22 Z1183 22),Z2223,(R u121 Z2942 121)⟩,⟨Z540,Z1584,(R Z2380 u126 126),Z3328⟩,⟨Z754,Z1799,(R (R Z2565 u58 58) u178 178),(R Z3903 u26 26)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4027 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,Z997,(R u120 Z2056 120),(R Z2829 u56 56)⟩,⟨⟨(R u7 Z339 7),Z4133,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1338 u74 74) u89 89),(R u60 Z2239 60),(R u121 Z3036 121)⟩,⟨Z591,Z1641,Z2418,Z3469⟩,⟨Z799,Z1848,Z2606,Z3923⟩⟩,⟨⟨⟨Z155,(R Z4065 u32 32),Z155,Z155⟩,Z1062,Z2122,(R u120 Z2891 120)⟩,⟨Z386,(R Z1389 u89 89),(R Z2272 u124 124),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z638,(R u101 (R u65 Z1692 65) 101),Z2463,Z3645⟩,⟨Z864,(R u101 Z1890 101),(R u60 Z2649 60),Z3947⟩⟩,⟨⟨⟨Z185,Z4086,Z185,Z185⟩,(R u7 Z1139 7),Z2170,(R u57 Z2923 57)⟩,⟨Z499,(R Z1445 u124 124),Z2329,Z3259⟩,⟨(R u7 Z716 7),Z1750,(R u57 Z2490 57),Z3757⟩,⟨(R Z913 u86 86),(R Z1931 u166 166),(R u120 Z2685 120),(R Z3968 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3993,(R u65 Z25 65),(R u65 Z25 65)⟩,Z964,(R u101 (R u71 Z2000 71) 101),(R u22 Z2760 22)⟩,⟨⟨(R u71 Z320 71),Z4115,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u120 Z1217 120),Z2227,(R u121 Z2982 121)⟩,⟨Z546,Z1589,Z2388,Z3384⟩,⟨(R (R Z779 u14 14) u32 32),Z1818,Z2580,(R Z3909 u32 32)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4035 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1008,(R u57 Z2067 57),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z343 7),Z4140,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1353,(R u60 Z2243 60),(R u121 Z3040 121)⟩,⟨(R Z596 u74 74),Z1651,Z2432,Z3500⟩,⟨Z803,Z1861,(R Z2616 u179 179),Z3927⟩⟩,⟨⟨⟨Z159,(R Z4069 u32 32),Z159,Z159⟩,(R u30 (R u22 Z1081 22) 30),(R (R Z2138 u58 58) u170 170),(R u120 Z2898 120)⟩,⟨(R u1 Z396 1),Z1421,(R u37 Z2278 37),Z3211⟩,⟨Z680,Z1712,Z2470,Z3665⟩,⟨(R u22 Z876 22),(R u101 Z1896 101),(R u60 Z2656 60),Z3951⟩⟩,⟨⟨⟨Z189,Z4090,Z189,Z189⟩,(R u7 Z1149 7),(R Z2191 u171 171),(R u57 Z2927 57)⟩,⟨Z512,(R (R u93 (R Z1495 u89 89) 93) u94 94),(R u62 Z2341 62),Z3263⟩,⟨(R u7 Z725 7),Z1754,(R u57 Z2503 57),Z3823⟩,⟨Z922,(R u101 Z1935 101),(R Z2697 u124 124),(R Z3972 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4019 u26 26) u32 32),(R u65 Z33 65),(R u65 Z33 65)⟩,Z976,Z2029,(R u62 (R u22 Z2773 22) 62)⟩,⟨⟨(R u71 Z328 71),Z4119,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u120 Z1228 120),(R u60 Z2231 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z557,(R u93 Z1594 93),Z2401,Z3390⟩,⟨Z788,(R Z1839 u164 164),Z2589,Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4039,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1019,(R u57 Z2080 57),Z2843⟩,⟨⟨(R u71 Z362 71),Z4147,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1363 u28 28) u155 155),Z2254,(R u62 (R u57 Z3110 57) 62)⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),(R Z1656 u94 94),Z2439,Z3524⟩,⟨(R u1 Z827 1),Z1868,Z2638,Z3937⟩⟩,⟨⟨⟨Z163,(R Z4073 u32 32),Z163,Z163⟩,(R u30 (R u22 Z1093 22) 30),Z2145,(R u120 Z2907 120)⟩,⟨(R (R Z436 u74 74) u89 89),Z1426,(R u101 Z2310 101),(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R Z701 u74 74) u94 94),Z1727,Z2480,Z3689⟩,⟨Z892,(R u101 (R Z1904 u69 69) 101),Z2663,Z3955⟩⟩,⟨⟨⟨Z284,Z4094,Z284,Z284⟩,(R u71 Z1165 71),Z2197,(R u121 Z2931 121)⟩,⟨Z523,Z1553,Z2356,(R u120 Z3310 120)⟩,⟨(R u71 Z739 71),Z1760,(R u121 Z2523 121),Z3866⟩,⟨Z932,(R u101 Z1939 101),(R u37 Z2716 37),(R Z3979 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4023 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z993 u148 148),(R u120 Z2049 120),Z2806⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4123,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1329,(R u60 Z2235 60),(R u57 Z3012 57)⟩,⟨(R (R Z572 u28 28) u140 140),Z1604,Z2411,Z3425⟩,⟨Z795,(R Z1844 u164 164),Z2593,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4043,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1023,(R u121 Z2102 121),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z366 71),Z4157,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1373,Z2262,(R u121 Z3142 121)⟩,⟨(R u93 Z631 93),(R u37 (R u1 Z1666 1) 37),(R (R Z2458 u64 64) u176 176),Z3632⟩,⟨(R u65 Z847 65),(R u37 Z1879 37),Z2644,(R Z3942 u26 26)⟩⟩,⟨⟨⟨Z181,Z4080,Z181,Z181⟩,(R (R u22 Z1099 22) u150 150),(R Z2166 u74 74),(R u120 Z2911 120)⟩,⟨(R (R Z465 u14 14) u26 26),Z1434,(R u101 Z2317 101),Z3247⟩,⟨Z705,Z1734,Z2485,Z3752⟩,⟨Z905,(R u37 Z1908 37),Z2677,(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),Z4104,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,(R u71 Z1172 71),Z2219,(R u121 Z2936 121)⟩,⟨Z531,(R u93 Z1580 93),Z2368,Z3322⟩,⟨(R u71 Z746 71),Z1773,Z2541,(R Z3897 u14 14)⟩,⟨Z945,Z1958,(R u101 Z2734 101),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3990,(R u65 Z21 65),(R u65 Z21 65)⟩,Z956,(R u101 (R u71 Z1988 71) 101),Z2748⟩,⟨⟨(R u7 Z316 7),Z4109,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u22 Z1194 22),Z2224,(R u121 (R Z2945 u89 89) 121)⟩,⟨Z541,Z1585,Z2382,Z3351⟩,⟨Z758,Z1813,(R (R Z2566 u58 58) u178 178),(R Z3904 u26 26)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4028 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,Z999,(R u120 Z2057 120),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z340 7),Z4134,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1339 u74 74) u89 89) u94 94),(R u60 Z2240 60),(R u121 Z3037 121)⟩,⟨(R Z593 u74 74),Z1642,Z2420,Z3471⟩,⟨Z800,Z1852,Z2610,Z3924⟩⟩,⟨⟨⟨Z156,(R Z4066 u32 32),Z156,Z156⟩,(R u93 Z1064 93),Z2124,(R u120 Z2892 120)⟩,⟨Z387,(R Z1390 u89 89),(R Z2273 u124 124),(R u62 (R u30 Z3167 30) 62)⟩,⟨(R u93 Z641 93),(R u101 (R u65 Z1698 65) 101),Z2465,Z3651⟩,⟨(R u22 Z865 22),(R u101 Z1891 101),Z2650,Z3948⟩⟩,⟨⟨⟨Z186,Z4087,Z186,Z186⟩,(R u7 Z1145 7),Z2181,(R u57 Z2924 57)⟩,⟨Z500,(R Z1446 u124 124),Z2330,Z3260⟩,⟨(R u7 Z720 7),Z1751,(R u57 Z2493 57),Z3767⟩,⟨Z917,(R u101 Z1932 101),(R u120 Z2686 120),(R Z3969 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3994,(R u65 Z26 65),(R u65 Z26 65)⟩,Z966,Z2011,(R u62 (R u22 Z2762 22) 62)⟩,⟨⟨(R u71 Z321 71),Z4116,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1225,Z2228,Z2999⟩,⟨Z547,(R u93 Z1590 93),Z2389,Z3385⟩,⟨(R (R Z782 u14 14) u32 32),Z1819,Z2583,(R Z3910 u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4036,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1013,(R u57 Z2070 57),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z344 7),Z4141,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1355,Z2250,(R u121 Z3041 121)⟩,⟨Z597,(R Z1653 u94 94),Z2434,Z3501⟩,⟨Z804,Z1865,(R Z2618 u179 179),Z3928⟩⟩,⟨⟨⟨Z160,(R Z4070 u32 32),Z160,Z160⟩,(R u30 (R u22 Z1087 22) 30),(R (R Z2140 u58 58) u170 170),(R u120 Z2903 120)⟩,⟨(R Z410 u137 137),Z1422,(R Z2299 u173 173),Z3226⟩,⟨Z682,Z1723,Z2471,Z3666⟩,⟨(R u22 Z877 22),(R u101 Z1898 101),Z2657,Z3952⟩⟩,⟨⟨⟨Z190,Z4091,Z190,Z190⟩,(R u71 Z1158 71),(R Z2193 u171 171),(R u57 Z2928 57)⟩,⟨Z515,(R (R u93 (R Z1496 u89 89) 93) u94 94),(R u62 Z2343 62),(R u120 Z3298 120)⟩,⟨(R Z728 u143 143),Z1755,Z2511,Z3824⟩,⟨Z924,(R u101 Z1936 101),Z2700,(R Z3973 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4020 u26 26),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z980,(R Z2034 u56 56),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z330 71),Z4120,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1229 u86 86),Z2232,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R Z569 u28 28) u140 140),(R u93 Z1595 93),Z2404,Z3413⟩,⟨Z790,(R Z1840 u164 164),Z2590,Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4040,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1020,(R u121 Z2093 121),Z2850⟩,⟨⟨(R u71 Z363 71),Z4148,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1364 u28 28) u155 155),Z2256,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1657,Z2444,Z3608⟩,⟨(R Z833 u145 145),Z1869,Z2641,Z3938⟩⟩,⟨⟨⟨Z164,(R Z4074 u32 32),Z164,Z164⟩,(R u30 (R u22 Z1094 22) 30),Z2148,(R u120 Z2908 120)⟩,⟨Z444,Z1428,(R u101 Z2311 101),(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z702 u94 94),Z1728,Z2482,Z3690⟩,⟨Z894,Z1905,(R u60 Z2667 60),Z3959⟩⟩,⟨⟨⟨Z288,Z4101,Z288,Z288⟩,(R u71 Z1167 71),Z2201,(R u121 Z2932 121)⟩,⟨Z525,Z1571,Z2359,Z3318⟩,⟨(R u71 Z740 71),Z1761,(R u121 Z2525 121),Z3868⟩,⟨Z935,(R u101 Z1940 101),(R Z2722 u181 181),(R Z3981 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4024 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z994 u28 28) u148 148),(R u120 Z2051 120),Z2817⟩,⟨⟨Z334,Z4130,Z334,Z334⟩,(R (R (R Z1335 u74 74) u89 89) u94 94),Z2236,(R u57 Z3013 57)⟩,⟨Z577,Z1637,Z2412,Z3427⟩,⟨Z796,Z1845,Z2594,Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4044,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u22 Z1030 22),(R u121 Z2106 121),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z367 71),Z4161,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1374,Z2264,(R u121 Z3143 121)⟩,⟨Z632,(R u37 (R u1 Z1672 1) 37),(R (R Z2460 u64 64) u176 176),Z3635⟩,⟨(R u65 Z849 65),(R u37 Z1880 37),Z2645,Z3943⟩⟩,⟨⟨⟨Z182,Z4082,Z182,Z182⟩,Z1129,(R Z2167 u74 74),(R u57 Z2919 57)⟩,⟨Z493,Z1437,(R u101 Z2320 101),Z3251⟩,⟨(R u7 Z710 7),Z1735,Z2486,Z3753⟩,⟨Z906,(R u37 Z1910 37),(R u120 Z2679 120),(R (R Z3965 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4105,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1174 71),Z2220,(R u121 Z2937 121)⟩,⟨Z532,(R u93 Z1581 93),Z2370,Z3323⟩,⟨(R u71 Z748 71),Z1787,Z2547,(R Z3898 u14 14)⟩,⟨Z947,(R u37 (R u7 Z1962 7) 37),(R u101 Z2736 101),Z3986⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
