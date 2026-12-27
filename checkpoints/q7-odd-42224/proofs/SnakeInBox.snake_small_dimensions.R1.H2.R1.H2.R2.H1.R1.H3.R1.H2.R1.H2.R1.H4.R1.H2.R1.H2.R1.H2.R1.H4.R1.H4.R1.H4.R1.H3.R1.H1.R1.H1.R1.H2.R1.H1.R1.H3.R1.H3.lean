import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2209446 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 122609976533143) (lf 12886007872) (lf 9518817198302440767492)) (node (lf 1253401) (lf 62129454243913) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 17249018073) (lf 12819226795) (lf 12819226795)) (node (lf 46734412161093) (lf 3342661) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 581639) (lf 53332555767885) (lf 16644407340) (lf 581639)) (node (lf 6375596055) (lf 68727060930667) (lf 6375596055) (lf 6375596055)) (node (lf 3959873587) (lf 140754603065534) (lf 3959873587) (lf 3959873587)) (node (lf 1646665) (lf 3408215) (lf 1646665) (lf 1646665))) (node (node (lf 9961593105864873607174) (lf 140202833862875) (lf 16912908412) (lf 9961593105864873607174)) (node (lf 11476983971) (lf 140203907735727) (lf 11476983971) (lf 11476983971)) (node (lf 1116998272919437464) (lf 3449251) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 15906480325) (lf 3506533) (lf 15906480325) (lf 15906480325))) (node (node (lf 10403111059) (lf 13134568226422340206660) (lf 16644833376) (lf 10403111059)) (node (lf 10994520702001000833058) (lf 1007667) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 106115691405487) (lf 3211559) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709085524113) (lf 3391869) (lf 123709085524113) (lf 123709085524113)))) (node (node (node (lf 1204359) (lf 999917878962077846) (lf 85772107743256) (lf 1204359)) (node (lf 1261025489527668744) (lf 16175145191) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1450033) (lf 8523833451) (lf 1450033) (lf 1450033)) (node (lf 112713432342661) (lf 3408201) (lf 112713432342661) (lf 112713432342661))) (node (node (lf 1122313) (lf 123709890977949) (lf 1474627) (lf 1122313)) (node (lf 14966841503) (lf 132507057823949) (lf 14966841503) (lf 14966841503)) (node (lf 1499191) (lf 141304358969569) (lf 1499191) (lf 1499191)) (node (lf 12101532526851584983048) (lf 3539287) (lf 12101532526851584983048) (lf 12101532526851584983048))) (node (node (lf 927837191354318982) (lf 140202699612375) (lf 13087801408) (lf 927837191354318982)) (node (lf 11611185315) (lf 62129856913457) (lf 11611185315) (lf 11611185315)) (node (lf 12752216218) (lf 3178765) (lf 12752216218) (lf 12752216218)) (node (lf 778319) (lf 3375473) (lf 778319) (lf 778319))) (node (node (lf 46731190542357) (lf 1892455) (lf 16913465468) (lf 46731190542357)) (node (lf 1417261) (lf 1666398938913718322) (lf 1417261) (lf 1417261)) (node (lf 140200551866527) (lf 3359031) (lf 140200551866527) (lf 140200551866527)) (node (lf 6107603027) (lf 3506557) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 873787397950718084) (lf 136904298930377) (lf 16644243480) (lf 873787397950718084)) (node (lf 1286173) (lf 136905372803273) (lf 1286173) (lf 1286173)) (node (lf 11879702701) (lf 8389615709) (lf 11879702701) (lf 11879702701)) (node (lf 1630279) (lf 3244363) (lf 1630279) (lf 1630279))) (node (node (lf 110510650499205) (lf 69825498701915) (lf 1695924) (lf 110510650499205)) (node (lf 35736342700049) (lf 69826572574827) (lf 35736342700049) (lf 35736342700049)) (node (lf 1396149973036613654) (lf 9482770506747171569856) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 8560262138234951729288) (lf 3408225) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 5435957257) (lf 8302034753247350751392) (lf 2031683) (lf 5435957257)) (node (lf 1368103) (lf 13577312605488510795824) (lf 1368103) (lf 1368103)) (node (lf 8389140525) (lf 3293455) (lf 8389140525) (lf 8389140525)) (node (lf 1712209) (lf 3391859) (lf 1712209) (lf 1712209))) (node (node (lf 99516339626117) (lf 130857454854342) (lf 99516339626117) (lf 99516339626117)) (node (lf 792728653582860428) (lf 2039989) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 4362592289) (lf 3522871) (lf 4362592289) (lf 4362592289)) (node (lf 1531274456545771588) (lf 3408255) (lf 1531274456545771588) (lf 1531274456545771588)))) (node (node (node (lf 7231862348606289805445) (lf 14832853147) (lf 16644276252) (lf 7231862348606289805445)) (node (lf 990879889489084556) (lf 109412288176133265261609002) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16174686381) (lf 1720444884832075838) (lf 16174686381) (lf 16174686381)) (node (lf 127008023060679) (lf 3391829) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 95118293082253) (lf 69825364451415) (lf 15302295652) (lf 95118293082253)) (node (lf 123705863954589) (lf 132507192090855) (lf 123705863954589) (lf 123705863954589)) (node (lf 1482905) (lf 3227907) (lf 1482905) (lf 1482905)) (node (lf 1053962173398220994) (lf 3514795) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 14027071633) (lf 9445746396616225063072) (lf 2031695) (lf 14027071633)) (node (lf 15503581351) (lf 9445818464107209818288) (lf 15503581351) (lf 15503581351)) (node (lf 35738356211759) (lf 3408153) (lf 35738356211759) (lf 35738356211759)) (node (lf 114912724066449) (lf 3449251) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 30238650343447) (lf 130857387475110) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449485359) (lf 1745077) (lf 7449485359) (lf 7449485359)) (node (lf 581699) (lf 3473729) (lf 581699) (lf 581699)) (node (lf 1761367) (lf 3539327) (lf 1761367) (lf 1761367))))) (node (node (node (node (lf 1106053) (lf 122060287959238) (lf 14228185172) (lf 1106053)) (node (lf 13745439023113) (lf 62129454227529) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040452267) (lf 8523849851) (lf 16040452267) (lf 16040452267)) (node (lf 55531042054213) (lf 3211591) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 1237127) (lf 68725987057749) (lf 12215287862) (lf 1237127)) (node (lf 10671579287) (lf 68727060930661) (lf 10671579287) (lf 10671579287)) (node (lf 3691405347) (lf 140754602934462) (lf 3691405347) (lf 3691405347)) (node (lf 57729259970569) (lf 3424599) (lf 57729259970569) (lf 57729259970569))) (node (node (lf 1187975) (lf 140202833862871) (lf 17047126142) (lf 1187975)) (node (lf 93469629776035) (lf 8855513644349823500462) (lf 93469629776035) (lf 93469629776035)) (node (lf 1531963) (lf 3514795) (lf 1531963) (lf 1531963)) (node (lf 15906611405) (lf 3457383) (lf 15906611405) (lf 15906611405))) (node (node (lf 84672462880915) (lf 13134568226422340206628) (lf 16644866148) (lf 84672462880915)) (node (lf 102816082665643) (lf 811091) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115691405471) (lf 3309867) (lf 106115691405471) (lf 106115691405471)) (node (lf 132505178546321) (lf 3416479) (lf 132505178546321) (lf 132505178546321)))) (node (node (node (lf 1335431) (lf 122060220711062) (lf 94568200896536) (lf 1335431)) (node (lf 102815008792731) (lf 16712016103) (lf 102815008792731) (lf 102815008792731)) (node (lf 62126769446959) (lf 8523833435) (lf 62126769446959) (lf 62126769446959)) (node (lf 117111747289221) (lf 3424585) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 40133852209157) (lf 123709890863261) (lf 1597620) (lf 40133852209157)) (node (lf 1318945) (lf 132507057627309) (lf 1318945) (lf 1318945)) (node (lf 1396149973036711974) (lf 141304358904033) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 12101532530700077006856) (lf 3318163) (lf 12101532530700077006856) (lf 12101532530700077006856))) (node (node (lf 1187857) (lf 140202699579551) (lf 116561118134336) (lf 1187857)) (node (lf 12148121765) (lf 62129856716849) (lf 12148121765) (lf 12148121765)) (node (lf 104466155389082) (lf 3162383) (lf 104466155389082) (lf 104466155389082)) (node (lf 909391) (lf 3408241) (lf 909391) (lf 909391))) (node (node (lf 46730922074117) (lf 61029942616103) (lf 17047683198) (lf 46730922074117)) (node (lf 95119232770189) (lf 2072825) (lf 95119232770189) (lf 95119232770189)) (node (lf 9371810785588483047582) (lf 3408183) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 5704933395) (lf 3539325) (lf 5704933395) (lf 5704933395)))) (node (node (node (lf 1089541) (lf 9150593986187843240088) (lf 12080873500) (lf 1089541)) (node (lf 88521223397525) (lf 16712081641) (lf 88521223397525) (lf 88521223397525)) (node (lf 106114751783085) (lf 8389501021) (lf 106114751783085) (lf 106114751783085)) (node (lf 56630687899719) (lf 3293515) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 13490069641) (lf 69825498701911) (lf 14228553812) (lf 13490069641)) (node (lf 53328528744465) (lf 69826572574823) (lf 53328528744465) (lf 53328528744465)) (node (lf 1499317) (lf 9482770506746634698944) (lf 1499317) (lf 1499317)) (node (lf 8560262142083443769480) (lf 3440993) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 5436219409) (lf 9445746397716005191840) (lf 2031811) (lf 5436219409)) (node (lf 56628540137507) (lf 13577312604388730732592) (lf 56628540137507) (lf 56628540137507)) (node (lf 8389140509) (lf 3326223) (lf 8389140509) (lf 8389140509)) (node (lf 62128917192781) (lf 3424627) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 117108525670533) (lf 130857454854310) (lf 117108525670533) (lf 117108525670533)) (node (lf 1062946280693907596) (lf 2072789) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 4362477601) (lf 3375425) (lf 4362477601) (lf 4362477601)) (node (lf 1531274456545771540) (lf 3441023) (lf 1531274456545771540) (lf 1531274456545771540)))) (node (node (node (lf 73735) (lf 122060556427418) (lf 12081004588) (lf 73735)) (node (lf 990878240020267148) (lf 16040960235) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106114751766673) (lf 1720444884831944766) (lf 106114751766673) (lf 106114751766673)) (node (lf 7896134315035445444742) (lf 3424597) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 112710479126669) (lf 69825364418591) (lf 15436513382) (lf 112710479126669)) (node (lf 123705863938193) (lf 140203907735787) (lf 123705863938193) (lf 123705863938193)) (node (lf 2039989) (lf 3252619) (lf 2039989) (lf 2039989)) (node (lf 1679437) (lf 3539297) (lf 1679437) (lf 1679437))) (node (node (lf 7674638256168252833928) (lf 6913040483) (lf 2031823) (lf 7674638256168252833928)) (node (lf 8486322024707295297670) (lf 9445818464106941382832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356211743) (lf 3424537) (lf 35738356211743) (lf 35738356211743)) (node (lf 132506252353741) (lf 3187075) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 47832447000599) (lf 1908841) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819243183) (lf 2105593) (lf 12819243183) (lf 12819243183)) (node (lf 1614019) (lf 3506497) (lf 1614019) (lf 1614019)) (node (lf 1540282755446358086) (lf 10201653272) (lf 1540282755446358086) (lf 1540282755446358086))))) (node (node (node (node (lf 1204357) (lf 122060287959190) (lf 2031623) (lf 1204357)) (node (lf 1261025489527685140) (lf 136905372803303) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12819226791) (lf 8389615723) (lf 12819226791) (lf 12819226791)) (node (lf 55531042086981) (lf 3227975) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 1368199) (lf 68725718556749) (lf 12483723322) (lf 1368199)) (node (lf 12819095707) (lf 68727060930637) (lf 12819095707) (lf 12819095707)) (node (lf 3691405331) (lf 140203706269886) (lf 3691405331) (lf 3691405331)) (node (lf 12101532530700077023300) (lf 3473751) (lf 12101532530700077023300) (lf 12101532530700077023300))) (node (node (lf 1302663) (lf 123710025162911) (lf 16644489270) (lf 1302663)) (node (lf 1351717) (lf 9372022478413690945710) (lf 1351717) (lf 1351717)) (node (lf 105015911211163) (lf 3547567) (lf 105015911211163) (lf 105015911211163)) (node (lf 663631) (lf 3391851) (lf 663631) (lf 663631))) (node (node (lf 1220629) (lf 13134550210374361710628) (lf 16644882534) (lf 1220629)) (node (lf 102815948431523) (lf 811059) (lf 102815948431523) (lf 102815948431523)) (node (lf 140200551866551) (lf 3178801) (lf 140200551866551) (lf 140200551866551)) (node (lf 132506252353681) (lf 3441021) (lf 132506252353681) (lf 132506252353681)))) (node (node (node (lf 1597587) (lf 136904298930391) (lf 12080840728) (lf 1597587)) (node (lf 102814874558611) (lf 15638257865) (lf 102814874558611) (lf 102814874558611)) (node (lf 62126769446929) (lf 2072701) (lf 62126769446929) (lf 62126769446929)) (node (lf 8412670172896167502018) (lf 3162443) (lf 8412670172896167502018) (lf 8412670172896167502018))) (node (node (lf 9740205138888510980100) (lf 9298167940976811344076) (lf 13423247432) (lf 9740205138888510980100)) (node (lf 35736342749209) (lf 9298240007368016167116) (lf 35736342749209) (lf 35736342749209)) (node (lf 1396149973036711958) (lf 141303956250849) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 119311039013063) (lf 3342687) (lf 119311039013063) (lf 119311039013063))) (node (node (lf 2214731785) (lf 1585320401457348640) (lf 16644571200) (lf 2214731785)) (node (lf 11611185285) (lf 13577312605488510992464) (lf 11611185285) (lf 11611185285)) (node (lf 12550750362) (lf 3211535) (lf 12550750362) (lf 12550750362)) (node (lf 1695943) (lf 3457393) (lf 1695943) (lf 1695943))) (node (node (lf 99516339626131) (lf 13208364209916567371846) (lf 99516339626131) (lf 99516339626131)) (node (lf 130303739125925) (lf 2040037) (lf 130303739125925) (lf 130303739125925)) (node (lf 1581121) (lf 3424567) (lf 1581121) (lf 1581121)) (node (lf 1744981) (lf 3359103) (lf 1744981) (lf 1744981)))) (node (node (node (lf 13221568645) (lf 9150562459341049888920) (lf 105563585773596) (lf 13221568645)) (node (lf 720662262378037388) (lf 16175145161) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16174686383) (lf 1711436586065690716) (lf 16174686383) (lf 16174686383)) (node (lf 98531217785703672605851654) (lf 3342667) (lf 98531217785703672605851654) (lf 98531217785703672605851654))) (node (node (lf 9887797121271134789636) (lf 53332690001951) (lf 14362771542) (lf 9887797121271134789636)) (node (lf 53330676293657) (lf 69826572574767) (lf 53330676293657) (lf 53330676293657)) (node (lf 2039991) (lf 3187075) (lf 2039991) (lf 2039991)) (node (lf 8560262142083443753096) (lf 3473761) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 82209907429036952849055752) (lf 9445746397716005126304) (lf 16644636744) (lf 82209907429036952849055752)) (node (lf 56628540203047) (lf 9445818464107210014896) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564735) (lf 3522833) (lf 1564735) (lf 1564735)) (node (lf 62128917192777) (lf 3539315) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 1237015) (lf 1071984270166769830) (lf 1237015) (lf 1237015)) (node (lf 1062946280693858444) (lf 2072757) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1441187619047604256) (lf 3408193) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1531270608053633044) (lf 3473791) (lf 1531270608053633044) (lf 1531270608053633044)))) (node (node (node (lf 188423) (lf 1810525) (lf 105564659515436) (lf 188423)) (node (lf 990879889489035404) (lf 130857723322538) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 132503030833297) (lf 140203773386943) (lf 132503030833297) (lf 132503030833297)) (node (lf 8486430125394151096454) (lf 3490133) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 95118293049477) (lf 105785658223678075989245982) (lf 16107602032) (lf 95118293049477)) (node (lf 2886000675) (lf 140203907735783) (lf 2886000675) (lf 2886000675)) (node (lf 2040001) (lf 3293443) (lf 2040001) (lf 2040001)) (node (lf 14027432133) (lf 3391845) (lf 14027432133) (lf 14027432133))) (node (node (lf 10134659219) (lf 7181475939) (lf 16644735060) (lf 10134659219)) (node (lf 1368201) (lf 9445818463007429755056) (lf 1368201) (lf 1368201)) (node (lf 69823350956087) (lf 3522841) (lf 69823350956087) (lf 69823350956087)) (node (lf 132505178579089) (lf 3219847) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 6715326495144419672198) (lf 62129454243941) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040468655) (lf 2040025) (lf 16040468655) (lf 16040468655)) (node (lf 1630403) (lf 3522881) (lf 1630403) (lf 1630403)) (node (lf 1540282755446358038) (lf 1474567) (lf 1540282755446358038) (lf 1540282755446358038))))) (node (node (node (node (lf 1597573) (lf 118761685827734) (lf 2031751) (lf 1597573)) (node (lf 1261025489527685128) (lf 132506789404873) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 16040583343) (lf 8389615707) (lf 16040583343) (lf 16040583343)) (node (lf 97926681079912863791333380) (lf 3375433) (lf 97926681079912863791333380) (lf 97926681079912863791333380))) (node (node (lf 1630343) (lf 68725718556701) (lf 12886376512) (lf 1630343)) (node (lf 14966579351) (lf 132507057873069) (lf 14966579351) (lf 14966579351)) (node (lf 1482917) (lf 141304358969585) (lf 1482917) (lf 1482917)) (node (lf 12101424440460528091144) (lf 3490135) (lf 12101424440460528091144) (lf 12101424440460528091144))) (node (node (lf 1433735) (lf 140202833862815) (lf 16644522042) (lf 1433735)) (node (lf 1315075282931302404) (lf 1974385) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 12752216234) (lf 3178761) (lf 12752216234) (lf 12752216234)) (node (lf 647239) (lf 3309935) (lf 647239) (lf 647239))) (node (node (lf 46730922074131) (lf 13134568226422339960868) (lf 16644964464) (lf 46730922074131)) (node (lf 129205167038635) (lf 679987) (lf 129205167038635) (lf 129205167038635)) (node (lf 140200551866543) (lf 3309873) (lf 140200551866543) (lf 140200551866543)) (node (lf 5839167571) (lf 3473789) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 1597603) (lf 136903762043081) (lf 116558433779736) (lf 1597603)) (node (lf 120409073885339) (lf 16712016101) (lf 120409073885339) (lf 120409073885339)) (node (lf 11216124826914795126800) (lf 8389615725) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8412670172895966150788) (lf 3195211) (lf 8412670172895966150788) (lf 8412670172895966150788))) (node (node (lf 9731907717) (lf 1826911) (lf 1474639) (lf 9731907717)) (node (lf 53330676293663) (lf 1957999) (lf 53330676293663) (lf 53330676293663)) (node (lf 1396146124410372118) (lf 9482770506747171700928) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 8560262142083443769540) (lf 3375457) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 3288473609) (lf 1585320401323032608) (lf 14228676692) (lf 3288473609)) (node (lf 15369347237) (lf 13577312605488510992432) (lf 15369347237) (lf 15369347237)) (node (lf 8389140539) (lf 3244303) (lf 8389140539) (lf 8389140539)) (node (lf 1958095) (lf 3482023) (lf 1958095) (lf 1958095))) (node (node (lf 117108525670547) (lf 13208337187768711561254) (lf 117108525670547) (lf 117108525670547)) (node (lf 130303739125901) (lf 2040021) (lf 130303739125901) (lf 130303739125901)) (node (lf 4362592305) (lf 3473719) (lf 4362592305) (lf 4362592305)) (node (lf 51132995510293) (lf 3383707) (lf 51132995510293) (lf 51132995510293)))) (node (node (node (lf 13221798021) (lf 9150593986187708924056) (lf 116558702215196) (lf 13221798021)) (node (lf 990879889489084564) (lf 16712016073) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11879686289) (lf 2089087) (lf 11879686289) (lf 11879686289)) (node (lf 98531217821735768159698950) (lf 3375445) (lf 98531217821735768159698950) (lf 98531217821735768159698950))) (node (node (lf 95117487743109) (lf 69825498701855) (lf 15033860192) (lf 95117487743109)) (node (lf 53330676293649) (lf 110621361574202983892762670) (lf 53330676293649) (lf 53330676293649)) (node (lf 1581237) (lf 3195139) (lf 1581237) (lf 1581237)) (node (lf 12175328519692063703106) (lf 3490145) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 10805715081) (lf 9445746397715736690848) (lf 14228774996) (lf 10805715081)) (node (lf 10847144907794593103878) (lf 8892402629997261095088) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 35738356244535) (lf 3375385) (lf 35738356244535) (lf 35738356244535)) (node (lf 62128917192721) (lf 3252619) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 30238247673875) (lf 127558852591782) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288719399) (lf 1876149) (lf 3288719399) (lf 3288719399)) (node (lf 565315) (lf 3440961) (lf 565315) (lf 565315)) (node (lf 1531274456545656852) (lf 3506559) (lf 1531274456545656852) (lf 1531274456545656852)))) (node (node (node (lf 319495) (lf 68725718605909) (lf 116559775957036) (lf 319495)) (node (lf 1302559) (lf 1941613) (lf 1302559) (lf 1302559)) (node (lf 16174686353) (lf 140754603065566) (lf 16174686353) (lf 16174686353)) (node (lf 8486466157489704943750) (lf 3359063) (lf 8486466157489704943750) (lf 8486466157489704943750))) (node (node (lf 112711552966797) (lf 123710025195735) (lf 2031796) (lf 112711552966797)) (node (lf 6644097059) (lf 132507192058031) (lf 6644097059) (lf 6644097059)) (node (lf 2039961) (lf 3350935) (lf 2039961) (lf 2039961)) (node (lf 15906513101) (lf 3424613) (lf 15906513101) (lf 15906513101))) (node (node (lf 10403094675) (lf 6778806307) (lf 16644751446) (lf 10403094675)) (node (lf 1044931881714614408) (lf 1007699) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 69823216705591) (lf 3309861) (lf 69823216705591) (lf 69823216705591)) (node (lf 132506252353737) (lf 3375485) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 7896026205551489900678) (lf 57731273498697) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11745452199) (lf 17249018089) (lf 11745452199) (lf 11745452199)) (node (lf 1613893) (lf 3547567) (lf 1613893) (lf 1613893)) (node (lf 1540278906820018198) (lf 1474695) (lf 1540278906820018198) (lf 1540278906820018198))))))
set_option maxRecDepth 524288 in
private def p2209446 : Prog := (q (q (ReplayFast.packedGroup 6 0xee622d82f10861058e108820d033503ee0f3846c8187030c25f40e588c6119c15184688187002c06180fb02c6029425e40c982ea02d420640c381ca002c0648219029a030c0528048822703ec089816a83d7019c0f542d585260b521d3c03d01e90b8e23b847b05c50c2607180f0811f023c0a4420184020c7a15cc14907c6053214ec0e7054e0ae414e421b811e086a0e2c1c506110a0614083b88397072c1e14337838a0cda11cc1c904710b9e15582e6874709fc24e4285850a0e8a003c45b000d009e01383a682fb009c0be4179804e05e21f6c3c5088d06de1ae836d036d0f8e080816a87bb039c0a6435183a20d421e7c28d090509e615782788337009c0cd439d85da10e2132c25b04fe060c1e7839d04c90f0625681f0873b08f41e0438d82aa0c8a1b7c2a304460b3c1ce83148687014400d418f8382063a131c2a304c60f041df834307ca0b8a19dc3f108f60c52131c2a304b609f4131424185de0bc4219410584820c8a00ac015031d030e08081050185017e02f821a85c70cec18a41f583ea0b8c130433984ba0ce2173c11909310a96258838d057a0c7c054832082970434152814a84df01ec0c983dd03fe0b9c171812f06de09ba1eec3a9074a0db40de812f05ca09ba1ecc0b507af088c12643d585ce07fa1e9c31b07da09321e8c31906b204c21e7c07b032612a21b8c37106310f36033806b056d0f261a782b306e10e16130838503490f16178842487870ad415883e087730a8c0ea849d09160edc1e0426d84fa0acc13643ab85e2047a184c2cb066e0c2418c43a782fa083c0bc437f879207c2185c30906160f8219bc1d7066d0d1e1a3849a83e7079c0f981fb08ee0e820fec1fd06fe021208fc14f0849045608f811486df06f41b743938246049415b43418682130a1c8c32d03be084412c40b383ae02cc245438f810604ba1c5c25d04c10ce61c8825f067107a60f481f0844b0894152831486e30dc41674385877a0e22007c431001d0dfe1cf835686ab074412a4351876e093a1a7c2b306310ba603b82c301fd001e00382e883d707ac0f9400f801e0034003819c867b0d6418c406d80e201b4008433783a60f82174c00f001a0042150c2eb05e2110210cc03901e105860f2832b04b1052e08582a107c1046e0f2832b05b903be07780ed0031016e017805a8227044c08d81610092022c0a541cd84320532008c407002106e62008336833b0ffc17440c18806113a012c025018105f60e6817c833707340cd4179839a0672010c1c7004103fe0e380fe804305e401040ff82f203fa007c00f0371001e00381b8801b00340dc401188a6004219bc44900210ba6215801082430eac090404187560102000c3ab00010b0e1eb8384857f0f741c742b787ba0cda02ac37f00a9067e1ec819e85330f641c5418787c6061a0afc3e302bd08f61dc83a6839f0f3c1e641bd879e0f0a0dbc3d505d1067e1e982e8830f0f44174415f878a0a62090c393036d01561aa805480830d440204077869e0102000c33d0001007600e8076805b121c0de401b803600b206bc12102bd007e00f80d682ef05dc0c3419783960ada0cac1c904790086010819681ff00840ca407d85120afa011c02300f901fe011807e818303fc060418d839e0b0a06dc02501b505ee0bd818c82fb05f40cf419b82fa066a162c1cf058906760be819c80c3008c03044c383ce01ec0fe4337866e0002260c08d029112fe0728146897b045c02444bb828a03c225cc04b07c108e611d823907c112de18c8315055e0a7c16c447381ce051a1f7c3ef08e508260cc8208896b06641d144b3838608b20c7c17b031d12c614382bd05b512be019805a895b0b7c18a44ab83ce07ca254c1e703fd129e03a8204857f036415f8272894b0c0c18d44a385e2109a1d1c2bd04e10d06126834107450e561ca81b689430664138433b85be07ca03bc07900ee0cea24ec18309390d7603d812c86b70f641ad4345868a0d721a6c34d008109b612d826c87b70f6c127449f83aa093a1ccc0d1032209da1c8c391036d0d1e1a38398893b096c130426783060a0c133449b816a02120fbc18303ed126601f80f4873f0fbc1cf4115822a012224bc29505b90e360f18048866b0cd41c681b6809b013c0268174892b079c0fe439b87b20e6a0afc15f025903ce14f80f289270234031438f871e06da248c16702d20122247c2430645058e072814c82c305840b1448d85ea11a2245c223049d0b5e14f82d689130664103448782f605f40d8416382c601221dec3e3077906f60d981b1037a063a1a0c3410765121606780de8907066413b43c987920e62227c44f002112060ef81b288ff04fc09c843e88af100c22b8048877f0f641df43ed81460eba1f0c041036e0d341ee838e87b70dec1dbc3b9076d0f2e1f083c987c60ec21cec47b07950dc605183c886db0d141b840a387de0fb2030c0a300c201f21acc3f307b20db21a5c3d907450d1e1f18358805b0104016834b07b60d1a1a9c03901e90cfe020833f06a5030606080da86870d0c1ce447d85260b7223dc3e307c111e60f2825486d30fbc1b4433b8002010419b83dd06990ce6000833b06710df61a2837c88ef0f8c1cc447583ca047c16d447386d204b2238c11905a90d96020810f06960f6c1b240b9817602e4024446f85ca04aa236c07b03fd) (q (ReplayFast.packedGroup 6 0x118a050c01508fe104203ec14f07d900ae17b843e802b0bb4175801505e210e200ac2a101420384016832d002a04d417883ff084610ec0a9841300fa02e4015820d0756093414e80b104ae094c0ed80ae81630ffc05c8245047e012400781e504560962057c229001d00ae01683ff02ba054c209807d01720c0c149832d086a00ac0cd81df0722093410e811905a900ae03d827103520abc19e80fe802b028409a826901c20c0c149802d027e0cb418b82f1084605740a9841302a20eac126811905fa005405881df05ba0b6c15582a7058a003c083808e802b04641fe842904b609a40f6843502fa079c0db8123024a00ac21681df035e047c16e82ab002900ae13f8265005602ba058c42302ba09a4016831702da05e4101820701ae091403082b9078900ae015800081430bc421e82f108720bc422082a3060602c4070808105e200b40f6842907fa10bc21d828b026a108c0ae80a107f20fc41fb836d08ee0ef423d823d044a0c5410f80fb01fe10d40af80050859057e0c1828303ea0984033806b067103fe0f3807b02620e640ff40fb85e2058c1068277078610d2058c2f10161038617880bd827e1032058c441026a06f2020c04102be0d8c0708123017a04aa00fc2610716097c23782bf06c2007a056c2b103960afc03c836103f604b2050c42302ba06f421d828b02a6104c21783fd0852054415183030632129415782b1056a08bc0588225062a087410f82bf0706014c056810d05920b2c1f18239014210d401080fb094210b207dc183070a069417283ef070d02b60ae843b005a05d41b98379073e073c0568283085a03fc07d40ad85160ffc169822103a2094405c80d904e5014e0568052816308bc15a82af0846057421d828b07fa10a401683df07d60f941be829907360efc0588175021a0b241658221035610b40e38209047610d20d5c18304ce06ac13081f50056097c03380008443058c13840b187ca0efc1cd83df0846057421d842f07fa10a401680ad0162071c1a68183050609840fa825f0799071e1cf83fd084610b40e380fb8422082407d8434837b0a8c181802d056609f412d842302ba0d3c1f883f5077a06f40e783a304c209b4166842d02fe06440e88297042206ba055c0ab06a907ee0988123003d035e1018207045e01d4252835901ad06a61d4834b06da0fcc1168130815f060c0f3819303520e2423b83bd015d072605c8098836b030c04e8097007a02340ce41ad811a025c0a5c2290456003209dc22b0139047e14a848081ef079c0fd40af86260e8a016c02d08c200b413a405381620d32027c20f052206d2016c04f087e00b4150404f805a0136178848c805b013421f804d062e05b4111847f00a6047c0a9841302a20c3409a8423009e0c0419982ff0059013e0268223060611fc20680b500a60f4c1188237023e0c340a5804e80a7013421f82c7009b088c181830d02da0c5c0f682d7016a04ec1988405061205441e9822f046604cc22884450842117c17b8463015e119c07b81190442014c02683af07760ec4051834508f60c640438315055e01d414f82a505b2082c10281ad02f102be1118303015e08941e581d281ef0c0c1e9823308be108411b81c9045e0c5c186816d066211fc2338119044205d41b280f700ea082c1028217052a06b416a422186f60d44110430982760c2216bc47f0276104207cc42100da106207bc0f701f20f4216ac30305b60b74157829f06760c62163c15d026a108a0a5c441060610bc21483fd075e0eec1d880a306fa11ec18c80c9062a0abc084829f02960b5421e404f8882103411180b508520ff4027843d03a602bc1ce404f826a108c220822302a6104c0a8829305fa00b620d8119058e030c2208303081a02d41e98233086a08dc217842907fa00b41d783bb0762028c1be834508f60c64064831501f20a7c1b2804f0112021c032807509260e9c0ce402d82320b1c18183d3046e08c4117824f03a20b5c0648053005a0d941fc80f706da129c09842d786060dcc1ba80a308f60c6418a82af05ad01b6061806c8613057413cc13308890886181837306ea028c23d84b6815f0c0c1e9823103ae0a8c19d8220805b02bc01641d7821a075c1ed817484bb035421d42218632097418d41d38442074c127425d846e072a0afc30b07c2072c12e815e805b00b418c427585e210da116c2750631073609c843283630bac0d840af846e02ba016c175049e03e40164053816e05d4029824e838b0bd421341b185ea10fa088c111061103ae04a8097007e03ac0e6822c821f072c1858318801b02341ee800c805b014c02081c506ce043a00bc02d002e06c2104c0a306d206641048075026204b406882e104f20c62189c31303e10f8e181822503950ee60618493002109d615780d104e906ce14a81e303650ba60a98440838f071c174424d8882054420d40af815e09321bfc11f08810d7e1bf849e863f051c0a480e301160122152c28908e10a1e124831e84370a1c25a40dd85820122053c179040500160cc848904ee080c053802301ba001401641138772044a061c3b9018507661dc82a4822b0ee408a400d877200320c4c3b9092101261dc804881730ee405c4031806206240ec81b4818f08a410d400180020d7c06341fb832607ea038c071007a026a1e1c0d100f604c21d3c0cd074d) (ReplayFast.packedGroup 6 0x85c0388183040a0af4144807504e60344098836b08ee11ec1e0401b816a02041ab8373010e006c0644021819a00f408880b901e203d407382ad037e08ac02d8255048e012200ec08d029613040068167007d004e00f822300a602d4174841308520ff412680e906fe02040ea849f075e0eec1d883b306d20df41a28477077a0a6406481090216004c098808701a200a400e84390546018200ec28f0909004e23d81d5044607e40618429085e0ff403a807900ee0cfc1a682c30026008400e819d074e0a7c171831501060c1418381a703020e5200ec47704460ffc249809100ca033c0fb84388027088c0618429085e0ffc1fe82810872033c048819d00260e4c00e40918982124c0c4806506a60a7c171401b8216006a02ac0cd031d00be01780cd0031001e02a800680fb0d1c2554071842e029a028c2f1015d0136026805080ab0ffc0c480bb03ca059c0b4832b052601c423a829b063a02ac02a800e804f0814013820a80d3078c24b4055845211e201dc14b0131007e01d801f00a30a8421f403b85ea007c22082f108d1007e00a807d088601f400f8135087d00d60ee811d012d001e21f810507fe027c1918321014a10d411782bd057610ec0be800f000e104c034822703e6064c21682110081001e21f809f086a0ffc05281ed012208ac05d8391085a03dc1d083bd000e0a7c15483a30871001e21f832906420ffc08282bb001e104c1158081000d007e03e801f02ae108a00fc07d061a055400a83ed007610fc211815902b605bc0b8815302a2093425f8413085e0ff421484370982088c0ce8013003e0b8416f8305060e0c3c028843d066e093c1d783bb07620ed41b4847705c6073c0f882d105a600d40c2839c806b0f8419a812106920f1c01a819700aa09ac1c7405188520ff421783ff064e0c8c190822f05760b041a084350492092c0078049037612e200fc30d049a054c20984bf0982067400984370446108c028843d0152088c21483fd085e00541ef83e507d20da41cd83b703d60f5c12781d30166127c11781d1067e0d3419283ad07020adc1c982af003e079c03d80a3033d007e2168435032a083c00f817f02ee0dbc13d827d005a06ba054c31505460e72028c22307fe0c9c1918321045e0aec16083d906820ec421a847b0492092c18a800f00920a7c0ee8070807700ec1f6807d061a055402882df02de05c40a9824d061e0c44209843f085e108c25f84c1013e0ca40ac815b033a10d41918321002601ec11782af09860ea41d083a5068a11dc0e7808703e20b3c16881a30685014601d83ed00fa0c340aa816f02e2054c126843f07fe10bc1fe84290826108c25f809f065213040ac815b033a10d41918321002600f40f3807b045e091c157849503fa0ea41d083a5068a0db40e7808701520d34025805100920b4408180fd01e502a61e683930146061a01dc03b07d901c608a847c807701f40aa817102a6054421f843d07fe104c211809f0652029405d838d086a0c84082822f03ce01ec15d800f03fa08ac038400786560c8415d8323048e041405281150076046c149800680770cac1918247014a045401d811b0526106201dc1db06560c841608323048e123c05281150172046c01d816101520a4c10a40ab817208ac23c40a586560c8c190824701b901f6052807c8153045425740a582a2054c0aa809c814702fc09740a185e211aa04fc329091d027604e82f101f10276178809d0842106408b84c1024e030c047814700220d4c073802f01de0704003409d85e2101c210831f083101c60328413036a106a02fc1cd081d00b621d81990869007e10f81e8803b04ac09680d501a6007200ac015087e0bd400a801f005a117417c843e803f0054234807d002a027421f846902a2021421080cb08d20c5c0b6801f02a6046420c80f90186035c02f80a5002201c401e84ba813b0054099843e807f00fc0e4405f8296017a044c07b06d20e7c044409785560b7200ac2ef002902261ea835c802b0bc400a8432810b0be422e405f880e0234260814d0202039c05c816b013206b4054803f00be001a030c28303550016146800480a702dc0eb4041806606ca015c3930259007e00a846700fa02c40a88015084210fc05081530832032c2038081062e05b4197802d028603e4015813308c6039406b80a5003e09ec13e8465008202e406c810704e5010604b809d00c200f41dc401f802a10fc09984450056118c0518303062a087c1128015088a1164202845102a205b4029810d021605cc044809f07f20fc41a2836d077a0104042801e813f11941818315043e08942228459080a114418b84a50632043c11d80ad013e117c1b5816b08ee0ef406c815f079e1152044c21f06060d3c12d83f907e20d141b683bd00820984042c07903de0212029c21f002a1164202845106060f241b882b1056a0afc029817506e60dd41bb837906d20ef41ad81cf003e02b416981ef00a20222051c015080a11440a88303005a0f7c1f583e507ce0da41cf80a306fa0a641cd83bf039e12941a78319045e119415780ab059606ac07040ab82ea02ac16940a58186101c114822b0296001c00880e7007a053407880a50225035e0618407011e051c26080e301ce004405c80d7000d038622a828d094203fc22f40d7807a04ea058c15d002a09e421f40af85ee))) (q (ReplayFast.packedGroup 5 0x104a005c02f0015007e061800a803b11cc005401b806e002a00cc0e30015005e17880108027059c0a34011827a109c12080010179003605084428017003420f800b081604e420d400b8102002c09b841a801b0be420d400b8816000420e400380060122004c00101820be40ce400387fe010c0238045001a002c0048003026e06e4000813907f5003617c8456800f128c2264005800a00041204005887e0214000c0150002110c00a80a1000306c4026801105d2104c126837f001a0594008824d06fe0ffc1748413001a062408b80390096059c0028435087e0bb4214842f07fa007c211807b0002068414b8013087a001c21b80b504460d0403e823500d6006c1b4839f026200ac07f825d0699004e19381d902fa0bf40204001802209341bf83ff05d2104c0068189022e00e40b38005086a079c21f82ed087210b40c18001087a001c21b80b504460d7a003c0c307fe0ca405c8021033a023401d4001800a066c008842d086a01ec21f82ed08720ba4209842907fa0934074837f000e0a1421b843b044601f413f826f04ca019c03580d30001003606183ff0982051c0478149033a038c073800f011600f40248117074e06fc0e0805b012600ba002c011087e04d40fc8011087e0bb421c824d06fe0ba420980c307fe07b4040800d052e083c009843d0032059c0c48033003a10dc1118005018a033400b819d033200b4046826307ba01940c682fb0402124a002c033022e086406f800500490076107832903c2090c05c82568033030c1ff84c1028e023c0a4819d01c6039c045800f00620122009c20f052e030c1ff8119064e00640b38189000a078c019806901b6013c02a80de801b004421182e908260ffc21f824d06fe0204216800d087a004c21b8329041a123c12180c7040a05a400e8022801b030c1ff843f03da0a4c08c8327000e00640c48035005203340ce808d001a0534124828701da0af416e802700b20174075402985260c9c1ff8019031200d401c811901ea0a9c0078249050e0af40bc82fd0405006606184c1028e023c0ce80e7001e03341734007887e0c9c0034011803e0bc417b804d02a605440a783ed007e00a422f81e7088a1064210806d0186101c0f68081019602740b38169031201fc01c8117043203d407381450136018c04a821d0386004405c8057055a0064109817f02f601040f8819101120e5a01fc165013900a6178804d02a610640a783ed02a21084036840705ee007c0f68081019602740b281670312111401c8117043203d40738145053e025404d80b900ae087425981c304920ab4014829501be086c012402985e2013402881ed08aa) (q (ReplayFast.packedGroup 3 0x4a002c1c50007006c0038003088200040114003800e006c000800502a60be400b842306fe007c00180190042002400e8149001e00340c5800a802f0004002808105f2005c094814080470be400240218032008a004c0270042002200dc2d70021004e1798004801b007c00d819c8007004c0068002803b006400e400d801a0092014c137002100960128148804301cc010402780de0082012c08b0041006e0468020801b05a4006401982ca0032005c01b00150016002844a8027003400c8012800b001402f4023811e0082008c011087d007e00f80218042105c17c84128043008420a8001081204e42094021826e) (ReplayFast.packedGroup 0 0x400a8029000d00060088137000e00040a8804c80030014001801b0002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209446 : (runProg 5 (evenMask 217) (s2209446,get4 s2209446 0) p2209446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h30 h44 h58 h59 h64 h84 h92 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2209446 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2214,Z3910,(R (R u1 Z18 1) u5 5)⟩,⟨Z546,Z2653,Z546,Z546⟩,⟨(R u71 Z1169 71),(R u92 Z3097 92),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1723,Z3641,Z1723,Z1723⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z2340,(R Z4014 u60 60),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z723 7),Z2755,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u57 Z1248 57),(R (R Z3259 u123 123) u125 125),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1818,Z3718,Z1818,Z1818⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2411,(R Z4032 u26 26),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u65 Z849 65),Z2841,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u92 Z1443 92),Z3333,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u101 Z1937 101),Z3782,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u65 Z424 65),(R Z2562 u58 58),(R Z4150 u60 60),(R u65 Z424 65)⟩,⟨(R Z1044 u5 5),(R u57 Z2925 57),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1581,Z3500,Z1581,Z1581⟩,⟨Z2055,Z3874,Z2055,Z2055⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z2221 u123 123),Z3939,(R u65 Z25 65)⟩,⟨(R (R Z572 u28 28) u44 44),(R u84 Z2680 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1182,(R u57 Z3116 57),Z1182,Z1182⟩,⟨Z1751,Z3653,Z1751,Z1751⟩⟩,⟨⟨Z141,Z2359,(R Z4020 u26 26),Z141⟩,⟨(R u71 Z751 71),Z2791,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1341,Z3296,Z1341,Z1341⟩,⟨(R Z1842 u44 44),Z3724,(R Z1842 u44 44),(R Z1842 u44 44)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2420,Z4066,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z891 84),Z2866,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z3372,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z3826,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩,⟨⟨Z453,Z2594,(R Z4165 u60 60),Z453⟩,⟨Z1076,(R (R (R u57 Z2929 57) u58 58) u59 59),Z1076,Z1076⟩,⟨Z1595,Z3572,Z1595,Z1595⟩,⟨(R u57 Z2070 57),Z3878,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2266,(R Z3957 u60 60),(R (R u65 Z34 65) u69 69)⟩,⟨Z652,Z2690,Z652,Z652⟩,⟨(R u84 Z1209 84),(R u30 Z3168 30),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1765,Z3665,Z1765,Z1765⟩⟩,⟨⟨Z180,Z2385,(R Z4024 u26 26),Z180⟩,⟨Z775,Z2808,Z775,Z775⟩,⟨(R (R Z1366 u28 28) u59 59),Z3313,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨Z1868,Z3759,Z1868,Z1868⟩⟩,⟨⟨(R u7 Z341 7),Z2483,(R Z4097 u60 60),(R u7 Z341 7)⟩,⟨Z917,(R Z2883 u64 64),Z917,Z917⟩,⟨(R u30 Z1515 30),Z3388,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2011,Z3835,Z2011,Z2011⟩⟩,⟨⟨Z483,(R (R Z2641 u113 113) u123 123),Z483,Z483⟩,⟨(R Z1123 u94 94),(R u122 (R u121 Z2976 121) 122),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u30 Z1609 30),Z3579,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2138 u44 44) u58 58),Z3882,(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨Z87,(R u101 Z2311 101),(R Z3977 u60 60),Z87⟩,⟨(R Z702 u94 94),Z2722,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u84 Z1221 84),(R (R Z3233 u59 59) u64 64),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1799,Z3708,Z1799,Z1799⟩⟩,⟨⟨Z287,Z2394,(R Z4028 u26 26),Z287⟩,⟨Z788,Z2833,Z788,Z788⟩,⟨(R u92 (R u84 Z1434 84) 92),Z3321,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3763,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R u71 Z369 71),Z2487,(R Z4126 u60 60),(R u71 Z369 71)⟩,⟨(R u84 Z950 84),Z2909,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1558,Z3433,Z1558,Z1558⟩,⟨Z2050,Z3861,Z2050,Z2050⟩⟩,⟨⟨Z499,(R (R Z2646 u113 113) u123 123),Z499,Z499⟩,⟨(R u7 Z1139 7),(R u122 (R u121 Z2982 121) 122),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3617,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2170,Z3886,Z2170,Z2170⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z2217 u105 105) u123 123),Z3922,(R u65 Z19 65)⟩,⟨Z548,Z2659,Z548,Z548⟩,⟨(R u71 Z1171 71),(R u57 Z3106 57),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1726,Z3644,Z1726,Z1726⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z2341,(R Z4017 u26 26),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z742 71),Z2764,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u57 Z1250 57),(R (R Z3260 u123 123) u125 125),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1834,Z3719,Z1834,Z1834⟩⟩,⟨⟨(R u71 Z319 71),Z2414,(R Z4033 u26 26),(R u71 Z319 71)⟩,⟨(R (R Z859 u89 89) u113 113),Z2855,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1447,Z3337,Z1447,Z1447⟩,⟨(R u101 Z1939 101),Z3789,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z2563 u58 58),(R Z4155 u60 60),(R (R Z436 u89 89) u105 105)⟩,⟨Z1051,(R u57 Z2926 57),Z1051,Z1051⟩,⟨Z1582,Z3524,Z1582,Z1582⟩,⟨Z2056,Z3875,Z2056,Z2056⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z2222 u105 105) u123 123),Z3941,(R u65 Z26 65)⟩,⟨Z628,(R u84 Z2682 84),Z628,Z628⟩,⟨Z1191,(R u57 Z3117 57),Z1191,Z1191⟩,⟨Z1756,Z3654,Z1756,Z1756⟩⟩,⟨⟨Z156,Z2370,(R Z4021 u26 26),Z156⟩,⟨Z758,Z2795,Z758,Z758⟩,⟨(R (R Z1363 u28 28) u59 59),Z3298,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R Z1844 u44 44),Z3756,(R Z1844 u44 44),(R Z1844 u44 44)⟩⟩,⟨⟨Z334,Z2427,Z4070,Z334⟩,⟨(R u84 Z901 84),Z2869,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1497 u94 94) u125 125),Z3382,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z3827,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩,⟨⟨Z455,Z2601,(R Z4166 u60 60),Z455⟩,⟨Z1108,(R u122 (R u121 Z2973 121) 122),Z1108,Z1108⟩,⟨Z1604,Z3574,Z1604,Z1604⟩,⟨(R u57 Z2074 57),Z3879,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩⟩,⟨⟨⟨Z35,Z2272,(R Z3962 u26 26),Z35⟩,⟨Z679,(R u84 Z2691 84),Z679,Z679⟩,⟨Z1210,(R u30 Z3178 30),Z1210,Z1210⟩,⟨Z1773,Z3668,Z1773,Z1773⟩⟩,⟨⟨(R u84 Z186 84),Z2388,(R Z4025 u26 26),(R u84 Z186 84)⟩,⟨Z776,Z2811,Z776,Z776⟩,⟨(R u92 (R u84 Z1422 84) 92),Z3314,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z1869,Z3760,Z1869,Z1869⟩⟩,⟨⟨(R u7 Z344 7),Z2484,(R Z4098 u60 60),(R u7 Z344 7)⟩,⟨Z932,(R Z2885 u64 64),Z932,Z932⟩,⟨(R u30 Z1516 30),Z3390,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2025,Z3837,Z2025,Z2025⟩⟩,⟨⟨Z484,(R (R Z2642 u113 113) u123 123),Z484,Z484⟩,⟨(R Z1126 u94 94),(R u122 (R u121 Z2978 121) 122),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u30 Z1620 30),Z3614,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2140 u44 44) u58 58),Z3883,(R (R Z2140 u44 44) u58 58),(R (R Z2140 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z2325 u105 105) u125 125),(R Z3999 u26 26),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z703 u94 94),(R u101 Z2729 101),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1222,(R (R Z3234 u59 59) u64 64),Z1222,Z1222⟩,⟨Z1813,Z3710,Z1813,Z1813⟩⟩,⟨⟨Z288,Z2401,(R Z4029 u26 26),Z288⟩,⟨Z799,Z2834,Z799,Z799⟩,⟨(R u92 (R u84 Z1435 84) 92),Z3322,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z1905,Z3764,Z1905,Z1905⟩⟩,⟨⟨Z386,(R u57 Z2490 57),(R Z4127 u60 60),Z386⟩,⟨Z969,Z2910,Z969,Z969⟩,⟨Z1559,Z3434,Z1559,Z1559⟩,⟨Z2051,Z3866,Z2051,Z2051⟩⟩,⟨⟨Z503,Z2647,Z503,Z503⟩,⟨(R u71 Z1163 71),(R u122 (R u92 Z3091 92) 122),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3618,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2191 u44 44) u59 59),Z3896,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2219 u105 105) u123 123),(R Z3933 u60 60),(R u65 Z21 65)⟩,⟨(R (R Z569 u28 28) u44 44),Z2678,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u71 Z1172 71),(R u57 Z3110 57),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1729,Z3645,Z1729,Z1729⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2346,(R Z4018 u26 26),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z745 71),Z2767,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u57 Z1251 57),(R (R Z3263 u123 123) u125 125),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z1839 u44 44),Z3721,(R Z1839 u44 44),(R Z1839 u44 44)⟩⟩,⟨⟨(R u71 Z327 71),Z2415,(R Z4047 u60 60),(R u71 Z327 71)⟩,⟨Z864,Z2858,Z864,Z864⟩,⟨Z1487,Z3339,Z1487,Z1487⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3803,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩,⟨⟨Z440,(R Z2565 u58 58),(R Z4159 u60 60),Z440⟩,⟨Z1054,(R u57 Z2927 57),Z1054,Z1054⟩,⟨Z1592,Z3545,Z1592,Z1592⟩,⟨Z2057,Z3876,Z2057,Z2057⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2255,(R Z3942 u26 26),(R u65 Z32 65)⟩,⟨Z631,(R u84 Z2683 84),Z631,Z631⟩,⟨Z1202,Z3158,Z1202,Z1202⟩,⟨Z1759,Z3661,Z1759,Z1759⟩⟩,⟨⟨(R Z164 u20 20),Z2376,(R Z4022 u26 26),(R Z164 u20 20)⟩,⟨Z764,Z2800,Z764,Z764⟩,⟨(R (R Z1364 u28 28) u59 59),Z3307,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨Z1849,Z3757,Z1849,Z1849⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z2458 u44 44) u64 64),(R Z4076 u60 60),(R u7 Z339 7)⟩,⟨(R u84 Z902 84),(R Z2880 u64 64),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z3384,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3829,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨Z472,(R Z2615 u59 59),Z472,Z472⟩,⟨Z1109,(R u122 (R u121 Z2974 121) 122),Z1109,Z1109⟩,⟨Z1606,Z3575,Z1606,Z1606⟩,⟨Z2117,Z3880,Z2117,Z2117⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2273,Z3965,(R u65 Z65 65)⟩,⟨(R Z699 u94 94),(R u84 Z2692 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u84 Z1215 84),(R (R Z3179 u58 58) u64 64),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1788,Z3670,Z1788,Z1788⟩⟩,⟨⟨(R Z272 u5 5),Z2389,(R Z4026 u26 26),(R Z272 u5 5)⟩,⟨Z777,Z2815,Z777,Z777⟩,⟨(R u92 (R u84 Z1429 84) 92),Z3318,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z1870,Z3761,Z1870,Z1870⟩⟩,⟨⟨Z360,Z2485,(R Z4111 u60 60),Z360⟩,⟨Z935,Z2907,Z935,Z935⟩,⟨Z1553,Z3399,Z1553,Z1553⟩,⟨Z2028,Z3841,Z2028,Z2028⟩⟩,⟨⟨Z493,(R Z2643 u113 113),Z493,Z493⟩,⟨(R Z1128 u94 94),(R u122 (R u121 Z2979 121) 122),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),Z3615,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2141 u44 44) u58 58),Z3884,(R (R Z2141 u44 44) u58 58),(R (R Z2141 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2329,Z4002,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z704 u94 94),(R (R Z2748 u113 113) u125 125),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1224,Z3257,Z1224,Z1224⟩,⟨Z1814,Z3713,Z1814,Z1814⟩⟩,⟨⟨Z290,Z2408,(R Z4030 u26 26),Z290⟩,⟨(R u1 Z823 1),Z2837,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z3325,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u101 Z1932 101),Z3776,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R u65 Z415 65),(R u57 Z2493 57),(R Z4137 u60 60),(R u65 Z415 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z2911,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1560,Z3439,Z1560,Z1560⟩,⟨Z2053,Z3868,Z2053,Z2053⟩⟩,⟨⟨Z540,Z2648,Z540,Z540⟩,⟨(R u71 Z1165 71),(R u122 (R u92 Z3094 92) 122),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3619,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2193 u44 44) u59 59),(R Z3903 u26 26),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2220 u105 105) u123 123),(R Z3934 u60 60),(R u65 Z23 65)⟩,⟨(R (R Z571 u28 28) u44 44),Z2679,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u71 Z1175 71),(R u57 Z3111 57),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1735,Z3652,Z1735,Z1735⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2348,(R Z4019 u26 26),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z749 71),Z2783,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u122 (R u92 Z1329 92) 122),Z3295,(R u122 (R u92 Z1329 92) 122),(R u122 (R u92 Z1329 92) 122)⟩,⟨(R Z1840 u44 44),Z3722,(R Z1840 u44 44),(R Z1840 u44 44)⟩⟩,⟨⟨(R u71 Z328 71),Z2418,(R Z4062 u60 60),(R u71 Z328 71)⟩,⟨(R (R Z885 u20 20) u26 26),Z2859,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z3351,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z3824,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩,⟨⟨Z444,(R Z2567 u58 58),(R Z4162 u60 60),Z444⟩,⟨Z1058,(R u57 Z2928 57),Z1058,Z1058⟩,⟨Z1594,Z3550,Z1594,Z1594⟩,⟨(R u57 Z2067 57),Z3877,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2257,Z3951,(R u65 Z33 65)⟩,⟨Z635,(R u84 Z2688 84),Z635,Z635⟩,⟨(R Z1205 u20 20),(R u30 Z3167 30),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1763,Z3663,Z1763,Z1763⟩⟩,⟨⟨(R u84 Z179 84),Z2382,(R Z4023 u26 26),(R u84 Z179 84)⟩,⟨Z768,Z2806,Z768,Z768⟩,⟨(R (R Z1365 u28 28) u59 59),Z3312,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨Z1865,Z3758,Z1865,Z1865⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z2461 u44 44) u64 64),Z4086,(R u7 Z340 7)⟩,⟨(R u84 Z903 84),(R Z2881 u64 64),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u30 Z1504 30),Z3385,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3830,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨Z473,(R Z2618 u59 59),Z473,Z473⟩,⟨Z1112,(R u122 (R u121 Z2975 121) 122),Z1112,Z1112⟩,⟨(R u30 Z1608 30),Z3577,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2135,Z3881,Z2135,Z2135⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2275,Z3971,(R u65 Z71 65)⟩,⟨(R Z701 u94 94),(R u84 Z2693 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u84 Z1220 84),Z3211,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1791,Z3707,Z1791,Z1791⟩⟩,⟨⟨Z285,Z2392,(R Z4027 u26 26),Z285⟩,⟨Z778,Z2832,Z778,Z778⟩,⟨(R u92 (R u84 Z1431 84) 92),Z3319,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3762,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u71 Z365 71),Z2486,Z4115,(R u71 Z365 71)⟩,⟨(R Z940 u20 20),Z2908,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1554,Z3432,Z1554,Z1554⟩,⟨Z2031,Z3854,Z2031,Z2031⟩⟩,⟨⟨Z496,(R (R Z2644 u113 113) u123 123),Z496,Z496⟩,⟨(R u7 Z1135 7),(R u122 (R u121 Z2981 121) 122),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3616,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2143 u44 44) u58 58),Z3885,(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2335,Z4008,(R u7 (R u1 Z100 1) 7)⟩,⟨Z705,Z2753,Z705,Z705⟩,⟨(R u84 Z1227 84),(R (R Z3258 u123 123) u125 125),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1817,Z3716,Z1817,Z1817⟩⟩,⟨⟨Z293,Z2409,(R (R Z4031 u26 26) u60 60),Z293⟩,⟨(R u1 Z827 1),Z2839,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z3328,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u101 Z1934 101),Z3778,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u65 Z418 65),(R u57 Z2497 57),(R Z4144 u60 60),(R u65 Z418 65)⟩,⟨(R u84 Z1019 84),(R u57 Z2924 57),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1566,Z3495,Z1566,Z1566⟩,⟨Z2054,Z3873,Z2054,Z2054⟩⟩,⟨⟨Z544,Z2650,Z544,Z544⟩,⟨(R u71 Z1167 71),(R u92 Z3096 92),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1712,Z3620,Z1712,Z1712⟩,⟨(R (R Z2194 u44 44) u59 59),(R Z3904 u26 26),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2209446 ok2209446)
