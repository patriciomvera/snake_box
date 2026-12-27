import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1788126 : Store4 := (node (node (node (node (node (lf 548869) (lf 8560226109437932765320) (lf 140203773452463) (lf 10470227992)) (node (lf 1261021641035644936) (lf 46734814781461) (lf 17114816747) (lf 116560715481146)) (node (lf 1333088032240467976) (lf 12839366271999406669900) (lf 3293455) (lf 139653278580836)) (node (lf 16979959965) (lf 13208400242012121219110) (lf 3277151) (lf 16979959965))) (node (node (lf 13422952585) (lf 5436448837) (lf 9445818464107209818288) (lf 1277992)) (node (lf 4228128799) (lf 122610110881943) (lf 14093884496544902398014) (lf 14362001475)) (node (lf 12819226791) (lf 53332690001951) (lf 3227943) (lf 12819226791)) (node (lf 175926223028272) (lf 136905372803301) (lf 3424615) (lf 175926223028272))) (node (node (lf 5436219409) (lf 778319) (lf 16779067602) (lf 17046929534)) (node (lf 53328528744465) (lf 123709622493385) (lf 141304359002337) (lf 14362001487)) (node (lf 12349374612) (lf 1585320401457250336) (lf 3506497) (lf 12349374612)) (node (lf 97926681079912863791333380) (lf 1941613) (lf 3375481) (lf 97926681079912863791333380))) (node (node (lf 14295441557) (lf 132505178579145) (lf 140754200363224) (lf 12483657786)) (node (lf 55528088969221) (lf 6241869907) (lf 3195139) (lf 139652204838996)) (node (lf 11585104751532957909034) (lf 128658297356515) (lf 3293515) (lf 11585104751532957909034)) (node (lf 126458200178887) (lf 139104127590605) (lf 3359103) (lf 126458200178887)))) (node (node (node (lf 73735) (lf 876621) (lf 62129856946257) (lf 10201096216)) (node (lf 6789122479188201341064) (lf 1531274456545656852) (lf 2072701) (lf 138550948364346)) (node (lf 1342130966160039970) (lf 123709890928845) (lf 3375385) (lf 136355548954736)) (node (lf 35738356244511) (lf 131407277777063) (lf 3408225) (lf 35738356244511))) (node (node (lf 647185) (lf 7315497029) (lf 974947) (lf 1278019)) (node (lf 6375858207) (lf 999917878962077846) (lf 141304358985919) (lf 16643981379)) (node (lf 35737416622121) (lf 105784551419033653416149022) (lf 3457321) (lf 35737416622121)) (node (lf 175926222913568) (lf 1080992019110461640) (lf 3342701) (lf 175926222913568))) (node (node (lf 11879587985) (lf 1827023) (lf 8523800679) (lf 13422362664)) (node (lf 123705863954589) (lf 119311307448473) (lf 141304358904033) (lf 16107044943)) (node (lf 104465954029718) (lf 9445746397716005191840) (lf 3195205) (lf 104465954029718)) (node (lf 125908377247941) (lf 68727060930661) (lf 3473785) (lf 125908377247941))) (node (node (lf 1252047977422446598) (lf 8855446076609906966728) (lf 2056315) (lf 1409103)) (node (lf 1368103) (lf 14832853203) (lf 3326211) (lf 131955757547606)) (node (lf 12819325099) (lf 1603340847750594596) (lf 3391829) (lf 12819325099)) (node (lf 1477224663142154308) (lf 69826572574767) (lf 10200743943) (lf 1477224663142154308)))) (node (node (node (lf 1122313) (lf 1695949) (lf 1657386792662171728) (lf 117657945423896)) (node (lf 7969822190145161560200) (lf 972894631594852500) (lf 208915598884956) (lf 117660629778496)) (node (lf 4228259887) (lf 123709890863261) (lf 3490073) (lf 139654620758136)) (node (lf 11732696719070832476190) (lf 1071984270166769830) (lf 3514795) (lf 11732696719070832476190))) (node (node (lf 1302673) (lf 15906513101) (lf 1007699) (lf 14228357204)) (node (lf 12819095707) (lf 136903762043093) (lf 140204578824383) (lf 117661166649416)) (node (lf 62126769446929) (lf 140202833862815) (lf 3309873) (lf 62126769446929)) (node (lf 811075) (lf 7449976939) (lf 3375473) (lf 811075))) (node (node (lf 1220629) (lf 62128917192781) (lf 25233924214) (lf 14362001448)) (node (lf 123705863938193) (lf 136904298930329) (lf 141304224751841) (lf 17046683727)) (node (lf 12752044182) (lf 1859683) (lf 3408201) (lf 12752044182)) (node (lf 125358554316997) (lf 13429734148749317144652) (lf 3219847) (lf 125358554316997))) (node (node (lf 14429659287) (lf 6107619411) (lf 8389615675) (lf 15033794656)) (node (lf 10847144907794593103878) (lf 9224371956933029675162) (lf 3514795) (lf 125359358771296)) (node (lf 2072763) (lf 128108474179749) (lf 3359063) (lf 2072763)) (node (lf 114912455614661) (lf 110621361578709332567638062) (lf 12482723847) (lf 114912455614661)))) (node (node (node (lf 79791760533807327459983364) (lf 1925327) (lf 141303419363565) (lf 131951596797976)) (node (lf 981886983952629915) (lf 12618104422856248672326) (lf 2089087) (lf 131954281152576)) (node (lf 7449468967) (lf 1826911) (lf 3178785) (lf 7449468967)) (node (lf 17114325151) (lf 128108608659657) (lf 3424613) (lf 17114325151))) (node (node (lf 2214731785) (lf 15906611405) (lf 13651140118577370775602) (lf 15436316774)) (node (lf 1318945) (lf 123709622509721) (lf 1153061708313116862) (lf 136352864600136)) (node (lf 3959840803) (lf 1843297) (lf 3375425) (lf 3959840803)) (node (lf 55530236715013) (lf 7449960491) (lf 3482023) (lf 55530236715013))) (node (node (lf 14295441557) (lf 62128917192721) (lf 3080313) (lf 16107044904)) (node (lf 8265006124671490523280) (lf 9150562459341049888920) (lf 141303956119745) (lf 126458065109076)) (node (lf 16711622809) (lf 7181492323) (lf 3162443) (lf 16711622809)) (node (lf 98531217821735768159698950) (lf 139104396091621) (lf 3441021) (lf 98531217821735768159698950))) (node (node (lf 1253401) (lf 14698602707) (lf 8255266875) (lf 16644407416)) (node (lf 22542605918217) (lf 68725718605909) (lf 3162383) (lf 139653010145376)) (node (lf 2072769) (lf 1044961022799544484) (lf 3490135) (lf 2072769)) (node (lf 128107668906181) (lf 140203907735783) (lf 15301640199) (lf 128107668906181))))) (node (node (node (node (lf 1161964990027055108) (lf 8560262138234951729288) (lf 8855513644349823500462) (lf 10200875032)) (node (lf 1261025489527685128) (lf 1531274456545771588) (lf 17114816731) (lf 123157785346106)) (node (lf 1333091880732508168) (lf 12839492374438441861196) (lf 3326223) (lf 136354877866086)) (node (lf 1135012671697289372) (lf 13208400238163494748198) (lf 3318163) (lf 1135012671697289372))) (node (node (lf 13423018121) (lf 6241787981) (lf 9445818464106941382832) (lf 1409180)) (node (lf 6375612447) (lf 999917878962176198) (lf 14093884496544365527102) (lf 15033172035)) (node (lf 16040452263) (lf 69825498701855) (lf 3375401) (lf 16040452263)) (node (lf 175926223028256) (lf 132506789388489) (lf 3457383) (lf 175926223028256))) (node (node (lf 10805715081) (lf 909391) (lf 8523817079) (lf 1409064)) (node (lf 53330676293657) (lf 136904298930389) (lf 141304358969585) (lf 15033172047)) (node (lf 12819308711) (lf 1585320401323032608) (lf 3522881) (lf 12819308711)) (node (lf 117111747322053) (lf 62129722712165) (lf 3408249) (lf 117111747322053))) (node (node (lf 14295474325) (lf 132506252353741) (lf 140754200363192) (lf 12886310976)) (node (lf 1315106069256880132) (lf 6241869851) (lf 3227907) (lf 123159664394326)) (node (lf 11585104751532957909018) (lf 1876069) (lf 3342667) (lf 11585104751532957909018)) (node (lf 1646665) (lf 1957999) (lf 3383707) (lf 1646665)))) (node (node (node (lf 188423) (lf 745551) (lf 62129856946225) (lf 109961363914776)) (node (lf 7969822190145161576596) (lf 119311307415701) (lf 68727732019293) (lf 109964048269376)) (node (lf 102266259734699) (lf 139103322218709) (lf 3408153) (lf 138554572243056)) (node (lf 69823350956091) (lf 1071984270166999238) (lf 3440993) (lf 69823350956091))) (node (node (lf 647199) (lf 7315628109) (lf 974931) (lf 13423050824)) (node (lf 10805829783) (lf 999917328870719638) (lf 141304358887615) (lf 16912449603)) (node (lf 62126769446959) (lf 105785658223678075989245982) (lf 3522857) (lf 62126769446959)) (node (lf 565315) (lf 1117020816129425608) (lf 3211631) (lf 565315))) (node (node (lf 7674638256168252833928) (lf 1958095) (lf 8523800663) (lf 647208)) (node (lf 123705863954585) (lf 136903762026649) (lf 141304358904001) (lf 16643981391)) (node (lf 12752191654) (lf 9445746397716005126304) (lf 3227975) (lf 12752191654)) (node (lf 116561924391109) (lf 62129722662989) (lf 3506553) (lf 116561924391109))) (node (node (lf 1253527) (lf 1728595) (lf 8523849851) (lf 1695916)) (node (lf 56627600613411) (lf 16846135515) (lf 3350935) (lf 136353804124246)) (node (lf 16845889723) (lf 1603336999258325028) (lf 3424597) (lf 16845889723)) (node (lf 1477220814650114056) (lf 69826438324327) (lf 1277959) (lf 1477220814650114056)))) (node (node (node (lf 22541666164741) (lf 1794253) (lf 1657386792662171696) (lf 123155503644696)) (node (lf 155037179559963) (lf 990909030104334484) (lf 208915598770268) (lf 123158187999296)) (node (lf 7449485359) (lf 139103053717709) (lf 3522841) (lf 139654889193596)) (node (lf 17114341567) (lf 1071983720075411622) (lf 3539297) (lf 17114341567))) (node (node (lf 1433745) (lf 14832738501) (lf 811091) (lf 14362574934)) (node (lf 12819095703) (lf 119311441764505) (lf 1153061709118554334) (lf 123158724870216)) (node (lf 11216124826914795094032) (lf 140202699612375) (lf 3359035) (lf 11216124826914795094032)) (node (lf 1613893) (lf 7315742819) (lf 3408241) (lf 1613893))) (node (node (lf 46730922074117) (lf 62128917192777) (lf 25233924214) (lf 15033172008)) (node (lf 123705863905425) (lf 136903761928345) (lf 141304224751809) (lf 117661971955796)) (node (lf 1581241) (lf 6913040483) (lf 3424585) (lf 1581241)) (node (lf 1630279) (lf 132507057873125) (lf 3375485) (lf 1630279))) (node (node (lf 1302679) (lf 14430150867) (lf 8523833451) (lf 15302230116)) (node (lf 15503581351) (lf 1810525) (lf 3547567) (lf 131956428636256)) (node (lf 12550774941) (lf 130307497435301) (lf 3408215) (lf 12550774941)) (node (lf 119310502125765) (lf 110621361574202983892762670) (lf 14227767303) (lf 119310502125765)))) (node (node (node (lf 79791760605864921497911300) (lf 1925339) (lf 9445818464107210014928) (lf 136349643374616)) (node (lf 10805813403) (lf 12618104422856248672278) (lf 69826975096895) (lf 138551351017536)) (node (lf 7449600047) (lf 53332690034775) (lf 3195173) (lf 7449600047)) (node (lf 9371810785588751483038) (lf 136905372803303) (lf 3457381) (lf 9371810785588751483038))) (node (node (lf 5435957257) (lf 8707854109071898083468) (lf 2056419) (lf 16107405424)) (node (lf 35736342749209) (lf 136903762043081) (lf 1148555359906676926) (lf 138551887888456)) (node (lf 1515685) (lf 53332690051153) (lf 3408193) (lf 1515685)) (node (lf 55531042086981) (lf 16040960235) (lf 3359091) (lf 55531042086981))) (node (node (lf 1286293) (lf 101553310987325458780586000) (lf 141303956185305) (lf 16643981352)) (node (lf 2617548835) (lf 9150593986187843141784) (lf 9482770506747171569856) (lf 131955623329876)) (node (lf 16711688377) (lf 15504023779) (lf 3195211) (lf 16711688377)) (node (lf 127008023060679) (lf 132507057823949) (lf 3473789) (lf 127008023060679))) (node (node (lf 18143619768341) (lf 1761491) (lf 17114833147) (lf 16912842876)) (node (lf 26940786647049) (lf 68725987057749) (lf 3211535) (lf 131956697071716)) (node (lf 1417373) (lf 1062975421309026468) (lf 3178845) (lf 1417373)) (node (lf 119310502109321) (lf 132507192058031) (lf 16107044871) (lf 119310502109321))))) (node (node (node (node (lf 1409359877) (lf 8560262142083443769480) (lf 9372026984762365821102) (lf 11543969816)) (node (lf 1261025489527668744) (lf 1531274456545771540) (lf 17114816699) (lf 125356808634426)) (node (lf 1333091880732491784) (lf 123709890978005) (lf 3227925) (lf 138553901154406)) (node (lf 1564735) (lf 13208400242012120989734) (lf 3342687) (lf 1564735))) (node (node (lf 112711552966797) (lf 7315529805) (lf 9445818463007429755056) (lf 12483526714)) (node (lf 4228112407) (lf 999917878962176150) (lf 14093884494345342271550) (lf 15301640259)) (node (lf 16040583343) (lf 69825364451415) (lf 3408169) (lf 16040583343)) (node (lf 1441187619047604256) (lf 136904835899593) (lf 3506535) (lf 1441187619047604256))) (node (node (lf 11879456905) (lf 1712335) (lf 8121147495) (lf 12482723880)) (node (lf 53330676293649) (lf 123709622493337) (lf 141304358969569) (lf 15301640271)) (node (lf 12819308695) (lf 9445746397716005191888) (lf 3547567) (lf 12819308695)) (node (lf 125907840344261) (lf 68727060930667) (lf 3424633) (lf 125907840344261))) (node (node (lf 1237015) (lf 132506252353737) (lf 140754200232120) (lf 1409091)) (node (lf 15369347237) (lf 6376087579) (lf 3252619) (lf 125358687682646)) (node (lf 11585104751532957843482) (lf 59930162274341) (lf 3178833) (lf 11585104751532957843482)) (node (lf 44535120453701) (lf 69826572574827) (lf 3441023) (lf 44535120453701)))) (node (node (node (lf 319495) (lf 876623) (lf 62129856716849) (lf 10201194520)) (node (lf 7969822186296669536392) (lf 990910679573217476) (lf 1711436586065690716) (lf 12885549120)) (node (lf 11879686309) (lf 123709890928797) (lf 3424537) (lf 139654083887216)) (node (lf 69823350956079) (lf 1071984270166999206) (lf 3473761) (lf 69823350956079))) (node (node (lf 647215) (lf 14027432133) (lf 974899) (lf 1278031)) (node (lf 12819112095) (lf 123709622509781) (lf 141304358756543) (lf 13422420040)) (node (lf 35737416572945) (lf 140202833862875) (lf 3195179) (lf 35737416572945)) (node (lf 581699) (lf 1117024664621465800) (lf 3285391) (lf 581699))) (node (node (lf 1237141) (lf 1712209) (lf 7986798679) (lf 1695784)) (node (lf 88521223381137) (lf 136904298930377) (lf 141304358772929) (lf 16644694136)) (node (lf 12752191638) (lf 9445746397715736690848) (lf 3342663) (lf 12752191638)) (node (lf 125358017413317) (lf 68727060930637) (lf 3539321) (lf 125358017413317))) (node (node (lf 14429659287) (lf 5839167571) (lf 8389615723) (lf 14228488276)) (node (lf 56628003282983) (lf 14832853147) (lf 3449251) (lf 138552827412566)) (node (lf 1532077) (lf 1603340847750348836) (lf 3473749) (lf 1532077)) (node (lf 1477224663142154248) (lf 69826438291503) (lf 327687) (lf 1477224663142154248)))) (node (node (node (lf 22541666230281) (lf 1925325) (lf 1657386792661942320) (lf 125354526933016)) (node (lf 10671595675) (lf 990910679573102740) (lf 17249050845) (lf 125357211287616)) (node (lf 7449468971) (lf 121510330736797) (lf 3195163) (lf 7449468971)) (node (lf 17114325179) (lf 132506789404901) (lf 3375461) (lf 17114325179))) (node (node (lf 113261375897744) (lf 15906480325) (lf 811059) (lf 15033663584)) (node (lf 14966579351) (lf 123709622509769) (lf 1153061709118554302) (lf 125357748158536)) (node (lf 132503030849709) (lf 8265145767599913156766) (lf 3277119) (lf 132503030849709)) (node (lf 46734412161093) (lf 7315742763) (lf 3441009) (lf 46734412161093))) (node (node (lf 151738241949700) (lf 53331750363153) (lf 25233924214) (lf 15301640232)) (node (lf 8265006124671624773784) (lf 9150593986187843240136) (lf 141303956250849) (lf 123159530176596)) (node (lf 1515673) (lf 7181475939) (lf 3457353) (lf 1515673)) (node (lf 56630687899719) (lf 139104127639781) (lf 3391869) (lf 56630687899719))) (node (node (lf 1761431) (lf 14698586323) (lf 8523833435) (lf 15436447846)) (node (lf 15436464295) (lf 53332555817045) (lf 3178761) (lf 136354475212896)) (node (lf 1581229) (lf 1062977070778040516) (lf 3424599) (lf 1581229)) (node (lf 119310502125705) (lf 132507192090855) (lf 14362001415) (lf 119310502125705)))) (node (node (node (lf 110511187435657) (lf 128657491869900) (lf 9445818464107210014896) (lf 138548666662936)) (node (lf 14832345243) (lf 12618104419007622332438) (lf 14093884496544902529118) (lf 139650862661696)) (node (lf 12819243183) (lf 69825498701915) (lf 3227941) (lf 12819243183)) (node (lf 1581121) (lf 132506789404873) (lf 3506533) (lf 1581121))) (node (node (lf 3288604689) (lf 663631) (lf 2056403) (lf 16644276344)) (node (lf 53330676293663) (lf 119311441666201) (lf 141304359002361) (lf 139651399532616)) (node (lf 1515669) (lf 1585320401457348688) (lf 3440961) (lf 1515669)) (node (lf 55531042021381) (lf 16040943843) (lf 3391859) (lf 55531042021381))) (node (node (lf 1745045) (lf 101553901283135817486237712) (lf 141303956185273) (lf 16912449576)) (node (lf 1351717) (lf 1794139) (lf 9482770506746634698944) (lf 136353669906516)) (node (lf 16711622809) (lf 15772459235) (lf 3244363) (lf 16711622809)) (node (lf 117661570236615) (lf 132507057823917) (lf 3506557) (lf 117661570236615))) (node (node (lf 18143619751945) (lf 1794259) (lf 16980599019) (lf 17047060606)) (node (lf 1333091880732508196) (lf 68725987057741) (lf 3244303) (lf 136354743648356)) (node (lf 2072749) (lf 1892455) (lf 3277149) (lf 2072749)) (node (lf 128107668906121) (lf 140203907735727) (lf 16643981319) (lf 128107668906121))))) (node (node (node (node (lf 4630814725) (lf 647245) (lf 1974385) (lf 102264782405656)) (node (lf 119307817394327) (lf 1531270608053633044) (lf 16846119099) (lf 131953878499386)) (node (lf 58827831861283) (lf 121510733455517) (lf 3277079) (lf 139653412798566)) (node (lf 35738356244527) (lf 131407277777123) (lf 3375457) (lf 35738356244527))) (node (node (lf 253969) (lf 6241755205) (lf 1007735) (lf 12886179904)) (node (lf 6375596055) (lf 972895731106496662) (lf 141304358985967) (lf 16107044931)) (node (lf 1450033) (lf 69825364418591) (lf 3424553) (lf 1450033)) (node (lf 1441187619047604256) (lf 136905372803273) (lf 3309933) (lf 1441187619047604256))) (node (node (lf 14026940553) (lf 1695943) (lf 8121147479) (lf 548904)) (node (lf 10625756950164884619280) (lf 136903762026697) (lf 141304358969537) (lf 15435874383)) (node (lf 12819161239) (lf 8302034753247350751392) (lf 3178821) (lf 12819161239)) (node (lf 125908377215173) (lf 68726792478821) (lf 3449251) (lf 125908377215173))) (node (node (lf 47830836387863) (lf 132506252353681) (lf 136904768684216) (lf 13423181896)) (node (lf 15302230181) (lf 14967087323) (lf 3285391) (lf 126458199326806)) (node (lf 11585104749883086422042) (lf 1603340847750594628) (lf 3375445) (lf 11585104749883086422042)) (node (lf 44535120437257) (lf 69826572574823) (lf 3506559) (lf 44535120437257)))) (node (node (node (lf 581639) (lf 12175328519692063703106) (lf 62129722499121) (lf 116558433779736)) (node (lf 7969822190145161576584) (lf 990910679573217428) (lf 208915598884972) (lf 116561118134336)) (node (lf 11611185293) (lf 139103322218701) (lf 3473689) (lf 138555109113976)) (node (lf 69823350956063) (lf 1044962122311188646) (lf 3490145) (lf 69823350956063))) (node (node (lf 9961593105864873607174) (lf 14832771277) (lf 1007715) (lf 1695900)) (node (lf 14966595743) (lf 119311441764553) (lf 140204578824415) (lf 116561655005256)) (node (lf 62126769446953) (lf 140202833862871) (lf 3178801) (lf 62126769446953)) (node (lf 680003) (lf 1925227) (lf 3309935) (lf 680003))) (node (node (lf 115459056910484) (lf 62127843418185) (lf 2039929) (lf 14227767336)) (node (lf 123705863938201) (lf 123709622395033) (lf 141304224751857) (lf 16912449615)) (node (lf 12349390998) (lf 9445746396616225063072) (lf 3375433) (lf 12349390998)) (node (lf 125358554284229) (lf 68726792429645) (lf 3187075) (lf 125358554284229))) (node (node (lf 10671562903) (lf 6107603027) (lf 8389615707) (lf 14362706006)) (node (lf 10846892702916925472774) (lf 14967070931) (lf 3482023) (lf 139652339056726)) (node (lf 1532061) (lf 125909316706469) (lf 3490133) (lf 1532061)) (node (lf 1477224663142137864) (lf 110620845065368920025317422) (lf 1409031) (lf 1477224663142137864)))) (node (node (node (lf 40134926082057) (lf 1794255) (lf 1657386792527724592) (lf 126454038577176)) (node (lf 14698127515) (lf 1761367) (lf 1153060609606910172) (lf 126456722931776)) (node (lf 4228243495) (lf 9298167940976811278492) (lf 3277083) (lf 4228243495)) (node (lf 17114325167) (lf 136904835916005) (lf 3391845) (lf 17114325167))) (node (node (lf 1187857) (lf 13758931085) (lf 679987) (lf 15302099044)) (node (lf 14966841503) (lf 136904298930391) (lf 1153061709118423230) (lf 131954818023496)) (node (lf 132503030833297) (lf 9371954918371161129118) (lf 3350935) (lf 132503030833297)) (node (lf 55531042054213) (lf 7449960547) (lf 3457393) (lf 55531042054213))) (node (node (lf 1253525) (lf 62127843385361) (lf 25233924214) (lf 15435874344)) (node (lf 8265006124671624773776) (lf 8265118743802991411352) (lf 141303956250817) (lf 125358553464916)) (node (lf 2039993) (lf 6778806307) (lf 3490121) (lf 2039993)) (node (lf 98531217785703672605851654) (lf 130307900350637) (lf 3416479) (lf 98531217785703672605851654))) (node (node (lf 14429708439) (lf 1745107) (lf 8523833403) (lf 16107536496)) (node (lf 26940786663461) (lf 68725987057755) (lf 3227913) (lf 138553498501216)) (node (lf 1581213) (lf 1062977070778040484) (lf 3473751) (lf 1581213)) (node (lf 128106595147913) (lf 140203907735787) (lf 15033171975) (lf 128106595147913)))) (node (node (node (lf 10201727113) (lf 1679437) (lf 8892402629997261095088) (lf 139648178307096)) (node (lf 2214846487) (lf 12618104422856248573974) (lf 14093884496544902529086) (lf 14227767363)) (node (lf 12819226795) (lf 69825498701911) (lf 3211559) (lf 12819226795)) (node (lf 35738356162593) (lf 136904835915977) (lf 3359079) (lf 35738356162593))) (node (node (lf 5436088337) (lf 647239) (lf 1859795) (lf 16912711804)) (node (lf 35736342700049) (lf 136903762043033) (lf 141304359002353) (lf 14227767375)) (node (lf 1351829) (lf 1585320401457348640) (lf 3473729) (lf 1351829)) (node (lf 97926090784102505085681668) (lf 9224444023324234498218) (lf 3252619) (lf 97926090784102505085681668))) (node (node (lf 10537345173) (lf 101553901350691461298487312) (lf 141303956054201) (lf 17046683688)) (node (lf 55528088969251) (lf 6376104027) (lf 3187075) (lf 138552693194836)) (node (lf 136902151184537) (lf 15772475619) (lf 3260747) (lf 136902151184537)) (node (lf 126457663258823) (lf 132507057627309) (lf 3539325) (lf 126457663258823))) (node (node (lf 1261025489527685140) (lf 1744981) (lf 16980599003) (lf 12482895930)) (node (lf 10920688686960707141640) (lf 68725718556749) (lf 3260687) (lf 138553766936676)) (node (lf 2072733) (lf 13208400242012121219142) (lf 3342685) (lf 2072733)) (node (lf 8560262142083443769540) (lf 140203773485287) (lf 16912449543) (lf 8560262142083443769540))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32606880c90069 0x34627c85cf0a5d 0x14be2ea85d70b85 0x1c5e247871588a6) (w 0x157238cc471091d 0xc10784e30b7e 0x1c762eb85688e37 0x118a38fc4f30a85)) (q (w 0x16e42cd472182ae 0xc27284e28e47 0x13842e884fa89c7 0x14f2272c003005e) (w 0x1c9e2e287258b8e 0x502394c4570346 0x1340a7472b81ce 0x1cbe2f1859e8e5b))) (q (q (w 0x1cc60aa806b029d 0x1192399c2670695 0x1cde0ac87358596 0x14ec39cc5d70ba9) (w 0x30c0d184910e77 0x13c6278856e8e7b 0xf761ee80e506ed 0x140a2b7c4f30b99)) (q (w 0x1534275c02f09d6 0x15362dd84388a07 0xa3a069c0d30069 0x1cfe02c85bb84ee) (w 0x14e23a0c2730545 0x9d422047438bc6 0x17942e385748e8b 0x119a3a4c29b0e8f)))) (q (q (q (w 0x9dc220474b82ae 0x1d3e39785c08e9b 0x17823a8c5c70b89 0x1ac0a647538bc6) (w 0x16862e385a08eab 0x11022f0c7430bc1 0x1d4c2d8474386de 0x16ce39c85b28eaf)) (q (w 0x16223acc273054d 0x17562ea875b8bae 0xb2c233475d867e 0xdc4148475f82ba) (w 0x16442c7476188b6 0x6a23b1c5410b1f 0xe5c231473b8e76 0x1d9e1d084628ecb))) (q (q (w 0xa3a3b4c3a108c1 0x17442ad476b861a 0x1db6017820f09f6 0x11923b7c5e30b61) (w 0x1d4c2c347718562 0x5023bac49d0ee7 0x48407a477780ae 0x11823bcc14f029a)) (q (w 0x55c232477b872e 0xb4c15e86ea8efb 0x16662e385988eff 0xa323c0c277009d) (w 0x17442964783887e 0x1e161d284668a5b 0x1e023adc75b0ad1 0x174428a478780ba))))) (q (q (q (q (w 0x150c2b784528a2b 0x15be39381a68a87 0xa1a3c4c2d30f09 0x13b42c5478b84da) (w 0x1e36169846689db 0xd22cbc5d70b2d 0x47608e878f815a 0x1e462cd85b90ad9)) (q (w 0x176a3c9c35306d5 0x10c424847958b72 0x1e6623884908f2f 0xa423cdc5430351) (w 0x1c9c0d4479d84ee 0x1e7e0ed82a68e4f 0x166c22984ef0b91 0x125e23d84968f43))) (q (q (w 0xdd23d1c1990299 0x1dbc2cf47a586b6 0x1dbe17d83428b3f 0x1e4a3d3c7530ba5) (w 0x111c22a47938f42 0x1ea60c281a48f43 0x12823d5c1950299 0x10f415247ad863e)) (q (w 0x1ec619784b68f5f 0x15aa3d9c55b041d 0x1ed62ec856b8b8e 0x128a3dbc47702c1) (w 0x7a2251c4a5084e 0xa6a01dc1eb0076 0xedc1b344a584da 0xc406c43b78762)))) (q (q (q (w 0x11ac24740d581aa 0x1ee61a9836881b3 0x1eee1f3831f0945 0x137e26f8559041d) (w 0xa922acc44308a5 0x10ec25a406d80da 0x1efe0c9838b0f7b 0xf4e1e9835d06e9)) (q (w 0xa4a3e0c0b90345 0x12401a47c380ba 0x14bc24740af815e 0x13fc2d685348f8b) (w 0x15c23e3c02f0322 0x1cec24745718bc6 0x1c40a747c98186 0x32e06580d28f97))) (q (q (w 0x1442069c7250a19 0x157a288c5cb0b22 0x15f4273c20f09ce 0x1f3622284568abf) (w 0x1f3e0ac82d108c9 0x11923e8c0170109 0x1c40a647d3857e 0x1f5e0db82888fab)) (q (w 0x6a23ecc1b70f15 0x10cc14347db825e 0x30c03f47dd86d6 0x1f861a983668fbf) (w 0x11ec3f1c17f0c81 0x14a42dc850e8fcb 0x15762ae820e8fcf 0xd0a3f4c075029d)))))) (q (q (q (q (q (w 0x5c08247eb84a6 0x1c9639285268fdb 0x6a43b1c7630685 0x1c9e39384588fdf) (w 0x412293c5c70a4d 0x173c27c47f18e4a 0x14a23f9c02f0aca 0xe7c23044ef89de)) (q (w 0x1fd61a9837e8a53 0xba3fbc1570299 0x13cc28944fb89f6 0x144e02e828e89e7) (w 0x123a286c5c70a19 0x1e542cd47f98792 0xba3cac3670b37 0x7541c140d181a2))) (q (q (w 0x1ff62d984168ff7 0xadc23247ff891e 0x200e3da82849003 0x20160d983c106f5) (w 0x53a3f0c1b70fc1 0x10c4142480781d2 0x202e17d82849013 0x203640587b50921)) (q (w 0x203e1e487c508b1 0x53c0a681210f1d 0xc3416082948f1f 0x20c06981a89023) (w 0x11941d384dc81a7 0x158c107481388ce 0x148e39785228ac7 0xa9c1548279066d)))) (q (q (q (w 0x13b62768574902b 0x7a414c85710a9d 0x205e1fc838a8aeb 0xa7227bc5bf09ed) (w 0x171c2da481980ca 0x11ac250481b8b8a 0x207e1ad8816903b 0x110c410c7150921)) (q (w 0xe8c1ba482388d6 0x209e136829c904b 0x1244414c4310505 0x175c2ec85691057) (w 0x15a62e285c30b8e 0x171612582450845 0x23a416c5710b81 0x66401a482f80e2))) (q (q (w 0x19414d4831832e 0xba417382a29067 0x8e41dd821c85d3 0xdaa41ac423084a) (w 0x12da140c4330502 0x1ebe19782b50f5e 0x20de1ce83f90845 0x1ef61fc87bd102d)) (q (w 0x146a27fc5ad09fd 0x11ac248451b8ba2 0x20e61ff84b48b5b 0x146627c85cf0a31) (w 0x79619e81e50531 0x1db228cc519005d 0x1082192c327064a 0x12d241dc22f0472))))) (q (q (q (q (w 0x1c4154483d87ee 0x200e4018490907f 0x1702420c0770299 0x9941a348438ea6) (w 0x17442d54347859e 0x156e10783ef0ab6 0x59a2d5c1b30505 0x4d401a48458126)) (q (w 0x178c2a64135826e 0x153603a814c826f 0x47238ac7150919 0x178c29940498092) (w 0x14ce17d8714823b 0xa2f1c1b703d5 0x13fc01744e189c2 0x1c560ed838a89ff))) (q (q (w 0xf9c423c3530701 0xcd612483349093 0xcda202c24b0809 0x92c20143378492) (w 0x91612282688497 0x1a2057c249015d 0x8f412f40698016 0x96e11e825a8493)) (q (w 0x7620ebc00f03ad 0x2400c41d9801e 0x6e004801a8033 0xca20dfc1ab037d) (w 0x904195425f8482 0xca612183f284d3 0x702195c24307dd 0x8f412e41c18356)))) (q (q (q (w 0xfbe12183f084bb 0x3c2077c00d01dd 0x90c2ad40f1801a 0xfce2e2883487e3) (w 0xba001c4e90005 0x13e4017440389fa 0xbe280802e89d3 0x10e2107c561041d)) (q (w 0x16e42aa44398b7a 0x13f62dc85a289f3 0x155a280c5b90b6d 0x16442bc45558b22) (w 0x10e62eb84388aaf 0x14aa2a9c5c70aa5 0x173c274452b8a8a 0x15162e8854889d3))) (q (q (w 0x1eca270c5d109c1 0x16fc2a545498ba2 0x14162df85048a97 0x148228ec5bf0a39) (w 0x160c01745218b7e 0x83e2c1820e805f 0x75a001c5370005 0x6b40ec41d7835a)) (q (w 0x75e11f81d683b3 0x77a0ecc23f03b1 0x91c0ee41df848e 0x78612381e083bb) (w 0x91e32a83c90cb1 0x8e611c82350525 0xefa29bc35d0881 0x16121dfc3ff06be))))))) (q (q (q (q (q (q (w 0xb7c12f803d09d6 0x68c0d084910146 0x1d4c38f8739103a 0x11ac2e085cd0b86) (w 0x4ac1e2876c8ab7 0x192c32384e48ac3 0xffe1ff838a8af3 0x72a2c1c39b08c1)) (q (w 0x16161bc8377046a 0x140e11f850303b1 0x133c2c8c39b08c5 0x946128876c8b47) (w 0x1db2172c2e50125 0xe0a2dbc31d0646 0xf9c24f45b986a6 0xe7c23345bd8892))) (q (q (w 0x1eb22e2c2bb0b7f 0x74c0f445c78896 0xf8c1ba838b0366 0x140420b84150782) (w 0x110220bc35b09f2 0x1d8c0d245cf84f6 0x17460bf8600834b 0x175e0d085e10b79)) (q (w 0x104a3b1c4770316 0xa623d6c3c107c6 0x10123a3c49d0e8e 0xe3e1c5838f0246) (w 0x119a202c27b0f3d 0x16f23cfc3a50576 0x112c31947b388ee 0x212e0be80e6906b)))) (q (q (q (w 0x21361ad839706ed 0xa8a427c17f0c4d 0x1fda428c077066e 0x5fc312485380ea) (w 0x215e061863490ab 0x53c02880650101 0x40c06e80e90282 0x5fc3114859820a)) (q (w 0x171a42ec17d10b7 0x216242fc4770316 0x213a430c52b09e6 0x165c2a8417982f2) (w 0x97426f8564909f 0x6340c7840289bf 0x214642882a690c7 0x219600580090101))) (q (q (w 0x18f2433c17f0c61 0x1d5c209486982fe 0x21b622586ea90d7 0x21be0e2839906e9) (w 0x104a412c1c51049 0xa12438c3e50786 0x128a439c26f05ea 0x127243ac341081a)) (q (w 0x3c243bc3e70892 0xb342df48798a42 0x19ec0bd863e8b7f 0x21f609780fc90f7) (w 0x21fe42f85e10345 0x1eca440c85d10f5 0x62c25047b38316 0x22160bf86209107))))) (q (q (q (q (w 0x4da326c64d0439 0x221e06f83570502 0x222627f850700d1 0x222e12182410939) (w 0x223613782df0509 0x223e09481870341 0x70400980690101 0x13a427f85470a0e)) (q (w 0x6240d1406990ca 0x6ac14340818176 0x89c18141c1835e 0x97c136878b050a) (w 0x13a427f857b0b02 0x15f4181425f911a 0x89c143430389ce 0x1c0824227850a))) (q (q (w 0x9041a040078026 0x4bc3934285847a 0x151e3a884588a0f 0x15bc22c457b8b16) (w 0x884144456f825e 0x2ec2b742238446 0x90c20a457d8312 0x151c29e488d847a)) (q (w 0x2c00480829123 0xbd617a833e9127 0x3f2113c2270605 0x212181c0e901ba) (w 0xda244ac015017e 0x4bc33140df81be 0x226622384a4912f 0x226e0808065100d)))) (q (q (q (w 0x96a44ec0c30345 0xf0c38d47f38fe6 0x64c0a643c38796 0x11141bf415382a6) (w 0x96012823a8327 0xe3211dc0f10205 0x36c08143038606 0x38408243cb820a)) (q (w 0x30c0d4489f8026 0x228e05f84029143 0x1db2452c2790881 0x17e636286a50bf2) (w 0x19a42f786650ed9 0x21940e0876c8d4b 0x100c28e80e2914f 0x40c082800d01b6))) (q (q (w 0x2234453805300fa 0x12441e683c505f2 0x1ce4280888f091e 0x1c7c29584f30e3a) (w 0x17342e185c9017e 0x1164407857d0e4e 0x19b228ec12f08e2 0x37a2bec63102f6)) (q (w 0x90c20840df86ae 0x6ac14148a9847a 0x90419e41af835e 0xf3424648ab847a) (w 0x5ec31348ad85fe 0x16c31a48af8cc6 0x5dc0ba86229163 0xc0245ac8af1167)))))) (q (q (q (q (q (w 0x9240f6455f8abe 0x1a42818565002e 0x584143818909d2 0x10b42158447088a) (w 0x19c2034c89510ca 0x19da0b0c63502f6 0x1902216c63b02f6 0x6a2281c67d02f6)) (q (w 0x22de0968895817e 0x169e1e8820f0b4d 0x22e6300817b0c09 0x1c740de80e10fb9) (w 0x14b427d47dd8b2e 0x4a40c681a08a5b 0x2ec0c781a29177 0x5ec31248bd8eda))) (q (q (w 0x1c6444048bf8cc2 0x230622c85c30e72 0x211228ec51d115d 0x67c0424845886e) (w 0x24c009800702ca 0xa1c09b813909c6 0x100c27f8517108a 0x1e08e886500d2)) (q (w 0x1db2034c13902cd 0x1a2042c5eb0c52 0x1c02984e30126 0xecc1da83c70a2e) (w 0x1a94003c40309fe 0x11c433485ef0cca 0xbfc17c82fb023a 0x18a4003808482cb)))) (q (q (q (w 0x5940bd862d0bd6 0x11c445b888f0102 0x14ac38f85c1023a 0x170c38e85cd09e6) (w 0x147422c85cb0aaa 0x22bc17f82f905f6 0x1b1a003c8811182 0x8fc1a8835b0326)) (q (w 0x120425941658486 0x1c248419387ee 0x170c39c888108e2 0x10cc1c1400788b2) (w 0xed61aa8366833f 0xdea28ec11307e1 0x44c07e46c781ca 0x22cc00348458232))) (q (q (w 0x4e41ab8438800f 0x22e4003857c86af 0xd6c1ee4007917e 0x10e617d882087bb) (w 0xa0a432c1850971 0x1242460c5d90ad6 0x4bc3e448c38e72 0x1cec24847c988e2)) (q (w 0x1cee23880c3025e 0x1cea39ec2fb0e79 0x3043b7473b85f6 0x55c0a040c184b2) (w 0x101603a84048edf 0x12423bac7750679 0x231613782f91182 0x135413282cd069d))))) (q (q (q (q (w 0xd9c2198282918f 0x38400148c9836e 0x10ac1408563110e 0xa0c1e783c7086e) (w 0x6dc3eb88c9118a 0x17642cc856b0ba6 0x1f22140c2fb0922 0x16cc20847c98792)) (q (w 0xc7c24e47d7891e 0x176c24748878896 0x16cc20948c58e46 0x10fc14848c981b2) (w 0x1392465c1c706f2 0x5540a7406780ce 0xe6c1d381de89cb 0x12d2230c4d508c2))) (q (q (w 0x1d02466c1210246 0x140429f48cf8562 0x234e05e81a291a3 0x7323f8c7f10351) (w 0x1fb246ac28f0466 0x13e42c647ed825e 0x55c24a846491af 0x212e425876e892b)) (q (w 0x5c08287e70105 0x236626787208fcf 0x1c8246dc2c308c9 0x1e4414148dd8742) (w 0x237e21888868f23 0x16842ab85e50532 0xe0a470c37f0b4a 0x13f41b581eb01f2)))) (q (q (q (w 0x15cc2bb859709f2 0x13f62cf837e8707 0x14a22b9c0c3034d 0x94c20a4529858e) (w 0xe0e1a983828aef 0x1d4c14d84310b8d 0x167e44e85390ae2 0x942471c72f06fd)) (q (w 0xd7c220425184b2 0x239e23a876c91cb 0x6a2474c2730519 0x235c0f448eb818a) (w 0x63409581a691db 0x23c6136829891df 0xa0a473c47311cd 0x72c1ba475b8eb6))) (q (q (w 0x1943a484a291e7 0x1d260a5814f030a 0xaa440a80b71081 0x944239849e902b) (w 0x131c2324251881a 0x210602e876e881b 0x15c3b748f581ba 0xda42cd849291ef)) (q (w 0x1e3247cc76f01ba 0x30c3ed478d82ba 0x23f603a875891f7 0xa62256c4ad0299) (w 0x12b415444ed89da 0xf243ff42a980e2 0x23fe0748384895b 0x49625581250335)))))))) (q (q (q (q (q (q (q (w 0x2072255c5d50921 0x1d7424845d58ea6 0x2406163874a8ebb 0x203613682fb1019) (w 0x240e1f483e50ed9 0x123a482c2c708cd 0x15843b6890788da 0xf1448345618256)) (q (w 0x24260d98292920f 0x1fda3fec7fd0925 0xc6c3b6490b809a 0x13b419e43218642) (w 0x1cd6263873489db 0x23aa486c1b70ae9 0xe5c23348eb825a 0x8ac17b855c921f))) (q (q (w 0x1242488c491091e 0x7a2489c2f708de 0x118a427c367109e 0xf9c43549158986) (w 0xbe43b649178b7a 0x138602984e09233 0x1daa435c86b093d 0xb9c19b491b80c6)) (q (w 0x12843b9833e866f 0xd3417383f28ee7 0x7c0218045118e 0xb3426a8265040a) (w 0x231e17d833e840b 0x9dc3b5491d8186 0x10360ad840c8ed7 0x202a2f0c5e11139)))) (q (q (q (w 0x1ce438e82fb0f2e 0x166e2cd80d88f2f 0x247e13982b1051d 0x1e8a490c2b108cd) (w 0xe5440f492380de 0xfd41af8714903f 0xf761ca83dc924b 0x232493c3950f49)) (q (w 0xd9a055c0910156 0x123a494c2870866 0x2292495c46d078e 0x10cc3a348a58906) (w 0x112c18f88e1085e 0xc9425048e183aa 0x174c12782570ea6 0xf941f4848f095a))) (q (q (w 0x11ac22583c910d6 0x95e3ad833c849f 0x1242192c62f0439 0x120c25b43e585f6) (w 0x30c3e8462f865a 0x24c23c81628eb7 0x11e627f85170eda 0x155c2f288df0535)) (q (w 0xf9c42385a50b42 0x14440645a5863e 0x21ae22488488fa3 0x1a6a3dcc3c90f71) (w 0x1c2a34cc699099e 0x1a6634c84d709a6 0x17940a681850f75 0x211c2d285a100ca))))) (q (q (q (q (w 0x1ee22d0c3e70896 0x1d222cdc3c90b36 0xc7c2d083e701d2 0x12f433e45a1889a) (w 0x9b42d045a58cf6 0x1c2c25e870c8b43 0x1eee3e8876e8e93 0x245a3e8c3c91191)) (q (w 0x202a464c46b0792 0x1cc3d148df8f6a 0x6341f6849e8f47 0x16cc24643ed8892) (w 0x1cbc07488468b67 0x104c0c285b10296 0x11241f383c91192 0x67e0cf829c8b63))) (q (q (w 0x211e1e488c50f71 0x20aa464c8d50521 0x1042415c71d0e72 0x11ac24e44fd89fa) (w 0x245e495891091ab 0xd0a3fdc3530ff5 0x66a12ac255018a 0x8540e6492d8162)) (q (w 0x24c60e68292925f 0x23ca470c3e711c1 0xe2c1c782150776 0x11c00f48f386b6) (w 0x44028808c803f 0xa740f5828700ca 0x16742b8855509e2 0xd4c0db836b0b2a)))) (q (q (q (w 0x872008c1d504da 0xd7c1ff40478d9a 0xefe24083be850f 0x249a1ffc15f0e69) (w 0xe7449244f187b2 0x1b361ed88248b3b 0x81239ac35b10dd 0x17b42bc4205874e)) (q (w 0x21631680848af3 0x1d1a2dbc2410b6d 0x2c03347478896 0xc86120832080cf) (w 0x42412c2431205 0xc7c2cf4011889a 0x97e120825e8b3f 0x9722b0c1310ac1))) (q (q (w 0x884274856507ce 0xfc201854b03ae 0x90c005833f067a 0x171c08d84a5014a) (w 0xa0c2ee858f03ca 0xc7c14c85d90ad6 0x221c2b8826d0896 0x11ac24885d30ea6)) (q (w 0x112c2cf41d785f6 0x88611e825083cb 0x7a2128c43f06e9 0x1464063425d8aaa) (w 0x100e1d38904818f 0x12441e782f70ed9 0x1466235892b01b2 0x167e1e782fd0925)))))) (q (q (q (q (q (w 0x175644e85d50a71 0x20f2036c27b00d9 0xbc2d7483d8902 0x221e3a8845090df) (w 0x1072155c1df0555 0x1f72118c4230462 0x130c37d441d80a6 0x132438444238e02)) (q (w 0x772380c7110dea 0xdb23eec2bf05a6 0x7741c9436d8792 0x241623585c69207) (w 0x2496329812f0de5 0x1bf438483c90e1d 0x24ce1f387d0924f 0x1f2a43cc87910c5))) (q (q (w 0x7723e5c90302b2 0x1f32481c2cd056e 0x30c39447c58f8a 0x24d613b82928e53) (w 0x24de17d81b70ad1 0xa3c1b881f90399 0x5ec33541f98526 0x85c10c8211064a)) (q (w 0x85e0aa81408423 0x138427d421980c2 0x15c4032829e86e3 0xa0c3da848c8cd7) (w 0x1fba3dac1b70792 0x9dc3b047ef84a6 0x1840ae875f0282 0x4bc44881a08ec3)))) (q (q (q (w 0x221e44385e49273 0x124a49dc12f0341 0x75414c493d879a 0x218e2908862927f) (w 0x1df2268c4d108c9 0x13bc080494189aa 0x250e1cf864889df 0xd9a4a2c3c90fad)) (q (w 0x84406449478e46 0xd610880348193 0x1e3a065c2110195 0x84409a478f8422) (w 0x20c61088830826b 0x872024c2110091 0x84440a421d8422 0x19bc22686748423))) (q (q (w 0xfe40a18390902b 0x113432841438f7a 0x113431c43918cae 0xbcc14a49498c66) (w 0x252e240821c852b 0x1bbe383844d0ddd 0xd214ac1b30529 0xe7440b470787fa)) (q (w 0xfe41ce841a902f 0x253e02484b8929b 0x76c1fc839d0f7d 0x72410e44cb8996) (w 0x1efe0d987a48393 0x254624181c906f1 0xf561ea83e10439 0x1c0a29bc4810a6d))))) (q (q (q (q (w 0x1b9a4a9c6eb089a 0x254e4a98445088e 0x185a4aac0a90f8d 0x1b9a30bc61f0892) (w 0x1b9e37784490896 0x1842377c8c10b59 0x16b24abc61f0896 0x62c45f49598e72)) (q (w 0x14761d8851c92b7 0x2422bbc12f0aed 0x7401a495d819a 0x7600e895c92bf) (w 0x534079806f0069 0x35a4aec8310296 0x120c0e440d78066 0x7740f8894c92c3))) (q (q (w 0x7c640f83d909e2 0x12ca1ecc42707c9 0x1bb2199c4830666 0x1b8a1f2c7130896) (w 0x1ba2278c6f90896 0x20e2386c70d0896 0x51c25c48398902 0x7c625f81f0828f)) (q (w 0x12fe20081970975 0x1c42202c2bd0809 0xe6c46c471190da 0x66c058878090db) (w 0x20d432048d982da 0x1af422586b0906b 0x1b8422586d2929b 0x1cf424d875c92c7)))) (q (q (q (w 0x126e061842705f6 0x1d2c232839b09b9 0x3343c7496582ae 0x23ca043c087019b) (w 0x60433148f3872e 0x1a4c34781d70d36 0x19ea0c0c69d0d22 0x225c127469383ae)) (q (w 0x193c36f86db0dae 0x1a4c35f869f0be6 0x1abc0eb86ba8d27 0xa0437246938d26) (w 0x194435886d30dda 0x1a6e2fa86c10d42 0x19f423b818b0d26 0x24940c5824e8d27))) (q (q (w 0x1acc37886f70de6 0x1b8c36186a30bee 0x93e47986930df2 0x4942fbc0310041) (w 0xe2c03587f70112 0x496390815506b6 0x179c2ab84a50cd9 0x11dc34d831f10be)) (q (w 0xe6c09280e6894b 0x6043b788bf049e 0x5fc0b7817b010e 0xb4c15f815500be) (w 0x18fa092c2cb0fba 0x11ac140418183ae 0x1944376824f8dca 0x6042fa86c10d42))))))) (q (q (q (q (q (q (w 0x23cc15f80571096 0x18c416987dd0596 0x1904169862b0596 0x18ca349c1250c6a) (w 0xafc43686310302 0x1a4c31a86410596 0x5ec33c4125824a 0x5bc2fb819a8303)) (q (w 0x1a4e09281808bef 0xc405680210111 0x494349863c8d37 0x1a4e2358438824b) (w 0x1a2219fc0bd067d 0x189234ec6ed10be 0x18fa34fc63310be 0x209c2fa46a38d26))) (q (q (w 0x23c2361c00b001e 0x14b408446f3863e 0x58c0b38355030e 0x1142084c11d026e) (w 0x11c421c41378b82 0x5342fb808882cf 0x21c035805f02aa 0xd5639880f302aa)) (q (w 0x11ac48284390da5 0xe3c366821c8873 0x13c1c583bb04fa 0x2c4073835b0f4a) (w 0x66c0fa81fd03f6 0x1ac079814d0112 0xd540a0816f02f6 0x1cc40aa808700be)))) (q (q (q (w 0x66c02b869a810f 0x7d60b686228163 0x2c20fdc6a30c61 0x554038814d03ea) (w 0x139407982bd010e 0x5c434f40b180e2 0x60a0fec5c10ea6 0x15c0fa81fb11b2)) (q (w 0x53427280f3024a 0x21c05881fd02aa 0x1904092845100d6 0x2c60438635010e) (w 0x21e05880870c4d 0x18e4058c1d50c55 0xe601c80c6824b 0x6840d1812d018d))) (q (q (w 0x1bac16586d283f7 0xd560db838283fb 0xe0e22c88430d3d 0xd4c0db879106d5) (w 0x14b60358778871f 0x16da043c08702aa 0x16de24f83ed07d6 0x2264351c82d08a9)) (q (w 0x1de62c785ca8df3 0x2b605680d70335 0xbd206bc72f11fd 0x10c3c742f5863a) (w 0x1c4021c08d0116 0x14b61be852c811b 0x1ac045479182aa 0x1e760e3879c90db))))) (q (q (q (q (w 0x7d246cc16f0c65 0x5b433d41f582de 0xe0e0bf838291ff 0x16ec21c818b0d01) (w 0x1ce434985ad05e6 0x17043a9869d0b86 0x21c0aa808d0706 0x18821c1c55903ea)) (q (w 0x1a06322843982de 0x2321c1c0570705 0x25a60aa896780ae 0x18f24b5c16f0c79) (w 0xe0c4b6c67902f6 0x3340454383915e 0x55402f806b019b 0xe0e04383830c6a))) (q (q (w 0x19bc33388e10ced 0x846038821092df 0x4bc3b1497182b2 0x16862d0863692e7) (w 0x18aa2d8c12f0b61 0x238631c863b11c2 0x1bce31881250de5 0x18cc2e385e70aae)) (q (w 0x62c23b81df12e2 0x243c02b884a8b8f 0x22fc0ac817f0b8e 0x171e1c1808702e2) (w 0x1fdc0fb80ad011d 0x1d2c0ac807112e2 0x18e42d0863a811f 0xe9404786330c62)))) (q (q (q (w 0x1d2c0b885c7073e 0x21c23284cf02fe 0x16ea047c38302b2 0x189a056c061092a) (w 0x21c0bf80ad011e 0x194066408f8706 0x5bc0bd88bf094a 0x93a066c15900be)) (q (w 0x194436085f50d42 0x93e37686b10da6 0x18ac09283550de5 0x188431886390c6e) (w 0x42066c0cd049e 0x1a4423587bb01ba 0x1a3c34b86950d16 0x56423280cd0d32))) (q (q (w 0x33613b88c88023 0x77c4b8801100c2 0x137420383a1074e 0x1d2c232808f12ca) (w 0x461c18159010e 0x18d2043c5230709 0x440b0408f82f6 0x93e3a784508023)) (q (w 0x17221c1c77908a1 0x1e3c045438589f2 0x44281449580d6 0x7de0fb81de8023) (w 0x129633981b70ccd 0x148e2b6842f128d 0x31a2d0c0dd06d5 0x14c4099403f807e)))))) (q (q (q (q (q (w 0x886020802f0442 0x14c602f815d0115 0x11922ddc39f0f19 0x239c24f45c782ba) (w 0x2d419b468b904a 0x71c0ef88cf054e 0x128a153c91f0522 0xd0a19bc2430482)) (q (w 0x44c11044a38082 0xcfa110c1a70686 0x2ac01a433f8646 0x23a200ec05f003a) (w 0x238431940ab839a 0x886110849e8d1f 0x2092348c35d06ed 0xc8c43a46958646))) (q (q (w 0xc8e47781a70d16 0x1282068c0d10265 0xe02099c49f0d2a 0xec41f8468b822e) (w 0x69c09883228d2b 0x224c2888454834f 0x9640d243238bfa 0x48449641a58262)) (q (w 0x89c4044259809e 0x88619f8220844f 0xcfe30e86930c35 0x1ce418e88ad0265) (w 0x14ec3b981a50ea6 0x15cc23582fb0a72 0x15bc09786a90e1e 0x69a0d2c0c30646)))) (q (q (q (w 0xc743a9871f0b1e 0x17042e685cb079a 0xbec22a85330ee6 0x196c323864b08d6) (w 0x30c19181a50cba 0xcac0758002834b 0x16bc44f884501fa 0x83c2b185a7024e)) (q (w 0xf0412682250842 0x12341a183e30762 0x1c2423582fb093e 0x156417a86a90e1e) (w 0x149c3a8858f066e 0x14f42a087530e72 0xc8c44e85390a76 0x882001c1a50186))) (q (q (w 0xc743a9871f0b1e 0x1dcc2e085cd0b96 0x192c23582fb08aa 0xc32e865b0c8e) (w 0x1cf2001c0c30646 0xc19f41a588d6 0xe008885d09b6 0x18fc34481730cf5)) (q (w 0x22fa107c18b034f 0x1a4c110c63d02de 0x2174001818b041e 0xbd63d3848c8007) (w 0xc8e13d80750549 0x694195c0111171 0x162219fc499033a 0x22fa26dc2fb12b2))))) (q (q (q (q (w 0x204a288c18b02da 0x230c28545338576 0x14cc33380170106 0x1444337814d00ca) (w 0xbec2358499033a 0x247418f80c3030a 0x14442a686508a23 0x136c48e831f030a)) (q (w 0xc19f885d02ae 0x6741958499033a 0x2c44440038932 0x15e409c84788017) (w 0x5bc300432b8bda 0x9ec12c87f6867f 0x21ea12cc0750fd2 0xfc2001c85d0006))) (q (q (w 0x4cc2db81150772 0xa2421b81b50f6e 0x17642b5811d1016 0xc742ee858f04aa) (w 0x1d4c235818b093e 0x207417d85ad0ba6 0x14419f88bf0316 0x14cc3a9860b0ede)) (q (w 0x75c2d686110ba6 0x67400885e90c12 0x122400180dd0932 0x104005411585f6) (w 0x14ec28588a10fbe 0xd0c028831f0f2e 0x136c0a08285123a 0x30c17d818d031e)))) (q (q (q (w 0x37408a80418e7a 0x186a08ac46b0006 0x126400881339046 0x45608a82fb033a) (w 0x37408a846b0081 0x4cc0ab80418006 0xbec24c819d0022 0x3ec0058082822b)) (q (w 0x1c7c27988b71142 0xbec0eb85ad0bbe 0x208c365865b0186 0x63c0c6815705f6) (w 0x69408a80410006 0x5c447f4003822a 0x3ee2e8861c8083 0x18d2001c0031101))) (q (q (w 0x2fc27d411582de 0xe00181608267 0x69626a839b0e41 0x24fa0dac2f90921) (w 0x5ec33741d784da 0xdfa13dc63304ab 0x14c20d8c1ad0362 0xa2616880cf00d6)) (q (w 0xb3c067805f10d9 0x52218ec6b90c7a 0x8401985f701ea 0x33c02f806b0112) (w 0x210c3e641498c7a 0x23141b643b98b7a 0x18dc1f8c1b70792 0x374144863b08d6))))))))) (q (q (q (q (q (q (q (q (w 0xc3e784d511ee 0x11e602f863c886f 0x18e226dc43712d9 0x33c045451180be) (w 0x243c288863900d6 0x66a288c00305a2 0x53434d80f312d6 0x67423c806b09ca)) (q (w 0x144438181e30932 0xa2431f44db89b6 0x1c3a144c2d109a2 0x136c001828910d2) (w 0x250c168846689b7 0x1bc4af45118cb6 0xb3c065808b0122 0x32e168890e8123))) (q (q (w 0x119c23284d50751 0x1cbc40385b88a63 0x190c0bd86208a67 0x166402889288a83) (w 0x3742ec876f0ad6 0x91c0db83f1091e 0xfc632486590caa 0x13e0398095009d)) (q (w 0x175a04ac33f0c0d 0xcc24a454d825e 0x218c07740338122 0x12560b7863681df) (w 0x22fa2b7c2cd0f09 0x4bc3b1857383ea 0x16de0b7863a8af3 0x19d22bcc5790859)))) (q (q (q (w 0x15e42dcc63902f6 0x28c0fd45798a82 0x40a0fdc8bb0346 0x3c004800d010e) (w 0x222c3ab888c801f 0x5400b87f2810f 0x21f408280ed002b 0x5c08145d1825e)) (q (w 0x32c0b680e68baf 0x22fc0b7860111ee 0x55c0c585790006 0xd6c181884c8bef) (w 0xf2430a8303872e 0x127c06c83e30782 0x14f43a987390a4e 0x11ac0d085390a76))) (q (q (w 0x5ec3394607825e 0x56406586098c6e 0x14ec39c80d90792 0x181c09780030342) (w 0x10da2fbc5790bee 0x113c0ae85110196 0x15e42fb86030006 0x1f41118014886f)) (q (w 0x3443c407d8012 0x37c3ff807d0206 0x15ac295818f031a 0x6a445b85d90b32) (w 0x11ac24785df0e3e 0x23ca03ec3c9025e 0x37e487856f1206 0x126413f849502ae))))) (q (q (q (q (w 0xdf403e818b117e 0x10dc2bc80030672 0xf24181860880fb 0x127c06c83e30782) (w 0x14f43a987390a4e 0x4bc0d085390a76 0x21c2bc807d08d6 0xfc203ec46b025e)) (q (w 0x9fc0ab80df0b7e 0x1f4001846b0932 0x7ec40e407d8af2 0x174c2ef87530e3e) (w 0x1f603e842c8447 0xc03e815d0511 0x21343d6838c8513 0x27e04f80c68607))) (q (q (w 0xa2603e82890c39 0xe36286852710b1 0x10de1c6853d0341 0x55c2df86bb002e) (w 0xc107870b025e 0xa2403e865d0af2 0x8ee1e5823a80fb 0x22e2144c0bb1145)) (q (w 0x125600184d50f9e 0x1f2063c0a3018d 0x13543904495892a 0x15e61d085118006) (w 0x18ac09283550539 0x153a14ec26d0c72 0x7ac2fbc0650a66 0x49414e8017036e)))) (q (q (q (w 0x49631c862b0c6e 0xd540f585f7104d 0x6dc0bd867503aa 0x199a14ec157002e) (w 0x49414e835582f6 0x2004304827b02ae 0xc03e84d502ae 0xa7603e8579092a)) (q (w 0x81616684610409 0x1e4001807d053a 0xe6c288429d892a 0x1f3a03ec07d053a) (w 0x1f42a0429d89aa 0x90c120874680fb 0x1186360826d047e 0x87221bc12f086d))) (q (q (w 0x5f4311449588fe 0x1f642e807c8a23 0x15e6166815709a1 0x17de33b89730ce9) (w 0x127c00680db01dd 0x8f439787531092 0x1f5c2e981310256 0x11ac06c859b1266)) (q (w 0x4ca06dc3e70792 0x206429940ef8176 0x106a095c1d50ae2 0x4ac2b341338782) (w 0x1dba299c26d0fb2 0x4ac02885950b42 0x9b40db83530a66 0x186c40786148257)))))) (q (q (q (q (q (w 0x196c2d886fc8a67 0x1f141e486088b2b 0x10b429981550b2a 0x4bc06d453388d6) (w 0x14ca2cac3e70fa2 0x1ecc0d3453380fa 0x114c2cdc5c10ea6 0x1f4299870f0e16)) (q (w 0xbe405f85f88a67 0xf141e6818d031e 0x1f142a688230a0e 0x1f42ca86fd0caa) (w 0xbe445e43cd88d6 0x208c45b892b079e 0x12322cac46b0f8a 0x16522d0c2ff079e))) (q (q (w 0x1d4c38f873907da 0x114c2e085cd0b86 0x1b2435387090df6 0x11ac1e686590bf6) (w 0xb7c14143cd80fa 0x17441b283c304de 0x8941dc8877031e 0x9bc23a871a84df)) (q (w 0x105420980eb044a 0x1074280884910e2 0x1cbc3a9852b0e3a 0x17042e685c30b92) (w 0x1c2c097845307ce 0x1aac367870f0dfe 0xc19c865d0bfe 0x3ae29983cd00fa)))) (q (q (q (w 0x19e40b68973117d 0x63c01f81a884df 0x16f41f68415007f 0x17243a9871f0a02) (w 0x9bc22985c10b9a 0xce4097800f010e 0xf9c235807d0006 0x1d4c3d9864484df)) (q (w 0x114c32185c102da 0x10b403e826f0cb6 0x1c2c2cd87cc84df 0x9be03e826f0e1e) (w 0xf1445b89190b59 0x14040d888ad0826 0x63c397871f0e72 0x17342e185c9031a))) (q (q (w 0x88422983b90b82 0x4bc007808712e6 0x3e1f3846b00fa 0x196c1dc818b0d01) (w 0x3e235807d001e 0x16b411582f90b4d 0x170c39c846b0f8a 0x62c34341b18f9a)) (q (w 0xec424f822182de 0x18ec3a987c50362 0x1a9c38487cd0b82 0x1f4235800f0d92) (w 0xdc412f400f86c6 0x63c00a83cb116e 0x1d4c1dc887707da 0x1734295871f0b82))))) (q (q (q (q (w 0x105411285c30e3a 0x1f342e485010826 0x6a200ac3e7025e 0xe042a480ed01de) (w 0x54217847308ea 0x140420a8413044a 0x17342e4872f0e3e 0x4bc3e683e70b82)) (q (w 0x1aac367870f0e16 0x9bc007865d0bfe 0x1f4001833901d6 0x1c7c01f81a0801f) (w 0x3643ff83e90bbe 0x17f4097846b0fa2 0xce437e89270d96 0x1a1200ac07d0006))) (q (q (w 0x62c31b867302e6 0x11ac38b81a10792 0x3ae0aa8754807f 0x1c7c01f40ed830a) (w 0x4bc00a84530b9a 0xfe03e896c802b 0x38a01cc0090071 0x147c28d85490002)) (q (w 0x40c08283cb01e2 0x16b448382f90072 0x11ac456812f0352 0xd8c19c818f031a) (w 0x1c7c29587390342 0x114c2e685c3010e 0xc0978015007e 0x562a0846b001e)))) (q (q (q (w 0xbe4003816d0d49 0x9fc2d68907116e 0x63423588ad00f2 0x1c7c39c81a1031e) (w 0xfc22985cd0b86 0x20a00ac015025e 0x542a0401b8036 0x1c7c0fd84a0802b)) (q (w 0xfe2e085cd0ea6 0xbe41108695093d 0x208c45d80d905fe 0x170c3a9871f0e72) (w 0x115431d85c10b9a 0x5432c86a70e12 0x3e007807d08d6 0x173438f820f0341))) (q (q (w 0x1c3c385812f08a6 0x3e03e800f0cba 0x11cc23a8431044d 0x44c01e80d0802b) (w 0x127c0d081a3064e 0x17343a9871f103a 0x21e23584550b82 0x21c0d081130ab5)) (q (w 0x173438f80030672 0x11ac2e08753093e 0x1de03b8034810f 0x96a071c171001d) (w 0x3c62098415044a 0x342f6812f0205 0x38c42a40098012 0x2212006c18b001e))))))) (q (q (q (q (q (q (w 0x8dc0e640e3825e 0x63615b894082e7 0x75a0d8c44d0ff5 0x2cc34d41d7889a) (w 0x7ee267887a8167 0xcaa00ac46b0029 0x394066420f8c8e 0x83e325820e819b)) (q (w 0x68c0d0803d018d 0x3c03e8868818f 0x38c0d04221880e 0x150c203800d001e) (w 0xd6c2e7400d8442 0x88615f896681c7 0x25ac0b78225906a 0x1d9406584dc844f))) (q (q (w 0x9ec15f808c8197 0x66a02fc22500be 0x3cc02b82258166 0x1f54038877f09ca) (w 0x17c388870312d2 0xb44268405f833a 0x96e15f8968846f 0x12640aa822700bd)) (q (w 0x34221844b0892 0x11242dc400d9172 0x20d202fc407001e 0x89e225849904aa) (w 0x340ab8017086d 0x341aa862a801b 0x22fc0c582270b8a 0x3c0ab805f03ea)))) (q (q (q (w 0x112432b400d880e 0x17e0068407001e 0xfc43b280df09b9 0x17c328865d0b8a) (w 0x9fc0ce8157001a 0x3c22584270932 0x3c221896d080e 0x2362006c85d080e)) (q (w 0x186a02fc33f0faa 0x17a113c07d01da 0x22fc0c2861b02ae 0x17a137c44b0316) (w 0x112c0c2826f02aa 0x17e113818b117e 0x522113c07d12d5 0x12640ce8319068e))) (q (q (w 0x186c31e80cf02aa 0x155c0eb831c8293 0xbcc0a484a10bce 0xce432d82230922) (w 0x17f400687090006 0x1c0c30d81550d96 0x22fc23b807d0e1e 0x23202fc22700be)) (q (w 0x17c37582b908f2 0x1f430d81550006 0x3cc02b809080bf 0x136c35c873102aa) (w 0x55403e800306fa 0x244434805e8123 0x1ba202fc07d0c36 0x842048c6190442))))) (q (q (q (q (w 0x1d2c26a83a703be 0x185c37382bf0b8e 0x14419f82588293 0x187430982fb1006) (w 0x10ac213819d12ae 0xa0c20c87be8423 0x17641ad856b0716 0xa0417d83d90dca)) (q (w 0x1a842fa86c10dda 0xafc328894d0dc6 0x1c84108878d0fba 0x5241cd81a50e96) (w 0x109c00684990122 0x55c02f844b0856 0x2442d181488423 0x3424c821102ae))) (q (q (w 0x38a048c05f0896 0x2ce059819b02d6 0x1b2c35485fd0501 0x1c3c0b8822481c7) (w 0x3cc05986fd01c6 0x1bd435c865b00ae 0xaf40aa84e5029a 0x1c0c03889690572)) (q (w 0x1124048861b0e22 0x12640ce805f084e 0x2460c5803e80bf 0x1d4c44586610bde) (w 0x24431240b38b82 0x17043a9888b0bd6 0x114c059817b08d6 0xce40fa846b0886)))) (q (q (q (w 0x24643d84430006 0x22e2059c4d511b5 0xcc06640e38a5a 0x5ae0308141058a) (w 0x184162806b0085 0x1f2a0cdc6dd02e3 0x79c1a880ff01d2 0x14ac2cc836d06d2)) (q (w 0x23dc2ef85d901ba 0xf8c3ff848f0d5e 0x4bc3e883c90b7e 0x11ac36d86d70db2) (w 0xce019853081ff 0x39a0f3c06105a2 0x79c2df8211819a 0x3fc16880610282))) (q (q (w 0x5ac030872a81ff 0x38c02f80ff0dba 0x1d8436c40ff9172 0x3fc0cd87cf0196) (w 0x122402f8499033a 0x7f2065c8b901c6 0x3fe23280e3857e 0x5ae38882b312d1)) (q (w 0x137422580ff0dba 0x12640ce80cb0022 0x32e45c848900be 0x112c0a480e312c9) (w 0x38e24c829d0022 0x1b740b8816b0021 0x122445c80cb01c6 0x32e02f8499033a)))))) (q (q (q (q (q (w 0x1d8401940fb81f6 0xb4411b86df00c2 0xdf422480110f9e 0x842019c499033a) (w 0x1d840a080ff873e 0x18439b875f0596 0x3ec01986df0e0a 0x258a019c05f0196)) (q (w 0xb2c056414984b6 0xcc11b80110292 0x3ec02f8499033a 0x526185873e8067) (w 0xacc16287110021 0x524008416b8932 0x1c3c0b589690e22 0x32c07d80330dba))) (q (q (w 0xce02f8499033a 0x180a065c44901b5 0x3fc32b40db8066 0x195407186590196) (w 0xb2c3af81410ec2 0x122432780610e6e 0x17c06d8033033a 0xb2c056865c8197)) (q (w 0xcc02f80cb0c9e 0xce019865b01b6 0x186a02fc0cd0281 0xce019815702aa) (w 0x1c32056c4d50ed1 0x32e24c8963001a 0x1fb4292873901b1 0x3421640cd8792)))) (q (q (q (w 0x15f2071c57d01b7 0x200437340fb80fa 0x3ec26a8157034a 0xa0207fc0e30932) (w 0x19c433285ef0cd2 0x5820a4c667084e 0x10ac141816b85f6 0x152c488808e82e3)) (q (w 0x6b411f81d9078e 0x1c8c2ec81eb06ce 0x5c42b6856b09f2 0x10a42138017036e) (w 0x1aca047c44b0892 0x23e0a4808f0936 0x23e047849b0de1 0x194c0db82fb0ddd))) (q (q (w 0x10ac04786550c92 0x7ec390408f8066 0x112404787050736 0x3fc07180fb0afa) (w 0x98c1ef8024811f 0x38e18f85d4804b 0x214410982e70155 0x3ee1588273119e)) (q (w 0x3a40d187250201 0x55c3fb814f030a 0x406277850e81ff 0x18ec0a4c0630ed5) (w 0x2ce0ab82c30166 0x63c28587390a31 0x4b403285d50106 0x1fc407f831f0252))))) (q (q (q (q (w 0x112c00b88570c6a 0x62c0718160829f 0x112c019816f117e 0x17ac316814e81c7) (w 0xcc06680b301c6 0x1992066c27b11ea 0x23c066862902f6 0x53e4b281de819b)) (q (w 0x68207dc2b101f6 0x188c38f816d12b6 0xf2409780d90bbe 0x1dc426a891b0c76) (w 0x12640ce815701f6 0x33404782730562 0xb0c0a4862a819b 0x524071862a8293))) (q (q (w 0x246c31540e38d62 0x38c158827301f6 0x3340478499033a 0x17e02e805e819b) (w 0x7b2066c0cd0a81 0x256a071c34111ae 0x55c059843702de 0x33430440b38066)) (q (w 0x5c059863e819b 0x33435d8033011e 0x3a408080828167 0x1fdc0a5806511ea) (w 0xcc0618157002e 0x19447a80fe8203 0x5c080818503ca 0x1aec37680330186)))) (q (q (q (w 0x33404780b30dee 0x18fa059c0cd0cba 0x12640ce80fb1236 0x33405982b104e6) (w 0x8fc071408f811e 0x135446e40b3847a 0x38e0b78630819b 0xadc06680cb00fa)) (q (w 0x16dc00680e28197 0x1b62065c0cb015a 0x1b6c0ab854d01be 0x36c327846b0932) (w 0x32c45f818b019a 0x126c08a40cb811e 0x962066c0e300fa 0x1cf437181571162))) (q (q (w 0x112c2358499033a 0x55c12c40df80fa 0x1d6c36980e380a2 0x14f43a9850d120a) (w 0x193c06181a30a72 0x62c06f86af0daa 0x12640ce80cd117e 0x17da065c0cb0066)) (q (w 0x243c45f80cb00be 0x190a066c08f02ae 0x32c0ab80cd00be 0x374074830280bf) (w 0x2b402f40cd8206 0x7d406582c3011e 0x5c06687ec80bf 0x336097835b072e)))))))) (q (q (q (q (q (q (q (w 0x37e1d8835906fd 0x1d4c42f82550d3d 0x62c0b0889d0a72 0xac40fa88bf01f7) (w 0x3fe02f80cb0066 0x1d2c0b783a10d1d 0x121c3a24101822a 0x10641fa87a50392)) (q (w 0xd6c3bd838b09ba 0x6740ee8101072e 0x1343ac41018932 0x259413981df054e) (w 0x40624c819d0202 0x67407d814f11f9 0x40445f81010932 0x32c047803301fe))) (q (q (w 0x6341f2405f80be 0x1264006807d0e16 0x149c28080cc8197 0x684382853d0a7e) (w 0x69c097818b12e6 0x23c01980ad0e16 0x32c36f82c30d76 0x23e02f865d00be)) (q (w 0x22fc34e818b0bc1 0x17c04786f711fe 0x38c3ad40ad8066 0x6740d1853d0a1a) (w 0x1aec37b80c30932 0x2b447f88bf0316 0x17c04780330cba 0x13a42b2824880bf)))) (q (q (q (w 0x17e02f896c811f 0x16b411582df0a39 0x30c43f40ad81b2 0x17e42e805e8197) (w 0x77a066c1570ee1 0x62c06540e3921e 0x17c10280da8197 0x36e2be803300f2)) (q (w 0x14ec39c87f90c11 0x62c2a0812f0342 0x7d445f887b08ee 0x1e402f8205085a) (w 0x4f42b740fb8066 0x3fe1d282cd1196 0x3ec07f813b0add 0x17c2bc80db00be))) (q (q (w 0x1f424d84f081b7 0x32c2b940fb8932 0xcc07d86d50da6 0xf9403e403381b6) (w 0xaec01984990dbe 0xe9c3a5803380be 0x17c24c819d09ba 0xcc3be407d81b6)) (q (w 0xe9c480803380fa 0x126406d819d09ba 0xb1c3be407d80be 0x217403e803300be) (w 0x1cb4090890a8067 0x17e39680f502ae 0x7fa03ec43f0a25 0x1db200fc203003e))))) (q (q (q (q (w 0x71c00f40cb916e 0x36e0e1821c803f 0xe9400f40fb851a 0xcc4b6401f858e) (w 0x3fe02e879c8067 0x1702080c05d0521 0x5543ea410391c6 0x3b40c58094822b)) (q (w 0x2460488032812b 0x67400880030c1d 0x4601984430932 0x110c006803f010d) (w 0xce4229846b0066 0xcc22180950022 0x3630e860d0bd2 0x892043c0910871))) (q (q (w 0x22c0a68121059e 0x1884067806b09ca 0x55424c819d00ae 0x3404380110122) (w 0x11ac01f400d90ba 0x1afc04a83390dbe 0x110c22980110be6 0x219a008c033001a)) (q (w 0x343278011001a 0xfe0e2821c8023 0x1282043c47d0929 0x704221801504be) (w 0x11ac3674015866e 0x7d44ad40919116 0x14c1078644812b 0x44c1d88007114e)))) (q (q (q (w 0x36424f82f905fe 0x9fc03c846b1046 0x1ce438e84f3023a 0x1d4c42e80910b86) (w 0x68401e81f50b82 0x1c7c04a81a30176 0xcc22184550b9a 0x4e41728162819f)) (q (w 0x3bc02984e30a2a 0x128408980150512 0x1a243558477093e 0x47400183390bfe) (w 0x217404885c30e3a 0xf40fa85c10ea6 0x2540d180bb0342 0x110c22a85cd0e3e))) (q (q (w 0x6d2001c0cf0066 0xbfc49e401588de 0x11b411484e6807b 0x1244249882b035e) (w 0x14e39c80150e3a 0x231a04ac4470df1 0x13cc2c7889312aa 0x1db205dc5df0bba)) (q (w 0x23c2067c6a10bea 0x3d2076c4470d46 0x1c840a581230712 0x3d626284b502ae) (w 0x1fdc25b82a10ef9 0xe9c10d824a8227 0x2d41c482d7066a 0x12d4390877d119a)))))) (q (q (q (q (q (w 0x55c0a587f7096e 0x4862618658816b 0x4e633b873b0ce1 0x5ec31d873b02c1) (w 0x44c09dc4c30272 0x44c09d80b48227 0x1e44b680f50a82 0x7d445f818504fe)) (q (w 0x3d60018502816b 0x158444a40b5816a 0x54483803d0eda 0x17342e1871f0e72) (w 0x12d419887068227 0x228209dc4c9096e 0x14c29d85890946 0xc3e381910a6a))) (q (q (w 0xf62029c2fb0186 0x22843cd853b0e72 0xf641c1413d8186 0x9c05480bb118e) (w 0xc09e811100a6 0x342013c6830186 0x9fc01b8407000e 0x8fc47886c080a7)) (q (w 0x190c012864c8153 0x25403d878b0366 0x6a400386210ca2 0x124417980a900a6) (w 0x1c7c38e87390d86 0x17042e685c30ae2 0xfe41fb895308aa 0x12dc25a862f0632)))) (q (q (q (w 0x1e4264813b0f62 0x96238844f04fe 0x13d400581e90035 0x13a40d680010356) (w 0x4c40898507081e 0x17342798297085a 0x192a000c5cb0aaa 0x224c00086c90a0e)) (q (w 0x170c2798739091e 0x9423884590b9a 0x1ba428386508003 0x5ec352401b888e) (w 0x4c41e28053810a 0x124424782ff085a 0x11542e18739002a 0x9423880010036))) (q (q (w 0x6e00386588003 0x6a000c0010e4d 0xf4029401b84fe 0x170c39c8015120e) (w 0x9403c801b08b2 0x6a000c001017e 0x5ac248401b80f2 0x11c422c85c30e72)) (q (w 0x61c0c48001004b 0x2d40fa81850ae6 0x1ebc155400181ea 0x1cca01ec32f087a) (w 0x1dc31e80c90622 0x12e41fc83fd007a 0x120c02387090e02 0xcbc19c80030902))))) (q (q (q (q (w 0x55c262880080a7 0x5448380ca80ef 0x149429387390a7a 0xad42eb86b880f7) (w 0x10f40a882a501d2 0x4bc03d8075065e 0x11c32d8053043e 0x1dc35485fd0d96)) (q (w 0x42408483030a 0x7d445f8189030e 0x195c0958654808f 0x19240d287670722) (w 0x14e0ab86590ca2 0x18cc04ac9490249 0x5040bd80e6816b 0x1d9c05a804d0177))) (q (q (w 0xb340ab87f7034a 0x14c21684c50efa 0x25b4262877d059a 0x14e00b8666809b) (w 0x2fc00a89070d49 0x14c43080d30bbe 0x55c10f817b025e 0x1204241821c816b)) (q (w 0x18ac03d85d6817f 0x2d431485eb0c5a 0x150409780bf043e 0x52c3be80e9059a) (w 0x1fdc0ab84c500ca 0x61c023804d12da 0x6140fa88bf0312 0x214c16b40478002)))) (q (q (q (w 0x130c48a83a70efa 0x1e44b68157085a 0x136023818504fe 0x1ee37a873b0cb5) (w 0x21cc1a9805111f1 0x9a432b8655048e 0x55c14b85c50f3e 0x41c03440b585f6)) (q (w 0xc6c19084e10126 0x145c05a8651101a 0x13fc27d86490b02 0x15ac2c780c10fd6) (w 0x174c2ec85dd023a 0xbec3ae821f0922 0x191c2f6864d0186 0x101c00186530c96))) (q (q (w 0x18d40bd813880d3 0x101c03d80690e76 0x120c2348047009a 0x6240c380010902) (w 0x1082023c1f5117e 0x1d401e404d826a 0x132419784b907f2 0x5ec0038642807b)) (q (w 0x132034c27f00f2 0x1ee2648331095e 0x1ec36682d90689 0xf0449586230c6e) (w 0x1244247808505e6 0x1c7c39c88b7002a 0x188422c85cd0b86 0x1e410f826300d2))))))) (q (q (q (q (q (q (w 0x113c234843b04fe 0x62410e803d0992 0x120c0fa88bf030e 0x40c280470902) (w 0x602381f50036 0x7d42f8867f004d 0x11c0128001008e 0x191c08940018002)) (q (w 0x173429580090c96 0x116413f8079000e 0x7d42b981870312 0x607a8001008e) (w 0x2a2004c6c1019d 0x4440401b8482 0x9644881a28003 0x92013c27f000d))) (q (q (w 0x9c2a040258186 0x9e4b6807902de 0x9c0fa80070c41 0x1e13f807912da) (w 0x199c33988150255 0x1d9c0bd81570cea 0x1df41668157034a 0x24ec33b402784aa)) (q (w 0x4bc216403d8002 0x11c029838c808f 0x55c0bd803d0a7a 0x1314013877d059a) (w 0x1cf40b0402780ee 0x9c0b788bf08e2 0x1d9c04a40278002 0x13143198157034a)))) (q (q (q (w 0xf421b863a807b 0x1df4166862b002e 0x55c0008077098a 0x11c42b9403d804e) (w 0xf431a873d008f 0x1c0008541004e 0x1e1d389148003 0x2452000c00110f5)) (q (w 0x872013c39b0286 0x2174000403d8326 0x20c420084b48003 0x42814053806a) (w 0x1f8c38940018006 0x157423789108007 0x1de21d895080d3 0x1a4203dc1c906f5))) (q (q (w 0x21bc1f7409387ae 0xab448d40958486 0x55416d40b584e6 0x73205fc1410ede) (w 0x30610984830e86 0x12ea064c48305e1 0x5142408441077a 0x198a065c781043a)) (q (w 0x33e33b86790a0e 0xcd2068c48111c9 0x13c3c080cb00ea 0xc54183830d00c6) (w 0x11c4330409d813a 0x27405d40cb8922 0x14dc10e409d80c6 0x9dc18a8307013a))))) (q (q (q (q (w 0x114429780ca813b 0x1ce4065867a81a7 0x111c33740cb8b86 0xbdc44786a481eb) (w 0x198404088b705fa 0x41e30286710cf6 0x41c33d892b0ce5 0x170c065871f0e72)) (q (w 0x3d432184550b9a 0x5dc0bd81550cc6 0x228433840cb82de 0x11642e6871f0c0a) (w 0x30c06740f58cc6 0x107c49286050c86 0x48c07983ab0cc6 0x3d4093804b006a))) (q (q (w 0x1d43c081510136 0x8c0b9815702ee 0x8b411c804f02aa 0xa4c14782af039a) (w 0x19c2027c06304e6 0x6143318605004a 0x5540bb817b009e 0x199a012c0cb013a)) (q (w 0xdac0d981b91022 0x424033843501c2 0xb7c17183570536 0x223c04088b704e2) (w 0x15c438f85970abe 0x17342e183c7079e 0x115c06987170b82 0x190c330844708e2)))) (q (q (q (w 0x17bc33286690ce6 0x19bc30286630cf6 0x5540bb806304fe 0x5ec01280b50672) (w 0xcb405f402582de 0x25c3c080c900ea 0x14dc0e381c90182 0x18c13b8293051e)) (q (w 0x1102012c025013a 0x13e149853712c2 0x55c0bf80250301 0x19e03180bb004b) (w 0x19c1b78277009d 0x940318141013a 0x96031809d126a 0xcc33c84d30cc5))) (q (q (w 0x20c0028054809f 0x47c085400580fe 0xefc41c805582d2 0x1b84000861e80cf) (w 0x55c02f40758066 0x1fe40d845080bf 0x124411580df0b4d 0x102c0564097891e)) (q (w 0x207424f81a101b2 0x170c3a9871f0e72 0xcc22185c10b9a 0x123204dc18b08d6) (w 0x123204ec46d078e 0x11410040ad8f2a 0x56403887aa808b 0x28408b8038816b)))))) (q (q (q (q (q (w 0x1c7c0d080fd020a 0x65407540398a56 0x2ee15d84648143 0x1cda05fc2c70819) (w 0xacc14740c18ec2 0xaf441740c984e6 0x33e17d87988197 0x173438f80390351)) (q (w 0x4006403988a6 0x34e1e48410801b 0xbec3da85230505 0x1d942dc40d9836e) (w 0x3861be83ac81bf 0x16e207ac39b0b71 0xdf40ef40fd872a 0x4261be81e0820f))) (q (q (w 0x16e2085c35b0b71 0xdf41b0411186be 0x45e1c385b88227 0x16e208ec3f90b71) (w 0xe4c2dc411f8716 0x4961ce85b88247 0x16e2095c3990b71 0xe5c2dc4131873e)) (q (w 0x4ee1be83a88273 0x16e209ec3f50b71 0xfec2dc41438712 0x5260ed85b8828b) (w 0x16e2079c0f30b71 0x105c2dc414f906e 0x5a614385b882c7 0x16e20b5c3bf0b71)))) (q (q (q (w 0x207c2dc416f8e6a 0x5ce48785b882e3 0x16e20c0c5290b71 0x17142dc41878b3a) (w 0x63e3d285b8831b 0x16e20c8c7bd0b71 0xf742dc419b8e2a 0x69e26585b8834b)) (q (w 0x16e20d4c1f10b71 0x20e42dc41ab902e 0x6be25f85b8835b 0x16e20dac4050b71) (w 0x23cc2dc41b992ba 0x70e1be81f68383 0x16e20e2c5830b71 0x14c2dc4027804e))) (q (q (w 0x34606885b880a7 0x17a033c0670b71 0x16ec2dc405f86fa 0x76e2c885b883b3) (w 0x2b20efc4430065 0xf2406c84310866 0xa42056c2fb036e 0x4e41bc40d9858e)) (q (w 0xaa423241e18216 0x8e20f2c159057e 0x67a0f3c27700ba 0x20c28485710e5e) (w 0x1fdc0a5806501d2 0x56406f419f82ae 0x6be0d7803483e3 0x4020fbc10b0881))))) (q (q (q (q (w 0x47425a41fb838e 0x1f7416981c083fb 0x22940e441c182e6 0xafc07181e48403) (w 0x4a404f40e382b2 0xdfa04fc1a10346 0xa12101c23f0486 0x20b414c42058186)) (q (w 0x83e120823f0f42 0x1cbc14c84330405 0x7b42a782118ae2 0x90411f823d002e) (w 0x1b44019868c843f 0x1b2c26284d90443 0x8961a984fc8447 0x4bc47d88d11119))) (q (q (w 0xbec13684ec844f 0xafc16886c102c2 0x8a6120823f047a 0x8de36887530121) (w 0x1a3445584c70b0e 0x584244800105f6 0x1a3211cc44f0446 0x30c123c6d1098e)) (q (w 0x92e136890c8493 0x76a0a1c1430295 0x92414242558986 0x154c3a9858b11aa) (w 0x58412082430a9e 0x115a111c44f0446 0x92600b81ed070a 0x7a212cc2fb1155)))) (q (w 0x97e228825b870a 0x5ba102c3830409 0xb040b0416f87c2 0x9be262816084d3) (w 0x582138c2c302c1 0x13340b0427b856e 0xa1626c81608503 0x143c4c102c1))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5704785945),(1,17046683772),(2,10331419720956139216918),(3,1148554810352017592),(4,529870376669163829950157144080),(5,3173191286739758669840),(6,116556756066369),(7,9298239946887090839617),(8,116556755902488),(10,208915598630997),(12,9740205143287027277828),(13,1540348728224424015),(14,65289410679065606159016072),(15,9187509990133503410328),(18,17114505373),(19,9445881520549642420326),(23,14942214005766452543494),(25,8523808833),(26,11678236816),(28,2454463744908221126629459291832344),(29,1477220814650114065),(30,9445881516150321004748),(31,1053968221517455557),(32,1532028),(33,972878684850667668),(34,70125372288515545213837457),(35,1024123),(36,12819243169),(38,77380144857966262831390878),(39,1157564203998896248),(41,9445881521093827756134),(42,12819202219),(47,16711327847),(51,9445881513402413973606),(52,980563363679048020811141709890),(54,122060287959193),(58,1144030863786180673),(59,77078282319927483605622948),(61,71335257464938191491080356),(62,124809335472341),(63,24764162166),(64,1441187618846138393),(66,47152018080079915230937104),(67,16980598988),(70,972895729361297556),(71,2271867584580155762065474714730502),(72,1720513604644421711),(73,1058473471150235812),(74,311994743918519630106273644550),(75,4237628892841911361070125036933380983000449090),(77,113945944534679554886213691),(78,1711436585059000412),(79,53171067135856878937181967876079353862),(80,17114292377),(84,12618536781615085559887),(85,68916889258322026468835528),(86,4612194980717128228937),(87,122607426191521),(88,900805694293991495),(89,3579091732100234346504),(90,1148554808607072409),(93,1153058408234557624),(95,1148554808472969409),(96,136904567333017),(99,6490608786370943529366906359447558),(100,990910129816936596),(101,7933005276386017091720),(102,140754200223957),(103,1711436584387780667),(104,140203504844902),(105,13577366650333441073232),(106,1008911880453062808),(107,15237762770900429365318),(108,9187437930890198024340),(109,1053962173867958469),(111,1153058409173942374),(112,1117024664621219943),(113,9408960999807598002329),(117,1556633),(118,544987237797503046),(119,118477608307068424572575750),(120,911225422852347120575190532112),(121,11745419366),(122,136905372803174),(125,70730277996751719241498825),(126,132506789388390),(127,125908578640073),(128,118761551708356),(129,13909376516813084180550),(131,13423403111),(132,14362927207),(133,15369789542),(136,15772442726),(137,128658163130471),(138,14429962393),(139,131407277744230),(142,140203907735654),(143,1071984269831225446),(144,1157565308677783592),(145,1071980969417031782),(146,132506789159014),(149,128108474212454),(152,136904835670118),(153,9445818464106941382765),(154,132503030833310),(155,27649843318),(156,136904835899494),(157,1080992018976014439),(158,132507192090726),(161,1076488416798376038),(162,132507191599206),(163,9445881514501053145239),(164,118210990497894),(167,77380661380295731948421222),(169,17114341526),(176,1835104),(177,1052319159539228630753718378544),(178,1612414575914721359),(179,4612231018859996028987),(180,1148547113166618726),(181,1148547663123529830),(183,1139536613565079654),(184,1148550411500175462),(185,1121522215793655910),(188,2072640),(192,1153058408100339814),(195,1085496717242605670),(198,1121514518205628518),(199,1062977070777794662),(200,77380661380308925886742630),(201,1153061708514549982),(205,8781695138458540515430),(207,5050790444191306479829724694781960),(210,132506520494182),(211,9408924963313058062438),(212,9408979020804116889702),(213,9408924969360372056166),(214,1153061708111528038),(215,9408965499555109011558),(216,13208332683068834390054),(218,118210990121062),(220,1148519070318067814),(223,11953868503918762827780),(224,628948804444712786570715013222),(225,128106460422247),(226,1153058409979510886),(228,1053968221517553861),(235,12618036868861838139465),(236,136902687793254),(237,1153058409979248742),(238,14362935495),(239,8523800641),(240,1121522214451314790),(242,1148554808607162521),(243,15906545869),(248,1153058409173688422),(250,187),(251,137454323122278),(252,70428046519326764671738004),(253,1031443076219551945),(254,9445881521099398168678),(256,77077655108107679869608133),(257,1612353544697692239),(258,4464643543925357289497),(263,545000431937011791),(264,124825944770734302247379014),(267,11007107220),(268,14295531673),(270,15705260236),(271,35667112099767348011278361),(272,139650862612559),(273,99443631411222170940596249),(274,292188005484523999757863616582),(275,4169401053257285312537),(276,75263638847058126454825039),(280,9445818464106941358256),(283,1860126300993142863),(284,77682670951803462143827993),(285,89471357796391453502808072),(290,1080987069898653896),(291,1157562001888239680),(292,36574359835272035051053081),(293,292184378116674760022445072454),(295,24093073526),(296,1062977070777917636),(298,1148554810351878246),(299,29319919527918515348176964),(300,1585335794821406799),(301,1697901044883308612),(302,1932088225506574404),(303,4464643534579105841220),(308,119311307448416),(311,141304358969440),(312,136903762026592),(317,136903762042976),(320,141304358510688),(322,141303955857504),(323,141304359002208),(324,119686534126683053747281926),(330,972894627433259077),(372,995415928669397190),(378,1724947384947802204),(401,14899937495),(402,128657491853468),(404,13503584176538450182190),(409,1153061708313092311),(410,1008928926708973726),(449,23690420342),(455,31133566511757491043901476),(474,1603340848153272388),(475,1603342497420714052),(489,1085496718383685828),(490,139104127590618),(502,14093884496543895527471),(505,77380144830936419401334960),(511,1148554808472903833),(513,1121528812662235320),(529,9482747975546706985060),(534,1966192),(560,963840147433627727),(587,1153061709319864540),(594,1026930677746671685),(597,194072191909980),(598,4612235519711112724528),(623,2271892346101135253292025345753104),(626,11141324950),(628,14351918195407746891782),(629,15089787958356128956422),(630,292183169190877664491053121606),(633,3547417),(635,3252489),(636,3481929),(637,14462598659850004201478),(640,3481969),(641,2080894),(642,3252501),(648,2072732),(649,120960776315090),(656,3252519),(661,3547433),(674,3219781),(675,3448953),(676,14499618272979467206722),(681,3449161),(682,3514697),(684,25233973369),(686,14610298737421724516418),(687,262472305979671137239970709570),(689,15053020595190753755202),(692,1697925785170124868),(696,3383639),(698,292182262238213496642069905476),(699,111225344864155832655814697),(701,2891897),(702,1736788),(706,8560320698774942449828),(711,3514721),(715,3416421),(716,3449189),(719,1711436584656314445),(720,14020088513049668526157),(722,1157562004975632508),(725,1531332181376016466),(726,208915733127260),(729,1661896990164615260),(739,140754200232089),(743,16779067607),(753,12101519022649973981192),(764,564532698138107373520033136656),(772,1867876),(821,15237690713305317564486),(837,108203214782563297027153967),(844,1157562001754292288),(849,23019331702),(867,1062975421309026477),(870,1085493419445952713),(899,1148550412170936464),(907,563017031751745644),(908,208915598770235),(910,3416405),(911,3547457),(912,17181909224),(915,66524815949856),(916,4464643543924417740825),(919,3383655),(923,140754200207513),(924,3416445),(927,120960776315033),(928,999917878962200774),(930,137454121869525),(932,9482747982143776850032),(933,16712007896),(934,16779067605),(936,3449209),(937,3383679),(943,136904768659609),(947,1153058409979617464),(948,1153058409979617496),(950,2150158270771006118235229424582662),(951,16711450772),(952,1153058408234655928),(954,314473646569911886701293961296),(955,12349374617),(958,17181909208),(960,117108324352148),(961,1022438076189417668),(963,14295449750),(964,1121522214787023001),(966,136904768561305),(967,101165875511440),(968,1253479),(969,4464643547225368592420),(976,25233924183),(977,17114267807),(980,1441256888481480736),(988,13134644792563942072356),(992,175932665503806),(993,120960574963908),(994,563017031751663719),(996,309519165702428369790238531609),(998,25233924199),(1001,1153058408234418329),(1003,4612235519711716933712),(1005,1441214007527940128),(1008,13134568225872584286281),(1010,16980598910),(1011,22064667280065436634521622),(1013,12987016787981905764384),(1015,34155733486834876093431840),(1018,13208400242012121243718),(1020,1711436586065731685),(1022,4612194984565083340848),(1026,1031448570488528965),(1038,14093884498194169839678),(1040,563017031751745628),(1043,12618104419007823659030),(1044,1531291499445788740),(1048,17114325136),(1049,12618253054838561235026),(1053,9445818464106203160752),(1054,1153061708514549950),(1055,999917878962077849),(1056,16711852196),(1059,4612235519711247114276),(1063,32644723813294625893433412),(1069,2072748),(1070,253),(1074,1153061708313116735),(1077,13208440776058035019814),(1089,115457101795695840444555323),(1091,25703686262),(1094,202317723459632),(1095,1441187618846269481),(1099,864785694038827049),(1100,12618117933655130808342),(1101,10921301176509895204872),(1102,1441205211435089945),(1104,1441205211434975257),(1106,140202900938967),(1108,202317723697231),(1109,193520556802127),(1110,14020088513050473832525),(1111,1572928),(1113,193),(1114,64),(1115,1441187617638129681),(1116,1245208),(1119,1523770),(1120,1715922041267961924),(1124,8412688192243150422164),(1129,1441205211435089951),(1130,14093884498194169970782),(1135,14056981987452118515732),(1141,1441205211434917905),(1142,1589814653826416708),(1144,12618104422856248696902),(1148,75261093070265817980747868),(1149,11806425167262682259481),(1155,208915598811243),(1156,990909030103941189),(1161,208915598680155),(1163,980563363679120080605477978178),(1168,1121523864994226360),(1169,140200081875097),(1173,208915598762085),(1175,129207918723269),(1176,68916889244808478203642004),(1179,13909408037062270689353),(1180,544997681681383465),(1181,1441214007528112169),(1183,103367511472574634396368969),(1186,4612235519711716876368),(1189,140204578652364),(1191,9445881514501053227169),(1199,905319193217540233),(1207,72543445284155790168219745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1788126,get4 s1788126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1788126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x58214dc2d102c1 0x13240b0429d858a 0xa9618781608543 0x582153c30902c1) (w 0xcbc0b0426384c6 0xaae19881608553 0x582132c26502c1 0xb3c0b0426784ce)) (q (w 0xad615a81608567 0x58215bc2b902c1 0xc140b042ad855a 0xaf61a781608573) (w 0x582160c34502c1 0xd2c0b042c38692 0x5861a68160858b 0x352166c3390669))) (q (q (w 0xce412240d58672 0xb3e19c8316848b 0x1372168c33905a9 0x77c00742d58672) (w 0x77e2268456801f 0x7c2013c4c3004d 0x11340cf41f1897a 0x90411f80ec833f)) (q (w 0xb662a385b485af 0x97a16dc12f0c95 0xb8e11f823d036e 0xb9634680010c19) (w 0x212178c2710ef9 0xac103820b02fe 0xbe61068029005a 0x90411f823d0495)))) (q (q (q (w 0xbf615480088497 0x1134120823f0421 0x11443654211826e 0xc0e13d846485ff) (w 0x8fc11e825b08b1 0xc16154819284b7 0x96a183c0cd0d95 0x52435681010366)) (q (w 0x96e18382ad04e6 0x8fc11e83c90449 0x89617c86cf0486 0x111411281fb0bf1) (w 0xa43a0825b020e 0x82c103802d0056 0xc1c1568273041a 0x9a407f41fb8d92))) (q (q (w 0x16d43a887a081ff 0x1b04121823d0822 0x1b3c36483c903f6 0xbc4365425b85f2) (w 0x96e362825b060f 0x7a413581b30201 0x172c2b885550532 0x1ab422883098b82)) (q (w 0x90411f823d01fe 0xbc436586c1088e 0x223212dc1fb04b6 0x5c32542db85b6) (w 0x172c2aa830b83da 0x114430686ad061b 0x111c12d829d04d2 0x7ec36082f10d96))))) (q (q (q (q (w 0x2420fdc23f047a 0xc3e368825b910e 0x1834356830d0f41 0xa7413486cb0d82) (w 0x8fc11e8271055a 0x8fc11e8308861b 0x1b2c184c4510482 0xc4618681fb038a)) (q (w 0xc5613182a70581 0x64c18bc5590da1 0xc3418a82b9043a 0x64c11b431b83f6) (w 0xae418d821d0b82 0xa418880090156 0x82c103802d0056 0x1b2c17c8315041a))) (q (q (w 0x1ab418681fb038a 0x474199821c8157 0x1b440048193046f 0x1b2c0558443088e) (w 0xb40158029038a 0xc54106820b040e 0x242055c1fb061a 0xf04368846b05ea)) (q (w 0x1b0420d84b9088e 0xfcc0c3813d0092 0x58417982b9043a 0x49413286cb0582) (w 0xc3418a80ab0302 0x12617c86cf03f6 0xd4c222824f0405 0x1b2a024c6c50092)))) (q (q (q (w 0x12618680490efa 0x1ab2055c7690d95 0xae4289413d81fe 0x110c12d416184ea) (w 0x64c0e2c6d10303 0x1240fd80ab05f2 0x58410e4049861a 0x7ec18683150092)) (q (w 0x111c17e86d08093 0xb401580290886 0x586106820b040e 0x64e11f823d0491) (w 0x5c20fdc2f904b5 0xaa436081dd0422 0x78c0b081fb0da2 0xbbc14641718092))) (q (q (w 0x1e0c36641e385ce 0xf4c0f1821d054e 0x78e13481c70746 0x5c436582710155) (w 0x2ae02481e30d5a 0x10420b8c1930c95 0x14040b281e9100a 0x172c2e4872f0aaa)) (q (w 0x8fc11e84510b82 0x78e0b081658486 0x78c108c0e50cd1 0x2ac3648307027a) (w 0x1fc20840ab8092 0x1b14121823d0792 0x58417c86cf0156 0x54c368413d8092)))))) (q (q (q (q (q (w 0x1d4c14f809100ca 0xbe4120823f0ae2 0x78e1a9820282a7 0x78c0a781350cd1) (w 0x1704368872f0556 0x1b14132845303f6 0x1b2402481610156 0xc2435640ab827a)) (q (w 0x1b0402481610156 0x18340b886ac8157 0x584055829d04d2 0x7ec36840ab8092) (w 0x1240b080ab0552 0x9bc1104049860e 0x604055c6cb050a 0x34a09ec2f90092))) (q (q (w 0xbe43678243047a 0x172428082da829f 0x1b4415086c90d1a 0x2ac2298049027a) (w 0x42c10041718092 0x1b12068c27301a2 0x9cc08080d1128a 0x109c22284470012)) (q (w 0xa84364830d02e2 0x90c11e813d0da2 0x81c016802b0052 0x124055820d0416) (w 0x7ea068c2f90d9e 0xa0409ec6d10886 0x12602480ab01a2 0x6cc0e3825f0d59)))) (q (q (q (w 0x1b02068c23f047a 0xa4c13582730532 0xcf4179862d00c6 0x17042e585710b1e) (w 0x90411f823d08a2 0x34606881718092 0x53a0c0c0250c59 0x9ac107407f80fe)) (q (w 0x7cc03186c1051e 0x4940d5862d0336 0x1b4435682f3023a 0x78c46a81e9067a) (w 0x1cbc3a985550b1e 0x8f422885c10b96 0x1241208243047e 0x34436282f90d9e))) (q (q (w 0x36a031c1710366 0x66e0a4818705d2 0x1b14031807f0d91 0x66c03e406381a2) (w 0x93c0f1407d855e 0x1b1403f86c900fa 0xabc080806301a2 0x161a03ec063087e)) (q (w 0xbb445587810cd6 0xb2402c873f05e6 0x1660248241047e 0x183410281530d19) (w 0x78c08880db00b2 0x1b040b881370e5e 0x344362804900fa 0x6cc12e405980c6))))) (q (q (q (q (w 0x1ab422881710b96 0x16611f823d00b2 0x18e36880250109 0xac01480590886) (w 0x8341058207005a 0x1b44224818c80b3 0x16436580bf02b6 0x1134098874a80fb)) (q (w 0xcc0c086d080ff 0x1fc004807d0d1a 0x81c016802b0052 0x1b2c163820d0416) (w 0x55c0c6407d80b2 0x36203fc0590d96 0x16436581c700ba 0x100c36440bf84e6))) (q (q (w 0x2fc362822502ae 0x1f402c86cb00fe 0x100c11286c880ff 0x1f603e80590d96) (w 0x1f405fc13108cd 0x1f602c86cb058e 0x34602c81570d95 0x17e40b98109003d)) (q (w 0x1e403f80d100fa 0x81c016802b0052 0x1b2c163820d0416 0x109c3eb401f80b2) (w 0x100c36483c9044a 0x5740ec80c10d8a 0x90c11e801f0c1a 0x16436582f90d9e)))) (q (q (q (w 0x3d44a286c8803f 0xbe43678243047a 0x9c368407d884e 0x1b2c14b844b03ba) (w 0xac43a5407f80b2 0xa403f80db8012 0x82c103802d0056 0x1fe02c86cb041a)) (q (w 0x1b3c121823d1289 0x1fa080c42705f2 0x1b2402c86cb00fa 0x2203ec01f0202) (w 0x1b44261844d019a 0x404364807d0892 0x81c016802b0052 0x164365820d0416))) (q (q (w 0x1fc22680da80fb 0xb401580290742 0x1b2c106820b040e 0x1124031407f80b2) (w 0x81c016802b0052 0x1a32031c20d0416 0x24840ad864b044e 0x33602c86cb0092)) (q (w 0x1c8413b84a70881 0x774225811f0da2 0x42c09c80cd0d82 0x183403f86c900c6) (w 0xa403e85f90182 0x82c103802d0056 0x7c02c86cb041a 0x1a340ad877080c7))))))) (q (q (q (q (q (q (w 0x2cc0f680c30446 0x1b3c120823f047a 0x164365804905f2 0x1ab400b801f0d5a) (w 0x18343258063003e 0x6cc47688aa80fb 0x184064829105e6 0x12411f823d00fa)) (q (w 0xac4139801f0d5a 0x232203ec0590d96 0x13b203fc0610596 0x1fc1358575052a) (w 0x8f416580610182 0x1643658241047e 0x1ab403e86c100c6 0x34a024c049003e))) (q (q (w 0x154c36486c50b6a 0x87c0f680f50272 0x8fc11e864b002e 0x1b2c17c86cf0486) (w 0x1f4360806300b2 0x124306801f0d5a 0x88c11e830a80fb 0x34403e84630d9e)) (q (w 0x1b2c17c80490c1a 0x18c00f86ad00b2 0x8a42e3401f847e 0xbe4367821f0c1a) (w 0xb92024c01f0d7e 0x7c35f815b02ba 0x76c1e486c880b3 0x6dc214844d109e)))) (q (q (q (w 0x1afc11f823d0496 0x16417c86cf003e 0x1f602c846280c7 0x1b24362844d0449) (w 0x1f41d383a50262 0x1f602c80bb0d82 0xf2421385b31151 0x4c436486c5044a)) (q (w 0x2ac17d83a7074a 0xbe4367844f00fa 0x91a03fc01f0d7e 0x183415d800108c2) (w 0x1afc213878d08ce 0x1fc03e8059003e 0x8e43c6860c8167 0x1b3c03e807f0166))) (q (q (w 0x1f600f86bf05f2 0x1fe17d84ab1155 0xbe4367801f0d7e 0x37c2fc40b3884e) (w 0x1b0422680630177 0x2cc055846504f6 0x81c016802b0052 0x164227820d0416)) (q (w 0x22059c07d0d5a 0xac01480630606 0x8341058207005a 0x18e03e86ad00b2) (w 0x1194024827b0011 0x81c016802b0052 0x1ab402c820d0416 0x18c05d80b300fa))))) (q (q (q (q (w 0x81c016802b0052 0x192c02c820d0416 0x1f4c00b860c8093 0x15c42a9801b03da) (w 0xbec45585870b16 0x8fc11e864b0092 0x7c35f82f90d9e 0x2cc03e86ad00b2)) (q (w 0x1a342bb86c88093 0x24436884c70986 0x161c2c687530a02 0x2ac17d88ab0c96) (w 0x1f435680b30092 0xbe43678243089e 0x962024c01f0d7e 0x1afc17c86cf0af6))) (q (q (w 0x16602486cb003e 0x18e02481650d95 0x1b2c17c82a1061d 0x844031407d8092) (w 0xb8c2fc807d0d92 0x81c016802b0052 0x7c35f820d0416 0x18e02c80490d96)) (q (w 0x430682b700d9 0x1b4400482810d1a 0x18c221844702c2 0xb4015802900b2) (w 0x1afc106820b040e 0x16602486cb003e 0x584140883f05c9 0x1b4400f86bf056a)))) (q (q (q (w 0x111c00481490886 0xb401582070416 0x1b2c222820d0052 0x1afc213807f0092) (w 0x1ab417c86cf003e 0xe0c12c406380b2 0x7c35f806d8d9e 0xbe403180490d96)) (q (w 0x170406b84e480fb 0x8fc03881b50f9a 0x1c602486cb0486 0x8fc03880ed0d81) (w 0x183402486cb0482 0x1a3400f86bf0002 0x16603180590d5a 0x1f402c8281061d))) (q (q (w 0x12436582f900c6 0x1afc17c806c80b3 0x18e02486cb003e 0x15c42e0804905fd) (w 0x7c35f806d91e2 0x1b04223823f0482 0x1c602486cb036a 0x1afc02482d70d95)) (q (w 0x9e401f407d803e 0xaa41e082a304a2 0x140412c8411056a 0x11642e585c90b1e) (w 0x8f40d381690d92 0x4ac17c86cf0486 0x7c35f80010d1a 0x183403e80090292)))))) (q (q (q (q (q (w 0x82c02486cb00e2 0xa4016802b040e 0x1b2c17c81c5041a 0xf04363403f8092) (w 0x7a445481b30cd2 0x172c2e485550a02 0x1b2c11f823d08b2 0x7c2c240718092)) (q (w 0x172c08e831680fb 0x7a411685550836 0x8f40d983730396 0x1b2c00f8059047e) (w 0x1b2407e807d0092 0xfc356810b00e2 0x1104241813c80fb 0xdd41ed821d04fa))) (q (q (w 0x1b2407e807d07a6 0x42c01f86ad00e2 0x7fa01fc0490d96 0x2a2038c149056a) (w 0x1afc12080710d46 0x49402486cb003e 0x8c2038c06304ca 0x8744188261008a)) (q (w 0x5240c383330322 0x111c3688009023a 0xb401580290886 0x1b2c106820b040e) (w 0x2609280590092 0xa615e80af0581 0xa2015c8870939 0x118417186ad056a)))) (q (q (q (w 0x514368846b0886 0x8d420d8425023a 0x1afc17c86cf0466 0x16402486cb003e) (w 0x7c0e8803f0d8a 0x10ac0314029807e 0x90411e82fb04ae 0xbe4367801f0d7e)) (q (w 0xa409281ce805b 0xfc00f81b3005a 0x7c17186be8053 0x1082022c0490d96) (w 0xbcc08e82c5129e 0x213c14186d10782 0x10a4215844302c2 0xb42a8871d008a))) (q (q (w 0x49435681b703d2 0x7c35f823f047a 0x1b1402c80490d96 0x4cc427407d807e) (w 0x1b44356811d036e 0x8f421484430012 0x1b2c00f86bf047e 0xfc36280590092)) (q (w 0x1b1203ec07d0052 0x11603e803f008a 0x1f402280710d59 0x8dc36840298052) (w 0x2400d88d5030e 0x161c0d985710ea6 0x9841328259005a 0xbe436782410486))))) (q (q (q (q (w 0xa402c801f0d7e 0xaa4199803c8013 0x111c054401b80b2 0x7c35f82410d82) (w 0x6a01ec0490d96 0xa40168263023a 0x7a42a78571007a 0x7c35f81b7047e)) (q (w 0xfc36280090d5a 0x110c048401b847a 0x153c3a9801b0da2 0x2435681b703d2) (w 0x1afc17c823f047a 0x1b1402486cb003e 0xb640a74009807e 0xfc36280090d92))) (q (q (w 0x1f34004c0490d96 0xc8a00dc0490d96 0xadc41f4029856a 0x41c32581930c1a) (w 0x2422280290d5a 0x6a014c0490d96 0x1b4404885e50ea2 0x111417c80290552)) (q (w 0x6e02486cb0012 0x1afc00d806d0d81 0x111411f8241003e 0x18c02486cb0012) (w 0x1243658009088a 0x181400086628013 0x21c18987c28037 0x11fc21e847d0392)))) (q (q (q (w 0x18c40068178803f 0x7e3f2801f02fe 0x13a2014c0090ab9 0x24017402d8012) (w 0xf600484fa805f 0x158a01fc00909d5 0x242a440458012 0x166004855e8093)) (q (w 0x245a031c0090ed9 0x24005406d8012 0x1c600480c68017 0x3ba03ec0090511) (w 0x24047407f8012 0x23e00484de810f 0xe2048c009012d 0x2404f40398012))) (q (q (w 0x260048068812f 0x2192034c29b0b8d 0x49c09a81a10556 0x4b4031409f8542) (w 0x6840d182df0146 0x47421040a3903a 0xaa415140a984ce 0x2be0c488d28157)) (q (w 0x2ce0ef81d50205 0x4641db84090129 0x1f8401d81e9014e 0x75c41381b106fe) (w 0x15c439785970aaa 0x6dc2e085c30b96 0x2ca01dc1d506a6 0xaf204ac3b30762)))))))) (q (q (q (q (q (q (q (w 0x1f92053c26904ca 0x2ce000827f0022 0x2ae15682730155 0x1e3a05dc8c1019d) (w 0x4428140c78062 0x22404580210592 0xc403c8057018e 0x460aa892300de)) (q (w 0x762010c1550085 0x5543bb40318f22 0x55415b808c8087 0x22642e863e80df) (w 0xb2410982ed1261 0x1e1c13b80210132 0x104030802500d6 0x7c0fb40118022))) (q (q (w 0x39433d879104ee 0x55403081410022 0x6a449c86768023 0x42c0a685cf030a) (w 0x39c0aa879100d6 0x4433d866d0166 0x5bc16882a48023 0xf5424b8067043a)) (q (w 0x8740b782d0803f 0xf5400f816b050e 0x15413b827d03e2 0x53401084410b9e) (w 0x5543c8806b0216 0x198a00fc47b02fa 0x135c010c67d0066 0xa1401040418986)))) (q (q (q (w 0x25bc33e402184de 0x19e202ac4d7098e 0x13c2d240418082 0x198a027c6790cf6) (w 0x12b2033c0331166 0x19cc3338253008e 0x9bc16581730262 0x190c0208677112e)) (q (w 0x13c033867d07fe 0x211a033c67908ba 0x1840a080dd008e 0x117402780410cee) (w 0x19ca023c0670cf2 0x19e430280470182 0x1cdc30286790ebe 0x19e2023c6050cf2))) (q (q (w 0x1ae30280678b8e 0x6c41c780f90bc5 0x13e439080f503aa 0xa0c2b3856d0e5e) (w 0x5643b38673094a 0xbec337866704da 0x1ac14d82bf05a6 0x181432186790cee)) (q (w 0x1ae023866d0cf6 0x2b433382d300cd 0x1ac33d80470cda 0x1812033c6790c0a) (w 0x19e4231867902ba 0x22e3c8860480d7 0x19c339806b0272 0x181433c80690cf2))))) (q (q (q (q (w 0x1ea408a406790b6 0x33c05c85df0e3e 0x2d40e186610196 0xb4c233813103ca) (w 0x14446f406b82b2 0xf2417d88f90926 0xd4c035866f04da 0xb4c33984670262)) (q (w 0x18140ac812f0f12 0x63c2b685aa80a3 0xf04045813902c6 0x38c337826d0ffa) (w 0x199c05682530ce6 0x11c33682fb00a2 0xb5433b8643025e 0x13c2448041033a))) (q (q (w 0x146302867900ce 0x21ac3dc80f70825 0x166428080bf07ce 0x17642ed82d30e5e) (w 0x2b424686670ba6 0x10433b86430792 0x57c023866d05f6 0x131c33e846b0c0a)) (q (w 0x13c33c80510cc6 0xc6441f406b80ce 0x41c12982bf0eea 0xf9c3c4866700aa) (w 0x11ac0af82fb0892 0x70433184c70cfa 0x57c263806b0ce6 0x181433c80510cc6)))) (q (q (q (w 0x19dc02780470cda 0x19c01080670082 0x9431140218cf2 0x22cc33180330cfa) (w 0x22cc00d40418cda 0x86020802100f2 0x6a020c2c7017d 0x2a40dc40438086)) (q (w 0xec04840478542 0x123c1e0804703aa 0x49c44b84710cee 0x17bc0fa80390cc2) (w 0x3740aa80010cca 0x1ce400a85c10e5e 0x4433384590b86 0x10c13f800d0cfa))) (q (q (w 0x111c331801b0c86 0x4422381670042 0x10c13f800d0cfa 0x190c0fa86610042) (w 0x19ba01cc6630036 0x198401c80cf00de 0x11642e1873903ea 0x19f4021813f0022)) (q (w 0x6c13f8663001a 0x19ba008c0210c86 0x843e687a1036a 0xee075801a8073) (w 0x33c2ec87510071 0x19ec0c1801d0566 0x65c4af81950cc2 0x3433e89230076)))))) (q (q (q (q (q (w 0x6c0aa866304fe 0x1ddc00f80e6803b 0x3433e801d00ae 0x9fc00d81550022) (w 0x8ac05140118cc6 0x127c1f685ad07d6 0x1f143a9871f0e72 0x26c2e085cd0b86)) (q (w 0x116423b818b0886 0x7d401286610cfa 0x19b433285ef0c46 0x198c010867b0022) (w 0x188a008c85b0c86 0xa2008c01102ee 0xca200dc46d08de 0x761b383b506a6))) (q (q (w 0x12cc25a80b70599 0x861508304803f 0xa623782f71041 0xa01cc2c701f5) (w 0x1a6401987490986 0xee08d868a8007 0xf605e80c50079 0xd2021c27108c9)) (q (w 0x614039814b01e6 0xd0c126804b113a 0x177c2ee871f0b1e 0xd606184710922) (w 0x1aec3f3812f0005 0x30c03280350cba 0x4bc3f74035889e 0x11e32a86b50846)))) (q (q (q (w 0x44c02080230069 0x189c03c82770882 0x180201ac07901aa 0x44c02088c90596) (w 0xbb43c380350882 0x9dc179821b05d6 0x1c7c47d8620806b 0x13e06187eb0b26)) (q (w 0x20a028c1210cbd 0x14ac02880171136 0x11c424885df09e6 0x113c019804f0006) (w 0x130c35b40038186 0x192435d86bd0f92 0x11c22780330006 0x189c22780330186))) (q (q (w 0xa4406c82cb0c02 0x9dc01a82cf0466 0x434087813f117e 0x5d4179816d02f6) (w 0x21040ab80e501ba 0x11143fa40038022 0x94c1e487fc806b 0x20a42d04047825e)) (q (w 0x13e39c871d0376 0x12e202ac0e50021 0x18a032c2a10552 0xa424888eb0456) (w 0xaa416140298f8a 0x4a40824067855a 0x13dc1a1803d0032 0x23c1b281bd0092))))) (q (q (q (q (w 0x15a447580150012 0x14ac38f89370926 0x13c2e5858f0b9a 0xbec2e18739013a) (w 0x660bd80108013 0x4201ec10d0021 0xf7c0084049821e 0x1ae0498010809f)) (q (w 0x42037c1a50021 0x1340084073813e 0x13614286268023 0x13403cc0330a05) (w 0x1d2026c44f0032 0x113c02184650536 0x22cc0268157115e 0x15f400086008087))) (q (q (w 0x10c13780690032 0x9bc17888b3115e 0x1dc3a240438086 0x78409c806b0392) (w 0x47a026c0550216 0x48a034c45b094e 0x12c40a1406b828e 0x1e04034872100d6)) (q (w 0x110424182cd0132 0x10415881dd004a 0xb32034c1570f46 0x12c25982450426) (w 0x9c3908053022e 0x6ba013c43b03ba 0x84c11682cd0096 0x9c0018293039a)))) (q (q (q (w 0x8c3d180690876 0x232415882cb01aa 0x217409f803d0092 0x134420827703ea) (w 0x10c0ab80250082 0x24bc0894025833a 0xb1c22f814100aa 0x17421f828f0526)) (q (w 0x9402184bd0006 0x86c16781f8804f 0x1c8402a8113042a 0x9402180190ede) (w 0x217402e8027087e 0x1062418744804f 0x87413983bb003d 0x10c0f3894b0882))) (q (q (w 0x1c1a00fc0270082 0xa4a025c0110096 0x874025822f045a 0xb1c09d80230f46) (w 0x1c843be803d0092 0x10401281570ede 0x9c2208481003e 0x67439b801901aa)) (q (w 0x15403d40238086 0x754061819e807b 0x18ac3008633002e 0xf402e80228093) (w 0x9c02084410902 0x1d3200fc277003e 0x72409d4023890a 0xf601c874b051a))))))) (q (q (q (q (q (q (w 0x182431087c90c75 0x12432e404b8086 0x10c0e486010096 0x12402f82928093) (w 0x110424084a90072 0x7c00184c3004a 0x8c45f885d0086 0x8e13b80270082)) (q (w 0xac422084810079 0x104012802304e6 0x7c00184c3004e 0x8e00c804310ba) (w 0xc01182cb0e7d 0xe021885d003e 0xe001844f00f1 0x22d200fc0550edd))) (q (q (w 0x9b432840038006 0x6dc02880bb0fa6 0x113c0198649015a 0x1974018815d05f6) (w 0x7d445f885d0086 0x22bc0008603115e 0x9600088b88047 0x76400388470859)) (q (w 0x11c315400782ba 0x1c3c88255085a 0x140c0ae82fb08e2 0x1dbc06e844f0066) (w 0x640fa88bf0112 0x22bc01180250086 0x1c001857c800f 0x1c00f8608800f)))) (q (q (q (w 0x15c30040079166 0xc2be8001000e 0x22cc457800700b6 0x1b42cf801a8007) (w 0x43c88600800f 0x189200dc8b30c4e 0x6c037401f8142 0x2600080088047)) (q (w 0xaa40c287c10585 0x961508065056e 0xaac02782630021 0x6b425c8483064a) (w 0x9e150811d03fa 0x84012883b0649 0x25c44c86330666 0x684094812d00e2))) (q (q (w 0xa840398027030a 0x15c431485eb0012 0x18042e6871f0b82 0x34320811d0002) (w 0x8c31b801b04fe 0xc31e84590c76 0x22cc31385110c7e 0x62401f40098c42)) (q (w 0x188401b893b111e 0x241c02281550372 0x17ac23888ad002a 0x18fc004801b0c52) (w 0x1ce42e6871f0a22 0xc31e84590b86 0x22cc31380010c02 0x189c0008601003e))))) (q (q (q (q (w 0x189a000c6411166 0x101c000800f1166 0x18a000c5110012 0x624013891311d6) (w 0x1c7c44785eb030a 0x124438c822b0b9a 0x19042e1873908e2 0xc31e84590136)) (q (w 0x244c04240098c52 0x8ac2e6871f015e 0x1ce423884910e32 0xc31e84590b86) (w 0x20c41338010801b 0x3401382a10332 0x24ac00481a1025a 0x223c037811d0c6e))) (q (q (w 0x1c641e085cd0e3e 0x26c32085c30e72 0x18a4001863d08b2 0x50414585128013) (w 0x42c02a837b04ee 0x2431d87f90c6e 0x1c6424883c105e6 0x2240fa862508e2)) (q (w 0x188422c85c30e72 0x18c431380030c7a 0x6fc00e400d8002 0xca431b82090762) (w 0x4c31580f101fe 0x16bc2b2823b002e 0xbc01685450a42 0x228445b807f00fa)))) (q (q (q (w 0x62c0c481550c02 0x17ac3ed81a1111e 0x14ac38f80010c62 0x14042e185970b9a) (w 0xc31e84590b92 0x189c0068625025e 0x36310863b03ea 0x24007c1f50c49)) (q (w 0x188400686270c7e 0x24fc315400990ba 0x2540058082801b 0xc0404280170186) (w 0x7240e382dd0c56 0x111421f835d0526 0x22dc01f857f09e6 0x17ac10b86010102))) (q (q (w 0xbcc2e6871f111e 0x1c6423884910456 0x22422c85c30e72 0x188431381f50c4a) (w 0x431880550012 0x1902005c0030c7a 0xac31981c9114a 0xcec05883af0762)) (q (w 0x7bc0f583d1010e 0x18ac0708017080e 0xdec1bb81b3038e 0x12442d4822b0016) (w 0x1c64238803f0782 0x22404088b7111e 0x7d431282170c02 0x1c7c39c855500aa)))))) (q (q (q (q (w 0x11642e685c30b96 0x2422285eb0c42 0x18c41b180030c7a 0x18c2005c6270002) (w 0x2e005800100ba 0x1244007c471001d 0x18f422c85c30e72 0x3c38b40118006)) (q (w 0xc31e8009088a 0x2940148620801f 0x30c39480050076 0x241a984450bd6) (w 0x1c7c2e0872f0002 0x1c28285cd09e6 0x1ce4495800f0916 0xc31e84590b86))) (q (q (w 0x4400586370c4e 0x86431840058c52 0x24243c940078002 0x18400380dd04ee) (w 0x4417980050c02 0x2c31b8009088a 0xc31e80010c62 0x20cc0a840058112)) (q (w 0x3431940078c66 0x43188067014e 0xa84001863d088a 0x3a40558006801b) (w 0xf8c01a838103a6 0x20f419282630842 0x68c3938185024e 0x1904150800d0172)))) (q (q (w 0xb7c17082dd1106 0x124431d82f300b2 0x11c41e083c9079e 0x7d449586250e32) (w 0x1ce4002885d0c7e 0x15c439787530e3e 0x11642e085cd0b86 0x189c00086310c52)) (q (w 0x18dc0048353088a 0x22cc001863d0016 0x32 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h28 h44 h52 h58 h64 h73 h84 h90 h91 h94 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s1788126 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1867,Z2850,(R Z3939 u14 14)⟩,⟨(R (R Z570 u28 28) u44 44),Z2126,(R u121 Z3142 121),Z4056⟩,⟨(R (R Z994 u28 28) u52 52),(R Z2351 u14 14),Z3388,Z4157⟩,⟨(R u94 Z1546 94),(R Z2616 u52 52),Z3754,(R u94 Z1546 94)⟩⟩,⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R u37 Z1906 37),Z2909,(R (R Z3960 u14 14) u84 84)⟩,⟨(R u7 Z713 7),Z2203,(R Z3234 u64 64),Z4087⟩,⟨(R u71 Z1172 71),Z2389,Z3501,(R u71 Z1172 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z2684,Z3787,(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R u37 (R u7 Z1973 7) 37),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z3979 u14 14)⟩,⟨Z776,Z2260,Z3293,Z4116⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z2460 u44 44) u64 64),Z3618,(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z1735,Z2753,Z3858,Z1735⟩⟩,⟨⟨(R u90 Z482 90),Z2049,(R (R Z3099 u122 122) u123 123),(R Z4001 u22 22)⟩,⟨Z880,(R u37 Z2281 37),Z3319,Z4139⟩,⟨(R Z1469 u30 30),(R (R Z2537 u81 81) u97 97),Z3668,(R Z1469 u30 30)⟩,⟨(R (R Z1817 u67 67) u97 97),Z2796,Z3880,(R (R Z1817 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 Z1876 37),Z2862,Z3946⟩,⟨Z593,(R (R Z2143 u44 44) u58 58),Z3158,Z4063⟩,⟨(R (R Z1046 u5 5) u22 22),Z2366,Z3432,Z4162⟩,⟨Z1556,Z2627,Z3759,Z1556⟩⟩,⟨⟨(R u7 Z306 7),(R u37 Z1911 37),(R u57 Z2920 57),(R Z3966 u14 14)⟩,⟨(R u7 Z725 7),(R Z2221 u123 123),Z3241,Z4097⟩,⟨Z1187,Z2404,Z3512,Z1187⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2696 u84 84),Z3817,(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 (R u71 Z1999 71) 101),(R u57 Z3010 57),(R Z3987 u84 84)⟩,⟨Z788,Z2264,Z3298,Z4124⟩,⟨(R u91 (R Z1388 u89 89) 91),Z2484,Z3633,(R u91 (R Z1388 u89 89) 91)⟩,⟨Z1755,Z2764,Z3862,Z1755⟩⟩,⟨⟨(R (R Z519 u9 9) u27 27),Z2058,Z3105,(R Z4006 u22 22)⟩,⟨Z917,(R u101 Z2307 101),Z3327,Z4143⟩,⟨(R u94 Z1475 94),(R (R Z2563 u52 52) u58 58),Z3708,(R u94 Z1475 94)⟩,⟨(R (R Z1839 u44 44) u52 52),Z2815,Z3895,(R (R Z1839 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨Z141,(R u101 Z1889 101),(R (R Z2880 u52 52) u64 64),Z3952⟩,⟨Z598,(R Z2167 u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4071⟩,⟨(R u7 Z1137 7),Z2370,Z3437,Z4166⟩,⟨(R Z1579 u27 27),(R Z2645 u123 123),Z3763,(R Z1579 u27 27)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1934 101),(R u57 Z2924 57),(R Z3971 u14 14)⟩,⟨(R u71 Z745 71),Z2252,Z3252,Z4106⟩,⟨Z1202,Z2418,Z3550,Z1202⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u37 Z2703 37),Z3826,(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z440,Z2025,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),(R Z3991 u84 84)⟩,⟨Z799,Z2268,Z3302,Z4130⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2488,Z3653,(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z2776 u22 22),Z3868,(R (R Z1763 u66 66) u97 97)⟩⟩,⟨⟨(R u91 Z529 91),(R u57 Z2076 57),(R u57 Z3112 57),(R Z4010 u22 22)⟩,⟨(R Z943 u27 27),Z2325,Z3337,Z4147⟩,⟨(R u94 (R u90 Z1533 90) 94),Z2583,Z3716,(R u94 (R u90 Z1533 90) 94)⟩,⟨Z1845,Z2830,Z3907,Z1845⟩⟩⟩,⟨⟨⟨Z163,(R u101 Z1896 101),Z2887,Z3956⟩,⟨(R Z649 u69 69),(R Z2191 u44 44),Z3211,Z4075⟩,⟨(R u7 Z1148 7),Z2382,Z3469,(R u7 Z1148 7)⟩,⟨(R u91 Z1598 91),Z2676,Z3778,(R u91 Z1598 91)⟩⟩,⟨⟨(R u7 Z339 7),(R u101 Z1939 101),(R (R u57 Z2929 57) u58 58),(R Z3975 u14 14)⟩,⟨Z758,Z2256,(R Z3262 u123 123),Z4111⟩,⟨(R u57 Z1253 57),Z2435,Z3614,(R u57 Z1253 57)⟩,⟨Z1728,(R u37 Z2716 37),Z3830,Z1728⟩⟩,⟨⟨(R u73 Z470 73),Z2031,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3995 u84 84)⟩,⟨Z810,Z2273,Z3309,Z4135⟩,⟨(R u91 Z1430 91),(R u57 Z2499 57),Z3661,(R u91 Z1430 91)⟩,⟨Z1791,Z2790,Z3876,Z1791⟩⟩,⟨⟨Z546,(R u121 Z2102 121),(R u57 Z3123 57),(R Z4014 u22 22)⟩,⟨Z973,Z2335,Z3382,Z4152⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z2591 u122 122),Z3722,(R u94 (R u90 Z1539 90) 94)⟩,⟨Z1858,Z2837,Z3927,Z1858⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z1868,Z2855,(R Z3940 u84 84)⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z2138 u44 44) u58 58),(R u121 Z3143 121),Z4058⟩,⟨(R (R Z995 u28 28) u52 52),(R Z2353 u14 14),Z3390,Z4159⟩,⟨(R u94 Z1550 94),(R Z2618 u52 52),Z3756,(R u94 Z1550 94)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),(R u37 Z1907 37),Z2910,(R (R Z3961 u14 14) u22 22)⟩,⟨(R u7 Z714 7),(R Z2217 u123 123),(R Z3235 u64 64),Z4089⟩,⟨(R u71 Z1174 71),Z2392,Z3508,(R u71 Z1174 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z2685,Z3789,(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R u37 (R u7 Z1974 7) 37),(R u57 Z3000 57),(R (R Z3980 u22 22) u84 84)⟩,⟨Z777,Z2261,Z3295,Z4118⟩,⟨(R u91 Z1372 91),(R (R Z2461 u44 44) u64 64),Z3619,(R u91 Z1372 91)⟩,⟨Z1749,Z2754,Z3859,Z1749⟩⟩,⟨⟨(R u90 Z485 90),Z2051,(R (R Z3100 u122 122) u123 123),(R Z4002 u22 22)⟩,⟨(R (R Z889 u22 22) u26 26),(R u37 Z2285 37),Z3321,Z4140⟩,⟨(R Z1470 u30 30),Z2541,Z3670,(R Z1470 u30 30)⟩,⟨Z1818,Z2806,Z3881,Z1818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 Z1879 37),Z2863,Z3948⟩,⟨Z595,Z2158,Z3166,Z4067⟩,⟨(R (R Z1070 u69 69) u81 81),Z2367,Z3433,Z4163⟩,⟨Z1557,(R Z2641 u123 123),Z3760,Z1557⟩⟩,⟨⟨(R u7 Z315 7),(R u37 Z1913 37),(R u57 Z2921 57),(R Z3968 u14 14)⟩,⟨(R u71 Z736 71),(R Z2222 u123 123),Z3246,Z4099⟩,⟨Z1191,Z2408,Z3515,Z1191⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z2697 u84 84),Z3820,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z386,(R u101 (R u71 Z2000 71) 101),(R u57 Z3011 57),(R Z3988 u84 84)⟩,⟨Z791,Z2265,Z3299,Z4126⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2485,Z3645,(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨(R (R Z1760 u66 66) u97 97),Z2765,Z3863,(R (R Z1760 u66 66) u97 97)⟩⟩,⟨⟨(R u91 (R u73 Z522 73) 91),Z2064,(R u57 Z3106 57),(R Z4007 u22 22)⟩,⟨Z921,(R u101 Z2310 101),Z3328,Z4144⟩,⟨(R u94 Z1477 94),(R (R Z2565 u52 52) u58 58),Z3710,(R u94 Z1477 94)⟩,⟨(R (R Z1842 u44 44) u52 52),Z2817,(R Z3897 u14 14),(R (R Z1842 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨Z155,(R u101 Z1891 101),(R (R Z2881 u52 52) u64 64),Z3953⟩,⟨(R (R (R Z621 u5 5) u9 9) u14 14),(R Z2168 u122 122),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4072⟩,⟨(R u7 Z1139 7),Z2372,Z3439,Z4167⟩,⟨(R u91 Z1586 91),(R Z2646 u123 123),Z3764,(R u91 Z1586 91)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1936 101),(R u57 Z2926 57),(R Z3972 u14 14)⟩,⟨(R u71 Z748 71),Z2253,(R Z3258 u123 123),Z4107⟩,⟨(R Z1205 u22 22),Z2420,Z3589,(R Z1205 u22 22)⟩,⟨Z1712,(R u37 Z2706 37),Z3827,Z1712⟩⟩,⟨⟨Z455,Z2028,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),(R Z3992 u84 84)⟩,⟨Z802,Z2269,Z3303,Z4132⟩,⟨(R u91 (R u90 Z1421 90) 91),(R u57 Z2490 57),Z3654,(R u91 (R u90 Z1421 90) 91)⟩,⟨Z1765,Z2780,Z3873,Z1765⟩⟩,⟨⟨(R u91 (R u73 Z531 73) 91),(R u121 Z2093 121),(R u57 Z3116 57),(R Z4011 u22 22)⟩,⟨(R u91 Z961 91),Z2329,Z3339,Z4149⟩,⟨(R u94 Z1534 94),Z2586,Z3718,(R u94 Z1534 94)⟩,⟨Z1846,Z2832,Z3921,Z1846⟩⟩⟩,⟨⟨⟨Z164,(R u101 Z1901 101),Z2906,Z3957⟩,⟨(R u94 Z681 94),(R Z2193 u44 44),Z3230,Z4077⟩,⟨(R u7 Z1149 7),Z2383,Z3489,(R u7 Z1149 7)⟩,⟨Z1603,Z2678,Z3780,Z1603⟩⟩,⟨⟨(R u7 Z341 7),Z1957,(R u121 Z2939 121),(R Z3976 u14 14)⟩,⟨Z764,Z2257,(R Z3263 u123 123),Z4112⟩,⟨(R u94 (R u90 Z1325 90) 94),Z2437,Z3615,(R u94 (R u90 Z1325 90) 94)⟩,⟨Z1729,(R u101 Z2729 101),Z3833,Z1729⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z2033,Z3095,(R Z3996 u84 84)⟩,⟨(R u1 Z814 1),Z2274,Z3313,Z4136⟩,⟨(R u90 Z1433 90),(R u121 Z2516 121),Z3663,(R u90 Z1433 90)⟩,⟨Z1799,Z2791,Z3877,Z1799⟩⟩,⟨⟨Z547,(R u121 (R u73 Z2106 73) 121),(R u121 Z3132 121),(R Z4015 u22 22)⟩,⟨Z982,Z2341,Z3384,Z4154⟩,⟨(R u94 (R u90 Z1543 90) 94),(R Z2592 u122 122),Z3742,(R u94 (R u90 Z1543 90) 94)⟩,⟨Z1859,Z2839,Z3931,Z1859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1869,Z2856,(R Z3941 u22 22)⟩,⟨(R (R Z572 u28 28) u44 44),(R (R Z2140 u44 44) u58 58),(R u121 Z3144 121),Z4059⟩,⟨(R (R Z996 u28 28) u52 52),Z2356,Z3415,Z4160⟩,⟨Z1553,(R Z2619 u52 52),Z3757,Z1553⟩⟩,⟨⟨Z293,(R u37 Z1908 37),Z2911,(R Z3964 u14 14)⟩,⟨(R u7 Z722 7),(R Z2219 u123 123),(R Z3236 u64 64),Z4091⟩,⟨(R u71 Z1175 71),Z2394,Z3509,(R u71 Z1175 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z2687,Z3791,(R (R Z1630 u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R u101 (R u71 Z1988 71) 101),(R u57 Z3001 57),(R Z3983 u84 84)⟩,⟨Z778,Z2262,Z3296,Z4120⟩,⟨(R u91 Z1373 91),Z2482,Z3620,(R u91 Z1373 91)⟩,⟨Z1750,Z2755,Z3860,Z1750⟩⟩,⟨⟨Z493,Z2054,(R (R Z3101 u122 122) u123 123),(R Z4003 u22 22)⟩,⟨(R u90 Z908 90),(R u37 Z2291 37),Z3322,Z4141⟩,⟨(R Z1471 u30 30),Z2560,Z3689,(R Z1471 u30 30)⟩,⟨Z1819,Z2808,Z3883,Z1819⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 Z1880 37),Z2869,Z3949⟩,⟨Z596,(R Z2164 u122 122),(R (R Z3179 u58 58) u64 64),Z4068⟩,⟨(R u94 Z1113 94),Z2368,Z3434,Z4164⟩,⟨Z1562,(R Z2642 u123 123),Z3761,Z1562⟩⟩,⟨⟨(R u7 Z316 7),(R u101 Z1932 101),(R u57 Z2922 57),(R Z3969 u14 14)⟩,⟨(R u71 Z739 71),Z2250,Z3247,Z4103⟩,⟨Z1199,Z2411,Z3519,Z1199⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z2698 u84 84),Z3823,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z2011,(R u57 Z3013 57),(R Z3989 u84 84)⟩,⟨Z795,Z2266,Z3300,Z4127⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2486,Z3651,(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R (R Z1761 u66 66) u97 97),Z2767,Z3864,(R (R Z1761 u66 66) u97 97)⟩⟩,⟨⟨(R u73 Z523 73),(R u57 Z2067 57),(R u57 Z3110 57),(R Z4008 u22 22)⟩,⟨Z924,(R u101 Z2311 101),Z3333,Z4145⟩,⟨(R u94 (R u90 Z1531 90) 94),(R (R Z2567 u52 52) u58 58),Z3712,(R u94 (R u90 Z1531 90) 94)⟩,⟨(R (R Z1843 u44 44) u52 52),Z2824,(R Z3899 u84 84),(R (R Z1843 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨Z158,(R u101 Z1892 101),(R (R Z2884 u52 52) u64 64),Z3954⟩,⟨(R u73 Z626 73),(R Z2169 u122 122),(R u94 Z3200 94),Z4073⟩,⟨(R u7 Z1145 7),Z2373,Z3443,(R u7 Z1145 7)⟩,⟨(R u91 Z1592 91),Z2674,Z3775,(R u91 Z1592 91)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u101 Z1937 101),(R u57 Z2927 57),(R Z3973 u14 14)⟩,⟨(R u71 Z749 71),Z2254,(R Z3259 u123 123),Z4108⟩,⟨Z1212,Z2430,Z3610,Z1212⟩,⟨Z1723,(R u37 Z2710 37),Z3828,Z1723⟩⟩,⟨⟨(R (R (R Z465 u9 9) u14 14) u26 26),Z2029,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R Z3993 u84 84)⟩,⟨Z807,Z2270,Z3307,Z4133⟩,⟨(R u91 (R u90 Z1423 90) 91),(R u57 Z2493 57),Z3656,(R u91 (R u90 Z1423 90) 91)⟩,⟨Z1773,Z2784,Z3874,Z1773⟩⟩,⟨⟨(R u91 (R u73 Z535 73) 91),(R u121 Z2096 121),(R u57 Z3117 57),(R Z4012 u22 22)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2330,Z3351,Z4150⟩,⟨(R u94 (R u90 Z1537 90) 94),(R Z2588 u122 122),Z3719,(R u94 (R u90 Z1537 90) 94)⟩,⟨Z1853,Z2833,Z3923,Z1853⟩⟩⟩,⟨⟨⟨Z185,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2907,Z3958⟩,⟨(R u94 Z688 94),(R Z2194 u44 44),(R Z3232 u64 64),Z4078⟩,⟨(R u71 Z1163 71),Z2385,Z3491,(R u71 Z1163 71)⟩,⟨Z1606,Z2679,Z3782,Z1606⟩⟩,⟨⟨(R u7 Z342 7),(R u37 (R u7 Z1962 7) 37),(R u121 Z2940 121),(R Z3977 u14 14)⟩,⟨Z768,Z2258,Z3291,Z4113⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z2456 u44 44) u64 64),Z3616,(R u94 (R u90 Z1326 90) 94)⟩,⟨Z1732,(R u101 Z2738 101),Z3835,Z1732⟩⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z2034,Z3096,(R Z3997 u84 84)⟩,⟨Z864,Z2276,Z3314,Z4137⟩,⟨(R u90 Z1436 90),(R u121 Z2519 121),Z3665,(R u90 Z1436 90)⟩,⟨(R (R Z1813 u67 67) u97 97),Z2792,Z3878,(R (R Z1813 u67 67) u97 97)⟩⟩,⟨⟨Z557,(R u121 (R u73 Z2109 73) 121),(R u121 Z3136 121),(R Z4016 u22 22)⟩,⟨(R (R Z992 u28 28) u52 52),Z2343,Z3385,Z4155⟩,⟨(R u94 (R u90 Z1544 90) 94),Z2594,Z3746,(R u94 (R u90 Z1544 90) 94)⟩,⟨Z1864,Z2841,Z3933,Z1864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u37 Z1873 37),Z2859,Z3944⟩,⟨Z579,(R (R Z2141 u44 44) u58 58),(R u121 Z3150 121),Z4061⟩,⟨Z1041,Z2362,Z3427,Z4161⟩,⟨Z1555,Z2621,Z3758,Z1555⟩⟩,⟨⟨(R u7 Z304 7),(R u37 Z1910 37),(R u57 Z2919 57),(R Z3965 u14 14)⟩,⟨(R u7 Z723 7),(R Z2220 u123 123),Z3239,Z4095⟩,⟨Z1182,Z2401,Z3510,Z1182⟩,⟨(R (R Z1631 u28 28) u64 64),Z2690,Z3816,(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R u101 (R u71 Z1997 71) 101),(R u57 Z3002 57),(R Z3985 u84 84)⟩,⟨(R Z780 u14 14),Z2263,Z3297,Z4122⟩,⟨(R u91 Z1384 91),Z2483,Z3632,(R u91 Z1384 91)⟩,⟨Z1752,Z2758,Z3861,Z1752⟩⟩,⟨⟨Z500,Z2057,(R (R Z3102 u122 122) u123 123),(R Z4005 u22 22)⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R u101 Z2304 101),Z3324,Z4142⟩,⟨(R Z1472 u30 30),(R (R Z2562 u52 52) u58 58),Z3707,(R Z1472 u30 30)⟩,⟨Z1831,Z2811,Z3885,Z1831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 (R Z1888 u5 5) 37),Z2875,Z3951⟩,⟨Z597,(R Z2166 u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4070⟩,⟨(R u94 Z1119 94),Z2369,Z3436,Z4165⟩,⟨Z1563,(R Z2644 u123 123),Z3762,Z1563⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z1933 101),(R u57 Z2923 57),(R Z3970 u14 14)⟩,⟨(R u71 Z740 71),Z2251,Z3251,Z4105⟩,⟨Z1200,Z2414,Z3545,Z1200⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2700,Z3824,(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z2023,Z3052,(R Z3990 u84 84)⟩,⟨Z797,Z2267,Z3301,Z4128⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2487,Z3652,(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨(R (R Z1762 u66 66) u97 97),Z2770,Z3866,(R (R Z1762 u66 66) u97 97)⟩⟩,⟨⟨(R u91 Z525 91),(R u57 Z2070 57),(R u57 Z3111 57),(R Z4009 u22 22)⟩,⟨(R Z938 u27 27),(R u101 Z2313 101),Z3335,Z4146⟩,⟨(R u94 (R u90 Z1532 90) 94),Z2577,Z3713,(R u94 (R u90 Z1532 90) 94)⟩,⟨(R (R Z1844 u44 44) u52 52),Z2829,(R Z3901 u22 22),(R (R Z1844 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨Z161,(R u101 Z1895 101),(R (R Z2885 u52 52) u64 64),Z3955⟩,⟨(R u73 Z632 73),Z2170,(R Z3205 u122 122),Z4074⟩,⟨(R u7 Z1146 7),Z2379,Z3446,(R u7 Z1146 7)⟩,⟨(R u91 Z1597 91),Z2675,Z3776,(R u91 Z1597 91)⟩⟩,⟨⟨Z334,(R u101 Z1938 101),(R u57 Z2928 57),(R Z3974 u14 14)⟩,⟨(R u71 Z751 71),Z2255,(R Z3260 u123 123),Z4110⟩,⟨Z1224,Z2432,Z3613,Z1224⟩,⟨Z1726,(R u37 Z2712 37),Z3829,Z1726⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z2030,(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),(R Z3994 u84 84)⟩,⟨Z808,Z2271,Z3308,Z4134⟩,⟨(R u91 (R u90 Z1424 90) 91),(R u57 Z2497 57),Z3658,(R u91 (R u90 Z1424 90) 91)⟩,⟨Z1788,Z2786,Z3875,Z1788⟩⟩,⟨⟨(R u91 Z538 91),(R u121 (R u73 Z2100 73) 121),(R u57 Z3118 57),(R Z4013 u22 22)⟩,⟨Z971,Z2332,Z3353,Z4151⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z2589 u122 122),Z3721,(R u94 (R u90 Z1538 90) 94)⟩,⟨Z1854,Z2834,Z3925,Z1854⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z1905,Z2908,Z3959⟩,⟨(R u7 Z710 7),(R Z2195 u44 44),(R Z3233 u64 64),Z4085⟩,⟨(R u71 Z1169 71),Z2388,Z3500,(R u71 Z1169 71)⟩,⟨Z1614,Z2681,Z3784,Z1614⟩⟩,⟨⟨(R u7 Z343 7),(R u37 (R u7 Z1971 7) 37),(R u121 Z2942 121),(R Z3978 u14 14)⟩,⟨Z775,Z2259,Z3292,Z4114⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z2458 u44 44) u64 64),Z3617,(R u94 (R u90 Z1331 90) 94)⟩,⟨Z1734,Z2748,Z3854,Z1734⟩⟩,⟨⟨(R u90 Z478 90),Z2035,Z3097,(R Z3998 u84 84)⟩,⟨Z868,(R u37 Z2278 37),Z3318,Z4138⟩,⟨Z1439,(R u121 Z2525 121),Z3666,Z1439⟩,⟨(R (R Z1814 u67 67) u97 97),Z2795,Z3879,(R (R Z1814 u67 67) u97 97)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z2117,(R u121 Z3137 121),Z4054⟩,⟨(R Z993 u52 52),Z2346,Z3386,Z4156⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z2615 u52 52),Z3749,(R u94 (R u90 Z1545 90) 94)⟩,⟨Z1865,Z2843,Z3935,Z1865⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
