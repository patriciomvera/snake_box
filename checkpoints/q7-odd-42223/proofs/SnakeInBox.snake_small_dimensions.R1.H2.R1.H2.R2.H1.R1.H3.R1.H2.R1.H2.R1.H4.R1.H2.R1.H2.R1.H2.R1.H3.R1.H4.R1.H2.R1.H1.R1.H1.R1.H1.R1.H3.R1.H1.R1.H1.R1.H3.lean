import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2481076 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116558702215196) (lf 155653) (lf 155653)) (lf 1351717) (lf 864793395251757214) (lf 9076870068535266164902)) (node (lf 2214731785) (lf 22542605918217) (lf 13758931085) (lf 16040960209)) (node (lf 118209782210711) (lf 495422350444281894) (lf 1794139) (lf 17114816731)) (node (lf 2080595991) (lf 64874877435942) (lf 1144037465621479582) (lf 3244331))) (node (node (node (lf 9463472261) (lf 1409068) (lf 9463472261) (lf 9463472261)) (lf 55528894275589) (lf 17248559293) (lf 15638241449)) (node (lf 7674638256168252833928) (lf 32438747504683) (lf 5839167571) (lf 974931)) (node (lf 87971199107208) (lf 35737416605713) (lf 14967070875) (lf 9445881521099734106334)) (node (lf 35736342749213) (lf 549471593488007194) (lf 141302345474257) (lf 3342663))) (node (node (node (lf 84122371432581) (lf 123157785346106) (lf 84122371432581) (lf 84122371432581)) (lf 125906229502117) (lf 125358017388676) (lf 9224444023324234498218)) (node (lf 46732801122323) (lf 1053944579064422562) (lf 50583239802900) (lf 2056419)) (node (lf 120407060603027) (lf 106114751733905) (lf 121510733455517) (lf 3178761)) (node (lf 87046201075363972919820304) (lf 11658630518499585720348) (lf 15772459235) (lf 3277149))) (node (node (node (lf 112711552868493) (lf 125358687682646) (lf 112711552868493) (lf 112711552868493)) (lf 10847144907794660253730) (lf 1925325) (lf 69826438324271)) (node (lf 30238650343447) (lf 95119232770189) (lf 531472590289027094) (lf 7986798679)) (node (lf 88521223397517) (lf 29140480991253) (lf 69825498701855) (lf 3227927)) (node (lf 123708011454609) (lf 12953542839) (lf 9003074085041039229092) (lf 3309935)))) (node (node (node (node (lf 1204357) (lf 98967321215016) (lf 1204357) (lf 1204357)) (lf 29140078338083) (lf 1144019870683611294) (lf 7047274597)) (node (lf 5436088337) (lf 468400752277372964) (lf 8707854109071898083468) (lf 15906709713)) (node (lf 963870386419851410) (lf 11745452199) (lf 6241869851) (lf 2089087)) (node (lf 10805829787) (lf 12282290327) (lf 53332690051105) (lf 3244337))) (node (node (node (lf 13221601413) (lf 117659824472116) (lf 13221601413) (lf 13221601413)) (lf 99517145063587) (lf 5704884293) (lf 7315742763)) (node (lf 5570207763) (lf 10994736881380318601250) (lf 5839151123) (lf 1007667)) (node (lf 972865490711134344) (lf 97318524526761) (lf 1810525) (lf 17248821441)) (node (lf 53330676293663) (lf 1126003273486385306) (lf 9445746397716005191888) (lf 3260747))) (node (node (node (lf 83572548509828) (lf 116561118134336) (lf 83572548509828) (lf 83572548509828)) (lf 8412490009117514285188) (lf 1753287) (lf 13429720636300764741676)) (node (lf 29138736029701) (lf 59926672416811) (lf 134705007239381) (lf 16443547861)) (node (lf 120409073868947) (lf 3691421747) (lf 121510330736797) (lf 3162383)) (node (lf 106113677910169) (lf 106115557187765) (lf 15772442787) (lf 3277151))) (node (node (node (lf 918828891648401540) (lf 125359358771296) (lf 918828891648401540) (lf 918828891648401540)) (lf 100617059377319) (lf 5436448837) (lf 16040943847)) (node (lf 47832447049751) (lf 8707709976289488486564) (lf 9076798002144061571222) (lf 17114783959)) (node (lf 121508719763613) (lf 29140413874196) (lf 69825364418591) (lf 3277083)) (node (lf 1335331) (lf 12953510063) (lf 9003074085041038983332) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 125355600674856) (lf 1089541) (lf 1089541)) (lf 24741763391493) (lf 35738154827808) (lf 7047274537)) (node (lf 10805715085) (lf 128104447385737) (lf 53331750395921) (lf 1153052362330144976)) (node (lf 18143619768329) (lf 16040452263) (lf 6107586587) (lf 69827176611934)) (node (lf 10671579287) (lf 1531963) (lf 53332622934048) (lf 3178813))) (node (node (node (lf 22541666164741) (lf 105565330604086) (lf 22541666164741) (lf 22541666164741)) (lf 125906229436579) (lf 6778560517) (lf 7181459499)) (node (lf 3025491222364862709779) (lf 102815948431523) (lf 14295916691) (lf 549504032302579762)) (node (lf 32437539397651) (lf 11879702697) (lf 53332555767885) (lf 3195139)) (node (lf 35736342732817) (lf 35738222026781) (lf 9445746396616225063072) (lf 3211601))) (node (node (node (lf 24740957921293) (lf 1572928) (lf 24740957921293) (lf 24740957921293)) (lf 56627600613411) (lf 5436383241) (lf 130307900350637)) (node (lf 46731190509573) (lf 33538393350181) (lf 1098997070630109380) (lf 2023543)) (node (lf 18143888236565) (lf 3959873587) (lf 995415378645057692) (lf 3293455)) (node (lf 106113677893785) (lf 103916399665309) (lf 486445941139456036) (lf 3244397))) (node (node (node (lf 148437157003280) (lf 139653278580836) (lf 148437157003280) (lf 148437157003280)) (lf 127005875298467) (lf 7315497029) (lf 16040911023)) (node (lf 87421443301523) (lf 8707709976289488437388) (lf 123709622509781) (lf 16577650871)) (node (lf 990895282853224602) (lf 12617949348) (lf 123710025195735) (lf 3326241)) (node (lf 3422871587) (lf 17114341535) (lf 4353927054535982596134) (lf 116558433779736)))) (node (node (node (node (lf 2483200005) (lf 102266124582956) (lf 2483200005) (lf 2483200005)) (lf 55528088969221) (lf 4362469408) (lf 860201)) (node (lf 14026940553) (lf 1044928033423917192) (lf 14027432081) (lf 1153052362061512880)) (node (lf 17593863946248) (lf 35737416622125) (lf 16846135515) (lf 17249067259)) (node (lf 14966579351) (lf 549472143847866410) (lf 141302345490653) (lf 3326269))) (node (node (node (lf 1677860873) (lf 1490998) (lf 1677860873) (lf 1677860873)) (lf 99517145063557) (lf 125908377247941) (lf 16846266603)) (node (lf 29138736029715) (lf 129205167022243) (lf 1744981) (lf 2007251)) (node (lf 10404369013426501148690) (lf 11879686313) (lf 12839366271999406604316) (lf 3285391)) (node (lf 53328528744465) (lf 35738221977645) (lf 6778806307) (lf 3342675))) (node (node (node (lf 86321394720901) (lf 126458065109076) (lf 86321394720901) (lf 86321394720901)) (lf 30239724199971) (lf 57179973910536) (lf 130307497500845)) (node (lf 83418980732527781374738436) (lf 59927477723173) (lf 52232641470487) (lf 974903)) (node (lf 51131384602653) (lf 3959840787) (lf 69825498701915) (lf 3227925)) (node (lf 123708011454621) (lf 106115557073053) (lf 130307766132901) (lf 3211631))) (node (node (lf 11678236816) (lf 1035927981531660455) (lf 14832771277) (lf 140203773452463)) (node (lf 118208171548823) (lf 7449485359) (lf 123159866687700) (lf 8523833403)) (node (lf 1302559) (lf 134153036538020) (lf 123710025162911) (lf 3309863)) (node (lf 11476967587) (lf 17114292399) (lf 9076870068535266394310) (lf 94568469331996))))) (node (node (node (node (node (lf 286725) (lf 117658213859356) (lf 286725) (lf 286725)) (lf 24741763391523) (lf 1144019870952112302) (lf 9076870067985174806694)) (node (lf 3288473609) (lf 26940786663433) (lf 15906611405) (lf 16040960177)) (node (lf 819742003801809042) (lf 11879702699) (lf 6376104027) (lf 17114816699)) (node (lf 6375596059) (lf 64874877435926) (lf 1144036915530088606) (lf 3309867))) (node (node (node (lf 11074084997) (lf 100067638165556) (lf 11074084997) (lf 11074084997)) (lf 88253503491431971867082756) (lf 17248559265) (lf 128108541542568)) (node (lf 1204243) (lf 32438613270563) (lf 6107603027) (lf 974899)) (node (lf 972865490711134344) (lf 35737416572945) (lf 14698569883) (lf 17249067233)) (node (lf 53328528793629) (lf 12685107371) (lf 123709890896033) (lf 3162443))) (node (node (node (lf 92918464454789) (lf 126456320278586) (lf 92918464454789) (lf 92918464454789)) (lf 125905692565637) (lf 1630279) (lf 1941613)) (node (lf 15944596496389) (lf 1417261) (lf 46734747664404) (lf 2056403)) (node (lf 120409073885339) (lf 12953460905) (lf 123709890928845) (lf 3211529)) (node (lf 88521357631641) (lf 11658630518499585654812) (lf 15369789603) (lf 3162463))) (node (node (node (lf 95118293049477) (lf 126458199326806) (lf 95118293049477) (lf 95118293049477)) (lf 10847144912193109418018) (lf 1925339) (lf 69826438291503)) (node (lf 47830836387863) (lf 130304812884133) (lf 531476438915268630) (lf 7986798647)) (node (lf 103914654638235) (lf 33538661720085) (lf 69825364451415) (lf 3277079)) (node (lf 7084274890716363292816) (lf 12953542831) (lf 8707908163813707907236) (lf 3342703)))) (node (node (node (node (lf 1335429) (lf 100066832859176) (lf 1335429) (lf 1335429)) (lf 55528357404707) (lf 1144016572148727966) (lf 57731273498665)) (node (lf 5436219409) (lf 468396903785332744) (lf 1712209) (lf 15906709681)) (node (lf 1253401) (lf 1433771) (lf 6376087635) (lf 69827243663455)) (node (lf 10805829783) (lf 16577388695) (lf 53332689952801) (lf 3260721))) (node (node (node (lf 13221798021) (lf 1474612) (lf 13221798021) (lf 13221798021)) (lf 125905424130211) (lf 6778626117) (lf 7449960547)) (node (lf 1812127763) (lf 96218878664867) (lf 12470404365078758055954) (lf 811091)) (node (lf 118757994471560) (lf 106114751783085) (lf 53332555817045) (lf 141304291655872)) (node (lf 18143888220177) (lf 1548349) (lf 9445746397716005191840) (lf 3293515))) (node (node (node (lf 92368641532036) (lf 117660629778496) (lf 92368641532036) (lf 92368641532036)) (lf 8412526037914533249156) (lf 1884359) (lf 1639370194860736556)) (node (lf 46730922074117) (lf 33538124898341) (lf 9003002018649834406084) (lf 16443547829)) (node (lf 981886983952629915) (lf 3959857203) (lf 1008927827197329612) (lf 3211535)) (node (lf 123705863954585) (lf 106115557187757) (lf 1876069) (lf 3318163))) (node (node (node (lf 918828892453707908) (lf 126458870415456) (lf 918828892453707908) (lf 918828892453707908)) (lf 127005338443943) (lf 6241787981) (lf 17114718443)) (node (lf 10256632915856673923090) (lf 8707655931444491223180) (lf 9076770979996205891734) (lf 17114783927)) (node (lf 121508719730829) (lf 270245118056103956) (lf 12913153249393756520478) (lf 3326235)) (node (lf 2617548835) (lf 12953510047) (lf 1892455) (lf 92369177608216)))) (node (node (node (node (lf 1409359877) (lf 126455112319016) (lf 1409359877) (lf 1409359877)) (lf 55528357437477) (lf 4362567728) (lf 860261)) (node (lf 11879456909) (lf 792726454291169416) (lf 6510223377) (lf 1153052362330144944)) (node (lf 18143619751945) (lf 1958063) (lf 4501428942933745877018) (lf 69827176546398)) (node (lf 1302683) (lf 67624059232299) (lf 53332622835744) (lf 3195197))) (node (node (node (lf 1677795333) (lf 116560447045686) (lf 1677795333) (lf 1677795333)) (lf 99517413531813) (lf 55531042086981) (lf 4501501009324950700074)) (node (lf 10403111059) (lf 129204227498147) (lf 14698602707) (lf 2023669)) (node (lf 50031738724379) (lf 12953460911) (lf 53332555767837) (lf 3227907)) (node (lf 53328528777233) (lf 33539064504365) (lf 1859683) (lf 3244369))) (node (node (node (lf 24740957888517) (lf 117661971955796) (lf 24740957888517) (lf 24740957888517)) (lf 30239724216359) (lf 57179973926980) (lf 15906676941)) (node (lf 46732801187861) (lf 59926672416805) (lf 1098999269653364932) (lf 1040503)) (node (lf 18143888187405) (lf 3691405347) (lf 1008927826794610844) (lf 3326223)) (node (lf 123705863938201) (lf 103916399599773) (lf 468429893160960036) (lf 3309933))) (node (node (node (lf 1302673) (lf 1884262) (lf 1302673) (lf 1302673)) (lf 127005875364007) (lf 7315628109) (lf 17114718383)) (node (lf 100615582834835) (lf 1433647) (lf 119311441764505) (lf 2056315)) (node (lf 8117414157133615939724) (lf 134153036538020) (lf 140202833862875) (lf 3178789)) (node (lf 6644129827) (lf 12550856879) (lf 4353900032388126785574) (lf 117657945423896)))) (node (node (node (node (lf 4630683653) (lf 105564659515436) (lf 4630683653) (lf 4630683653)) (lf 29140078338053) (lf 35738154827808) (lf 15638257893)) (node (lf 11879587985) (lf 1044931881915957384) (lf 15101206673) (lf 1153051262549885104)) (node (lf 17593863929864) (lf 35737416622121) (lf 14832853147) (lf 17114816735)) (node (lf 1826975) (lf 549472143847866394) (lf 123710025212065) (lf 3350935))) (node (node (node (lf 2751602697) (lf 139650191573046) (lf 2751602697) (lf 2751602697)) (lf 125906229469349) (lf 125908377182341) (lf 15906726059)) (node (lf 46730922074131) (lf 837765199746654370) (lf 46734814781461) (lf 2056439)) (node (lf 87421711769747) (lf 106114751766673) (lf 12839352759550854397980) (lf 3293443)) (node (lf 53330676293657) (lf 35738221977629) (lf 7181492323) (lf 3178845))) (node (node (node (lf 95117487743109) (lf 1736788) (lf 95117487743109) (lf 95117487743109)) (lf 56628540137507) (lf 876635) (lf 1067481769849749676)) (node (lf 1237015) (lf 2213825486369090469900) (lf 52232641372183) (lf 8523800679)) (node (lf 51131384569877) (lf 1482805) (lf 53332690034719) (lf 3277077)) (node (lf 106113677861009) (lf 103915996946589) (lf 128108474179749) (lf 3244399))) (node (node (lf 1187857) (lf 1035927981531652258) (lf 15906513101) (lf 1144045712696983726)) (node (lf 118209782161559) (lf 3154468903) (lf 119311374647448) (lf 8255266875)) (node (lf 2214846491) (lf 1499191) (lf 140202833862815) (lf 3326247)) (node (lf 15235063971) (lf 17114292383) (lf 9076870068535266394278) (lf 98966515908636))))) (node (node (node (node (node (lf 286739) (lf 1277980) (lf 286739) (lf 286739)) (lf 29139809902627) (lf 1144019870952112286) (lf 1908841)) (node (lf 5435957257) (lf 26940786647049) (lf 14832738445) (lf 17248936169)) (node (lf 963857191877664914) (lf 11879702695) (lf 6241869907) (lf 16846250171)) (node (lf 6375596055) (lf 531454995955236886) (lf 1843297) (lf 3326251))) (node (node (node (lf 13221568645) (lf 102266661453876) (lf 13221568645) (lf 13221568645)) (lf 88255274378863047984037892) (lf 1153027620096835744) (lf 1925227)) (node (lf 1543675923) (lf 58827831877675) (lf 5704933395) (lf 1007715)) (node (lf 118757994471574) (lf 11215841098488869093392) (lf 16846119067) (lf 17249067201)) (node (lf 35736342749209) (lf 12550758555) (lf 141302345474209) (lf 3195211))) (node (node (node (lf 92919001325701) (lf 1523770) (lf 92919001325701) (lf 92919001325701)) (lf 125906229436549) (lf 6912925767) (lf 59930565189677)) (node (lf 29139004497941) (lf 26941055131685) (lf 50583239688212) (lf 1859795)) (node (lf 102815008776339) (lf 11879653521) (lf 123709890928797) (lf 3227913)) (node (lf 106113677910173) (lf 11658617006051033448476) (lf 15772475619) (lf 3211615))) (node (node (node (lf 112711552966797) (lf 1753174) (lf 112711552966797) (lf 112711552966797)) (lf 100616656707747) (lf 15705260236) (lf 1648378493627318318)) (node (lf 47832447000599) (lf 130303739076749) (lf 9076798002144061571270) (lf 7986667575)) (node (lf 121506572230797) (lf 32988906012708) (lf 52232909938719) (lf 3195163)) (node (lf 8265006124671624773776) (lf 12953542815) (lf 9003056068993060733092) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 116559507521576) (lf 1335443) (lf 1335443)) (lf 55528894275619) (lf 1581121) (lf 860263)) (node (lf 2951695242168969035784) (lf 468400752277372936) (lf 6510223437) (lf 15906513073)) (node (lf 18143619768341) (lf 16040452267) (lf 8255168603) (lf 572024230805094494)) (node (lf 1319071) (lf 135801968320663) (lf 53332555735073) (lf 3309873))) (node (node (node (lf 882795696314450053) (lf 139650057355316) (lf 882795696314450053) (lf 882795696314450053)) (lf 99517413499043) (lf 6778691653) (lf 8255299691)) (node (lf 3422740499) (lf 102816082665643) (lf 14430150867) (lf 811059)) (node (lf 1269787) (lf 11879702701) (lf 53332555816989) (lf 3162371)) (node (lf 35736342732825) (lf 35738222026805) (lf 9445746397716005126304) (lf 3342667))) (node (node (node (lf 92369178402948) (lf 125357211287616) (lf 92369178402948) (lf 92369178402948)) (lf 1368103) (lf 5436399685) (lf 15906726117)) (node (lf 46732801155093) (lf 59926403964965) (lf 990910679573217476) (lf 16443416757)) (node (lf 981886983952621714) (lf 3557187619) (lf 1008927827197329564) (lf 3244303)) (node (lf 123708011454623) (lf 106115557187741) (lf 55531981545509) (lf 3342687))) (node (node (node (lf 385041) (lf 1835104) (lf 385041) (lf 385041)) (lf 127005875314855) (lf 7315529805) (lf 16040943791)) (node (lf 10256777031044749778962) (lf 8707709976289488486540) (lf 9076798002144061472918) (lf 16577781975)) (node (lf 846764701413228684) (lf 32988905898004) (lf 12913288357932669026334) (lf 3178785)) (node (lf 2885984291) (lf 17114341559) (lf 61029808136231) (lf 98966247473176)))) (node (node (node (node (lf 2483101701) (lf 1376296) (lf 2483101701) (lf 2483101701)) (lf 29139809902597) (lf 4362567712) (lf 7047258153)) (node (lf 10805715081) (lf 1044931881915957412) (lf 1513262256791060496) (lf 1071986469257216176)) (node (lf 17593863946260) (lf 1450033) (lf 14967087323) (lf 69826908110942)) (node (lf 14966579355) (lf 67624059232283) (lf 53332488618016) (lf 3244349))) (node (node (node (lf 2751537157) (lf 117659958689846) (lf 2751537157) (lf 2751537157)) (lf 95119098552453) (lf 55531042021381) (lf 16040960235)) (node (lf 115459056910483) (lf 129205167038635) (lf 14430134419) (lf 2056437)) (node (lf 10404368998033204142098) (lf 106114751766697) (lf 53332555702301) (lf 3252619)) (node (lf 53330676293661) (lf 33539064504349) (lf 6913040483) (lf 3227987))) (node (node (node (lf 42334217805837) (lf 123159530176596) (lf 42334217805837) (lf 42334217805837)) (lf 56628003282983) (lf 57179302821896) (lf 15906676909)) (node (lf 46732801122309) (lf 59927477755949) (lf 1098999269854716100) (lf 974951)) (node (lf 33537319477269) (lf 3691405331) (lf 1826911) (lf 3178773)) (node (lf 106113677893777) (lf 106115557138605) (lf 486445941139210276) (lf 3342701))) (node (node (node (lf 1433745) (lf 139653412798566) (lf 1433745) (lf 1433745)) (lf 819750800968704162) (lf 3984911095072614285324) (lf 140203773485287)) (node (lf 118207768879251) (lf 3288719403) (lf 123709622509721) (lf 8523833451)) (node (lf 990895282651873420) (lf 16376103093) (lf 123710025195679) (lf 3211559)) (node (lf 3615787041520735256611) (lf 12550856863) (lf 135805324288167) (lf 125354526933016)))) (node (node (node (node (lf 4630814725) (lf 116559775957036) (lf 4630814725) (lf 4630814725)) (lf 55528894341157) (lf 12953559217) (lf 128108608659625)) (node (lf 14027071633) (lf 1044931881915941000) (lf 123159329734800) (lf 1007735)) (node (lf 119307817394327) (lf 35737416605737) (lf 14967070931) (lf 17114783983)) (node (lf 1318945) (lf 549472143847800858) (lf 123710025179345) (lf 3227973))) (node (node (node (lf 2751668233) (lf 116560715481146) (lf 2751668233) (lf 2751668233)) (lf 125905424130181) (lf 125358554316997) (lf 16040943787)) (node (lf 29139004465171) (lf 1053937981860438178) (lf 51132995510293) (lf 2023651)) (node (lf 102815008792731) (lf 12953460909) (lf 123709890978005) (lf 3326211)) (node (lf 53330676293649) (lf 35738221912093) (lf 6913024035) (lf 3195229))) (node (node (node (lf 95118293082253) (lf 139652204838996) (lf 95118293082253) (lf 95118293082253)) (lf 56628540203047) (lf 181426532859980) (lf 1957999)) (node (lf 30238247673875) (lf 3984766962290204688396) (lf 531476438915366982) (lf 8523800663)) (node (lf 2213753419977885646860) (lf 33538661834789) (lf 69825498701911) (lf 3326229)) (node (lf 123705863905425) (lf 864795044787617948) (lf 130307497435301) (lf 3260783))) (node (node (lf 2214731789) (lf 1384489) (lf 14832738501) (lf 16040960233)) (node (lf 100615985488019) (lf 7449468971) (lf 123159866687640) (lf 8255135803)) (node (lf 2214846487) (lf 30239992635415) (lf 140202699612375) (lf 3162411)) (node (lf 11476983971) (lf 17114259631) (lf 8781695141208057757862) (lf 102265050841116))))) (node (node (node (node (node (lf 141839281831940) (lf 139648446742556) (lf 141839281831940) (lf 141839281831940)) (lf 55528088969251) (lf 1144019870952046750) (lf 7047274597)) (node (lf 3288604689) (lf 216195324652584968) (lf 15906480269) (lf 16040927441)) (node (lf 963870386419859607) (lf 1450159) (lf 8255152219) (lf 16846119099)) (node (lf 423355959239458838) (lf 64874877337622) (lf 53332690051153) (lf 3178801))) (node (node (node (lf 11074117765) (lf 116560312827956) (lf 11074117765) (lf 11074117765)) (lf 95119098552483) (lf 1613893) (lf 7449976939)) (node (lf 1812111379) (lf 10994736874783114616866) (lf 6107619411) (lf 1007699)) (node (lf 118757524684936) (lf 11215908654132681342992) (lf 9224371956933029675162) (lf 141304358772929)) (node (lf 53328528793625) (lf 16845856923) (lf 123709622460577) (lf 3244363))) (node (node (node (lf 92919001391241) (lf 139650460008506) (lf 92919001391241) (lf 92919001391241)) (lf 6641602578041397330052) (lf 179227241136199) (lf 59930162339885)) (node (lf 46731190542357) (lf 33538393350187) (lf 121510599237843) (lf 1126035163149254866)) (node (lf 120407194820755) (lf 12953460881) (lf 123709890863261) (lf 3178765)) (node (lf 123705863954589) (lf 11658630518499183001628) (lf 15504007331) (lf 3244383))) (node (node (node (lf 918820095555379332) (lf 139652339056726) (lf 918820095555379332) (lf 918820095555379332)) (lf 127004935774371) (lf 1679437) (lf 1648386740300103726)) (node (lf 47832446984211) (lf 6936768500368374268044) (lf 8191327264458147414166) (lf 17114783975)) (node (lf 121508719730843) (lf 32988906012692) (lf 69825364451359) (lf 3244315)) (node (lf 8265006124671624741008) (lf 17114341563) (lf 9003074083391570215076) (lf 3187075)))) (node (node (node (node (lf 10872832132) (lf 117659019165736) (lf 10872832132) (lf 10872832132)) (lf 29140078370853) (lf 35738221944865) (lf 7047274537)) (node (lf 9731940489) (lf 468400752277356552) (lf 5436448785) (lf 15638077617)) (node (lf 13745439023113) (lf 1433767) (lf 6376087579) (lf 69827176611950)) (node (lf 14966595743) (lf 135252212498582) (lf 53332622934096) (lf 3326257))) (node (node (node (lf 1122313) (lf 102266795671606) (lf 1122313) (lf 1122313)) (lf 125905692565667) (lf 5704818693) (lf 7449960491)) (node (lf 5570224147) (lf 129204361732267) (lf 14698586323) (lf 679987)) (node (lf 32437673631771) (lf 106114751783081) (lf 51133398294557) (lf 3187075)) (node (lf 53328528777241) (lf 35738222026797) (lf 9445746397715736690848) (lf 3178833))) (node (node (node (lf 1155085) (lf 126456722931776) (lf 1155085) (lf 1155085)) (lf 30239321546787) (lf 4765294601) (lf 15906726061)) (node (lf 29139004465157) (lf 59927477723179) (lf 1098999269854716114) (lf 134705476960436)) (node (lf 1286173) (lf 3557187603) (lf 1008927827197264028) (lf 3260687)) (node (lf 88521223381137) (lf 103916399665325) (lf 486445941139456068) (lf 3178861))) (node (node (node (lf 385055) (lf 1867876) (lf 385055) (lf 385055)) (lf 100617059360931) (lf 6241755205) (lf 17114718439)) (node (lf 10256777044239291965458) (lf 8707709974640019669132) (lf 9076798001593970114710) (lf 16577781943)) (node (lf 990879889489084556) (lf 134702859460773) (lf 12913288357382577635358) (lf 3277089)) (node (lf 2886000675) (lf 17114341551) (lf 4353927054535982596166) (lf 100065759117336)))) (node (node (node (node (lf 4630585349) (lf 98967589650476) (lf 4630585349) (lf 4630585349)) (lf 55528894308389) (lf 35738154827808) (lf 7047258153)) (node (lf 11879456905) (lf 8560081976655523119240) (lf 15101206733) (lf 1153052362329948336)) (node (lf 13745371906056) (lf 26941189365801) (lf 14832853203) (lf 572024230805094494)) (node (lf 1302679) (lf 270248416591036442) (lf 123710025212113) (lf 3277117))) (node (node (node (lf 22541666230281) (lf 125356540198966) (lf 22541666230281) (lf 22541666230281)) (lf 125905692598437) (lf 11953940565911115702276) (lf 15906726115)) (node (lf 15944596496403) (lf 102816082649251) (lf 14698569875) (lf 2007267)) (node (lf 10404369013426501156891) (lf 97318390276241) (lf 51132995575837) (lf 3260675)) (node (lf 35736342700049) (lf 33539064438813) (lf 7181475939) (lf 3277139))) (node (node (node (lf 9887797112474236461060) (lf 125358553464916) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56628540153895) (lf 57179973926920) (lf 15906480301)) (node (lf 83417800140907063963435012) (lf 33538124849165) (lf 1761367) (lf 974935)) (node (lf 51129505521685) (lf 3959840803) (lf 53332690034775) (lf 3195157)) (node (lf 123705863938193) (lf 106115557138589) (lf 130307497681061) (lf 3162479))) (node (node (node (lf 1433759) (lf 2080894) (lf 1433759) (lf 1433759)) (lf 1035923583082487970) (lf 14027432133) (lf 140203773485231)) (node (lf 100615985504407) (lf 3288719399) (lf 123709622493337) (lf 8523833435)) (node (lf 990895282853224588) (lf 16376045732) (lf 140202833862871) (lf 3227943)) (node (lf 11208532131) (lf 17114292407) (lf 135805726941351) (lf 1245208)))) (node (node (node (node (lf 2508919334607006007301) (lf 125355869110316) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 55528357404677) (lf 12953559201) (lf 15638257833)) (node (lf 14027202705) (lf 1400875) (lf 1728595) (lf 974947)) (node (lf 119307280507017) (lf 26941055115281) (lf 16846151899) (lf 17114718431)) (node (lf 18144022470681) (lf 4501275802401721630746) (lf 123709890961617) (lf 3211591))) (node (node (node (lf 9740061028098951421956) (lf 117660227125306) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 99517413499013) (lf 116561924366468) (lf 16846250155)) (node (lf 46731190509587) (lf 1053944579064430763) (lf 50583239802948) (lf 2023635)) (node (lf 102814874558611) (lf 11879686289) (lf 123709890977949) (lf 3350935)) (node (lf 87046200935750735069642768) (lf 33538661785629) (lf 15504023779) (lf 3244381))) (node (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 10846928735012546469922) (lf 1794253) (lf 69826438324327)) (node (lf 47830433718291) (lf 3984766962290204639244) (lf 531476438915366934) (lf 8523800631)) (node (lf 3394345040695296950284) (lf 33538661834773) (lf 53332690001951) (lf 3211543)) (node (lf 123708011454617) (lf 851282596235411612) (lf 9003074085041039229124) (lf 3285391))) (node (node (lf 5435957261) (lf 26940786663461) (lf 15906480325) (lf 17248936173)) (node (lf 118209782145171) (lf 7449468967) (lf 123159866671256) (lf 17114816747)) (node (lf 6375612447) (lf 30239925518358) (lf 140202699579551) (lf 3195179)) (node (lf 1017906985415508131) (lf 17114259615) (lf 9076843046387410583718) (lf 105563585773596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21e626f86af0705 0xe0243dc0e90abe 0x21f612b85f10d5a 0x21fe30f826d0535) (w 0x22061148239001d 0x220e0eb81c700f1 0x22161e983a505d9 0xc943a487e70f0d)) (q (w 0x1cfc39e488780e2 0xc54209473d800e 0x1ccc3f287a69113 0xe0a445c00708ba) (w 0xd241b3488d81b6 0x22461a58364911f 0x1c399c7350e65 0x1cc43f4874a8e6b))) (q (q (w 0x922449c00700e2 0x174244ac009001a 0x22662da88978426 0x105244dc4b70d8d) (w 0x126c2d6489d836a 0x22860dd8414913f 0xbc417681f90581 0x22961a583669147)) (q (w 0xa6a453c21706c9 0x1782454c345008e 0x1b8c43e48ab8caa 0x195412085e090fb) (w 0x22be12b8380915b 0x22c60e681e100f1 0xd92459c1fd04f5 0x83c1b248b5843a)))) (q (q (q (w 0x1c439f8752916f 0xbc245cc7a10ea7 0x26414b48bb80ba 0x22fe0ee8078917b) (w 0x1392460c4b1099d 0x14fc23248c3895a 0x231e0c98526918b 0x1642464c1ad0835)) (q (w 0x18742fd48cb8aba 0x6d42c848cd8b7e 0x12b427548cf8a66 0x234e2a284ce91a3) (w 0x23561c781970209 0x1e9246bc4630a9d 0x1c422e874b0fd2 0x236e366885a91b3))) (q (q (w 0x2d246ec3430d25 0x181c2e948df8962 0x1fa43bf48e18b6a 0x238e29984c48eff) (w 0x206e19c83431035 0x239619a82330525 0x1d7c3b2c7e90ec9 0x23a637484e891cf)) (q (w 0x1342475c4a10985 0x12bc26748ed8d8a 0x23c61db884491df 0xa6a479c32f00f1) (w 0x1e247ac32f04d2 0xc1e18388f7831a 0xe0247cc3e500f1 0x23f636c88fb8692))))) (q (q (q (q (w 0xe3a47fc34906d1 0x8b41bc490184ca 0x24162df85de9207 0xa72483c30b00f1) (w 0x2082484c339046e 0x7dc14e490b8772 0xfc403c490d8536 0xeb440c490f87de)) (q (w 0x1b1426749118772 0xb7c31482a89227 0x16cc2e942a985b6 0x241e0c68906922b) (w 0x157438849178752 0x23e61f188f89233 0x21da39fc73f0f59 0xac41d4491b8e06))) (q (q (w 0xfe41fd8078923b 0x18c631883a0923f 0x237a490c7a508b9 0xc3c14d4923827e) (w 0x249e1fa8078924b 0x1b7c1c1492987e6 0x24b602e89289257 0x24be35186a90e21)) (q (w 0x1c4a498c6f90731 0x130a389c7150d3a 0x114a38ac3670d5e 0x137a499c455010a) (w 0x14842c049358942 0x18ac2e74937832a 0x20420c49398c4e 0x1fa4398493b8106)))) (q (q (q (w 0x24fe2da85d0927b 0x25061a583ad06c9 0x1cbe39787a308b9 0x250e1a3833300f1) (w 0x251632685c10bbd 0xd924a3c33100f1 0x3dc03c49498402 0x15c425984e49297)) (q (w 0x19a42e285f8929b 0x254607c84e8929f 0x1b2411e843b0bc9 0x1cb43f3875492a7) (w 0xdca3aac00701b2 0x3341b649558792 0x95c308828a92af 0x182c12b828892b3))) (q (q (w 0x257630e829492b7 0xe3a457c6e3115d 0x72c45f495f81f6 0x11fc012843e917f) (w 0x8f414c85e10bca 0xd2c45b496192a6 0x1a942e849638766 0x259e01e811692cb)) (q (w 0xb024b4c1910299 0xe024b5c30903fa 0x194178496d84a6 0x117439c87a892df) (w 0x1ea61d784128e73 0x130a4b8c211051d 0x18742f04973819a 0x21d636a887492eb)))))) (q (q (q (q (q (w 0x6bc4bbc03d0235 0x25ee21684c492f3 0x25f62e986ab0985 0x34c4bfc53312f5) (w 0x25a605989689303 0xa3a4c1c1bb0229 0x9341444985805e 0x262607d84ea930f)) (q (w 0x12fa4c5c5b50b9d 0x6b420a498d8942 0x1e9e3d3845c931f 0x263a41dc6d91075) (w 0x3fc1c749918762 0x265606389789327 0xdca4cbc61b0bc1 0x128426049998476))) (q (q (w 0x26760da841a9337 0xbba4cfc0f50169 0x6540a649a180ca 0x269618e841a9347) (w 0x1c24d3c5b50bdd 0xf541b9474b8e96 0xcec19580789353 0x26ae22285f28657)) (q (w 0x26b607286e50705 0x13024d7c24d0519 0x26ce1b489b18d5e 0x23fa4c5c42d1315) (w 0x37444949b5842e 0x1b2c4cc49b781c2 0x26e635384c09333 0x16ee2dd85bd1115)))) (q (q (q (w 0x130a4ddc3d106e5 0x26fe25089bd885a 0x133626686b909a9 0xdda26ac0cd0235) (w 0xc3c47b49c18d9a 0x124c22b49c3871e 0xd2c1d68366938b 0x27261e78378938f)) (q (w 0xd9a3d6c7ad08b9 0x272e06989b19362 0x13ac27684b30b01 0x145c242854a939b) (w 0x17e24e7c17102da 0x1d124e8c6e70cde 0x37408b47458fca 0x1e763f2879c93a7))) (q (q (w 0x1a4eac6ab09b9 0x5da4ebc7e70e5a 0x24a449689d9839e 0x276602e89d8925b) (w 0x276e253855709b9 0x17ea4eec3890535 0x1acc35b826b0ce2 0x278609f817093bf)) (q (w 0xaf24f1c2b103fd 0x155427449e58c7a 0x16fc4e849e781b6 0x27a6351836693a3) (w 0x15362a9845f0a99 0x13822a9c02f0515 0x1adc2f149eb8942 0x1a9c25f45e98bd2))))) (q (q (q (q (w 0x27be02380a093db 0x27c6250844509c1 0x27ce1fe83ff00f1 0x266a479c34111e5) (w 0xd241b249f581a6 0x204a4fcc20f13ef 0x1e2409c6190c1a 0x137a4fdc3eb07d2)) (q (w 0x1b4c43a49fd81b6 0x145c28a84e490eb 0x280632e870e93ff 0x280e0e881df0a99) (w 0x178a502c0f30241 0xe022f1c2370b7e 0x3d42744a07849a 0x1aac25d85d29413))) (q (q (w 0x28361a488a69417 0x1a5a507c0d3111d 0x1542508c66b0c9e 0x195c34b4551829e) (w 0x285602e816c9427 0x2104423855d107d 0x1b5c36c88349083 0x285e1a488ae906b)) (q (w 0x20ea50cc4830a95 0x136c2f9483b8da6 0x1d3e3ef874e9437 0x287606d802f0245) (w 0x13b250fc0db0249 0x17a2273c4e70d7e 0x2332276c655046e 0x1f9c3b64a218dda)))) (q (q (q (w 0x1f7c3c5476d8e92 0x163c22684dc8f17 0x1db63b680709447 0x1cfe22e873f0ee1) (w 0x23623b8ca0b097d 0xe0a512c5690ac6 0x19542f44a1f943e 0x1b143618640944f)) (q (w 0x26164c2812a9453 0xbb2515c0fb09cd 0x1f62516c483090a 0x117433287a50fd2) (w 0x101403b84028f4b 0x10162aa87108807 0x4d400387330ecd 0x28be25b80b48e67))) (q (q (w 0xcb403c4a3181e2 0x1ab41b4432d867e 0x1f9c3e786489467 0x1dca324c45d0f46) (w 0x1c112872d0fce 0x1cb635685d0844b 0x7fa360c6c10bf5 0x3341b347a38b86)) (q (w 0x26e04d8306946b 0xba2183c42d0ba9 0x95c1454a378566 0x28ee21684549473) (w 0x27a2398c731000d 0x24f43af49e9819a 0x28f6076893d800e 0x137a3a7c74f00e1))))))) (q (q (q (q (q (q (w 0x17c251fc4a101ca 0xc344f24a418b6a 0x22ce18488b293cb 0x277a521c6cd06e9) (w 0x1b2c45649df8c3e 0x24263108908915b 0x24fa495c3511255 0x18742f1493f8c0e)) (q (w 0x226630588988bc7 0x1a43dc6e510f5 0x1cec00347378e6e 0x1cee3a68070800f) (w 0x1c23a4c74900e1 0x1eac22e40718ea2 0x1d363db84aa88bb 0x12aa3a8c7b90955))) (q (q (w 0x1f9c3e144ab8f6a 0x1df63f3877c8f57 0x1d223dac7e70fad 0x1fa43ab47498fce) (w 0x1e4e3f487928eaf 0x1cc23dbc7e90f79 0x1fa449047318fd2 0x1d663f287588f73)) (q (w 0x1dda3b0c7e50ec1 0x1f9425547778fca 0x1ef63ef87dc8957 0x1a39bc7df0e6d) (w 0x1f2c03840078f96 0x11763e5845c80e3 0x1daa3aec79b0eb9 0x1e6c3bd476b8f36)))) (q (q (q (w 0x1e163cd87848ef7 0x1e623c7c79b0f1d 0x1b9451f47998f36 0x1f0e32784648f37) (w 0x17f62fe86bd0c01 0x422300c3490705 0x1f2e095812109e6 0x12c407881450169)) (q (w 0x51636485e681e3 0x1cf43ebc5b90d61 0x15743d687390e9a 0x10c05047dd8ab2) (w 0x120c23f84d28fbf 0xd341a787348fcb 0x1b242e086c68fcf 0x13a4376844a8fd3))) (q (q (w 0x1c1c293492189ce 0x29160238078947f 0x3cc078812107e6 0x244e35b891281e3) (w 0x291e33a85c50c81 0x133a524c3d31175 0xb9a525c6b50d86 0xe02526c3d300ba)) (q (w 0x84c1474a4f8dbe 0x178423f843e94a3 0x190c2e84a538bca 0x22e645c844694ab) (w 0x295e12782030515 0x26da52cc42f0989 0xa844494a5b849e 0x296e1298a5a94bb))))) (q (q (q (q (w 0x10bc01a8211003d 0xe0252fc0d100a6 0x1b7c1a8892b14b6 0x1ea618e87a894c3) (w 0x2ac09a88e701d9 0x1c3c182a691cf 0x28ea531c62f0f07 0x1f843324a658c2e)) (q (w 0xbf43178a6780e2 0x29a637c870f0742 0x1d2a535c6fb0731 0x143c09a4a6d8f26) (w 0x29c625284c094df 0xb7e18f805105bd 0x2c625280dd0161 0x29ce15185bd03e9))) (q (q (w 0xdc53ac1b90235 0x15642b088d894ef 0x29ee063880494f3 0x201453ec3d706e9) (w 0xda410a8a6094ff 0x25f2540c35114ee 0x2a1630b8a83885a 0x17ca543c24d0515)) (q (w 0x95c3058a898b6a 0x1b7448c4a8b8dc6 0x124c2468a789233 0x14ac29887ac951b) (w 0x2a4621685d2951f 0x2a4e06080d51115 0x246254ac4270ba5 0xc3c13b4a978df2)))) (q (q (q (w 0x2a6e21684589533 0xdda54ec0db022d 0x2a861478a9f8402 0xdb2551c56101dd) (w 0x4c41cf4aa5841e 0x2aa62aa84de954f 0x2aae251852b0981 0x174a556c3eb1285)) (q (w 0x19742fd4aaf84fe 0x1ac42e684c29563 0x81c10c8731094a 0x130c21a87308b9b) (w 0x16e450586b09567 0x15843884ab5840e 0x2ad255cc6f9156f 0x1db40e04ab586ae))) (q (q (w 0x2aee0bf87108383 0x2af637c81850e21 0x129455fc93d01dd 0x15642894ac18942) (w 0x271a561c4a30a56 0x6ec4bb4ac5819a 0x128c28184c0958f 0x6940c281149593)) (q (w 0xc8c0db84189597 0x2aec55e8114959b 0xc6c2094acf8df2 0x2b4e0d2841495a3) (w 0x1c4456acac90ad5 0x144a56bc6f9135a 0x128c099852f1592 0x2b664578a688a27)))))) (q (q (q (q (q (w 0x1dd43e28ad704c5 0x2b6e398877484c7 0x14e256ec03114c1 0x128447584c108de) (w 0x1d3c3dd87c90ad6 0x14e23ddcac90e92 0x11bc56fc7390f82 0x2b8625088eb0982)) (q (w 0x2b8e260846f0985 0x2b96018801d051d 0x1ac2573c31b0831 0xa8c1e346318c62) (w 0x1642574c7990e7a 0xf41454aeb8a56 0x2bbe17c870e95db 0x2bc614781130831))) (q (q (w 0x2bce14480150519 0x130457acae315bd 0xc6c3a54af79592 0x16243dc84190646) (w 0x1ac42608ae30c56 0x227257cc359094a 0x8041444afb8762 0xdc0db811a95fb)) (q (w 0x2c0610385d095ff 0x28d2581c6d91045 0x1b5c49a4b058696 0xdc0d5811a960f) (w 0x2c2624b85ac8357 0x2322585c31f051d 0xd6439a48c98762 0x2c3e1f68838961b)))) (q (q (q (w 0x1c944284b1181c2 0x2c4e3698877158e 0x173258ac1bb0831 0x1c3a586c207161a) (w 0x2c5e2db85d10c4e 0x1be44be84330f5a 0x2c6410c8b0c9633 0x1be43a9873b0e96)) (q (w 0x2c6e01e828c9633 0x2c643878b1d85fe 0x214439288770df2 0x2aac53b8b13162a) (w 0x1abc2e687c4963f 0x2b841448af70ad6 0x2b243dd82ff0cc2 0x1b4c37c87110e1e))) (q (q (w 0x214443b88c915fe 0x2c7c43687290e46 0x1c9458a88508b9b 0x1eb2330c6d310ee) (w 0x174c37d86fd0866 0x1cd42dc8207156a 0xdc2570c7530e76 0x1be438782ff15fa)) (q (w 0x2c54428872510ee 0x2c7e06580bb15c2 0xa3c590c20106e1 0x1fdc3308b1f006e) (w 0x2c7e17f828c8cc3 0x10643878ae10226 0x21dc36986f9159a 0x21b4394872310a2))))) (q (q (q (q (w 0x173405d80cb0cc2 0x6bc08a45cd8fee 0x2c8e36583748cc3 0x2084592c24106e1) (w 0x2ca6591886e964f 0x2bbc58c45cd8b9a 0x214439288770df2 0x2aac53b8b13158e)) (q (w 0x2c4e3dd871095df 0xc6c36986f91322 0x1c8c428887715fe 0x208258cc86d0e52) (w 0x2bbc5944b2b863a 0x1744f94aef9632 0x1c94428831d1042 0x1b4c36c88771072))) (q (q (w 0xc8c18d8ae0965b 0xe7431782a695c3 0x1e5439d831f078e 0x1c3c39a82f90f02) (w 0x1c9443b86f9156a 0xd6c5968ae110a2 0x20821e3c12d100a 0xc745934b2d8482)) (q (w 0x5dc1e38b28965f 0x2ec065880502e2 0x1fdc2e68aef018e 0x20e402e89fa878f) (w 0x21dc32a8a8105e2 0x1ca4392886f10da 0x80410b8805067a 0xda41da882110a2)))) (q (q (q (w 0xd2c5828963158a 0x1fdc1e3882b019a 0x17360d28418878f 0x25da540c6d3159d) (w 0x21dc391886d034e 0x27cc41c4acf9502 0x2bbe36986d910ee 0x16dc31884bb0b9d)) (q (w 0x12ee1d082a70c52 0x12ec1a883fd1071 0x2ec55a87350f02 0x14c425f44bb8196) (w 0x291a314c7a7085a 0x11943218873055e 0x3c2e882510282 0x1cd40f4820703ea))) (q (q (w 0x1bec37e83930c52 0x1aa437986a50d4e 0x2ec391886d0976 0x4b406388050196) (w 0xf408c46319042 0x2bbc3188877157a 0x19402e806300f2 0x1ea420a886f1042)) (q (w 0x1bc0d285cd165e 0x5dc066882b02f2 0x2b3c063880502e2 0x2ae2318c7f7078e) (w 0x1c9443688770da6 0xf1c31888510e52 0x21ba1e3c85b108a 0x1c8c43b46318d96)))))))) (q (q (q (q (q (q (q (w 0x2b1c58c46f390da 0xc7441083db14f6 0xeac582882b0826 0x21b44ca8804948f) (w 0x291c428872907ae 0x291e1d58b051056 0x2a0408a8b1110ed 0xf5c40280c7033e)) (q (w 0x29ee1d58b051056 0x291c53d8ad310a1 0x216c42283c70756 0x1eb21e3c6190fee) (w 0x1a9c37d86fd15c6 0xc410c828e948f 0x15dc44f89f294f7 0x25dc0dd886d159f))) (q (q (w 0x1b6443b88651072 0x2a1258cc6d30dae 0x1cec3a58a47161a 0x1740bb4b0d8ea6) (w 0x2a6a594c57b00f2 0x208254dc48b007a 0x1ea41d588051652 0xbcc18d8ad11192)) (q (w 0x21944758435161a 0x2bfc54d85ad0aee 0x2c64563886d10ee 0x2c9443742f3908a) (w 0x1ea441048c99056 0x1fdc56288c9161b 0xeac20948c990b6 0x20140d689769653)))) (q (q (q (w 0x2ca418e882107b6 0x2012594cac51056 0x2322598c82107b6 0x232642d87f71652) (w 0x2322594c5c30bcd 0x1fdc42283c705e6 0x2b7407742f390b6 0x260c54b8af90236)) (q (w 0x1d3c3dd87630376 0x2b24387899115fe 0x2c72464c6f90e22 0x1be438788c90636) (w 0x1fdc4228b1905e6 0x25da179c85b078e 0xbce3fb82f3034a 0x21bc464c2071521))) (q (q (w 0x1cec1ed8735165e 0xc74191831b1042 0x2b3c43681bb0832 0x1b5c36c88651072) (w 0x2ec562882b0d3e 0x1fdc06388050196 0x2b7658a87f6959f 0x106c57cc1b70e75)) (q (w 0xdc439a83ab15a2 0xa3c146820103d6 0x1fdc06580bb007a 0x21bc1ed8b2e9633) (w 0x2c6418e8ae11042 0x2b144158acf15c3 0x31c40280cb0176 0x1b4c5704acf8fee))))) (q (q (q (q (w 0x2b144158acf10ee 0x31c40280cb0176 0x232439a4acf8fee 0x1a9c37d86fd0c52) (w 0x32c05d84bb0d4a 0x28442b984648977 0x12ec4368a9b0b5a 0x1940b8812d062a)) (q (w 0x2084063880502ee 0x155454d85ac8977 0x1be455c871110da 0x1e457784bb10ee) (w 0x5dc597805d10de 0x1ea420a88210756 0x1bc0bc81a50b9a 0xbcc0638805159e))) (q (q (w 0xf1c4228ac51056 0xe0a179c7f710b6 0x2c441f6883906a2 0x173636c8b0e8977) (w 0x18a61c08a5b0705 0x18a2464c35114f6 0x2a6e53b8a7b86a2 0x1b2c54d80311541)) (q (w 0x173453b88c910de 0x232642883ed1072 0x26b444f857710c9 0xb1c1d04a9b921e) (w 0x6bc19381350736 0x46c3b28787148e 0x3743a587490ea6 0xe041c182f70506)))) (q (q (q (w 0x21b45558a771192 0xfb441c83511536 0x25c2163c8510b9a 0xb1c43b47878062) (w 0x23263378872858f 0x20e453d807b121d 0x173416380cb07da 0x1092163c87710a2)) (q (w 0x2c1441083ab067a 0x243e3fb882b12c6 0x243c2e684bb058d 0xb1e42887f710ee) (w 0x2b5a25dcaad0849 0x1f2408d8135035e 0x1d2c3a780310eca 0x24ac06e8ad9136e))) (q (q (w 0x93c37c87111592 0x17361a8838104a6 0x2243988ae508b1 0x29dc08d8263010e) (w 0x93c12985cd006e 0x24ac457838101ba 0x155444f426386a2 0x265443689fb0e22)) (q (w 0x20e425d83d7100a 0x173637c86d304c6 0x2ba431787e30cc9 0x22bc387839b00da) (w 0x20e41a88a610742 0xf5c0b884bb025a 0x31c05d80cb100a 0x243e1ad86f910a2)))))) (q (q (q (q (q (w 0x21444878a810b99 0x22ec4fd45cd8da6 0xcf4402886f0caa 0xed410082171072) (w 0x2a0413188210756 0xd2c4b18b0506d2 0x1b4c2e6882b019a 0x21141798851058e)) (q (w 0x18641e387f710b6 0x2c02163c81504c7 0x6041d042f38b72 0x173601e8456878f) (w 0xc9a3e9c45d0fa5 0xd44457478d8f1a 0x25c61028730921f 0xd441d04a7b8e96))) (q (q (w 0x10d410c897c9503 0x1b2c12089a89537 0x171c13885fa9353 0x1dfc3a54acf8dde) (w 0x1e9c2dc873495af 0x19ac37f872095b3 0x2b9635585f295c3 0x2ba64b3817d12ed)) (q (w 0x2bbe1a880e10705 0x173a580c35112d9 0xbe43d24b058b6e 0x2c660bd839a9623) (w 0x2c7617f82f90511 0x2cbe1ac84a50d61 0x19923ebc3570fad 0x1052599c77f0fb2)))) (q (q (q (w 0x6142c84b199632 0x16dc44b4b3582fa 0x2ce625284c2966f 0x2b0a59dc5bf1159) (w 0x1ae42ef4ac38266 0x2cfe31586b0967b 0x12fa5a0c245001d 0x9d25a1c5cf0d56)) (q (w 0xf542124b458622 0xc7c4db4b47867a 0x2d2e36f87109693 0x284a476c6b711d9) (w 0xe1a509c33f0932 0xd543984b4d81ca 0x37c4494b4f86a6 0x159439d4b5181c6))) (q (q (w 0xae40ff4b538f4e 0x2d5e245869496ab 0x2d6625384a91115 0x1c3a59bc645166d) (w 0xed41b34b5b8d52 0x30c08d4b5d818a 0x125c2d84b5f8062 0x85c2e94b618a86)) (q (w 0x29ea519c2171466 0xf844224a7b842a 0x2d9611989c896c7 0x251a5b3c6f91089) (w 0x8841b44947868a 0x2dae0d4841496d3 0x2db606d85551241 0x17a25b7c5bf0bfd))))) (q (q (q (q (w 0x3345194b7188fa 0x2dce1a084249467 0x15742c74b7583aa 0x2de622285ee96ef) (w 0x2a4a5bdc02b087d 0x18a2549c52b0a62 0x25e25bec6af0d42 0x1abc26f4b7f818a)) (q (w 0x1c325c0c0e5135a 0x940934b838dee 0x17143634b8589a2 0x2e2635585ee970f) (w 0x2e2e01783150525 0x132a5c6c6f711b1 0x24bc1c044cb895a 0x2e4625084dc971f))) (q (q (w 0x15a5c6c6f51719 0x177a02bc7490e8e 0x66c4e6474796f6 0xeec20a49cd89ce) (w 0x2e4e00d875496f7 0x3aa5cac24106ed 0x18ec1604b97814a 0x28ca5ccc2f105ce)) (q (w 0x1f9c3584b9b885a 0x2e7e3968364973b 0x1cc43f380b906cd 0xdb25d0c74b0e76) (w 0x155c46c4ba3818a 0x6f420d45578abe 0x9fc1b24ba58646 0x170c13d4ba78702)))) (q (q (q (w 0x2e9c2094ba98b7e 0x1b7c47d4ba78692 0x2de05b87349757 0x2eb605d80cb0e61) (w 0x2ebe37180e513e1 0x1d2a5d8c6af09c1 0x1abc1c24bb3969e 0x1b8c072844509c2)) (q (w 0x36c22184ea976b 0x10fa5dbc3850be6 0x178434d824308ee 0x2ee619e86550bbe) (w 0x2eee129824f1125 0x4625dec7c50ad9 0x7ac1b24bbf834e 0x2f0e19c86929783))) (q (q (w 0x164a5e2cae509b9 0x1c82040c0850102 0x2f1e2bb80858e46 0x10fa4e8c61b13a1) (w 0xbc401486c90902 0x195411b85e30bc2 0x12140344bc98b7e 0x25ba5e5c17102da)) (q (w 0x17142fd496f8672 0xd0c14a4bcd8cd2 0x2cee30d8b3a979f 0x1cd25e8c21d0649) (w 0x85c5e84bd3841a 0xd9435685d297a3 0x2f5e05e836697ab 0x17c25ecc6ad114d))))))) (q (q (q (q (q (q (w 0x1c525edc2f905ee 0x62c4a34bdd885a 0x9b414d812b024e 0x4ac0c5812697bf) (w 0x2f8607b81288317 0xeec5f1c5331395 0x5540ad859497cb 0x1bc427988d097cf)) (q (w 0xd044fd4be981f6 0x2b662db8ad897d7 0x1ac25f6c24d0525 0x2fbe3d3874d0dea) (w 0x14b629685590b21 0xd245f8c3bf1169 0x130c35585ce97e7 0xd3c05c836897eb))) (q (q (w 0xedc1cd4bf7842e 0x1b2c118837297f3 0xc2c18781fe97f7 0x2ffe383846497fb) (w 0x127c35384050a4d 0x17bc352870c9803 0x300e22286dd0aba 0x301611e822b001d)) (q (w 0xa62603c3bb10a1 0x92a604c295012e 0x2e6a605c009001a 0x9c41c74b9b8c2e) (w 0x17143348602981b 0x324019811a981f 0x4160c881049823 0xe640f682f51125)))) (q (q (q (w 0xf6c1b84c13837a 0x305e18582bc982b 0xdd260cc65d0bf9 0x8f414e4c1b87a2) (w 0x1b6c331870e983b 0x2ce0598104983f 0x2082082c2090e69 0x1382610c82b0766)) (q (w 0x8d414e4ae595ca 0xa54011829a9847 0x133c23e8440984b 0x15042324c2789a2) (w 0x22041bb4c298a92 0x149a616c4b11857 0x24dc2774c2f8a7e 0x30ce0cb838e9863))) (q (q (w 0x157448c86a709b9 0x10ac218888a986b 0x30e62498458986f 0x26ae30485b51355) (w 0x30ee1e9813f02e9 0x30f624981bd0b29 0x30fe25a80ff09dd 0x2a22620c2a50c65)) (q (w 0x12414c4a898c12 0x12447a42999812 0x8c14a4c4380ea 0x23d4134832f1886) (w 0x23d630e8b6e865f 0x23d25b7cb7513f5 0x17825bac26d0dde 0x1382621c6bd0d66))))) (q (q (q (q (w 0x305c1d44b899712 0x5260a4800d08c6 0xf8c1d481f90579 0x10c411085d2857b) (w 0x2ed612b8bb4982f 0xd9c1b280cf12e1 0x3116072866092e3 0xea2083c197020d)) (q (w 0x2540254c47856a 0x312e0c581089893 0x294a626c23906ed 0x2a42627c6b30d7a) (w 0x492628c5b50c12 0x2eca629c0db033a 0x9da5d9c0370062 0x6f439d4c5583fa))) (q (q (w 0xc2c189864098af 0x316e35d86bd18b3 0x5941d0829f05d9 0x8bc51b4c5d825a) (w 0x2ffe3828bfe946f 0x264a61fc6f1187d 0x12d44cf49938de2 0x265e2df8996933f)) (q (w 0x2f1a4c4c6f11311 0x18244c54bc78dd2 0x52638381488c13 0x2c24c5c651146d) (w 0xd5c53940b186aa 0x29ce37e8ac2946f 0x25ba561c34b16b9 0x195c3e1496f8cae)))) (q (q (q (w 0x2d7636483768f87 0x2e5262fc3bb1745 0x186c5e44c618d9a 0x318e36684ce9793) (w 0x144a5c4c6e11711 0x1b945a645138dfa 0x2e063728b80969b 0x30d243cc6e510f1)) (q (w 0x1a8460046dd8dba 0x2f7e30f8bde8d43 0x2c25aac5c916a9 0xce45e440b18176) (w 0x300601c89c49793 0x2cf2632c0470241 0x50c51f4b3d8d8a 0x193c3348640947f))) (q (q (w 0x50c0ba4c67856a 0x2ac61268ab098d3 0x2942635c6df0c01 0x89c4f14a518c2e) (w 0x24bc45749e38b8e 0x31be11f800e98db 0x1db40df4c71845a 0x194c32684648edb)) (q (w 0x854102873498e7 0x7fc185840698eb 0x1d8c0774c779866 0x74c4f04c798e9e) (w 0x12d450449e187a2 0x31ee15682e69413 0xea263ec64d0bc1 0x80458e4c7f8e0a)))))) (q (q (q (q (q (w 0x320e03887e09903 0x32160dc80370231 0xdb2643c06305e1 0x10b45fa4c89843a) (w 0x31fa645c61317eb 0x1f0c1764c8d8572 0x1a6423d8692991f 0x324605d8a7088f7)) (q (w 0x1302649c0cb1535 0x1c1c48e4c95819a 0x1f9a48ec3d30286 0x118446b4c97819e) (w 0x271601d89c491af 0x1e264cc65908c9 0xb943204c9b8326 0x24a42048bfd0626))) (q (q (w 0x172463f87050326 0x17423288f9123e 0xac448e83d300ca 0x32761a489ac97fb) (w 0x119264cc6511931 0xf4c0b98c7f0a92 0x323a63fc2b1123a 0x2ff448e8c9f865a)) (q (w 0xac41e983a90326 0x2ff404d8c8e9943 0x328e1e9891d0562 0x328c63f83a71941) (w 0x8042e843a797fa 0x31fe17682e70c86 0x1e924f1c26713c5 0x24f45cb4ca188de)))) (q (q (q (w 0x5b249ec0d50182 0xbb4196813d0136 0x1f0c1e982b117fa 0x3043984ca3923a) (w 0x279e4f38710994b 0x1a7e356869f0701 0xf4c48e8bfd191d 0x24761fa832d0562)) (q (w 0xdfe1c386a306fd 0x2c03c813d1795 0xfcc03c43879946 0xd445274bcb9866) (w 0x2ff6190874a949f 0x2f3a647c7b90632 0xe12653c6210476 0x85c1454ca9814a))) (q (q (w 0x32b612b8a4e9957 0x29f2657c2c30cb5 0x1d5c06c4a7d8d9a 0x32c6119837081b3) (w 0xdfa643c235190d 0x6f43a94cb384ae 0x1b2c12089c8996b 0x32de1dd889c8483)) (q (w 0x9d265cc0f3071d 0x16e40fa4cbb83fa 0x32fe258800e997b 0x24d264bcc9706d9) (w 0x840254cc18aba 0x1b341bc402182da 0x33165dd83849987 0x224a663c3db06e9))))) (q (q (q (q (w 0x111426e4cc983d6 0x333622781169997 0x223a667c7990785 0xac2204cd1877e) (w 0x335606989c699a7 0x25ca66bc3ad0829 0x30a44024cd9885a 0x164a66dc85b1853)) (q (w 0x319a66ec59108d6 0x1c1443988210b8a 0x338632a882099bf 0x2182671c46319b5) (w 0xda2672c8531736 0x85c3518ce7819a 0x14fc2598a3e99d3 0x17143828c6699d7))) (q (q (w 0x147e28f86c698cf 0x33b604c809f0535 0x16fc60289610531 0x9422042998c3a) (w 0x33be066898292c3 0x2012678cc0512b9 0x242c4284cf3980e 0x33de49b84e899eb)) (q (w 0x22aa31fc63f03fd 0x15ba455c2370b7e 0x1bfc2324cf98f9a 0x33f60fb827499f7) (w 0x20544378b9b10b5 0x33fe36988769737 0x2112680c44913a1 0xeb441c8d0387ee)))) (q (q (q (w 0x211448d86c69a0b 0x340425688a1075a 0x1b4c36486d10b7e 0x33fc42886d510e6) (w 0x336c2674d0190da 0x341636c8d049a0f 0x342635188a710dd 0x21446808cff1a0a)) (q (w 0x341467f4d01902a 0x19545ab84569a17 0x269420d881d062a 0x186c2218619007a) (w 0x28d442c89d10cde 0x340467f86a31a16 0x216a5abc1bb0daa 0x34045ab886f19d2))) (q (q (w 0x2d5e4368851102a 0x115a674c27111a9 0x274434884430916 0x1342680c66f0c36) (w 0x27444314d0b895a 0xe242fd4d0d8892 0x16fc30d866f11d2 0x20e443984ad09e2)) (q (w 0x23a6686857710b6 0x317c35a86ff1a0d 0x13c43378217178e 0x21cc432886f095a) (w 0x33fc36888e910b6 0x1b6436b86d516ae 0x317e36b886491d3 0x3402672cd0d19c9))))))))) (q (q (q (q (q (q (q (q (w 0xf45e3870118e6 0x1c8c439866f0c32 0x1b5436b84b919ca 0x23a425c8cff1736) (w 0x23a640a885116ae 0x17a25abc66f178d 0x1b1a32cc4390cb2 0x2c3c4744b9b8b86)) (q (w 0x1192474ccff0db2 0x12d43634ce58872 0x341e67285e49a03 0x3414686c8a110d9) (w 0x16fc3634d0599fe 0xfb468288509a1f 0x341636c883919fe 0x344636a86d710c5))) (q (q (w 0x20f2689c6d510e5 0x340a68ac849075a 0x33fc68bc851075a 0x346e36c88391a33) (w 0x1ff268ec3ad1089 0x21423fec3bb075a 0x1b6441c4d1d9a3a 0x1b063608bc69a3f)) (q (w 0x112430f866f0bf9 0x31446988049a43 0x1a8c1b384ad09e2 0x23a41368d211a0a) (w 0x180a469ccff1a36 0x348e368866f0892 0x348c68286b5178d 0x33fc13688d30d6e)))) (q (q (q (w 0x234e67f866f11d2 0x1b5c3518a3510a5 0x348c30f86c09a47 0x19bc36888e91a0a) (w 0x33fc46988e904da 0x2162360cd1f1a36 0x112c46148d3946a 0x34442bb86d109e2)) (q (w 0x234c3608d0510ea 0x1a8c68d86c10daa 0xed45b788068d83 0x341439489e90756) (w 0x1b0441d83e1108e 0x16ba403c6d311d2 0x21fc61280490132 0x9b4490810111e6))) (q (q (w 0x211e30f832f1162 0x211c5b0857108c9 0x187c5e6832f1162 0x201c42e84f1095a) (w 0x21d4433826d0e52 0x1b4c08586d11076 0x1b5c3608d0511d2 0x1b0636c86c1161e)) (q (w 0x49a403c1cf1251 0x6a4609483b808a 0x2176020812a908f 0x17fa433c7e919c9) (w 0x1cfc0df487584e2 0x27e04f86928e7f 0x2c643a583230825 0x1a7634e86a315a2))))) (q (q (q (q (w 0x1e2458c94710fd 0x3e452248d3839e 0x2f0a474c1250256 0x122c22c49e98c3e) (w 0x76c0e48078948b 0x10ec1218144961f 0x2d8623e854a9633 0x13425b7c8b908ad)) (q (w 0x11c4fd4bc38876 0x30961f48b0e9827 0x2f0a360c6c10fed 0x1c6c3634bc38d92) (w 0x1b242df80fb09d2 0x1b4467f8839095a 0x317c42d86c10db2 0x1040e781228e37))) (q (q (w 0x80467089969a0b 0x34463518365116e 0x24a268fc0990d29 0xcb434e88451492) (w 0x338441088050e62 0xd9445b8201040a 0xd9c06a80d30182 0x344435c84e90afe)) (q (w 0x33fc07d86a30da2 0x1c6c62f86c11a32 0x15fe42886d91072 0x1b646848d171071) (w 0x20e22bfc57f19fe 0x1a74681471b87ee 0x3041b282050e62 0x33fc351836701aa)))) (q (q (q (w 0x1b0462f84f310b6 0x1b6441c857f1a36 0x17c0bb457f90a2 0x33fc1f6857e8d3b) (w 0x20841ec88048aff 0x1b642bf883887b3 0x317e05388468aff 0x3ec2798b85001d)) (q (w 0x9b46908cfe970b 0x33fe36b857f101e 0x342622a8933007d 0x1b022bfc57f1029) (w 0x9b467f86d112be 0x15fe36c88390afe 0x344a360c13f0169 0x34674457f8afe))) (q (q (w 0x21d62e388748da3 0x9b42e3822918ed 0x3fc67b80b499d3 0x8e46134cf7896a) (w 0x30fa67fc6cd06ee 0x12d407f80b5126e 0x344e1dd836c9a23 0xe6a68bc1cf1385)) (q (w 0x346637c834b075a 0x250268dc0c1108d 0x3cc4914d21841e 0x2d468b89ce9247) (w 0x345a691c0f3027e 0x3544234d25823a 0x47c45848478182 0x1bbc08fc38f1866)))))) (q (q (q (q (q (w 0x233c4024d2784da 0x34ae011804a9a53 0x34b6039818d0242 0x8603981930041) (w 0x1040074d2f880e 0xfd469180791a63 0x9c401084070972 0x34941c7812104e6)) (q (w 0x12e427c80fb0dde 0x34ce68e882a8043 0x12fa69ac1a90b21 0x1dc44bd4d37885e) (w 0x16e45494771885a 0x1dc45428a938b6e 0xebc40b4d398ba6 0x20aa488c911104a))) (q (q (w 0x1bbc606490b9216 0x10b410b8d38981b 0x4841398d2e9a73 0x104a697c6ef071e) (w 0xf4c4108d3b863a 0x85468d4d3d8756 0x335c4a089c70826 0x34f4422834b0df2)) (q (w 0x346e1d5882b102a 0x317a010c02110ee 0x271c1cd8413042a 0xd2c37c8cd71282) (w 0x2a5c4144d3f907a 0x350e66f8cda9a83 0x27640bb811d1385 0x328c00780631a86)))) (q (q (q (w 0x216c48583b91246 0x350e0a786ef0bd6 0x131c5ff8b8708c9 0x131e26485490a82) (w 0x5dc0278ad70551 0xd340ce81a9037a 0xc7410788b70836 0x216c263892d1042)) (q (w 0xe443778d4315a2 0x131e4158021102a 0x2112264cd3f1019 0x13cc496c865152e) (w 0x350256bc8770992 0x20b4412882709e6 0x205256bcd3315ae 0x8456b84c71a7a))) (q (q (w 0x131e18e82888043 0x1cd256bcae70e75 0x1dc405f80d1040e 0x26924bfc53312fe) (w 0x325c1b24ae7836a 0x325e5f28804970f 0x844158cb71009 0x34f62ae8b908043)) (q (w 0x2e5c07580ad06cd 0x16dc31385d09a7f 0x2f5e1a78bd69a83 0x1cea6a1cc75170d) (w 0x10546a2c1a10362 0x2144010886c9a8f 0x137c3af8b968043 0x1aa4353836712e2))))) (q (q (q (q (w 0x47a4b8c71117ae 0x2943aa411f84da 0x8669380209a93 0x246435389fd071d) (w 0x24b24fec26d0dde 0x21926a5c6cd1836 0x353e3898d4d8aba 0x3ec6a5cd4b09f1)) (q (w 0x21dc3778021071e 0x348c6984d5190da 0x349409083d11252 0x2c344224d238dde) (w 0x34c61ed8b0d902a 0x3ec2798d231a5e 0x9c401086ef1a4a 0x352c0104d239aa2))) (q (q (w 0x214443688771a46 0x34be69683769a47 0x105418e81b50ff1 0x20541d583cf0826) (w 0x21bc29987709a97 0x186436588db100a 0xdd41b88201102a 0x6d44024d4b9a96)) (q (w 0xeac1b84d51882a 0x101c6a88d2d1aa7 0x348c43680fb1a96 0x8407d838f04e6) (w 0x1b3427c4d4b8dde 0xdd41d58d509aab 0x348c6a580211aaa 0x2194660885a8043)))) (q (q (q (w 0x348e2ae8b069983 0x86428802110d9 0x825a0c2311681 0x34ea010c6ef023e) (w 0xeec3fc411f8772 0x4fc50a80788ff3 0x352e190841a942b 0x1d3c5718763172d)) (q (w 0x35560d481bd171a 0x337418d84450f49 0xef45734d578832 0x198c6aa8d5695cf) (w 0x246438986f50dee 0x200a6aac4a10aba 0x5b26acc829196e 0x14cc4fa4d5b8386))) (q (q (w 0x35763b180ea93eb 0x2e326afc11f1041 0x1c4c0d4848d0cc6 0x30f42c8858f0e22) (w 0x9545c686b09ac3 0x804209828906be 0x3044d083150b76 0xe94442842f0852)) (q (w 0x13042a58a1902ca 0x127c25989cf097e 0x15542ac856109de 0x5dc2948c3d1ac2) (w 0x345c688800f00c6 0x13cc07d86f11946 0x104a0b2c8730896 0x271c66b8941108e))))))) (q (q (q (q (q (q (w 0x34cc42286f90696 0x204c6af8d1b02ca 0x13cc42d88770042 0xd7e22286dc82cb) (w 0x204147484790ca 0x844238872910b 0x20ac40a887702ca 0x15744b8880482cb)) (q (w 0x13cc0858d5916d6 0x21dc40a8c9710b6 0xdec0b2882b19e6 0x1054191876c82cb) (w 0x59443649718826 0xc2462a416590a2 0x2a6654c838e9343 0x195468bc32d05e1))) (q (q (w 0x66c1d484069a37 0x1ad435c84ef126e 0x315413b81f706e6 0x3ec1c7844b061e) (w 0x594010886518ab 0x1bc44324d638756 0x2caa6b1cd631acb 0x3544595c41307b6)) (q (w 0x21943788c551acf 0x31560b280211ac6 0x34f45838d5510e5 0x31542ae837b0216) (w 0x13cc42d4c558042 0x35a662a8d6390ca 0xeac6b5ca4310b5 0x2a5c1e888449adb)))) (q (q (q (w 0x20841e7892c9adf 0x35bc40281b5134a 0x35b442d86cd06ea 0x59462a8d6909ae) (w 0x21dc428886d102a 0x484022800e82cb 0x3494688826518ab 0x344607d86f1071e)) (q (w 0x29e2692c6f90e21 0x35a63878c1f0cbe 0x127c353840509dd 0x35be6328078880b) (w 0x20ac6b8ccf31aa1 0x112c27c8d111ae7 0x35d625c81650042 0x482469c1c311a5))) (q (q (w 0x20026bbc047039e 0x20062798827196e 0x249e1f98047124d 0x1eb41dc878f0649) (w 0x164c66e84150116 0x249c090819d0832 0x1c4c37a86f70cc6 0x20a23c7c27d0e22)) (q (w 0x317c209492786be 0xd2c37c839b19ae 0x20fa62fc019075a 0x1c4435386f909be) (w 0xd9c62f8364907f 0x20a462fc34b075a 0x20fe41f88410aba 0x2002420c6a70e21))))) (q (q (q (q (w 0x1e3c49348019a22 0x1e3e6a6892d10e6 0x594010844b1002 0x111427148019aea) (w 0x249e6a6887310ca 0x8440080db01f6 0x33760e180789003 0x35d60228d770242)) (q (w 0x1372400c80110a1 0x2c1c42548419082 0x20142998d609af3 0x30aa6b0c85b10e6) (w 0x15542778c3f0d72 0x13cc2258d111ac2 0x211c0b280210de2 0x9344d54d619002))) (q (q (w 0x846b088729af7 0x35f63668c2a9ac3 0x348c44088db06ed 0x36c07d80f310ca) (w 0x358640081651ac2 0x8ec6bfc6cb06ed 0x12fc216884d1b03 0x34443ff8533080a)) (q (w 0x1bc427988490896 0x2102202c02102ca 0x157442587ff888a 0x213c40084051096) (w 0x2122010cd610042 0x212c2ae8d791afa 0x8406d80fb01e6 0x860b288011ac2)))) (q (q (q (w 0x596398877504bd 0x1db2202cd7719b9 0x105420980870632 0x86010886c8eeb) (w 0xca411a82690525 0x1fea400c0451aea 0x21da420c3b1075a 0x29427040218042)) (q (w 0x1f6433348498952 0x213e1dc89a49097 0x211266ec9a51029 0x2ffc48b4d119282) (w 0x344610b8d109ac3 0x2baa6bac81510de 0x271c4224aeb8ab2 0x360e04585929af3))) (q (q (w 0x13226c2c3bd1349 0x2544e144c99a2a 0x3ec68ac127024a 0x25403c4d878de2) (w 0x3626093812507e6 0x362e0108d871259 0x24626c6c3b91549 0x36c6c7c4df0d4e)) (q (w 0x36261fa8d889b23 0x350a6a3cad11a8d 0xeec6a38d4397ae 0x356e09e8d5a9b27) (w 0x3c0318d0500f2 0xeac485891d1b2b 0xf4c6ca4d9787e6 0x24761f98821123a)))))) (q (q (q (q (q (w 0x174a6cac1c302ed 0x34ec48e4d9997b2 0x1bc407d8cf71b2e 0x33de40288650042) (w 0x4fc05a8807139d 0x24a2403c3d31b2e 0x34fc3b1874f00f6 0x15741bd810b126a)) (q (w 0x201c5b58ad110b6 0x201c491891c900f 0x15746af8d910586 0x201467b80211056) (w 0x247665b882a900f 0x36c6c44807900e 0x2012491c55d126a 0x216c49ac6cd1836))) (q (q (w 0x248e6c388651246 0xdd41e7c3cf1041 0x34a46b688db134a 0x53c0da88650aba) (w 0x844038d871246 0x13262648826900f 0x362a491cc5f1089 0x2632403c815100e)) (q (w 0x21424e7c4a11446 0x2732403c86d100e 0x11421f49cd81f6 0x1884484896f144e) (w 0x3cc0934a23846e 0x30d62228c3499ef 0x264c480883b001d 0x20ee13686ef01f6)))) (q (q (q (w 0x27f62ae89fd100d 0x216a694c55d1b1d 0x846c34c97992e 0x330606d8cc09a7f) (w 0x357e0928d771385 0x73c03c83f31259 0x35b66af80f70256 0x11c03c83f3107d)) (q (w 0x357c06d80f71ada 0x35b669f88070042 0x34fc6608021024d 0x1e40e181249983) (w 0x24b449380db07e6 0x201c0108cc1008e 0xe2c09349279a7e 0x3c1158b54925b))) (q (q (w 0x36c079838d107e 0x1146138ce50f1e 0x133c2688541125a 0x35b435986bf124e) (w 0x35cc69f88070042 0x9b4377838e871b 0x36c69488648f1f 0x356241fc6ef1abe)) (q (w 0xe3441d883f13fa 0x21b442888070042 0x20ee61a8860871b 0x26ac12688810525) (w 0x62c093894701e6 0x62e310883b10ca 0x2c1c41dc0db024d 0x218c42c855d107f))))) (q (q (q (q (w 0x270c5f0418b8316 0xd164a3834501ee 0x62c1a288810539 0xe8c0ff418b99ee) (w 0xd1613285c318ee 0x112c4e6818b0719 0x27aa0c5c021100e 0x215442f84451076)) (q (w 0x844e6818b10d6 0x8ec1bb418b8896 0x30d441f88588747 0x62c4368d650aba) (w 0x30cc458418b8042 0x35f40c586ef04da 0xe34403802119ee 0xdcc1a2800e8317))) (q (q (w 0xd16022823b0d96 0x9945e58a971085 0x1144328c35001e 0x111451d4373808e) (w 0x215442f88690c0e 0xe341a2837310d6 0x62c22589cd005e 0x4921a2c021100e)) (q (w 0x841a280f31386 0xd16403818b008e 0x7921b9c6b31855 0x4941ba818902c6) (w 0x1afc1b980f3016a 0xe3401083450d66 0x58e403818b008e 0x8a411d8cbf184d)))) (q (q (q (w 0x79602286cd06ee 0x2f2c0798ce9001d 0x58c377826d071e 0x62c022804703ca) (w 0x861c688070042 0x58e0f28cf71af9 0x29ea010c02110ed 0x3144438418b95a2)) (q (w 0xd341a78b92868b 0x1d521b9c36506da 0x13421c6c34d069e 0x1b02403cc270056) (w 0x30c405a46c1896a 0x95c263483b896a 0x1d3c1918af2898f 0x1d7c3b18b4f107f))) (q (q (w 0x24bc331856101da 0x22bc659887d06aa 0x2d041bc484384ae 0x2166307884290ab) (w 0x22bc26f8d551065 0x246436e892f0d4e 0x17b4389485f8aba 0x2d2c35483811a7a)) (q (w 0x21862ae880b101a 0x1d2a431c2530f49 0x1ee420c8b1d0646 0x16dc29885890e1e) (w 0x10b42e987710d4a 0x207a434c5610ab2 0x1a945a5486b885a 0x207c43588690ba6)))))))) (q (q (q (q (q (q (q (w 0x294260481f8c32 0x1cc45a784a50706 0x21bc1098a9090d3 0x18645a586a51042) (w 0xb428d8b6090d7 0x21c6031817702da 0x1b04458cca3001d 0x249e5a586f9108a)) (q (w 0x161c20c82850ee1 0x10b422984550b16 0x270e0098a9a925b 0x299a4e6c4350ba5) (w 0x27f65a587130dea 0x34c2496c92d10dd 0xebc4224a3b87a2 0x17f2548c82114f7))) (q (q (w 0x982579c65d049a 0x1e9c38782ff0eee 0x1a942db85b90d3e 0x1dc42e984730a56) (w 0x1c3a5a0c42d0baa 0x14ac352869f10c6 0x2cdc3b885d30a62 0x19925b0c42d0426)) (q (w 0x21c6c14b9384a6 0x1d8c41f873097c3 0x61433180ed0ebe 0x32cc43e835306aa) (w 0x20fe12b88af18da 0x286a618c2010ba5 0x183c6368cb30d3e 0x7dc5a24a1b84ae)))) (q (q (q (w 0x17525a2c5ff0bf2 0x30d6219898d08e6 0x21a43b0800101d9 0x30f459a874b0e76) (w 0x42c42188728003 0x8441c84f909ae 0x11a425f48699026 0x1cdc3ad80d698ef)) (q (w 0x33060c684088eb7 0x265c01586c1001d 0x21bc670861b120a 0x242c06d8d391946) (w 0x2e9c08f86011a3a 0x21a441c84f91056 0x2a4c2e948698042 0x85c21689b50ee2))) (q (q (w 0x18c6ca8d1a9527 0x1b04294800f0486 0x94c1278ca30002 0x23ec68e890b01b6) (w 0x135c0858ba70c02 0x1b3c4158ba70756 0x8441c84f910d2 0x162c38848698c32)) (q (w 0xa0c2468419171a 0x2cd445c845508a6 0x21a442d4cf7987a 0xeac595486990a2) (w 0x2d844374b2b9646 0x110c496892696c3 0x1bb459580f51076 0x8b40078371047e))))) (q (q (q (q (w 0x21cc5b0881f047e 0x2cac30c84d71086 0x28ec1b882010216 0x207e27c885b1072) (w 0x21a241dc0f50d81 0x207e4288021103e 0x2052434c8e11681 0x110240fc86d103e)) (q (w 0x339426949278052 0x2cae2798864925b 0x94c4fe81bd1aad 0x1bd437b83811683) (w 0x246436e892f0e26 0x157450d8b6190f6 0x2054595c8391656 0x21b4428881f0042))) (q (q (w 0x27b64f6870e903f 0x25fc4398b3b10dd 0x157456b86191086 0x210e41088cf0ac2) (w 0xef4191885b1072 0x24740858d510832 0x207c0108805036a 0x25fe0d48cb4903f)) (q (w 0x218a40fc81f1029 0x1bd437b8381091a 0x31b449787130b1e 0x129463a48638e22) (w 0x31d606989b30982 0x104a40fc81f10a1 0x106265ac31d077a 0x21b2694c3230362)))) (q (q (q (w 0xd4c39a481f903e 0x13746ab87129a63 0x2d2c35386f50dee 0x2cac40f4d3f8aba) (w 0x26aa40fc8150042 0x207c4284b2b84ae 0x27f617f89fc903f 0x192a40fc81f10d9)) (q (w 0x238421987d38fa6 0x8441c4d51927e 0x328c008800e9aab 0x93c40e80a50eaa) (w 0x23ec08f883b136a 0x209c264885718d6 0x1d7c07644c98216 0x90c0e18d1a903b))) (q (q (w 0x20ec007812500c6 0x208468e80db1946 0xeac08f8ba718d6 0x21ba5d3c82b174e) (w 0x132430c882b1526 0x20546aa881f174e 0x2a4e29887a48993 0x1c4c37a86f71681)) (q (w 0x1b7448c885f11f6 0x214c413855d10f6 0x2c1c6298d3e904f 0x42c41388650aba) (w 0x13246aa8021103e 0x1c4c17f8a92904f 0x1bd437b88fb139e 0x20242ae88611696)))))) (q (q (q (q (q (w 0x1324413880d101e 0x2bf2264cd550042 0x293c40c8379063a 0x2d3c3578d369033) (w 0x30f4000874b0706 0xc8c1418b6e8003 0x42c485870832 0x2152000c253049e)) (q (w 0x2d2a141c6cb1076 0x2c9440c458796ce 0x1b2c42c86190002 0x42c14185870ac2) (w 0x29406b481989ae 0x2a3c26180110eba 0x328c431842d001e 0x1a9c37a838310d6))) (q (q (w 0x1d765a5892f10de 0x27141bc8c810e9d 0x13a43b184430d72 0x36c38780ed09ce) (w 0xe041bf86a906aa 0x15842aa84d70002 0x216430c88730dda 0x20ec3ae800189ae)) (q (w 0x1d7640c810b06b6 0x28ec3ae80010b0d 0x13246aa881f0216 0x174c3138c368003) (w 0xd4c1aa872d0e1e 0x216a264c6a90d5a 0x8644e640018002 0x6f419084188ebb)))) (q (q (q (w 0x600088149033 0x1bdc37a8a93139d 0x21944b687130e22 0x216c6a68c6d125e) (w 0x201440a80011aaa 0x210a413c91d0003 0x216c0da8d851a52 0x46aa810b104e)) (q (w 0x210e0458886904f 0xbdc17c8b5b0701 0xef42b0884310a7 0x106420a88cf0b2a) (w 0x209c405880d0a66 0x21440108001036a 0x202e12b8a408003 0x4e42ca807f02bd))) (q (q (w 0x1d9c39d84a50366 0x14cc0698c750982 0x4fc62384648273 0x6ce1278d4882bf) (w 0x3c5ff889b08c9 0x217e07c84e6904f 0x3b2430c0c114e1 0x33da431c4a1094a)) (q (w 0x18646358bab04a6 0x133c2688529084e 0x21ae08588590d92 0x29412780110ea9) (w 0xe9c6358bab001e 0x27dc47f8d331076 0x42c410886f042e 0x201408f835b0972))))) (q (q (q (q (w 0xd6c41c886b123a 0x207c40a84ad09ae 0x21621d3c0210002 0x2d046a748599436) (w 0x1bdc0748bab09ba 0x2d2c30086a70dea 0x20e442c88650aba 0x841d388150216)) (q (w 0x21ae23687d2874f 0x233e085885910e5 0x2112141c3d10505 0x2cec586496d8f52) (w 0x330a141c8cf0506 0x12b436683d1100e 0xf6c11f8cc2919f 0x1b344678c27161a))) (q (q (w 0x20ac4028283095a 0x132613f84c88507 0xdfc1c1841910de 0x18646c288211676) (w 0x140428a84e901b6 0x134446b847d08ca 0x21cc36686ed099e 0xa0c0a781b51056)) (q (w 0x12b4085883910b2 0x41d3881f0042 0x12443a94001902a 0xa0e33287a50fc6) (w 0x1c4c2c982ff0bda 0x1bdc1c0887b09ba 0x2d2c35486a70dea 0x15745b043a78aba)))) (q (q (q (w 0x20e4085885910ca 0x21440108001102a 0x12465b687108003 0x2f1240fc9e70c01) (w 0x20fa42cc611088a 0x2d2a41fc60f1436 0x233e37c892b16da 0x235e35c8c7106f1)) (q (w 0x22da000c00110d9 0x8241b249cd8772 0x26c406a8ca50fce 0x16245c687109363) (w 0x1cec3a589b10a62 0x104c20a83190642 0x10524d8c3b916d6 0x31ea4e7c1b5077a))) (q (q (w 0x47420283298652 0x12d407a8920823b 0x279e11b8c42880b 0x21a6216861310d1) (w 0x286e0228235052d 0x27b251dc0c11671 0x1d3c06b82ff0036 0x3b43af87630eae)) (q (w 0xbfc3a74757814a 0x1a9c431870f0ec6 0x2da23abc7570982 0x1e9438949ed81aa) (w 0x11144fe4a418a62 0x21ec69e8713037a 0x210a538c55d074e 0xbe44214a9385ee))))))) (q (q (q (q (q (q (w 0x34d2421c4190b2a 0x10d43ad4afd8ac2 0x1abc1a984c1097e 0xe043ab838286a7) (w 0x15745388b8e8eaf 0x106454985948eb7 0x2bf41c08757036a 0x30f43ab89cf187a)) (q (w 0x1dc23abc75b15fa 0x181c4d34a718c26 0x1e418a8c7a934f 0x70e0ce81c30832) (w 0x22c2549c23510e1 0x26c441048b19076 0x248c54988b09363 0x8d408e88051362))) (q (q (w 0x248c458804500c6 0x47640289b109f2 0x80413e886910dd 0x20ac1b8882b0476) (w 0x2a4e658882a90d3 0x214441c811d10d1 0x10541de8820823b 0x2dec5494b0d836a)) (q (w 0x4744288b0d036a 0x21a64d88868823b 0x8d468281c310e1 0x22c406d804500c6) (w 0x2a4c6b8892318d6 0x21920e1c83910d2 0x47441c81c30eb6 0x476000802110a2)))) (q (q (q (w 0x325c4d883d31245 0xd442c487568387 0x20141e888450b0e 0x20e44158415036a) (w 0x42c13e81c30756 0x474000802110a2 0xad4176411d90b6 0x6f42f689fc8387)) (q (w 0xe9c43d86dd0e26 0x224a2c4c55d1756 0x6f417b81eb0032 0x105420989f7014a) (w 0xd9c5d58c6b16d6 0x79409547578692 0xddc11d8cfe83cb 0x21a60c785808eb7))) (q (q (w 0x21c66be84b10eb5 0x162641c858910c9 0x5d2449c82b09e6 0x248449b886919c6) (w 0x18c63580db0246 0x328c41d800f008a 0xeec6798cf51a3a 0x1d5c25684b90756)) (q (w 0x8444980011072 0x20aa091c82b023a 0x48e01081230b12 0x153c28a84051af9) (w 0x79423e8a4302d2 0x13cc25684d1099e 0x1b3461641698d9a 0x10161d58a4283cb))))) (q (q (q (q (w 0x6d44028c1b0b0d 0x20e4432855d074e 0x8409181690d9a 0x1d42000c11d0002) (w 0x184c49c40218e7a 0x48e10e89f6823b 0x1db2000c00110a1 0x105404382f91576)) (q (w 0x6000886c82d3 0x23ec04382f71991 0x2eea1d3c413082a 0x9141b8447d8076) (w 0xd4c44680b48a9f 0xe9a1a9c0a3027e 0xe9e00c8601014a 0x1b0c38387051259))) (q (q (w 0x600088768b0f 0x16265b58c8f0825 0x1bdc3a8c5590e21 0x189e31387a68eaf) (w 0x2b02434c6af19b1 0x33bc66c86a7156e 0x3341b4820d13da 0x34f4551486990d2)) (q (w 0x1d7c228844f0b26 0xd3c4b980170e62 0x26da00bc6af069a 0x1062446c1eb05ee) (w 0xda2449c11b1716 0x46c4c188ff002e 0x292200bc0cd0376 0x21a4437892919c2)))) (q (q (q (w 0x8041dc8add062a 0x128435848699072 0x21a643480169163 0xe0456e893b1119) (w 0x5c1ae801510d2 0x21b40dd89830236 0x33cc67a8d1d019a 0x1fda00bc0010fee)) (q (w 0x400b886d1142 0x10cc262401790b6 0x1cd43df853886bb 0x576028815c90d3) (w 0x223625184a50269 0x2922018c0310235 0x1ac247dc929067e 0xf0a491c7e70956))) (q (q (w 0x114408d49298f2a 0x24de2628595125b 0x21424c1c65d0d29 0x32c52d4017802e) (w 0x46c08c828b01de 0x2eb408a49b1965e 0x29a41a8835701de 0x35a43158b2f026a)) (q (w 0x1d2c2ae8aeb14f2 0x1d3c3b4873b0ec2 0x3be38781bb0ac2 0x1dc23b4c31d14a1) (w 0x1e643d649fd8c2e 0x1be437a86f7078a 0x29a63538c7714b7 0x2a341e2862b1361)))))) (q (q (q (q (q (w 0x1d843c9803d0c32 0x210c17c8ad70e96 0x106420a8a690e1e 0x15742ca8afd187a) (w 0x238a315c1bb0b22 0x18ac2ca80c7125a 0x29e4520462b8376 0x184c2e847938a62)) (q (w 0x18a23c9c7930b6e 0x183c5334843969e 0xa1e143828f05fe 0x44c471caf51371) (w 0x1a9c37a86f7050e 0x296a143c7110e26 0x3ba496c62b0a62 0x1e5c31583c50a62))) (q (q (w 0x24b438885610e9e 0x228458a83230636 0x3bc299862a81df 0xc7458a40ef902a) (w 0x5c3fb80ef102a 0x186414740ef8002 0x1bbc439462b807a 0x26c61198d52925b)) (q (w 0x1fdc0dd8821082a 0x29c44cc886e9373 0x29060dd84150756 0x1e4a533c26710e5) (w 0x29044cc886f18a2 0x1064575831905aa 0x6ec20a83ab1032 0xdc23c9c9b90fee)))) (q (q (q (w 0x3ba4dcc80507a2 0x400b882b0f26 0x1e4e32a869a81df 0xc2121c2431a35) (w 0x12d446b40318196 0x103425c80ee91af 0xa421f40ef8e12 0xe0435784be9483)) (q (w 0x103400087f694d3 0x354c20a4a8d8e12 0x3bc54681bb0402 0x103425c80171056) (w 0x2ac438740178e12 0x6dc3a540ef949e 0x2a4e17c8886951b 0x211200bc01710d9))) (q (q (w 0x12846654aa3879e 0x2b5e1198c149563 0x1ee43a784291265 0x28c075875f0ec6) (w 0xddc3068229001e 0x21ba075c445189a 0x2b76359838f1af6 0x1c3c60f865f01d5)) (q (w 0x158c22284a109c2 0x1c2c2f740eb8ad2 0x36c56e80eb0d4a 0x12843ff844509c2) (w 0x3ae306837b10ca 0x352a56ec4f51b0d 0x12fa575c3bd0362 0x101a57ac5370866))))) (q (q (q (q (w 0x1adc6154b0d84e6 0x1b603681be962b 0x2d20dfc0470255 0x7a59cc0fd0276) (w 0x7e029821f0066 0x36c07d89f110c9 0x10540bf89709683 0x5f41d34b4b95a2)) (q (w 0x57c382846496c3 0x2d9e29f854702bf 0x17448b870702bd 0x743f34b6d80ca) (w 0x4fc5b3817096df 0xe640f782609717 0x2be60d28af8971f 0x5b25d3c17f0ed9))) (q (q (w 0x12dc51f4bc5874a 0x10602080a0896f 0x256e18e821312b5 0x2a3251fc3491469) (w 0x1bc44af4a8d834a 0x307e5a5871092bf 0x1bd437b86a711c5 0x2b2c56488d891c7)) (q (w 0x310e1e78370985b 0x10544478b6113ed 0x31c08a4b6198d6 0x2d3c1c14c53835a) (w 0x2dee0d68b7a98d7 0x2e1e5c38b6f06cd 0x304636c34f06cd 0x31de04782ec98eb)))) (q (q (q (w 0x249a184c3091975 0xf5465849278902 0x320625c8ce298f7 0x34ca43ac6ef10e9) (w 0x15fc3004c8f881a 0x31960ed8c648c03 0x57a455c61b1155 0x1b844d5415f87a6)) (q (w 0x2ac63708ab09357 0x2caa5b3c3d316cd 0x182c4054b2b8dca 0x2e2e1e98b8a9017) (w 0x343a5c2c4ad1709 0x1bbc6744c978dde 0x32ee0cb8d2c994b 0x2efa50ac3d31429))) (q (q (w 0x1b343ad4bbf81c6 0x216637088588eb7 0x7a661c1971a5d 0x59c62e401f8862) (w 0x317630b8d3882cf 0x1b4240fc57f103d 0x1b8c40546d18dde 0x325e3648c969017)) (q (w 0xc1a438c6cd10e1 0x30c00f43078c26 0x30e1b183a6803f 0x10542098087174d) (w 0x6044978382874f 0x2e3c5274ba78306 0xe0a5c7c3510df2 0x33260be8abb0d52)))))))))) (q (q (q (q (q (w 0x3fc3604ce38eda 0x1b7c5ad89ac8d83 0x219407d87f696b7 0x1994317893099d3) (w 0x84c6284cef8e1e 0xdc41008c5099ef 0x3542682c3cf19ff 0x197c3eb82070946)) (q (w 0x2114597870f0e6a 0x16d43ae8cf71a0a 0x1b4c307886f1a8e 0xf3c5908d50965f) (w 0x1bdc422886f19ee 0x2cbe59786f90dea 0x307a682c3d11009 0x343e36980170b0a))) (q (q (w 0xf4467f4d1b965e 0x1be44378805108a 0x2082597cb2f1a36 0x2cbc3658cb5172a) (w 0x346e65a8820972b 0x1be44028c1b1089 0x2cbc3658b951a1e 0x2e5667f886e965f)) (q (w 0xeac5914cff8756 0x2cbe5978cff1a1f 0x1b4c00b8add01d5 0xe8c40a40eb902a) (w 0x2cbc07586cb0747 0x2c341c740eb8fee 0x31da586c0f31672 0xc1c09083a50c86)))) (q (q (q (w 0x8fc00780f3016a 0x1e46218201045a 0xfcc35c832d117e 0x20841e7837507ea) (w 0x9141bb4b2f996a 0x33fe59d8d1a98ef 0xd5c1ac875d0e69 0x1c43f08cef0d5a)) (q (w 0x34a420a8d470342 0x211437c83b115a2 0x33fc4378615165e 0x2cbe43986d3002e) (w 0x30d420c893b0e7d 0x33a458385690ac6 0xa3c017812101b6 0x74c2c2831d166e))) (q (q (w 0x18543698017100a 0x328c5c58c6e8e7f 0x21bc100873f1042 0x306c1e886cb06e2) (w 0x1b4c00b880503a6 0x1ae4586800e8e7f 0x331c60a822d047e 0x1cfc42287a91042)) (q (w 0x21cc3778b2f100a 0x1cfe3fb8709081a 0x9b45ef80471795 0x309a377c6ef1a4e) (w 0x15040af4b0d808a 0xd423e4b2f8a92 0x2f7e39b8d5c88fb 0x21d4015c02b001d))))) (w 0x16fc30d89970bbe 0x11c4ee812890eb 0xfcc4a388bf00f2 0x8bf87ea)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1144037463540572278),(3,222653386473476),(11,1008876143438897217),(15,454888303322406917),(16,27204004159657835187290116),(21,108312969625746),(24,382828510462550021),(32,62870636594534725597626501),(43,22971287808256118655918084),(54,87046200998802779254521880),(56,222654191878160),(64,53332622319625),(66,9408965512754617917662),(77,1450145),(79,9445804952208547651729),(88,382836206641291283),(89,117658147291287),(91,14646867932857311076356),(97,35665710003088261942329365),(108,118780060956255684734894084),(117,55315034540737750830161944),(119,4990047236500343923828959371288631),(120,64382199801014222205427859),(130,14646953510047129419780),(131,117659959230615),(142,61030076817476),(143,35737685041193),(145,454896551404675117),(156,1967616586453097127411857257381917),(162,8707894651364685938852),(164,986391685037916307),(174,18135547645317204219691025),(175,8043699253277296402579),(177,7969952807180618244249),(178,16322195845417702990692356),(179,4787195889158277701776605744422962),(180,21103969179244585491051338599049166872),(197,160950340949933194915419930640),(213,184663529318678545),(217,1703858592503990330643491647037444),(223,972870438983245969),(224,29016581061176261829951504),(225,71335294173757310892351628),(242,117112149811369),(274,30224768984008544149979140),(288,125906632220845),(289,8449455557607280443525),(305,8117522257818525302825),(321,274854729019146898384798203934),(323,11601985120964804270721612645487399509050165239824),(332,73752998423671668011630738),(340,6044306632224107511002792215199756),(350,619040748924427585253996273818),(355,8117522257819062239384),(367,32643210941568358499459089),(377,486445941138989091),(387,59380406591524),(388,100067035119783),(404,56826413392396192471875724),(405,106114751766686),(406,11879686302),(407,8560158545546373832856),(418,9371972879435638153252),(425,2341832803145253515507009867002730758489210904),(430,454914145604182036),(431,69825901371479),(441,25389988132834501703467032),(447,3691298838),(451,56826413387887094682329232),(454,25389397796478001650769924),(465,134155788001320),(467,29017724844892069222907928),(483,4501271293853754974231),(487,103916399665196),(492,106115556016156),(513,139650863153334),(514,14295670845),(558,222658218901580),(573,1153052362061488304),(574,2029326517135263023113),(584,65289927304967419465744407),(597,14647120165776485146642),(603,8191345281054136311955),(605,1153027620096893088),(611,31435871632023758079074340),(612,21103888014940827248423988711341236263),(613,9003002018649968648388),(614,120960776315076),(618,382835107532316680),(627,999917878962077846),(630,1044961020786090153),(649,409874299294556180),(655,9076897086833958805714),(662,572010485097168925),(678,123160135106716),(679,125906699329669),(680,995415378645057565),(681,617050326306177060),(683,32040113316027771239383056),(703,974901),(707,9261364529220120387771),(708,32040113293503725050495021),(733,3800475185030400983044),(742,468418346409599001),(753,8707903660212067082409),(756,1062977070777794724),(766,1071984270166769830),(768,3691421718),(772,59380540940373),(787,1783486482649661516),(788,35665341045682191739256836),(789,26391030824985),(792,16443154532),(799,9261323995170582331555),(804,4021867644610805334060),(812,8560320691627646886052),(816,436865108451442708),(846,8117490733720645378193),(847,6644228134),(848,9224362949179656364115),(864,968376736504062099),(872,1040449173949014168),(878,69825498636358),(887,1040434330542088345),(889,17248010336),(905,8523726942),(906,382843355748802580),(909,17114292278),(918,486445941139071012),(919,213862125879372),(920,216056316706820),(921,27202085455049552476389380),(922,218255339962372),(923,220454363217924),(924,220459195646028),(925,217706389553168),(926,224852409729028),(927,453140762957719151201059414040),(930,3252489),(931,604186074354943536047022768293),(932,213858098855952),(933,215507366297616),(934,14757800630218742456338),(935,220455168622608),(936,572024230804987995),(937,224853215133712),(938,25388696716618210033680388),(939,69826908004443),(940,3252501),(941,972894631594729641),(942,3837377684775725506565),(944,3252503),(946,3219739),(948,454899299512557576),(949,3350811),(950,29015916919841163728584720),(952,468429892758446116),(954,29016618017721401102008344),(955,3252519),(957,3350823),(958,3186987),(959,3219755),(961,32038231518424479794610180),(962,3350827),(963,3837138964855463813125),(965,3285297),(966,14905257468874591666192),(967,127005875314838),(969,9445777926760881848493),(972,3350845),(973,423386199433338905),(974,3252549),(977,1031417784297619619),(978,4095654622005155168302),(979,217710416576588),(980,35738087694377),(981,3187039),(982,224307486343244),(986,3187055),(987,3219805),(988,216061149134924),(989,237713202667162534831567568912),(990,3285359),(993,15906586797),(997,64382015229984645896618120),(1001,490950639540076588),(1003,4501537034272000925731),(1006,1416263397510015110796392331549878651709440004),(1007,62870636635070970534658181),(1010,1099008615502201037),(1011,218256615301124),(1012,9224480051571094888658),(1020,6346382558636177530924),(1022,837755296960454709),(1023,572022030775074903),(1024,55314739582013447204946053),(1027,9003038047446853370021),(1029,495452590638030889),(1033,15436415081),(1036,53330676391953),(1037,97318120980524),(1038,14462634679850527547410),(1039,609131789255712062669834346549),(1043,609140252437497739804618801284),(1050,14362787959),(1053,968376734759198867),(1055,38387748668272371189489688),(1056,810733699196231739),(1057,118781315456459233040662532),(1059,117656267841633),(1060,531472589483319315),(1061,1765480330611736622),(1063,292763115857453088),(1065,572022027553480751),(1066,1099004215777730706),(1068,463922444504473638),(1070,972865490711093381),(1071,8191327264457341788313),(1072,50583239565331),(1073,10256772556582583205911),(1075,75566940555442764249710789),(1076,237712598388855278441920086020),(1077,490950639540117548),(1080,118761551470761),(1082,73753182900152591858458770),(1084,51682885427222),(1085,53332152868895),(1086,495453140528062505),(1087,1040432131049070728),(1088,99517145063570),(1089,123706736386205),(1090,31435650401695414199025681),(1091,1807988108998335512592),(1092,11878801468),(1093,3911115109376611991556),(1094,10404346509172259651611),(1095,32989040254996),(1096,32989308690468),(1097,51083240936376629366824980),(1098,1026915284316102803),(1099,3984965149814423920681),(1100,486445391383207977),(1101,9224480056518695936147),(1102,53330676514845),(1103,9445746397716004733073),(1104,53330676514841),(1105,584378427639960483573290868876),(1106,32989308690452),(1107,454896551270432809),(1108,1044928033423827089),(1109,1099005318040756393),(1110,1044961022799421613),(1111,56628540227625),(1112,4501537032623069241394),(1113,126456052408487),(1114,454896551270432813),(1115,270245118056177705),(1116,3763523139640452431888),(1117,71333560125763489279221905),(1118,70125409069397757016703121),(1119,70125999545361997562716313),(1120,1098999269854716051),(1121,9076798002144061595846),(1122,1053966022695551133),(1123,9224371956933029675167),(1124,17114718310),(1125,572010485164728352),(1126,9076870067985375895718),(1127,7969961829219655180343),(1128,9076770979996407218326),(1129,95668317429913),(1130,9076761955201811939474),(1131,968389930979336365),(1132,3911115109377417396240),(1133,16443154516),(1134,9445804952208547520681),(1135,117108324352147),(1136,56631627382820),(1137,4686026990258655297556),(1138,7121258459103539544200),(1139,27204003916433218269806615),(1140,7969961809431265280153),(1141,47834460618772),(1142,124809067012292),(1143,1098999270056067285),(1144,102258675392541),(1145,106114751733918),(1146,9076838541686392299686),(1147,11678261392),(1148,12953542800),(1149,8707705476538151764125),(1150,3691421734),(1151,30240126828564),(1152,1107986124989816982),(1153,1098981675319533731),(1154,9003074085041173471428),(1155,11476934800),(1156,125905692598408),(1157,98967589756989),(1158,1044931881915932808),(1159,56628808704041),(1160,837768498280669245),(1161,124809335472341),(1162,1022374296796299300),(1163,9224218816399864447120),(1164,69827176439895),(1165,16845856894),(1166,98962556592157),(1167,17114292368),(1168,999917878962176150),(1169,65965414036981566971374739240761049092),(1170,1044931882318635144),(1171,15302434957),(1172,14610109570293113913372),(1173,69822948237334),(1174,16577388646),(1175,8523595827),(1176,571990141984718890),(1177,57179302821905),(1178,117110539198492),(1179,3579082728196762968084),(1180,499958389490360388),(1181,4362215433),(1182,210466129132587454921537937429),(1183,59380540940324),(1184,35738087759908),(1185,12953460894),(1186,1099007517265797316),(1187,11879653534),(1188,90713736257586),(1189,824254399589310608),(1190,9076811514592278274246),(1191,1108014716520554694),(1192,74357129233564152391524505),(1193,8560320698775009304709),(1194,1098984424501321892),(1195,382838957232390169),(1196,463901000940683272),(1197,3800484178484351311913),(1198,8523427183136846692516),(1199,118209782268057),(1200,125358017388681),(1201,32439150157865),(1202,554002134774620196),(1203,22541666271252),(1204,119859250946199),(1205,128655344099495),(1206,102258943828009),(1207,7564011842069960360093),(1208,237704134801178227474727927832),(1209,382851052867067929),(1210,73753182900152593737392292),(1211,22542136057876),(1212,436871705789669396),(1213,55531511914516),(1214,3837377677627759034388),(1215,1842025578270933025),(1216,454916894383054877),(1217,1062977069368344687),(1218,65287897906401483304542244),(1219,752158315597078564),(1220,7969961829224420925593),(1221,8671001142324062691491),(1222,50583374045252),(1223,35738154672153),(1224,35738087563289),(1225,118209782268051),(1226,436895895850819609),(1227,1099008066954502308),(1228,125906699329705),(1229,50583374045204),(1230,436884902009765917),(1231,118207836004499),(1232,126455314186407),(1233,1004422576154566802),(1234,292766964148150304),(1235,531485236082286662),(1236,125907034874029),(1237,56631627538470),(1238,47832447205401),(1239,752158315597078536),(1240,99517413531709),(1241,414377898519330836),(1242,454893802491289620),(1243,16624427273292065200537604),(1244,102816485244956),(1245,1098981125563646109),(1246,55531042127892),(1247,55531176370196),(1248,14295670948),(1249,3837377677625946873861),(1250,468427692258435089),(1251,35738087759892),(1252,1098981125563719844),(1253,414377898989232157),(1254,292763116193030185),(1255,53330676391965),(1256,140203236565190),(1257,247711724743057416),(1258,531479188164239430),(1259,213857293451268),(1260,8117414164280441512081),(1261,531478088451285062),(1263,134705677983913),(1264,68010194762987969937875091),(1265,1040434329870999715),(1266,131403183644834),(1267,9113754549483296104617),(1268,9445804952208480247977),(1269,531472590490353686),(1270,454910295165779973),(1271,62870636635070971071570060),(1272,531481386717716502),(1273,17114259600),(1274,436896998315434013),(1275,32989040255012),(1276,270246217769132073),(1277,12953510032),(1278,454914145603887140),(1279,9076793500193768792262),(1280,131400163344502),(1281,995412078834753689),(1282,824246703007883400),(1283,91817140215858),(1284,9076798002144061104275),(1285,3837377677628765667349),(1286,454896551404675113),(1287,382838957366747165),(1288,9445881512850846253229),(1289,1153052360249286801),(1290,56523702313132271911280787),(1291,56628540252201),(1292,1067476271821963476),(1293,70124191570778093304094853),(1294,972865490710093833),(1295,7969714099903464398898),(1296,8781690636508180324518),(1297,69218825439196622145953945),(1298,38387305910397901178519568),(1299,1044961020786090148),(1300,1071986469458567338),(1301,8191327264457341984921),(1302,8154384221869138354346),(1303,120406859235475),(1304,986375739904565395),(1305,31435797935126603150729241),(1306,382838957232504857),(1307,3800295016303744548899),(1308,3837386668332527419400),(1309,46733808017427),(1310,25993159635432724009992196),(1311,382838957366747161),(1312,116561924366477),(1313,14295728309),(1314,114905944981512),(1315,1837536273637007380),(1316,71333523232275341860118673),(1317,138003475005653),(1318,56523776100114064710279313),(1319,69822948237350),(1320,454889953663721480),(1321,73753035317191154599231620),(1322,1067410293070250020),(1323,3837170490052855488520),(1324,50583239294981),(1325,38387933014113719121444892),(1326,146090526637718666236546646020),(1327,382830710089818117),(1328,38385571736285695195611140),(1329,33549388792942766262992900),(1330,454910296306556936),(1331,92919941062758),(1332,4353845979294980300838),(1333,481918149437308970),(1334,174275680256016),(1335,10404391516031340994578),(1336,55531511914532),(1337,4685909893919564849181),(1338,436862909092601864),(1339,436871705521192977),(1340,38387305919409498479771664),(1341,102258943959085),(1342,117110941851805),(1343,134153372082204),(1344,549471593823551514),(1345,468429892288282644),(1346,454910294360358932),(1347,752158315127275528),(1348,531481387657117734),(1349,463926291654434857),(1350,1765446791144415257),(1351,1837526928593756245),(1352,102266124640317),(1353,4095397884937202024464),(1354,887266307975430180),(1355,69825498636347),(1356,9076834012795984167062),(1357,3837377677625946963973),(1358,83014805782536),(1359,16376045605),(1360,9002826316680641454088),(1361,103915996004396),(1362,270245117720600596),(1363,36874451373274903599095827),(1364,1004367593928802326),(1365,53332421550100),(1366,12953510065),(1367,31435797993673398038110247),(1368,56631157776469),(1369,118780688402291256329404434),(1370,2474746156930573076588095393259541),(1371,572024230804987935),(1372,572022030372134943),(1373,572024230804463647),(1374,572022027821768727),(1375,25993897523213369436422148),(1376,25692736069540179337207812),(1377,32439150026777),(1378,382841706414252057),(1379,436884900734509076),(1380,52232909922324),(1381,427877700808679444),(1382,35736879570961),(1383,1071984270166646947),(1384,35738154819625),(1385,35738154688537),(1386,105784551419031454325391380),(1387,99517413531805),(1388,3726688208735562776580),(1389,162180246945796),(1390,123709488029849),(1391,3911142140323983622172),(1392,1153061708850094302),(1393,46734747738132),(1394,35667149065317487313469462),(1395,436884901003075613),(1396,22542068949012),(1397,35737148039185),(1398,468396903785332761),(1399,531457195313979417),(1400,31434469602905265302347797),(1401,1044962120431427623),(1402,454910297112158237),(1403,32040076422538524711157780),(1404,1783461189653897241),(1405,53330676506653),(1406,572010485164548127),(1407,292756517445337105),(1408,531457195314110505),(1409,100067638698036),(1410,486447590608248900),(1411,51682885672982),(1412,9445746397716005101728),(1413,3837125451857222836232),(1414,604183655912936430036950655113),(1415,106114550341785),(1416,4095654622005155168305),(1417,21103969179240051613313829231030075408),(1418,124806717841554),(1419,38387896309802048309469220),(1420,8707894651364685750405),(1421,468400752277372953),(1422,499956736397221924),(1423,4095645585116200509448),(1424,12617949221),(1425,15369470133),(1426,125906699329709),(1427,125906699329580),(1428,9003074083389556687011),(1429,463926292795285545),(1430,125906229436460),(1431,8154420250116200046739),(1432,103915995889692),(1433,1346637318593495086),(1434,53332488216599),(1435,481942341511651369),(1436,945856537733341331),(1437,127008962420909),(1438,1062977070777917636),(1439,4501537039771236974642),(1440,6752197464741731164245),(1441,3984965149814021595204),(1442,609136625549358428175966994597),(1443,1153027619627049120),(1444,1115653860228999157785186401443844),(1445,29017724844892068887363608),(1446,47832447107097),(1447,216057726263300),(1448,26295833830209098598187012),(1449,119687567279481713177509904),(1450,1058448727910678691),(1451,1148555359436939479),(1452,3911101602428839280644),(1453,572017631654502425),(1454,125908377051300),(1455,184665178854596613),(1456,4686004455216410714165),(1457,12953509946),(1458,1098981125563719849),(1459,8302030231502895423635),(1460,454892702778163205),(1461,53330676514847),(1462,465521978436668582641498480781),(1463,1787966988774432805),(1464,8707908163813372436644),(1465,9445602263832808652945),(1466,1040457421293019305),(1467,572010485164728400),(1468,4353927054535982596183),(1469,35737684910105),(1470,3062407236756957167620),(1471,436878303664775193),(1472,51682885427225),(1473,572022031244836955),(1474,73752408055811411581018258),(1475,14647025575888578387988),(1476,4058752127208035762198),(1477,8301877101418111017107),(1478,4686026979260921790480),(1479,727947130257982405570657108008),(1480,531476438915391558),(1481,110620808149360572291686439),(1482,1026924081281032277),(1483,10256632915856673923093),(1484,465521676315952699018382164108),(1485,9224480056518897189027),(1486,119990389133784568323022852),(1487,3984965149811873849380),(1488,148568824678609120487421378564),(1489,270245117116522521),(1490,436884902009708561),(1491,572022027553333275),(1492,1031449121452834983),(1493,69822679785510),(1494,1769961385082691605),(1495,463918596079673369),(1496,531472589483565078),(1497,16624611794784794387357705),(1498,463918594066292761),(1499,334873742567327676045287082691137768931366),(1500,633899053149431891902951071917),(1501,16624242828372074685399044),(1502,14462814860124271362078),(1503,436896994691325960),(1504,270245118056128547),(1505,1031443076219551877),(1506,6936818038864092569740),(1507,1148555359906701527),(1508,1040457420621848745),(1509,1107988324952621200),(1510,1108014716520554662),(1511,1044941227764793508),(1512,91882088771732427979923472),(1513,14647169687227289714692),(1514,3837377668281373466660),(1515,32988905840659),(1516,454917992216961065),(1517,4353900032388126613551),(1518,454910295635566612),(1519,16321753078515690612342788),(1520,53332622581777),(1521,436895897126084637),(1522,436895897461628957),(1523,436893148413927445),(1524,968391031162069145),(1525,106115154452649),(1526,792726454156722215),(1527,544517586435451098012144985773925164531730),(1528,454892702778368029),(1529,454893802491322397),(1530,486445941139349524),(1531,454892702174224403),(1532,4501271293853956284442),(1533,125906699329699),(1534,14462540114705189806110),(1535,16845996219),(1536,468427692258304017),(1537,4685968447862754517079),(1538,125905424130194),(1539,105557210341405),(1540,1044928033423917201),(1541,1026919682362613907),(1542,127005875265686),(1543,1108014716453175462),(1544,29139205824517),(1545,869295344739098761),(1546,99517413490845),(1547,468429893160837125),(1548,1044962120431878255),(1550,8560320671284265549957),(1551,2576168112700201522889053066985496),(1552,98967589724219),(1553,8560081978854747472005),(1554,106115154321561),(1555,9003038047446853369988),(1556,128657693253660),(1557,134152566677650),(1558,2150170652287019151859979508678672),(1559,75566165760667020611002522),(1560,743151119899574340),(1561,135252212498591),(1562,3837377678728411848740),(1563,3911164656671443402770),(1564,468427692124020744),(1565,8117409660680814092428),(1566,53332488495121),(1567,999917328065290387),(1568,36876296268389996135145517),(1569,102816485244972),(1570,3579060193705750372372),(1571,9224430486133851660442),(1572,92369782382724),(1573,65289890285392778077814920),(1574,134152566677637),(1575,9113736533434378256516),(1576,56631627522084),(1577,382841704400756758),(1578,6235729168024661573778),(1579,14610258191279034998814),(1580,1126029664987136175),(1581,135805525647535),(1582,454916894383054889),(1583,572010483352559669),(1584,125908377051309),(1585,990910679573217461),(1586,869287647083937937),(1587,129208119943341),(1588,8117553784117240504460),(1589,1769979528433811460),(1590,32988905766931),(1592,99517413499026),(1593,15906676954),(1594,46733271146515),(1595,134155788001413),(1596,25993897577256564964868112),(1597,106115020202153),(1598,9003069581441411858596),(1599,465518653890705165458709717090),(1600,121510733455388),(1601,201763470950416),(1602,436871705521209361),(1603,71333560125763489614766213),(1604,454896551270391828),(1605,59380406591508),(1606,1058449279075770522),(1607,102266661511229),(1608,50583239335955),(1609,3837377677625947004933),(1610,414377900465627161),(1611,9224412494277075681463),(1612,130307497607341),(1613,11678212240),(1614,47832447229977),(1615,8043627187986475761804),(1616,33551602663467881345884206),(1617,102815948365981),(1618,628943362507443418936215150755),(1619,1031430429688012966),(1620,4353679326865300561939),(1621,3837377660033761067016),(1622,572013781484757033),(1623,1067481769849749549),(1624,103366241132713),(1625,56628540153878),(1626,35737148137501),(1627,53330676457501),(1628,1107986124788408467),(1629,92370050998425),(1630,3726467505962992566307),(1631,117112149655684),(1632,1144019870683611297),(1633,1098977826156306585),(1634,2393460521748304015173008079585284),(1635,134152566710429),(1636,572022027553349663),(1637,531481387187494994),(1638,319793508372365332),(1639,15089724916209562255388),(1640,247727119583649812),(1641,125358017388709),(1642,382841706414252061),(1643,35738087759904),(1644,454910297111961625),(1645,128657692196892),(1646,756640475553046560),(1647,129205166456876),(1648,15906676780),(1649,2576158202529282513369112030412816),(1650,1053968221517553861),(1651,382835108740366361),(1652,100615448084504),(1653,8302034752697527656605),(1654,1044950023857815697),(1656,8523427183136846692498),(1657,105563585749045),(1658,105564659490869),(1659,463926292660985897),(1660,15053110669932885622814),(1661,140204578652364),(1662,819750800968704165),(1664,9224480056518695903379),(1665,17114259514),(1666,103916399665180),(1667,604185469892033728732838142116),(1668,79792941332622217113174020),(1669,1098997070764351684),(1670,123149664878617),(1671,15369412669),(1672,837725060390625321),(1673,292763115253374996),(1674,1108004267871117462),(1675,8707709974639616966796),(1676,571992890763812890),(1678,105565599014965),(1679,8781713156152967176329),(1680,292766414929240105),(1681,572010484829167638),(1682,69826907979835),(1683,1040450823216504985),(1684,35736879603729),(1685,92370050875529),(1688,1787959292058550276),(1693,35738154803241),(1696,499958389490360356),(1697,1787962040972025885),(1698,1783461189653897245),(1701,292766964148076561),(1705,12148047933),(1709,6936818032266821443724),(1712,7527118361618585698448),(1713,119307279974484),(1715,6973684464725441085481),(1717,12617949268),(1719,6420228133959484252310),(1722,1026922980896677941),(1723,761194658957279377),(1724,102258943893524),(1726,117110136447122),(1727,15369412772),(1728,15369412777),(1730,292758717542432797),(1731,118761685704857),(1734,292763115857453076),(1737,35737685008413),(1740,31435797858561011438919716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481076,get4 s2481076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31f24eec43b0999 0x2bcc1bf4c1b8b82 0x1152579c0e516b6 0x2ec44d64c6f8862) (w 0x31f649384cc9763 0x24aa677cc711041 0x309a248c6f90922 0x1b7c0774c278962)) (q (w 0x2ec60728bb081df 0x1b1a67fc70719c9 0x194c2ef4d1b8e0e 0x1d243d784949a5b) (w 0x1745e28a4c9a5f 0x1fa638287e8978b 0x26ee365823b1375 0xea2699c3511359))) (q (q (w 0xf43b44d358c76 0x2e405581149a6f 0x34f63628c629a73 0x26da5c0c55d1701) (w 0xe041c1825d04b6 0x10b410e8bd49a7f 0x85c6cc4d479056 0xdce10b8d9306e6)) (q (w 0x1fc239fc0eb0e7d 0x1c242068001002e 0x30c41bb4d498da6 0x187c69388be9863) (w 0x1cfc075881510e6 0xeec5ee48bf9056 0x3132693c8bf01a6 0x3cc203800f13be)))) (q (q (q (w 0x20543c78ca501ee 0x103439f80eb10e6 0x2112203c82b0e12 0x21bc693840719aa) (w 0x21ca203c7f71a92 0x3ac39f88150dde 0x1192652c82b0fee 0x151c3e1832d0386)) (q (w 0x5b40bb8143027a 0x328c5c5800f00c6 0x201441081d307a6 0x351c41041c3823e) (w 0x1e424d89ef00ba 0x74c1ad83f307ea 0x104c18a8613102a 0x1145a0812099ab))) (q (q (w 0x2e2c377800f10e6 0x74c66a890b1946 0xd6c0e18805102a 0x1fdc3698d49194a) (w 0x112460c46ef880e 0x2b74136861f0e1e 0x211440a88730df2 0x3524415873f01d6)) (q (w 0x5a438740eb8da6 0x347420988450df2 0x161420686ef01d6 0x101c3fb86d31a92) (w 0xb4c62840eb90de 0x56426241698c12 0x556209841902aa 0xdfa0acc0d31a25))))) (q (q (q (q (w 0x6142b383830992 0x24e433287e30ea6 0x1b4c30a870f0e22 0x1a945578380880f) (w 0x55418d84070d52 0x1b4c30a8d29085a 0x5563698839107e 0x2b4420a8cc912e1)) (q (w 0x1b4c41f44078da6 0x1dbc03684188993 0x15a439c8b110f4a 0xec671406d8ac6) (w 0xc7458e828f0832 0x159e30a86d30426 0x1e5c1bf87bd1725 0x233c49083c501b6))) (q (q (w 0x1bbe1d584f511ae 0x173c22c82810d3d 0x263461a847308d6 0x24e438884c900da) (w 0x1b4c30a842d0e1e 0x2084377882a80db 0x70e0e18d1088d7 0x1c2c235806d10c9)) (q (w 0x70c26484070aaa 0x18542b3842d1272 0x11cc25f406d8b0a 0x1a943538a5b0b9e) (w 0x101c2b3806d0e22 0x1b4c0e185850c2a 0x11cc52d406d885a 0x173c2e984bf0426)))) (q (q (q (w 0x1b438786a50d4e 0x161430a8407085a 0x1192036c6d30386 0x1b441c41c399be) (w 0x1b63fb8d4902aa 0x1ac20aac0eb1071 0x15ac21a84a1169e 0x199422d85b71272)) (q (w 0x1614369871102d2 0x10cc32385ce82d3 0x1c3a235c6a5171a 0x1f243f0846b02d2) (w 0x6843a780710e96 0x2bac20984150632 0x221a0b4c6d3077a 0x10540d881a110a6))) (q (q (w 0x20aa0d0c6d30826 0xeac65881b18776 0x20540b488210342 0x2b5c41041698c26) (w 0x2d844158cc90eea 0x20543698415100a 0x14a41a941a18b0a 0x8e4114800f13c2)) (q (w 0x21141ba83710d72 0xb0c1dc83af1216 0xd4e36988050756 0x323c6518b8b001d) (w 0x8041788063182a 0xeac3048c510c86 0x286c007446b83a6 0x2eac651824d1716)))))) (q (q (q (q (q (w 0x187c56b882b191e 0x208419c846b10e6 0x205440281d306a6 0x1fdc6a481690342) (w 0x21bc0aa80eb00da 0xb2449f406d90b6 0x86c1b640eb858a 0x288a0b4c0d502ab)) (q (w 0x2b7443241a187a6 0x1db41d3817d160e 0x1c52164c4150b0a 0x22fc1a9c0d3170e) (w 0xc8418c82c91a8a 0x1fdc6a48413082a 0x2d846c0882a8593 0x1b4c03682c91072))) (q (q (w 0xf744cc882a8593 0x1dd46a2814f06a6 0x104c20a817f0632 0xb2442286f90e22) (w 0x35242c2840d0586 0x2012164c6d300da 0x109c38a80d30342 0x6863108237144e)) (q (w 0x6860d082411055 0x1be43878abb1525 0x105404381a1108a 0x9f416488210826) (w 0x68636987f700da 0xb260d08d3b1029 0x2114415894911f5 0x20e449786f90e7e)))) (q (q (q (w 0x20142038b4b183e 0x20543698d490b0a 0x20840368ce10342 0x1cfc41c43538592) (w 0x1b4c59d8873107e 0x20ac6c98352880f 0x20541648821080e 0x17820d0c06d0342)) (q (w 0x120452042c98e8e 0xce41788a2706a7 0x242c3108655046e 0x2662203c3ab102a) (w 0x2c92235c8150756 0x2052240ca910756 0x2082264c8051376 0x2c7c3dd456796ca))) (q (q (w 0x694207870f0e22 0x238c30c803d12ee 0x161441580cd15fe 0x343c2b5c6d3002e) (w 0x12e468781b1080e 0x2b8c21a8868880f 0xda4357834d12e6 0x119232ac0cd1366)) (q (w 0xba44b782b5096e 0x155456486550402 0x321c00780a3019a 0x2d9c3888ca30672) (w 0x328c19c8c87001e 0x12de2c280cd11c6 0x14e42db8b9d0f7d 0x32545718af7086a))))) (q (q (q (q (w 0x33438886a112e6 0x14fc0a187070a02 0x21bc47184b70f86 0x205441580cd19e6) (w 0x5c2c2840d1216 0x15ac20383ab0da6 0x345a25bc1b1191e 0x57a29cc063047e)) (q (w 0x35822b5cc3b00ca 0x5d40b8806500ba 0x4fc29c800e8cab 0x19966518655027a) (w 0x1a8661d8b6d1715 0x199625b83ab0cc9 0x3c15a806305dd 0xbbe651846518e2))) (q (q (w 0x199429f854716ce 0x1b4c25b83ab002e 0x1bbe0a186548ccb 0x195c385c4650a7e) (w 0xeac00b86650c9e 0x1c1462346658da6 0x1d1e5658a928e7f 0xdc2332c6651009)) (q (w 0x1c1469a476d804e 0x3c36088648edf 0x2bc4232899b191a 0x10240b885290a7e) (w 0x1a403a807303ae 0x1b4c00b8709081a 0x1062204c821063a 0x10242a38171033a)))) (q (q (q (w 0x5c30a831d0426 0x101c43783ab0da6 0x314443944099042 0xea431e86950c3e) (w 0x2ffc232849b0126 0x1ad41ba463d80d2 0x151c02f8171122e 0x3c0a482010c7a)) (q (w 0x1b4c00b83710452 0x1dbc243865a8c7b 0x102431e88148d83 0x101c25b86c110de) (w 0xeac3b686650756 0x75c6b04409896e 0x1db60ba816d0a8e 0xeac36980170812))) (q (q (w 0x1c3c58e87ba8813 0x106447181a5050e 0x84c147803715e2 0x5c2c28615063a) (w 0x22046a942878da6 0x21bc4108287102a 0x12dc2038409027e 0x2632143c8050cca)) (q (w 0x3fc204c865085a 0x2d406d892b1072 0xb9417084651452 0x5b4294853f0a8e) (w 0xb8642284b9058e 0x46426d8abd18f1 0x2984216803d08aa 0xb840ce84190646))))))) (q (q (q (q (q (q (w 0x8046388b1d0146 0xeac00b810b06e2 0x1c3c32e8a91096e 0xa1c42286f90e22) (w 0x21bc40a86151926 0x12dc65886d3080e 0xb861438a910756 0x192a172cd53096d)) (q (w 0x174c39e84330faa 0x1ab41ab872d0c4a 0xb0c2a3816708ca 0x12220b3c1410146) (w 0x11943568497152a 0xbb414f82af0742 0x59c13181611106 0x1f0c19686151926))) (q (q (w 0x8cc0a0813b102a 0x4b4172820118e2 0x21bc42286f905c2 0x5c25c810b1522) (w 0x12dc20383ab0da6 0x30b209dc805050e 0x2bfc38787111a82 0x1b4c30a897d0866)) (q (w 0x1bdc3e985d082c3 0x10cc0b086a50dea 0x1064142831b12fa 0x31c0d6811b077a) (w 0x101c09d886f0c2a 0x1d1c3884161902a 0x26f20b3c6d30e1e 0x106449d81670d4e)))) (q (q (q (w 0x31c0d6811b04fa 0x4ec1de840710de 0x238c589413b82c2 0xa8c49841618da6) (w 0x2b642e9428786ae 0xabe5b789568547 0x2be420d808309a9 0xd3400e82af1742)) (q (w 0x3344ab8a350e2a 0xbba157c13b1056 0x1c2c5c584630c9e 0x20141e8823312de) (w 0x1db4360863c85c3 0xdc411c8881027e 0x9f4264886f05c2 0x20141e8819d002e))) (q (q (w 0x4ec3698415035a 0x16e452a853885c3 0x3c1fa8615040e 0x328c5c5883910de) (w 0x32c39a88430482 0x2be454688210176 0x2054568831d02c2 0x161440283d105c2)) (q (w 0x6742098087002e 0x1b4c20a81a5035a 0x238c0b342418276 0xabc066831b0632) (w 0x6b40d282411056 0x16142098415010e 0x59e369813b002e 0x1d941ab8a6f0735))))) (q (q (q (q (w 0x2a3405d80cb0e6a 0x1c4417c816115f2 0x161442286f90e1e 0x104c0438167002e) (w 0x1b4c20a81a5035a 0x1b2c52940178276 0x5862a3869c8277 0xae4232888300f2)) (q (w 0x151c44f4167856e 0x14c41ae42419106 0xdc418e8cee855f 0x151c43642b7902a) (w 0x94451b42b9900a 0x7cc1cf42038406 0x15b437e850f0d62 0x1eec5d687cd06ae))) (q (q (w 0xdd20f9c74b0ea6 0x87c2e842e18756 0xbb65dd828885cb 0xbbe30a848110dd) (w 0xd761d88cc71009 0x2e7a1cfc8ab10e5 0x19ac2324407843a 0x12262a38b088903)) (q (w 0x12de390866b08ca 0x30ba264c72310d9 0x142426044d58966 0x291c1cd8135111a) (w 0x6dc54687530eca 0x104c06e810d05ee 0xe0c1c08aef082a 0x119226dc3510db2)))) (q (q (q (w 0x220c0c9848909aa 0x1c84189866b0802 0x16aa200c5770dd2 0x284423244d589f6) (w 0x584131849b0a7e 0x12dc29f889e82c3 0xf4426d884484c7 0x33ea25bc8051072)) (q (w 0x227c24482630a7e 0x343444185770e46 0xff443289f30dd6 0x2c1c08689be84c7) (w 0x6dc0dd831903e6 0x5c20a841315a6 0xe8c43786d70942 0x21141ed882104c6))) (q (q (w 0xdd425b880507a2 0x98e5d68ab283e7 0x7ca148c2910141 0xf6c42288210f52) (w 0x7ce1ba880507a2 0x1a821d1c1850ad9 0x34fa1e8c13f16ce 0x2f1a1edc0390066)) (q (w 0x15dc3818ceb0902 0x12260668bdc8903 0x20ac066888f1071 0x28d41a58d02896f) (w 0x7ce0f9882b096e 0x20ba25bc6e51761 0x46a26dc3490696 0x31c0d686d907b6)))))) (q (q (q (q (q (w 0x17c41be8c5287b7 0xf6c35686d90c1a 0x2d5c4398bc70cba 0x263c0f943db8e06) (w 0x142622584ee83e7 0x104229cc60910dd 0x90448f463d862a 0x19cc40284010902)) (q (w 0x10343918577178e 0x21b40f986b5131e 0x23142d644819142 0x314c40281d70482) (w 0x17bc22184ef01b6 0x126c36a85b50c0e 0x2b84439865d0ce6 0x15dc5ab8bc713e6))) (q (q (w 0x1ad43598d0d0e46 0x1b2c43784810d72 0x1acc284448183e6 0x2b1442245098d72) (w 0x180441c866587ee 0x2d5c28480db1056 0x12040f986b50aee 0x18c441544819a1a)) (q (w 0x19bc55487208c63 0x20e40728baf10e6 0x1acc39184a1106a 0x12040f988650d6a) (w 0x1a8664e88388d3b 0x219234ec69d1a19 0x18c40f946c18902 0x1d1e36089bf0e17)))) (q (q (q (w 0x10cc2f881eb11c1 0x1bec37e87b90cce 0x1d4c3a587d70fc6 0x1b5c25080e316a2) (w 0x23123b6c5b50c0e 0x1c8c57084d50482 0x2f6c20842419106 0x904554810d0eda)) (q (w 0x211440289f300f6 0x1acc00b84b90216 0x16d41fb83fd0902 0x7cc36b84a10c0e) (w 0x1d1c06580c70d3a 0x2082120c70b0d82 0x205434b87c31a6e 0x36c086878f0c7a))) (q (q (w 0x1b5c4f9849b1552 0x1ad433787210ae6 0x21cc4df87230d66 0x128434e81f30482) (w 0x2284436870b0d82 0x434332869c821b 0x7ce00b8876821b 0x906170810d821a)) (q (w 0x12060ba809102e1 0x2192120c2411055 0x13562aa85770f36 0x5dc01685470879) (w 0x3c48f80590086 0xfe444186cb0972 0x7fa016c8810756 0x33ac284816704ce))))) (q (q (q (q (w 0x14fc24040438d6e 0x9340ff83a502ce 0x10c43280e506fe 0xb41c380730206) (w 0x220c35b810b1102 0x90441c84d507f2 0x212016c10d0756 0x3409f83a913ca)) (q (w 0xeac41c84d5005a 0xfdc08682410d66 0x220c19b8bc4805b 0xfe41fd804380f2) (w 0xb4119810d0756 0x185457884c0805b 0xadc40a886f16fa 0x4401381770a52))) (q (q (w 0x80403d88390012 0x16608683ab06e2 0x18540d28c9305d9 0xadc40a886f0832) (w 0x7e41d4812d0162 0x80402c8249001a 0x220c48f807b06e2 0x1b2c1d5883907f2)) (q (w 0xfdc086802d0482 0xf446388370805b 0xb6016810d0756 0x21bc16882d5060d) (w 0x106412086cb1042 0xb4086886d0376 0xbdc5a6856e80b3 0x1644280832500de)))) (q (q (q (w 0x195420c85291432 0x29343c587ab074a 0x1e4403d83371492 0xf1403c81bb0f2e) (w 0xfe41fd883910da 0x5c25c827d0466 0xe440a7810d0756 0xb602c82c3005a)) (q (w 0x28c5668d310c51 0x1e541b88c711926 0x21bc1e286d90c2a 0xb0c0168839102a) (w 0x53c08683ab00b2 0xfdc12086cb0722 0x804021402d9056 0x20e41fd83f911fe))) (q (q (w 0x103467a80cd0756 0x10e1fb810d005a 0x23fc12682011125 0xfdc066883911fa) (w 0xb4021886d0376 0x16656686288087 0x15fc02c821511fd 0x205441c8349019a)) (q (w 0xb61fb802d0086 0x26b443287230801 0x1034422883906a2 0x1bec1d04043805a) (w 0x1d943dc81ef026a 0x32c3e387c50e6a 0x14c4295811b0ade 0x5c61e893b17c2)))))))) (q (q (q (q (q (q (q (w 0x221a00bc1bb0832 0xbdc57782c304fa 0x1b6442283510702 0x20540188058810b) (w 0x106406e8017010a 0x2bbc4d683810706 0xd44021886d0376 0x53c42288390db2)) (q (w 0x5e086802d1522 0x2a42021cb3518f1 0x4340168c8f1362 0x75c19f816080b3) (w 0x16440a872313e6 0x2a441d584b90216 0x166016810d002e 0x79c32182011175))) (q (q (w 0xb1c56c85cf0546 0x14c429584bd02f2 0x12e40218c790a52 0x14ac25e82a28087) (w 0x30d432540858a62 0x81c17986fb0f9e 0x2efc5a887d70e92 0x46402184a10dae)) (q (w 0x2ec592886f007a 0xc418a831b158e 0x20541778419159a 0x16443681bb1962) (w 0xb0c1d5840d0216 0x323c00b837b1522 0x5e0168845021a 0x201407283db10c9)))) (q (q (q (w 0x20e44028c53002e 0x14cc49b402d802e 0x6b4016886d0063 0xfdc00b8805018e) (w 0x21141d88804805b 0x5e0868017005a 0x2a44422835d0219 0x5c35a8703191e)) (q (w 0xee43fd4017821a 0x1fe440b402d877a 0x5c0f9402d805a 0x10e1108bd2802f) (w 0x89202cc21d127d 0x8ac14a410d83d6 0x59e6728d2c82c3 0x31a20f3c0c5111d))) (q (q (w 0x194c34d41ef8a82 0x90600b885a83e7 0x199a133c1b71a95 0x85c14742b79906) (w 0x111430685f285df 0x2c3c00042f38dae 0x614300431b83ba 0x8ec310829c864b)) (q (w 0xd765488850866f 0x49a1c3c2130c55 0x2143b843a19896 0x184c4be80c101aa) (w 0x42463243a9885a 0x18843c943b18012 0x117c231865a878b 0xe6417e870e87a3))))) (q (q (q (q (w 0x8741d9836485fb 0x60c38843db8696 0x1c1467f41838736 0x10f63088b1a8803) (w 0x21225ec0cb14b1 0x324c4fe8a850176 0x2bbc66240858c2e 0x31462244d586a2)) (q (w 0xe40dc81188a13 0x151e37c870e8a83 0xd8e00c83631741 0x298a30bc3b91911) (w 0x24c438780a503d6 0xbf400c892b149e 0x7b405387828c7b 0x24c41cd870f0c5e))) (q (q (w 0x1092053c2fd0032 0x4c452e465b83b6 0x1be41cd8931025e 0x10940ed88f88ccb) (w 0x1a763668c768cdf 0x1b0625a80f509d5 0x15fc1a586f90d61 0x1c2e29089a28e07)) (q (w 0x13944a6857d0001 0x25d2000c57f0966 0x2e463644b38b7e 0x161e36485868e47) (w 0xdc2ca808b051d 0x32c4be408b8372 0x1d1e03181768197 0x1d961278b33054d)))) (q (q (q (w 0x1db60798d7713e5 0x1dbe00680f31531 0x16423bacbeb0849 0xbdc45c41a38346) (w 0x3840cf81148f07 0x1e2e01180a0833f 0x62a3c8c3491291 0x3240aa418b974a)) (q (w 0x1e4e2bf892282ab 0x1e5e25684f3099d 0x30720b0c26502c1 0xd1c47c479b808a) (w 0x23e23d5c4250f53 0x68a3ddc4250676 0x10c3d341a38a66 0x1c5400e836c8f7b))) (q (q (w 0x1be4053471581aa 0x18f637c863c814f 0x2da20d0c0170341 0x1e0c14547bf8192) (w 0x1e0e01e862b12b2 0x1c3a3e4c03d1471 0x20c14547d5963a 0x5f420a40838512)) (q (w 0xd0c310869a8faf 0x186e30d88728fc3 0x112a3fcc87f10e5 0x17ac33d444b8bd6) (w 0x16fe2df88728cf7 0x21ca2e2c5c510e5 0x17e443945f78bee 0x17fe2ff88728bf3)))))) (q (q (q (q (q (w 0x21ca2fdc5fb10e5 0x180c43945fd8bfa 0x9ee2f5827a8c07 0x9e213bc5eb04ed) (w 0x17ac45942798bd6 0x188e2f58622902f 0x21ca30ec61d10e5 0x1bb4439461f8c3e)) (q (w 0x1b9e37388728ddb 0x21ca2fac5f510e5 0x171c439426d84da 0x19a633488728b8f) (w 0x21ca33ac67510e5 0x19c443946798cf2 0x9c613888728ce3 0x21ca135c26b10e5))) (q (q (w 0x2574439427384e6 0x178e2f18872905f 0x21ca409c5eb1025 0x2b3c439483f93be) (w 0x21fe4e888729087 0x21ca441c99710e5 0x2f24439488d979a 0x227e59d88729127)) (q (w 0x21ca455cc0f10e5 0x278c43948b391ea 0x22ee63388729173 0x21ca14cc29910e5) (w 0x17ac4d048bf99e2 0x1e3e3c78872918b 0x21ca46bcc9710e5 0x27a443948f5920a)))) (q (q (q (w 0x2336466887291f7 0x21ca368c6d110e5 0x2d144394905981a 0x24de5ba88729247) (w 0x21ca43ac87510e5 0x253c439493b95e6 0x3be07788729293 0x21ca4a6ca2110e5)) (q (w 0x17ac3b744b38966 0x24b413685fe8bd7 0x183c263476f8c3e 0x19860628660898f) (w 0x21ce2b08abb0b21 0x2b4c1b183190825 0xecc1b2820906ce 0x99e1d982670696))) (q (q (w 0xc1a1b1c3bf1549 0xedc332494f8426 0xc1618282748ccb 0x257625686ed0d8d) (w 0xa3614582d10519 0xcaa4b7c34113dd 0x25c63dd866f0392 0x25ce51d80d515b1)) (q (w 0xdaa4bac0e51255 0x1f5c061436b876a 0x1f5e1df8c888187 0x2a724cbcc250975) (w 0x24b43fc838f005e 0x11242ff49a184da 0xd2c1da83648bff 0x26c62258be89347))))) (q (q (q (q (w 0x24ac13080dd15b5 0x2c3c09449bb949e 0x1996143866493a3 0x17b44efc61f0bf9) (w 0xdfc221865d049a 0x39436c8bb116b6 0x278e464872093c3 0x179a4f2c4f31b0d)) (q (w 0x3dc09249e98d8a 0x12c4115802a81ef 0x17043f48c1b0bbe 0x284636486210c9a) (w 0x6fa50cc4f310e1 0x187c5e74a1b83b6 0xbaa510c22914ce 0xf1c5cb4a2392d6))) (q (q (w 0xd9c0618382878f 0x30e1a4857f13ee 0x1206240891702e1 0xdd2513cc130ff1) (w 0x28de3668a2987aa 0x25664ac844f1515 0x21c3c48af9064d 0x25c61e58970864f)) (q (w 0x2afa324c7bd0c91 0xd3400a8ab71232 0x46c1b6888f0d52 0x198406281af06ce) (w 0x173200ac7230afe 0x120c5b845cd8c32 0x7660ec886c8cc3 0x21b2393c72710d9)))) (q (q (q (w 0x1ca443644f789ee 0x75e0eb886c8e53 0x21b20e9c1d310d9 0x150c43645458a8a) (w 0x125e24b886c8a87 0x21b22ccc59910d9 0x15cc43645778aee 0x15d62ba886c8ae7)) (q (w 0x21b22bdc57b10d9 0x165c43645798af2 0x166e2cd886c8b2f 0x21b224dc49b10d9) (w 0x167c43645a78b4e 0x168e2d1886c8b3f 0x21b22cec59d10d9 0x13d443645a18b42))) (q (q (w 0x13c6278886c89eb 0x21b20efc1df10d9 0x1694436453d8a7a 0x14fe29f886c8b4b) (w 0x21b22b8c57110d9 0x72c43641cd839a 0x71e0e3886c8397 0x21b20f0c1e110d9)) (q (w 0x16c443641dd83ba 0x16a62d4886c8b63 0x21b22d5c5ab10d9 0x16bc43645ad8b5a) (w 0x15362c2854c8b5f 0x12722c0c5850b01 0x161427e449d8b0a 0x152e2c2854a89fb))))))) (q (q (q (q (q (q (w 0x13e227fc58509fd 0x161439544f98b0a 0x13b631084ec8b0b 0x48a18dc0750635) (w 0x1b7c692472b8772 0x151e36f85468f7b 0x332a436c1db12dd 0x1b7c5d3496f8dc2)) (q (w 0x59e22f81669473 0x60a308c6110f91 0x1be417e41838df2 0x1f2636d87fe85fb) (w 0x19923ffc6e31a7d 0x19c434c4a41876e 0x784523c0791286 0x63e2d485b1031e))) (q (q (w 0x29262d5809d0b51 0x293624b85430b51 0x49252ac4ad099d 0x107414a4a5983be) (w 0x187411d899904da 0x297606d892a94b7 0x148e29185250d8d 0xe3a28ec51d0a3d)) (q (w 0x46c06d8087135e 0xcaa28fc037022e 0xbca292c42507d6 0x17ca4d7c6ad06fa) (w 0x27ea1bec6ad06fa 0x264c2244a6383c2 0x91a537c93704da 0x16c2542c009001a)))) (q (q (q (w 0x7dc13b4a8b892e 0x2a5c1278a3c84ef 0x9da51eca4f1256 0x1a52546c38f07d2) (w 0x14f423240938126 0x1e9a549c5431523 0x1b9c4f14a958f3a 0x2a6649686c693c7)) (q (w 0x179411880b5001d 0x2a7628b851b0d96 0x2a963648c1b1a0d 0x1ca40f081cd148d) (w 0x2aa62908580948f 0x1b34557c8071381 0x1e433686929567 0x2a140fc802a956f))) (q (q (w 0x193438286411176 0x16fc3348c1b128a 0x1c1c0a1848083f3 0x1eec0f088f88903) (w 0x251c34c47058796 0x22ee24d89fa8f77 0x295c10883171691 0x95c01e8611087a)) (q (w 0x10f624d85ae8423 0x7360e681e100f1 0x241a4a2c32d0d2d 0x241e17882e90122) (w 0x222a52bc57709c9 0x1dd2542c1310266 0x4aa3bac9fb03c2 0x39c2704abb883e))))) (q (q (q (q (w 0x263e1de898e957b 0x22aa562c07b0ffd 0x15cc4f14987930e 0x2b26533800e958f) (w 0x1a42565c49b0d31 0x1e223bc5df08ee 0x18345bc4acd83ae 0x2be400c8734959f)) (q (w 0x271c39182f503da 0xe6420984151282 0xdb20f6c3ad0696 0x1e256bc01d0036) (w 0x2b6e0798d771672 0x222a56ec6cb18ed 0x3445058ae18416 0x12fc26284a3094a))) (q (q (w 0x187c136888c95e3 0x14bc29b87ac95e7 0x6405f84bf0e7a 0x175458286ab0b72) (w 0x184c21685cf17ea 0x191c3228ae095ef 0xbfc49c82b695c3 0x26ac2f78933030a)) (q (w 0x16d42168ab113d6 0x1ca45a34ab1888a 0x2422084d295ff 0x33447f4b098d9a) (w 0x32ac50e83849627 0x93c39843858692 0x2d3c635838101ba 0x85406488fe943b)))) (q (q (q (w 0x2c6e24b843e842b 0x1dd246ec72911b9 0x15745f047758e52 0x2c7e6508458963b) (w 0x164a044c0890b1d 0x2c7a03ec07d00fe 0x110c2fe86050102 0xa0c2c7824d0cba)) (q (w 0xbfc35384dd0bda 0x21e4074892f0702 0x246437b87130dea 0x98203fc55d0db2) (w 0x116423e803f0006 0x2e343a0877908de 0x163c03f874900e2 0x17b42fe82830c0a))) (q (q (w 0x137412682ff0886 0x1bdc37a865d0702 0x24bc07480e70d4e 0x1b6443c89190e26) (w 0x242a001cb810aba 0x2554422407f88d6 0x11ae29d85908507 0x11be2ae8b1d1109)) (q (w 0x164223ec5bf0bc1 0x9ac14a40898112 0x137a26ec3330c3e 0x1eb2073c4a901ce) (w 0x66c2c14591999e 0x1d2622f84970b5a 0xfe41fd81cf1429 0xc6439d4885923e)))))) (q (q (q (q (q (w 0x1cd420989198642 0x25045b5892f8412 0x72c03c49558772 0x11b42294b1d83ba) (w 0x1ba452b4b1f88e2 0x289a52bc4f1095a 0xe240904a2797d6 0xd0c4fd80470526)) (q (w 0x11c5f64389984a 0x2cce36a8ae4964b 0x4823a4c4850e91 0x2ce61f48b0f1826) (w 0x4821b5c34b06d5 0x274259dc3e9161e 0x2a5c27b49d187d2 0x77c27b812a9683))) (q (q (w 0x42c1af8ce8968b 0x2d141f68877144e 0x10f44fd4b499676 0x216a5a5c1df0e52) (w 0x27d44324b499692 0x2d461f6887693eb 0x126a3efc0270fbd 0x3c4fd87df09f2)) (q (w 0x23cc5a484b90712 0x160a3efcc2507d6 0x5ac36785ad0a3a 0xe2c4f7874900d6) (w 0x2ce4394877513f6 0x7ec1f684f91176 0x2c113822b0452 0x23cc5a484b90712)))) (q (q (q (w 0x2ce20b5cc2507d6 0x5ae0b587df01e6 0x7ee4fd849b0b61 0x2d2c39485830a2a) (w 0x5ac1f581df07da 0x804628886e8717 0xd7c1a2451d8456 0x20a44fa8802868b)) (q (w 0x14745a44345868a 0xd1228ec389144e 0x8041f6800f0472 0x27440798a270712) (w 0x74428e8b490716 0x3a1a2c16b0256 0x3cc1c48345047a 0x5ae28e816b13a2))) (q (q (w 0x304c0b580fb1675 0xfd460d82be82d7 0x251c19c8c330d66 0x8ac3d181610606) (w 0x1afc05a430384ca 0x11461143458326 0xe2e3668c4c8713 0xbcc4d585bd0449)) (q (w 0x12d41348ada87db 0x5444e3451d92be 0xe9a0a8ccd71a32 0x1b4c62f871105fa) (w 0x3a1d3c34b0df2 0x18451145bd9972 0x282030c46108fe 0x35dc3fd447f8936))))) (q (q (q (q (w 0x15fc18d81208d9f 0x1e402383f70d9e 0xc6e07d83f507e6 0xb4416890900d9) (w 0x26c418d814f0776 0xfd403c826d008e 0x42c1fb83f3071e 0x3a016c6f101f6)) (q (w 0x1ff418dc51d1002 0x240401688251222 0x21da016c6f101f6 0x290c036851d9a06) (w 0xeac085802d1332 0x1b3e6588820805b 0x1b3c420831b1221 0x24040168391075e))) (q (q (w 0xb61d586f101f6 0xb418dc16b10a1 0x2aa41fb814a805b 0x2d461f81930a42) (w 0x13d407d84b515b6 0x77409443af9b0e 0x112c5154129808e 0x219401684148d9f)) (q (w 0x674090402d8636 0x219407d8045005a 0x3ec3788901001e 0x9a41d7402d90ca) (w 0xb6432802d1326 0x3ec016844b0f1d 0x1aa41ce402d90ca 0xc6e17a8269872e)))) (q (q (q (w 0x4be099812f11b1 0x2ef2099c79b001d 0x7740df43978f72 0xebe0d0885a873b) (w 0x1b21ffc3ff10ed 0x330c3a4c6cd0d96 0x180a3efc10b07fe 0x1f9458447fb8892)) (q (w 0x6460c885268ffb 0x149e2e4863f0d8d 0x199231fc4f111a1 0x146029805106a2) (w 0x1c42029c4f714b1 0x80454346658dee 0x2e84399831a9003 0x1bf420a8413036e))) (q (q (w 0x2e40648b7b03da 0x6de569834b06ce 0x17a2086c10d07d9 0xd345e0431b99c2) (w 0x33921f6c72302ca 0x1afc2578b3d1422 0xbfc12f48038c42 0x104a2f9c5ef0be6)) (q (w 0x13c4265482d85f2 0x20b641686668997 0x2106238846d08b1 0x2bb2468c3ab06c9) (w 0xd5465449018c32 0x4c00c828a9223 0x76c1a380a09363 0x16fc30d85e493a3))))))))) (q (q (q (q (q (q (q (q (w 0x1f94669837893eb 0x36c30047e589a6 0x1b2511c1211423 0x7ac4a0406d802e) (w 0x6c052873501ae 0x1d8443184bf0982 0x30f459a873b0eb2 0x240a640d7802e)) (q (w 0x28e42b081868eb3 0x18b459f4a2781c2 0x12b427884ce8c5b 0x12b4376881e94b3) (w 0x1b244f484d2950f 0x12c4256810893d3 0x289e0d38a269553 0xe5469c817b026d))) (q (q (w 0x222c3d680b10ed6 0x4de20088668163 0x322a0bdc4ad09f9 0xecc4524395819a) (w 0x3be37c80ee8ed7 0x2e6a433c21d0ba9 0x9ac14948a58de2 0x134c0bd84cc95a7)) (q (w 0x208c001882882f7 0x143c10d873295b7 0x1c4455c83650156 0x15fc495839b050e) (w 0x2ae37c83b30692 0x1fea287c0030fe5 0x171e2e38271125a 0x49e0928c49024d)))) (q (q (q (w 0x2b3204fc09f0939 0x14bc25f47f3838e 0x13c424847fb8946 0x184c2168af08923) (w 0x1ee2566c6470c8a 0x199c15b87d90ab6 0x2a242f782ff14f2 0x14ac25f455b8b6a)) (q (w 0xb4c16c84129513 0x16d430985d30b9e 0x1eb44bf841695db 0x106c0de8056882f) (w 0x2b4270405790f6 0x15c0b284a90c5a 0x18bc49f82dd0416 0x10c421584170c8a))) (q (q (w 0x17bc17f89db15da 0x184c4d585b5088a 0x61466540578daa 0x12a403882dd89c2) (w 0xbfc2f981650ef2 0x2bc636a84450bde 0x1cc45a784a90c59 0x2bc443d85890e96)) (q (w 0x11142f782ff13b6 0x25fc2354b098daa 0x1ce43d685570f82 0x2c240f5893f0c8a) (w 0x10ac21680570642 0xbfc4ed8aed0862 0x26ac2da84450bde 0x24fa02bc6d50c26))))) (q (q (q (q (w 0x199a235c2d505a2 0x155e3dc87d90dba 0x59443d88190e95 0x5964b784a90e62) (w 0xbfc3a581bd0831 0x18b41aa8af08dbb 0x1cc429d84a9187a 0x5942af86dd0f6e)) (q (w 0x82c218805708d6 0xbfc2ab8645127e 0x11142f789db1356 0x16d4576842d0856) (w 0x155c59b86d50c26 0xbfc4ed8aed0856 0x26ac2da84450bde 0x236202bc6d50c26))) (q (q (w 0xc84333853b15fa 0x1ce420b87d90f82 0x20404641658f72 0x1f419081bd0926) (w 0x1f145b5856f0e96 0x31ac057862c80fb 0x163c22685f3169e 0x1cec3e687770ade)) (q (w 0x1cc432f87530103 0x1edc29d8b6b187a 0x10c449f820b00fa 0x10ac0b2865f00ae) (w 0x184c2da8aed085a 0x10b40b286450daa 0x20203ecaed0856 0x30f420c81a912fe)))) (q (q (q (w 0x197c3db87310a76 0x6a40de874a8103 0x2041aac41902cb 0x16d4322893f0416) (w 0x10ac03e846b0862 0x10b402b86d50c26 0x1ee41aa408195da 0x10ac03e846b0102)) (q (w 0x140c2c9407d95da 0x106423584148103 0x6f43ab82b686ab 0x1f422d83550352) (w 0x199446c407d8daa 0x156c2c981a9056e 0x29442f6803b08a2 0x84c59b831d0512))) (q (q (w 0x10ac30986d500fa 0x15645c1407d95da 0x1434283858e86ab 0x7c45a7825e882f) (w 0x142c282858e83e3 0x6a44bf8cf888a3 0x1bd429d85950b1e 0x105e3db84170f72)) (q (w 0x24fc16582c50825 0x1ee4162c6450c66 0x10c40f886b108a2 0x105c22787690be2) (w 0x15c03e85ef089a 0x16d4576842d0856 0xb120f8c6d50c26 0x2042ca42c58b6a)))))) (q (q (q (q (q (w 0x2040d48c568103 0x1ddc3bd82c50f5a 0x10ac216841703e2 0x1f42f7844d00ae) (w 0x1b543098aed0b6a 0x106c5b58bfc80fb 0x11ac20c408182ca 0x1f603e81650102)) (q (w 0xe040568b4f1039 0xb441c825d06fe 0x1bc21888150fee 0x1f418c84190376) (w 0x15e36a8aed00ae 0x15c10982550511 0x15e309807d0632 0x1f60168be9101d))) (q (q (w 0x1ee202bc9cf00ad 0x230a040c6450c8e 0x68455841f189e2 0x159433242c58972) (w 0x34bc32280810cce 0x1b5430985ef127e 0x1ec418c84450b6a 0x10ac24a87af0f6a)) (q (w 0x129c4b742cb80ae 0x1d0c3a2808116a6 0x236220bc6450856 0x25bc27184a701c6) (w 0x1594040444d888a 0x289441682b70fb2 0x191420b803f089a 0x17bc49f846b08ae)))) (q (q (q (w 0x11142da86d50c26 0x10c42158319063a 0x1382165c8e10596 0x1d1439a803f01be) (w 0xfc5a9896e807f 0x10ac22286d516b2 0x1cd4074873a807f 0x1b5466584e30952)) (q (w 0x13641c140df888a 0x26bc27044178d5e 0xfc06f84170c5a 0x2bc422286d50bde) (w 0xfe30985b51356 0x12540c28c6b0f61 0xfc22b8d2f01be 0x26ac222842b15e2))) (q (q (w 0x173c2da86130daa 0xb2c10f820b05a6 0x16d4309831d0632 0xb74697403f80ae) (w 0x114c08e864716b2 0x1b5430985ef0b9e 0x82c02b84450b6a 0x1b542da85ef05fe)) (q (w 0x24cc4d584450c26 0x37e47084450c26 0x37e06f821f11c1 0x129c358850d12dd) (w 0xb4e54a84368597 0x1f5a16ec3cb1089 0x2b0c4224417818a 0x11ae256849088b7))))) (q (q (q (q (w 0x20821e5c3cb1041 0x9b414c433d867a 0xbd4153429994de 0x12461a8893085eb) (w 0x5f60bf817d10f1 0x9ea0bfc2b908c9 0x1d404c84d9921a 0x1a6423d849d19da)) (q (w 0x8de11b882089c7 0xdb2282c6e3176d 0x22b441045078026 0x143600b87f48a17) (w 0x17f2117c22f1041 0x19a4376853b8892 0x15d44a14557911a 0x1ca4523869b0b5a))) (q (q (w 0x5fe29f817e8ab3 0x5c428455b900a 0x28e466481868abf 0x2aca0c3c561166a) (w 0x279a2b0c4f5095a 0x1b544d345658c42 0x23f417d82688b1f 0x17b625684488b27)) (q (w 0x5460a883ad074d 0x278a1d3c6cd12b9 0x2082264c4c90aee 0x194c23b45ef9426) (w 0x1ac2319c61b08ef 0x24443aa465386a2 0x183c43e46659362 0x1c6038878c8dbb)))) (q (q (q (w 0x1b8e31883751055 0x2082374c6e910ed 0x1d4e0ef874595fe 0x22215bc31f056d) (w 0x1d843a787c70ade 0x2aac26088630ec6 0xb9c41040899336 0x15be17f88fc85cf)) (q (w 0x23a2156c2ad1041 0x2c20e4c0770392 0x1bd42618ae3003a 0x16aa00ec0cd0d4e) (w 0x8ec5ae40b189ea 0x1d8e0f28ab28e9f 0x24ea3bdcac511f1 0x274a25bc4b70886))) (q (q (w 0x844659478d8176 0x1eb601b8b0a8423 0x20821eac3d51041 0xcec41043d387a6) (w 0x8ce11988208677 0x208219cc3391041 0x8b4410423f847e 0x89e1138820845b)) (q (w 0x208211ac2351041 0x195c41042e385c6 0x193e32788208caf 0xf721efc2c307bd) (w 0xbc441043dd8586 0xba6174882085e3 0x2082032c0651041 0x228c41042eb85d6))))))) (q (q (q (q (q (q (w 0xafe16182be8f5f 0x1a215dc2c30575 0xb0c12340698586 0x9261618248848f) (w 0x208219ac3351041 0x18c41042b18562 0x1946328882080c7 0x2082159c2b31041)) (q (w 0xb0c03542b5856a 0xcfe19f882080d7 0x2082155c2ab1041 0x174410405b80b6) (w 0x1ed6472882080bb 0x20823dbc9091041 0x276441047b99392 0xcb619688208f83))) (q (q (w 0x20823e6ca2d1041 0x26a4410432b8656 0x1f665a388208faf 0x20823facc611041) (w 0x2e64410481d9772 0x5261618148905b 0x208215ec2c30579 0x262c410486398fe)) (q (w 0x21ee64c882090f3 0x20823e1c7c31041 0x328c410487d98f6 0xe7e1cf88209147) (w 0x33d232cc6591041 0x57c41048ad8586 0x239650a882082bf 0x2082484c2c31215)))) (q (q (q (w 0x1cfc41042438486 0x195632a88208e7f 0x2082276c4ed1041 0xca4410490b965e) (w 0x240e48188208653 0x20821aec2c306b9 0x1bbc41043c5878a 0x225616188948ddf)) (q (w 0x20821e8c2c307a1 0x1d1c41048939126 0x23ee47d88208e8f 0x208244fc89f1041) (w 0x178c41048b99172 0x149629288208bc7 0x2082486ca371041 0x241c410491192e2))) (q (q (w 0x15ae2b58820920f 0x2082499cb191041 0x221441047058e0a 0x24ee4a28820910b) (w 0x308203fc2c300fd 0x18441042c38586 0xb7616e882080c3 0x20821c4c3891041)) (q (w 0x15944104945993e 0x208651488208acb 0xaa44ac89506ed 0x21ec2f04971845a) (w 0x262e240856a90f7 0x32fa286c50d1099 0x2ed4432484d847e 0xde24d3c8390fee))))) (q (q (q (q (w 0x32fa426c903109a 0x134a116c23f045a 0x10d40654903909a 0x143628688568197) (w 0x20c441980170fdd 0x129405f84c09063 0x26a63108c1a90af 0xace2e482b30c81)) (q (w 0x10545ed808717a1 0x15fc30385b50826 0x2a6054874c8b93 0x9de462827705d5) (w 0xb0600582c105d5 0x1fda14dc4d90535 0x12642a542418482 0x13660cb81248933))) (q (q (w 0x1d36004804b0255 0xe0a337c7a90cdd 0xf2433740e981d2 0x83c1df8ba28cdf) (w 0x23e40f087aa8f53 0x23164d388148f57 0x20fa4d3c3491071 0x1acc0e688c30896)) (q (w 0x14f42b88a550b56 0x7ca461c72909e2 0x9ac46641f3892e 0x19a446e48cd8ce2) (w 0x28605089fa9363 0x132c2d884271489 0xbdc03849c989e2 0x274e24989010c56)))) (q (q (q (w 0xa8433182550601 0xd341b24301862e 0xe4c65e49d9840a 0xe621c9cab5049e) (w 0x164c17d81350dfa 0x15fc1c0826100de 0x125c49d406f8696 0x986022812a826b)) (q (w 0x187c13688a913e5 0x159e36685668b27 0x5440f6c6f903d9 0x1bf6670888282a3) (w 0x4c1a781130ea9 0x36344e6884f051e 0xee418e89d9041e 0x223c12b86648227))) (q (q (w 0x1d5611989c08ccb 0xba22c6c58d08b1 0xf2c15888f90676 0x1eae39487aa909f) (w 0x220e42282171345 0x1fdc4328d331089 0x7660ec880493c7 0x279e02580731551)) (q (w 0x90a4f9c0d31555 0x1e8a509c0631ab6 0x252a137c26f0556 0x2c740958125008e) (w 0x1e8e2a288048557 0x17b649b85ed11ad 0x23e446bc0471445 0x285650783d89297)))))) (q (q (q (q (q (w 0x2012511ccbf099d 0x5ac41c41d383a6 0x28b656388769453 0x49a51bcacd15ed) (w 0x11145724a3981e6 0x242e485898a948b 0xca24c5c00310c9 0x15fc5814235846a)) (q (w 0x294615689448653 0x27dc41c4a5587a6 0x112c2774a95843a 0x5fe0a7817e9553) (w 0x20e24c5c98b1071 0x1c6c6ba4ac58006 0x12e40d0887713ee 0x2b362168bd4958f))) (q (q (w 0xe645fc82a1025d 0xa860638512825f 0xe662db86450ba1 0x2542289c1df0849) (w 0x13d435c86b30af2 0x154e126855292a3 0x2b9658e84f511d1 0x1122570c21f15c1)) (q (w 0x7c39a4aed8dda 0x231a578c35906ae 0x19c434948c78aea 0x2c62b880b095fb) (w 0x296257fc24110a1 0x2c260628b038f46 0x9cc2fd4b0b86ce 0x11ae36c846a9633)))) (q (q (q (w 0x1ed419a896b05cd 0x2cbe1e487aa8f6b 0x8b64b8822d09a1 0x25c61f089631089) (w 0x13f259ac3090c81 0x1aec4634b3981fe 0x148c05a46bb9246 0x24b443a80fd118f)) (q (w 0x16ac27884490d76 0x156424d80790aea 0x73467284af0a7a 0x11f42df86710cd2) (w 0x11f639486c911ea 0x156607f84ad118d 0x20122bac6511265 0x1b3444a465194fa))) (q (q (w 0x1ca453184ba8d77 0x23d62918a2e918f 0x27ec20e849b0d35 0x29f63228c40945f) (w 0x17f6338830f0bf9 0x133a59dc1771009 0x2cf625784f70a7a 0x2cfe366884d099d)) (q (w 0x1a425a3c6cd1099 0xd64553409f813e 0x1cec46c8735054a 0xf5419a82e686b3) (w 0x92e125882c85cf 0x2852553cb110e1d 0xeac1a48365041e 0xd0c3948512942b))))) (q (q (q (q (w 0x15de2bb88769693 0x11b6234846d0ba9 0xe0434f82e5169d 0x6060c088e685cb) (w 0x239e19c861f0711 0xe361b6838d06c9 0x132643f84c90891 0x246243fc3d31009)) (q (w 0x205c1754b4b820a 0x50c24c804096a7 0x356c0b68079065a 0x3492020c8d300c6) (w 0x27c42c944998da6 0x15fc1bd802d127a 0x172403745938fee 0x1e243bc85931072))) (q (q (w 0x83402180070ece 0x1e40a83ad002e 0xe0441c876d0265 0x89431081e903d6) (w 0x1e19c800710de 0x1fdc0c58955102a 0xd2c5f28805002e 0x1c5463a8b6b1282)) (q (w 0x68443b857f138e 0x21da037c85b075a 0x24bc4fb413387ee 0x147441c8325044b) (w 0xee40b481a118ea 0x5da1d6c06f10b6 0x3c46980630082 0xf4c43b888507f2)))) (q (q (q (w 0x284c00740419146 0x1b42ae88651076 0xeb41e988a30082 0x5c3fb8be5100a) (w 0x20ac037884510b6 0x2dac63a818a80df 0x5de4228c8f1282 0x23920c5c3d31425)) (q (w 0x2b141f983f511a6 0x62c007883b10ca 0x2014451804100da 0x216c00b87f717ca) (w 0x205400388768083 0x12645b58c750e2a 0x5dc1a58941138e 0x20140208845191e))) (q (q (w 0x1bc415857f17ca 0x1e42d80170fee 0x1be1dc8b6b0449 0x1c6a08fc11f1029) (w 0x21dc4aa884500de 0xee40b481a118ea 0x1e42d882b000e 0x5a463a810506c9)) (q (w 0x1b24230816680df 0x33c05e888a820b 0x7bc528807882cf 0x18c0ba87470312) (w 0x228c120890b001e 0x5de0f7894482d3 0x1d1c03181750312 0xeac120890b001e)))))))) (q (q (q (q (q (q (q (w 0xee42068d1d1146 0x5d41d283bb100a 0x904485800f00c6 0x103468e88a30756) (w 0x6261dc83bb100a 0x242c007806302ed 0xad440283ab1146 0x12e41dd818919b6)) (q (w 0xee42068d1d0482 0x5b448f8cc082ef 0x1dc039813d07ea 0x242c007806302ee) (w 0x347445183ab0482 0xeec40283b9081a 0x3c031894480ef 0xad439f815f027a))) (q (q (w 0x228c1d5846108c6 0x34741dd88050772 0x295403c415f881a 0x1954232813d00ca) (w 0x5fa032c4810f82 0xeac0328c290082 0x34741dd88050772 0x1060af8077081a)) (q (w 0x283440a40659142 0x1fcc1f982351072 0x242c00780630e8e 0x10442283d31146) (w 0x216c43780650a8a 0x7b45bd8805002e 0x8340db407790ee 0x1fca0afc0411282)))) (q (q (q (w 0x15ac007874707f2 0x21141e988a30dde 0x5c42d854502be 0x19403b8b7b100a) (w 0x15e4274407790de 0x2462080c6f10202 0x1f9c2098415034a 0x185c0648041116a)) (q (w 0x21da03bc07710de 0x1040aa415f8ae6 0x1d1c485800e82ab 0x20120bbc8a307a6) (w 0x8044f4417f96f6 0x115442284271282 0x2194462844507ee 0x5fc2a28ce114ae))) (q (q (w 0x42c13e803d0c32 0x5c42d80770896 0x5dc0eb81688313 0x216c2a2810b07a6) (w 0x3240864169802e 0x21dc43286fd0312 0x271c0f68b0b0402 0x5a4422834b1282)) (q (w 0x5c42d86c90b96 0x10403b872302fe 0xfb2086c0411142 0x138417f86af135a) (w 0x18340208a451712 0x5a6086857f02aa 0x38c1b68b4b0821 0x1c8c0b48111021e))))) (q (q (q (q (w 0x38e08681550082 0x4462a286c914b1 0x111422a803d01c5 0x5fc306811110ca) (w 0x5c42d807700ca 0x17b44f0883881c7 0x44a0aac01710b6 0x21940aa88150c32)) (q (w 0x38c26488770222 0x194086817f029e 0x38e00b885b00ee 0x38c5ff82671089) (w 0x43403b84270872 0x44a071c01710b6 0x200c2ef88150c0a 0x134c36284af18e6))) (q (q (w 0x1dc3648267108a 0x1942a2810d029e 0x38c0bf801710b6 0x1de3f9880480cb) (w 0xb449b84d70891 0x43627b84cc81c7 0x1a5c34889470c45 0x1b6036885a8223)) (q (w 0x1592089c92d15e5 0x17042ba415599c2 0x5de0b5832e82d3 0x27da0bfccbf18c5) (w 0xce41e241898082 0x26e04d89068317 0xc0a073c6e501cd 0x8bc13741a18c42)))) (q (q (q (w 0x6de3658b9a834b 0x1d6a0f6c23305cd 0x1a8c1be41ef8962 0x99e2518a88844b) (w 0x18ca137c22f10f5 0x185440a42e78b7e 0xcbe36689028607 0x3a21bec22f109d)) (q (w 0x1bec53e40e98dca 0xee61a88380875b 0xec21ddc6df1991 0x5ac54643b182d6) (w 0x7e630d81f8878b 0xd121e9c6e1159d 0xc8401f40fd81fa 0xa660718298807f))) (q (q (w 0x28ba15bc2f9056d 0x2451c43218842 0xb2e37082ca868b 0x2ac21f9c6d30e19) (w 0x1b343f243f58dc2 0x1461db805087ef 0x1e0a162c6e10589 0x1fc37e44818c32)) (q (w 0x61e36f818680ff 0x4ba1abc3570725 0x1bac43b412f876e 0x132637f88768727) (w 0x21da270c70110ed 0x1c6443b45458dce 0x15ae39288768acb 0x21da2b9c71f10ed)))))) (q (q (q (q (q (w 0x232443b45758e3a 0x172633588768b27 0x21da2f6c67310ed 0x19e443b43e787ce) (w 0x15f62be88768c2f 0x21da1fec3fd10ed 0xfc443b43ef87de 0xfee1fd887687e3)) (q (w 0x21da1fcc3f910ed 0x19d443b46338cee 0x19ae39388768cab 0x21da2bdc57b10ed) (w 0x1c242c146738e42 0x100e38484028b07 0x160233ac7090cf5 0x1c2420545818e12))) (q (q (w 0x161638485848817 0x201209fc13f1009 0x4f440241418282 0x50e0a18804827b) (w 0x20122a4c5491009 0xf5c402405f80be 0xf361e6880487af 0x20120e8c1d11009)) (q (w 0x75440241cf839e 0x18e031880483ab 0x201202ec05d1009 0x14fc40241c5838a) (w 0x75e0eb88048a7f 0x20120e3c1c71009 0x5d4402417182e2 0x5be0b7880482eb)))) (q (q (q (w 0x20120b9c1731009 0x53c0a5416d82da 0x19e0a780668297 0x1532035c14f00d5) (w 0x53c1ef454d829e 0x78e0a781e287bf 0x23da0a7c14f07b9 0x19cc52485ab0bda)) (q (w 0x1e21eec6b50d66 0x16d41e946778bda 0x1e233cc65d0b26 0x15dc224467b87fa) (w 0x171432a86730c06 0x13ac0cc85808d47 0xcc00d8a7489d7 0x1332019c2d311b2))) (q (q (w 0x320447742d38f46 0x1b7e29e88ee8d5f 0x9d2370c44508a9 0x133a13ac3f90266) (w 0x2cea372c4f70f46 0x1740b946e780ba 0x13c42bb892082e7 0x164c4ef46eb895a)) (q (w 0xbfc49c87a48ddf 0xbc4605814c8df7 0x74421246ff82da 0x23e40ea81708e03) (w 0xd0c38047098286 0x15421584748e1b 0x1daa02ac6470a6a 0xccc57e4715819a))))) (q (q (q (q (w 0x11940a38a308667 0x6460cc8190828f 0x666216821312f9 0x1c6627084c908c9) (w 0xdda38dc3f11285 0x219238ec30f19fa 0x20e438fc84512ea 0x1acc38e47218fee)) (q (w 0x23e41a38aca8e3b 0x17d639485f50bee 0x231a2fbccbb06e1 0x19d434c472587ae) (w 0x27ec1f4841d0936 0x10942fb89428e4f 0x3a2fbc1df07ae 0x28b456e81b70bd6))) (q (q (w 0xe4c28c851707a2 0x1b2c2df8a98836f 0x1c9c2ec83768e7f 0x1cfc3658729132e) (w 0x118c28c83d1036e 0x120c3a985f70aa2 0x1d1e41585d98e52 0x267c2258271001d)) (q (w 0x16bc2c1898912be 0xf8424d885d0296 0x1ca45a889fb07d6 0x14f43d184f703be) (w 0x160c2d747478e8e 0x17dc2a884f7095a 0x27ec1f5849b1056 0x120c3a3851716a2)))) (q (q (q (w 0x160a3a3c72903be 0x126c2d785151b0e 0x77c5a889fb07d6 0xe4c339475b8e52) (w 0x187c13682948ecf 0x1d9e37987668edb 0x19cc2cb819b0f75 0x4223c1c61f0a8a)) (q (w 0x114095812109ea 0x1d8c2a847898012 0xfbc03c47bb87ae 0x13dc2a843ef87e2) (w 0x1eee5a483d70f76 0x1f060ec83d70849 0x1f9611d8caf0465 0xa6c3f9c04707dd))) (q (q (w 0x1d12401c3130cea 0x1a7c41b4805839a 0x164c30685f10b6a 0xf3c41a865d0806) (w 0x120c3f2837115ca 0x9343a98ce10c6a 0x100e0368850879f 0x9e423285930a7a)) (q (w 0x338431a8483079e 0x1b7441c42798ea6 0xfd440743cf902a 0x182441b43f59022) (w 0x164c40983f50dba 0x13dc27a885b0806 0x145423243f58cba 0x120c32183f50b5e))))))) (q (q (q (q (q (q (w 0x338434086350cfe 0x1f9414a43f58ea6 0x2c7413c83f50be3 0x1a0c31a867d0906) (w 0x19c42f883ce84f3 0x197424182790622 0x9e634186350cfa 0xfd632e83cf0ce1)) (q (w 0x1b43f5880b0b25 0x1434428865d002e 0x119429e885b1062 0x18d424183f5100a) (w 0x2bfa1fac27919c2 0xc4440284650a7a 0x120c13c83f50be2 0x9e634186350cfa))) (q (q (w 0x216c03685390b25 0xc464288ce10c86 0x1b3452182e306ed 0xf5446342e38622) (w 0x35fa13cc27905c6 0xc4631a82e38fca 0xdec32e83cf0b25 0x14361de83ae87eb)) (q (w 0x12e41fa867d90a2 0x19f625c867c87eb 0xfd433e81b71071 0x32bc188867f0aa2) (w 0x12e4241863504f2 0x102a0dbc6350ab6 0x1d1c1e785931986 0xd6c0db8b2f0626)))) (q (q (q (w 0x32bc18886cb0cba 0x6de241863504f2 0x120c0db8a9110b5 0x120c54841b78c6a) (w 0xdda1fac6350623 0x19f6365800f0462 0x164c13d8ca7079d 0x32bc32e8b510bda)) (q (w 0x9ee31a848304f2 0x1c82340c3130ce9 0x16fc39f889b0dda 0x32ba340c6cb0d02) (w 0x18d413c86839afe 0x18d4340469f8906 0x1a7c2eb889b0aea 0x146413c8caf0d96))) (q (q (w 0x18d40db84650a2e 0x9ea2bacb2f0906 0x32bc2ba867d0016 0x2e31a848304f2) (w 0x109c3fb80c70989 0x1b2c294867513ea 0x15d433e824510b6 0x6dc1fa84650a7e)) (q (w 0x18d42418279195e 0x1fda005c3130016 0x2c57f42798abe 0x3382005c1b707ea) (w 0x6de03683af077a 0x1a2c34481cd0141 0x112446a894904e6 0x3c0118027168a))))) (q (q (q (q (w 0xe9c25885c706ee 0x1b34005892d1532 0x28618886370c72 0x187c1878cfd1381) (w 0x28418889491156 0xfd64ae844884f7 0xc4431b86390d9a 0x28438e427b84f6)) (q (w 0x9ec376800b0a76 0x2884626800e8a77 0x1cb44d6455f8d9a 0x1fdc43788650426) (w 0x15d641c88150c86 0x18142ba84f71565 0x1afc376855f0a76 0xc44327864d04f6))) (q (q (w 0x187c35d40a18142 0xc44050864f0c9a 0x193c326889484f7 0x28618880a10d9a) (w 0xd0c438859f0d31 0x1ca4005827b0142 0x1f643f286828143 0x1a642a885a308c6)) (q (w 0x2c24183430f82 0x41a13dc0a10e52 0x1b1c54e874d0dda 0x17741228231001e) (w 0x145c36585bf1afe 0x15441e889fb0a32 0x126c2cf87c10fb2 0x284241868d0b46)))) (q (q (q (w 0x13ea083c27b0e52 0x146444d85af0dda 0x1b2c2a8867d0a2a 0x1934241855b0b7e) (w 0x14ec0a3800e8a77 0x291c05082450462 0x1ca408386991286 0xddc241800b0c9a)) (q (w 0x253c437453b8d96 0xcf429d855f902a 0x2c32181070d32 0x9ec39480a110b6) (w 0x21bc0638c8a820f 0x190c29f827b8fee 0x186c2418caf0ea6 0x1194050885b020e))) (q (q (w 0x157c327453b8906 0x41c30d861f0a76 0x28632180a110b6 0x41e05086430a71) (w 0x2a8229cc60d0141 0x6ac08b8c7917b6 0x205401e821115d2 0x31c4cd84c10d56)) (q (w 0x1fdc639853f1922 0x360436586db0a52 0x2840838ce10a72 0x84654f893e820f) (w 0x1b343218c7310de 0x284083885b0a7a 0x118c17183d0820f 0x1eec3268a9085c7)))))) (q (q (q (q (w 0xd0c3e082e30aa2 0xb8e3a987290906 0x190c639889910dd 0xb8c40a87530142) (w 0x32b441c44c1820e 0x14f42ec8539908a 0xb8c40a84c10a2e 0x28439481070cde)) (q (w 0x14fc4e5885a8143 0x7c2083c5290a7a 0x2af2171c5770dd2 0x1ddc39a825f0952) (w 0xbfc333821f0fb6 0x11141e9893f03d6 0x1b5417188651356 0x20543c1844b0b6a))) (q (q (w 0x18e431a86f30c86 0x21bc2418caf0c4a 0x19ca10fc53d0f86 0x275212fc5770dd2) (w 0xa2c44b85d5089e 0x1a8c339824d0aaa 0x219436b88990a8a 0x18e431a821304be)) (q (w 0x186423287c310de 0x120c321853d043e 0x10b45a1421f8de6 0x113e437885b0c26) (w 0x87e3218529043e 0x20ac29f83bf020d 0x87c670800b18e6 0x31cc29e885a8017)))) (q (q (w 0x18b41cb4107843e 0x27ac1e98185135e 0x2fc4b784290b76 0x12844c684450036) (w 0x1b5441c88651336 0x14fc516876704be 0x14a428085150a32 0x1194083800b0de6)) (w 0x2e10f864d0906 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,609132695986992818824632541237),(1,69825498636343),(3,116560312934465),(5,130306959982688),(10,4685909876874986889241),(11,5704785945),(14,172883881101899265094417179093201991204889),(15,454888303322406917),(16,27204004159657835187290116),(21,108312969625746),(22,100616656592982),(24,3579051173862111911956),(25,17614299425298072034718256651827396633),(31,3800484190579650338861),(32,4362575925),(33,1787984580960362514),(40,4685738737339830870029),(41,959372833770881120),(42,3726679196038817226781),(43,463926293466456109),(44,486445391383273517),(45,79724056453164),(46,79724055724060),(47,112709673787420),(48,507614962566603453970093580332),(49,77524495597596),(50,4362510361),(51,918813498284212253),(52,918813498284212269),(53,918811848412078109),(54,125358553686081),(55,14647097633482616487981),(56,2361403943108284235792),(59,95668316930076),(62,7859204788742070648872),(63,73752924343924556976070696),(64,1769974583719051309),(65,468396903785332753),(66,3726679198785180303385),(68,2555823798236161842001762878414868),(69,31435650392684366317953041),(73,8781713156155114659981),(77,1062952877159620652),(79,9445804952208547610721),(80,8744752092570996170848),(83,314472435504040250098936225813),(84,14757800630218742456341),(85,38386973706857394091696156),(88,77379370009135226016702560),(89,117658147291287),(91,14646867932857311076356),(97,35738154885173),(101,3837377677625611460613),(107,1967621538213512550371586417590295),(108,118780060956255684734894084),(111,3800484190579851796525),(113,1031424931324436582),(115,51682885427219),(116,47832447205407),(117,463926290245066795),(119,74357498213433237096063031),(120,64382199801014222205427859),(123,972878135564689561),(126,135801968255123),(128,7969961829223414095968),(130,1044961022799683789),(134,990909029164458080),(136,77380034168490223272706151),(137,129204898570342),(142,61030076817476),(143,92363339243565),(145,454896551404675117),(147,972869888757645444),(148,7969754632302258954336),(151,302089408924023413821193560080),(153,12550856830),(154,77380034168477575533035564),(155,74357387496987284068671675),(156,1967616586453097127411857257381917),(157,70126147164364327273922692),(158,102815008776220),(159,102814740275228),(160,120406926319644),(161,120409073868828),(162,8707894651364685938852),(163,1053954473662292115),(164,986391685037711405),(165,981886983952621597),(167,864795044786577437),(168,69823350923317),(170,135805055344684),(172,382841706011459613),(174,18135547645317204219691025),(175,122610244370528),(176,8560320675133026279587),(177,7969952807180618244249),(178,1765464384605634593),(179,32039854976023651869237269),(180,1058471820808724524),(181,106115154387097),(182,846764701211787292),(183,990879889287643164),(184,990895282853199900),(185,66497856775236931906011164),(186,990895282450432028),(187,1044941228704391337),(189,9003002016999425638497),(190,47832447066143),(191,8117540287061851127940),(192,3320801258230648078359),(193,4686004452467564494879),(195,572010485164466207),(196,35737819324452),(197,1153047412648255532),(199,633895425929192633554361434208),(200,9224362949183414722711),(204,3837377677626215571476),(207,247715023881969684),(208,125906363687075),(209,436900846605951005),(210,1031424931727171628),(213,184663529318678545),(216,98960409075741),(217,1703858592503990330643491647037444),(219,1067469668442710045),(223,972870438983245969),(224,29016581061176261829951504),(225,981896881502994476),(226,106113677910044),(227,88521357131804),(228,7969961819876625735833),(229,88521357598816),(230,106114550341728),(231,88520954880028),(232,106113677860892),(233,88520954478620),(234,106113677795356),(235,88520417607708),(236,106113677393948),(238,88520954880096),(239,106113677860960),(240,106113677795424),(241,7084274890716094791709),(242,117112149811369),(243,270246217769000985),(246,7121258457454271889452),(247,972894629648474259),(248,9076798001594171441248),(249,9445777926760680521824),(252,73753145997634154232348774),(253,77379369995612334050246752),(257,463903200232415267),(264,1098977822129315941),(266,247727119315181573),(274,3837386676579804274711),(275,92919806844972),(278,73752444949298459689762860),(279,125905155678252),(281,99517145063468),(282,56826413392393991502209068),(283,125905424130092),(287,99516876365868),(288,14228324417),(289,8449455549359735218220),(291,6641584561993418833965),(292,8412471993069535789101),(293,310368759262770722094120603871983468314668),(303,9445858996502446194784),(304,972870438983245957),(305,118780688402291256329445394),(307,53332421550148),(308,32989308600346),(309,96218610196582),(310,100616656707686),(311,73753035317191155001876524),(312,100616522457190),(313,100617059360870),(314,842265500503523454),(315,584360897698986167643012915244),(316,12886147157),(317,1026904285172637725),(321,1098984424098529338),(323,571990141984677923),(326,3837197511650619736072),(328,576942928943622281823312289932),(332,1099004215442088038),(333,70124412945220525681082471),(336,409874299294556185),(337,257522056869060610790890029060),(340,6044306632224107511002792215199756),(341,7969817694243189366880),(342,102816082649132),(343,454916894383251476),(344,102815814148140),(345,9224444023324233981996),(346,129205167022124),(347,38085258972453684080091166),(348,121509792972828),(349,837765199679471661),(350,619040748924427585253526421549),(351,1053944579064422445),(352,4787228078621724427730910991917100),(353,98960140623917),(354,31435871794170939535007804),(355,8117522257819062239384),(356,73753182904656193365115084),(357,463924643796541490),(361,972894630654509084),(366,106115556130860),(367,32643210941568358499459089),(368,16376045629),(369,968391031161602144),(370,973056538174952677442903711782),(371,9445831974905622143078),(372,8707709976289287110700),(373,8707655929794820931628),(374,2109506786692717746456427784962052),(375,3837377660034230853640),(376,8707709976288884260908),(377,56631426211878),(378,10994736876432382058530),(382,4686004452467564494895),(384,4685936897922592776233),(385,11275149413),(386,819752450236145826),(387,59380406591524),(388,100067035119783),(392,1067481769380061280),(397,1044961020786016300),(400,8707908144020015472736),(402,52230493741087),(403,14610042008051426533401),(404,12215287927),(405,106114751643692),(406,11879563308),(407,8117526766917590097964),(409,9445795942807652130918),(410,106114751733804),(411,1031423832282701960),(412,11879653420),(413,106114751537196),(414,12953460780),(415,11879456812),(418,972878136101511315),(425,14228693133),(426,572022031244861531),(427,160630559199361996874853504309298022604821),(428,1360467971391342600104274465262375585578090500),(430,105565599014957),(431,69825901371479),(433,238715522013962260),(437,265741517489152020),(441,257522056647650137913568862232),(446,8707894633220998979628),(447,3691298838),(450,35892401450574632006053279001638936614),(451,454889953663721497),(452,8560081976654650449964),(453,117110136447109),(454,25389656059906631154204676),(457,16577388670),(458,486444290797903897),(460,481942341511651364),(462,972870438513418336),(463,1099004214502015020),(464,7969957310228610564232),(465,12913288357932669026327),(467,9224389968582357196902),(468,454916894383054884),(470,4058765636908144353325),(471,116556755902524),(472,64684652553790321446756485),(476,64875145912358),(477,69822679621663),(482,74356059173761597918330983),(483,5638811945018398323523224925822997),(485,106115557187628),(486,106115557187612),(487,100066833317991),(488,130307430506541),(489,60480052543575),(490,106115557138476),(491,106115557138460),(492,106115556016156),(493,55529297059885),(494,77380292359852462913339488),(495,851282596234371101),(499,12953542782),(502,148569127168372489870674960388),(503,12953190526),(504,12953313406),(505,69827176546398),(506,9224471039422963966054),(507,71637267518373420261146805),(508,12550791294),(509,12550660222),(510,12282355838),(511,12282224766),(512,1130529414847176891),(513,125358554218623),(514,14295670845),(515,3984965149811873849389),(516,117654522921045),(517,837769597927276671),(523,454892702442692633),(542,9445732883614561083488),(549,1630311),(550,2393586807652533845461565020774416),(551,125358553530460),(552,53332421533776),(557,102258138390553),(558,222658218901580),(565,7933059288241168408631),(566,468429892020183076),(567,38387232132428803246161937),(571,77380255538428507475165389),(573,1153052362061488304),(574,4848080273097439036620231328710752),(575,6493974569610130817120),(576,212947147219710082436496039952),(580,454910295635566617),(584,571990141984759850),(587,14027432032),(588,8523595835),(589,14026940512),(590,114912656490593),(597,14647120165776485146642),(601,9003074083387744747622),(603,8559861263434839941145),(605,1153027620096893088),(606,50583239335941),(611,3800322043399536713764),(612,16846250110),(613,9003002018100078477408),(614,120960776315076),(618,2393470426779775550215495604109316),(620,118757994520729),(621,102266795630643),(622,869290946692677734),(624,16846119038),(625,633897239760490773286025486433),(627,999917878962077846),(629,4990024949650259334720143267717217),(630,125907236102188),(632,119311441764448),(634,119311441272928),(635,119311307055200),(636,119311374647393),(638,119311374155873),(639,119311239938145),(642,40878142403238241188233617921160921126),(643,270245117116358661),(644,3579060193707361017881),(645,1044961022799421484),(646,954832944353353757),(647,7895891080516546781208),(649,9445602263833278357600),(654,12281954362),(655,74355689883027574853107729),(657,1108019663920128155),(658,9445602263833748176940),(659,74357940975869036800016547),(662,572010485097168925),(668,837769594772709417),(670,121510733455456),(671,121510732496924),(672,53327991848977),(673,121510330736736),(674,16576921702),(675,69826370822199),(676,121510330736668),(677,995415378645057633),(678,121510262743069),(679,125906699329669),(681,752176461297033252),(683,129208186880102),(684,609140252142318315476933337235),(685,128657692295196),(687,1026913081265659949),(688,8412683688641576509536),(690,17249034366),(691,959369537115201580),(693,17248559230),(695,61026586763311),(696,122610245099616),(697,16040845438),(699,122609975935072),(700,122609976205408),(701,122606217838688),(702,122610245099646),(703,974901),(704,1004422574275289185),(705,1004422578033639551),(706,141300130111585),(707,1130529415317070011),(708,32040113293503725050495021),(710,3837359667627296038920),(711,60480052568134),(712,262470491963635310554046103580),(713,16040050790),(715,122610379268192),(716,141302211256416),(717,122610378874976),(718,122610110832736),(719,121510599204960),(720,141302076940384),(722,141302076547168),(723,119311038685280),(724,9445732885817342951520),(725,9445732885817342558304),(726,9445732885816805687392),(727,9445732883617782431840),(728,9445723876418527690848),(734,9076622334267246190724),(735,15369789542),(738,15772442726),(739,1071974371340607590),(740,16040943742),(742,43985163067417),(753,8707894634869057962028),(756,1062977070777794724),(757,9076622335366153789543),(758,16040452222),(759,1153052360249057324),(760,586854309341925790151735582886),(761,5963320608758734235036160794886178),(762,9113560869956146217056),(763,77378373713792620867354652),(764,9076870068534930620518),(765,9076870068534930358374),(766,127556637810790),(767,9076843043637825945702),(768,3691421718),(769,9076870065234516426854),(772,59380540940373),(776,463901000940683289),(779,131403384602726),(781,15638241382),(782,128108473950310),(783,15637749862),(785,128108406833255),(787,1783486482649661516),(788,35665341045682191739256836),(789,26391030824985),(792,16442490932),(793,131407411535998),(798,2576158191649097751331782703489045),(799,9076766475296261193824),(804,269902968419188923580549472274),(807,15906725932),(808,117110941851676),(809,4501537032622733484087),(810,131407411134566),(811,15906480172),(812,8560320691627646812204),(813,9445602263833278357649),(816,1044961022464073892),(818,160630559239924339899699236533196367822872),(820,16040943718),(821,141300197212256),(823,1153027620029767833),(824,16040452198),(825,9445859000902036996222),(826,1076488965479981159),(827,131402243899518),(828,131400096063575),(829,100615918321790),(846,125908377051269),(848,100061397032985),(849,633900867054697136517223858272),(855,1098998720098902044),(864,9076770979995400216723),(871,8191327264456335106151),(872,963870936511217766),(878,60480052191273),(879,1098998720098902112),(880,468430991934390280),(881,12617285684),(882,9002970490149880463388),(883,8117414157132809732124),(884,16577650814),(885,968391027940376672),(886,16577650790),(887,891805646093008998),(889,17248010336),(893,274854124556255105468384968743),(894,1099004214166470700),(895,21559691732340915120475669909812479067968869072924),(896,9445602263833278357532),(897,572011034249224245),(898,1153027620029071404),(900,8117553786866086928412),(901,122608030015634),(902,9445602263832808595484),(905,8523726942),(906,382838407476650009),(908,16845996158),(909,12953460862),(911,963872583361945625),(913,32988905807891),(914,869295345543938076),(915,5192876284598032018641036549873760),(916,17248559200),(917,454899300183744557),(919,213862125879372),(920,216056316706820),(921,27202085455049552476389380),(922,218255339962372),(923,220454363217924),(924,220459195646028),(925,217706389553168),(926,224852409729028),(927,9224403476630446973030),(930,869294244623024172),(932,1103481423031443480),(933,215507366297616),(934,7969750132551123624080),(935,125908377051305),(936,572024230804987995),(937,869294244153262124),(938,117110136447020),(939,69826908004443),(940,981886983952621701),(941,8154433764214288097376),(942,3837377684775725506565),(944,3252503),(945,1026939476591943849),(946,2251609940123301666887350513639463),(948,454899299512557576),(949,32439150157844),(950,824255500174786662),(951,1017922379719188582),(952,468429892758446116),(954,869298094457823328),(955,3252519),(957,58337570342590426596450308),(958,3186987),(959,3219755),(961,633900866759486182592355287136),(962,3350827),(963,3837138964855463813125),(964,55012360512625353344196704),(965,62870636617056572025176197),(966,382836206574133256),(967,100616656568422),(968,90713736273973),(969,8052418699641302172941567645597700),(971,1098999269787607193),(972,3350845),(973,8560320671284265689221),(974,3252549),(977,121510329843740),(978,4095654622005155168302),(979,217710416576588),(980,238715522013962265),(981,106115490078816),(982,3837125451857222901777),(983,584378427639960483573290598444),(986,38883833847283970555225795140625956908),(987,125905423892524),(988,1098981125563645996),(990,69825297080375),(991,454892702778204165),(992,9445602259984987193372),(993,15906586668),(996,69825901346903),(997,64382015229984645896618120),(998,8154384221869138329644),(1001,490950639540076588),(1002,38387896309800395216330788),(1003,125907034873900),(1006,1416263397510015110796392331549878651709440004),(1007,6752323574879898247233),(1008,9445795941159391469737),(1011,218256615301124),(1012,9076856556085908750523),(1017,869287647083831422),(1018,125908377051180),(1020,824255500174557286),(1021,50033483874333),(1022,604186376438783947571033710739),(1023,3800277004653141557252),(1024,752191854459822088),(1025,4848075321335953589904890414702695),(1027,9003038047446853370021),(1033,11275149415),(1035,100067035111527),(1036,53330676391953),(1037,97318120980524),(1038,633899053149431891902951071788),(1039,609131789255712062669834346549),(1040,134153372082220),(1043,609140252437497739804618801284),(1046,465521676315952694070445441068),(1047,8449401512213265809510),(1055,134701919838310),(1056,59930363666440),(1057,1071984266945257574),(1059,117656267841633),(1060,531472589483319315),(1061,1765480330611736622),(1062,9002970490701985783852),(1065,572022027553480751),(1066,1099004215777730706),(1067,50583239368723),(1068,463922444504473638),(1071,8191327264457341788313),(1072,50583239565331),(1073,465518653779889573236220641324),(1075,3984965149812410720301),(1076,237712598388855278441920086020),(1077,490950639540117548),(1078,7674714822310257369228),(1080,118761551470761),(1081,4686022498754461663263),(1082,73753182891128349166551142),(1084,8671001142324062609452),(1086,106115020169260),(1087,103916398542876),(1088,99517145063570),(1089,837725059585220637),(1091,1807988108998335512592),(1092,11878801468),(1093,3911115109376611991556),(1094,1108014716520022118),(1095,32989040254996),(1096,32989308690468),(1097,1031427680103088172),(1098,9003038028202379468845),(1099,3984965149814423920681),(1100,486445391383207977),(1102,53330676514845),(1103,125906228920364),(1104,53330676514841),(1106,75566866768464819942514851),(1107,454896551270432809),(1108,1044928033423827089),(1109,1108014714238320742),(1110,105557210341421),(1111,56628540227625),(1112,4501537032623069241394),(1113,9076829517442761146470),(1114,454896551270432813),(1115,270245118056177705),(1116,842266049990410284),(1117,114911918612576),(1118,70125409069397757016703121),(1119,8449401512213265662054),(1120,1098999269854716051),(1121,8080642295315610017888),(1123,106115490046048),(1125,572010485164728352),(1126,1108011414159958118),(1127,7969961829219655180343),(1128,103907406004260),(1130,9076761955201811939474),(1131,6235720156976578486325),(1132,3911115109377417396240),(1133,16443154516),(1134,8781713156154108223584),(1135,117108324352147),(1136,56631627382820),(1137,4686026990258655297556),(1139,761192458591453228),(1140,7969961809431265280153),(1141,47834460618772),(1142,124809067012292),(1144,102258675392541),(1145,106114751733918),(1146,9076897086833689804947),(1148,12953542800),(1149,9445804952204318916652),(1150,3691421734),(1151,30240126828564),(1152,22542538801177),(1154,100616253915238),(1156,98960409075757),(1158,117110941851692),(1159,56628808704041),(1160,1153027620029538348),(1161,124809335472341),(1162,1022374296796299300),(1163,9224218816399864447120),(1165,16845856894),(1166,98962556592157),(1168,999917878962176150),(1169,609136625364764877852272533606),(1170,1044931882318635144),(1171,15302434957),(1172,14610109570293113913372),(1173,69822948237334),(1174,16577388646),(1176,571990141984718890),(1177,8707894651364685422636),(1178,117110539198492),(1180,499958389490360388),(1181,9445804952206936621100),(1183,59380540940324),(1184,35738087759908),(1185,12953460894),(1188,1108014716520284262),(1189,58337570639885733275820085),(1190,8781681621609257156710),(1191,486444290797838377),(1192,1103500116877320288),(1193,8560320698775009304709),(1194,29318849468125857821376516),(1195,382838957232390169),(1196,3800484180683374534692),(1197,3800484178484351311913),(1198,9224471039423098298470),(1200,125358017388681),(1201,32439150157865),(1202,554002134774620196),(1203,22541666271252),(1204,119859250946199),(1205,128655344099495),(1206,102258943828009),(1207,56631157776466),(1208,869295336953585705),(1209,250093812170479058623748546581),(1210,572004985391734809),(1211,22542136057876),(1212,436871705789669396),(1213,55531511914516),(1214,3837377677627759034388),(1215,1842025578270933025),(1216,454916894383054877),(1217,1062977069368344687),(1218,65287897906401483304542244),(1219,609137531025688538342926655524),(1221,117659959025761),(1222,50583374045252),(1223,35737148039193),(1224,35738087563289),(1225,118209782268051),(1226,436895895850819609),(1227,1153027620096893081),(1228,125906699329705),(1229,50583374045204),(1230,436884902009765917),(1231,118207836004499),(1232,6752301057427690954772),(1233,32439150084125),(1234,292766964148150304),(1235,12214247475),(1236,1099007517063979172),(1237,56631627538470),(1238,47832447205401),(1240,71335294371918992561193056),(1241,414377898519330836),(1242,454893802491289620),(1243,16624427273292065200537604),(1244,102816485244956),(1245,2576118577265461549768844085764100),(1246,55531042127892),(1247,55531176370196),(1248,14295670948),(1249,3837377677625946873861),(1250,468427692258435089),(1252,5192901039772852032215635358121992),(1253,414377898989232157),(1254,292763116193030185),(1255,53330676391965),(1256,7674714813513627435144),(1257,240184850730592391932049342489),(1259,213857293451268),(1260,32988905938979),(1261,531478088451285062),(1262,1031445275444158597),(1263,1071965574308085862),(1265,117660227665975),(1266,118211795673241),(1267,64383085240225610276610180),(1269,531472590490353686),(1270,454910295165779973),(1271,62870636635070971071570060),(1273,436899197338689565),(1275,32989040255012),(1276,270246217769132073),(1277,12953510032),(1278,454914145603887140),(1279,9076793500193768792262),(1280,131400163344502),(1281,995412078834753689),(1282,824246703007883400),(1283,91817140215858),(1284,9076798002144061104275),(1285,3837377677628765667349),(1286,454896551404675113),(1287,382838957366747165),(1288,10133889077),(1290,7121294439514395549737),(1291,56628540252201),(1292,968391030021103769),(1293,972883633726759057),(1294,14499672296931058720772),(1295,7969714099903464398898),(1296,869294245227552870),(1297,9003002018649834012804),(1298,38387305910397901178519568),(1299,572010482681241625),(1300,106114214731830),(1301,8191327264457341984921),(1302,9445858986051112845408),(1305,31435797935126603150729241),(1306,382838957232504857),(1307,454914145603919901),(1309,46733808017427),(1310,2576106197865068673442598728384516),(1311,382838957366747161),(1312,38385571713769896350449668),(1313,14295728309),(1316,9445732885817342435424),(1317,138003475005653),(1318,9445732883618118344800),(1319,69822948237350),(1321,73753035317191154599231620),(1324,1098999269787607136),(1325,8449478081104519176294),(1326,83021651206199),(1327,382830710089818117),(1328,38385571736285695195611140),(1329,106115154321504),(1330,454910296306556936),(1331,92919941062758),(1332,4353845979294980300838),(1333,481918149437308970),(1334,174275680256016),(1335,1031424931324387430),(1336,55531511914532),(1337,4685909893919564849181),(1339,436871705521192977),(1340,38387305919409498479771664),(1341,102258943959085),(1343,134153372082204),(1344,549471593823551514),(1345,468429892288282644),(1346,32039338390617948640468996),(1347,534855084592973564704562012213),(1349,9445723876418326364256),(1351,1837526928593756245),(1353,128657693253728),(1354,819710661545599021),(1355,69825498636347),(1357,3837377677625946963973),(1359,16376045605),(1360,9002826316680641454088),(1361,103915996004396),(1362,8560320698775345209508),(1363,314473646569893875051294982193),(1364,9076798001593969721447),(1365,53332421550100),(1366,12953510065),(1367,9003038047446853370037),(1369,1026939476592181429),(1370,2474746156930573076588095393259541),(1371,77379960377012525682901136),(1372,572022030372134943),(1373,972883635068936328),(1375,25993897523213369436422148),(1376,25692736069540179337207812),(1377,32439150026777),(1378,100064081748055),(1379,68914970206884335848955940),(1380,761200156045508710),(1382,3837377677627222302756),(1384,35738154819625),(1385,6494042136800291520614),(1386,105784551419031454325391380),(1387,37937178124293),(1388,3726688208735562776580),(1389,7896026217644439642164),(1390,15369412741),(1391,3911142140323983622172),(1392,4021845121112090124306),(1393,46734747738132),(1394,968369588738924640),(1395,436884901003075613),(1396,22542068949012),(1397,35737148039185),(1398,16577519718),(1399,531457195313979417),(1400,119989614104795253500518425),(1402,454910297112158237),(1403,59380406591517),(1404,1783461189653897241),(1405,53330676506653),(1407,14228652184),(1408,531457195314110505),(1409,1098996520873361436),(1410,486447590608248900),(1411,51682885672982),(1412,73752408055763575509295125),(1414,604183655912936430036950655113),(1415,106114550341785),(1416,4095654622005155168305),(1417,382836208453320729),(1418,124806717841554),(1419,38387896309802048309469220),(1420,74357719601438150637248614),(1421,954878033189175392),(1422,95668317397088),(1423,59930363666502),(1424,12617949221),(1425,15369470133),(1426,6494015112453010104359),(1427,125906699329580),(1428,9003074083389556687011),(1429,463926292795285545),(1430,125906229436460),(1431,106115422920800),(1432,103915995889692),(1433,3837386685926659637270),(1434,619041959436878880845826687143),(1435,481942341511651369),(1436,8006711170294772555873),(1437,990895282853085212),(1438,1098998719897084000),(1439,8117540287062321045548),(1440,8006846278831738380347),(1441,3984965149814021595204),(1443,959382731724595244),(1444,869298093518168160),(1446,47832447107097),(1447,216057726263300),(1448,12953510014),(1449,584362711161498060632718368812),(1450,1058448727910678691),(1454,125908377051300),(1455,184665178854596613),(1457,12953509946),(1465,9445602263832808652945),(1467,572010485164728400),(1471,436878303664775193),(1474,73752408055811411581018258),(1478,4686026979260921790480),(1479,727947130257982405570657108008),(1480,531476438915391558),(1482,1026924081281032277),(1485,9224480056518897189027),(1487,3984965149811873849380),(1488,148568824678609120487421378564),(1492,1031449121452834983),(1497,16624611794784794387357705),(1501,16624242828372074685399044),(1505,1031443076219551877),(1509,1107988324952621200),(1514,3837377668281373466660),(1515,32988905840659),(1516,454917992216961065),(1517,4353900032388126613551),(1518,454910295635566612),(1519,16321753078515690612342788),(1521,436895897126084637),(1523,436893148413927445),(1524,968391031162069145),(1527,544517586435451098012144985773925164531730),(1528,454892702778368029),(1529,454893802491322397),(1531,454892702174224403),(1532,4501271293853956284442),(1533,125906699329699),(1535,16845996219),(1536,468427692258304017),(1537,4685968447862754517079),(1538,125905424130194),(1539,105557210341405),(1540,1044928033423917201),(1541,1026919682362613907),(1544,29139205824517),(1547,468429893160837125),(1549,1099007517265797284),(1554,106115154321561),(1555,9003038047446852853892),(1556,128657693253660),(1557,134152566677650),(1560,9002826316684198690884),(1563,3911164656671443402770),(1564,468427692124020744),(1567,999917328065290387),(1569,102816485244972),(1575,9113736533434378256516),(1576,56631627522084),(1578,6235729168024661573778),(1580,1126029664987136175),(1581,135805525647535),(1582,454916894383054889),(1585,990910679573217461),(1586,869287647083937937),(1589,1769979528433811460),(1591,468429891281420293),(1593,15906676954),(1594,46733271146515),(1598,1026941675816788109),(1600,121510733455388),(1602,436871705521209361),(1605,59380406591508),(1609,3837377677625947004933),(1610,414377900465627161),(1613,11678212240),(1614,47832447229977),(1622,572013781484757033),(1623,1067481769849749549),(1626,35737148137501),(1627,53330676457501),(1628,1107986124788408467),(1631,117112149655684),(1634,2393460521748304015173008079585284),(1638,319793508372365332),(1640,247727119583649812),(1644,454910297111961625),(1645,128657692196892),(1646,756640475553046560),(1647,129205166456876),(1648,15906676780),(1650,1053968221517553861),(1651,382835108740366361),(1652,100615448084504),(1655,99516876472364),(1659,463926292660985897),(1662,819750800968704165),(1664,9224480056518695903379),(1666,103916399665180),(1668,79792941332622217113174020),(1669,1098997070764351684),(1674,1108004267871117462),(1677,9076897086833690296507),(1679,8781713156152967176329),(1680,292766414929240105),(1681,572010484829167638),(1685,92370050875529),(1689,47832715681817),(1694,1022438076189417653),(1697,1787962040972025885),(1705,12148047933),(1713,119307279974484),(1715,6973684464725441085481),(1717,12617949268),(1719,6420228133959484252310),(1724,102258943893524),(1726,117110136447122),(1728,15369412777),(1730,292758717542432797),(1734,292763115857453076),(1737,35737685008413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481076 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x272a083c4a11929 0x14a4050882b077e 0x14344288ce10016 0x190c294844f19c2) (w 0x216c29f853d0016 0xf8441c421f8a7a 0x12a65068883072f 0x20ac0508cb510a1)) (q (w 0x205444b86ad17e2 0x21bc30987c30016 0x87c639844f0f46 0x2232260c5290c86) (w 0x146630f89df15da 0x1b3429dc4f11a15 0x154601f84128a7f 0x164432853f1055))) (q (q (w 0x16d42e784270aa2 0x14ea28cc6130a32 0x26ac2e78865084e 0x14ee36686130b6a) (w 0x2bac18c83bb0e95 0xef41728413082a 0x16429d882a85cb 0x93417288390226)) (q (w 0x1b4c42883bd0a32 0xefc20340598c26 0x130402c80a11056 0x14a422786130f46) (w 0x21bc3e1800b0c86 0x87c232863518e6 0x1cac41c40598906 0x168434a421f9056)))) (q (q (q (w 0x2224172c0590d26 0x14f423286690c3e 0xbc09543198a86 0x6b43fb828f09ee) (w 0x84c18e841b033a 0x1e8c18c88150606 0x20e44fc882a8607 0xc6635f892d1566)) (q (w 0x112425485611055 0x1fdc27b83191156 0x172c144824d0c56 0x20aa203c2130c2a) (w 0x11242568ab30952 0x172c18c44a98b96 0x20ac33788448633 0x20e2260c9f9149e))) (q (q (w 0x24043fb84c113f6 0x12a418c88ab049a 0xc5434b849b0b3e 0x1ca43d18213080e) (w 0x1194334830310a2 0xc6602c85430a7a 0xc6440a861f11b9 0x19a402c830310a2)) (q (w 0xc0e2a1853d08ca 0xef44158b2f10a1 0x1e8c18183bf11e2 0x7f409982ba8607) (w 0x1a8c3208c590612 0x1bcc2a284c90f06 0x119433485c50606 0x7f602c85430a7a))))) (q (q (q (q (w 0x128c2528ae11415 0x184c21684bf098a 0x216c2e58529089e 0x184441c41fd83fa) (w 0x1fdc0fe88150426 0xaec19088c68577 0x7f42e580590c46 0x250c07c89208577)) (q (w 0x1a4434984ad0b2e 0xf3c595865d10ca 0x205439480591072 0xc0e27b85cb0c46) (w 0x216c1818321132d 0x1640fe862319ee 0xaec40a87290b96 0xf5c51b885a8577))) (q (q (w 0xeac091882b0ec6 0x1e44175430990de 0xf643a980671056 0x14a431087890612) (w 0x125c1bd84250756 0x1e418986930616 0x16439481df0936 0x1d3408440679286)) (q (w 0x77c24d8067024a 0x160c2b9406786f6 0x1642d786970a2a 0x19c3ad88388213) (w 0x77c39489430212 0x77c07d812480cf 0xaec30d886e8613 0x102c382839d079e)))) (q (q (q (w 0x15dc32e831300f2 0x1642d7869b0d2e 0xc664a181df0e52 0x77c41c8a5d0249) (w 0x126c47c884507de 0x89a184c3090632 0x7fc2ad822907be 0x139400786bd18b6)) (q (w 0x1ac4273849f01ea 0x1be430f85b50896 0x2114349878906a2 0x23e4189830f0616) (w 0x165c24d807907de 0xd0c5a480590632 0x20e436c81df0e52 0x89e0e4886f02d6))) (q (q (w 0x77c11384d900cd 0x13d4204885a844f 0x21bc294822709ee 0xc4c26c840a844f) (w 0x167c46e83ef11f2 0x89c3f086210936 0x77c394805902d6 0x19e1848066844f)) (q (w 0x172c1d580410dc5 0x2052114c06d075e 0x1e8c3a787f5196a 0x2461343098452) (w 0x106c0ce89848617 0x8046778615063a 0x290c1bb88150756 0x1d2427b886f1afa)))))) (q (q (q (q (q (w 0xc3e18582290216 0x13dc08587490b96 0x8c40bf43138452 0x21bc5ae869d0612) (w 0xc2611484f70626 0x47e115811f045d 0x21ba189c13f02e1 0x101420a43198c26)) (q (w 0xfc3c78838873b 0x2cc6828b3113c6 0x2194493816f1676 0x1e8c0f28a5909a6) (w 0x1b343fb88a1035a 0x21bc1ce840f033a 0x3c442240b380da 0x58c01688811682))) (q (q (w 0x3ac15340f19382 0x151c5c7825b0c5e 0x13da075ca4f0922 0xdd44388d05036a) (w 0x1ddc3bf80eb108a 0x214c1dd873b0e96 0x21c05980f11072 0x1b341ce819d081e)) (q (w 0x1b4c13e886f00da 0x3ae20284128167 0x3aa078c9271675 0x3412059c06d0166) (w 0x2a5c4228aa315ce 0x1b341ba89e510ca 0x13cc2568aae82c7 0x58c41c800310ca)))) (q (q (q (w 0x1b405988150d9a 0x58c27b830e82c7 0x1bea0b1c06d0d9a 0x2404470856308ce) (w 0x8fc43284270882 0x213452c84d30402 0x1c3c59887a306e2 0x1b3437c89910932)) (q (w 0x1fdc01e876900da 0xc6440a886f02c6 0x290a11fc0b30da6 0xf43b4823f1546) (w 0x58c3fb806d10de 0x2282059c0b3102a 0x58c3fb80b3080a 0x1e8c59f40b380da))) (q (q (w 0x2cc41ba41639662 0x3c4169423f8d9a 0x5460a8882a861f 0x9b45e580470ff1) (w 0x24b40208413062a 0x19402083728777 0x1f242b4888686e7 0xeec2da8bdb007e)) (q (w 0x211420a8413010e 0x205401686d302a2 0x30c41c84b906e6 0x1943fb80410c26) (w 0x1b4059886f1056 0xf4c33183ec810f 0x1dd2059c5b51356 0x83455f8ba10a82))))) (q (q (q (q (w 0xbf40c183d906ca 0x211422d83db0696 0x1fdc39180b307c2 0x21c428837b02d6) (w 0x21bc2da8c1704fa 0x10ac5f740b38afe 0x5462bf87571872 0x54431f86b31611)) (q (w 0x1ffc1c1803901b6 0x16d460b844b0afe 0x2cea0a8c4d70692 0x13c40ec837398fa) (w 0x26b443243bb8f46 0x10c39b815107db 0x16d460b885b0e46 0xd241b2820d111e))) (q (q (w 0xc5a4404390de 0x7241f18078880b 0x21941f1c4f31436 0x1fdc202c405080f) (w 0x18f4422804305ba 0xd2444788b506ca 0x21c42880b31072 0x10e42d857f10de)) (q (w 0x18f442282dd0809 0xd2444788b506ca 0x21c428816b1072 0x29a059c57f10de) (w 0xd2c1b3836507b6 0x327441c83e1108a 0x21bc043885110ca 0x216c05987f70afe)))) (q (q (q (w 0xbf40c18ba0814f 0x1bd461b44058afe 0xbfc087870f08aa 0x2e8447e83830eae) (w 0x21141f08839144e 0xf641dd8c01080a 0x21c4288367018a 0x1cf43d08447043a)) (q (w 0x2cc3fb8723041a 0x21bc110857f10b6 0x10e02180a709ae 0xd24053c3971089) (w 0x10c1b240b38696 0x10e04388510166 0x20e431e894b1089 0xd840b5821d03a2))) (q (q (w 0x2f743fb8bd501a6 0x21440218489085a 0x10e2bf886f010e 0x23e217fc13f001d) (w 0xc203436180ba 0x216c5a4816b1072 0xeac4d180d3108a 0x10160b5883911fe)) (q (w 0x2d241d480031ac5 0xd241c180db024a 0x7442bf816b1072 0x1a82202c3ab080a) (w 0x2b0c5b1440787c2 0xed45b144098fee 0x27ea227cc07081f 0x30940908b3b011e))))))) (q (q (q (q (q (q (w 0xf546778370811f 0x1cec03d89fa88cf 0x15fc0c182fd1a86 0x5ac40a844f0696) (w 0x60e1f0884516a2 0x2192227c4610a95 0xbc224cc9e5152e 0x16c24184790f16)) (q (w 0x17e412f844880b7 0x132459a86028907 0x152254c5450caa 0x111c4e24055891a) (w 0x21143d0890f097f 0x84c10387b90e7a 0x205430a86cd0402 0x28743cf84be8983))) (q (q (w 0xa2a25fc0e504ae 0x39406e84bf0982 0x205430a8c85006e 0x12046378bba8983) (w 0x37407080e50516 0x270441540e1807a 0x20540708201042e 0x13163aa882a8903)) (q (w 0x217a26cca9f11c1 0x20e2273c4f50af6 0x146636b86d9005a 0x19ea0ccc6190331) (w 0x7845b9453b839e 0x15060ea80788a7f 0x149629281d513f5 0x164c34c849b07dd)))) (q (q (q (w 0xdc5d98cc48aa3 0x1e8c078832e8ac3 0x197436e859281e3 0x15a64298070865f) (w 0x10922bac5730b59 0x15ac1eb81d10e36 0x42608485b08b3f 0x248a04bc0971a55)) (q (w 0x250c32d45a18892 0x43e08785608b47 0x5ce0a1817311f1 0x4e609c83250345) (w 0x5cc0d1c1d511f1 0x30e02080c282e7 0xc3e3d184f7061d 0xc9621283f10655))) (q (q (w 0x1f3402d82b1001d 0x5b40a1813f0a96 0xfba02dc05d1676 0x19ac2a842b191ae) (w 0x15861a1861f0aa3 0x28b22ddc5771455 0xfec03c45d789c2 0x17bc23245d987f2)) (q (w 0x246c66f85d9145a 0x88a2f7c5930de6 0x16e44b9872f0ee6 0x17542e78b050032) (w 0x6621686131916 0x57c43f875902dd 0xc3c49384410af6 0x74c3798a8b0b56))))) (q (q (q (q (w 0x88e27b82d30f46 0x17562a284c90d45 0x18b610b86151599 0x85c1118ac710b5) (w 0x18d643788510082 0x58e27b81631055 0x2634264825f10c9 0xf1a31bc5290ab6)) (q (w 0x2c1c3b0877d05ea 0x1f443e783b90512 0x2b7c325824d0a06 0x1a942db85b90c06) (w 0x11cc2e985b30d5a 0x112436b898d060e 0x12c09584f510ca 0x18dc59d805d00c6))) (q (q (w 0x15142c985ef108a 0x74c0858c5112fa 0x10b459886f30c2a 0x20ac598886f1642) (w 0x205431a816310b6 0x11244c384648097 0x16ac545857702be 0x180a031c5450de6)) (q (w 0x1124144824d122a 0x15142c9806309ea 0x185467b842d03fa 0xfe438540638426) (w 0x11040b780790012 0x2a2c493849b0af6 0x13dc16985b10b56 0xc74031885b0f46)))) (q (q (q (w 0x74c43786f310a2 0x1e2025c8150096 0x16ac24d857b07f2 0x24ea031c6f30b62) (w 0x71c0eb83f70cee 0x2cfc0788b470b4e 0x3c637987a31662 0x58e41580650fed)) (q (w 0x214413c885b01e2 0xe1c3fb40f18096 0x21bc0788851063a 0x12a2025c8150096) (w 0x1b0c12f40f18b8a 0x9e632b8464838f 0xbd626485c904bd 0x6442d58a4903c5))) (q (q (w 0xbd423284e10a7a 0x1bac25684f1149a 0x1b3411641918aee 0x216c10b815883c7) (w 0x2144437804b1056 0x26fc0ad898c82b3 0x125422c422d885a 0x1ecc2088323050a)) (q (w 0x55c15182070e6a 0x26343fd80bf01a2 0x128457a842d137e 0x16a2142c615045a) (w 0x24ec00587c302be 0x21bc142886482bf 0x164c09983ce850b 0xc8e48d825f0cba)))))) (q (q (q (q (q (w 0x1f0c23280f90269 0x97c36184e109d2 0xbd427a85770dd2 0x164c36783ce81f3) (w 0x4d627a85770cba 0x3e435a814f06e9 0xa14191813504be 0x56442d88510096)) (q (w 0x216c00b87f70de6 0x2a4c69e413590a2 0x151427b86030baa 0x4cc0a741598892) (w 0x78a142ca4304bf 0x3454142837701e6 0x20aa0f1c6cd0726 0x2112142c86f141a))) (q (q (w 0xa1441c81331122 0x12c41581b1042e 0x11920d8c86f10a2 0x125c224862301e2) (w 0x3c637986970d26 0x1a3c59585451291 0x29342d7844908ca 0x3c419681cb0af6)) (q (w 0x21bc3e180f910ca 0xdec3668b3d09ee 0x18a078c32f0de6 0x256c0fe83f9163a) (w 0x562031c4f710de 0x23041bc802b03ee 0xd4445781fd021a 0x13dc0318845029e)))) (q (q (q (w 0x21bc19786f30d9a 0xbd4526846480c7 0x1bcc07880630aee 0x6c43668b3d09ee) (w 0x18e0258851026a 0x3c627b81e31071 0x4d402581b100c6 0x566317866680c7)) (q (w 0x58c3fb81ad0739 0x12c4288063026a 0x9b4377404b902a 0x4d64b582ea80c7) (w 0x11920b1c26d13bd 0x187c2c9894908f6 0x87458941b18a8a 0x78e59883708397))) (q (q (w 0x175c3e142858466 0xb1633c82c511f6 0xa1441580410c26 0x184c11682c48647) (w 0x1bcc42d88650646 0x7760ee843c858b 0x164c03c844b09cd 0x15dc07c81dd0bda)) (q (w 0x214416286f309ea 0x5c3fb886f0096 0x48a162c85110b6 0x30c2191c82b1212) (w 0x187c2fc85b30d6e 0x112406f85450cf2 0xf1e4328613085a 0x11240b143cf843e))))) (q (q (q (q (w 0x20ac10e8c510cf2 0x2c543b7416390ca 0x112406f826d1972 0xf3c1c98163085a) (w 0x21bc428804b10ca 0xf740a7863682c7 0x1bcc1bb83f90bda 0x87c4408ae506e2)) (q (w 0x13d42bb8a09085a 0x58c26b802d0dd2 0x216c428804b10de 0x216c00b87f7058a) (w 0x28b40d8414f90a2 0x6c6111814e82c7 0xfec03c849b02bd 0x29aa0afc6f307f2))) (q (q (w 0x9741e9866702b2 0xee412686ef0b6a 0x1cf43f1815f108a 0x8341108367017a) (w 0x2194224867913ee 0x5661a480410db2 0xb8c07c844b0b25 0x20ac0d886f302b2)) (q (w 0x13dc428804b10de 0x21444378323029e 0x19cc02c8c5a81f3 0x16942cd84c90c66) (w 0x133c0958a93163a 0x12c36681e5161a 0xaaa0acc14f09ee 0x53c41c84f707fa)))) (q (q (q (w 0x3e6025815901f2 0x1fda0acc3db1089 0x159c4f140f981f2 0x20ac11f86f30322) (w 0x53c025810b00ca 0x278a0afc85101f2 0x1b340d8ca59126a 0x42c032882b0f46)) (q (w 0x87e428814f01f2 0x1bcc18a803f02c5 0x11244f1891b0822 0x1bcc0c888650216) (w 0x57c10f83bd035a 0x42c437814f0096 0x1e3a01fc85101f2 0x37c0b7845f12d2))) (q (q (w 0x219421389270882 0x341403b8a5909a6 0x1b3443787a31662 0x1de52181e50716) (w 0xff403b825f0ea9 0xfc41588391486 0x214402580f900ca 0xcf4212403f829e)) (q (w 0xf6433583248097 0x42203bc03f03b2 0xfbc24d81dd0aee 0x37e0ef866b07e2) (w 0xc9207cc5431515 0x53e1ea866b03be 0xf9c42283b51419 0x1dc3fb814f1056)))))))) (q (q (q (q (q (q (q (w 0x1de01f886f102a 0x37e1f8894301bd 0x1a5c42d8643129d 0x37c4a1849b09ee) (w 0x21bc1f883ef065e 0x205403b803f0cd6 0x2d4441c40778fee 0x1de03b803f01bf)) (q (w 0x53e30286070aa1 0x32c06d86eb10b5 0x219431483830432 0x211403d8351135a) (w 0x1b6430a83e707de 0x2054437803f1072 0x1de01f8b5100ee 0x1aac2538c370ba5))) (q (q (w 0x39c5a684df049e 0x1b5c59b821301ca 0x13dc0df40cb8c2a 0x121c03540e583c2) (w 0x39e47989ef0762 0x1f041ec81231055 0xeac1f888f31072 0x57e33583ef0a7e)) (q (w 0x1fdc0728a0f10b5 0x39641c8865193a 0x4a627a8a110251 0x394094845b0fed) (w 0xeac1f388391056 0x57c33583ef0a7e 0x58e437803f00ee 0x15cc2ce80e70d2d)))) (q (q (q (w 0x23cc1f781e10cd6 0x1aa073c3d507e2 0x21b42d683b1090a 0x6fc073849b03c2) (w 0x78443289ad0fee 0x20e41f3884506a2 0x14fc1ea815f07e2 0x2aea073c66b07de)) (q (w 0x2a0a0c8c04709ea 0x31c437827b15c2 0x216c15087f710b6 0xe0c06d80dd0dd6) (w 0xf5407381910fee 0xd440a7815f02c6 0xfbc42288f30a7e 0x1b6433583e707e2))) (q (q (w 0x21bc01f80771072 0x214201fc03f16a2 0x39e01f8077800e 0x2cc42ec833f00b5) (w 0x10b413f8a68829f 0x14cc0da841913fa 0x20e436c814f02bf 0x2a0a0a7c86f007e)) (q (w 0x58e21682a3014a 0x9fc140858d0831 0xd443584588323 0xc1c2e981630b6e) (w 0x14ac30a842d0322 0x2c041c180d70a62 0x211457d83510772 0x20e436c814f01af))))) (q (q (q (q (w 0x2220a7c86f007e 0x2eec5478c6b014a 0x10640d4897f02ca 0x94c18e86d91032) (w 0x2cdc14782891386 0x18540a7831d0426 0x21bc42d803f1072 0x2260738851102a)) (q (w 0x33bc50285531971 0x2bec42240a58402 0x294073c1e31886 0x104a052c6150726) (w 0x29418e813314f6 0xfc437800715fe 0x22640a808910a2 0x1b642ec815f039d))) (q (q (w 0x20e436c8aff01ae 0xc7420c40a590b6 0x21bc01f8851014a 0xfa052c089033a) (w 0x2bec29d40d7800e 0x2bfc3ef8133108a 0x2144044803f01ae 0xe32044c815014a)) (q (w 0x18545ec8c17196e 0x21bc4158041042e 0x2a8a052c4b9007e 0xeac6b340d795f6) (w 0x22401f80a51486 0x462044c81510a2 0x29630a803d01c2 0x20ac085823f15fd)))) (q (q (q (w 0x106a0a7c85100ca 0x6ec0a7831d05c2 0x20ac00b88db007e 0x53e044885100ca) (w 0x214457f80d71485 0x194415803f0216 0x2b9c0a7808910a2 0x205401f8851029e)) (q (w 0x34c29989b28113 0x1c11980e681af 0x39e0448851007e 0x16f20a7c0c30989) (w 0x164c2e3826d11ce 0x57e01684d70726 0xbe40de81a9110d 0x16d41e984150826))) (q (q (w 0x1d54415804102be 0x39c0a78839005a 0x9f401f886f0fee 0x216a073c8510112) (w 0x39c0328017098a 0x2d0a00bc08910a2 0x96c1c040e78866 0x884470414f8692)) (q (w 0x14c400c415f886a 0x6621682671686 0xc8c41c89410a39 0x16220b1c82b043a) (w 0x2c1429882011aa6 0x99c3098b43060e 0x4c6844191885a 0xb64223897d08aa)))))) (q (q (q (q (q (w 0x2042c4879f0e86 0x135c0c886470c8a 0x10b402b83c704ce 0x216c085827d0c26) (w 0xfc00b885102c6 0xee20c8c08910de 0x15c22486ef049a 0x24d442285191432)) (q (w 0x22400b81630322 0x6a6428886f007e 0x15c22480631071 0x58c0c88a190352) (w 0x2144044801710de 0xe744154057807e 0x1fdc12080650376 0x15e01f885100ae))) (q (q (w 0x482031c9250535 0x7d2044c197031a 0x273c02b416384b6 0x5e428803f002e) (w 0xfba02bc4ad0a09 0x28da0c6c3f10b46 0xeac54a41918a66 0x20e20d4c16b0e1a)) (q (w 0x5ac2b581a917e6 0x37a0d4c8151056 0x6a410988e112b2 0x1d8a0d4c01710de) (w 0x236c10841bd89e6 0x212a0dfc86f0322 0xbcc2c7808104ba 0x191422285b50596)))) (q (q (q (w 0x216c0de8865037e 0x20e4422819106a2 0xfc2b5859f0cde 0x5c0b5886f0352) (w 0x13cc02b41bd902a 0xd44432885b0dd2 0x20e412b8b2b0322 0x167c337884516a2)) (q (w 0x6a40de860b0ad6 0x21bc2da8017007e 0x6a60628cd080af 0xf6c0dec3e71089) (w 0x6fe00b886f1056 0x73e21281d507dd 0xd443ff41dd87ae 0x7741a083ee8423))) (q (q (w 0x1ec1f741dd902a 0x7743fb801f0422 0x2d4441c81bd0ad6 0x21bc0df8057002e) (w 0xf9c577884483bb 0x22641448645056e 0x84c36a86070fee 0x2d4441c82570dba)) (q (w 0x5c437805703ba 0x7760e2854080af 0x4ac4798ad3161d 0x13cc4038b0d0392) (w 0xdbc680800e8433 0x109414e84490472 0x27404c89490b8a 0x1a6465783ef0e32))))) (q (q (q (q (w 0x187c1a1869308f6 0x15142b58a210b26 0x20540df801700ae 0x225c352812e813b) (w 0x84c02a82df166e 0x167c478886f0c2a 0x2d4441c8351013a 0xf9c422803f037e)) (q (w 0x26434b412f802e 0xfbc20f841d0f96 0x22542b5818d07e2 0x190c0c888db10b6) (w 0x21bc2cf8b51025e 0x27413e81bf007e 0x15e02b80170b26 0x21bc1098085007d))) (q (q (w 0x4be04e80570fee 0xe1c18f84810705 0x2d4441c86d906a2 0x4bc42d861504fa) (w 0xf9c42280570fee 0x15e437809d002e 0xfbc195805d0dfd 0x5c1ec83e707e2)) (q (w 0xcd4380409d80ae 0xf64292412f87b2 0x4bc62e8814837f 0x205419a81ce843f) (w 0x1f9c494422387b2 0x255c67384350696 0x185410b82399466 0x103410f87f70446)))) (q (q (q (w 0x21bc2b5885b1056 0x87e02b8017007e 0x216c01f898110dd 0x20e210fc21f1056) (w 0x93e0e8816b0562 0x2cec64087c30139 0x7441ec83ef00ba 0x15c10f882b049e)) (q (w 0x6cc300409d802e 0x15c11141b391fa 0x15ac00b421f802e 0x2c04087421f843e) (w 0xcac42282ef02f2 0x15fc0e783e7062a 0x26d410a856b07b2 0x20ac3fb8bf70c2a))) (q (q (w 0x20e42b581be821f 0x5c04e821f021e 0x211204ec86f00ae 0x15c2b589111346) (w 0x43e4158017013a 0x281c19a87f30525 0x5ac41c83490afe 0x20ac40a87f70402)) (q (w 0x5c02b87f7021e 0x43c1f3845a821f 0x43e04e882b002e 0x1fdc41589111105) (w 0x2740878b7f0ad6 0x5c01f886f1056 0x18ec3da409d80ae 0x26c048809503da))))))) (q (q (q (q (q (q (w 0xf5421283e707de 0x20542b58233066a 0x24602b809d002e 0x15ac3fb83d50319) (w 0x25600b8057013a 0x1e3461c89b709a9 0x10b4042803d040e 0x1854087cc931602)) (q (w 0x10c426041798db2 0x18ac4e9807108b2 0x103401e83770402 0x2bbc580861504fa) (w 0x5e446d885b0db2 0x16a038c3e7108a 0x1c406f417983aa 0x21bc04e8091012a))) (q (q (w 0x5e02b8017007e 0xf642b5833d039d 0xa14521880c807f 0x1f74388405787aa) (w 0x1c600b886f0b6e 0x24600b808710a1 0xb3c3ab81631115 0xd2447f81230182)) (q (w 0x16d449f86450c8e 0x87400b86d302be 0x5ac40a409590de 0x205420288b4813b) (w 0x269c4378017043a 0x54206fc091013a 0x2e40b187370e6a 0x2543fb886510b6)))) (q (q (q (w 0x238400d88b5059e 0xd24001893f11fe 0x21bc30385b5043a 0xb0c5b1401b802e) (w 0x6c41c88150086 0x181c06f80170122 0x10c43bd401b90de 0xd241ed88e1108a)) (q (w 0xf340ac4095843a 0x205404a88390eea 0x21bc00d87f710a2 0x6e06f8017010e) (w 0x1744433842b00e1 0x5c10e86d312ca 0x2e3204ac86f0c26 0x7d422382591802))) (q (q (w 0x222c56c879f0f26 0x87400b80810f4e 0x48e43786470692 0x1ac434a848b08a1) (w 0x1bdc1aa80710cba 0x190c32382cf0246 0x2e43098399012a 0x72c45a88ff0f7e)) (q (w 0x1fdc1a1861f144e 0xd240018091102a 0x5c437821d0da6 0x20e41f0815880e3) (w 0x37c43780710122 0x72c437401b8036 0x26b41dd886480e3 0x1c442d83650756))))) (q (q (q (q (w 0x21c42880b3043a 0x1dd2038c86f002e 0x2cc038883911a2 0x6c3fb8851102a) (w 0x21c437821d01be 0x29c048401b802e 0x21ba038c963142e 0x259454340958752)) (q (w 0x219404a885b09e6 0x18545b188390006 0x1c44378963043a 0x6ca038c0170122) (w 0x1c416a82ef006a 0x20e445b8369012a 0x258c10e8b63134e 0x244085886f0c2a))) (q (q (w 0xd2410a862880e3 0x1eb41cb80a78da6 0x185410e87f7108a 0x24400b886f12c6) (w 0xf343d5407180e2 0x214406fc963108a 0x5c043801b00e2 0x14c432380e68037)) (q (w 0x6e00d882a80e3 0x6e401c84930119 0x191c3a88166811b 0xe645cf86a9069a) (w 0x1b4c18c88b506da 0xefc00b886f043a 0x543fb40e78036 0x48e32f83ac802b)))) (q (q (q (w 0x2a446c813102b9 0x2bc435882fd0956 0x1be443787a70e72 0x15409183b7002e) (w 0x39c41540a986be 0x23e409480e481cf 0x5ac5a4883907be 0x27e441c40e5877e)) (q (w 0x126c4fd8815077e 0x18b442d84f70b62 0x21bc39482bb102a 0x6c07281df077e) (w 0x39c00b808710a2 0x1fdc20b886e81cb 0x6e41580e50036 0x2c042a387570f49))) (q (q (w 0x319441f8c9a81cb 0x12d407a8375016a 0xdc440a88651102 0x5042c08aa881cf) (w 0xdd405a86b30326 0x219444084b501ea 0x20e400180e7102a 0x39e1eb8371013a)) (q (w 0xb6c14482fb0551 0x16e402783c1154e 0x2cec3c287990d4a 0x14a42958a8f0ba6) (w 0x31440728a71085a 0x1c40e8808706b6 0x1b4c53f88db0732 0x18541eb83710402)))))) (q (q (q (q (q (w 0x5c00d809101ce 0x348c674404f90de 0x8c124407181b6 0x1c41e28121120a) (w 0x1acc46d804f1072 0xdc4073827d14fe 0x2441eb801703a2 0x2e52011c7f70036)) (q (w 0x13e00d809107ae 0x754230854b02e1 0x4fc0a488f9057a 0x1adc35a80ef108a) (w 0xdc430f888106ea 0x1bb404283d7102a 0x12e4437800310ca 0x3fc22440e5802e))) (q (q (w 0x39e440878f0ede 0x1adc07380851029 0x39441c837506e2 0x6c1eb802310de) (w 0xf5c5908091009e 0xf5c6b5801b0122 0xc2011c01b0122 0x21ba018c0c7035e)) (q (w 0x2112027c0230322 0x3961e48815121e 0x13cc46788070505 0xc42d8865095a) (w 0x39e46d87f7002e 0x4861ba83c91089 0x39c42d88390932 0x236c00b80910fee)))) (q (q (q (w 0x194a073c01b009e 0xf2452141238df2 0x4b446f8c2a8253 0xd44495839b01b6) (w 0x4a447888450df2 0x4c646d801710b6 0x4a44228ab90151 0x21bc2da852d10b6)) (q (w 0x2a60d780170da6 0x1e3c0078b390615 0x288442d88390716 0x8c04881310152) (w 0x42c00d804f11b6 0x94405b404f81ce 0x191c3d3890112f2 0x2a630a8b371132))) (q (q (w 0xc5c5888a790e25 0x2a202ac38700aa 0x6bc00b852d16be 0x152054c86f0426) (w 0x18543d68b370a5a 0x13c40a82130152 0x5c43780e7035e 0x10b426c40238046)) (q (w 0x1adc35a8c58809f 0x1e4304804f0c86 0x16ac24d84650af2 0x13d405885b11516) (w 0x13e113872903be 0x16d402788b110c9 0x21140b5883906a2 0x267a027c7290cde))))) (q (q (q (q (w 0x9842bc800f0296 0x15627a80b10b56 0x51c05a86bf1291 0x125c0448045001e) (w 0x66c0cb81930b5a 0x15422485fd0816 0xf5c027861f1442 0x21bc5a4822702d6)) (q (w 0x211437c81df0da6 0x13e00b87290cde 0x34405f852f0545 0x157c4be8a370c8e) (w 0x10b440a86150426 0x1fdc02785f710de 0x21c42887290036 0x2c32027c0170046))) (q (q (w 0x2584086405583ca 0x3e409580550576 0x13c46d885b09ee 0x6c43787f703be) (w 0x5c04388510e52 0x2a14134404f8046 0x191c322820b059a 0x181c2da85cf11c2)) (q (w 0x7c437842d10de 0x2cbc42288f110de 0x1ca41a187c1009e 0x5c04388510036) (w 0xb3424840558046 0x42c00b897d04f6 0x21bc2168613018e 0x2a2c07f84fa8113)))) (q (q (q (w 0xc842f8888100b2 0x44c3c7876d083e 0x22441c88c704da 0x42c25c80550c3e) (w 0x1f044788845009e 0x214459787290686 0x8c00d8017010e 0x22606e802080ab)) (q (w 0x24ac1438bf90a22 0x1b4c1a889ad0246 0x149c23240a98df2 0x220400780f904ca) (w 0x27ec0f7857103c2 0x1ca427886f103e2 0x44205bc1e50716 0x5c23183d10cea))) (q (q (w 0x1ac14889c0817f 0x16b405085430642 0xfa424d80bf0b06 0x1f0400b89fb07d6) (w 0x8c46387290686 0x2dc531801b0716 0x112c00f80a91072 0x23c4422886f0b6a)) (q (w 0x2cbc39483430f82 0x15446d885b009e 0x5c04388510036 0x12b4631401f8046) (w 0x7f44d6886509e2 0x2cbc422804f06a2 0x7c437805510b6 0x8c00b808710a2))))))))) (q (q (q (q (q (q (q (q (w 0xc443fe40a98036 0x794089800f0642 0x2a441c88c70716 0x216c00f861f1442) (w 0x214400d805511b6 0x7e0118017010e 0x12542dc82630f61 0x174c05d8a0b0c8e)) (q (w 0x10b40cc830708b2 0x84c02787ad007a 0x8c00f88150c2a 0xf4c432405590de) (w 0xc5434984cb0cba 0x23841c38643084e 0x1ca42da8623127e 0x2054109804f0576))) (q (q (w 0x216c46d886f003e 0x5c043885100aa 0x11d2054c01b0046 0x55c040842b08da) (w 0x7042b18a2502a6 0x21940be80cb0e96 0x3840ce81171392 0xf41098087014a)) (q (w 0x2cdc1c3831f062e 0x2064378615002e 0x23541bb80090491 0x24b420f89c90da2) (w 0x9340408839118e 0x216c054803d0516 0x84c30a805511b6 0x42c00f82bb102a)))) (q (q (q (w 0x214400d8729009e 0x5c4378023010e 0x1ca41a187c08037 0x211423589e2803f) (w 0x13e18686748047 0x2a0202ac403002d 0x23e40c088450df2 0xba402e829f0c02)) (q (w 0x6c42883d905e2 0x10b413389810006 0x21bc00b83a90402 0x6c00c40818216) (w 0x2a0200cc86f0c26 0x289c00e83c30e66 0xa7c3ca87f70912 0x2041ec82e90e6a))) (q (q (w 0x83400c864310a2 0xea41338a3b0402 0xd244f6842d1302 0x5c036881b10de) (w 0x28a442840818036 0x1bd437c8590814b 0xfca054c01b002e 0x1bc432f84e50aaa)) (q (w 0x127c432844b0c92 0x268454182af0152 0x3342448cd911d6 0x13fc41c87f70032) (w 0x26041338a3b014a 0x206c0408613085a 0x5c437806d0036 0x21f44154019902a))))) (q (q (q (q (w 0x6440a801b10a2 0x139200cc01700da 0x216a040c9ff09d6 0xa9c54040198032) (w 0xf8422d83d8814b 0x6c486882b0eea 0x1efc3bd845a816f 0x2fe1dd834910de)) (q (w 0x32e1d581e707b1 0x32c1a480bf07d9 0x6c41587f71072 0x32e4618464817f) (w 0x1ca42a18497031d 0x32c3e189b081c3 0x6c27880e11186 0xd2405f83ed0c3e))) (q (q (w 0x20ac3fb80b71072 0x133205bc01b121a 0x16ac0cd87890882 0x77c0b5822701f2) (w 0x205439480b709ee 0x2de00b808710a2 0x2fe327866911f5 0x6c1ec81d3061d)) (q (w 0x38601188388197 0x14a073c3611675 0xb743d5405381e6 0x85c00d89a308b6) (w 0x25d4422410d90de 0xeec073871e8223 0x1e8c1ec883903b2 0x1fdc00d8017021a)))) (q (q (q (w 0x1f9c193410d816e 0x24044bb8c1705ee 0x85c356801b0c56 0x85c1b4886f0c2a) (w 0x1744fd412990de 0xf640ec8b3b0263 0x43409480c50f46 0x4363fb80b70036)) (q (w 0x20aa094c01b1219 0x6c0868151921a 0x14f418181c2821b 0x21bc47c849b0b62) (w 0x13dc07c80b704fa 0x6c394810d03be 0x2dc0a8886f1106 0x19c0fd40b78036))) (q (q (w 0x77c27b80b701ee 0x432033c729021a 0x19e04880670196 0x15205bc2ff122d) (w 0x34454d405580ce 0x23e459288fc8197 0x8044228815066a 0x34c44788ff076a)) (q (w 0x6c02a809d1072 0x85c541409d9056 0x346437861501a6 0x24ea04ec09d1056) (w 0x1d4c04e40f78cba 0x1c5a04ec0550036 0x67c08e87c715aa 0x129441c888b0e6a)))))) (q (q (q (q (q (w 0x1dd4110820d0d4e 0x2a0c1d5822d0986 0x1224309842d102a 0x21bc29785371056) (w 0x31c02a80170da6 0x21bc4bd809d0fee 0x3e604e87f7018e 0x20ac4da839708b5)) (q (w 0x3e443780c700aa 0x1d1207cc09d0fee 0x80413d86430136 0xf5443786131506) (w 0x31c02a801b01f2 0x216a04dc09d0fee 0x26e04d809d80ce 0x214404d801f1029))) (q (q (w 0x7e00b806700da 0x88425184a510d1 0x10b454184c3041a 0x21bc1ca84730c26) (w 0xcf428987f7019a 0x6c04d83d90e52 0x3e4066897a81f3 0xcf439485130fee)) (q (w 0xf6400f886f1056 0x1b4428809b0036 0x119a00fc01700ce 0x20ac1b0816d027e) (w 0x6c11c406787b2 0x3e643782170c2a 0x1e7c01b844714c9 0x14e450e8a611a66)))) (q (q (q (w 0x211439484bb1072 0x26c0ec801b07b2 0x1fdc00b86d31926 0xde437801f0c2a) (w 0x1ab443183a502d9 0x23e441c807b0c52 0xdc19e83e106c2 0x5c36987f71926)) (q (w 0xf64437801f0c2a 0xde04d81d90036 0x4b43c085b70149 0x5c439a8b010ba6) (w 0x2a0c06080d506ae 0x1854369842d0c5a 0x6fc41c86f903b2 0x26c1ec80170e52))) (q (q (w 0x6c3a9882b042e 0x296437801f006e 0x294086c5290ee1 0x21143a9882b042e) (w 0x21bc00f86150036 0x6c1ec87ab006e 0x2a0200fc0550136 0x5c52785470eca)) (q (w 0x7c04e40378036 0x1562b482ec803f 0xda204dc25311f9 0x25204ec34f0182) (w 0x21bc00f8019042e 0x16dc01b40958972 0x28f43ab81810eba 0x2c044958cad0146))))) (q (q (q (q (w 0x211423386f91572 0x74404a882b00ce 0x21bc30a801b0fee 0x5c41c80030da6) (w 0xde00f84b90032 0xcf41ec817911f1 0x19e25c801f0036 0xdc033810f1089)) (q (w 0x20e4369886f0c2a 0x7c25c8019002e 0xe045a7875e806f 0x1ec5dd837f01da) (w 0x215c51e884511f2 0x14cc0c380030196 0x6430a80170da6 0x2654437801f0972))) (q (q (w 0x7c00c80371072 0x80408640378972 0x317441581e31676 0x18540e889fb00ba) (w 0x21bc00f84b90032 0x19e00d83d9006e 0x25600b8a97003d 0x80464287d50e75)) (q (w 0x2ad41b88abf0e6a 0x1854649837b0176 0x6455c86f9006e 0x1b4c437801f0972) (w 0x81c56040a5802e 0x2940428967137a 0x6c1ec837b012a 0x211455c86151926)))) (q (q (q (w 0x1fdc07c882b07c2 0x6401b806700da 0x1b4c437801f0972 0x24e44354067802e) (w 0x110c2168af708a6 0x1c44432855509de 0x1be453980950e1e 0x1acc35c83e1108a)) (q (w 0x1b4c00d80711042 0x19c068882b002e 0x7c25c80190c2a 0x19c4ca803710de) (w 0x214400f84b90032 0xde00b84b900da 0x19e00f8ac5002d 0xf0c12989c514d9))) (q (q (w 0x229c1c281870886 0xdcc1a485290102 0x12b4376882b119e 0x20e4432890d09e6) (w 0x103401b81d110b6 0x5c369801b07b2 0x19c4378615003e 0x6400f40678fee)) (q (w 0x23a441f82188033 0x205443284f3095a 0x74400f80170006 0x1fdc03388390032) (w 0x1b601b885a80cf 0x5344828c0b1059 0x2cec0b68c8112d2 0xfa44fd83eb00ba))))))) (q (q (q (q (q (q (w 0x5ac1f0890d067a 0x1fdc00d83d903a2 0x23e2033c06700da 0x20f402dc33d00b6) (w 0x20cc0e88019121e 0xf6401b801f0fe2 0x285c41540198036 0x6400d8839121a)) (q (w 0x1acc040408580ce 0x112c0958b0d06e6 0x202441484f3095a 0x6c1ec801f002e) (w 0x13cc50f408183a2 0xc040834910ca 0x74404280571072 0x1b6c00d8037003e))) (q (q (w 0x1fdc0338019002e 0x24006824a8033 0x2cec0b68c81029a 0xfa44fd83eb00ba) (w 0xf84036890d067a 0x6c1ec81d102d6 0x3a006c7f70032 0x4fc03c88b9046a)) (q (w 0x39c0ba81c503aa 0x30a200cc3d906c2 0x6c40a801919be 0x1e4c58f86268033) (w 0x16e40f584430ba2 0x15544dd84ef0c26 0x1d5c2b780db01ba 0x151c527892b0f7a)))) (q (q (q (w 0x1bb400c88450df2 0x219425686d3006e 0x7c1a487bf0006 0x20e4094882b002e) (w 0x66006886f00da 0x218c15681dd01cd 0xcd41ec886f06c2 0x1d5c04440578036)) (q (w 0x5c4958123029e 0x21bc2da8037003e 0x218c15a8c2880cf 0x19c422836100ae) (w 0xcd400c85b50c0e 0x1b4c00d83d9102a 0x7c1a487bf0006 0x20e4094882b002e))) (q (q (w 0x66006886f00da 0x29c64284bf0105 0x1efc00c8615042e 0x20e4094882b0692) (w 0x5c43786d300da 0x5a00cc00d003e 0x1b9a02bc01f0eae 0xf6429289fb0846)) (q (w 0x197c38740678036 0x6429480668103 0x17cc0578ccc8107 0x16d430387030b9e) (w 0x1f7400280b91342 0x1f3c3bc87110c96 0xcd41bd872f08ba 0x21141a587bf0df2))))) (q (q (q (q (w 0x20ac02b886f07c2 0x205401b885b121a 0x5c369801f001a 0x30a2002c01b0032) (w 0xdc42d80670226 0x19e09882f080af 0x190c23888e10402 0x6c19a886f07b2)) (q (w 0x21421585ce810b 0x15c2da8613000a 0x2044378019102a 0xf8442286f900ae) (w 0x5c00c86d3102a 0x21cc3ea88d8800b 0x185400b808b0da6 0x229a00cc01f10de))) (q (q (w 0x15e43786a90152 0x103402b8b170031 0x5c10b80830da6 0xdc42d890d1056) (w 0x1430a800d0036 0x10ac22c401990de 0x21bc30a846d007a 0x15c3ab801880af)) (q (w 0x20ac00b82170da6 0x6c01b885b121a 0x7c4378005001a 0x274c22c40058122) (w 0x214200ccab9001b 0xdc00d885b02a2 0x21ac239859480af 0x5c296801b0fa6)))) (q (q (q (w 0x20600f8005035e 0x1652041c01b02a1 0x20429a85cf08d2 0xa5c12688fc8103) (w 0x202042c02f0c3e 0x181c3588bef0dea 0x205436980850b6a 0x1cd4100811b136a)) (q (w 0xdc29685090042 0x1efc1b4820d0e6e 0x45406e886f0692 0x31400f81af002e) (w 0x26d440a8335000a 0x1400d80c51072 0x8602b87f710de 0x8401bcc070029))) (q (q (w 0x15c002801f002e 0x7c20780148043 0x8401b8005002e 0x15c002801f002e) (w 0xde04180908043 0x10c1da83e31089 0x5c002886f0c26 0x5c00f800310ca)) (q (w 0xdc0108839102a 0x61c24980548087 0x21bc30a801b17ce 0x56c00b86d3003e) (w 0x283406780bd000a 0x10c437821711fe 0x214441c8005006e 0xd144828b848037)))))) (q (q (q (q (q (w 0x7e0b584f301f6 0x141f088831029 0x6c041816b10de 0x1603680910042) (w 0x160028087002d 0x15f455240178b96 0x19cc03a8cfd0892 0xfbc38c85fb0bf2)) (q (w 0x4142a285930ad6 0x6e00285bf0c36 0x338419e847d0d25 0x8600287290c36) (w 0x20aa01bcb270009 0x2112021c005113e 0x186c08280ef17fe 0x1d3c0024055874e))) (q (q (w 0x2194376805480af 0x1441c85bf0006 0xde41e4811080ab 0x143648a5910ca) (w 0x1430d8c1a80db 0x14f42a184650103 0x1441c86c900da 0x17d42ab406d80aa)) (q (w 0x2ffc0a486c708ca 0x20e002861b0b7e 0x11941998cfd1119 0x13c452c86df0142) (w 0x41439486c90dda 0x216002861b0b7e 0x219408883c90105 0x32fc30d8105010a)))) (q (q (q (w 0x1b41228231001e 0x20e42df86c900aa 0x15c00d800500ae 0x12021c82b0086) (w 0xd74450406d913e 0xc43283a717fe 0x18742f2843910a2 0x1411d86c90b7e)) (q (w 0x16408581b08107 0x1b2425988390106 0x21444c780050476 0x8c65a893480b3) (w 0x42c02c881500aa 0x8e03688511072 0x41438c83f50bf1 0x16fc364861b0b26))) (q (q (w 0x8c02ac0050a8a 0x22fa011c82b0086 0x23a447980f504d6 0x13cc0e881c9024a) (w 0x299c4594043800a 0x10c35f8cbf0892 0x18744a986c90dca 0x1202cc0050b7e)) (q (w 0xc1417240839646 0x5fc54985570cd2 0x186c55282450462 0x2cf427b80570b7e) (w 0x2112042c0050d92 0x1bb41e4808781de 0x21400188650106 0x20e42df861b0036))))) (q (q (q (q (w 0x226415800500ae 0x134435781371089 0x12b427986ed119e 0x1540018ae710ca) (w 0x20e4364889f010a 0x21440028057102a 0x8c41587f70112 0x21614c80048047)) (q (w 0x1b24044c4af1a35 0x1b240bd408b800a 0x148c2324091800a 0x21d44a480f311be) (w 0x186c0828ce10892 0x1449685bf0d92 0x2860ca8580812b 0x12052c671057d))) (q (q (w 0x1b2c00240a98d92 0x2e611d8004815f 0x1205dc6210009 0x142c00240bd99c2) (w 0x32e2e080048183 0x12068c5c30009 0x179c00240dd8bd2 0x3b62f0800481cf)) (q (w 0x1207ac5df0009 0x176c00240f98876 0x43e2ee8004821b 0x10da088c4390009) (w 0x8c40024113802e 0x46e1228004822b 0x1208ec23d0009 0x179400241238456)))) (q (q (q (w 0x4ae32680048253 0x12096c7b70009 0x2664002413192a6 0x5160a28004826f) (w 0x120a6c31b0009 0x3014002414f903a 0x54e5fd800482a3 0x120abcc4f0009)) (q (w 0x31cc002415990f2 0x57645f800482b7 0x120afcce50009 0x294c00241639786) (w 0x5d6121800482cf 0x120bcc9dd0009 0xb24002417b9836 0x5fe3f4800482fb))) (q (q (w 0x120c0c4ed0009 0x5c318418d9652 0x62e0c58004831f 0x120c8c3370009) (w 0x360400241958802 0x66634e8004832f 0x120cdc5870009 0x186c002419f9126)) (q (w 0x5860b080048363 0x120d9c82f0009 0x12cc00241b98b7e 0x70e4a680048383) (w 0x120e2ca5b0009 0x2b7400241c98cc2 0x73e2a780048397 0x120eaca6f0009)))))))) (q (q (q (q (q (w 0x7e400241dd8f36 0x78e552800483c3 0x120f2c4770009 0x2154002407f80fe) (w 0x6860d0800483cf 0x120f5cb9b0009 0x1f5c00241ed873e 0x7c6117800483df)) (q (w 0x120fac26f0009 0xb9c00241f98cb2 0x7f6499800483f7 0x120aac1550009) (w 0x2cb400242078bc6 0x83611b80048417 0x120d2c1a50009 0x233400241f383e6))) (q (q (w 0x85e37e80048427 0x1210cc9a90009 0xdf4002421d8fc2 0x38e0718004843f) (w 0x12110c8a50009 0x414002416982d2 0x5e00b8032820b 0x12019c73f0009)) (q (w 0x47c002413b8276 0x165d48004823f 0x36c1c7880106ed 0xf430c81af0232) (w 0x6e44c985fe8233 0xd1c23f4223925a 0x88c13981cd13f6 0x6c4007804d00d6)))) (q (q (q (w 0x3e408d8128839b 0x20405242238152 0x454138884303fe 0x1fdc08c8b2f039a) (w 0x7bc0e2892d0372 0x126402940a58362 0xf2408a8845001e 0x88c0528a4306ee)) (q (w 0x6e405481b1020a 0x1540e288150ca2 0xafa029c0231056 0x2040f186710112) (w 0x454138884303fe 0x6c449681b90152 0x2ffc4b6408980da 0x21465f88150066))) (q (q (w 0x1b408280890446 0x21440dc80a90362 0x8e011882b00a6 0x186401e8a270019) (w 0x109c41c87f7102a 0x7b407a82010042 0x2a40d880bd042e 0x522006c40d0372)) (q (w 0x6543634033879a 0x2ac43288450dda 0x8c0dc80a90006 0x101c4324053895e) (w 0x2a41b38b0901c2 0x2263fb88390692 0x3bc4228bff12b9 0x2a400188650dda))))) (q (q (q (w 0x2960d881b9020a 0xecc070c7ab1089 0x20e405280890756 0x1e2006c023001a) (w 0x299c023800f028e 0x20414a829d09ba 0x6e40d88131020a 0x82040c3430152)) (q (w 0x209a010c0a903da 0x41405e8cdf043e 0x2260dc80a90362 0x58c37688cf108a) (w 0xc43284f3095a 0x22dc0408814814b 0x78c0948053077e 0x8c1a481b90152))) (q (w 0x10c12340538362 0xd945ff83bf03d6 0xd6c05488cf108a 0x12b40b186ed0692) (w 0x294001886509e6 0x6c408280530402 0xe01180a50372 0x21c8390042))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,609132695986992818824632541237),(1,64382421026812024261976119),(2,124806784991399),(3,116560312934465),(5,130306959982688),(6,7859182270194111209574),(10,5608382208890720657437),(11,2150175605558628765356786620547097),(12,1416257950665812759756923715748026494056865800),(13,7859182270195184943206),(14,172883881101899265094417179093201991204889),(15,73752408055816910548443238),(16,959372830347886636),(17,14295023668),(21,108312969625746),(22,100616656592982),(24,53332018438169),(25,8080543201827068682268),(27,12617949228),(31,106111328157724),(32,4362575925),(33,64382421157430708784644140),(37,1153027620096704556),(39,1076488965278654567),(40,4685738737339830870029),(42,14295220326),(43,14295670953),(44,64382421098883911951056924),(45,524944914264615675227458076700),(46,79724055724060),(47,112709673787420),(48,507614962566603453970093580332),(49,8560109002101779136615),(50,4362510361),(51,584366036150295922824695873564),(52,918813498284212269),(53,918811848412078109),(54,12147540012),(55,14647097633482616487981),(56,6752188444346927456280),(59,116561118920801),(62,7859204788742070648872),(63,9002749754388605542440),(65,1540277),(66,134152700895334),(67,74357498213465674367156279),(68,74356797088572635792326700),(69,1108009767845667003),(70,436875553811865612),(71,66498041368794402024243228),(72,990909029164449889),(73,8781713156155114659981),(74,7896165830883900440620),(75,97318054699145),(77,30240126918697),(78,46732801245203),(79,9445804952208547610721),(80,1004422574073962593),(83,4685720721841541292048),(84,2007253),(85,38386973706857394091696156),(87,2007221),(88,77379370009135226016702560),(89,12952444979),(91,619026846056023980248130420764),(92,12148088997),(93,1908905),(94,1941548),(95,1153050708565344300),(96,127558516908076),(97,4362526773),(101,1925347),(104,1859747),(107,436895896656183325),(108,118780060956255684734894084),(110,129757942939812),(111,7120875587156192862236),(112,106115489333306),(113,100616656592998),(114,7121294492298537394231),(115,1099008066618687652),(116,47832447205407),(117,117110135595056),(118,1099008067021586596),(119,74357498213433237096063031),(120,527420491853323974008933629981),(122,1099008067021586628),(123,9445795929611163263020),(124,14295801989),(126,135801968255123),(128,7969961829223414095968),(130,127558517170381),(131,414379000178581529),(132,633890590004517199761728847968),(134,15637979301),(135,15906414757),(136,14295867589),(137,1459212463857246212),(138,12148056227),(140,609140250555727123469341794329),(141,12148056197),(142,11342749829),(143,90720648568885),(144,134153372082234),(145,11342749859),(147,972869888757645444),(148,1099005867595432100),(149,1941739),(150,11342512172),(151,9445602253386373496860),(153,12550856830),(154,584378427566128466333705273388),(155,12617949353),(156,1967616586453097136422905138454557),(157,8560307180277398274180),(158,102815008776220),(159,102814740275228),(160,120406926319644),(161,120409073868828),(162,1062973771169169572),(164,986391685037711405),(165,981886983952621597),(166,127556503502892),(167,77380255511403610034937900),(168,11342749842),(169,12617949347),(170,16577273900),(171,1112516665537757316),(172,1058449278337572908),(173,1941722),(174,792726454291021926),(175,128657491927237),(176,1044935730676441251),(178,1765464384605634593),(179,9003056067342853505156),(180,129206911541292),(181,106115154387097),(182,846764701211787292),(183,990879889287643164),(184,990895282853199900),(185,66499000622006984117682204),(186,846763600760578092),(187,1044941228704391337),(188,120960776315013),(189,134156191072420),(190,9003074085040837787852),(191,1108014715245314235),(192,13154721836),(193,869295343664537629),(195,572010485164466207),(196,35737819324452),(197,140751448383532),(198,1099008064605159587),(199,2007092),(200,99517614858376),(203,1482921),(204,14295670917),(205,138003474981051),(207,103365435244588),(208,12282306723),(209,106115422756892),(210,100617059328044),(212,247727119583649817),(213,184663529318678545),(216,1908838),(217,792726454291169382),(219,1067469668442710045),(220,1859686),(222,12953043002),(223,1153027619760209948),(224,1099008062793220198),(225,1071974920156921958),(227,9445804940662265593952),(228,127558181560484),(229,1482885),(231,12617949317),(232,106113677860892),(233,88520954478620),(234,100616656543846),(235,88520417607708),(236,106113677393948),(238,1044931881915850885),(239,106113677860960),(240,9003069556699111424102),(241,1044959372995371172),(242,9445831974905823641805),(243,134153036538002),(247,12953493548),(248,11074297900),(249,1153049061714428000),(250,9003056067343256150060),(252,1044952225296973868),(253,1153055660999024742),(254,1062973771168653356),(257,463903200232415267),(259,1062957275541192748),(261,12148056108),(262,11342749740),(264,3800295021800430108676),(265,135251675652198),(266,247727119315181573),(267,134151425277996),(268,134156190556324),(270,1153051260939149481),(272,9224471033375448555683),(274,3837386676579804274711),(275,995401631863611488),(276,14228119617),(287,117110135423004),(288,14228324417),(291,6641584561993418833965),(303,7084401005247810871325),(309,96218610196582),(310,100616656707686),(314,842265500503523454),(315,584360897698986167643012915244),(316,130307833151532),(323,571990141984677923),(326,3837197511650619736072),(336,409874299294556185),(341,7969817694243189366880),(345,9224444023324233981996),(348,121509792972828),(350,619040748924427585253526421549),(352,4787228078621724427730910991917100),(353,98960140623917),(355,8117522257819062239384),(361,972894630654509084),(366,106115556130860),(368,16376045629),(370,1071984269495500896),(372,8707709976289287110700),(373,8707655929794820931628),(376,8707709976288884260908),(378,1153050711652548704),(384,4685936897922592776233),(388,815235653717196865),(393,8117414171977224183836),(400,8707908144020015472736),(404,12215287927),(406,11879563308),(410,106114751733804),(412,11879653420),(413,106114751537196),(414,12953460780),(425,14228693133),(428,1360467971391342600104274465262375585578090500),(431,69825901371479),(432,869297541882413084),(433,238715522013962260),(437,265741517489152020),(452,8560081976654650449964),(454,25389656059906631154204676),(457,16577388670),(459,12953542710),(464,7969957310228610564232),(465,12913288357932669026327),(471,116556755902524),(476,64875145912358),(482,74356059173761597918330983),(485,106115557187628),(486,106115557187612),(489,60480052543575),(491,106115557138460),(492,106115556016156),(499,12953542782),(503,12953190526),(510,12282355838),(511,12282224766),(516,869295343597428765),(517,837769597927276671),(549,1630311),(550,2393586807652533845461565020774416),(551,1058467423098404961),(567,38387232132428803246161937),(575,6493974569610130817120),(577,5192915902912189920106092702777440),(588,7859137218253240934459),(589,14026940512),(590,114912656490593),(603,8559861263434839941145),(606,50583239335941),(611,3800322043399536713764),(614,120960776315076),(621,102266795630643),(625,633897239760490773286025486433),(634,119311441272928),(635,119311307055200),(636,119311374647393),(638,119311374155873),(639,119311239938145),(643,270245117116358661),(646,954832944353353757),(647,7895891080516546781208),(654,12281954362),(655,74355689883027574853107729),(669,6752233497389389824028),(673,121510330736736),(674,16576921702),(676,121510330736668),(677,995415378645057633),(678,121510262743069),(684,609140252142318315476933337235),(685,128657692295196),(688,869287645271605344),(690,17249034366),(693,17248559230),(695,61026586763311),(698,77380070989909778316116064),(699,122609975935072),(700,122609976205408),(702,122610245099646),(703,974901),(706,141300130111585),(713,16040050790),(715,122610379268192),(716,141302211256416),(720,609136625364836935446310461542),(725,9445732885817342558304),(726,9445732885816805687392),(728,9445723876418527690848),(733,65289927250955012343316576),(740,16040943742),(742,43985163067417),(757,9076622335366153789543),(758,16040452222),(764,9076870068534930620518),(765,9076870068534930358374),(766,127556637810790),(768,3691421718),(776,463901000940683289),(779,131403384602726),(783,15637749862),(808,117110941851676),(818,160630559239924339899699236533196367822872),(820,16040943718),(821,141300197212256),(823,1153027620029767833),(824,16040452198),(825,9445859000902036996222),(826,1076488965479981159),(848,100061397032985),(864,9076770979995400216723),(878,60480052191273),(880,468430991934390280),(882,9002970490149880463388),(884,16577650814),(886,16577650790),(889,17248010336),(900,8117553786866086928412),(906,382838407476650009),(908,16845996158),(914,869295345543938076),(915,5192876284598032018641036549873760),(916,17248559200),(920,216056316706820),(922,218255339962372),(925,217706389553168),(949,32439150157844),(954,869298094457823328),(957,58337570342590426596450308),(963,3837138964855463813125),(971,1098999269787607193),(974,3252549),(977,121510329843740),(980,238715522013962265),(983,584378427639960483573290598444),(993,15906586668),(1007,6752323574879898247233),(1023,3800277004653141557252),(1025,4848075321335953589904890414702695),(1033,11275149415),(1035,100067035111527),(1039,609131789255712062669834346549),(1040,134153372082220),(1055,134701919838310),(1056,59930363666440),(1059,117656267841633),(1060,531472589483319315),(1068,463922444504473638),(1072,50583239565331),(1094,1108014716520022118),(1102,53330676514845),(1108,1044928033423827089),(1110,105557210341421),(1111,56628540227625),(1115,270245118056177705),(1117,114911918612576),(1118,70125409069397757016703121),(1120,1098999269854716051),(1123,106115490046048),(1125,572010485164728352),(1127,7969961829219655180343),(1137,4686026990258655297556),(1141,47834460618772),(1142,124809067012292),(1144,102258675392541),(1146,9076897086833689804947),(1148,12953542800),(1150,3691421734),(1151,30240126828564),(1154,100616253915238),(1156,98960409075757),(1159,56628808704041),(1161,124809335472341),(1166,98962556592157),(1168,999917878962176150),(1169,609136625364764877852272533606),(1174,16577388646),(1176,571990141984718890),(1184,35738087759908),(1185,12953460894),(1192,1103500116877320288),(1194,29318849468125857821376516),(1201,32439150157865),(1203,22541666271252),(1207,56631157776466),(1208,869295336953585705),(1211,22542136057876),(1217,1062977069368344687),(1221,117659959025761),(1225,118209782268051),(1226,436895895850819609),(1229,50583374045204),(1230,436884902009765917),(1234,292766964148150304),(1235,12214247475),(1243,16624427273292065200537604),(1244,102816485244956),(1250,468427692258435089),(1254,292763116193030185),(1256,7674714813513627435144),(1259,213857293451268),(1260,32988905938979),(1261,531478088451285062),(1267,64383085240225610276610180),(1269,531472590490353686),(1273,436899197338689565),(1275,32989040255012),(1276,270246217769132073),(1277,12953510032),(1280,131400163344502),(1281,995412078834753689),(1282,824246703007883400),(1283,91817140215858),(1287,382838957366747165),(1290,7121294439514395549737),(1291,56628540252201),(1293,972883633726759057),(1297,9003002018649834012804),(1306,382838957232504857),(1311,382838957366747161),(1312,38385571713769896350449668),(1317,138003475005653),(1324,1098999269787607136),(1327,382830710089818117),(1328,38385571736285695195611140),(1339,436871705521192977),(1341,102258943959085),(1343,134153372082204),(1346,32039338390617948640468996),(1360,9002826316680641454088),(1365,53332421550100),(1366,12953510065),(1371,77379960377012525682901136),(1375,25993897523213369436422148),(1376,25692736069540179337207812),(1377,32439150026777),(1380,761200156045508710),(1384,35738154819625),(1387,37937178124293),(1389,7896026217644439642164),(1393,46734747738132),(1394,968369588738924640),(1395,436884901003075613),(1396,22542068949012),(1404,1783461189653897241),(1407,14228652184),(1409,1098996520873361436),(1420,74357719601438150637248614),(1421,954878033189175392),(1422,95668317397088),(1431,106115422920800),(1433,3837386685926659637270),(1437,990895282853085212),(1438,1098998719897084000),(1444,869298093518168160),(1448,12953510014),(1449,584362711161498060632718368812),(1450,1058448727910678691),(1457,12953509946),(1467,572010485164728400),(1471,436878303664775193),(1480,531476438915391558),(1501,16624242828372074685399044),(1515,32988905840659),(1519,16321753078515690612342788),(1521,436895897126084637),(1524,968391031162069145),(1537,4685968447862754517079),(1540,1044928033423917201),(1544,29139205824517),(1556,128657693253660),(1564,468427692124020744),(1567,999917328065290387),(1578,6235729168024661573778),(1594,46733271146515),(1600,121510733455388),(1631,117112149655684),(1640,247727119583649812),(1645,128657692196892),(1646,756640475553046560),(1651,382835108740366361),(1664,9224480056518695903379),(1666,103916399665180),(1668,79792941332622217113174020),(1679,8781713156152967176329),(1680,292766414929240105),(1719,6420228133959484252310),(1724,102258943893524),(1730,292758717542432797),(1734,292763115857453076),(1737,35737685008413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481076 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2a40d88b3d03c5 0x4342d040538372 0x1e8c16987970d7e 0x6e405480590dca) (w 0xefc1b2405989ee 0x80441c834900b2 0x20e4001804300a6 0x2142001c023001a)) (q (w 0xc3fb800d80ca 0x30c42840438046 0xe01180031072 0x1122029c50f0fdd) (w 0x19cc2fc815b0afa 0x6c40fd8719013e 0x15140dc856b0b26 0x214402180a900b3))) (q (q (w 0x2063fb802300ca 0x214404085610035 0x10c3fb802300ca 0xac2ac815e8037) (w 0x27c07a81f10cd2 0x6e40d88105042e 0x3a021c92d0152 0x242040c0a90ab2)) (q (w 0x109c00c409f81f2 0x22407a8201108a 0xf405481b1042e 0x660dc81fd0c32) (w 0x3fc61f80a10169 0x62040c4ad0102 0x6c0428815125a 0x1942bf80bd0152)))) (q (q (q (w 0x78423240198046 0x6c4082808b0113 0x2054050c963108a 0x2a40dc80850032) (w 0x8c1ad801b125a 0x1fdc011806510a2 0x6401088508033 0x28200cc02300ca)) (q (w 0x20541ad892d0372 0x6c00c80a9010a 0x6a00cc7f70046 0x194428801916a2) (w 0x2d8a00cc7f70046 0x8600c801b8932 0x1ca424d83470211 0x1cc0ed802109ee))) (q (q (w 0x64001801f13f6 0x82c1bb401f8152 0x2f402140218152 0xc2c28019012a) (w 0x165c34d4043803e 0x13a419687970b32 0x2f407d84ad0202 0x24b405481b1012a)) (q (w 0xc021801909ee 0x6607180188087 0x6e40d881050111 0x3484422808b0152) (w 0xd6c00c8851102a 0x24b400f80430046 0xe02a81b90006 0x6641188cf1049))))) (q (q (q (q (w 0x133c1d089e7024d 0x70200fc1790152 0x6c40be4023841a 0x10e001845f0372) (w 0xeac1ec8015031d 0x1961a982f080ab 0xc1068335040e 0x196032814c810b)) (q (w 0xda442d80cd0fed 0x6c419e80650402 0x6426d800300aa 0xefc00a401989fe) (w 0xd2410783688113 0x1fdc41c8815019a 0x541ec408b90b6 0x1c2404340958756))) (q (q (w 0x2cc51a80310756 0x20ac42d87f71072 0x6e44c586ed0362 0xc02d40318006) (w 0x15340d1805b87b2 0x10a050c0030062 0x28401885170032 0x41c43240198006)) (q (w 0x640298adb10b6 0x6601885290006 0x13fc49083e50205 0xcc4c580030087) (w 0xc428a85170a9a 0x20e2029c0030032 0x22c30f8087810e 0x262c37680531056)))) (q (q (q (w 0x6600181b90032 0x1dac42280330085 0x3340838865017a 0x64415885b0fee) (w 0x14a42a685170a2a 0x216a00cc0030062 0x1940b9820101ae 0xf2c00181b1067a)) (q (w 0x6c407740319056 0x10e41186ed0372 0x14e10381dd087d 0x14a021c0431049) (w 0x14e001861f066a 0x1bb40dc81b1010d 0x146c1b0816c810f 0xf2c0188a030a9a))) (q (q (w 0x262c00c8003010e 0x774564815c8063 0xefc5f140a18c3e 0x118c15e80dc814b) (w 0x5b41a981b10e0e 0x2940e883cd0286 0x35e001882b10b6 0x20e442280a50155)) (q (w 0x3d6001804310b6 0x64018898b01ae 0xd0c0504031817a 0x1ec5dd88fc8143) (w 0x5c4294818711f2 0x83c47f809d01aa 0xcc0a180a1102a 0x20ac05281d1079a)))))) (q (q (q (q (q (w 0xc07a885b1072 0x6600c80311316 0x20540668a77014d 0x1fdc41c882b0063) (w 0xc1e5808510b6 0x8c02a80848067 0x33453b8a608047 0x20e44228815042a)) (q (w 0x8c021885b0fee 0x643e180030066 0xce0e8805a8047 0xcc4f9809b0271) (w 0x216c41c882b102a 0xc1c883cb010a 0x118409a40238046 0x81c029829506a6))) (q (q (w 0xc30f820d066a 0x262c01180868067 0x207a011c0190f86 0x70400e86b909fe) (w 0x23fc55582010412 0x2940668a3f0116 0x216c3fb88391056 0x7600186ed0046)) (q (w 0x23e447e824d1151 0x1192029c61f0087 0x7dc44688f900be 0xd4c06e8027048e) (w 0xbc14640278006 0x271403c8bbb13a2 0x248c34a84430ce2 0x4f40c381c91286)))) (q (q (q (w 0x5b4294854b08f2 0xc0dc80271676 0x20541e681d11072 0x27406a86190362) (w 0x205410788b711fe 0x20ac052834900a6 0x64001885b1072 0x3d400e86ed0046)) (q (w 0x109c06e401d8046 0x640ad801c8047 0x2e40e040199316 0x3bc090401d815e) (w 0x20e405781b90362 0x664c586ed0032 0x2142013c00300ed 0xc00c80538452))) (q (q (w 0x164c50381c28033 0x156194882b0692 0x6e422485930bf1 0x6402a861f0a8a) (w 0xcf434940559072 0x164c0d8856b017a 0x16c4b181bc80b7 0x15400c882b102a)) (q (w 0x64057805880ab 0x9e013805580aa 0x1b40134059832e 0x34140a9827480b7) (w 0x1b6412683b9108a 0x164c0d885fa80bf 0x6402f85450372 0x6641c8059004e))))) (q (q (q (q (w 0x16c40a8ae710a1 0x6600c805900aa 0x2144013c041075d 0xf340cf40559056) (w 0x1ec2b789b680b3 0x82447c86010e1e 0x33447f88e30436 0x216c3fb805b9072)) (q (w 0x16400183291056 0x641e68b490032 0x3bc376882880b3 0x208c3f68825096e) (w 0xf640cf405f8372 0x1ec1d98a3e80f7 0x216c3fb8839108a 0x16430f800300be))) (q (q (w 0x1bb41098ae480bf 0x102c4a8844880f7 0x59c0ab826b0bf2 0x4bc33f83890366) (w 0x6e40198335041a 0x5ba019c61f0006 0x102c039819300d2 0x77403d84490bfa)) (q (w 0x1ca41a1822703e6 0x17c01981d90c3e 0xc02a801900b2 0x164c37984828067) (w 0x1c6202cc5450372 0x6e42c986f303ca 0xcc02cc0590d6a 0x12a019c0190c3e)))) (q (q (q (w 0x2804349404b8e52 0x6c4394833d017a 0x10bc06a88ea80bf 0x21647c884480f7) (w 0x17c34d86f90936 0x6c4394833d017a 0x38202fc3290032 0xd2450a88b70586)) (q (w 0x17c42d8839102a 0xcc00180191056 0x162019c00300aa 0xcc00c80598362) (w 0x10fc1e582c08067 0x2fc0cf883f06a6 0x53c0f980bd0302 0x187c00181b90e52))) (q (q (w 0x9c4288335041a 0xefc1b3405f8006 0x214405980d300be 0x9c019801910b6) (w 0x19202fc0031056 0x6c419e8065817a 0xda4043c2010006 0x34c1a48a1506c6)) (q (w 0x216c41c8851102a 0xcc001802700be 0xce00c80591056 0x64202fc3d7026d) (w 0xc1a1813b004a 0x2e40dc861f0252 0x1fc1d7408b815e 0x2e413e805f10a2))))))) (q (q (q (q (q (q (w 0x214202fc003015e 0x7402f808b036e 0x29fa00ec0330006 0x123c23a405f815e) (w 0xec21485371082 0xa1c52082a5150a 0x297c498839b00a2 0x211447883510df2)) (q (w 0xc42d8b2f0c32 0x2bc4108839102a 0x126c049403b80be 0xae42ad80690cd2) (w 0x524189816d02b6 0x54c0e7800f027e 0x3042868a7b03a6 0x2bfc1d783ab0362))) (q (q (w 0x6e400e803b10a2 0x16401980190006 0x54460440198032 0x9b430f89fb03aa) (w 0x339c1ec8086803b 0xd2c00e881512c6 0x20ac42d87f7108a 0x2144001801907c2)) (q (w 0x20aa00ec0030482 0x214400e80190812 0x2c6200ec0030482 0xce49681b90c2e) (w 0x504047844f0f5d 0x2f400784b5016a 0xf6402e833b02ea 0x49442284f912c6)))) (q (q (q (w 0x1cc038890507c2 0x216c4fd881500ea 0x640b5810b0006 0xee415801d03a2) (w 0x20543948971037d 0x64415803b02d6 0xee00c8b51003a 0x7400c81831055)) (q (w 0xc02a401d8076 0xe8c4f5403b803a 0x7403b805880a3 0x2bfa00ec03b0006) (w 0xee00e800300be 0xeac1eb83af10a1 0x74057800306ea 0x34042b2869880ab))) (q (q (w 0x281422480970132 0xcc2fc8079001e 0x1f7c29d85930362 0x15449681b910a2) (w 0xddc08a80e30396 0x6401d837507ae 0x216a019c01d015e 0x1cd201dc003132a)) (q (w 0x21145208287015a 0x1cec4638b2f0756 0x297c18b8ae9022e 0x186401e8aa10a3e) (w 0x1fdc40a80c70076 0x24b400181ef10b6 0xc57f8197015e 0xec5a88afe8077))))) (q (q (q (q (w 0xcc00c801d0006 0x1a6c47a815a8077 0x3cc50280990842 0xd1c09d8115001e) (w 0xc0dc80830362 0x76c0e580af125a 0xc029405593f6 0x97c1ba400380aa)) (q (w 0x1540368053815e 0x74019803b0006 0x5a413c40038032 0x1b142578cbf03fa) (w 0x119200cc0a909a6 0x12c40f3401d8196 0x1c5442240338152 0x205450b88388077))) (q (q (w 0x205202cc82b00ab 0x25c440a4069915e 0x2bc1bb406d82d6 0x1ce0f8818c80e3) (w 0x17440b8049052d 0x83417880f905d2 0xd0c1ec80bd0302 0x3243bd40758006)) (q (w 0x2343ff40798006 0xd9c10d82d705a2 0x1e403fc00311fe 0x2ec03a80ab108a) (w 0x20ac3fb8839134e 0x30443bd884480eb 0x541a481af076a 0x1d400188390fee)))) (q (q (q (w 0x233c04240159056 0x262c25684f31436 0x19200ac0151072 0x19619a820d0176) (w 0x205200ac01510b5 0x1640014075942e 0x1fdc5bf881480b3 0x5600a805880f3)) (q (w 0x3e402486751a3d 0x60409680bd0432 0x21600180a9041a 0x3fc23281410169) (w 0x27c2698111001e 0x86466d84ad0152 0xb0c1a583650402 0xf8442288650152))) (q (q (w 0x5dc042835f02c2 0x5ac41580bb0686 0x20ac0448003002a 0x2ec1a18177010a) (w 0x21642d801502d6 0x30fc00e85210169 0x3c088808101fe 0x12b4225809f0122)) (q (w 0x19a043c0030de2 0x19e05e833d03e2 0x740fe8081001d 0x19c04385491902) (w 0x25405e844b0de2 0x2a451140678006 0x219401e86e08103 0x51421387f70006)))))) (q (q (q (q (q (w 0x27c04080d103e2 0x5a045c4fd017a 0x276c33181a7091a 0x300c4658b770c4a) (w 0x336c01e84450dc2 0xc29486db10ca 0x2054033808b0fee 0x54042882b1026)) (q (w 0x21441580790006 0x258c0cd8844802f 0x2a40438221102a 0x19e00a84ad010a) (w 0x20544b1817f1089 0x19c2a48c8108ca 0x21400a84ad0de2 0x197c246844c80cf))) (q (q (w 0x300c23785cd0cc6 0x219410784450aba 0x204c03387f7102a 0x22400180850db6) (w 0x5400d882b002e 0xc43fb401590b6 0x12e404a80651072 0x269c066807e802f)) (q (w 0x20ac00b88390fee 0x18421f4017802a 0xa5401283cb0092 0x8340c08065025a) (w 0x2afa00dc0bb0686 0x218425e899b040a 0xb1c1a5852919ce 0x259c0ce83e1108a)))) (q (q (q (w 0x20540668ae912ee 0x5425c801b0fee 0x6e415801706f6 0x6c1f0803b0fed) (w 0x5e00b80151056 0x2f414a835316a5 0x2ec1a1820d0302 0x20ac25c80550006)) (q (w 0x264c007401b8006 0x1ebc13b817502b2 0x27ec1f483eb00ba 0xf8419e816b07b2) (w 0xed45f140258006 0x21941f08845004a 0x20ac00d80bd06be 0x6e0018015002e))) (q (q (w 0x211403a80bb0085 0x20ac41c80a50156 0x20ac00d806d0006 0xfc00ac017002a) (w 0x17b400288bc802f 0x7e434980ed093a 0x2a405d820d0316 0x15ac19e8079017a)) (q (w 0x5400b885b1056 0x2052002c01516a2 0x283c4ca83ab00ca 0x5c41587f71072) (w 0x545a880050972 0x30e42138090800b 0x8641088cdb0072 0xecc4fb82010436))))) (q (q (q (q (w 0x1fdc30683e7108a 0x5e001885b0152 0x5c40a820f0c21 0x1400a87f71072) (w 0x6f200bc0031056 0x5c3fb8a350586 0x1400a882b134e 0x1fdc0d48838802f)) (q (w 0x1400b882b0037 0x21144b18814800b 0x545a88004802f 0x138c2e48802800b) (w 0xc2b580bb0686 0x20ac41c89a700d2 0x160018015000a 0x9641c89f91029))) (q (q (w 0x1600a8b510009 0x56067821b06d5 0x4b2018c0a91605 0x109c2458459005e) (w 0x205439481810316 0xc002802f8c1a 0xbe01780028073 0x21141e6877500b5)) (q (w 0x1fdc42d80cd0ed6 0xc8201dc0030daa 0xfe00187270256 0x20ac40a80310075) (w 0x1dd2018c039000a 0x6c01dc729007e 0xc440a80050176 0x6e43280391056)))) (q (q (q (w 0x56c2328579156d 0x13d411380b10b56 0x5ac031804703e6 0x1ca40ef83430176) (w 0x6c43288150006 0x1a843fb401b800a 0x1405d803b1056 0xa5200dc01b102a)) (q (w 0x269c1b28201140e 0x2d240b583ab1072 0x20ac40a80bb0686 0x1400d80030daa) (w 0x1c3c24d80f68037 0x2f439483eb13f6 0xb740ce804a8063 0x1fdc0628ac312ee))) (q (q (w 0xf6402540399056 0x20aa01cc03903b2 0xee002803901be 0xe401d87a91055) (w 0xa01cc0050fee 0x1be4018403b942e 0xec41c83e1108a 0xe5a018c0030daa)) (q (w 0xc413e80170076 0x5e002801b1056 0x87434c800b0ae9 0xd0c33583ef0936) (w 0xe440a800b8176 0x6e002801703b2 0x3140178cd11071 0x143fb882b0072)))))))) (q (q (q (q (q (q (w 0x5c5a8401b8036 0x8941c0401b8036 0x183436a84451666 0x77c005402f8006) (w 0x13d40e384e48017 0xbc43285770dd2 0xc12b86dd0cba 0x2c40a8839005f)) (q (w 0x5c001866b0896 0x5c5a880050036 0x2e0288b90800b 0x1400bc1971029) (w 0xde401584d28037 0x1e8c18981530066 0x20c002402b815e 0x1413e80e48063))) (q (q (w 0x20e400d80310006 0xc60cb80048037 0x5a019c05f0009 0x6c05786f10232) (w 0xcc3fb8847000a 0xf141bb40398006 0x1405786f101f6 0x211c001801b0072)) (q (w 0x2d4400d40398006 0x11fa01cc0390077 0x231c4fd841d083e 0xfe03580390036) (w 0x22ec086810f0d35 0x2bc1bb803909a6 0x12021c01b000a 0x146c2d640478332)))) (q (q (q (w 0x2d445d814b0a42 0x17ac07986bf01fa 0x12e556801a8093 0x12c0218543007d) (w 0x2bc1bb8115197e 0x1ca4002865103de 0x11c018804d0072 0x2b8c1808358807f)) (q (w 0x45c0d582a11582 0xf41018a5f15d2 0x211440a80c70df2 0x2cbc018885b0756) (w 0x7bc1bd8725118e 0xe43fb80050036 0xc601d8003007e 0xddc08a8049001d))) (q (q (w 0x6c0b581cb015e 0x1433781df0066 0xc01880390e52 0x14006882a800b) (w 0x14428400d8fee 0xc60cb800c8037 0x45408d81d7016d 0x26e40cd8d050056)) (q (w 0xce33280028057 0x5a01cc23f0019 0xb84006801b134a 0x6ec01dc00d015e) (w 0xfe3fb80390036 0x10e01f889d0035 0x3402183ab006d 0x2b9c0188814806f))))) (q (q (q (q (w 0xc600d803f006e 0x1b8422b84690225 0x2b4457c879d0f0e 0xc74222860d0076) (w 0x2054001803d0036 0x296453d8865032e 0x2bc3d180390056 0x6c01884b9001a)) (q (w 0xc6010800c8057 0x6b466e80570019 0x6c0158031077a 0x90400d400d8fee) (w 0xae085800d801a 0x16cc245898307a5 0x83421380ed08a6 0x2f405d83390302))) (q (q (w 0xc600184450c1a 0x1154684821b0a0d 0x1e5c43240378056 0x8340bd8c290062) (w 0x3405488150176 0x86c42489548073 0x4cc42289410ed6 0x20e403e844506be)) (q (w 0x112c36a882b0186 0x34001801b0072 0x219427980008073 0x3b4088801d0062) (w 0x2ec0aa8181041a 0x2f4054882b102a 0xc00680050896 0x211400a89548003)))) (q (q (q (w 0x20e403e835f0266 0x20ac2258bd70186 0xe4000801b077a 0x1052000c00d0006) (w 0x1cc00c40158082 0xa041c640198152 0x11542c5803510b2 0xc015844508a6)) (q (w 0x80406580e6803b 0x2b5c00c838d19b6 0x219400a801d084e 0x2764019883917d2) (w 0x2a425c882b0082 0x112c000860f0daa 0x2474001800d0056 0x59200ac01b017a))) (q (q (w 0xd3c12a801301b2 0x27346c68289051e 0x20ac020820f0836 0x5418e860f0972) (w 0xc01580010036 0x400d801515ce 0x2009c23f0003 0x400b831d01d6)) (q (w 0x2009c01b0026 0x21440da8d850042 0x400b80050026 0x78c0af88ec8003) (w 0x2a459e84f70432 0x4e05d800d0002 0x2a44608a59003d 0x56006800109ee)))))) (q (q (q (q (q (w 0xb9200cc1890035 0x20e415583310cda 0x133c268815f0032 0x48c08e882b197e) (w 0x13dc05d80130402 0x3400080a9167a 0x1a1c2d84013902a 0x7d41598b1d0d0a)) (q (w 0x427b80a9034a 0x211200cc00d0256 0xd2c126811f16aa 0x83c18e88b70512) (w 0x20ac02080150032 0x1334489800f02be 0x13dc46081791496 0x9f40548b3d0036))) (q (q (w 0xc00080130c1e 0x364c4154015801a 0x400d80150f46 0x5600b80138026) (w 0x6c00980010611 0x4540404017801a 0x3c40e583770f46 0x5c379844b005e)) (q (w 0x4c00084f70152 0xc002800d002a 0x1da009c85b0003 0xa5a00ac0050002) (w 0x834022802916a6 0x13a00bc00d0006 0xd4c21f82eb08c2 0x1a5437980010006)))) (q (q (q (w 0x5400b8b1b0316 0x2ec10683390302 0x20aa00bc001017a 0x5c02c4019804e) (w 0x6841c4800e802f 0x7600680bb0672 0x16ea00cc0010031 0x2f7a00fc00d09ea)) (q (w 0x27ac63a8021830a 0x128422289d912de 0x20ac020881510ca 0x442258019003e) (w 0x541bd86d5001e 0xac00d8017003a 0x8200ec0030026 0x27ac63a802180f6))) (q (q (w 0x2194250844512de 0x20ac020844b003e 0x6c00e81e90032 0x5c1bd86d5002a) (w 0x5600180130056 0x15dc17a855b0b55 0x340e986f309ea 0x14040ad80dc803b)) (q (w 0x2e01b800b084e 0x1d0400e8865088a 0x1bc63a87c713ae 0x4408e89f70412) (w 0x3c3068a0f0692 0x9c45686d51072 0xc00980bb04fa 0x8a008c0050002))))) (q (q (q (q (w 0x1d04280803702b6 0x25bc3e389d70ada 0x31d4250844501d2 0x7410d886500de) (w 0xd243068a0f13ee 0x440f481231072 0x9c456827d0176 0x1400080130006)) (q (w 0x22b400d8007004a 0x400280151056 0x2c7406d8c548023 0x68422283fd13d6) (w 0x24241d786d5005a 0xc009800d000e 0xd2c28e401d8002 0x20ac011c815116e))) (q (q (w 0x6c48483af003a 0x4600080150022 0x62a00ac1331af1 0x7600081811636) (w 0x3427a86e90d81 0x1d043e2800a804f 0x82410d89d70e62 0x183422283650402)) (q (w 0x9c41c88650692 0x1b5413e80bb0896 0xc00983af0146 0x242441580250002) (w 0x6c0038011002e 0x844f5400b8002 0x1284222896f13b2 0x7c020881510ca)))) (q (q (q (w 0x1bcc00e844b1056 0x28c00486d50032 0xdec00d80070022 0xc009802b0016) (w 0xffc6b740098002 0x5406983fd03a6 0xebc0118013001a 0x3cc00489091056)) (q (w 0x4400d80070016 0xa003c001001a 0x41d740098896 0x4626380028017) (w 0x4e00685eb0005 0x1432001c90f0005 0x1402940018002 0x36017800c800b))) (q (q (w 0x1c200ac197000d 0x20e200bc0070416 0xde410088150022 0x5400b80af1a0a) (w 0x20e2008c01b000e 0x4440a88450006 0x4c0074003802a 0x4541d5800b0726)) (q (w 0xc0e5837706ea 0x5400380af0036 0x1bcc004800c8007 0x20541de831d133a) (w 0xc00d8001002a 0x1441c4009802e 0xc00d80010012 0x17000e))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h56 h58 h60 h62 h64 h74 h89 h92 h95 h100 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u36 := (R (R (R Z4112 u62 62) u100 100) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u120 := (R (R (R Z4163 u56 56) u62 62) u126 126)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2481076 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3971,(R u1 Z5 1),(R u1 Z5 1)⟩,Z864,(R u95 Z1600 95),Z2645⟩,⟨(R u7 Z339 7),Z973,(R u101 Z1938 101),(R u120 Z2888 120)⟩,⟨Z538,(R (R Z1151 u31 31) u151 151),Z2276,(R u121 Z3143 121)⟩,⟨(R u7 Z716 7),(R (R (R Z1363 u28 28) u31 31) u155 155),(R Z2432 u103 103),Z3521⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4015 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,Z884,(R u95 Z1636 95),(R u120 Z2686 120)⟩,⟨Z386,Z1025,(R u57 Z2067 57),(R u57 Z2921 57)⟩,⟨(R (R Z593 u74 74) u92 92),Z1196,(R u101 Z2317 101),Z3258⟩,⟨Z761,(R (R Z1473 u31 31) u157 157),Z2475,Z3651⟩⟩,⟨⟨⟨Z178,Z4058,Z178,Z178⟩,Z908,(R (R Z1761 u97 97) u100 100),Z2748⟩,⟨Z450,(R Z1075 u69 69),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨Z632,Z1225,Z2362,Z3351⟩,⟨Z782,(R Z1523 u62 62),(R u121 Z2519 121),Z3746⟩⟩,⟨⟨⟨Z289,Z4141,Z289,Z289⟩,(R Z940 u3 3),(R u101 Z1892 101),Z2821⟩,⟨Z499,Z1108,(R (R Z2194 u44 44) u171 171),(R u57 Z3013 57)⟩,⟨Z680,Z1296,Z2392,Z3425⟩,⟨Z804,(R u95 Z1580 95),Z2589,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3981,(R u65 Z21 65),(R u65 Z21 65)⟩,Z869,(R u95 Z1604 95),(R u36 Z2650 36)⟩,⟨(R u7 Z343 7),(R (R Z992 u28 28) u148 148),Z1957,(R u120 Z2897 120)⟩,⟨(R Z545 u67 67),(R u71 Z1167 71),(R u37 Z2285 37),Z3211⟩,⟨(R u71 Z733 71),(R u95 Z1384 95),Z2439,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4026,(R u65 Z68 65),(R u65 Z68 65)⟩,Z892,(R u36 Z1723 36),(R u37 Z2710 37)⟩,⟨(R u1 Z396 1),(R Z1049 u5 5),(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨(R Z597 u92 92),Z1209,Z2329,(R u120 Z3310 120)⟩,⟨Z768,(R Z1498 u89 89),Z2482,Z3666⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z4070,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,Z913,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R Z2776 u56 56)⟩,⟨Z454,Z1080,Z2155,(R u121 Z2980 121)⟩,⟨Z644,(R u57 Z1239 57),Z2373,Z3382⟩,⟨Z790,Z1527,(R u121 Z2532 121),Z3754⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4147,(R Z296 u69 69),(R Z296 u69 69)⟩,Z948,(R u37 Z1906 37),(R u120 Z2833 120)⟩,⟨Z512,Z1124,Z2219,(R u121 Z3037 121)⟩,⟨Z694,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2401,Z3446⟩,⟨Z811,(R u95 Z1584 95),Z2593,Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,Z3993,Z35,Z35⟩,Z876,(R (R (R Z1627 u28 28) u31 31) u160 160),(R u36 Z2657 36)⟩,⟨(R u71 Z362 71),Z1012,Z2026,(R u120 Z2906 120)⟩,⟨Z551,(R u71 Z1174 71),(R u37 Z2294 37),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨(R u71 Z742 71),Z1447,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3598⟩⟩,⟨⟨⟨Z155,Z4035,Z155,Z155⟩,Z899,(R u36 Z1728 36),(R u37 Z2719 37)⟩,⟨(R Z410 u137 137),Z1054,(R u121 Z2100 121),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z605,(R u120 Z1215 120),Z2340,Z3319⟩,⟨Z772,Z1503,Z2487,Z3690⟩⟩,⟨⟨⟨Z261,(R (R Z4077 u62 62) u126 126),Z261,Z261⟩,Z921,(R u36 Z1831 36),Z2786⟩,⟨Z458,Z1087,(R Z2167 u74 74),Z2999⟩,⟨Z653,(R u57 Z1248 57),(R Z2380 u126 126),Z3388⟩,⟨Z796,Z1532,(R (R Z2563 u58 58) u178 178),Z3813⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4157,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z958,(R u37 Z1911 37),(R u120 Z2839 120)⟩,⟨Z520,Z1128,Z2250,(R u121 Z3041 121)⟩,⟨(R Z701 u74 74),(R (R (R Z1335 u74 74) u89 89) u92 92),Z2409,Z3475⟩,⟨(R u1 Z825 1),(R u95 Z1589 95),(R Z2616 u179 179),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4001,(R u1 Z43 1),(R u1 Z43 1)⟩,Z880,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u60 (R u36 Z2667 36) 60)⟩,⟨(R u71 Z367 71),(R Z1020 u92 92),(R u120 Z2053 120),(R u120 Z2910 120)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1184,(R u101 Z2310 101),(R u95 Z3241 95)⟩,⟨(R u71 Z749 71),(R (R Z1469 u31 31) u157 157),Z2464,Z3604⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4048 u62 62) u126 126),(R u36 Z159 36),(R u36 Z159 36)⟩,Z904,Z1755,(R u101 Z2734 101)⟩,⟨Z443,Z1067,Z2117,(R u121 Z2933 121)⟩,⟨(R Z625 u5 5),(R u120 Z1221 120),(R Z2353 u62 62),Z3324⟩,⟨Z776,Z1511,(R u57 Z2497 57),Z3706⟩⟩,⟨⟨⟨Z284,Z4135,Z284,Z284⟩,Z928,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2798⟩,⟨Z462,Z1094,Z2183,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z668,(R u57 Z1254 57),Z2385,Z3415⟩,⟨Z800,Z1540,Z2580,Z3820⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z968 u67 67),(R u101 Z1933 101),Z2850⟩,⟨Z526,(R u7 Z1139 7),(R (R Z2270 u100 100) u124 124),(R u57 Z3118 57)⟩,⟨Z705,(R (R Z1339 u74 74) u89 89),Z2415,Z3505⟩,⟨(R u65 Z843 65),(R u95 Z1594 95),Z2641,Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3972,(R u1 Z6 1),(R u1 Z6 1)⟩,Z865,(R u95 Z1601 95),Z2646⟩,⟨(R u7 Z340 7),Z976,(R u101 Z1939 101),(R u120 Z2889 120)⟩,⟨(R Z540 u67 67),(R u71 Z1158 71),(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨(R u7 Z720 7),(R (R (R Z1364 u28 28) u31 31) u155 155),(R Z2434 u103 103),Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4017,(R u65 Z64 65),(R u65 Z64 65)⟩,Z885,(R u95 Z1642 95),(R (R Z2697 u100 100) u124 124)⟩,⟨Z387,Z1028,(R u57 Z2070 57),(R u57 Z2922 57)⟩,⟨(R Z594 u74 74),Z1199,(R u101 Z2320 101),(R u120 Z3298 120)⟩,⟨Z762,(R u95 Z1475 95),Z2476,Z3661⟩⟩,⟨⟨⟨Z179,Z4060,Z179,Z179⟩,Z909,Z1765,Z2753⟩,⟨Z451,Z1076,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨Z635,(R u120 Z1226 120),Z2366,Z3352⟩,⟨Z785,(R Z1524 u62 62),(R u121 Z2523 121),Z3750⟩⟩,⟨⟨⟨Z290,Z4142,Z290,Z290⟩,(R Z943 u3 3),(R u101 Z1901 101),Z2824⟩,⟨Z500,Z1120,(R (R Z2195 u44 44) u171 171),(R u57 Z3014 57)⟩,⟨Z681,Z1305,Z2394,Z3427⟩,⟨Z805,(R u95 Z1581 95),Z2590,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3982,(R u65 Z22 65),(R u65 Z22 65)⟩,Z871,(R u95 Z1605 95),Z2651⟩,⟨(R u7 Z344 7),(R (R Z994 u28 28) u148 148),Z2011,(R u120 Z2898 120)⟩,⟨Z546,(R u95 (R u71 Z1169 71) 95),(R u37 Z2287 37),Z3225⟩,⟨(R u71 Z736 71),(R u95 Z1386 95),Z2444,Z3548⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4032 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,Z894,(R u36 Z1724 36),(R u37 Z2712 37)⟩,⟨(R u1 Z398 1),Z1050,(R Z2086 u33 33),(R u57 Z2926 57)⟩,⟨(R (R Z598 u74 74) u92 92),Z1210,Z2330,(R (R Z3313 u124 124) u126 126)⟩,⟨Z769,Z1500,Z2484,Z3668⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z4071,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,Z914,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R Z2777 u56 56) u62 62)⟩,⟨Z455,Z1081,Z2164,(R u121 Z2981 121)⟩,⟨(R Z649 u69 69),(R u57 Z1242 57),(R Z2376 u126 126),Z3384⟩,⟨Z791,Z1528,Z2541,Z3756⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4148,(R Z298 u69 69),(R Z298 u69 69)⟩,Z950,(R u37 Z1907 37),(R u120 Z2834 120)⟩,⟨(R Z514 u3 3),Z1125,Z2220,(R u121 Z3038 121)⟩,⟨Z698,(R (R Z1313 u58 58) u154 154),(R Z2404 u39 39),Z3449⟩,⟨(R u1 Z814 1),(R u95 Z1585 95),Z2594,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3994,(R u1 Z37 1),(R u1 Z37 1)⟩,Z877,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R u60 (R u36 Z2661 36) 60)⟩,⟨(R u71 Z363 71),(R Z1017 u92 92),(R u36 Z2029 36),(R u120 Z2907 120)⟩,⟨Z557,(R u95 (R u71 Z1175 71) 95),(R Z2299 u173 173),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨(R u95 (R u71 Z745 71) 95),Z1456,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3599⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4041,(R u36 Z156 36),(R u36 Z156 36)⟩,Z901,Z1729,(R Z2722 u181 181)⟩,⟨(R u65 Z424 65),Z1056,(R u121 Z2102 121),(R u121 Z2930 121)⟩,⟨Z609,(R u120 Z1217 120),Z2342,Z3321⟩,⟨Z773,Z1505,Z2488,Z3691⟩⟩,⟨⟨⟨Z264,Z4132,Z264,Z264⟩,Z922,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2791 120)⟩,⟨Z459,Z1089,(R Z2168 u74 74),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z663,(R u57 Z1250 57),(R Z2381 u126 126),Z3390⟩,⟨Z797,Z1534,(R (R Z2565 u58 58) u178 178),Z3816⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4160 u62 62) u126 126),(R u71 Z320 71),(R u71 Z320 71)⟩,Z961,(R u37 Z1913 37),(R u120 Z2841 120)⟩,⟨Z522,Z1129,Z2253,Z3105⟩,⟨Z702,(R (R Z1336 u89 89) u92 92),Z2411,Z3488⟩,⟨(R u1 Z830 1),(R u95 Z1590 95),(R Z2618 u179 179),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4002,(R u1 Z44 1),(R u1 Z44 1)⟩,Z881,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2674 120)⟩,⟨(R u71 Z368 71),(R Z1021 u92 92),(R u120 Z2057 120),(R u120 Z2911 120)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1187,(R u101 Z2311 101),(R u95 Z3253 95)⟩,⟨(R u95 (R u71 Z751 71) 95),(R (R Z1470 u31 31) u157 157),Z2465,Z3613⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4049,(R u36 Z160 36),(R u36 Z160 36)⟩,Z905,Z1758,(R u101 Z2736 101)⟩,⟨Z444,(R Z1070 u69 69),Z2126,(R u121 Z2935 121)⟩,⟨Z626,Z1222,(R Z2354 u62 62),Z3325⟩,⟨Z777,Z1512,(R u57 Z2499 57),Z3742⟩⟩,⟨⟨⟨Z285,(R (R Z4138 u62 62) u126 126),Z285,Z285⟩,Z932,(R u37 Z1885 37),(R Z2804 u126 126)⟩,⟨Z493,(R Z1097 u150 150),Z2188,(R u57 Z3010 57)⟩,⟨Z671,Z1288,Z2386,Z3417⟩,⟨Z801,Z1543,Z2583,Z3821⟩⟩,⟨⟨Z334,(R Z969 u67 67),(R u101 Z1934 101),(R Z2858 u103 103)⟩,⟨Z529,(R u7 Z1141 7),(R (R Z2273 u100 100) u124 124),(R u57 Z3123 57)⟩,⟨(R u7 Z707 7),Z1341,Z2418,Z3506⟩,⟨(R u65 Z847 65),(R u95 Z1595 95),Z2642,Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3978 u62 62) u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,Z866,(R u95 Z1602 95),Z2647⟩,⟨(R u7 Z341 7),Z982,(R u101 Z1940 101),(R u120 Z2890 120)⟩,⟨(R Z541 u67 67),(R u71 Z1161 71),(R u37 Z2281 37),(R u121 Z3149 121)⟩,⟨(R u7 Z723 7),(R (R Z1365 u28 28) u155 155),Z2435,Z3525⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4018,(R u65 Z65 65),(R u65 Z65 65)⟩,Z887,(R Z1658 u92 92),Z2700⟩,⟨(R u1 Z389 1),Z1032,(R u57 Z2074 57),(R u57 Z2923 57)⟩,⟨(R (R Z595 u74 74) u92 92),(R Z1205 u56 56),(R u101 Z2322 101),(R u120 Z3299 120)⟩,⟨Z764,(R u95 Z1487 95),Z2477,Z3663⟩⟩,⟨⟨⟨Z181,(R (R Z4063 u62 62) u126 126),Z181,Z181⟩,Z910,(R u36 Z1773 36),Z2760⟩,⟨Z452,Z1077,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨Z637,(R u120 Z1227 120),Z2368,Z3353⟩,⟨Z787,(R Z1525 u62 62),(R u121 Z2525 121),Z3752⟩⟩,⟨⟨⟨Z293,(R (R Z4145 u62 62) u126 126),Z293,Z293⟩,Z945,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z2829 u39 39) u56 56)⟩,⟨Z503,Z1121,Z2217,(R u57 Z3015 57)⟩,⟨Z687,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2395,Z3443⟩,⟨Z808,(R u95 Z1582 95),Z2591,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3990,(R u65 Z31 65),(R u65 Z31 65)⟩,Z873,Z1606,(R u60 (R u36 Z2655 36) 60)⟩,⟨(R Z360 u136 136),(R (R Z995 u28 28) u148 148),(R u36 Z2022 36),(R u120 Z2901 120)⟩,⟨Z547,(R u71 Z1171 71),(R u37 Z2290 37),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u95 (R u71 Z739 71) 95),Z1387,Z2450,Z3550⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4033,(R Z87 u74 74),(R Z87 u74 74)⟩,Z895,(R u36 Z1726 36),(R u37 Z2714 37)⟩,⟨(R u1 Z401 1),Z1051,(R u121 Z2093 121),(R u57 Z2927 57)⟩,⟨Z599,(R u120 Z1212 120),Z2333,Z3317⟩,⟨Z770,Z1501,Z2485,Z3670⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z4073,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,Z917,(R u36 Z1819 36),(R u120 Z2780 120)⟩,⟨Z456,Z1083,(R Z2165 u74 74),(R u121 Z2982 121)⟩,⟨(R Z651 u69 69),(R u57 Z1244 57),(R Z2378 u126 126),Z3385⟩,⟨Z794,Z1529,Z2551,Z3757⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4151 u62 62) u126 126),(R u7 Z305 7),(R u7 Z305 7)⟩,Z952,(R u37 Z1908 37),(R u120 Z2836 120)⟩,⟨(R Z515 u3 3),Z1126,Z2221,(R u121 Z3039 121)⟩,⟨(R Z699 u74 74),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2406 u39 39),Z3469⟩,⟨(R u1 Z817 1),(R u95 Z1586 95),Z2613,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3997 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,Z878,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R u60 Z2662 60)⟩,⟨(R u71 Z365 71),(R Z1018 u92 92),(R (R Z2035 u39 39) u56 56),(R u120 Z2908 120)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1182,(R u101 Z2304 101),(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨(R u71 Z746 71),Z1457,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3601⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4042,(R u36 Z157 36),(R u36 Z157 36)⟩,Z902,Z1732,(R u101 Z2729 101)⟩,⟨(R (R Z436 u74 74) u89 89),Z1058,(R u121 Z2106 121),(R u121 Z2931 121)⟩,⟨(R Z621 u5 5),Z1219,Z2344,Z3322⟩,⟨Z774,Z1506,(R u57 Z2490 57),Z3701⟩⟩,⟨⟨⟨Z267,Z4133,Z267,Z267⟩,Z924,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2792 120)⟩,⟨Z460,Z1091,(R Z2169 u74 74),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z664,(R u57 Z1251 57),Z2382,Z3412⟩,⟨Z798,Z1537,(R (R Z2567 u58 58) u178 178),Z3817⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4161,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z964 u67 67),(R Z1931 u166 166),Z2843⟩,⟨Z523,(R u7 Z1132 7),Z2256,(R u57 Z3116 57)⟩,⟨(R Z703 u74 74),(R (R (R Z1337 u74 74) u89 89) u92 92),Z2412,Z3500⟩,⟨(R Z833 u145 145),(R u95 Z1591 95),Z2629,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,Z882,(R u95 Z1634 95),Z2677⟩,⟨(R u71 Z369 71),(R Z1022 u92 92),(R (R Z2059 u100 100) u103 103),(R u57 Z2919 57)⟩,⟨Z579,Z1193,(R u101 Z2313 101),(R u95 Z3255 95)⟩,⟨Z758,(R (R Z1471 u31 31) u157 157),Z2466,Z3635⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4056,(R u36 Z161 36),(R u36 Z161 36)⟩,Z906,(R (R Z1759 u97 97) u100 100),(R u101 Z2742 101)⟩,⟨Z446,(R Z1072 u69 69),Z2135,(R u121 Z2936 121)⟩,⟨Z628,(R u120 Z1223 120),Z2356,Z3327⟩,⟨Z778,Z1514,(R u57 Z2503 57),Z3743⟩⟩,⟨⟨⟨Z287,Z4139,Z287,Z287⟩,Z935,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2806⟩,⟨Z496,(R Z1100 u150 150),(R (R Z2191 u44 44) u171 171),(R u57 Z3011 57)⟩,⟨(R Z673 u142 142),Z1293,Z2388,Z3420⟩,⟨Z802,(R Z1550 u126 126),Z2586,Z3822⟩⟩,⟨⟨(R u7 Z336 7),Z970,(R u101 Z1936 101),(R u120 Z2886 120)⟩,⟨Z531,(R u7 Z1145 7),(R (R Z2274 u100 100) u124 124),(R u57 Z3124 57)⟩,⟨(R u7 Z710 7),Z1355,Z2420,Z3517⟩,⟨(R u65 Z849 65),(R u95 Z1597 95),Z2643,Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3979,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z868,(R u95 Z1603 95),(R u60 Z2649 60)⟩,⟨(R u7 Z342 7),(R (R Z991 u28 28) u148 148),(R u101 Z1941 101),(R u120 Z2891 120)⟩,⟨(R Z544 u67 67),(R u95 (R u71 Z1163 71) 95),(R u37 Z2284 37),(R u121 Z3150 121)⟩,⟨(R (R Z728 u31 31) u143 143),(R (R (R Z1366 u28 28) u31 31) u155 155),Z2437,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4025,(R u65 Z67 65),(R u65 Z67 65)⟩,Z891,Z1712,(R u37 Z2703 37)⟩,⟨(R u1 Z392 1),(R Z1046 u5 5),(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨(R (R Z596 u74 74) u92 92),(R Z1206 u56 56),Z2325,Z3300⟩,⟨Z765,(R u95 Z1489 95),Z2479,Z3665⟩⟩,⟨⟨⟨Z184,Z4064,Z184,Z184⟩,Z911,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2772⟩,⟨Z453,Z1078,Z2144,(R u121 (R Z2945 u89 89) 121)⟩,⟨Z638,(R u120 Z1228 120),Z2370,Z3372⟩,⟨Z788,(R Z1526 u62 62),(R u121 Z2529 121),Z3753⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4146,(R Z295 u69 69),(R Z295 u69 69)⟩,Z947,Z1905,(R (R Z2830 u39 39) u56 56)⟩,⟨Z509,Z1123,Z2218,(R u121 Z3036 121)⟩,⟨Z688,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2398,Z3445⟩,⟨Z809,(R u95 Z1583 95),Z2592,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3991,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z875,Z1620,(R u60 Z2656 60)⟩,⟨(R u71 Z361 71),(R (R Z996 u28 28) u148 148),(R u36 Z2024 36),(R u120 Z2904 120)⟩,⟨Z548,(R u95 (R u71 Z1172 71) 95),(R u37 Z2291 37),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨(R u71 Z740 71),(R (R Z1391 u89 89) u92 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3551⟩⟩,⟨⟨⟨Z141,Z4034,Z141,Z141⟩,Z897,(R u36 Z1727 36),(R u37 Z2716 37)⟩,⟨(R u1 Z402 1),Z1053,(R u121 Z2096 121),(R u57 Z2928 57)⟩,⟨Z602,Z1213,Z2336,Z3318⟩,⟨Z771,Z1502,Z2486,Z3689⟩⟩,⟨⟨⟨Z247,Z4074,Z247,Z247⟩,Z919,(R u36 Z1822 36),(R u120 Z2783 120)⟩,⟨Z457,Z1085,(R Z2166 u74 74),(R (R Z2998 u124 124) u126 126)⟩,⟨Z652,(R u57 Z1245 57),(R Z2379 u126 126),Z3386⟩,⟨Z795,Z1531,(R (R Z2562 u58 58) u178 178),Z3810⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4156 u62 62) u126 126),(R u7 Z314 7),(R u7 Z314 7)⟩,Z954,(R u37 Z1910 37),(R u120 Z2837 120)⟩,⟨(R Z519 u3 3),Z1127,Z2222,(R u121 Z3040 121)⟩,⟨(R Z700 u74 74),Z1332,(R Z2408 u39 39),Z3472⟩,⟨(R u1 Z823 1),(R u95 Z1588 95),(R Z2615 u179 179),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3999,(R u1 Z39 1),(R u1 Z39 1)⟩,Z879,(R (R (R Z1630 u31 31) u64 64) u160 160),(R u36 Z2663 36)⟩,⟨(R u71 Z366 71),Z1019,(R u120 Z2051 120),(R u120 Z2909 120)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1183,(R u101 Z2307 101),(R (R Z3237 u31 31) u191 191)⟩,⟨(R u95 (R u71 Z748 71) 95),(R (R Z1468 u31 31) u157 157),Z2463,Z3602⟩⟩,⟨⟨⟨Z158,Z4044,Z158,Z158⟩,Z903,(R Z1737 u33 33),(R u101 Z2732 101)⟩,⟨Z441,Z1060,(R u121 Z2109 121),(R u121 Z2932 121)⟩,⟨(R Z623 u5 5),Z1220,Z2347,Z3323⟩,⟨Z775,Z1508,(R u57 Z2493 57),Z3703⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4134,(R Z269 u5 5),(R Z269 u5 5)⟩,Z926,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2795 120)⟩,⟨Z461,Z1093,Z2170,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z665,(R u57 Z1253 57),Z2383,Z3413⟩,⟨Z799,Z1538,Z2574,Z3818⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4167 u62 62) u126 126),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z966 u67 67),(R u101 Z1932 101),Z2847⟩,⟨Z525,(R u7 Z1135 7),Z2262,(R u57 Z3117 57)⟩,⟨(R Z704 u74 74),(R (R (R Z1338 u74 74) u89 89) u92 92),Z2414,Z3501⟩,⟨(R u65 Z840 65),(R u95 Z1592 95),Z2638,(R (R Z3958 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4011,(R Z61 u130 130),(R Z61 u130 130)⟩,Z883,(R u95 Z1635 95),(R u120 Z2680 120)⟩,⟨(R u71 Z370 71),Z1023,Z2064,(R u57 Z2920 57)⟩,⟨Z581,Z1194,(R u101 Z2316 101),(R u95 Z3257 95)⟩,⟨Z759,(R Z1472 u157 157),Z2472,Z3644⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4057,(R Z162 u3 3),(R Z162 u3 3)⟩,Z907,(R (R Z1760 u97 97) u100 100),(R u101 Z2746 101)⟩,⟨Z447,(R Z1073 u69 69),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨Z631,(R u120 Z1224 120),Z2359,Z3328⟩,⟨Z780,Z1517,(R u121 Z2516 121),Z3745⟩⟩,⟨⟨⟨Z288,Z4140,Z288,Z288⟩,(R Z938 u3 3),(R u101 Z1891 101),Z2817⟩,⟨Z497,(R Z1102 u150 150),(R (R Z2193 u44 44) u171 171),(R u57 Z3012 57)⟩,⟨(R Z674 u142 142),Z1294,Z2389,Z3424⟩,⟨Z803,(R Z1551 u126 126),Z2588,Z3823⟩⟩,⟨⟨(R u7 Z338 7),Z971,(R u101 Z1937 101),(R u120 Z2887 120)⟩,⟨Z535,(R u7 Z1148 7),(R (R Z2275 u100 100) u124 124),(R u121 Z3142 121)⟩,⟨(R u7 Z714 7),(R (R (R Z1362 u28 28) u31 31) u155 155),Z2427,Z3519⟩,⟨(R Z859 u89 89),(R u95 Z1598 95),Z2644,Z3965⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
