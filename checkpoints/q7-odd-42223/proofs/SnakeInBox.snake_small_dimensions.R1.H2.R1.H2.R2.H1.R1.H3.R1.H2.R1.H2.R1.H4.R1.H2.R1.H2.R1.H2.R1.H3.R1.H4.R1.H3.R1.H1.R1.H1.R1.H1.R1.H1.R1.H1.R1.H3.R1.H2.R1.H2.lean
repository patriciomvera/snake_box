import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2480438 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211631) (lf 286725) (lf 286725)) (lf 3422871587) (lf 119311039013001) (lf 56631493189671)) (node (node (lf 918828891648401540) (lf 109961632350236) (lf 918828891648401540) (lf 918828891648401540)) (lf 1417261) (lf 15101206673) (lf 130307497500845)) (node (node (lf 14295408787) (lf 13422362691) (lf 14295408787) (lf 14295408787)) (lf 1343636) (lf 6376104027) (lf 8389615675)) (node (lf 88521223348365) (lf 141300197744801) (lf 140202699612375) (lf 3326217))) (node (node (node (lf 1409359877) (lf 475143) (lf 1409359877) (lf 1409359877)) (lf 15369281699) (lf 1794253) (lf 57731273498697)) (node (node (lf 1187857) (lf 11543371820) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 51132995625029) (lf 9372022478413690945710)) (node (node (lf 47832446984211) (lf 17046683715) (lf 47832446984211) (lf 47832446984211)) (lf 1107986125593821334) (lf 53332555817045) (lf 141304224768221)) (node (lf 10805829787) (lf 1613893) (lf 123710025212065) (lf 3178785))) (node (node (node (lf 1105927) (lf 15033491552) (lf 1105927) (lf 1105927)) (lf 56628540137507) (lf 14832771277) (lf 8255299691)) (node (node (lf 11879587985) (lf 116560447045686) (lf 11879587985) (lf 11879587985)) (lf 35737416605713) (lf 990909030104334484) (lf 1071986469257216176)) (node (node (lf 18143619768341) (lf 15034081376) (lf 18143619768341) (lf 18143619768341)) (lf 1423205655862673436) (lf 139103322218715) (lf 141304358756543)) (node (lf 35736342732825) (lf 125908377247941) (lf 6778806307) (lf 3277119))) (node (node (node (lf 9731907717) (lf 109961363914776) (lf 9731907717) (lf 9731907717)) (lf 11879620745) (lf 1827023) (lf 13429720636300764741676)) (node (node (lf 12013756563) (lf 15301640250) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 123709622509781) (lf 2056403)) (node (node (lf 972861642219094152) (lf 125358687682646) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115691372703) (lf 9298154428528259072156) (lf 17249050849)) (node (lf 123705863938201) (lf 40136939708425) (lf 468429893160960036) (lf 3211601)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342703) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12013838499) (lf 8560226109437932765320) (lf 468430992672604198)) (node (node (lf 647199) (lf 117658213859356) (lf 647199) (lf 647199)) (lf 7315267629) (lf 6107603027) (lf 69826438324327)) (node (node (lf 10268876933) (lf 14227767363) (lf 10268876933) (lf 10268876933)) (lf 30239992635415) (lf 8255168603) (lf 8255266875)) (node (lf 990879889489084564) (lf 1153027620231053472) (lf 9371954918371161129118) (lf 3244303))) (node (node (node (lf 4630683653) (lf 1597447) (lf 4630683653) (lf 4630683653)) (lf 1417381) (lf 1794243) (lf 128108608659657)) (node (node (lf 3288473609) (lf 123156845821996) (lf 3288473609) (lf 3288473609)) (lf 11879702695) (lf 50583239802948) (lf 16040960177)) (node (node (lf 100615582834835) (lf 116561655005256) (lf 100615582834835) (lf 100615582834835)) (lf 4501284809600976371738) (lf 51133398294557) (lf 140754468946140)) (node (lf 10671579287) (lf 55530236715013) (lf 123709890896033) (lf 3211559))) (node (node (node (lf 581639) (lf 15436144742) (lf 581639) (lf 581639)) (lf 11745419427) (lf 15906480325) (lf 15906726115)) (node (node (lf 1543675923) (lf 126456051843126) (lf 1543675923) (lf 1543675923)) (lf 12953460911) (lf 47834326425623) (lf 1007715)) (node (node (lf 17593863929864) (lf 15436734566) (lf 17593863929864) (lf 17593863929864)) (lf 35738356211743) (lf 139103053766813) (lf 9445881521099734106334)) (node (lf 53328528744465) (lf 8412670172895966150788) (lf 15772459235) (lf 3162439))) (node (node (node (lf 10268844169) (lf 117657945423896) (lf 10268844169) (lf 10268844169)) (lf 1044931881714614408) (lf 53331750395921) (lf 15906726061)) (node (node (lf 46731190509587) (lf 12885450816) (lf 46731190509587) (lf 46731190509587)) (lf 3959840803) (lf 123709622509721) (lf 1728691)) (node (node (lf 10404224882845128286226) (lf 125359358771296) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 140200551833775) (lf 53332690034719) (lf 1157564759124213952)) (node (lf 106113677861009) (lf 468414498119122952) (lf 130307497435301) (lf 3178845)))) (node (node (node (node (lf 1597573) (lf 10200743943) (lf 1597573) (lf 1597573)) (lf 15235113123) (lf 647245) (lf 9076870068535266394310)) (node (node (lf 1302673) (lf 138548935098396) (lf 1302673) (lf 1302673)) (lf 130303739125925) (lf 102157552558725185994768402) (lf 13503584176538449985582)) (node (node (lf 117108525670533) (lf 15033172035) (lf 117108525670533) (lf 117108525670533)) (lf 30239925518358) (lf 14832853203) (lf 17114816747)) (node (lf 4228128799) (lf 565315) (lf 53332690051105) (lf 3195157))) (node (node (node (lf 11074084997) (lf 13422878792) (lf 11074084997) (lf 11074084997)) (lf 1876133) (lf 1679437) (lf 15638257865)) (node (node (lf 5436219409) (lf 139649520484396) (lf 5436219409) (lf 5436219409)) (lf 12819226795) (lf 119311307530437) (lf 17248936113)) (node (node (lf 118209782161559) (lf 126457259802696) (lf 118209782161559) (lf 118209782161559)) (lf 3959791645) (lf 68725987057741) (lf 69827243663455)) (node (lf 14966579351) (lf 97926090784102505085681668) (lf 9445746397716005191888) (lf 3178801))) (node (node (node (lf 1630343) (lf 17046757502) (lf 1630343) (lf 1630343)) (lf 15503581351) (lf 15906480269) (lf 1941613)) (node (node (lf 3422740499) (lf 548922) (lf 3422740499) (lf 3422740499)) (lf 1450157) (lf 51682885550102) (lf 811059)) (node (node (lf 88520954929289) (lf 17047347326) (lf 88520954929289) (lf 88520954929289)) (lf 34638576148511) (lf 139103322218701) (lf 9445881518900173848766)) (node (lf 88521357631641) (lf 98531217785703672605851654) (lf 15772442787) (lf 3342663))) (node (node (node (lf 7379382255801213173892) (lf 138548666662936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1400875) (lf 123709085556937) (lf 16980484325)) (node (node (lf 46731190509573) (lf 13893107776) (lf 46731190509573) (lf 46731190509573)) (lf 1466515) (lf 119311307448473) (lf 17114783927)) (node (node (lf 120407060603027) (lf 126459138850916) (lf 120407060603027) (lf 120407060603027)) (lf 1144019871287656606) (lf 105784551419033653416149022) (lf 3252619)) (node (lf 7084274890716363292816) (lf 110514274869385) (lf 1062975421309026468) (lf 3162463)))) (node (node (node (node (lf 1597587) (lf 11543085063) (lf 1597587) (lf 1597587)) (lf 55528357404677) (lf 876635) (lf 9076870068535266164902)) (node (node (lf 1433759) (lf 105564659515436) (lf 1433759) (lf 1433759)) (lf 1062944631225090188) (lf 14698602707) (lf 17114718439)) (node (node (lf 1237015) (lf 15435874371) (lf 1237015) (lf 1237015)) (lf 135802505322663) (lf 16846151899) (lf 68727732019293)) (node (lf 4228112407) (lf 1614019) (lf 53332622835744) (lf 3277079))) (node (node (node (lf 13221601413) (lf 14228185172) (lf 13221601413) (lf 13221601413)) (lf 125905692565637) (lf 6241755205) (lf 1908937)) (node (node (lf 14026940557) (lf 13087719478) (lf 14026940557) (lf 14026940557)) (lf 16040583343) (lf 121510330671253) (lf 17248886993)) (node (node (lf 6715326495144419672198) (lf 14228774996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8389140525) (lf 68725718556701) (lf 69827176546366)) (node (lf 18144022470681) (lf 112713432342661) (lf 9445746396616225063072) (lf 3277117))) (node (node (node (lf 40133852209157) (lf 10201022488) (lf 40133852209157) (lf 40133852209157)) (lf 11879637157) (lf 778319) (lf 68726792429645)) (node (node (lf 10403094675) (lf 1695802) (lf 10403094675) (lf 10403094675)) (lf 12953460881) (lf 9076798002144061571222) (lf 2023651)) (node (node (lf 119307280490633) (lf 126458065109076) (lf 119307280490633) (lf 119307280490633)) (lf 69823216672799) (lf 121510330736797) (lf 141304359002305)) (node (lf 123705863954585) (lf 8486430125394151096454) (lf 59930430971973) (lf 3260747))) (node (node (node (lf 112710479126669) (lf 10469457948) (lf 112710479126669) (lf 112710479126669)) (lf 129204361732267) (lf 14027432081) (lf 16980484269)) (node (node (lf 10268876947) (lf 125357211287616) (lf 10268876947) (lf 10268876947)) (lf 1458340) (lf 977398781112287384) (lf 2056315)) (node (node (lf 6241361941) (lf 139653412798566) (lf 6241361941) (lf 6241361941)) (lf 4362592289) (lf 140202833862875) (lf 3326211)) (node (lf 1335331) (lf 119310502125705) (lf 61029942616103) (lf 3318163))))) (node (node (node (node (node (lf 286727) (lf 3244399) (lf 286727) (lf 286727)) (lf 3615787041520735256611) (lf 128107668906121) (lf 61029808136231)) (node (node (lf 918828892453707908) (lf 10469629980) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288703019) (lf 8265082710607389065360) (lf 139104127393965)) (node (node (lf 86321931657349) (lf 13423370312) (lf 86321931657349) (lf 86321931657349)) (lf 1499191) (lf 6241869907) (lf 8523833451)) (node (lf 121506840682645) (lf 106115624206496) (lf 122610245099679) (lf 3260685))) (node (node (node (lf 2483101701) (lf 1105978) (lf 2483101701) (lf 2483101701)) (lf 11611185315) (lf 1925325) (lf 7047274569)) (node (node (lf 2214731789) (lf 13892943916) (lf 2214731789) (lf 2214731789)) (lf 4228243495) (lf 51132995624981) (lf 16040960233)) (node (node (lf 47832447049751) (lf 17047249022) (lf 47832447049751) (lf 47832447049751)) (lf 1107989974220062870) (lf 68725987057755) (lf 139105067180253)) (node (lf 10805829783) (lf 46734412161093) (lf 123710025179297) (lf 3178789))) (node (node (node (lf 73735) (lf 15301640199) (lf 73735) (lf 73735)) (lf 56628540203047) (lf 15906513101) (lf 7449960491)) (node (node (lf 14027071633) (lf 117659958689846) (lf 14027071633) (lf 14027071633)) (lf 1369121227842879504) (lf 990910679573102740) (lf 1153052362329948336)) (node (node (lf 17593863946260) (lf 15301640271) (lf 17593863946260) (lf 17593863946260)) (lf 1564735) (lf 123709890977949) (lf 140204310388959)) (node (lf 53328528777241) (lf 125908377182341) (lf 7181492323) (lf 3350935))) (node (node (node (lf 10268778629) (lf 10201194520) (lf 10268778629) (lf 10268778629)) (lf 15637815461) (lf 1958095) (lf 13429788191944845393964)) (node (node (lf 7748434236364146507923) (lf 15435874362) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959873587) (lf 119311441764553) (lf 2056371)) (node (node (lf 972865490711134344) (lf 126458199326806) (lf 972865490711134344) (lf 972865490711134344)) (lf 140200686117047) (lf 1826911) (lf 17249050817)) (node (lf 106113677893777) (lf 44535120437257) (lf 486444291670442020) (lf 3342673)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 15235063971) (lf 8560262138234951729288) (lf 495453140528185382)) (node (node (lf 647215) (lf 123155772080156) (lf 647215) (lf 647215)) (lf 3020201997) (lf 5704933395) (lf 69826438324271)) (node (node (lf 117108257235077) (lf 14228676692) (lf 117108257235077) (lf 117108257235077)) (lf 34638307581975) (lf 6376087579) (lf 17114833147)) (node (lf 990879889489084556) (lf 1153027620231053472) (lf 9371950412022486253726) (lf 3260687))) (node (node (node (lf 4630814725) (lf 1105987) (lf 4630814725) (lf 4630814725)) (lf 11611185285) (lf 1925315) (lf 15638257893)) (node (node (lf 5435957257) (lf 125355869110316) (lf 5435957257) (lf 5435957257)) (lf 12819243183) (lf 50583239802900) (lf 17248936169)) (node (node (lf 118207768879251) (lf 117661166649416) (lf 118207768879251) (lf 118207768879251)) (lf 4362559533) (lf 53332555767885) (lf 139105000063196)) (node (lf 12819095707) (lf 55531042086981) (lf 141302345474209) (lf 3227943))) (node (node (node (lf 1122439) (lf 16912449543) (lf 1122439) (lf 1122439)) (lf 12282290339) (lf 13758931085) (lf 16846266603)) (node (node (lf 3422724115) (lf 138550679928886) (lf 3422724115) (lf 3422724115)) (lf 1450159) (lf 51682885648454) (lf 1007699)) (node (node (lf 88520954929301) (lf 16912449615) (lf 88520954929301) (lf 88520954929301)) (lf 69823350956087) (lf 123709890928845) (lf 9445881521099734106302)) (node (lf 53330676293657) (lf 1630279) (lf 15369789603) (lf 3211591))) (node (node (node (lf 110511187435657) (lf 123155503644696) (lf 110511187435657) (lf 110511187435657)) (lf 127554490237064) (lf 53331750363153) (lf 139104127639781)) (node (node (lf 15944596496389) (lf 13087801408) (lf 15944596496389) (lf 15944596496389)) (lf 3959840787) (lf 119311441666201) (lf 1126035161941164210)) (node (node (lf 10404368998033204142098) (lf 126458870415456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200551833759) (lf 69825498701911) (lf 3187075)) (node (lf 123705863905425) (lf 468418346611146760) (lf 1062977070778040516) (lf 3195229)))) (node (node (node (node (lf 1204359) (lf 10201653272) (lf 1204359) (lf 1204359)) (lf 8338730055520019054755) (lf 876621) (lf 9076870068535266394278)) (node (node (lf 1433745) (lf 139648446742556) (lf 1433745) (lf 1433745)) (lf 792728653582860428) (lf 14430150867) (lf 16040943847)) (node (node (lf 14295474325) (lf 15033983072) (lf 14295474325) (lf 14295474325)) (lf 34088551759894) (lf 16846135515) (lf 17114816731)) (node (lf 6375612447) (lf 581699) (lf 53332622934096) (lf 3277077))) (node (node (node (lf 13221568645) (lf 1105999) (lf 13221568645) (lf 13221568645)) (lf 15369281669) (lf 5436448837) (lf 15638241481)) (node (node (lf 2951695242168969035784) (lf 12214288438) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16040452267) (lf 121510599237829) (lf 17248919785)) (node (node (lf 118208171532435) (lf 138551887888456) (lf 118208171532435) (lf 118208171532435)) (lf 8389091373) (lf 68725987057693) (lf 69827243663423)) (node (lf 14966841503) (lf 97926681079912863791333380) (lf 9445746397716005191840) (lf 3211569))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 15503646887) (lf 8707854109071898083468) (lf 68726792478821)) (node (node (lf 5570224147) (lf 1597498) (lf 5570224147) (lf 5570224147)) (lf 106114751766673) (lf 122610110881991) (lf 679987)) (node (node (lf 119307817394327) (lf 117661971955796) (lf 119307817394327) (lf 119307817394327)) (lf 69823216705591) (lf 123709890863261) (lf 9408965512754617893054)) (node (lf 106113677910173) (lf 98531217821735768159698950) (lf 8634112179769926238370) (lf 3162443))) (node (node (node (lf 24740957888517) (lf 139648178307096) (lf 24740957888517) (lf 24740957888517)) (lf 32438613270563) (lf 14027432137) (lf 15906676941)) (node (node (lf 10182728842672787832836) (lf 116561118134336) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12282388643) (lf 123709622395033) (lf 16577781975)) (node (node (lf 86871888846994) (lf 138553766936676) (lf 86871888846994) (lf 86871888846994)) (lf 1144019871287591070) (lf 105785658228184424664121374) (lf 3260675)) (node (lf 8264866511433774596240) (lf 119311039013063) (lf 1062977070777794724) (lf 3211615)))) (node (node (node (node (lf 1597603) (lf 11543830572) (lf 1597603) (lf 1597603)) (lf 1315075282931302404) (lf 12175328519692063703106) (lf 9076870067985174806694)) (node (node (lf 1695903) (lf 11543273516) (lf 1695903) (lf 1695903)) (lf 1062946280693858444) (lf 14430134419) (lf 16040911023)) (node (node (lf 30238247673875) (lf 15436636262) (lf 30238247673875) (lf 30238247673875)) (lf 855784546461073558) (lf 14967070875) (lf 8389615725)) (node (lf 6375596055) (lf 1630403) (lf 53332488618016) (lf 3195163))) (node (node (node (lf 11074183301) (lf 14362001415) (lf 11074183301) (lf 11074183301)) (lf 15369281669) (lf 7315497029) (lf 1925227)) (node (node (lf 10805715081) (lf 109963377180726) (lf 10805715081) (lf 10805715081)) (lf 8781505959783715651750) (lf 990910679573217476) (lf 17248886961)) (node (node (lf 7895918115861830975622) (lf 14362001487) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8389140509) (lf 105181121531399715726917660) (lf 69827176415294)) (node (lf 35736342749209) (lf 125908377215173) (lf 1859683) (lf 3309885))) (node (node (node (lf 40133852274697) (lf 105563317338136) (lf 40133852274697) (lf 40133852274697)) (lf 11208532105) (lf 909391) (lf 68726792429613)) (node (node (lf 12013707411) (lf 14227767354) (lf 12013707411) (lf 12013707411)) (lf 1581233) (lf 9076770979996205891734) (lf 2023635)) (node (node (lf 720660063086346376) (lf 138552693194836) (lf 720660063086346376) (lf 720660063086346376)) (lf 96114251527134608856825886) (lf 139103053717661) (lf 17249067233)) (node (lf 123708011454623) (lf 8486466157489704943750) (lf 59930162274341) (lf 3293515))) (node (node (node (lf 95118293049477) (lf 105563585773596) (lf 95118293049477) (lf 95118293049477)) (lf 129204227498147) (lf 15101206729) (lf 15906480301)) (node (node (lf 117108257235091) (lf 126456722931776) (lf 117108257235091) (lf 117108257235091)) (lf 1458324) (lf 1008925627905540248) (lf 8523849851)) (node (node (lf 88521223397525) (lf 139654889193596) (lf 88521223397525) (lf 88521223397525)) (lf 35738289045536) (lf 123710025195679) (lf 3350935)) (node (lf 2617548835) (lf 128106595147913) (lf 57731273252903) (lf 3342687))))) (node (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (lf 11208532131) (lf 8560262142083443769540) (lf 495453140528414790)) (node (node (lf 647185) (lf 13892812828) (lf 647185) (lf 647185)) (lf 3020251173) (lf 1728595) (lf 9298226494919463764140)) (node (node (lf 10537345173) (lf 1597519) (lf 10537345173) (lf 10537345173)) (lf 34638307680295) (lf 8255152219) (lf 8523833435)) (node (lf 121506572181645) (lf 140750441922736) (lf 140202699612319) (lf 3162383))) (node (node (node (lf 4630585349) (lf 12885426183) (lf 4630585349) (lf 4630585349)) (lf 125905692565667) (lf 1794255) (lf 7047258185)) (node (node (lf 5435957261) (lf 116559775957036) (lf 5435957261) (lf 5435957261)) (lf 7449468967) (lf 46734814781461) (lf 17248936173)) (node (node (lf 84023517438318590189256710) (lf 13422420040) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 9076653868811560468630) (lf 53332555816989) (lf 1153060609606910172)) (node (lf 12819112095) (lf 55530505183301) (lf 123709890961617) (lf 3227941))) (node (node (node (lf 188423) (lf 15301927012) (lf 188423) (lf 188423)) (lf 10846928735012479320070) (lf 14027432077) (lf 4501501009324950700074)) (node (node (lf 14027202705) (lf 123157516910646) (lf 14027202705) (lf 14027202705)) (lf 106114751783085) (lf 1761367) (lf 1153052362061512880)) (node (node (lf 13745371906056) (lf 15302516836) (lf 13745371906056) (lf 13745371906056)) (lf 35738356244535) (lf 139103053766869) (lf 140204310388927)) (node (lf 53330676293661) (lf 7822338331541218279556) (lf 6913024035) (lf 3178821))) (node (node (node (lf 110511187370117) (lf 13892780056) (lf 110511187370117) (lf 110511187370117)) (lf 96768164659336) (lf 1712209) (lf 15906726117)) (node (node (lf 1220629) (lf 16912449594) (lf 1220629) (lf 1220629)) (lf 3691405347) (lf 119311441764505) (lf 1859795)) (node (node (lf 972865490711117960) (lf 138552827412566) (lf 972865490711117960) (lf 972865490711117960)) (lf 140200686117039) (lf 53332690034775) (lf 141304224555201)) (node (lf 123705863938193) (lf 468418346611163204) (lf 486445941139210276) (lf 3227987)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 8560262142083443769480) (lf 131407143526567)) (node (node (lf 9961593105864873607174) (lf 125354795368476) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315234853) (lf 6107619411) (lf 69826438291503)) (node (node (lf 14295441557) (lf 14362001475) (lf 14295441557) (lf 14295441557)) (lf 34088551858214) (lf 4501428942933745877018) (lf 16980599019)) (node (lf 990878240020267148) (lf 140750441808032) (lf 1843297) (lf 3293455))) (node (node (node (lf 2508919334607006007301) (lf 1597575) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 15369347237) (lf 1925339) (lf 15638257865)) (node (node (lf 3288604689) (lf 126455380754476) (lf 3288604689) (lf 3288604689)) (lf 16040468655) (lf 46734747664404) (lf 16040927441)) (node (node (lf 100615985504407) (lf 123158724870216) (lf 100615985504407) (lf 100615985504407)) (lf 4362559517) (lf 68725987057749) (lf 140754468831452)) (node (lf 14966579355) (lf 46734412128261) (lf 141302345441489) (lf 3309863))) (node (node (node (lf 1237127) (lf 16912539772) (lf 1237127) (lf 1237127)) (lf 15503515811) (lf 15906611405) (lf 15906726059)) (node (node (lf 5570207763) (lf 139650191573046) (lf 5570207763) (lf 5570207763)) (lf 12953460911) (lf 51682885648406) (lf 1007667)) (node (node (lf 84122774184073) (lf 16913129596) (lf 84122774184073) (lf 84122774184073)) (lf 69823350956079) (lf 139103322218709) (lf 9445881521099733975230)) (node (lf 53330676293649) (lf 56630687899719) (lf 15772475619) (lf 3227975))) (node (node (node (lf 13490069641) (lf 125354526933016) (lf 13490069641) (lf 13490069641)) (lf 127555161342088) (lf 12396576851988690042896) (lf 130307900350637)) (node (node (lf 46731190542357) (lf 109964048269376) (lf 46731190542357) (lf 46731190542357)) (lf 1499315) (lf 123709622493385) (lf 17114783975)) (node (node (lf 10404369013426501156891) (lf 138553498501216) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 864796144030826654) (lf 53332690001951) (lf 3195139)) (node (lf 123708011454617) (lf 114912455614661) (lf 1062977070778040484) (lf 3244381)))) (node (node (node (node (lf 1335431) (lf 10469212167) (lf 1335431) (lf 1335431)) (lf 1351717) (lf 745551) (lf 8781695141208057757862)) (node (node (lf 1302663) (lf 100067101294636) (lf 1302663) (lf 1302663)) (lf 1062946280693907620) (lf 14698586323) (lf 17114718443)) (node (node (lf 14295408773) (lf 15301640259) (lf 14295408773) (lf 14295408773)) (lf 105015642841255) (lf 14832853147) (lf 1144052860663447770)) (node (lf 2080595991) (lf 680003) (lf 436900847076114464) (lf 3211543))) (node (node (node (lf 10000375941) (lf 1695879) (lf 10000375941) (lf 10000375941)) (lf 11611185285) (lf 6241787981) (lf 1908965)) (node (node (lf 9731940489) (lf 105565330604086) (lf 9731940489) (lf 9731940489)) (lf 12819226791) (lf 121510599237781) (lf 17248919729)) (node (node (lf 118209782145171) (lf 139651399532616) (lf 118209782145171) (lf 118209782145171)) (lf 8389091357) (lf 68725718556749) (lf 69826438225983)) (node (lf 8191210140627843104918) (lf 117111747322053) (lf 9445746397716005126304) (lf 3195197))) (node (node (node (lf 13745036271621) (lf 94568200896536) (lf 13745036271621) (lf 13745036271621)) (lf 127005875298467) (lf 663631) (lf 59930565189677)) (node (node (lf 3025491222364862709779) (lf 13422362682) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12953460909) (lf 9076798002144061571270) (lf 67076786634802)) (node (node (lf 119307280507017) (lf 123159530176596) (lf 119307280507017) (lf 119307280507017)) (lf 69823216705567) (lf 139103322218653) (lf 17249067261)) (node (lf 123705863954589) (lf 127008023060679) (lf 1876069) (lf 3195211))) (node (node (node (lf 9887797121271134789636) (lf 94568469331996) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 58827831877675) (lf 114912724066449) (lf 15906676909)) (node (node (lf 10182981046450943836164) (lf 117660629778496) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12282388627) (lf 1008925627905638600) (lf 16577781943)) (node (node (lf 119857371898002) (lf 139653278580836) (lf 119857371898002) (lf 119857371898002)) (lf 1144019320927797406) (lf 105785658223678075989245982) (lf 3285391)) (node (lf 8265006124671624773776) (lf 114912455614601) (lf 1892455) (lf 3244383)))) (node (node (node (node (lf 873787397950718084) (lf 12214255623) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185315) (lf 1695949) (lf 1908841)) (node (node (lf 1695919) (lf 13087637548) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 14698569875) (lf 17114718383)) (node (node (lf 30238650343447) (lf 16912449603) (lf 30238650343447) (lf 30238650343447)) (lf 1107989974220161190) (lf 9224371956933029675162) (lf 8389501021)) (node (lf 6375858207) (lf 1728707) (lf 123710025212121) (lf 3244315))) (node (node (node (lf 13221666949) (lf 14362402902) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 7315628109) (lf 7449976939)) (node (node (lf 11879456905) (lf 12214460470) (lf 11879456905) (lf 11879456905)) (lf 1450033) (lf 990910679573217428) (lf 1153052362330144976)) (node (node (lf 7896026205551422750854) (lf 14362992726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8388976669) (lf 105181121517887267174711324) (lf 69826371108926)) (node (lf 53328528793625) (lf 117111478853765) (lf 6913040483) (lf 3326269))) (node (node (node (lf 9739988966106397196292) (lf 10201096216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15637733541) (lf 1712335) (lf 59930162339885)) (node (node (lf 14161191059) (lf 14362001466) (lf 14161191059) (lf 14161191059)) (lf 1450129) (lf 9076798002144061472918) (lf 2023603)) (node (node (lf 7969714099905612644488) (lf 139652204838996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 96114251522628260181950494) (lf 139103053652125) (lf 17249067201)) (node (lf 88521223381137) (lf 1646665) (lf 486445941139456068) (lf 3342667))) (node (node (node (lf 112711552966797) (lf 10469531676) (lf 112711552966797) (lf 112711552966797)) (lf 129204361715875) (lf 123709085524113) (lf 139104127590605)) (node (node (lf 10537312403) (lf 138551351017536) (lf 10537312403) (lf 10537312403)) (lf 11946721428) (lf 1008925627771322520) (lf 8389615723)) (node (lf 88521223397517) (lf 106115691323553) (lf 140202833862871) (lf 3178761)) (node (lf 3422855203) (lf 114912455598217) (lf 61029808365639) (lf 3178861))))) (node (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (lf 11476967587) (lf 7969930299079227113608) (lf 495453140528414758)) (node (node (lf 385055) (lf 116558702215196) (lf 385055) (lf 385055)) (lf 3288703013) (lf 5839167571) (lf 1957999)) (node (node (lf 117108525703317) (lf 1695939) (lf 117108525703317) (lf 117108525703317)) (lf 34638307680279) (lf 6376087635) (lf 8523833403)) (node (lf 720662262378037388) (lf 140750441922720) (lf 8265145767599913156766) (lf 3211535))) (node (node (node (lf 2483200005) (lf 12886007872) (lf 2483200005) (lf 2483200005)) (lf 15369281699) (lf 1925327) (lf 15638257893)) (node (node (lf 2214731785) (lf 117659287601196) (lf 2214731785) (lf 2214731785)) (lf 7449600047) (lf 51132995510293) (lf 16040960209)) (node (node (lf 84023517546408279781031942) (lf 13893173320) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4228341811) (lf 68725718605909) (lf 140754468946156)) (node (lf 14966595743) (lf 55531042054213) (lf 123709890961569) (lf 3309861))) (node (node (node (lf 319495) (lf 15435874311) (lf 319495) (lf 319495)) (lf 10847144907794593103878) (lf 14832738501) (lf 16040960235)) (node (node (lf 7674638256168252833928) (lf 125356540198966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702701) (lf 52232641470535) (lf 1153051262549885104)) (node (node (lf 17593863946248) (lf 15435874383) (lf 17593863946248) (lf 17593863946248)) (lf 69823350956091) (lf 121510733455517) (lf 140203773386943)) (node (lf 35736342700049) (lf 8412634141899923931268) (lf 15504023779) (lf 3227973))) (node (node (node (lf 13490004101) (lf 116558433779736) (lf 13490004101) (lf 13490004101)) (lf 127555161342116) (lf 53331750395977) (lf 16980484331)) (node (node (lf 46730922074131) (lf 17046683706) (lf 46730922074131) (lf 46730922074131)) (lf 3691405331) (lf 123709622509769) (lf 1859763)) (node (node (lf 1269787) (lf 139652339056726) (lf 1269787) (lf 1269787)) (lf 140200686117023) (lf 69825498701915) (lf 17248821441)) (node (lf 123708011454621) (lf 360328107062231048) (lf 130307497681093) (lf 3277139)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 12013854883) (lf 8560262142083443753096) (lf 131407143297191)) (node (node (lf 1187975) (lf 126454307012636) (lf 1187975) (lf 1187975)) (lf 3984712917445207425036) (lf 5839151123) (lf 13503516619794991923246)) (node (node (lf 10537312389) (lf 14362894422) (lf 10537312389) (lf 10537312389)) (lf 34088551858198) (lf 14967087323) (lf 16980599003)) (node (lf 990879889489035404) (lf 1597507) (lf 53332690051153) (lf 3326223))) (node (node (node (lf 10000343173) (lf 13422362631) (lf 10000343173) (lf 10000343173)) (lf 1351813) (lf 1053962173398220994) (lf 1908967)) (node (node (lf 5436088337) (lf 138550008840236) (lf 5436088337) (lf 5436088337)) (lf 11745452199) (lf 50583239688212) (lf 17248936145)) (node (node (lf 118208171548823) (lf 125357748158536) (lf 118208171548823) (lf 118208171548823)) (lf 8389140539) (lf 53332555767837) (lf 2089087)) (node (lf 12819095703) (lf 55531042021381) (lf 123709622460577) (lf 3326247))) (node (node (node (lf 1368199) (lf 17046683655) (lf 1368199) (lf 1368199)) (lf 12282355879) (lf 14832738445) (lf 16040943787)) (node (node (lf 1812127763) (lf 12885426234) (lf 1812127763) (lf 1812127763)) (lf 12953460909) (lf 47834259308566) (lf 811091)) (node (node (lf 119307280507029) (lf 17046683727) (lf 119307280507029) (lf 119307280507029)) (lf 69823350956063) (lf 123709890928797) (lf 9445881521099197104318)) (node (lf 87045020344130017658339344) (lf 98530627489893313900199942) (lf 15504007331) (lf 3293511))) (node (node (node (lf 13490135177) (lf 126454038577176) (lf 13490135177) (lf 13490135177)) (lf 127555161325704) (lf 12396644407632502292496) (lf 139104127639725)) (node (node (lf 46730922074117) (lf 12885549120) (lf 46730922074117) (lf 46730922074117)) (lf 1466531) (lf 123709622493337) (lf 17114783959)) (node (node (lf 120407194837147) (lf 139653010145376) (lf 120407194837147) (lf 120407194837147)) (lf 1144019871287656622) (lf 69825498701855) (lf 3227907)) (node (lf 123708011454609) (lf 119310502125765) (lf 1044961022799544484) (lf 3277149)))) (node (node (node (node (lf 1335443) (lf 10470088732) (lf 1335443) (lf 1335443)) (lf 55528357404707) (lf 876623) (lf 9076843046387410583718)) (node (node (lf 1433735) (lf 11543199788) (lf 1433735) (lf 1433735)) (lf 1062946280693907596) (lf 14295916691) (lf 16040943791)) (node (node (lf 7822122132367603810436) (lf 15302418532) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015642742935) (lf 14967070931) (lf 2072701)) (node (lf 6375596059) (lf 811075) (lf 53332622934048) (lf 3227927))) (node (node (node (lf 11074117765) (lf 14227767303) (lf 11074117765) (lf 11074117765)) (lf 15369347237) (lf 7315529805) (lf 15638241481)) (node (node (lf 10805715085) (lf 12214362166) (lf 10805715085) (lf 10805715085)) (lf 16040452263) (lf 119311307415701) (lf 15906513073)) (node (node (lf 118209782210711) (lf 14227767375) (lf 118209782210711) (lf 118209782210711)) (lf 4362444829) (lf 51132995575837) (lf 69827176546398)) (node (lf 1318945) (lf 125907840344261) (lf 9445746397715736690848) (lf 3244349))) (node (node (node (lf 40133315338245) (lf 100065759117336) (lf 40133315338245) (lf 40133315338245)) (lf 8486322024707295297670) (lf 647239) (lf 68726792478765)) (node (node (lf 10134659219) (lf 647226) (lf 10134659219) (lf 10134659219)) (lf 11879686289) (lf 8191327264458147414166) (lf 2056439)) (node (node (lf 88520954912905) (lf 125358553464916) (lf 88520954912905) (lf 88520954912905)) (lf 69823216672815) (lf 139103053717709) (lf 141304359002337)) (node (lf 106113677910169) (lf 7896134315035445444742) (lf 59930162520133) (lf 3244363))) (node (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (lf 96218878664867) (lf 15101206733) (lf 16980484301)) (node (node (lf 86321931657363) (lf 123158187999296) (lf 86321931657363) (lf 86321931657363)) (lf 12013838485) (lf 1008925627905638552) (lf 16577650871)) (node (node (lf 1286173) (lf 138553901154406) (lf 1286173) (lf 1286173)) (lf 1581121) (lf 123710025195735) (lf 3293443)) (node (lf 8265006124671624741008) (lf 128107668906183) (lf 61029942616135) (lf 3277151)))) (node (node (node (node (lf 1089541) (lf 12214919222) (lf 1089541) (lf 1089541)) (lf 1351843) (lf 1679555) (lf 7047274597)) (node (node (lf 927837191354318982) (lf 109962706092076) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 1744981) (lf 140203773485287)) (node (node (lf 47832447000599) (lf 16913031292) (lf 47832447000599) (lf 47832447000599)) (lf 1107989974220161174) (lf 1810525) (lf 68727664902236)) (node (lf 3468267126628559306774) (lf 1859779) (lf 123710025212113) (lf 3277083))) (node (node (node (lf 13221798021) (lf 15033171975) (lf 13221798021) (lf 13221798021)) (lf 30239724199971) (lf 14027432133) (lf 7449960547)) (node (node (lf 14026940553) (lf 13893025846) (lf 14026940553) (lf 14026940553)) (lf 35737416622125) (lf 972894631594852500) (lf 1153052362330144944)) (node (node (lf 1253401) (lf 15033172047) (lf 1253401) (lf 1253401)) (lf 1423172670513840156) (lf 123709890978005) (lf 141304358887615)) (node (lf 53330676293663) (lf 125907571875973) (lf 7181475939) (lf 3244351))) (node (node (node (lf 9740205138888510980100) (lf 13087473688) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879637129) (lf 1695943) (lf 68726792233005)) (node (node (lf 10403111059) (lf 15033172026) (lf 10403111059) (lf 10403111059)) (lf 12953460881) (lf 9076798001593970114710) (lf 2056419)) (node (node (lf 972865490711134356) (lf 123159664394326) (lf 972865490711134356) (lf 972865490711134356)) (lf 106115691372719) (lf 8265136760400524181660) (lf 141304358772929)) (node (lf 106113677893785) (lf 44535120453701) (lf 486445941139456036) (lf 3178833))) (node (node (node (lf 918820095555379332) (lf 13087506460) (lf 918820095555379332) (lf 918820095555379332)) (lf 128654538793122) (lf 14027399313) (lf 139104127590573)) (node (node (lf 117108525670547) (lf 139650862661696) (lf 117108525670547) (lf 117108525670547)) (lf 11946721428) (lf 1794139) (lf 8389615707)) (node (lf 86322065875085) (lf 141300197744817) (lf 140202833862815) (lf 3211529)) (node (lf 2886000675) (lf 128107668906181) (lf 61029808365607) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3e4084821f0039 0x1b744bec2f905f6 0x26061dd84ba92ff 0x260e26686d3061d) (w 0x2616091856d0692 0x261e2a4855d085d 0x724c4c11f099d 0x94c136442b8856)) (q (w 0x8bc00e498b8c5e 0x75404f498d843e 0x1c4c217498f83ca 0x8a417c49918e22) (w 0x2656114829a9327 0xb0c3c2880d0f61 0xcbc47647b1811a 0xcbc46a499791aa))) (q (q (w 0x25fe4bf88609333 0x2354171830f023e 0x24ac1a188311206 0x1d2437888bb0dde) (w 0x1dec3bc499b8e9e 0x81412b47798012 0x1c924cec26d04de 0x202c3eb499f8a9a)) (q (w 0x2686004841b0ede 0xdb24d1c0e505fd 0x10ba4d2c0910126 0x137a4d3c5450aae) (w 0x1dc43b749a98932 0x1e1a4d6c0091357 0x24046876d101e 0x82e10585d2935f)))) (q (q (q (w 0x19e444f833111a9 0x240c4c388810e4e 0x266c3948695124e 0x26c624085b4930f) (w 0x265a4d9c23105f9 0x81c13f49b586c6 0x177a4dbc29b052e 0x26d43a649b98cb6)) (q (w 0x26d64c389330de2 0x26ee33a82370bd9 0xb6c04f80691339 0x7bc04f499d86ce) (w 0x83412b49bd83b6 0x27062998596937f 0x1e3a4e1c1e9013d 0x1f443bdc08d0ef6))) (q (q (w 0x271608683008f1f 0x8c449785bd1371 0x994114889f042a 0x2ec1c649b99262) (w 0xb8c186823d1372 0xd9c04f88d505be 0x1a741a1899911da 0x266634c8831124e)) (q (w 0x271e30386d10621 0x1df24e4c11305fd 0x23402f8785101a 0xb8c1a2830e9397) (w 0x14c0a349cd91aa 0xb6c1c589b9036e 0x271c11e89cd11da 0xe2a4dcc931023e))))) (q (q (q (q (w 0x12aa4e6c2db03ae 0x25fa4e7c4870a72 0x24ac41889031372 0x26643a686ef1176) (w 0x1a644da88bb0d0e 0x25fe4c389331336 0xe2a4ccc3631339 0xb6c4cc89cd1386)) (q (w 0x265c30e8831124e 0x1a644c389330d3a 0x12f24bfc97f1336 0x13524c3c0fb092e) (w 0xce447649978926 0x154c2a1842e9333 0x14740d5836c9337 0x26d624984d8933b))) (q (q (w 0x165a4dcc5630e6d 0x37c09c49c38ad6 0xbbc00e40df8352 0x4044c649d185e2) (w 0x165a4e9c2f905f6 0x275e29789d5838a 0x2766178810105f5 0x12f24edc49309b5)) (q (w 0x1c2c39349dd8a9a 0x27862ad872893bf 0x17ba4f1c54f0979 0x4ea258c6e50962) (w 0x279618e8321035e 0x106c3c3880f0fa9 0xd4c39d49e7811a 0x27ae36e82fa93d3)))) (q (q (q (w 0x1b9c2f749ed821a 0x27c616d86c493df 0x27ce31b823104d5 0x27d608684f102c1) (w 0x13cc4fbc1ed02c5 0x27ee3ab88f693f3 0x27f646988230039 0x27fe41c8939013d)) (q (w 0x1782500c6e50975 0x24ba501c5bd0c3e 0x11ec2064a058462 0x2826485801c940f) (w 0x1caa505c2291155 0x14bc2574a0d8dc6 0x13c407d8160941f 0x8b431b82689423))) (q (q (w 0xb4416d88989427 0xb3c1148264942b 0x286607c82fa942f 0x203c3cd4a1b85e2) (w 0x287624384ac8f37 0x1034205843f0791 0x288624a84bc943f 0xbe2511c6790e4d)) (q (w 0xcc44724a2585de 0x87c17c4a27867a 0x28ae4e8897c9453 0x27a516c70f0abd) (w 0x20c44be4a2f8592 0x9b2518c9d11206 0xc6a519c2c9049e 0x69404f4a3586be)))))) (q (q (q (q (q (w 0x28c251cc2ab146f 0xc8a518c8311206 0x28d41af8a3b8dba 0xbb417c4a35849e) (w 0xe641cd840a947b 0x1d2a520c01d147f 0x992521c3630de2 0xbcc1904a458492)) (q (w 0xeec2f74a478496 0xe340d283849493 0xb3c114826e9497 0xe12527c855149b) (w 0xcf443588710eca 0xb2413682b5141e 0x76c3b2838c94a3 0x21c416d8a0f10d6))) (q (q (w 0x204c528809f067a 0x274c4334a5190ca 0x293c409885f14a2 0x1bcc26d4a4f8c72) (w 0x16ec2f04a5187aa 0x295634c874a94a7 0x9aa52bc70b0e49 0x111c3924a5984a6)) (q (w 0xb441374a5b8892 0x19e43634a5d8452 0x147c3924a5f85a2 0x19c42f64a618ca2) (w 0x299611182f894c7 0x17aa533c22305fd 0x8841354a698b8e 0xb44116826e94d7)))) (q (q (q (w 0x29be165826c94db 0x9ba538c24f013d 0x27a539c26d040a 0x10ba53ac36506ce) (w 0x29e63868a778e1e 0xbec17c80fd1319 0x29f607e82fa94f7 0xe3253fc56b0e75)) (q (w 0x18e41364a818ec6 0x2a1631c8a3e9507 0x2a1e41c8a1d1079 0x2a262ad84930979) (w 0x1362545c52d095d 0x1bbc3a64a8d8dc2 0x2a463ab8a8f8afa 0x28aa549ca1d121d))) (q (q (w 0x28aa54ac32d11a6 0x2a5654a8a9790fe 0x2a5440b832d1045 0x1bc418f4a95803e) (w 0x2a6e19588e49533 0x28aa549ca931455 0x27d4549890b9216 0x2a1c082816109d6)) (q (w 0x2a54082816109d6 0x94029801f13ea 0x7c51881190042 0x2a145154a8780ae) (w 0x2a4e5078a96950b 0x20e450789f91081 0x2a124fcc817104e 0x244c5154a8589e6))))) (q (q (q (q (w 0x2a4c4854a85950a 0x27d44fc89f5150a 0x209c515490b9462 0x4140ad81df11d6) (w 0x14c00f8a871216 0x46402b8021004a 0x27d63ea841a9217 0x27e6429832d10b1)) (q (w 0x29ea515c5cb0bd9 0x28c642f881313a2 0x2154542c32b10b1 0x7c51889f8950f) (w 0x21624fcc0551216 0x2a4e4388a31865e 0x277a54ac3d509bd 0x1bdc18f49df8eb2))) (q (q (w 0x29ec5278852952f 0x204c42f886113a2 0x28402b89f910b6 0x7c02980250042) (w 0x9ba02ac0551216 0x1d84511405785b6 0x27e61a9830e9217 0x1cea527c76112a9)) (q (w 0x2ac1f24a9d8d9a 0x121c2664a9f87d2 0x6b428d85889543 0x18f431f85dc9547) (w 0x2a4053837a954b 0x199c33b8a76954f 0xf5a53bc72d0e52 0x177a554c3db0c62)))) (q (q (q (w 0x1f4c20d4aab8b7a 0xab404f476b8ed6 0x11fc04f42ad8182 0x28be16f8a2e955b) (w 0x2952557c6390d8d 0xef42054a558e16 0x17242f54ab180ca 0xb2c04f4ab38cca)) (q (w 0x1a4c2e68610956b 0x2ae633386bc956f 0xf0c2f74abb8d2a 0x8c44464abd8466) (w 0x2b061e084ba957f 0x2b0e0d380c1013d 0x1f02562c23304d5 0xd743e0c78b100a))) (q (q (w 0xb641c5435d811a 0x111c53c4ac783d2 0xc42564ca770e4e 0x185a565c045008e) (w 0x171c37983d50c52 0x2b3e0988320959b 0x17bc22480330789 0x2af4119826b0bda)) (q (w 0x2b4608c8142957b 0x2b4e157820d04fd 0x1f6256ac07d0535 0x25ba3bac41b0eea) (w 0xd422947d98ec2 0x5441324ad78772 0x2b6e16d86c695b3 0x12ba56ec62b0bd9))))))) (q (q (q (q (q (q (w 0xe9c2574adf8742 0x2b8e1d38a1c95c3 0x2b962f086cf0959 0x50a573c52f15c1) (w 0x16440a14ae98396 0x2bb609884da95d7 0x12a2577c5bd0bb9 0x1f5c20d4af1890e)) (q (w 0x1dbc29487710faf 0x16fc2e080090952 0x178407880e90d9e 0x1b8c17c476f95ca) (w 0x2bce09a83208ee3 0x8543b78a7b1125 0x213c4a786e30ee2 0x29e421888511242))) (q (q (w 0xe9c385892312a2 0x18d42f644318c4a 0x25d433e86df0462 0x248c4a88a790862) (w 0x8dc17f44318e16 0x1dc611882f88edf 0x1b1253dc4870955 0x1a8404f84750ec6)) (q (w 0x94c12e825906c2 0x1b5c51a8321063e 0x24d44a88a790e1a 0xbe44c680d70862) (w 0x1c2c17d892310a2 0xad41ba44758dc6 0x9641c68385034a 0x14c0db8148931b)))) (q (q (q (w 0x263457ac26d071a 0x3944be88730ec6 0x11d4491885105f6 0xb6c38586e305f2) (w 0x1c2c21889350c72 0x45c00b827e88eb 0xa543608ad70566 0x25f417f872115aa)) (q (w 0x1b8c1148a5f05a2 0x19dc24f88510e1a 0x248c4a88a7908e6 0x1c2c21889350c72) (w 0x1c86129831c8863 0x239c218832b1161 0x10c6385847511fe 0x11d617183450619))) (q (q (w 0x12ea0d6c1ad02e9 0x25f637085b9087e 0xbea53cc11305f5 0x16f43024ad7821a) (w 0x274e37189d295ef 0x10c44ae89a714ed 0x1c2c4a8870d1246 0x1e1e3c3808c934f)) (q (w 0x2574491885113a5 0x70c2cd49d38862 0xb4c162809e94ef 0x2bee1e6860895f3) (w 0x279257ec11f061d 0x19442f849e58496 0x2bfe257871f0742 0x26ba580c3a715dd))))) (q (q (q (q (w 0x12aa581c11d0236 0x2bfe57f8b058d96 0x2682583c52d0955 0x12b22e1c5c30b8a) (w 0x1ba425f45c5874e 0x1ba417f4b0985fa 0x2c3607281489617 0x2c3e0db805310e6)) (q (w 0x2c4618d825b05f9 0x2c4e26c83f909bd 0x214449189d105f5 0xc418049d1961e) (w 0x274658789d1162b 0xc8418f82b5146d 0x124c27184bc946f 0x2c5e2ad84bc961f))) (q (q (w 0x1b1258cc4e31511 0x1f7420d4b1b8c8e 0x2c7603789d08fbb 0xc0419b82291161) (w 0x27440ab81d11126 0x1c40178b1493a3 0x21444e888ff03ae 0x13ea4e8cb1d0176)) (q (w 0x2c5626084c30926 0x2ec017815700e1 0xb3e1678384963b 0x136c26e84990b11) (w 0x1b5c33b8724963f 0x1bb434c86109643 0x2c96037826c9647 0x1cea3e3c80b0f8d)))) (q (q (q (w 0x15942654b278df6 0x1b41364b29891a 0x17b2596c2dd1657 0x234c4c84b2f8466) (w 0x2cc6411809e9323 0x2c8a599c2db0715 0x46426c4b358b8e 0x2b160338ac4966f)) (q (w 0x133a59cc6330bd5 0x1b2c2544b3b890e 0x118c22e86c4967b 0x19942e485ec967f) (w 0x1d3a5a1c6351683 0x31a3a7c7510dae 0xf34267475180d2 0xb641c64b45890e))) (q (q (w 0x2d260988162968f 0x27a5a5ca7b11e9 0x9925a6c36906d6 0xe6c2024b4f862e) (w 0xd7c04f4b518732 0x1a1c4dc4b5386c2 0x144428784d49373 0x1134323842e96ab)) (q (w 0x17ca5abc6c50d8e 0x4b45384b598c6a 0x1362538c31f063a 0x12942f04b5b8256) (w 0x175c36a44a58d9e 0x2d7e365871e96bb 0x15f42738a8d0e99 0x14c2064a8d8dde)))))) (q (q (q (q (q (w 0x2d8e03680c696c3 0x1b125b2c1770ac1 0x21e25b3c62d0d32 0xf22469c8d31336) (w 0x2d445ab43c98732 0x2d4633d86c29337 0x237c473856b11b9 0x1e2e402878a96af)) (q (w 0x1f061ad87c10119 0x13725b4c11902bd 0x1d2a26bc4d70db6 0x2441ba44dd8d3e) (w 0x8b42f94b6b8126 0x20343d04b6d8cea 0x73e04681cf0f0a 0x135a3d0c6dd09bd))) (q (q (w 0x132a5b7c83d0ac6 0x1afa5b8c59307be 0x12a25b9c75d0d32 0x1a40ad4b75894a) (w 0x2de610786ea96ef 0x1b0a5bdc6750be5 0x5925bec441089a 0x1d9c1c64b7f80de)) (q (w 0x23645984b8183ce 0x214437883249663 0xa5a5c1c04d009e 0x1d325c2c44d089e) (w 0x1d325c3c5130a1e 0x4dc18f4b898dc6 0xd40414b8b8dee 0x1a43a88165089e)))) (q (q (q (w 0x1f544078800971b 0xdba3eac41b0d1e 0x1e721b7c3710132 0xdc60b580091356) (w 0xb1e16b82c7013d 0x1e762968b5f160d 0x26ae23d84e70b61 0x1f4c40687fd0cc1)) (q (w 0x4d418f46618836 0x1ff637d871e8fa7 0xf9251cc0c11471 0x14b438f4b5f874e) (w 0x2e4613d8294971f 0x2e3a5c9c6fb171d 0x1841324b958ca2 0x1db63b68008972f))) (q (q (w 0x17c25ccc2510575 0x1e2c0464b9b8db2 0x2e7608f84cc8f17 0xf543084b9f890e) (w 0x188c46a4ba18de6 0x181a5d2c8e31747 0x1d741c54ba78b7a 0x13406f4ba986c6)) (q (w 0x2a8e2308aa281bf 0x274a58ec04b1639 0xe6c1ec49d38e16 0x1a8623186a087b3) (w 0xf6a1ebc39b07ad 0x11842c343db8736 0x162e230858a8b0f 0x82a2e9c39f0ba5))))) (q (q (q (q (w 0xe641e3420b873e 0x16262308588878f 0x26fa12bc04f04ad 0x13409c42af855e) (w 0x4f6026813c8273 0x120a09dc04d0275 0x12c038448388ba 0xf161cc83c480e3)) (q (w 0x2b0a4dfc2ef14c9 0x118c1564a6588c2 0x4960228124855b 0x11ba093c045024d) (w 0x1241e7446f88aa 0xf4602483d0879f 0x1721e9c04907a5 0x10c02f405d8086))) (q (q (w 0xec61c883b080bf 0x15c22b9c4590ae5 0x11642ba457188b2 0x1a3e22d868e8aeb) (w 0x11b21d9c3910765 0x116c348446d88aa 0x12461ca84908d23 0x912123c047048d)) (q (w 0x1bc4f94245808e 0x29b631a8a6c93e7 0x299a4fcc2e313f1 0xe6c5544a6785de) (w 0x2b0e30f8aaa9553 0x2ac255dc7551575 0x23644694ab189e2 0x2cb631c8b2c91a7)))) (q (q (q (w 0x272a4bec54b12f9 0x28fc50f49cb8086 0x28fe1cc8ac8943f 0x1f522e1c3970b85) (w 0x4455e47d588b6 0x2b260228b02957b 0x224cdcb3f1335 0x1ddc00447738ee6)) (q (w 0x1dde3c4808c8013 0x2323c2c7850119 0x1f6c20d408d8f1a 0x1e263f384908837) (w 0x1f22248c7e50921 0x20343f8478d901a 0x1e1640687848f93 0x1ed23c8c80f0f21))) (q (q (w 0x203c3f547b5901e 0x1db6407876c8fb7 0x1f323f2c80f13e9 0x202c3cb47cd9016) (w 0x1e9640587a48f2f 0x12423d5c80b0f55 0x20143c144919016 0x1dce40287728f07)) (q (w 0x223e7c7f90f9d 0x1fe404640098ff2 0x106e3fc841a811b 0x1eba3c0c7c30f01) (w 0x1f0c3de47af8f86 0xe7e1cf801c8f7b 0x721ccc3990039 0xe7400e441f883e)))))))) (q (q (q (q (q (q (q (w 0xe3e1c7801c873b 0x721cdc39b0039 0x20a400e44298852 0x1f9e482801c8f87) (w 0x723f5c9070039 0x227400e47f19206 0x2016491801c8ff3 0x72405c9170039)) (q (w 0x246c00e480d90fe 0x20a6487801c901f 0x7243fc8eb0039 0x217c00e489d9172) (w 0x22e648f801c90bf 0x10ba00ec9130039 0x4421740198032 0x6e00d842e8023))) (q (q (w 0xf3a217c82d085d 0xe4c1e843cf8726 0xf4e1c983d287a3 0xf421e7c457079d) (w 0x115c1e943d188ae 0x1fae41a87ea87a7 0xf5a1ecc45f07b1 0x117c1ed43d788be)) (q (w 0xabe02782ae87b7 0xe6a1c7c82b071d 0x1043e1439b80a2 0x1f9e41987e68f87) (w 0x2aa2217c835085d 0x20c43f8482d88be 0x1fe640d87f88fe3 0x202a402c8511009)))) (q (q (q (w 0x205c406480b908a 0x203e424880e901b 0x282240bc83d1051 0x209c43f48299072) (w 0x20e640f889c906b 0x22e242fc81310bd 0x210400e487f909a 0x22761cc84c0803b)) (q (w 0x186245cc0191051 0x130230ac6150db2 0x1b8425f48eb8dd2 0x24162e086d49207) (w 0x1f743ba87890ef2 0x31a483c5670ad6 0x112426040c780c2 0x1bcc1ec490f889a))) (q (q (w 0x26ba489c4d709b2 0x16e248bc38f0fce 0x12f248dc4810eb6 0x1a7c308491f8dc2) (w 0xcdc44b49238dda 0x11241e249af865a 0x21e24fac5ef0bda 0x28264d788750656)) (q (w 0x1e3e22b878f07a5 0x2e7c1a185630e99 0x158c2cb4aa995fa 0x22e600d88b89607) (w 0x2eae00d80191019 0x2eb600d801913f9 0x2ebe00d801910bd 0x2ec600c801b0ff1))))) (q (q (q (q (w 0x29f25d9c11913f1 0xbbc43f4a7d85e2 0x234403868e976b 0x2ee65cf88dc976f) (w 0x6c00c80111069 0x2ef624584aa9777 0x2ec25dfc0191015 0x228c33b8bb18022)) (q (w 0x122c08d80d49783 0x159c2b789e681ab 0x2f1633c872c9787 0x2b925d6c0111759) (w 0x16f43044bc7874e 0x1ddc3e683d09793 0x11ac2338bc29797 0x148429587dc979b))) (q (q (w 0x2f463838a7e979f 0x3b45e9c52f0955 0x4400c883897ab 0x4ea5ebc8bf0036) (w 0xc7419081af01ae 0x1c1c1a38a7e8277 0x11b43b587de97b3 0xd341a7877697b7)) (q (w 0x114021814497bb 0x2eae0088baa97bf 0x2eea5f0c48717a9 0x2f844b14bbb91e2) (w 0xe1c1b08af897c7 0x4445c4be5871a 0x1c34335872a9173 0x2fa6029814897cf)))) (q (q (q (w 0x1cea59cc3b71671 0x1484255435586aa 0xd0c1c14beb8912 0x2fbe1b08a2e97db) (w 0x184a5f8c2350601 0x15bc1aa4bf38d0e 0xe5c36a43558e0e 0x116439b4bf5872a)) (q (w 0x33c1b84bf788b6 0x6440c9873a819f 0x12b421c83b286e3 0x1f143b6848b0956) (w 0x33a5fcc7850f0e 0x140425540cf8a16 0x66c0a1450b8912 0x1fcc2b84bfb8376))) (q (q (w 0x1d8c3aa88fe97fb 0x24fe3b0893e97ff 0x30061ca83910959 0x14ea601c50b0ae1) (w 0x121c50e84ab0872 0x1e2c3f487f70ae2 0x12ba285c50b0f0a 0x11642cc453b8876)) (q (w 0x24141d9457188aa 0x1dac3bc87c505d2 0xe7c37542e98fba 0x10cc25747e9873a) (w 0x1d543ec4905886a 0x27ee4fd88fe8fb3 0x30163ac876512dd 0x51a603c2ed05f5)))))) (q (q (q (q (q (w 0x165a021c0450086 0xb8c45b4c098a42 0xa8439c48b797ea 0x3f4087885e9817) (w 0x1c343878bae981b 0x71c0a44baf90ca 0x30460cc8142981f 0x3f4609c10f13f9)) (q (w 0xd641ab8786982b 0x306623d85b4982f 0x19dc00d8011177d 0x11dc2da4bbf928a) (w 0x307633b8bba9837 0x2eea5dfc671177d 0x1c9260fc70d0e1e 0x445d74c218ce2))) (q (q (w 0x2ebe387870d10ca 0x1cea45cc9391171 0x6443f4c238ac6 0x30964a6801b0022) (w 0x1bc41768363063d 0xd461a8830e984f 0xe1a614c5cb0be1 0x303a5f7c38d17de)) (q (w 0x1bcc54a4c0f954e 0x30ae24c86ea952b 0x250c48a884313cd 0x2076565881c985b) (w 0x2b2e1ca83910951 0x164a617c2f11071 0x21d2618c45508b2 0x8dc11387f901fa)))) (q (q (q (w 0xbb460382f90476 0x3f4087801c9867 0xd8c54c4c359116 0x30de34587389533) (w 0x1ffa61cc4890951 0xd4c1944c3b8836 0x30fe1a98738987b 0xc0417882ef1825)) (q (w 0x2e4c4734c1385f2 0x1d9c3ae8b9391be 0x1f5c2e089ac9883 0x1a5438887489887) (w 0xb8c08e8350988b 0x311e2df85dc86a3 0xbac624c48b0da9 0x43c07e882885d7))) (q (q (w 0x158c2be8bb89897 0x31362e389ba9773 0x313e44780fd101d 0x314624e82f10dd5) (w 0x314e33986651759 0x1b5262ac35317a1 0x3f417f4c578c7e 0x21dc087883898b3)) (q (w 0x223c0878c4e98b7 0x21d453e87f8989f 0x8dc11d87f898bb 0xbec18082f105de) (w 0x31862e589ba98bf 0x318e2ee86cf0951 0x1cda632c2d50719 0x1a1c3024c678ad6))))) (q (q (q (q (w 0x31ae17882fa98d3 0x88c4fe8c6d982a 0x225c43c8c13046a 0x1cea637c3390676) (w 0x1b9425f4c718696 0x31d61dd85ef18e7 0x2d4616b847916a1 0x31de17282e70ed9)) (q (w 0x31e617982f50731 0x31ee246848f1341 0x247a63ec2ed0641 0xf1a481c903088e) (w 0x320625e8c7f807a 0x68c09c4c838976 0x321e3e687d6990b 0xec08b4c89879e))) (q (q (w 0x2ad616e8ab49917 0x323615a82b70e95 0x232a637c32f18dd 0xe62647c8b30e02) (w 0x18d45314c918786 0x32565ab85969927 0x2eb264bc2310601 0x1ba425e4c998aae)) (q (w 0x4642b189129937 0x327e2e38616993b 0x2c2417882ef1921 0x19f45d64c9185fa) (w 0x1d22650c8d90cd6 0x87c4fe4c6998d2 0x15046504ca3845e 0x1cb2652c7290e4e)))) (q (q (q (w 0x1c346508bad0aa2 0x328646c8ca50e1e 0x1c9c51f86df0bd5 0x70c0a14ca58ce2) (w 0x23642a28c98994f 0x279617789e49933 0x1c9c396870d1931 0x32ae38787289953)) (q (w 0x32b6080811513f9 0x2eb2657c70d1759 0x1cb4387870d0aa2 0x2d1a658c8d90e4e) (w 0x15746574cb383c6 0x236439687270a92 0x32d63708726995f 0x19dc64c8cab1759))) (q (q (w 0x32a646c8ca90cce 0x32de38785450e51 0x133265cc3cd0c09 0x32ee08f8afd0da6) (w 0x1baa65ec5450979 0x1b3c3024cbf8b9a 0x14c15e82649983 0x331608282fa9987)) (q (w 0x12ea663c70513cd 0x2a741864cc98926 0x333624384ca9997 0xf1a663c703198d) (w 0x6cc5c54ccf8842 0x135c26d8b1f0dd2 0x6c406b813899a3 0x17b2669c4db09aa))))))) (q (q (q (q (q (q (w 0xe1266ac72b0dbe 0x2e2418f4cd795f2 0x33660868b089713 0x182a66dc6c90e3d) (w 0xae41b94cdd847a 0x70c4e0473f8e7e 0x3fc08889fc99bf 0xa4c326827e81ff)) (q (w 0x8ac03d81118536 0xbc01d826a99c3 0xef424b89fc99c7 0x21e407f84c3097a) (w 0x279a07fc51f0a66 0x12aa672c34d069e 0x336c2ee4ce78a3e 0x74c5a98cd699d3))) (q (q (w 0x69c5c44cd783c6 0x158c6344b898346 0x15b42b289e698d3 0xd0c0db838299d7) (w 0x39c077876c99db 0x278e08989e299df 0x133a5a2c11f1689 0x14b42cb4cf18da6)) (q (w 0x27f267ac1cb19e7 0xc4267bc2ef05e2 0x47c1e684cf0da6 0x33ee0d8813899f3) (w 0x13422b9c7f30ae5 0x24c0384cfd879a 0x304c10f8c1499ff 0xbe46718cf69a03)))) (q (q (q (w 0x1b42044d038602 0x341e31c86c49a0b 0x1662629c8d918a5 0x1d2a053c0ab014e) (w 0x1a6437687490366 0x15f43ad87489a13 0x2cd63138b349a17 0xe1c1c28b890559)) (q (w 0x2eb2156c3630de2 0x34245564b898aba 0x8c46094aad96ce 0x225c686c33d10f2) (w 0x18944708d0f989a 0x2e9630e88d5174a 0x34463b3847b0d89 0x6240c3844f0101))) (q (q (w 0x2dec1fe8a6c8103 0xb6c33a822d0d82 0x1b1c1fe8a129a27 0x1a8413f875d041a) (w 0x2dec14a864f0566 0x225c33a822d1a26 0x187468782db1a1a 0xf544d44a13974a)) (q (w 0x2d5c04f81a30de6 0x11ec23f8389175a 0x236441186af08e6 0x158c34c869b0d26) (w 0x135427188da9a1f 0x14b437983d50932 0x1ff45d688df16ae 0xe24328867b137a))))) (q (q (q (q (w 0x239c46c88230d8e 0x1ba44c94d138ac6 0x2dc04f81a309be 0xf541c188d91046) (w 0x1a945ab89b70de6 0xd0c6878d130ece 0x1bec39b87390ac6 0x1a4c34d869911ce)) (q (w 0x3fa687c2db0d0e 0x3fe5d084e30b9e 0x99a5f6cbed14fd 0x27c5cc82510522) (w 0xd0c5f681d303c6 0x21e407f88dd14fe 0x1ff437d88db0a66 0x1d7432888e71882))) (q (q (w 0x236441186c50d82 0x3fe16d8d1111be 0x15ac5f681b70b31 0x29d43a542918df6) (w 0x2646376875d1322 0x160c26a84011499 0x17341288bad013e 0xf545d086150dca)) (q (w 0x239c14888dd0de6 0x1194239847f1322 0x343c68888df01fe 0x3fe16d88d91046) (w 0xa464ec8ca31825 0x32cc0f38a751725 0x236c6208385071a 0x196c19e88790522)))) (q (q (q (w 0x238c16d80ff112e 0x208c50988e10c3e 0x3fe5d2861d11b2 0x3fe07f8c6f119d) (w 0x31b2200c1d3013d 0x160e6098ca3043e 0x3e416d8af510b1 0x328c17882fb01ca)) (q (w 0x187468187630c3a 0x264646780ff11ca 0x1d8c4c6870b1559 0x964470862511aa) (w 0x94446c88230462 0xbc02b482384a6 0x208c18082f919ee 0xb6c1c248238c3a))) (q (q (w 0x2642509c763131b 0x233c07f88e51046 0x23843b18ca49047 0x233c41188e30c3e) (w 0x3fc472861d11b2 0x236c07284ae9047 0x147c64c83a105fe 0x33542f986e70b92)) (q (w 0x187433882311926 0x22ca4c8c0ff11ca 0x1a1c12987390696 0x1bcc1ea8ba10c2e) (w 0x2bd6365848711ba 0x185c357825b0811 0x2e4e37983d51742 0x11b41e8878d0fbd)))))) (q (q (q (q (q (w 0x165c2c984cb039a 0xeac5c988dd16ae 0x235457a84a90742 0x1e3647388df11c6) (w 0x236c2ad82291411 0x1d543b0851f0f1a 0x2e840e28c948f1b 0x32642ad869310f2)) (q (w 0x1d8446f87550a3e 0x2e4e072830096af 0x2d5c46d8af50956 0x23543aa88e70f1a) (w 0x28b257ac51f11c6 0x32a465787271962 0x1e3452f4a2d95ea 0x157450482d10536))) (q (q (w 0x11065168441089e 0x2b523c6c9931411 0x160c3c64a2d85a2 0x1106220872b0dc6) (w 0x297e46c85491711 0x1b9c2e6872b0f1a 0x110647184410dbe 0x110433c85831411)) (q (w 0x264447086250c3e 0x187407f88e51046 0x110616d826681ff 0x160e34985cd1741) (w 0x1caa200c1e30801 0x31323c6c55d0cee 0x189c53448238c4e 0x1c2c3aa87289323)))) (q (q (q (w 0x1d543768a5495ab 0x2d5e3178b2295eb 0x2e260b281a302c1 0x2ab25ccc12d02c5) (w 0x1bb452a8a2f06ca 0x1cb252ac70b1a12 0x13944ed4aad8a3e 0xc8a5d2c1310dee)) (q (w 0xb245a9809f025a 0x16fc621432385b2 0x14942b3859697db 0x12b436785dc8a4b) (w 0x3106582871e9827 0x14725c8c6691721 0x26a206cc49d01b2 0x205c1cd804d0dde))) (q (q (w 0x89c512449d8852 0x1c4c3778c2a9353 0x26c04e83749857 0x239c19a88928137) (w 0x2bfe2968afe9887 0x1bcc31883d50c31 0x13842a68c828c33 0x1d8c4f84c4d8926)) (q (w 0xc6e51d831a98db 0x185a442c8851755 0x171c11982210736 0x2bce17a8af29477) (w 0x2eae13380bd04d5 0xf22641c2f30735 0x9541904c958066 0x1c4c3a6425585e6))))) (q (q (q (q (w 0x13844ee42f38af2 0x184c1fb861a93bb 0x1c9c36f85f09933 0x9ba51fc671147e) (w 0x1bc1374ca980da 0x32c632386a0995f 0x340e23184610e91 0x1cea687c2f11069)) (q (w 0x344660b87870ade 0x344e1b2869d0e95 0x12f425d81010731 0x345e1ea840a9a2b) (w 0x102468cc4490791 0x347628f87289a37 0x316a531c23114c5 0x29f417c82fb043e))) (q (q (w 0x3f44464d1f90ee 0xbbc5144d219016 0x87c11788049453 0x349629785969a47) (w 0x9ba693c4490d8d 0x1a3439c4d298466 0x6bc39f4d2b869a 0x94c309831d0642)) (q (w 0x34b612983208e7f 0xc6133803104d9 0xc8262cc2f118b1 0xf1a697c04d009e) (w 0x34c625f84bd088e 0x34ce10f822f0739 0x161a585c4971616 0x34d63a587490366)))) (q (q (q (w 0x100269bc5430a39 0x34e61c6838506ca 0x3486446810f1a41 0x1cda69dc6470d8d) (w 0x6cc26f4d3d8df6 0xc840d7831c9a7f 0x29fc36584ca9a83 0xea44d04d438ad6)) (q (w 0x27bc17e4d45874a 0x2bea4f7c02f0066 0x351e3108afb8b7a 0x352623581cd0b35) (w 0x352e24d813509bd 0x2f224f2c01713c9 0x9343094bc98c42 0x3b45734d4d8b9e))) (q (q (w 0xaa42e382569a9f 0x338c01e826f0bde 0x10026a8c00f005e 0x354e1c283870592) (w 0x18616c806104dd 0x1cb26aac6e909a9 0x1c41354d578aba 0x2e2c04f4bab9756)) (q (w 0x1441eb4d5996a6 0x327e3158c9e87af 0x354e6a98cb316a5 0x2b126adc6f90e55) (w 0x159c6444ac58c6e 0xfdc26c4c898ad6 0xb645cb4d5d89be 0x357e16c8ca8972f))))))))) (q (q (q (q (q (q (q (q (w 0x327e12986f5193d 0x2012660ccc1099d 0x35864a8801b0032 0x329a6b1c3cd1269) (w 0x27440fa4ca7823e 0x4f65c4813c93a3 0x4246b2c22f05f9 0x35a636c89f49acf)) (q (w 0x17826b5c0e502c1 0x35b62de8621074e 0x1b5c39386511601 0x25440088d609adf) (w 0xf6602883d89ac3 0x20b21edc05107b5 0x23645d6482d80a2 0x2ec64518bb0975b))) (q (q (w 0x2f12491c5cd1245 0x30144fd4d718ec6 0x30160828c0c93f7 0x2642606c1131895) (w 0x18b42c149918ce2 0x312e37b8d4a8b07 0x2f02579c6f715e5 0x1243c74bc18cf2)) (q (w 0x2ce63398b388f1f 0x2bb256ec5c715b9 0x1bbc6854aed8dee 0x344e3ae8d129a17) (w 0x352580c6211601 0x19ec51640d585ce 0x34361998d0c945b 0x28ea4f2c01513c9)))) (q (q (q (w 0x2ec4e84a3b8c56 0x2af65628abc93a3 0x31ea51bcd2f146d 0x1d5452a4ac5872a) (w 0x31ee0078ce094ab 0x2f0a644c4591911 0x1f0c48b4bc388b2 0x338622c8cea922f)) (q (w 0x35125e6c4591799 0x11642854ceb8722 0x2fe66008bf88a17 0x241a174c39105d1) (w 0x118c30a490788b2 0x14430a4d4588be 0x1c4c5d64d4b809e 0x124c4ee4d738e22))) (q (q (w 0x35607380d493bb 0x241a644c3931911 0x1514392490797ea 0x1b942f54bf5934e) (w 0x19ec3348c249aeb 0x2fce11e8bf29aef 0x35e633986651849 0x1fa421584290e29)) (q (w 0x84c15883728e2b 0x49a6bdcd41063a 0x22ca6bec78b0f32 0x2d6a6bfc34b068e) (w 0xbbc17d4b5b8936 0x360e33387269b03 0x15246c2c66717ad 0x1d8c39487270f1a))))) (q (q (q (q (w 0x36262a487289b0f 0x15245eb870d1b0d 0x355e3b1872d1aae 0x199c5eb870f1b11) (w 0x355e3b18d570cee 0x225411a8c5b0601 0x340bb88b30666 0x355e6ab88cb001e)) (q (w 0x347a6c3c22f0601 0x43c07e883905de 0xb6c1c64d1f82ee 0x362e36f874c9b13) (w 0xe341c382df14e9 0x363e11788389b1b 0xbea403c08d100d 0x355c41c4d1f9a3e))) (q (q (w 0x347e68f82ef05e2 0x1cda6abccf705fd 0x30ba6c8c73b054e 0x1ec14d4c2f85de) (w 0x365634a874e9b27 0xe0a6cbc6670e59 0xe9c6094d9985b6 0x9a26cec6251b37)) (q (w 0xac41494d9f8c6a 0x2c543198d749b43 0xf6426f4d758982 0x1b1422186be9b47) (w 0x369632d8b8e8887 0x344a6d3c3c311d5 0x9dc1494da98dc6 0x322664486049b57)))) (q (q (q (w 0xc0417c82ef18b5 0x36b624284aa98b7 0x36be2aa84310e51 0x2f5a5dec0e71779) (w 0xc326d8c5450aae 0x283417f4db386a6 0x1c9c2268728941b 0x36de340801a9b6b)) (q (w 0x36e6341866f0035 0x177a6dbc66d1b6d 0x121c4c44dbb842a 0x36fe0728c409b7b) (w 0x6a6e0c1050601 0x23626e1c55d0a92 0x2c746324dc5865e 0xc0450b86390d66))) (q (q (w 0xb8c6d94dc78882 0x35163178d449b67 0x3726173811b0621 0x2cfa6e5c1150fd5) (w 0x23c259fc63505b6 0x36ec17c4dcd8672 0xbb4681809a9b77 0x16f41c28dbb0dba)) (q (w 0xc8406b87ea9b77 0xbe417d809b045e 0x1b5c3858a29070a 0xb6c30e8dbb0dc6) (w 0x1174231876318da 0x26e6a289490ca2 0x373e46c832b11e1 0x28f26e8c2151585)))))) (q (q (q (q (q (w 0x1d546814dd3842a 0x26c6e74d038e16 0x26e2128427177e 0x375631a82310881) (w 0x1074342894d1b9a 0x228c04d88a3084e 0x228c1bb8dce8137 0xbe43718dba9b9b)) (q (w 0x1874317825d1292 0xb6c59f86c5128a 0x11742318dcd11e2 0x1a1259fc09b0ca2) (w 0x10743b1894d1a1a 0x228a6ddc8a3084e 0x2eb26e7c8f10672 0x22fc1a5830d05c6))) (q (q (w 0x23c42128427083a 0x2b0c4a44dd792a2 0x8f46eb82531ba6 0x373c4a68bbf0eaa) (w 0x36ec3288425084e 0x24e204dc09b167e 0xc044a081130a5a 0xcbc44288f10ece)) (q (w 0x2364380871f066a 0x1094213841d0452 0x109433c8d770ca2 0x28a412b4b3f8136) (w 0x18bc12e809d147a 0xb44231845d0d8a 0x23c259fc09b167e 0x2b0c10a8dc51b8e)))) (q (q (q (w 0x25146a289490ca2 0x19e46bb8b3f0cea 0x137a04dc09b084a 0xe9c2f24b3f8232) (w 0x29fc67685969a8b 0x322c6034ced8ad6 0x8d43f54c8b947a 0x13243044dbb8446)) (q (w 0x374e10a83009b8f 0x2b845018dd781ca 0xc026ecc52d074e 0x8bc3f54ddb8452) (w 0x1fae4ec83011452 0x1fac4ec8a291b95 0x8ac01a829a8fd7 0x8ae1158d929b97))) (q (q (w 0x25346ec87eb1271 0x1b0c3b387631282 0xb6c4a28949124e 0x23c431a862f0c72) (w 0x1fae04d845d08c6 0x1dea451c2d11145 0x37143f54927839a 0x25443ad874e9273)) (q (w 0x118423183430696 0x252647582fa928b 0x1faa6c9c32b1759 0x36ec17c4dc59b9a) (w 0x23645ec893d1896 0xbb44a0845f08c2 0x340e3788d029b77 0x25346818dbb12a1))))) (q (q (q (q (w 0x37361bc873a9b77 0xd2c4a887550e9d 0x376623084630686 0x135c08c89f91759) (w 0x10742ad863909fa 0x117c212842708c2 0x25042b5893d117e 0x377e1968bac9bbb)) (q (w 0x165c6ee8de1910a 0x109c20e872b0a3e 0x1b0c3aa8951084a 0x21940e5837b057a) (w 0x118c45f8dd91282 0x27e26eec45d0136 0x29fc46c893d167e 0x24f637086d70df2))) (q (q (w 0x1b0c3aa89511bba 0x21940e5837b057a 0x117c22e846108c6 0x22fc6ec89410136) (w 0x117c230893c90cb 0x9fc114829488bf 0xcb4442810514ce 0x274213841d11b2)) (q (w 0x117c39386bb084a 0x22fc6ec89410136 0x9fe3aa8726813b 0x219404e89510e16) (w 0x1fac04d8dc51b76 0x378204ec939129a 0xdec0db85b50aaa 0x118420e88bf128a)))) (q (q (q (w 0x1b0c15e8425084e 0x117404d84630ec2 0x16d42aa888488bf 0xd1c1bd81b7065a) (w 0x109c22e8461083a 0x340c4a88bad084a 0x1094213841d08be 0x118c3b086c3057a)) (q (w 0x253404e845d0136 0x228a04ec7eb1272 0x1d8c47888d90656 0x117423186c10d7a) (w 0x373a20ec09d0136 0x27436082db05a2 0x2534231845d0136 0x8c4649409b883a))) (q (q (w 0x107608c84d0813b 0xc02212c5c10405 0x125c1ce44278212 0x117e0828c0688bb) (w 0x632230c56b1541 0x132a231c10f00f6 0x1c413246bb879a 0x243d3821a8fd7)) (q (w 0x1e9e11784268013 0xf1a432cad109ad 0xe8420448a3807e 0x236601289ca917f) (w 0x2212478c2ed0ee1 0x24e62ad85450aae 0x22442ac85471849 0x10d42cc493d92b6))))))) (q (q (q (q (q (q (w 0x146437544358b2e 0x28ec55e8baa8a33 0x296c63f49418b8e 0x12f24a2c4bb097a) (w 0x25024a6c4bb007a 0x14540ba462b8c56 0x358228ac187031e 0x345a4a0c5490cde)) (q (w 0x263a4a8c0670772 0x26c04f498f8136 0x26f604d89bc813f 0x2c7a517c09b145d) (w 0x26c51b4a3b8136 0xb1e04d82c6946f 0x29d2538c09b14e1 0x26c5a64a758136))) (q (q (w 0x28e604d8a38957b 0x6a58fc09b16a5 0x26c57c401b8136 0x6604d801895f3) (w 0x2f92008c09b0021 0x26c5f74b4d8136 0x2ad604d8ab496a7 0x29525f2c09b1949)) (q (w 0x26c2004a558136 0x2fbe04d8cd08803 0x354a63fc09b19ad 0x26c6ac4ca58136) (w 0x28fe04d8a3e99a3 0x3632191c09b0645 0x26c69c4cd78136 0x345e04d8db69a07)))) (q (q (q (w 0x370a69cc09b1b71 0x33ec26a409b8136 0x354e3fd857499f7 0x30926acc5571775) (w 0x1a643094d618e22 0x36de1a1831a9b1b 0x6640a34db9847a 0x370e28787489b77)) (q (w 0x37164aa8555110d 0xc6a6e7c647085d 0x290a6ecc04d009e 0xf6426a42ad855a) (w 0x377634e809e9487 0x3786026805109b5 0x30726f1c7551841 0x6c3f84c1d8cce))) (q (q (w 0x379e3168b229bcb 0x37a634c862d0d79 0x27826f5c6991a15 0x4440749e18eb2) (w 0xe626f6c0190036 0x10bc6f7c0190036 0x164a6f8c3c30782 0x6c00e4df388da)) (q (w 0x205a6fac0190022 0x37de00880190036 0x25f26fcc4e70b6d 0xbd4641497d89c2) (w 0x37ee24d86ea9907 0x24f26fecdf10bdd 0x37d26ffc49f1272 0xc46414df58aae))))) (q (q (q (q (w 0x380637382530c2e 0x380e2a4855d17ad 0xab2702cd1f10ed 0x1f62703c7590e16) (w 0x173430d4e098b1a 0x1a6430a45cd8d3e 0x184a705c62f0d3f 0x1d22416c61b105a)) (q (w 0x22c2706c70b0eae 0x36d439388931282 0x7740b249418e52 0x3846035809e9c1f) (w 0x1d3a035c06b1c1d 0x383e1a186870ac6 0x29c2535c24b14d5 0x1afa709cd2f157a))) (q (q (w 0x262a062c6bd018a 0x6c4054e15956a 0x217a70bc0110032 0x4ac0b04e198032) (w 0x1c4c2c087489c37 0x12fc0198d309c3b 0x7a40eb809e9c3f 0xf0c11c85f09c43)) (q (w 0x388e16f86c68473 0xc8a26ec71109b9 0x19b42f84e2584a6 0x2fe05f86c09c4f) (w 0x3866008801b1c31 0x38a608081150fd1 0x35ea544c1131511 0x94c17685cf043e)))) (q (q (q (w 0x38ae1178d309af7 0x2a8c6254e2d85fa 0x38e24d813501c6 0x20a20eec1dd146d) (w 0x772081c0f70206 0x1f5439b41dd82a6 0x55470a4e2f9b22 0xfc56e41559a82)) (q (w 0x38c64c88671078a 0x2b82719c1bf0b2d 0x95271ac3a716ea 0x162426f42558dea) (w 0x40e08381029c6f 0x38c271cc6790e55 0x2f6443c4447888e 0x10cc6434bd99112))) (q (q (w 0x164c381870507a2 0x15ac53f8d4315e2 0xe4c6a1890c990f 0x2f2e22b8bca9c63) (w 0x1f9271dc56b1999 0x10d62cb84350a42 0x20b23e7c7cf0f59 0xd0c343831d0dce)) (q (w 0x94c37a8a7f0e6e 0x23d446787070ad6 0xe7c15c882c9c7b 0x94c0aa8c7c905b) (w 0x55637a82ed1a5e 0x145628a81ab030d 0x384271fc79717b9 0x1242684e118096)))))) (q (q (q (q (q (w 0xf344404e41808a 0x11844534e43911e 0x391e338872a9c8b 0x6fc233868d198d) (w 0x165c2c9873b0e7a 0x15ac2654e499a92 0xe561c98395121a 0x221c4df83371149)) (q (w 0x3e4084810d1052 0x34fc04f4e4b85f6 0x56c0318069073a 0x774071824b056a) (w 0x1bdc697831f0642 0x1a245e141dd8262 0x137a69fc7391a56 0x308e24286cb1846))) (q (q (w 0x2272071c2f501c5 0x147c4ea489d873a 0x18224eac89d101a 0x1b2c367873b1b72) (w 0x4140ee4db98996 0x14bc72441dd85da 0x21e446a882111a2 0x1cec39e870708b6)) (q (w 0x1cec38388e29c93 0x1c1c46d4e499c92 0x39261a18e490e76 0xe74726c10905f9) (w 0x158c26f8c4b1a66 0xc7c1ec81dd1c92 0x13942758a471a5e 0x392617681550dee)))) (q (q (q (w 0x2816311861f1409 0x2814498862512e1 0x393e56b84f4940b 0x20a2728ce4905da) (w 0x3e4084880d13ae 0x13c422f8c071452 0x3e408488169ca7 0x394c2b58c071452)) (q (w 0x2752724ce511c92 0x8bc40b845f0ad6 0xbb427a82fd043e 0x87c117881693ab) (w 0x20a2729c3011ca3 0xc0472ac21f045e 0x13c472bce5308c2 0x4c4094814f13aa))) (q (q (w 0x27567248119009a 0x3941d389b311f1 0x14bc61184ab0952 0x23b41a181dd10f6) (w 0x13ac18f88f307b2 0x55417686f709ca 0x8f46db873a9367 0x23e42658bc90d96)) (q (w 0xf3408682fd0462 0x23d417688ed09ea 0x117c692887a9847 0x1bc2b5815b036e) (w 0x21ea692c4f111e6 0x3494072810517a6 0x308c27888f3090e 0x23ec4d988f50ad6))))) (q (q (q (q (w 0x20d24d9c9d502aa 0xbf4611c21f045e 0x27544d98129029e 0x1ea412249b385da) (w 0x361c00e49d58eda 0x42400e40e381c6 0x38c6dbc0f91a4b 0xf6472786f7148e)) (q (w 0x8bc00e40e385da 0x18e41354e49843e 0x424724801d0496 0x38c0378c0701f2) (w 0xbf2071c9b302aa 0x38c094814f1c92 0x3932071c9b305da 0x158c62588051a46))) (q (q (w 0xbb40ee889313ae 0x13ac523895d07b2 0x25bc37b813109ca 0x123c06484ce829f) (w 0x1f94400869083bb 0x2b0c15283a50caa 0x2ca46a386050bc2 0x8c445889750b7a)) (q (w 0x43417e82150452 0x24d427a8623079a 0x259c4b7894f1242 0x4145e988929243) (w 0x25742438c0701ca 0x25bc176892109e2 0x23fc0a7896712f2 0x3022071c0e302aa)))) (q (q (q (w 0x11942cd414f8ace 0x2486058859882ab 0x5840af80bb146d 0x320a4d9c6f70262) (w 0x18cc202406580ca 0x1941ec4bd38776 0x4c45f789b302c2 0x14bc53d40658dee)) (q (w 0x414086887b11e6 0x2dc45784c0981ca 0x4241cd4c83890e 0x2fbc12a80f91c9b) (w 0xbb437a81311366 0x35662a28d5884ab 0x10325f7c13117dd 0x10746dc4e4f88fe))) (q (q (w 0x36e631183cd083b 0x396e4978e598ad6 0x58272ec96112e2 0x376207bc12901ee) (w 0x25404b837386e6 0x58c0618a369cbf 0xefc5208c790252 0x18dc535840d0816)) (q (w 0x15ac20e4c7980de 0x1792730c61f079a 0x18e47274e638742 0x13441e689289c9f) (w 0x41c58b4e659542 0x2cbc1e285ea962f 0x2cbe0258160878b 0x220472186230839)))))))) (q (q (q (q (q (q (q (w 0xeec31b840a883b 0x42c1cd4e4380de 0x396c4b0410b9422 0x41407b8e529423) (w 0x22244d18ae69cb7 0xe9c2f082151cb6 0x268e17689531256 0x58472bc1191cad)) (q (w 0x395207bc10501ee 0x8f413282151ada 0x2ad40948d471cb7 0x2bea733cb8902c2) (w 0x396a57dcc7d047a 0x2bec0968d47156a 0x24a257dce6701f2 0x3dc57d888113ae))) (q (q (w 0x28442de89a30ad6 0x35aa07bc6350c3a 0xe9c5508a1d0232 0x2564498856b1423) (w 0x18d407b897112c6 0x4b451b8b9881ef 0x58257dcab505ba 0x1fc26b5c0f90252)) (q (w 0x3944407880b1cc2 0x9bc539822f0462 0x35ac17680f715f6 0x187c2de89a281ef) (w 0x397c07b49a392c6 0x3de07183d917de 0x4640b08a471a49 0x24b44af83cd1676)))) (q (q (q (w 0x2fbc07b896b12aa 0x3de1ec80e31ad6 0x258408486351ad1 0xbb472889a305fa) (w 0x27d24d1c6f71ad6 0x8c431a82fd0212 0x275c662841c9a4b 0x39642b582ed1252)) (q (w 0x25645088930883b 0x15ac692841d12e2 0x268e36c82ed1346 0x284608289d71101) (w 0x3dc4d18e4905f1 0x3de0718d6b05da 0x1945f78a471c99 0x8bc13740658262))) (q (q (w 0xbb431c8afb143e 0x1941ed89a398f2 0x3dc0718d6b1cbe 0xefc027839895f7) (w 0x102c50f89f314d6 0xf6c6b386391ad6 0xbb407b8afb0dee 0xe6425f40f781c6)) (q (w 0x359c026821f1a66 0xefe086816105fa 0x3940828ae71111 0x397c6a08e148817) (w 0xefc07b86f504a6 0x3de17680e31ad6 0x205c523814d1ca5 0x395c523414d80c6))))) (q (q (q (q (w 0x15ac6dc87f11422 0x28445e888e29423 0x28461768a710686 0x28444ac8db91251) (w 0x18c025814d0ad6 0xfa20a6c06f00d2 0x25a430f83cd074e 0x25ac4aa892d12be)) (q (w 0x14c478814d1423 0x3dc03783d917de 0x28dc0af414d81c6 0x38c0a680f90252) (w 0x53607b806905da 0x1b6403782ed1a49 0x394420582fc943f 0x203a205c9531256))) (q (q (w 0xbb4205841d1452 0x14c50f8a111cba 0x286437b806f00c6 0x53607b82ed029a) (w 0x87c118845d1a61 0x18c025810d05fa 0x35ec416440b80de 0x31f46a08129013e)) (q (w 0x1bd412a825314e2 0x18c034840b029a 0xbb407180f70096 0x36e44d188ec81ef) (w 0x1941ed88f50ad6 0x3dc47d88f7104e 0xbf20a6c0e31ad6 0x23d441a821f1812)))) (q (q (q (w 0x35ac0a686f71ace 0x3dc47b82ed01c6 0x23d437b8bee829b 0x1bc47683d91cb2) (w 0x23dc07188fb029a 0x95471e414d81ee 0x3dc47b80e3029a 0x102c6b583be81ef)) (q (w 0x38c07b814d85da 0x956094880481ef 0x26cc26c80e51b59 0xbf220ec6f70262) (w 0x11761768d6b1a46 0x94c63e8d7b04a9 0x19212ac9790dea 0x38c22e40658dee))) (q (q (w 0x394255445d81ee 0x1944b3848708ba 0x25bc22f88930a5e 0x19607b80e31ad6) (w 0x348c032862f14b1 0x19607b80e31ad6 0x12ac59d80e516d1 0x10744b38487079a)) (q (w 0x24d412a85970ac6 0x194031806f13a2 0x117c44981c50a5e 0x23fc4b780e305da) (w 0xfec1ec406581ee 0x3dc032895c84ab 0x181a032c0e3029a 0x227a071c6d50e66)))))) (q (q (q (q (q (w 0x2eda07bc8ab074e 0x1cf4381881d08b6 0x31c21fdcc71153a 0xe6c38384df0ac6) (w 0x1ba436e8c2f19ee 0x1f9220ec2ef05e2 0x1c1464387cb0a56 0x29fc22b83d10e06)) (q (w 0x11762628e311c76 0x248222fcbcd07c9 0x443f840ad815a 0x1782416c66f0032) (w 0x10cc2544921842a 0x274601c83c69347 0x1b843878df10981 0xc4a508ce4717ce))) (q (q (w 0x1ce250cc045008e 0x6fc4934a1f967a 0x28de2a28df4924f 0x198a52cc6dd1aa9) (w 0x280c1d58a6b9876 0x1e540924a719586 0x89c11d880e95f7 0x2ede11a82fe96d3)) (q (w 0xb843748b37061d 0x165a604c6dd17df 0x1cac3ee851f124e 0x2b0c53886510cba) (w 0x1cc46444c3b8e2e 0xb041bd47318e06 0x1a245388c79839a 0xeac39887391a7e)))) (q (q (q (w 0x187c2b38a03074e 0x2c43d847318b7a 0x31f65f685e094e3 0x135a643c6671171) (w 0x4245f84c89825e 0x121c24581249a4b 0x29ae21b8a6a9a83 0x22bc6aac32f112d)) (q (w 0x2ece5d984d89ad3 0x1dea6b5c55b1421 0x1a3c3ea880908d2 0x1664152860308d3) (w 0xc344c284cb0e7a 0x1b3436587030e0a 0x35ee2b5834b18e2 0x316a64ecc9d0e75))) (q (q (w 0x363a62dc87714fa 0x21dc62d8a7d043e 0x316c19688b298b7 0x33526c7c065116a) (w 0x116439e4cd58c6a 0xa450f4db988b6 0x1e443c580f3054a 0x32409287950f32)) (q (w 0xa943c540f39b72 0x1b2c6a087390f32 0x3ce6dc80f30956 0x1072146c28d0bb9) (w 0x4146628301045e 0x12ac297880c8f23 0x28a417d80e501f2 0x1e661708d670da6))))) (q (q (q (q (w 0xbe418081090839 0x2a74301830c883b 0x15ac22e8e3b0e7a 0x29f4729445d8696) (w 0x1e9c41a4a1f820a 0x109a6a0ca291436 0x28a450d88291caa 0xdec058859a9beb)) (q (w 0x1f5439e40b1839a 0xa941fd4e3d8a56 0x38ec39e81cd079a 0x15ac6bd845d130a) (w 0xfee1a58db91432 0x29c222ec29f14e1 0x29c61bd859b0542 0xc3a6bdc56f1c65))) (q (q (w 0x280a079c30d01e6 0xfec6654e338432 0x166a1fdc34b0ad6 0x71422ec37b08ba) (w 0x2c46bd830d01e6 0xe445784ccb8696 0x33143cc4e4d87f6 0xcdc665479985c2)) (q (w 0x39346bd80b101e6 0x3ce1a58db91432 0x10723c8c791143d 0x1e444068889045e) (w 0xfea20eca1b1452 0x14bc20e84c51c62 0x1e6418780f30232 0x363c032834b027e)))) (q (q (q (w 0x3ce0fd824680cb 0x2bda1fdc6251c69 0x1a24322441d8c3e 0x1e662e38a628f23) (w 0x1966fa80651a81 0x27a50fc2291b81 0x1ae082806b1712 0x1e62531cc811991)) (q (w 0x1e341e347998c5e 0xbec11786e311d6 0x156c0838d6b0602 0x13945ec806509e2) (w 0x8bc67b4af780ca 0xcb40868e4b0602 0x2bdc0bb8065093e 0x1ba458b8a0895ef))) (q (q (w 0x43418082fb0452 0x38b257bc06515ee 0xefa58bc2fd0462 0x125c58b4bd98816) (w 0xefe086840b077e 0x102e514822f10fd 0x31bc640c30113b2 0x19457b810d1997)) (q (w 0x2bde3128aa480cb 0x350265ec4951979 0xcb4445406580ca 0xbc407c82fc9ad7) (w 0x38b672483009b1f 0x237c6b581051436 0x2012032c06511ee 0x28a450d8d23084e))))))) (q (q (q (q (q (q (w 0xc02032c0651ad7 0x1cea718c1090476 0xdea71ac7050ace 0x1ce2661c1491986) (w 0x1dfc02f4e4b94e2 0x199c70c4e4d8eda 0x1ca439385491ca7 0xeac2574e578f1a)) (q (w 0x1c71d81269cb7 0x111c4c840078726 0x29c0a343939842 0x15742a48bba888f) (w 0x17c3c087e29cbb 0x2ac48283e308da 0x1e06257859b0292 0x37ca72fc2a30c0d))) (q (q (w 0x1f8e3bd8bc30fc6 0x7140fc8c0510a5 0x24141d6859b17f2 0x21bc69f8d2b0746) (w 0x217443185d51322 0x12bc1d08d7b1022 0x39425586cb0e76 0x8bc635885e875b)) (q (w 0x33524c8c301043e 0x1cea5fcc6710462 0x2b0c39886511ab6 0x8bc42f4cd58e2e) (w 0x26426adc301043e 0xd1c42c499180ca 0x94c18688569be7 0x21844378619047a)))) (q (q (q (w 0x21a41fd87310d0e 0x121c436873b0e72 0x12ac1d686d30d96 0x217443187170162) (w 0x30121d6c0e51022 0x14bc398c8531452 0x21ac4c88df3075a 0x19dc39643ad80ca)) (q (w 0x1e024c8c55d10bb 0x283c0a48df3804a 0x208c5214e618a5e 0x208e27e889f1256) (w 0x18cc59c89bb1761 0x1b8436b870f1046 0x208e7238be70dbe 0x1f943c28703186d))) (q (q (w 0x290e23687e10fbe 0x11b438184350fc1 0x10d62b885990e76 0x1c141a087bd0fb9) (w 0x1ec23f0c7070e06 0x1b02605c7e11816 0x1a1c47086710c6a 0xcac15f8cc70e72)) (q (w 0xdec56582bd1816 0x36e40bb871707f6 0x119c2328d491af6 0xeb40e580430b36) (w 0x80c12081269ccf 0xa0c3cb89ad028e 0x29c43bb84691396 0x1b2c36787390542))))) (q (q (q (q (w 0x241425480ef0da6 0x2b2c52184130866 0x35ec0a78db9177a 0xdec2cb856b0b36) (w 0x10c141c0b10396 0x29c61d68e670396 0x1be43f08e391135 0x135c4b04e678e2e)) (q (w 0xfac1f386250796 0x5240a384a70232 0x163c15087b1154e 0x29fc39c85630ade) (w 0x147c0218e670e76 0x72c1bd8db90a56 0xe442f1891487cf 0x1f5461d88e09cd3))) (q (q (w 0x1be436487031cd2 0x1484295873d0e76 0x30ee6dc851f17f2 0x39ae3648e69198d) (w 0x23841d386250bb9 0x15bc6dc89e70c7e 0xe5c7344e6d8e72 0x15bc7358e6d1cdf)) (q (w 0xcac14482bf1876 0xf7427e83e718f2 0x14ac021817700ca 0x29c428f8bf90a42) (w 0xeb40e5837b1b72 0x19445f685e287cf 0x30ee71c872b1156 0x30ea736c6e305f5)))) (q (q (q (w 0x129c7368e391136 0x52407280ef01ce 0x15bc15087b1154e 0x10c733873b0e72) (w 0x147c5fc85210a56 0xa860e5837b1b72 0x1cec21a86c91cd1 0xebc4e58148886b)) (q (w 0x23842f1c5e3094e 0x39bc5e14c3b8c7e 0x15bc73587391876 0xcac14482bf086a) (w 0xdec1f382a118f2 0x72c02181771b72 0x147c5fc852b075a 0x2fa413443e794e2))) (q (q (w 0x268c3f0443581ca 0x392c4d1cacb0d96 0x72c2cd8d7b1b72 0x5241f18a4294e3) (w 0x2c40768a0f120a 0x2b2c5388d7b0b36 0x24160e5814f1b72 0x1c5c482852f0541)) (q (w 0xa861d681cb0086 0x331c3cc8d3f111d 0xa0c1fd8467111a 0x72c6bd85970b36) (w 0x38f2141c87d1b72 0x178a233c52b1786 0x1cec2ef856f0c4a 0x335423387030b7e)))))) (q (q (q (q (q (w 0xa0c28f8bf9111a 0xa2415f82c110fa 0x10c1f382a1066e 0x72c0a7837b1b72) (w 0x1ee41a04283875a 0xd3c1a382a18f16 0xb060e58571069a 0x49c1a087b50f29)) (q (w 0xd2c16080ab028e 0x166c5de834f068e 0xb060e585970ad6 0x52409380ab1c7d) (w 0x15ac16080ed0286 0x2ef42b885970b36 0xb061a7834b0396 0xb021f3c2ed1325))) (q (q (w 0x72c02182830e2e 0x234463e42c1875a 0x1a241e8446791c2 0x1c0938bcf1c76) (w 0x2ac2358737028e 0x3fc23340078b1e 0x158c2b5805b1046 0x1d400385990166)) (q (w 0x19407780e7094e 0x14ac73385210086 0x1f343de851f0ae2 0x1ee43c187b70f2e) (w 0x1e29787170682 0x1b5425685bf0765 0x15ac09380d10916 0x2f3c02d80a700aa)))) (q (q (q (w 0x1c60081430292 0x1edc3de87c70f2e 0x14ac1a583411cce 0x14bc28f85710542) (w 0xd3c1a680430582 0xeb40e58283068e 0x8a450640078e2e 0x39444b80558cf2)) (q (w 0xa8400380a90292 0xd341a787170ae2 0x14bc1d681cb0086 0xa0c1a382c10a3e) (w 0xbb468082fa800f 0xa041a38d7f1412 0x1fe2003c283000e 0x36e4605407585e2))) (q (q (w 0x5246f984ae824f 0x1c1f388a88507 0xfdc1fc82688543 0x1ba45f784df09fa) (w 0x2a9c28542c18dba 0xb0417f80e50292 0x158c41f837b057a 0x71c0a0850a8583)) (q (w 0xa944af82290582 0x1cec57e8119047a 0xd444fc8db30e72 0xd2c46f870705c6) (w 0x1c5c45482a1118a 0x1c1d68065107e 0xa8619588de8283 0x237a0a0c0070282))))) (q (q (q (q (w 0x1c0a08341865a 0x50615989b6800f 0xace5c2844f16fa 0x1f821a6cd7b1c95) (w 0x1bec48e89050a56 0xeb632c871e869f 0x5221fbc6530e3d 0x15bc09380a91726)) (q (w 0x14ac1a7873b06f6 0x22bc48282290a5e 0x72c021891d1296 0x1cec22c834c8153) (w 0x2a437d852d069b 0x2a654981cb0086 0x2a41a7c3391535 0xfe6087887e8153))) (q (q (w 0x2a4637834711c9 0x1362054c065000e 0x1b1a233c49b026a 0x1b9c4dd44a78cea) (w 0x1146be458f8ede 0xec111887e808b 0x178e17c82fb14fa 0x1cbc1bb849f0151)) (q (w 0x1cde5c984ae8153 0x2a410a8a3d1afd 0xfe61fc88908f07 0x224462c83011452) (w 0x34e413d82988f17 0x26e0c285490136 0xd3418080e51609 0x8540e2852f066e)))) (q (q (q (w 0x1cbc03288110152 0x1943c1873106ee 0x85418083770e5e 0x2c141a641c58152) (w 0x1cec2b7812684f7 0x9ec297852b0fc2 0x72c1bd8149154e 0xd344d1859a824f)) (q (w 0xa1c5c9812684f7 0x85448e894b06f6 0xdea14cc1cb0086 0x49a1a6c1cb050e) (w 0x49e6dc834d1802 0x7140e5804301ca 0x1cc60548c6f0f06 0x1b5444d8bed1155))) (q (q (w 0x128c71c8e671c8e 0x53c13d851f0a56 0x39c0778db9069a 0xb84371812701da) (w 0x72c021821505fe 0x31bc3c181c50532 0x28aa021c7310152 0x2fcc39c40a9844e)) (q (w 0x71c3c341279b66 0x9ee1a388de838b 0xa66021832f11bd 0xb0401381c70a15) (w 0x7ec152895f0012 0x2bf408c811b047a 0x36cc1a887390e76 0x237c38382e313f2)))))))))) (q (q (q (q (q (w 0x1c1f38341118a 0x8a413d829912da 0x21ac488883f1152 0x1cbc1bb849f00ca) (w 0x1e02182a10086 0x8a410f822f0ff1 0x9ee37a87208087 0x177214cc22f1019)) (q (w 0x121c35d42a1917e 0x223450f88aa8583 0xd3631c8a068683 0x10a390c06902c9) (w 0x154439247319436 0x1e566718baa8f07 0x27a3ccc24b04cd 0x1ee631c8ab51952))) (q (q (w 0x2ad43dc824f04cd 0x16401647e18c72 0x1a82016c0730432 0x1ce36286c70cce) (w 0x1ca408ca5b0791 0x1772039c24f04b2 0xfe2411c391072e 0x1f521fcc89101fa)) (q (w 0x1504442483f854a 0x15445d748bf8cde 0x241633c890b0e5a 0x24462a886830e59) (w 0x257e386870f1109 0x257c39488bf0e4d 0x20b245fca091222 0x3792416c89f1a72)))) (q (q (q (w 0x2ec24d1c0190022 0x6ec0e24a078cfa 0x283632485d2838b 0xeb2515c6f7159d) (w 0x1cc451e43ad8a6a 0x35a450f88788e63 0x3b40a14a43865e 0x31dc1874a5b8382)) (q (w 0x2b3e1768c2e94e3 0x35e24e8c44b13a1 0x19e46bb4b858ce2 0x173637685cc9727) (w 0x387226ec6ed09b9 0x153451b4bab8dde 0x119e37b8466946f 0x393a5bbc1e916ed))) (q (q (w 0x1245e54bcf80da 0x2fa63ae8cd69797 0x38024a8c63112a1 0x1bd47124bef8dba) (w 0x8ce1198d5097e7 0x29aa1cbc39717d9 0x1d844824a6b88aa 0x290e19d8a42920b)) (q (w 0x11a239fc6f50e7d 0xea4016446988b6 0x1ce1298072805b 0x27823f1cc310fc5) (w 0x1d8c5f249e18e16 0x2fe63788e1297db 0x3512521c3391485 0x3ac0164c0b8c4a))))) (q (q (q (q (w 0x1ce12e8072805b 0x1432075c6211add 0x2a74187450d8912 0x33da0cbc197032a) (w 0x8a44c983010212 0xcb419b8859112e 0x30ee514880c985f 0xc02637cca30601)) (q (w 0x331408282f10086 0x32a6708840698fb 0x3316008801b0fd1 0x376409a803b0fd1) (w 0x1bdc17c82fb1452 0x1bd46964a97952e 0x366c0e388d899ab 0x335e0a181451826))) (q (q (w 0x22de4688707116d 0xd32680c6590bb9 0x18221a6c06f09e6 0x24ba024c049008e) (w 0xbf2696c6230c3e 0x217a69cc1090476 0x34c269fc1150202 0x2eba698c06f00c6)) (q (w 0x37c425d4d458cee 0x35be01f83989aa3 0x29ca6bbc7611841 0xbfa6bcc639156a) (w 0xbbc6064d7b8dce 0x34526bec30105f2 0x33c457e4db9929a 0x276408a887e99e3)))) (q (q (q (w 0x1c1c64e89f89bb3 0x33c608f8cf0993b 0x11ba6f2c6730bd5 0x1f72237c7850fbe) (w 0x130232bc65f0cae 0x19cc2f945598ab2 0x137c06f851c8cbf 0x37ce1718afc81bf)) (q (w 0x1b84386870f1aa1 0x38062b18c089aa3 0x384e37285cf1b71 0x32ea70ec6890e71) (w 0x9045644cbb8ad6 0x3896186830f0486 0x2fdc3f28bfd1c5d 0x38be0378a5c97fb))) (q (w 0xddc032800710cd 0x248417e4e3b8e5e 0x4c005885e9243 0x38fe1148a2c9c7b) (w 0x38ec5498905135d 0x1ca46a2872c920b 0x241442985551a8b 0x241671d8a930ec2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,123153825833025),(4,19948899503771746941583364),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(22,3726571090403085459461),(24,127555161342085),(33,11074158636),(34,212949262803023434589264822288),(36,57181517660167),(42,139102986281108),(43,127556302176392),(46,1188963496839159812),(47,1188989885118226436),(48,1044941227429077125),(50,139653010686105),(53,65289410634020263767900294),(56,900803498022609028),(57,77380624540850778849730725),(58,806238902172024876),(64,51989713908682455394680964),(70,14942214005766452543494),(77,76472712330718781350584469),(78,16980418786),(79,95668115996806),(83,53332622319625),(84,129757943210147),(86,53332622581777),(88,436899745752399889),(95,8781713156152967176329),(98,1153052362330144913),(99,7674638256168252833925),(103,1926992330709070757955680631570436),(106,382836206641291283),(108,9224371956933029175443),(111,41543364890752995782598201984075350168),(113,314468205850267247214774861862),(117,77380587620283303802347593),(121,1324114368627269669),(123,8412616112100734443564),(127,860218),(129,729669461565677652),(133,527423212600541440821798543496),(136,6494037635399687618700),(146,10256777031044749778962),(147,4990047236500343923828955613192247),(156,819742003801809042),(157,74356833937019841417511061),(158,534854781217937638013594124424),(160,72242025639115965536231564),(166,118761551487129),(167,572010485097603104),(170,114905475416096),(203,571991241227755547),(214,122610177499282),(226,118477608307068424572575750),(231,1582186419313723367543556622385158),(238,47833453600787),(261,1053968771944571045),(277,1062946280693801093),(281,1044961019846369413),(284,8707894651364685750405),(290,1324087980348203042),(291,1324114368627269666),(298,128108541304969),(299,1035927981531652258),(317,127006345191602),(319,140204713132268),(321,3579082728196762968084),(326,3837377684774584688677),(328,14295474234),(332,743183009428160540),(336,4706034071859358215387355275894882),(342,9445881521096176885894),(343,126456052408487),(345,77379960372502880687882413),(352,463922444504834121),(355,97318390186118),(359,140750441922733),(372,1360489751789420792851608668341622488193613828),(373,549493036313698323),(377,9445881518899301408958),(397,104465886920854),(401,74356059173768195860537478),(416,1026904834391244828),(422,123708548628633),(423,16911966253),(424,32439284260889),(426,69825498406943),(430,2555776747748960717202868393869318),(439,139650863194294),(440,69827175915551),(441,9371810781189899534471),(455,89070240825411),(457,77380587633864480019611848),(458,117656267792451),(459,250093812170447533423001124868),(460,887298196832829572),(461,109412279795844),(462,950348591616016516),(463,1022406185653944452),(470,563017030409297997),(472,11953868503918762827780),(473,11953940561512800755716),(479,972894630923616409),(482,71335183677961896250147016),(483,1026932878649892996),(484,1026937276964839556),(487,179226167279687),(488,179227241021511),(489,179227241136199),(491,14362935495),(492,15436677319),(493,15436792007),(499,1499309),(507,563017030812082268),(508,1134996176539451420),(509,454914145604149284),(512,869290396399935622),(517,138549539258492),(525,14942340130748496445506),(526,60480052568134),(527,923326993851793540),(530,3726467505962992566307),(531,11007107205),(532,986377388634980484),(533,1058434982672908420),(535,128657491853447),(536,139105066270805),(538,70124191539250145991589913),(544,127556302192804),(545,1153052362061488304),(547,3579091706258489786385),(558,16118755623713934373320169327583019014),(559,172881056776391677436787119654297764478982),(560,572010484829167638),(561,990887036314665093),(563,999917878961954963),(564,18445188629502782599727253331441336326),(566,1513254010118275088),(567,237708971168674583382570696710),(570,35738087776294),(577,1008921229187940496),(584,14647120165776485146642),(590,77077212341178725563400278),(594,3837377677628765667349),(595,9445777926760881848493),(600,8560320693827207323812),(619,999917878962077846),(622,1153061708111863998),(645,20604981281222445425494349635869868038),(646,4501428942933745901594),(650,7047376898419024085132),(652,9076816020391130185906),(658,572010485097168925),(669,490942942623146004),(684,7859258844035113263252),(696,6510207008),(697,14462814860124271362078),(698,12913288357382577635358),(705,129208120172745),(707,1008928926708973726),(708,1144037465621479582),(709,1144036915530088606),(711,127558718169236),(737,255045572327589054522597621764),(738,454910297112125460),(742,1148547113099509926),(745,1053968771944571042),(753,1135004974243356796),(778,1071984270166769830),(780,1071983719337238694),(789,74357461333496025029214354),(811,123315045777652445849600045),(815,1044961021390258340),(816,269902968788186869195566759980),(839,1648378493627318318),(840,1648386740300103726),(847,1148545463832068262),(848,1144045712696983726),(861,463922444504809545),(906,628949711360208715355773780100),(912,972865490711117969),(920,12282175532),(923,90166128189508),(927,77682044239945897329746098),(935,1153061708313116862),(936,7674638256168789745804),(949,14352044320389790793794),(950,14499438098204019703812),(951,125906028175508),(952,1876146),(953,14794586003383372529668),(954,14794766178158820032578),(955,14610172612439680614406),(956,15089733908562725355524),(957,15089787958356128956422),(960,29319845709387882234544132),(961,9445872513899808170189),(962,14351918195407746891782),(963,14462598659850004201478),(964,14757800630218742456338),(965,138549471969308),(966,139104999809181),(967,3763523139640452431888),(968,38387896264766051968630826),(970,8560190061397178253461),(971,3252503),(972,1044935730676400291),(973,3219739),(974,563009333559468052),(976,8191322758108935512214),(978,3252517),(979,1253509),(981,3252519),(983,3350823),(984,23575861470594266571079686),(986,3219773),(988,905319193620234374),(990,3350845),(992,2555776748051376657561661292544006),(993,89070240825351),(995,3252549),(996,3187039),(998,3252551),(999,2679079),(1001,9076766462650871070867),(1002,33551602663466231138893870),(1003,14610298737421724516418),(1004,141304223744096),(1005,3219805),(1006,15053020595190753755202),(1008,905324141422559366),(1009,172881056634402425068398018199786461724678),(1010,14499618272979467206722),(1011,89070240825423),(1012,75566940325728392431321220),(1013,60452784982333112796184708),(1016,900808995714924616),(1020,774708206148550700),(1022,69827377856604),(1026,1144003375592931454),(1027,13540261456164526620678),(1029,1026909785281298532),(1030,729668911339962396),(1031,1035916984536039526),(1032,77380587633862829611196548),(1035,963859390498111574),(1038,12214222855),(1041,59380608049219),(1044,954852191243370580),(1046,76473302829213116002795564),(1050,864780198695960640),(1052,819744202422255670),(1055,33551602663466231138893863),(1070,140754468700365),(1071,729666712316706840),(1074,67103352950434535405985812),(1087,1134996176338190460),(1090,1053962173263609884),(1102,66498779121444518171295876),(1105,1026932878649893029),(1115,12214853699),(1116,1053962173800874068),(1119,9445872500150542802972),(1129,1053966022694354972),(1132,23576710124405548151603209),(1141,990909029164671124),(1144,1876151),(1153,1130522268021661844),(1154,954846692409614360),(1155,1416263395516071695166875080784786096824303620),(1157,139104999973037),(1159,1067470223769706644),(1160,1153060607928934573),(1161,67103352950441143751065734),(1163,3286111874179291240596150509764612),(1165,9408852908468805566609),(1167,1130524467246309524),(1168,6567707480166834651204),(1169,1148547113166889158),(1171,123616244075262640916799494),(1180,1139539363417989148),(1182,9298212976966775767068),(1183,141304223498319),(1184,77380624540873864767701020),(1186,5192923331760982463072209833967816),(1188,120960574849172),(1190,990910679573217413),(1192,8523368657784583823493),(1199,1139548708125507612),(1214,77380513734289397330321568),(1215,77380661420835825108852808),(1216,8449599696438547857609),(1217,423386197889835030),(1218,436896996973273119),(1219,990910679572750483),(1220,391858252256043033),(1221,127005875372168),(1222,17181450430),(1223,1013405584475791494),(1224,140754468577437),(1225,1458349),(1226,129754184654988),(1227,9076798002144061595846),(1228,900825486979563565),(1229,633895425966095133300089233584),(1230,5071152112789361013399245108461742),(1231,9445872513899808170197),(1232,2150158270771006118228631549427716),(1233,1053962173263970376),(1234,105565935550609),(1235,140754468954238),(1236,1876131),(1237,9445746397716005183689),(1238,14647012050793696116740),(1239,11543257117),(1240,9445746397716004733073),(1241,7969961814379671527572),(1242,9076798002144061595798),(1243,8707917141872414662796),(1244,131406605836410),(1245,127558718603437),(1246,1013416030708703366),(1247,1417379),(1248,563003286043754525),(1249,572010485164728352),(1250,14295531673),(1251,4058752127205888016406),(1252,117109935079581),(1253,23576710020813959689478148),(1254,1153027620230914201),(1255,562997787881611284),(1256,125357748953229),(1257,16980598910),(1258,163424407381511107640194809860),(1259,436900846606229533),(1260,1745043),(1261,9076770979996407218326),(1262,1139534415213011092),(1263,140204713017537),(1264,1148557007496159389),(1265,1013428677710069917),(1266,1108003168359571608),(1267,2150158270771006118235229424582662),(1268,572024229194063927),(1269,2023572),(1270,16577634457),(1271,1044961018638311557),(1272,1153052362061512897),(1273,125907571622041),(1274,70126147164364328548991108),(1275,8302007716801951219848),(1276,69822948237334),(1277,1157564200911634496),(1278,89070240825402),(1279,954858789118541908),(1280,1022438076189417668),(1281,56631627382820),(1282,1035953272043905129),(1283,76473302901284455144849452),(1284,11544002625),(1285,125355399348268),(1286,1067479570826682530),(1287,436895897662758932),(1288,1139536614571810964),(1289,16980123838),(1290,11878793260),(1291,106114483273864),(1292,4161200135),(1293,1253523),(1294,47834460618772),(1295,11611119769),(1296,990912329042010260),(1297,140754468946093),(1298,1343651),(1299,16911802397),(1300,163),(1301,968374537145335961),(1302,112711553024157),(1303,106114751643782),(1304,83571272851480),(1305,1044941228704391304),(1306,106115154436246),(1307,1139539363417989216),(1308,105015240040582),(1309,628947897159993720095179522198),(1310,1499300),(1311,140754468774052),(1312,574469467638996418572978274436),(1313,138548733780033),(1314,792729752691826824),(1315,135252212474006),(1316,8560320698775009566884),(1317,140750441808031),(1318,127556302250120),(1319,1157564206682996820),(1320,8523368657784919367830),(1321,1022374296796299300),(1322,9408979015304679530630),(1323,1153061709319864540),(1324,999917878962077875),(1325,382841704400756758),(1326,15570673800),(1327,1139539363417530426),(1328,1153060609605869661),(1329,564567156804174040833103331528),(1330,1004400035360940166),(1331,11611168916),(1332,1062977070912282820),(1333,37480722275692617059024940),(1334,15369347208),(1335,127555094233224),(1336,118779397026608461018873860),(1337,127555161317512),(1338,1148524020670529670),(1339,436899746758762521),(1340,14295646365),(1341,50583374045204),(1342,1286291),(1343,572024229395619902),(1344,139101174366368),(1345,110512731111560),(1346,83567246155800),(1347,94568201068568),(1348,1139529467410686109),(1349,563003285440069652),(1350,77380661308241986201305238),(1351,9445881521098324631742),(1352,9408979025751650787518),(1354,8523395679382683590806),(1355,1126018117094793394),(1356,1148524020133937302),(1357,138546787131437),(1358,69825297104947),(1359,468414498119122961),(1360,51682885672982),(1361,139653010940059),(1362,499958389490360388),(1363,35738288791561),(1364,5192928283521803088329183917916185),(1365,486445941273698340),(1366,140754468831325),(1367,1153051260939215024),(1368,8560248627436069265541),(1369,129208187396292),(1370,11879563398),(1371,1108014716520554694),(1372,9445872507302671352016),(1373,1148557008972873936),(1374,1148522920622030982),(1375,90720179093532),(1376,8449599696438547857613),(1377,59380540940324),(1378,262469585527588075253608267780),(1379,1153027620230865041),(1380,1582191373794443236556237485244420),(1381,6174711875),(1382,1040457422434017446),(1383,12013568054),(1384,83015275585556),(1385,15704875175),(1386,17114833116),(1387,14295646361),(1388,6494001601654664929431),(1389,1153051262549885121),(1390,129757876101284),(1391,108308070047764),(1392,454914145604149268),(1393,454911396825079828),(1394,3837377677627759034388),(1395,3726679198787327729684),(1396,436884899660742676),(1397,3579096243393221804052),(1398,7969961829224420925593),(1399,486445941273698372),(1400,50583374045252),(1401,118209782268051),(1402,140204712976574),(1403,499958389288804420),(1404,869292046472691846),(1405,14462634679850527547410),(1406,391847256133091353),(1407,69219341839917901845012500),(1408,486445391383535689),(1409,122602056810528),(1410,67626139820052),(1411,563003285440184340),(1412,972894630655066260),(1413,117112149540998),(1414,81915763957768),(1415,990910129817329812),(1416,7010587004608040829065),(1417,74357129229057803381031049),(1418,67707963425188350933532820),(1419,7969952822025300361364),(1420,9335020892328396300436),(1421,9445800448059164459184),(1422,109961968525449),(1423,869299743725060230),(1424,1153060609405452493),(1425,1148545463832297670),(1426,1044945626281066649),(1427,69827377741886),(1428,53332421566534),(1429,1044945626281066641),(1430,13490241681),(1431,972861642219094151),(1432,95668115996730),(1433,140750441922720),(1434,140203236565190),(1435,9076798002144061571095),(1436,125909249663177),(1437,47834460635158),(1438,67626139820100),(1439,9076798001593970114583),(1440,129208187396260),(1441,15772459172),(1442,3800421139085892444185),(1443,140750441676945),(1444,7969961814378463568008),(1445,7896071205259382882324),(1446,9445602261084298018950),(1447,7047480491656887853192),(1448,1153052360249286801),(1449,1153027619761160326),(1450,9076793500193768792262),(1451,140203236540614),(1452,129757741613220),(1453,9076798002144061104275),(1454,4501496501875354673202),(1455,3837377677628564643910),(1456,8560262142083443769353),(1457,7674750854956036792460),(1458,9298154428528259072029),(1459,9445881510651823202480),(1460,1035953819450753126),(1461,139650796011665),(1462,127558718357677),(1463,7969885235041178214486),(1464,29319919527919614859747397),(1465,9408902454662783312048),(1466,31435797966661147397750805),(1467,869278850789572753),(1468,9224480046622017118371),(1469,1044961020786090148),(1470,1153052361323290800),(1471,972888031169290388),(1472,123708011577501),(1473,855784546460819582),(1474,130307497607292),(1475,9445881518899032973502),(1476,972864940955304072),(1477,968378385771675807),(1478,4482947375374627096552869110947985),(1479,563017030879158357),(1480,1058442681066487971),(1481,130306759041148),(1482,1067421839351619669),(1483,869285998554652805),(1484,7969817686545936883848),(1485,1112518865702125732),(1486,423386199232012313),(1487,423386199433338905),(1488,8781695141208057897161),(1489,109958210052154),(1490,968391031162069145),(1491,495453140528439334),(1492,1148524020133920928),(1493,1153061708313092311),(1494,128657491853370),(1495,1139548708125474840),(1496,1053962173263740972),(1497,609133602681357536389220491319),(1498,1135005522187026556),(1499,97868145918085),(1500,77077323039615229226311705),(1501,1053962173263904832),(1502,50583239335955),(1503,1139541013557887076),(1504,1139541013557887020),(1505,2576128492272046993798200480104454),(1506,140754468700333),(1507,3837377677628094578708),(1508,463926291855884326),(1509,3763460089245669244944),(1510,2576128492272047016320048250077190),(1511,118760746303633),(1512,572010484828979259),(1513,8449581680390435315910),(1514,436895898602283033),(1515,1053962173263822902),(1516,972894629447016594),(1517,262470492148165809933201719312),(1518,119688341966159519812812806),(1519,1677885447),(1520,436896998315237401),(1521,69521130293725219243925529),(1522,140754468798693),(1523,139103993372892),(1524,140200685863046),(1525,53332421550100),(1526,139103792046273),(1527,1044962119425351856),(1528,11611046021),(1529,8523265057399088816262),(1530,9445872506202085826686),(1531,8523825231),(1532,1148518522240049296),(1533,427877700808679444),(1534,21103969149531304465220683371974770718),(1535,141304223744064),(1536,5704802324),(1537,105784551419031454325391380),(1538,89070979162136),(1539,1499284),(1540,8191327264456065925175),(1541,486444290798067748),(1542,89070979162196),(1543,292768062317428753),(1544,283744370790965268),(1545,3984965149813551693844),(1546,89070979162170),(1547,118479416146543790589607942),(1548,9445746397716005068960),(1549,9445746397716005101728),(1550,1139541012483932224),(1551,1139548708125802560),(1552,1153060609606852828),(1553,105564190425152),(1554,1135035763589218428),(1555,140200686051478),(1556,1062975419295498403),(1557,1148542164492017842),(1558,564532698138107373520033136656),(1559,4362313752),(1560,6510313551),(1561,125906362662940),(1562,1008895386972848156),(1563,572024230066503727),(1564,50583642480708),(1565,85771705942044),(1566,38387896044061079367925786),(1567,572024230267805751),(1568,563009333223923732),(1569,139648446742653),(1570,1153061708850094302),(1571,486447590608248900),(1572,549493036313624595),(1573,999917328065290387),(1574,76472970819351034809909448),(1575,1035916984737120284),(1576,1126035161941237907),(1577,130307497607226),(1578,572010484828954679),(1579,549500184615862322),(1580,11007139987),(1581,12214255644),(1582,774708205208305692),(1583,15369142316),(1584,127558718169251),(1585,3984965149814021595204),(1586,140750441783456),(1587,572024230268117079),(1588,5192928283521803164900276073914438),(1589,1212563),(1590,1139541563179401409),(1591,9933307962),(1592,572024229194113079),(1593,1022435876964696212),(1594,70126147119328882098208916),(1595,14499438109751106387972),(1596,436884902143959057),(1597,792729203539943557),(1598,10537345068),(1599,77378373722802569438535814),(1600,138552760500348),(1601,3579091739247999885385),(1602,819743653069250706),(1603,9335119974269716103252),(1604,8191327264457341788313),(1605,954863736786714770),(1606,9445881521099733590183),(1607,138550679920694),(1608,8449581680387482091654),(1609,139103590695076),(1610,1026937276964839561),(1611,1876116),(1612,74357719596934553291792550),(1613,990910679572963476),(1614,4381532852081638356040501611159607),(1615,127008962560183),(1616,1153060608197533754),(1617,11074158650),(1618,1153027619761135750),(1619,3579060193705750372372),(1620,534852968530387177594783252633),(1621,140754468700379),(1622,117108861214778),(1623,1044945626281050265),(1624,1144045712898310318),(1625,140750441652369),(1626,140754468831443),(1627,140754468692181),(1628,4058752127208774099017),(1629,4685909891718998056985),(1630,1139531116745236628),(1631,9224480051571229081778),(1632,4058752127208035762198),(1633,50176472338831350270468116),(1634,619044377214654560520776073350),(1635,2576170576490284032236265043787782),(1636,990910679707459780),(1637,138552760500289),(1638,51682885673030),(1639,1026941124987101316),(1640,64986884071755370049175686),(1641,609131789255712101706524459157),(1642,127005875388566),(1643,147019264522524463474474573764641102675988),(1644,972894630655066265),(1645,68726725304412),(1646,752161617890566214),(1647,563003286043729945),(1648,2150175607069896720337866078683142),(1649,127554490114181),(1650,21103644591356310488466182758950109190),(1651,121501739794452),(1652,4612172464368527310916),(1653,2150185509078721673959301611405318),(1654,58337164622344032837402711),(1655,118780098020886115820675078),(1656,391851654649405465),(1657,563003286044188704),(1658,4612122919273994133529),(1659,12013568058),(1660,3800421132487614578713),(1661,4990007617582793537179848369430674),(1662,463922444504735766),(1663,900816142943199364),(1664,4612154448320548937796),(1665,9445881489758954430598),(1666,8560226109437932765329),(1667,1153052360450842800),(1668,1153061709118496927),(1669,1148555359906701527),(1670,15368953901),(1671,864789545618538560),(1672,7951019038277249810684646955024390),(1673,1148555360443310255),(1674,66498890031626627358703748),(1675,1067479020399337635),(1676,1067478470241067140),(1677,4807505549160268381303404256886916),(1678,140754468946013),(1679,106115087179830),(1680,1026909785482362908),(1681,139649050886270),(1682,11611086981),(1683,9445777915215808602288),(1684,1044961019443609733),(1685,572024229798092847),(1686,125357748199527),(1687,135252212596871),(1688,68916741670855885104251017),(1689,116009550889094),(1690,633902378359595186578265948374),(1691,75566165760667020611002522),(1692,125906028011653),(1693,9445809455258419200176),(1694,69827377872990),(1695,959355791273533464),(1696,12886155328),(1697,572010484829044798),(1698,1153060607592955928),(1699,463926292795432998),(1700,436899746289295377),(1701,130857454854279),(1702,1108016365787996323),(1703,3726679198787327729689),(1704,9335183030712350212309),(1705,15053110669932885622814),(1706,94566389129260),(1707,90169886670906),(1708,9335106465120168443968),(1709,83572817018904),(1710,74357535088955371766227094),(1711,1044945627421900945),(1712,9408974522701309378684),(1713,9371846778646071795783),(1714,11946590341),(1715,11946631301),(1716,138550008356908),(1717,17046904958),(1718,463926292661215268),(1719,887299847174111366),(1720,139102986444973),(1721,140204578537530),(1722,584376917811004681323682136212),(1723,1139548160047980764),(1724,905313145903448198),(1725,15235055764),(1726,11007139924),(1727,100064081485887),(1728,1335444),(1729,140754468946155),(1730,9335119974269179052086),(1731,1212549),(1732,17181450400),(1733,9445881518899435651262),(1734,9408947490659057287334),(1735,11007107219),(1736,69827176415279),(1737,1053962173262864429),(1738,1153061708111790270),(1739,140754468823260),(1740,12953567392),(1741,3984965149813551734804),(1742,486444290798067732),(1743,1031421082832502920),(1744,7047448965910344532108),(1745,74357424408490929508909206),(1746,4612235513113774563373),(1747,8449599694786998206597),(1748,1148553157863170223),(1749,6494042138999314997388),(1750,116004651442196),(1751,9445872500150610411605),(1752,9335106465120168362038),(1753,69822948237350),(1754,140754468946125),(1755,1008895387241717856),(1756,8117540287063797284998),(1757,283744370790965256),(1758,391859901523484697),(1759,671105071203450965),(1760,11007139993),(1761,77380661420849021799080155),(1762,9335047913369357680668),(1763,31435871780660140518457367),(1764,30239120105491),(1765,1062946280693735557),(1766,572024229194113057),(1767,1076490617700843655),(1768,90716957892709),(1769,1212453),(1770,15369511078),(1771,303125),(1772,1135024214958579836),(1773,1417364),(1774,1148549307223376006),(1775,1053962173262864413),(1776,1108004270019068039),(1777,1148557009979482332),(1778,1044961022799618244),(1779,1148544913740734662),(1780,9445881513402145833161),(1781,1148555359436939479),(1782,1053968771273293926),(1783,8634058123378244501636),(1784,1053968221517553861),(1785,391847256401567769),(1786,14228332628),(1787,1053962173935091798),(1788,77379554490086765215948960),(1789,9224480046622352752787),(1790,70730720768154582065520804),(1791,1053963823134769180),(1792,7969961812175077490743),(1793,9335106465118087782454),(1794,106115086336028),(1795,1148557006153900166),(1796,141304224555134),(1797,140203236311206),(1798,9408979023553500029150),(1799,1153061699789250623),(1800,905319193217540233),(1801,8523418200130002264198),(1802,1040432129840840838),(1803,1053967671761666148),(1804,1053962173263577112),(1805,7969961797884983795848),(1806,572024230066839614),(1807,68916741670855888258367625),(1808,869290396399902854),(1809,9445795942808658911377),(1810,2089281327771814240621441486815236),(1811,8671001163216125796516),(1812,75566940483363176556175494),(1813,68916741670855888258506900),(1814,123155235618912),(1815,127556839121049),(1816,15369183365),(1817,463926291520135173),(1818,69825498669118),(1819,5152341173534742342002605238239382),(1820,139104999932077),(1821,1008922873286893592),(1822,89070643503128),(1823,13758734493),(1824,6308945927),(1825,8449581680389965529241),(1826,64683877601354501627150358),(1827,139105000005852),(1828,123156376469600),(1830,178283314187578071569095770116),(1832,117658818330710),(1833,9335119974269178806296),(1834,116559306702932),(1835,9445872513894505971736),(1836,6752080344761731047497),(1837,454914145604182036),(1838,9335106465118758871104),(1839,4058752127208773902383),(1840,3579051173862111911956),(1841,887268507200036900),(1842,7822320263809481760790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480438,get4 s2480438 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480438 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2392549c5271871 0x392e19d8c39865a 0x224454d8a1f115d 0x2a6e4828e4b1486) (w 0x286c43c810518dd 0x22fa727c32b18df 0x30bc727876118fa 0x2a6e71d89051536)) (q (w 0x197a617c6391c5d 0x15046bb465f876e 0x18cc5f24e2f8e1e 0x8c4521878a9c77) (w 0x155419688be8f17 0x19c43b0872d1942 0x34ac2854ca1800e 0xcbc39d897717f6))) (q (q (w 0x1c2c683470e0e 0xd3c6b44d2b97be 0xcbc60a88789ad3 0x35a4630858f07f2) (w 0x328472586350b1f 0xc4c08f8bfc98c3 0x1ce434682a50d16 0x142e607850a8d17)) (q (w 0x234a607c6671109 0xb44231822b0cd2 0x1c60a82291aae 0x1c2115c32f1ad2) (w 0x92c13282670c72 0x1c742554463801e 0x2fdc1878cd70da6 0x1c765938bfb0df6)))) (q (q (q (w 0x27c13b82490575 0x1a2c38e8119036a 0x1ce42b18bfb0d0e 0x35fc459836f164e) (w 0x4fc0c5807708c6 0x1c2c6872f06ee 0x23841d688d101fe 0x5437d8c61065e)) (q (w 0x6c17f80e509fe 0xbbc51682d11722 0x263a0dacd690446 0x6d40c0836f9b56) (w 0xb445c888d305fe 0x8ac00a822305de 0x6d61978d69000e 0x8a41978c150601))) (q (q (w 0x8a417f422b9ad2 0x23542408b628d17 0x194413b8d9b1662 0x3940bf829b0526) (w 0x2e4400d816f14ce 0x1c761148a2d05a2 0x5438e817d06dd 0x6d411482d10456)) (q (w 0x1c19788e101fe 0x21fa0becd6918c2 0xfe40c3807b18b2 0x36cc152850a830f) (w 0x1dc5fd84631196 0x150c0c4818b01ca 0x4fc0c38b91184a 0x1ce442580070b1a))))) (q (q (q (q (w 0x239438383470e76 0x8a451682d102fa 0x92466141879ad2 0x263c18080e507f2) (w 0x1c1148187036e 0x23941a3884d1ad2 0xfe4180418782fa 0x34ac359873e8317)) (q (w 0xb8c05089b11196 0x9dc1088329013e 0x5fc14d829304e2 0x158c4268a6701ca) (w 0x5bc2a182ef02ce 0x1cec0c58b91184a 0x1c47283470e0e 0x28b40be82d106ee))) (q (q (w 0xc020b7c1871ad2 0x8a40c3816f02f6 0x364c5e0416f9ad2 0x1cb46cb870f0cee) (w 0x5ee2aa87610e52 0x22fa0b7c00702de 0x21e419788910ec2 0x392c0b7c00702de)) (q (w 0x1c343878bac82fb 0x26bc3b0890b1222 0x5bc0be817f865a 0xe5c2f0416f800e) (w 0x2fdc37d894a82fb 0x62e2b18b9e830f 0x6d637f85270a19 0x846486883b13cd)))) (q (q (q (w 0x15c2115c10f176d 0x2ad45b143478396 0x118e3ad8a8e86df 0x794598450b8686) (w 0x2d1446a8c1903aa 0x1a7434a88e311a6 0x1d6c3a6874f0dda 0x143643c8b9f0ac6)) (q (w 0xd0c45988dd0676 0x1fca285c32f0a16 0x9042ba8ae919de 0x2eb430384ff0616) (w 0x26dc470807d0b7a 0x1a7434a858f11c6 0x1a9435886870d32 0x1bbc3a687530d56))) (q (q (w 0x20841a1816f098a 0x35a42b1834911a2 0x101c46a457190f2 0xe841ef83cb00a6) (w 0x47c5788989028e 0x4fc27b88dd090e 0x15c4203c465093e 0x166c67a833b01fe)) (q (w 0x22cc46f81cb0a5a 0x142e197850b0e2e 0x1d343a5857f1bb9 0xd7405085718eb6) (w 0xd0c0b78b830606 0x208428586f105da 0x118c46e46b191ae 0xd0c0cc819d1542)))))) (q (q (q (q (q (w 0x26dc33d8bac88c7 0xbcc03b82d70d2a 0x21e43ad85710e96 0x1ac414e833b1ad2) (w 0x5bc5c1871708c6 0x142c37882ed0686 0x4640558146853b 0x8f4151832506ba)) (q (w 0x238c47085bd0c0e 0x1aac34386990b1e 0x158c0ce874d0ea6 0xcec07f859b19ea) (w 0xa7446f81cb0a5a 0xd0c0b7882111ae 0x1bc417683030e2e 0x333449d429d8a16))) (q (q (w 0xa76197829c85af 0xc960b7832f11cd 0x2a346d1429d853a 0xd762be86d70dc2) (w 0x1d3c2da869d131d 0xd72231c4770aa6 0x1d3c2318699009a 0x21e21aec75b0afa)) (q (w 0x35cc19d8d691c7e 0xc9414e832f0e2e 0x246c1b784f8853b 0x24ec108407980f2) (w 0xc960c88c108423 0x396a231c70b11c9 0x36d45d6450b8a56 0x1d343a585810d2a)))) (q (q (q (w 0x163e23188e50eaa 0x1ac6448855312d9 0x72c3a68d1d1605 0x2a4437788c50eaa) (w 0x331238ec16f0862 0x2e1c34a873f8032 0x1d543c68ad50e96 0x36d45c3855e8f1b)) (q (w 0x12aa41dca910dde 0x1d5c6d7490b8912 0x30942a98078921b 0x12043a582f30d2a) (w 0x15c43ad809103ca 0x1bc442684c5093e 0x1c9c3238e0280f3 0x10bc39f45718e52))) (q (q (w 0x36d46c287268e7f 0x26be2a88b209237 0x199c52b851f14f5 0x3468d49b197ae) (w 0x13e40b9809f00da 0x1a742da85b10342 0x1c943a786a70d46 0x150471785790a3a)) (q (w 0x21dc07689af1362 0x1b6c24f813f103e 0x26c626286ed07b6 0x2e7c5d685631b29) (w 0x26be1a28343135e 0x23142b889d710ed 0x158c5cf816f0862 0x10c41a1874d0e96))))) (q (q (q (q (w 0x199c52f457182de 0x21e24dbc7290e4e 0x279e24388df17aa 0x1524546c6470e7d) (w 0x1d2c3948db50e4e 0x36d454687269543 0x1d2c3948b87151b 0x2c0e1768a9695d3)) (q (w 0x2c9e465834511c9 0xd0c5818b63853a 0x22425c8c29d12ca 0x178c4484bb79872) (w 0x1b8c2318d69065a 0x2e4614e8b9108c7 0xd0c09f807916c5 0x1e614e8bb7053a))) (q (q (w 0x2d8c17685e31ad1 0x1e44b68bd51122 0x118c5c8829d090e 0x163c46e4079853a) (w 0x163e1a1829d08c7 0x163e2c786ef11b9 0x1e322f1c431152d 0x10c4461881f0dde)) (q (w 0x2e0c3c64a9782de 0x10c41a18a970de2 0x1c74461478d82de 0x163c1a2878d05da) (w 0x21da38ec34300f2 0x163c3c6c32d068a 0x5bc2f1458f8e3a 0x178e1a180790b1e)))) (q (q (q (w 0x222419b83e7114d 0x163e38e858f0bc6 0x1b74176878d08c5 0xa741a1871d0b1e) (w 0x163e41d872888c7 0x152437883451235 0x1d543948aa1136e 0x1e40b784310686)) (q (w 0x15044d789b08bc7 0x2ba4378878d13ce 0x10c41a187550e52 0x3b443c471d82de) (w 0x1d5c394851f14f6 0x22a41f388c49077 0x222c19b8a5b023e 0x20ee0b784311076))) (q (q (w 0xcb44458757117d 0x178c38e483b9076 0x15c22f1c07908c6 0x118c0b7890d0eaa) (w 0x178c17686dd00f2 0x21e45f0883a8ae3 0x178c17685710f1a 0x2f1203cc46300f2)) (q (w 0xd1447344638eaa 0x15c60b78079119a 0x259a2f1c47b0b61 0xd0c21885711606) (w 0x1e40b7829d12f6 0xcac19689408e3b 0x3f469182f88f1b 0x1f6241dc2ed180e))))))) (q (q (q (q (q (q (w 0x1e3447347d997aa 0xa7403c897b0862 0x20ec2b848bf82de 0x1f6403c816f1126) (w 0xa7403c897b117e 0x1e638e848702de 0x1cfc14ec5531835 0x34da2b8c7490d2a)) (q (w 0xd746b0471d8932 0xd763778a8f05e6 0x6ac14e871d1849 0xae434a836d131e) (w 0x15f4377884d0e92 0x13e42d9429d86ba 0x10c17c435d9832 0x22fe1f388748fb3))) (q (q (w 0x263c0d5871d0ae1 0x1bbc685869d06da 0x16471241ab8afa 0x15f46fc471d80b6) (w 0x1d32461c75b08f6 0x190c10145858b0a 0x12ba462c5c30c0e 0x18941d38d9b14c2)) (q (w 0x246e0d2836c921b 0x37a4a0c667177d 0x1e0a06fc4990b02 0x126439f47838cee) (w 0x6bc1ec84df0dd2 0x1e0c48d836d1186 0x383415c8c451bd6 0x1cfe548857d0dde)))) (q (q (q (w 0xf62461c6391575 0x5ca4c7c4df1aba 0x2ec13649af9896 0x11fc55749b19472) (w 0x227c341882c936f 0x279e07689ce905b 0x288a52dc2410011 0x199c5e04a618eaa)) (q (w 0x213419c87f8951f 0x2a46009800b002a 0xb0a141c52d0505 0xc4c538829f0f66) (w 0x154c2a1842e8587 0x2ee43ad874c8f67 0x143446e4a97865e 0xcbc0bb8a970dde))) (q (q (w 0x6ae3ad81aa8a1b 0x540a1811f11ba 0x316417f89fd01ca 0xcbc67b88b306ee) (w 0x234c34e899c952f 0x28b46228749175a 0x31ea469c1770eb6 0xaf454b807b1b42)) (q (w 0x1434114807906f6 0xd724cec32f1166 0x6ac46985710a22 0x31644fe80150eb6) (w 0x2ee4114849f027e 0x14520d5ccf71166 0x31640d5807b021e 0x8a41bb899d036e))))) (q (q (q (q (w 0x6ae19788b30a1a 0xc4c0a2824311b1 0x28745a281bb038e 0x238c54b80e5023e) (w 0x1bb411582ff11ba 0x14340d586dd0dde 0xcbc45988d700f2 0xf5447141ab8452)) (q (w 0x302471284df09fa 0x234409f82e10dd2 0xb0c08c82ff11ae 0x101c07280ef0dde) (w 0x2c42cd85630506 0x72c2968cf506f6 0x127c11481ab11be 0x2344410828100f2))) (q (q (w 0xa720d5c32f1166 0x1e457e89650eb6 0x6ac47288cb05c6 0xca20ddcd6906ee) (w 0x1f940ff816b0e12 0x1fd43f989ad0f36 0x14840a4857501de 0x2c455380ad0a56)) (q (w 0x72c03c837b02de 0xd4414087b082d7 0xc3414f884b1296 0x46c0b588e505c6) (w 0x2bf4186830f06f6 0x6ec4b681cb06a2 0x212c47288cb05c6 0x1e40d5894b123a)))) (q (q (q (w 0x35a20b5cd6902ee 0x21e20b5c16b07ce 0x2edc0d5c33b065e 0x38fc0d5416b82d6) (w 0x5ac6b4832f1ae6 0xcb471f88908377 0x35a40dd88e5184a 0x5ae0b587130e22)) (q (w 0x199c547832b14bd 0x1d5456a87270a92 0x6ee0b7816b0862 0x31720e3c3e7112d) (w 0x10c4530422b821e 0x6ec504816f02d6 0x43c07e880482d7 0x10c4704878c8377))) (q (q (w 0x5ac473832f12f6 0x1174186429d82de 0x1e446682e306a2 0x25bc0e5894f109e) (w 0xcac4588e390a3e 0xcbc4bd8431053a 0x20ec0b7816b11ce 0x5bc473832d1126)) (q (w 0x1c2c6f1407982d6 0x5be36d84c082d7 0x379214ec2531c15 0xeec5bd42c39be2) (w 0x1f4a203c639045a 0x2764021445d85ea 0x145633986c68a1b 0x1c26171834515f9)))))) (q (q (q (q (q (w 0x1e3622d88070d21 0xc720c8c1911b75 0x188c304479b85da 0x82418e47d3879a) (w 0x18d413747f5840a 0x13bc0b248078462 0x1c4c28e4821821a 0x213e3888cbe9077)) (q (w 0x2264466c333119d 0x143c26048d391fa 0x203c30f880a91b3 0x25be1768d6491bb) (w 0xe724cecd6911a5 0x13b425e4a2d844e 0x28b611d8a2c94bf 0x1caa54bc1131291))) (q (q (w 0x7440ba4aa18e16 0x44c4ec818f031a 0x8c44e883c70842 0x7466e08a97007e) (w 0x58255dc04d165d 0x1ba41df413d827a 0x32c36a4b03897a 0x51c01080f5019a)) (q (w 0x18d425340cb8286 0x132c0918bca81eb 0x138466444a7899a 0x2d8e3768d8c965f) (w 0x63a5bdc0ed194d 0x15ac2684b838226 0x2ede23f86c49723 0xfda5dccc0d110d)))) (q (q (q (w 0x383c26843f78dfa 0x2f0608f8cf11982 0x2fee43d86671cb9 0x33f2269c4d307ad) (w 0x1c0436a4c098ac6 0x30563838c3e9823 0x12ea60cc3531939 0x4400c8399073a)) (q (w 0x1ca260dc42f0036 0xed46f74c3f93f6 0x35c6424c59877a 0x40458b414b8296) (w 0x6640924c5d85e2 0x3402092c311061a 0x123c2468ac519d6 0x126c09584da8333))) (q (q (w 0x18bc5f7827a8257 0xe422583c884f7 0x6b628d81ac8073 0x2e94523810b02c1) (w 0x1bc27286f70262 0x58666d85de8217 0x2f02225c6ed109d 0x30a228dc623079a)) (q (w 0x19cc008484f9a2e 0x199c4cf4bc18cca 0x26ac2bb8c590e1a 0x6dc56849ab8ec2) (w 0x313436b897d09b6 0x1d844d5894507b2 0x39459784931092 0x17544ee810d10de))))) (q (q (q (q (w 0x25c46a88d7692fb 0x2fc4407497d92fa 0x26ae53e89bf189e 0x2b4611a8223101d) (w 0xc0417c82ef189d 0x21ba5f7c177165f 0x44c082895900f2 0xc04084880e97e3)) (q (w 0x8a46c78a291853 0x318608a880e989b 0x313c1f383311159 0x313e60388e31452) (w 0x31ee3b2854d0e51 0x29da642c3af1359 0x26a46144a778a5e 0x29f45b44c2996d2))) (q (q (w 0x2cbe4b8888f165e 0x8bc64ec1150601 0x2764514880f1943 0x26ae4d5888e997f) (w 0x3e40ab8a45101d 0x203a0abc3010212 0x55c117821f1436 0x36644248e210592)) (q (w 0x24c3b381f282af 0x203c53e8a458132 0x55c6cc822f043e 0x36645f78a449987) (w 0x29161c28cc302ae 0x14bc25783af0f01 0x26f4447896b01da 0x6dc4248a450802)))) (q (q (q (w 0x21bc65f89591b32 0xe120abc2db02ae 0x26f43b382c98592 0xd5c61b49bd9092) (w 0x1f243c2876b0aea 0x9421983b30f8a 0x29dc1f180ab023a 0x283c5f58b050b2e)) (q (w 0x14bc07681490286 0x25ac5f184c50767 0x251c48c8847137a 0x36640db8c4f1192) (w 0x55c5978cbf12b2 0x21bc50d8c288f8b 0x55e0ab89710f8a 0x286c51487a7101d))) (q (q (w 0x1c0447147c590de 0x203e19a88e28f93 0x17665c785d9095d 0x20fe39c83f7107d) (w 0x1b43a0898f04d9 0x1bbc53a8a2f1966 0x8f441f897906ce 0xc3c18689310232)) (q (w 0x1b4c24483ab074e 0x12ac2578963090a 0xd0c48c884914f6 0x10045f447418f92) (w 0x2002200c84906ca 0xa9434786d518ee 0x1ff439c83f70bae 0x2464423840112f2)))))))) (q (q (q (q (q (q (q (w 0x1d0407787c90686 0xb8c47144018952 0x1294200830d0baf 0x1d040728301042a) (w 0x203c44781570686 0x100662788c90f8a 0x26841d780ef0959 0xc3c2e085bf0236)) (q (w 0x246442385d70daa 0x14d43e48343128e 0x1d9c63245d78a4e 0x1284609865b115a) (w 0x25ac0f385d70946 0x23240ab84010a5a 0x203c44787c5189e 0x3946ed88ac8803))) (q (q (w 0x14b45c785d90cb6 0x100416d8b8112d6 0x10063e4880f111e 0x26fc251cc610601) (w 0x25622ebc9d915a2 0x37b2200c401197e 0x1cb4387870d0cee 0xcc444745d98e52)) (q (w 0x36d46f685490e83 0x199c200897711c6 0x1f2620089770e4e 0x37b4471855d0e81) (w 0x25dc3e4870f0e1a 0x10044bb87630802 0x10042ec89768e83 0x10044bb87630e82)))) (q (q (q (w 0xc3411e8a168bb3 0x52425580530da6 0x70c2978c4f1192 0x1c346f6405381da) (w 0x19bc6f647418e1e 0x1d0439487270a82 0x14c4b587651222 0x22b44d585d712b2)) (q (w 0xd0c20089770bb2 0x128a029c7c502ae 0x55e4d489d916d2 0x1c9c39685510e81) (w 0x203c4bb44018ce2 0x25c459787670802 0x2dec1d944a380a6 0x70c4a38919108e))) (q (q (w 0x313c46484a312d6 0x55c4ac8b2f0f8a 0x362a029c05312e2 0x6e40a141578db2) (w 0x64c4c141b9823a 0x64e08e8143064a 0x7ca251c6510ff9 0x1dea2ebc0930132)) (q (w 0x1f54298859b0392 0x20242b3856f08d2 0x1c1c4f445d98d1e 0x13045028e628cdf) (w 0x258c544849309c6 0x2fc4508897118aa 0x25dc2ad8bef042a 0x23ec62788c9065e))))) (q (q (q (q (w 0x2b544bc47c580a6 0x223c4bb855b0f8a 0x1f1602988fb065e 0x23ec03c8c4d10dd) (w 0xcac45647c980a6 0x238c3e289590f92 0x238c196805311f6 0x2f623e2c05311f6)) (q (w 0x13bc4c384bd0dd2 0x2bf443747c98a9a 0xb8c4ee89630f92 0x23241978977068a) (w 0x1f2602988fb189e 0x2bf44b184e112f9 0xb8c3e4810d10de 0xcbc4bb854d068a))) (q (q (w 0x14c47d8c4f1192 0x223c2708a888f93 0xb8c57e832d12c6 0x23241978977068a) (w 0x202602988fb189e 0x25dc200c7610801 0x14c47d88e3065e 0x230a407c7c512d6)) (q (w 0x12a41d3893108f6 0x20fe28f85411bda 0xd36312834d1261 0x26822f1c4f30bc5) (w 0x7ec2548c470a6e 0x243460583a701e2 0xc3409085e31262 0x13fc2bc834d061e)))) (q (q (q (w 0x20fc52b86671bda 0x1e0c1ed8963090e 0x1d5c6d7888f0e7e 0x25c454d89790862) (w 0x256403c886f101e 0x211c3e2896b0f92 0xd1417189471232 0x2324471832f12ee)) (q (w 0xd3602988fb189e 0x1e0c41f848712c5 0x25e42188a570e7e 0x14c47d849f1536) (w 0x1d022f1c761189e 0x267c277810d1206 0x1cfc2f189588e7f 0x25c22f1c76110de))) (q (q (w 0xd3432885e30802 0x23ec471832f12ee 0x20244ac440180a6 0x23ec471840100f2) (w 0x8c42f9440180a6 0x156c196888e8bc7 0x14c47d832f12ee 0x1d0621e859a8e7f)) (q (w 0xa9431e87d508d2 0x15bc0e5830d0e72 0x1c1c638886f0ace 0x1cfc550897900ca) (w 0xd141718919108e 0x313c464832f12ee 0x14c47d896b0ca2 0x25e4218827e8e7f)))))) (q (q (q (q (q (w 0x100439f8959000e 0xcbc4bb834d0ca2 0x1e02988fb11c6 0x14e24984e50979) (w 0x2fe213fc0631a51 0x1bc45638e211b52 0xd3616d875d1752 0x18e43628cb1136d)) (q (w 0x2a3a200c47f0126 0x13ac5a4473f8a8a 0x1e0e2788e428eaf 0x54e71081531469) (w 0x12ce25984b902c9 0x4c43ab8a351c41 0xae435047c580de 0x23c04b8b308f93))) (q (q (w 0x2b3c6974809812a 0x10ba407c81f0016 0x1d8c511483f892a 0xf9c3fc48478dae) (w 0x2c009880d0662 0x21be40f8809002a 0x2e02447c667085d 0x20f453f884105b6)) (q (w 0xc6c1a1886f0dee 0x2144383804d009e 0x207c40788090de2 0x203c378809506e6) (w 0x178a1b9c81f012e 0x2aea2f1c61d0ce2 0x19bc598480f821a 0x23c04b8373103f)))) (q (q (q (w 0x21be2b58841812a 0x23c0fa81051575 0x135c41e48ad812a 0x275c297856314f6) (w 0x5740728105101a 0x12c0268835115a 0x203c414801d00a2 0x57600a80130016)) (q (w 0x13453d8b6f0b2d 0x394406852f00a2 0x58c55d81b703be 0x74025804d02ba) (w 0x4c005880f1052 0x47c575415d802a 0x1d6439448ad973e 0x1b6c3708a3b1187))) (q (q (w 0x232604a8051009a 0x13342428c0d0979 0x50c40689ff0b22 0x4c08f8ca7115a) (w 0x25404780150016 0x238e28f8373012e 0x1bbc40fc81f10a1 0x25c04a808f13b6)) (q (w 0x13426b856306e6 0x1d8c39448fb80a2 0x3784488c6d7121b 0x14b4413884d1192) (w 0x7447d882900f2 0x147c00a800b0026 0x23ee3ae874c9193 0xd144fc8827100a))))) (q (q (q (q (w 0x54005801313fa 0x2542c3834306e6 0xdcc464883d023e 0x246600a815d1c7a) (w 0x15ac39487591009 0x14b45cf8827109a 0x2884498c82900f2 0x238c072851f1232)) (q (w 0x38f41b988c9107a 0x2c009801d02ba 0x15ac2184919802a 0x20a42968b9f109a) (w 0x540058013123e 0x2cc248fc51f06e6 0x23c57e894785c6 0x25661b98097012a))) (q (q (w 0x12f44984963907a 0x247c4b189190db6 0x232441e88e301ca 0x2c009801d0a3e) (w 0xdcc00a815d1c7a 0x15ac3ae88049193 0x540058013173e 0x238e03c882706e6)) (q (w 0x1de432b87b7067d 0xb94171871f135a 0x20ac41980410d9a 0x27ac55447b786e6) (w 0x230c42688e30f6e 0x209c2b280e701de 0x20145bd8a7b00f2 0x4c1b98b9f0ad6)))) (q (q (q (w 0x23ea471c0150016 0x1edc187834313d6 0x209c07380ef06e6 0x2c009880500f2) (w 0x152444747b7802a 0x1edc42689df0aba 0x15ac2b2880511c6 0x2e7c40688270ac6)) (q (w 0x745bd807914f6 0x47c464800b0026 0x540ae8e3d06e6 0x230c2ab888e8f6f) (w 0x1fe2447ccbd13be 0xbec67b83331bb6 0x2c009888f109a 0x2543db89ff002a))) (q (q (w 0x2cc23dbc08f012e 0x743db885118aa 0x541b9800b0026 0x1ede0478097012a) (w 0x26b2447c6271089 0x1efc0a181470042 0x1043e0835b0392 0x209a1adc82b1066)) (q (w 0xd1459847b78f6e 0xdcc04b8095011e 0xdec14f87868f7f 0x2ac3df831314e2) (w 0x50c0a3859b0042 0x47c3db81cb130a 0x7441588330082 0x57471e800b0026))))))) (q (q (q (q (q (q (w 0x1ede4648373002a 0x2a8c2c4850f0311 0x136c37482fa8f7f 0x6dc04a87bf0dde) (w 0x158c2cb81c3101a 0x2324028804d09ae 0x5400e815d1c7a 0x1edc41e800b0026)) (q (w 0x1efe606880c8f6f 0x2c0098ca714f6 0x238e0728373002a 0x276c6698dad1051) (w 0x54005804d0026 0x3941b9830300a2 0x2106420885091f7 0x135c2b188fb0dde))) (q (q (w 0x14402688e3107a 0x38f40058013003a 0x576464801502ba 0x1c444288c5513f9) (w 0xdcc00a800b0026 0x136c437883c91c7 0x144370804d0dae 0x2bc45ae884490df)) (q (w 0x1fe4414876f090e 0x1c7c17183331206 0x1c4c42689fd085e 0x238c437880513a6) (w 0x1b5c37c84db107a 0x5743db86e30dc2 0xdcc028804d1192 0x540058013003a)))) (q (q (q (w 0xed42ac880c82bb 0x21344fe842f066a 0x2c009870b0e26 0xc42217c6e1002a) (w 0x326436980070c06 0x15ac5c88687099a 0x238c217885118ce 0x13c36f86d70df2)) (q (w 0x352a217c373023e 0x180c34388490c62 0x1b4c365831118ce 0x47c2b58b91099a) (w 0xffc46c455986e6 0x2543a98d4b0b0e 0x21241ffc6990dda 0x177237cc34302ba))) (q (q (w 0x111a3dbcac30056 0x8472644478392 0x20ac02083250322 0x178464b88448323) (w 0x21460118025064b 0x51401380290649 0x111c0c8891710a2 0x134437c85fb0482)) (q (w 0x156440283dd098a 0x4c00e815d085e 0x1b3c24280150016 0x47c18882a3091e) (w 0x6461b986d315fa 0x195c192ca170ff1 0x20344f0884d0e3e 0x72c0e18591104e))))) (q (q (q (q (w 0x2014027804b1056 0x1dec00a800b0026 0x111e41982a30082 0x50c0a3802100bd) (w 0x1043c2877d088e 0x5722c8c2a31066 0x10f456243ff87fe 0xeec4228aa50bba)) (q (w 0x10466084c10742 0x147c36784851066 0x23741dd84c08bf7 0xffc00382410bf6) (w 0x84055859b0a3e 0x16440e48143028e 0xd0c0c8856d098e 0x1b2c2468afd0622))) (q (q (w 0x47c26284850da6 0x10bc2ac880507ba 0x2c009801d02ba 0x20d2010c373002a) (w 0x2db46ea85e31ad2 0x4c30e88dd0776 0x17d402780150016 0x2e6c3598a488323)) (q (w 0x1d4c3a782310db2 0x20141b989c70d0e 0xd0c00a800b0026 0x11cc41f43ff8776) (w 0x147c6ba84c10cca 0x10240e480ab0b36 0x180442886371396 0x20cc1dd83ff0546)))) (q (q (q (w 0x10bc1ee80510096 0x644266856d0ac6 0x742ac80211312 0x13ec27b800b0026) (w 0xdcc08f815d098a 0x1d4a1ffc0151c7a 0x10240b7874d0d5e 0x21320b7c0510096)) (q (w 0x177432887191542 0x147c31c816f0742 0x1b540e480ab0b36 0x20cc15183051396) (w 0x16f41a183dd06e6 0x166c0bc80ca82df 0x71405587930286 0xa9c48b877306b6))) (q (q (w 0xb9417382e318ee 0x5bc18889c70d9a 0xffc42285bd10a2 0x20ac41980410322) (w 0x10bc2ac8805093e 0x84266856d0ac6 0x57426284fb09ee 0x741b98e3d023e)) (q (w 0x5be00a800b0026 0x212437686990ea5 0x1564402834302de 0x842668563085e) (w 0x57426284fb09ee 0x741b98e3d023e 0x5be00a800b0026 0x90c42486310d3d)))))) (q (q (q (q (q (w 0x7161b98051009e 0xd6e1e887cf048d 0x147c29988c31099 0x1e4c2cd80cb104e) (w 0x1dcc0e48aa70156 0xd6c0c88851122e 0x1b4417282e7038a 0x5bc57e83130d9a)) (q (w 0x127c1ee882b0082 0x26242178559100a 0x13dc01084cd0ada 0x47c0ae84c509f6) (w 0x4c00e83731c7a 0x251a065c0150016 0xdcc04b8095011e 0x111c38087c082df))) (q (q (w 0x25640b783110546 0xdcc08f88330082 0x21340e485650ada 0x20140e5882713c2) (w 0x4c00a81c3101a 0x133406581470016 0x156427b811f0042 0x38f40ae84c509f6)) (q (w 0x2c0098373003a 0x329c3df4021802a 0x13dc24f802101ca 0x2c009801d098a) (w 0xdcc00a8e3d02ba 0xbec0d687a08043 0x1340098a170102 0x144027804b0016)))) (q (q (q (w 0x127c6068493011e 0xb6c5414081802a 0x72c413804f0096 0x38f40058013003a) (w 0x172471340cb802a 0x20441e416f846e 0x20340ae84fd0042 0x740e588270386)) (q (w 0x5471e800b0026 0xf1a040c0cb036e 0x2c065cb15192e 0x18bc38e80068323) (w 0xb6c1c1826d0686 0x20cc0c880e50292 0x204027804b1056 0x20f40ae84e31062))) (q (q (w 0xdcc71e84210042 0x44c0654191802a 0x254047819103e6 0x20f40ae84e30016) (w 0x355a065c4210042 0xdcc005837b068a 0x35cc37780de8323 0x4c1a58345100a)) (q (w 0xc0c02880150016 0x367a0e2c42106e6 0x2c541e38191057a 0x13c025814901ca) (w 0x20f40ae84e31c7a 0x4c00588350042 0x18bc1344191802a 0x20ac419871d1092))))) (q (q (q (q (w 0x6441b9804f0096 0x20f40ae84e31062 0x2041bd82bd0042 0x4c00588351c7a) (w 0x8c44224191802a 0x2cc2151c625046f 0x23c00980430656 0x7140c88097012a)) (q (w 0x2c00980cb106a 0x1084010883d002a 0x213419a8b308197 0x32c2a38545101a) (w 0x4c04b8095011e 0x137a065c0150016 0x12d42cb856313d6 0x124c028804d0a3e))) (q (q (w 0x74010883d02ba 0x64600a800b0026 0x194432d872b1099 0x8c402188451586) (w 0x4c36b86f3000e 0x280c11b41c5842a 0x294c422435b842a 0x212434c8b350c36)) (q (w 0x44c58a83a106b6 0x2b544268cdf101a 0x71426f85630b12 0x13c02682150546) (w 0x20c4249809500a2 0x8441e815d09c6 0x2c009801d1c7a 0xc020e2c191002a)))) (q (q (q (w 0x213466f880d0226 0x137c2b1858915aa 0x7404a8051009a 0x124c00a800b0026) (w 0xa8c36e82f88547 0x5471e8191038a 0x32c010883d0102 0x64637784de8197)) (q (w 0x4c40284311185 0x31b20e2c0150016 0xa8e60a86870c72 0x137c3a486e91519) (w 0x10c43778759093a 0x2c0268013100a 0xa8c41e8051002a 0x165c2cd856308ca))) (q (q (w 0xa8e03c882706e6 0x144026891109bd 0x1b542ff800686b7 0x1b9424286db1932) (w 0x19bc343856306b6 0x7146d98707182a 0x13c4fe82a30a3e 0x13f40408021107a)) (q (w 0x20a403c882702ba 0x7471e83730196 0xa8e00a800b0026 0xe5c20486331089) (w 0x12a436a80ef0742 0x12c41980410956 0xbea020cbbd00a2 0xe84257835b81ca))))))))) (q (q (q (q (q (q (q (q (w 0x137c36e86390812 0x159c21b8041090a 0x12c02686fb0ffa 0x11942b1852d00a2) (w 0x12141ad84aa8083 0x201437784df0dd2 0x33cc2cd85630082 0x134151884d0a5a)) (q (w 0x204010883d00a2 0x32c414815d09fa 0x2c009801d1c7a 0x2540478947002a) (w 0x34d2010c373012e 0x1d644ef85571b9e 0x201446185451186 0x33dc19a884d18aa))) (q (q (w 0xdcc4f682fb0dc6 0x574272883d003a 0x1340ad81df101a 0x54010810d0096) (w 0x35a2020c00b0026 0x7d411481d10ab6 0x10441a815b0602 0x2c0268013021a)) (q (w 0x254047804b002a 0x106010815d09e2 0x12c026810502b5 0x2034010808183be) (w 0x32e0058013002a 0x84032870b14c1 0x744727881a83a3 0x2c00988350042)))) (q (q (q (w 0x2a42065c0cb002a 0x20d44068021143e 0x5400580130196 0x2c010880d0102) (w 0x20f2065c0150026 0x13424284870322 0x3940ad419180a2 0x275c2b181910956)) (q (w 0x13441a806503ea 0x8404a808f0096 0x74065852f02ee 0x4c00580411052) (w 0x2b9c11b4191802a 0x29ec41e84eb1062 0x57417d82f901ca 0x10441480cb0a5e))) (q (q (w 0x2c009801d0042 0x11342af415d802a 0x20140e289df0b02 0x13426f85630cde) (w 0x2c414837300a2 0x9b20e8c0150026 0x143c1be87490d46 0x277c226855f170e)) (q (w 0x20140e2815b0eb2 0x20f453d8c5501ca 0x33dc19a884d03a2 0x57436e86e30dd2) (w 0x84027804b009a 0x74065852f02ee 0x4c00580411052 0x861b98191002a))))) (q (q (q (q (w 0x714020c9f913f9 0x279c255884d0a3e 0x2c009811f01da 0x32e2438373002a) (w 0x1d943978375070d 0x273c28f884d038a 0xc0c04b80950956 0x56c072848706e6)) (q (w 0x840f6804b009a 0x1852065c0cb1026 0x11ec204415d8d26 0x21220c8c0510096) (w 0x6444188b4502ba 0x5761b98051009e 0x2d141d3888f1091 0x18e4418419186e6))) (q (q (w 0x2bc41d0815d0322 0x20471e851f0f66 0x540058013101a 0x820aec0210196) (w 0x158c262849f06ba 0xdcc00a8e3d173e 0x2040ae81e70ece 0x4c00a80cb101a)) (q (w 0x56a040c0210016 0xcec4068c0503c2 0x204c010804b009a 0x2c040883500f2) (w 0x2032065c0150026 0x32c426817f02f6 0x2c0098081106a 0xc92040c021002a)))) (q (q (q (w 0x5400580130662 0x27da065c04f0096 0x576025804d09d2 0x4c0bb811705f5) (w 0x32c0058cf7093e 0x84040883d02ba 0x5763b38b328197 0x137c37486e10ae1)) (q (w 0x15f4377875f093a 0x2c0268013100a 0x79c41e8051002a 0x2541ba815c82f7) (w 0x1cbc1b98303012e 0x32c40681e702f6 0x209c00a800b0026 0x207a065c0210102))) (q (q (w 0x13a426b85630afa 0x20f406580791026 0x23c028804d0102 0x841b98097012a) (w 0x1bbc2b1881e8103 0x124c2708de109ae 0x841b98051009a 0x25c04a808113fe)) (q (w 0x39452f404d811e 0x47c28d81431062 0x540db81ed1c7a 0x25404089ff06e6) (w 0x13441e808f012e 0x2bf2065c0210ebe 0x20841c38e3d0686 0xdcc02580150196)))))) (q (q (q (q (q (w 0x25c04a808113fe 0x1d7c026883d011e 0x7b441040cb8042 0x203419a880882bb) (w 0x5ee00a800b0026 0x274417985cd1be1 0x32c26089eb1092 0x79c6068b8309da)) (q (w 0x13c0bd89e30a9e 0x1214420875f00a2 0x133436989830686 0x27fc0ae8e3d023e) (w 0x23c04b80950102 0xdcc00a804b0042 0xc92028c04d107a 0x2034025804f067a))) (q (q (w 0x209c0058013002a 0x27ac3af874c809f 0x2bf440287130686 0x202417189f902ea) (w 0x153c0f38c0d0312 0x4c0288563009e 0x57471e811f0016 0x25404089ff104e)) (q (w 0x12c010808f012e 0x13441e8373002a 0x31ec02089a6809f 0x47c027884d0eca) (w 0x4c413815d1c7a 0xdcc02580150016 0x25404089ff0042 0x13441e808f012e)))) (q (q (q (w 0x20f43848b308017 0x2540058373009a 0x203a005c08f012e 0x84005881309de) (w 0x25c04a808113fe 0x149c485400b811e 0x5631380068027 0xf62010c98b000d)) (q (w 0x17d435040418bea 0x1362fa83da8097 0x174a027c5c7000d 0x17d410540518bea) (w 0x23e30680068103 0x1a04ac699000d 0x185c00340978c22 0x57630980068197))) (q (q (w 0x1a0bdc615000d 0x17d412b417f8c36 0x6462fa82ae8313 0x1a0e2c62d000d) (w 0x1bd400341d18c52 0x82e317800683eb 0x1a11bc6f3000d 0x94c00342578dda)) (q (w 0xa8e2e7800684a7 0x1a157c693000d 0xf5400342f38d36 0x9361268006864b) (w 0x1a1aec60f000d 0x2944003425184a2 0xdf6566800686e7 0x1a1eacb23000d))))) (q (q (q (q (w 0x248c00343d996ce 0xffe5b9800687b7 0x1a217cb35000d 0x3424003443794aa) (w 0x123657a8006888f 0x1a24ecadd000d 0x29a400344c78b06 0x15965d080068ab3)) (q (w 0x1a2b8c619000d 0x18ac0034583952a 0x171e4a880068b23 0x1a2e6cde7000d) (w 0x137400345cf9bd2 0x174e70a800689bb 0x9522f1cbf3000d 0xe4c00342558bea))) (q (q (w 0x17ee64f80068727 0x28322ffccd5000d 0x353400346018bea 0x183e55b80068c1b) (w 0x1a308ce13000d 0xa740034127824e 0x184e5b18006853b 0x1a13dc27b000d)) (q (w 0x2d5c003444b8896 0x10062fa8400800f 0x1d3a2fac5f50f91 0x136a30ac69d06ca) (w 0x94c065461799f6 0x341230cc20b03ea 0x38da30dc63908fe 0x1bdc576813109d2)))) (q (q (q (w 0x3034196880c8c4f 0x20d403c8829113a 0x2c4fe870b1186 0x13bc51b8c1a8c53) (w 0x10c4e4462b8b1a 0x203419c832f19ee 0x18b603c88290676 0x12d4432462f90fe)) (q (w 0x33dc3fc868b01ca 0xcb419b8563102e 0x24e40e585971386 0x20a4215839b146e) (w 0x2032318c00b00f2 0x10ac44e8c0d1bbe 0x1e4414841f0852 0x147c31846578016))) (q (q (w 0x24e2317c62f0cae 0x107c214842b1bbe 0x18c600580791052 0x18bc31886291009) (w 0x2a6a314c62d10fe 0x107c214842b0c56 0x18a442f872f00ca 0x2272032c00b06ee)) (q (w 0x10ac4068dff0206 0x1c5c6ef800b093e 0x107c215862910be 0x1352081c00b0852) (w 0xdc42cb462b89c6 0x381445a43718ade 0x18be0058a2e8c5b 0x299204fc00b013d))))))) (q (q (q (q (q (q (w 0x2c16346318016 0x195e0058a74858f 0x28e2349c00b1579 0x2c58f46998016) (w 0x1a7e00589128d37 0xe7220fc00b083d 0x2c215439d8016 0x1a860058a408857)) (q (w 0xe7a214c00b0851 0x2c1cc439f8016 0x1abe0058af88733 0x2d4a359c00b1699) (w 0x2c3f446cd8016 0x1bb60058c908db3 0x10da379c00b1569 0x2c63f44378016))) (q (q (w 0x1be60058ca48deb 0x345238ec00b19a1 0x2c69947658016 0xc8e00583228f27) (w 0x1c523d0c00b17d1 0x2c68147158016 0x1efe0058e288f67 0x174a156c00b0559)) (q (w 0x2c71045d38016 0x178e00585e28f83 0x2c2a3e4c00b1c0d 0x2c03547cf8016) (w 0x1f8600587e080d7 0x1ee23f4c00b1b71 0x2c6bc47b98016 0x184600586109013)))) (q (q (q (w 0x26c21b7c00b06dd 0x2c6b7480f8016 0x206e0058c189027 0x28b240fc00b18b1) (w 0x2c1a648218016 0x54e0058152869b 0xbe2005c00b0f89 0xb643a847c5842a)) (q (w 0x68c060809e904f 0x14a060c3870552 0x47c4fc4053821a 0x20c6096809e9057) (w 0x18bc419c12d0635 0xd8c1a6437f86fe 0x20f634d838a869b 0x20fe13d80690d35))) (q (q (w 0x1b341c2835f0f81 0x187c1ff484185b6 0x68c1c448458c3a 0x212609c81a3835e) (w 0x6cc155869306d9 0x1d2c3a486bf018a 0x1c2c12b80950416 0x1045d240c58eaa)) (q (w 0x1f040b1410b8216 0x199c15786be86db 0x2136105876305b6 0x27a428c70f1219) (w 0x32722c2c6570b0a 0x764ec801d1c92 0xbec18082f11c91 0x2e5c0c4820a90cb))))) (q (q (q (q (w 0x322c08b8e4900c2 0x36dc61a8177003a 0x24b2437ca2910ca 0x223e0c48d6d165a) (w 0x31b444ec09506e9 0x1d8c1c2888f0416 0xc82447c09f05b6 0x1004039892d01d6)) (q (w 0x85444787c90ba6 0x21bc17880d705f2 0x2ec061880712d2 0xe142eb81a5013e) (w 0x36dc3b182db071a 0x25544328c3502ee 0x3ae4b68a29003a 0x21ac03c801d12a9))) (q (q (w 0x7651480eb11ee 0x5ea075c4e306e5 0x36dc71645d78416 0x7600e8a291436) (w 0x34e2432c0950e91 0xc94095486b85da 0x75e0eb862e8257 0x21be12b80950e95)) (q (w 0xeec63a84b10981 0x5402786128963 0x223e2e5839e8c27 0x9ea464cc2b1be1) (w 0x94c16d8b2d0d36 0x1a6c588815a84f7 0xbb451a8b770f82 0x23765d583d691b3)))) (q (q (q (w 0x1e841c281e90cad 0x1c860f4872091c7 0x27d247bc2e31821 0x1a1c0bf48fb8c6a) (w 0x934105844082ff 0x8f42204903843e 0x7419988a89217 0x18e465748a991be)) (q (w 0x376c4df8c34921b 0x334a454c8a902ee 0x237a488c237064a 0x22a4445801d066a) (w 0x16163898584803b 0x28d241fc83f0041 0x222e3e0824f15b2 0x30aa454c75d11c5))) (q (q (w 0x1cd42cb48df8102 0x49e1a9812691c7 0x244e22b845b0c09 0x2f9248bc2db1649) (w 0x115c26549198c6a 0x1b3c489491f88b2 0x2d7a496c4cb1247 0x188622b84550c42)) (q (w 0x2d7a498c52d1861 0x1c1c46b49398c4a 0xc94065494797ee 0x333449b40cb846e) (w 0x6400887e692a3 0x147c61849558036 0x258e1578ab892b3 0x72276c4ed0039)))))) (q (q (q (q (q (w 0x1d7c00e41e783ce 0x1d863b0801c8ebf 0x722a6c54d0039 0x1d9c00e44ef89de) (w 0x16762ce801c8ecf 0x722aac5550039 0x78400e41e583ca 0x153e2a7801c83c3)) (q (w 0x723adc75b0039 0x154400e447188e2 0x154e2a9801c8aa3 0x722a5c54b0039) (w 0x15f400e447788ee 0x15e62bc801c8afb 0x722bdc57b0039 0x167c00e457f8afe))) (q (q (w 0x16862d0801c8b3f 0x7223dc47b0039 0x16b400e447d88fa 0x1206240801c8b5b) (w 0x722d7c5af0039 0x16a400e45a58b4a 0x13ce279801c8b53 0x72273c4e70039)) (q (w 0x138400e44e989d2 0x168e2d1801c89c3 0x720f6c1ed0039 0x14fc00e45a78b4e) (w 0x16ae2d5801c8a7f 0x722a0c5410039 0x15dc00e45438a86 0x76e0ed801c8aef)))) (q (q (q (w 0x720ecc1d90039 0x7bc00e41d583aa 0x7ae0f5801c83df 0x722dcc5b90039) (w 0x16cc00e45b18b62 0x16d62da801c8b67 0x161a00ec5b70039 0x16342c445878b1a)) (q (w 0x120e2c684828b13 0x157a27dc58d09f5 0x16340fb455f8b1a 0x7ce2c681f283ef) (w 0x13f227bc58d09ed 0x163427a44fd8b1a 0x16362c6876889eb 0x2db22dbc54d1b89))) (q (q (w 0x1d7430a47698c6a 0x25a638b8a428c2b 0x4aa413c1e9104d 0x18e448b412b89d6) (w 0xdbe048836e922f 0x2752161c4210585 0x70c1d94047808e 0x1600288c48767)) (q (w 0x27c31782f30d89 0x25ae2a68728918b 0x1d8c4b6c70d1b05 0x25de2a0895492e3) (w 0x21724bcc7291b6a 0x25e438789550aa2 0x21724b8c76312e2 0x1c3c4aa85930a3e))))) (q (q (q (q (w 0x25e622c84550e1a 0x25e4394851f0b25 0x11644b884550ec6 0x25c41a388ee92e3) (w 0xa8c12680ca92f3 0x25f603c8a9a8197 0x262e22b84551271 0x248e22c89230d75)) (q (w 0x1b1a4c7c6231276 0x115c496499f88f6 0x188c491492d88b2 0x286c3d387e69247) (w 0x25e443149ab9452 0x154439649799356 0x25e42a889769357 0x228419588d692ef))) (q (q (w 0x24fc4b888ef178a 0x25b44bb48d792f2 0x235e4bc893f11ae 0x24fe2d980c30b61) (w 0x112a315c3250c55 0x14fc3f3895505de 0x12ec08a81010a96 0x253a4b8c3a1097e)) (q (w 0x235c2178977830e 0x189449649239246 0x253c14e88bc925b 0x24b42688187023e) (w 0xf5c4918943053b 0x13b449d8863124a 0x116422b84e109de 0x25c44a7492d91ae)))) (q (q (q (w 0x132c0c383e5090a 0x235c22c845708aa 0x25e6496862512e3 0x26c623b854b0b61) (w 0x25da4dec49314c5 0x26f429f8955188a 0x2144bc8211046e 0x1054208808b0112)) (q (w 0x24b446b89b1082e 0x25da4bcc9251286 0x266c15786990e9e 0x16c400e853f12aa) (w 0x26c44bc81c508f6 0x244a4bcc8d7125a 0x26f630f89138b7a 0x25524bcc94312f2))) (q (q (w 0x18cc2d88ab30a7e 0x24b44d8847b0776 0x6840b9497992f2 0x12f428e80170226) (w 0x125429f85b30fd2 0x1bbc4c741738e26 0x5cc4aa8c4504ae 0x24b44d88947129e)) (q (w 0x2d020b9c979124a 0x188c305492d8462 0x1e543f3823d049a 0x1bb408a810d0202) (w 0x8c41ee845b08ae 0x134c491893a8c17 0x182a3cac3dd09c2 0x182e0b987950c6a)))))))) (q (q (q (q (q (q (w 0x1e5628785170975 0x25542a58a011671 0xeec3198ab30f2a 0x182c492492389da) (w 0x22f2305c1731246 0x46408f894f184e 0x116422b84d1030e 0x1bcc1ec48bd91ae)) (q (w 0x251c4a7857f1226 0x5cc305894308f6 0x24944de89709227 0x24ec30589431226) (w 0x218c14e89249227 0x244c27784ed09a6 0x235c22c84571276 0xa760b9860b1286))) (q (q (w 0xa742be8947129d 0x97c0bd429d82e6 0x15ec4aa44d38d8a 0x134c17982af013e) (w 0x2f3c202840d076a 0xed623d84ed02e6 0x69c4aa854b0b71 0x1b41f8809f0f2a)) (q (w 0x1fa21f8c4ed02e6 0x143c28b857b1012 0xbcc1f8840f103e 0xed423d84ed02e6) (w 0xfc440f840e89a7 0x1b1437982cb0af6 0x11ec276817309a6 0x15fc4bb43b5876a)))) (q (q (q (w 0xed415786c50de6 0x189430f892508f6 0x250c46b829d0c3a 0x23220b9c1730c16) (w 0xa76249844b009e 0xabe4a3875b129d 0xbbc3f3417382e6 0xf5c21743b585e2)) (q (w 0xeec4928623053a 0x251c4a783b507ca 0xe841dd83c3124a 0x24ea1f8c45708aa) (w 0x130424284930996 0x147c29988830226 0x116422b84550b26 0x112e46b894b02e6))) (q (q (w 0x121448f43f187e2 0xfbc089893b097a 0x7142e688830aca 0x249428f8533012a) (w 0x34f41f28593129e 0x116c22b8455137a 0x235c4a5817308b2 0x112c1d083f11286)) (q (w 0x14cc53c888287df 0x30c40b988d71296 0x189449283bd076a 0xfc44a1817307de) (w 0x2d5440f43b58896 0x184411b8325098e 0xfc44a189bd09c6 0x261a1f7c44b076a))))) (q (q (q (q (w 0x131e0b984f112b2 0x218c1a388bd11dd 0x26f415187e7098e 0xfbc49d844b077a) (w 0xed41f8894302e6 0x112c1d083e482e7 0x250c0b989250c4a 0x5ce22b845507e2)) (q (w 0x24da1a3c1090fcd 0x235c4a581731262 0x363a157c2af076b 0x5cc4a843ef8462) (w 0x25521f8c45708b2 0x126424d839d0b8e 0x253c1ed857d09aa 0x9341da84e7128e))) (q (q (w 0x84411b832506fa 0x22c044808507e2 0x74420b84150822 0x10bc46e8bc083a3) (w 0x17b44a3894f012a 0xabc00a823113ea 0x7460e88173009e 0x84619284e70809)) (q (w 0x250c0b9898b126d 0xce4450424d83a2 0xf6416d82d111de 0x25dc15788d71296) (w 0x93646b824d124a 0x93612683b508f5 0x115412689391249 0x250c0b9893708ae)))) (q (q (q (w 0x52c17e41d183a2 0x93423d801c849b 0x139c52c84d7055e 0x126c3c9424d947a) (w 0x61c4a786ef09aa 0x61e273824d11ae 0x4c44d98a47068d 0x72126c6f705da)) (q (w 0x1e6a1a3c47d03de 0xd1c38e869b049e 0x934431807911de 0x24dc17686f708ce) (w 0x93627382af02e6 0x4e423881db0039 0x1c4438984d912aa 0x251c4a7874d0dc2))) (q (q (w 0xf6612684e7055e 0x58c1c5812f0c5d 0xf6e273806f03da 0x1364099869d013d) (w 0x1d343a783d90dc2 0xf6c4a3894f0dde 0xf6615784e7068e 0xd1c1ec865712ed)) (q (w 0xf6627382af11ae 0xf6e0b9897d126d 0xedc1f685610b61 0xbbc2e58c2b0bde) (w 0x9bc154818900d6 0x235c118863713e6 0x9340c384e7055e 0x24dc03c886300de)))))) (q (q (q (q (q (w 0xf6c4a781d102e6 0x742035c3d911de 0x1ac6164187937a 0x22c0448085030e) (w 0x1ae20b84150822 0x218c2748a590ee1 0x1884616804100f2 0x5cc49b806b124a)) (q (w 0x22c20884150112 0x61e0e88417010a 0x116c22b8cdd1ba9 0x7443108c2d0c46) (w 0x10540448173126e 0x105c042808b0822 0x1ac492818711de 0x1ac2be897680d7))) (q (q (w 0x5cc49b82d711ae 0x27a035c45708b2 0xed4035408583b6 0x21dc19a88b280d7) (w 0x1d644c640899a3e 0x5ce1188a0a8117 0x2220c3c75d1319 0x2262044c18706c6)) (q (w 0x28c20c3c85500f2 0x118a0e8c10500f2 0x88c0e888710136 0x1e4482885f10e6) (w 0x61c07e810f093e 0x28a441a409b820a 0x26e04d80fd021e 0x1aca0e8c5170a31)))) (q (q (q (w 0xc243e9424d8dea 0x4403242a98da2 0xabe5dd80190036 0x1a6a16bc6df1925) (w 0x1d8c4d5430983de 0x94c57983d6876b 0x1ac4e543b78bf6 0xf6e0358ac887b3)) (q (w 0x1dda1f6c06b0b85 0x1ac3eb43f180d6 0x105603587848823 0x1e1a046c06b0119) (w 0x1ac3bd441780d6 0x112e03587dc885f 0x1dd222ac06b0fc9 0x1ac3b5445780d6))) (q (q (w 0x106e035841a88b3 0xba222dc06b0cc1 0x1ac60b42e980d6 0x119e0358bdc88c7) (w 0x3442238c06b1589 0x1ac675447d80d6 0x73e03581ce898f 0xe5a269c06b124d)) (q (w 0x1ac663439780d6 0x11603580448a33 0x33922b0c06b0f61 0x1ac71245c380d6) (w 0x5f6035817c8b8f 0x2682237c06b08dd 0x1ac00245cd80d6 0x17ee0358bda800b))))) (q (q (q (q (w 0xeca0ccc06b0331 0x1ac2ec43b380d6 0xb5e11882d680d7 0x230a2ecc9ad07e1) (w 0x1f1c208460b8e16 0x124c31543b18762 0x95c4324611846e 0xbb40fa86ea8c43)) (q (w 0x125429f89808c57 0x1b465a08dfc8cc3 0x1d9c0f781db1189 0x22e238ec47b0deb) (w 0x1d841c9476b8a82 0x1544157439385ae 0x18f422d47758a82 0x1a3e401868e8eef))) (q (q (w 0x1dee479832f11b5 0x1d1c3c2c6f30d89 0x15f43a647478afe 0x18e44cf47878dde) (w 0x1ec6158809e8f2b 0x16be24085af1079 0x1afa3e3c4810039 0x27c45c86970cce)) (q (w 0x103234bc4770902 0x18e435f47d788f6 0x36d4333876a8fbb 0x1dae52787270e52) (w 0x30823f2c677190d 0x1f9439647e785ae 0x256c394895b0e1e 0x76c0f7809e8fd3)))) (q (w 0xb1e16386c29013 0xe3241ec4e70b61 0x376c31c8863963a 0x8f43bd8441142e) (w 0xb4411488db1b66 0x10cb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,145658135095417907623300921830533836619780),(3,140202900766822),(4,19948899503771746941583364),(5,968384433756758169),(8,128657491853445),(9,68725584338964),(10,15638241382),(12,128657491853459),(13,128657491853475),(14,9445732883617782431840),(16,100617126215782),(22,3726571090403085459461),(24,127555161342085),(28,125358554259597),(32,13423403111),(33,11074158636),(34,25993897577256564964868112),(35,19949268479188367631859716),(36,57181517660167),(37,1144045712696524903),(38,14362927207),(39,15369789542),(40,1053967672365301863),(41,120960709206169),(42,139102986281108),(43,127556302176392),(46,1188963496839159812),(47,1188989885118226436),(48,1044941227429077125),(50,9334782164709875376193),(53,172884213834880818874759836638673818034182),(56,900803498022609028),(57,77380624540850778849730725),(58,806238902172024876),(60,5704785945),(64,1053967672365326439),(66,869290396399829088),(68,140200685576246),(69,140204712665278),(70,1823983139865886726),(71,131406874599526),(74,17114718310),(75,9076870068534930620518),(77,864777450117832748),(78,16980418786),(79,11678236816),(83,53332622319625),(84,129757943210147),(86,53332622581777),(88,436899745752399889),(95,8781713156152967176329),(96,9445602264932857208983),(98,1148557009039655014),(99,7674638256168252833925),(101,1044953324540158054),(103,1926992330709070757955680631570436),(106,382836206641291283),(108,9224371956933029175443),(111,5172633493307874108342654270357656),(113,314468205850267247214774861862),(117,7933059333877948137574),(121,1324114368627269669),(122,1153047412648313005),(123,8412616112100734443564),(127,860218),(129,9335011857087903858753),(133,968391030155190375),(136,6494037635399687618700),(146,84023517550922875531362322),(147,609136625364445089288950341687),(149,9076766468696171503718),(156,819742003801809042),(157,74356833937019841417511061),(158,65289890285392777876488328),(160,72242025639115965536231564),(165,100066363891861),(166,118761551487129),(167,572010485097603104),(169,977387234293719193),(170,114905475416096),(171,1153061707574919358),(174,9076870068534930358374),(176,4612172464368527310884),(181,140204712960220),(183,129207985799341),(185,11073781804),(189,1071984267951915110),(190,2109620689871344523598971118075908),(191,9076816006643677257830),(195,864785696656367660),(196,819750800901554279),(197,1004350551364132889),(200,100067035111527),(201,391843406231576596),(203,571991241227755547),(204,170158797841034074156605337931620347330564),(209,1153027619291390103),(213,10470006849),(214,14966546578),(218,563001636575420442),(220,247715023881969684),(221,1144003376331268222),(226,15638012006),(227,12281397292),(231,158470228893074475671022075910),(232,1108009768114151602),(234,88521357631584),(235,106114751668377),(236,88521357598816),(237,106113677910112),(238,47833453600787),(240,88521223381088),(242,88521223315552),(243,106113677893728),(245,88520954880096),(246,106113677860960),(247,106113677795424),(249,5940563246247708852321),(250,16577388646),(251,7084274890716094791777),(261,1908838),(264,70125630574459423805980768),(277,6346409630817382137884),(281,1044961019846369413),(283,16577650790),(284,8707894651364685750405),(290,1324087980348203042),(291,1324114368627269666),(294,1153027619761266845),(296,11745419366),(297,12282290278),(298,128106460422247),(299,17114783846),(317,110513872101478),(319,1044961019443748997),(321,4612122914322634711060),(326,3837377684774584688677),(328,14295474234),(332,743183009428160540),(334,77077470577609399957078118),(336,4706034071859358215387355275894882),(337,15235047526),(340,3800421132487614685207),(342,1153061709118185655),(343,9335106463470297022591),(345,77379960372502880687882413),(352,463922444504834121),(353,8634121187518869840077),(355,9445804952206936744094),(356,140750441922735),(359,140750441922733),(363,16980599013),(372,166075409153982029772783138995967258312708),(373,549493036313698323),(377,16040452198),(388,869299743725199456),(397,104465886920854),(401,9076667379610375471257),(402,118210990497894),(416,1026904834391244828),(419,77379443782593027605930080),(422,140200686051481),(423,16911966253),(424,32439284260889),(426,69825498406943),(429,1458197),(430,131404995551334),(438,7969862730238389305480),(439,936859234150260876),(440,572024229395660831),(441,7969961829224621981798),(446,1031442525658071142),(447,9482495749231985606809),(455,89070240825411),(457,9335083942173356114016),(458,117656267792451),(459,30529029805961730265759748),(460,108312768168068),(461,109412279795844),(462,116009349562500),(463,124805442584708),(470,563017030409297997),(472,262470492258837264976979705860),(473,2028481146727829771642927361236998),(474,1139540461855711328),(475,1031434278112747622),(479,972894630923616409),(482,71335183677961896250147016),(483,1026932878649892996),(484,1026937276964839556),(487,179226167279687),(488,179227241021511),(489,179227241136199),(490,1148545463496523878),(491,14362935495),(492,2656538328690782707716),(493,163424709612943488351884935172),(499,1499309),(502,31133492715769044853112836),(503,15369183379),(504,1783450743219552262),(507,68726658211932),(508,1134996176539451420),(509,454914145604149284),(511,9408902454660233035878),(512,9445876990557373472871),(515,125908377215149),(517,138549539258492),(520,1783483732595408962),(522,1751925545827958790),(523,1765436344710070278),(525,1824016129241743426),(526,60480052568134),(527,112710814679172),(530,3726467505962992566307),(531,11007107205),(532,120407396073604),(533,129203489095812),(535,1841997538375368710),(536,139105066270805),(538,70124191539250145991589913),(539,1148557006690852966),(544,127556302192804),(545,1153052362061488304),(547,1153061709117907046),(549,1837526928123854914),(554,1769972933713297474),(555,1806001730732261442),(556,1751958535203815490),(557,32947139744651717296799788),(558,1108003718585311379),(559,172881056776391677436787119654297764478982),(560,572010484829167638),(561,14462819345579271913478),(563,14610393299268996825094),(564,18445188629502782599727253331441336326),(566,1513254010118275088),(567,29017208385589903601303558),(568,32039744327097051387052036),(570,35738087776294),(571,14027432032),(573,14027399264),(574,970583378695953333385852747782),(576,14026940512),(577,941364485729419361),(582,140204712640614),(584,14647120165776485146642),(590,129757741351014),(593,130300651741276),(594,3837377677628765667349),(595,252568180981081323446043262992),(600,70126147137343280607690900),(601,8154420255612885737608),(611,262473817026188621641226010630),(617,15089873537195483340806),(619,999917878962077846),(622,1153061708111528038),(624,119311441764448),(627,119311441666144),(628,119311441272928),(630,119311307448416),(631,119311307055200),(633,119310501748832),(634,977398781112287329),(635,977398781111894113),(637,977398780306587745),(638,977397680794959969),(645,454916894383251476),(646,14295539756),(650,9445777926760882086064),(652,314473947251642101741538902022),(653,77380660758732454326886425),(658,572010485097168925),(669,490942942623146004),(671,121510733455456),(672,139103053766752),(673,121510732996704),(677,121510330736736),(678,139103053717600),(679,121510330343520),(680,139103053652064),(681,121509793472608),(682,139103053258848),(684,1062977070777794662),(687,8154442781860312612961),(688,1807988108997664309254),(690,8781695138458540515430),(696,1071974922304405606),(697,14462814860124271362078),(698,12913288357382577635358),(699,122610245099616),(700,140202699612256),(701,122610244640864),(702,140202699579488),(703,140202699120736),(705,8191322758109136601190),(706,77380661402819776862339216),(707,1004422578033639521),(708,1144036915529629793),(709,1144036915530088606),(710,1157564759123951713),(711,633902378470293652773843484828),(712,74357387415896648360018022),(718,122610379333728),(719,122610379268192),(720,122610378874976),(721,122610110439520),(722,121510599204960),(723,121510598811744),(724,121510061940832),(725,141302076547168),(726,141301808504928),(727,77379259283622694401474656),(728,9445732885817342951520),(729,9445732885817342558304),(730,9445732885816805687392),(731,1139532208202743836),(732,9445723876418527690848),(737,2576128490155725788161253572739078),(738,454910297112125460),(739,255035597656455968619560566788),(742,262470491963644302907209203716),(743,9445881513400602271846),(745,100615918256230),(747,130855172620390),(748,163421989087109479419942584324),(753,869295345275969638),(762,1144045712696664167),(765,32039854998554296940249104),(767,100617260548198),(768,1067478471247413351),(773,140204712886465),(774,1108016365787439206),(775,1108014716520284262),(776,999917329072070758),(777,140203101831270),(778,140202632290479),(779,609131789255712101706524459154),(780,124258102992998),(781,110514207752337),(784,1153061709118423142),(787,628939434347187993419564957849),(788,729663412841750553),(789,1126024165750923366),(790,100059853537308),(791,12953460894),(792,122607426191521),(811,140200686117008),(815,1044961021390299300),(816,8449595192838920413280),(823,69825297080375),(837,11946795156),(839,1783486482448433198),(840,1648386740300103726),(841,140200551833744),(843,42540427889217104313485365769359065172),(844,12819243169),(845,106115691372688),(847,8191327264458147430550),(848,70125667436400930001584260),(855,106114751766686),(856,9298154421375527026716),(857,1153027619761266848),(861,463922444504809545),(870,140750441865376),(872,8560320698775345209508),(876,9224480020230516654212),(886,1031443076219175060),(889,1450142),(890,8560226105037402456160),(892,140750441865373),(900,391848905669009433),(906,76776087812525477948702852),(910,8560194579840010862688),(912,972883632652976273),(920,12282175532),(923,90166128189508),(927,1139541012685430828),(928,490945691066671136),(931,77380661339771582109180000),(935,1153061708313116862),(936,7674638256168789745804),(939,7933005275836261277832),(941,17249067104),(943,141304358510688),(944,17249050720),(946,8117540287063797284996),(947,17248559200),(948,15369535661),(949,1139548158906073172),(950,14499438098204019703812),(951,125906028175508),(952,1876146),(953,14794586003383372529668),(954,9335106465118758625376),(955,33551713334923474141462572),(956,15089733908562725355524),(957,116561118470228),(960,29319845709387882234544132),(961,1031441426146705561),(962,1153052362061512862),(963,9445881521097653338208),(964,14757800630218742456338),(965,1135033010446934044),(966,38085258972452033805811718),(967,3763523139640452431888),(968,38387896264766051968630826),(969,14161322130),(970,1153051260469248096),(971,3252503),(972,1044935730676400291),(973,135252682399910),(974,563009333559468052),(976,17114341536),(978,3252517),(979,1253509),(981,3252519),(983,3350823),(984,105014837362832),(985,1153061705292841117),(986,3219773),(987,3984965150914137309189),(988,110512596877470),(990,3350845),(991,9224480039473044013205),(992,106114550341785),(993,89070240825351),(994,1458213),(995,9445732883614561083488),(996,140204712665271),(998,3252551),(999,14295916692),(1001,463924643527991334),(1002,33551602663466231138893870),(1003,8560262138234951237728),(1004,11946573868),(1005,3219805),(1006,1153052362329890992),(1008,110513200857246),(1009,172881056634402425068398018199786461724678),(1010,1139541012484096084),(1011,140754468774108),(1012,1153042465113997396),(1013,60452784982333112796184708),(1016,900808995714924616),(1018,1107989974220054691),(1020,774708206148550700),(1022,69827377856604),(1026,1144003375592931454),(1027,15369371784),(1028,106114550341728),(1029,1026909785281298532),(1030,729668911339962396),(1031,1044940128051798161),(1032,77380587633862829611196548),(1033,108312969625746),(1035,963859390498111574),(1037,65289927305007551975219255),(1038,12214222855),(1039,1053962173867958469),(1040,125908242702482),(1041,59380608049219),(1043,936854835633987724),(1044,954852191243370580),(1045,572004985391734809),(1046,9335119974268909715500),(1048,824254399589310608),(1049,855784545655709849),(1050,864780198695960640),(1052,819744202422255670),(1053,9408839397670125191322),(1054,77379443800615123703898208),(1055,869295345208860774),(1056,140750441865369),(1058,9408902433218614861925),(1059,139104798384301),(1060,77378373718300618474578066),(1062,139103993077862),(1063,8449590678241492107427),(1064,139102986657985),(1070,140754468700365),(1071,729666712316706840),(1073,9445633791779448987785),(1074,77379074654016082943836215),(1077,125906363555973),(1079,1153061709118160998),(1087,1134996176338190460),(1090,1053962173263609884),(1093,7121267467951726141593),(1095,125909316288644),(1102,8818403954829229801574),(1105,1026932878649893029),(1108,140200685994137),(1110,29319882611912367979831316),(1115,12214853699),(1116,1053962173800874068),(1119,100615783284764),(1126,105561505398829),(1129,138551351410752),(1132,869295343665332372),(1135,631420150608693100144670056551),(1137,4685972947613352714272),(1141,990909029164671124),(1144,1876151),(1147,563003834994483255),(1149,8449626715836416032900),(1153,12953346150),(1154,954846692409614360),(1155,1416263395516071695166875080784786096824303620),(1157,127556302176295),(1158,110512731095193),(1159,1067470223769706644),(1160,534855084482626399623435165798),(1163,110513871962265),(1164,17181941989),(1165,864796144030826657),(1168,6567707480166834651204),(1174,15772483813),(1182,9298212976966775767068),(1183,9445732885817342435424),(1184,139104127500388),(1186,5192923331760982463072209833967816),(1188,120960574849172),(1190,990910679573217413),(1199,1139548708125507612),(1201,9445872505653202387046),(1204,10268680257),(1205,1153060609606721632),(1206,17181941995),(1207,12282134661),(1214,116556756066369),(1215,77380661420835825108852808),(1217,423386197889835030),(1218,436896996973273119),(1220,391858252256043033),(1224,140754468577437),(1225,1458349),(1226,129754184654988),(1227,9076798002144061595846),(1228,900825486979563565),(1229,633895425966095133300089233584),(1230,16913006764),(1233,1053962173263970376),(1234,105565935550609),(1235,140754468954238),(1236,1876131),(1238,14647012050793696116740),(1239,67103315980376956441165979),(1240,9445732883618118344800),(1242,9076798002144061595798),(1243,1153051260469248145),(1244,131406605836410),(1245,127558718603437),(1247,1417379),(1248,563003286043754525),(1249,572010485164728352),(1250,14295531673),(1254,1153027620230914201),(1256,125357748953229),(1257,16980598910),(1260,1745043),(1261,9076770979996407218326),(1263,140204713017537),(1266,1108003168359571608),(1271,1044961018638311557),(1272,1153052362061512897),(1274,70126147164364328548991108),(1276,69822948237334),(1277,1157564200911634496),(1281,56631627382820),(1283,76473302901284455144849452),(1284,11544002625),(1287,436895897662758932),(1289,16980123838),(1290,11878793260),(1291,106114483273864),(1292,4161200135),(1293,1253523),(1294,47834460618772),(1296,990912329042010260),(1298,1343651),(1299,16911802397),(1300,163),(1301,968374537145335961),(1304,83571272851480),(1305,1044941228704391304),(1306,106115154436246),(1310,1499300),(1311,140754468774052),(1315,135252212474006),(1317,140750441808031),(1318,127556302250120),(1323,1153061709319864540),(1324,999917878962077875),(1325,2089251613885661232703218800181252),(1326,15570673800),(1331,11611168916),(1333,37480722275692617059024940),(1334,15369347208),(1335,127555094233224),(1336,118779397026608461018873860),(1337,127555161317512),(1340,14295646365),(1341,50583374045204),(1342,1286291),(1343,572024229395619902),(1344,139101174366368),(1346,83567246155800),(1347,94568201068568),(1349,563003285440069652),(1351,139104127500332),(1353,68725584339012),(1355,120960574849181),(1356,1148524020133937302),(1357,116556755902488),(1358,69825297104947),(1359,468414498119122961),(1360,140204713017564),(1362,499958389490360388),(1365,486445941273698340),(1366,140754468831325),(1367,1153051260939215024),(1368,8560248627436069265541),(1369,129208187396292),(1375,90720179093532),(1376,8449599696438547857613),(1377,59380540940324),(1379,1153027620230865041),(1381,6174711875),(1383,12013568054),(1385,15704875175),(1386,17114833116),(1387,14295646361),(1389,1153051262549885121),(1391,108308070047764),(1392,454914145604149268),(1393,454911396825079828),(1394,3837377677627759034388),(1395,3726679198787327729684),(1396,77380661434362020241064114),(1399,486445941273698372),(1400,50583374045252),(1401,118209782268051),(1403,499958389288804420),(1405,14462634679850527547410),(1406,391847256133091353),(1407,69219341839917901845012500),(1408,486445391383535689),(1409,8117540287063126122644),(1410,67626139820052),(1411,563003285440184340),(1412,972894630655066260),(1414,81915763957768),(1415,990910129817329812),(1417,74357129229057803381031049),(1419,7969952822025300361364),(1420,9335020892328396300436),(1421,9445800448059164459184),(1422,109961968525449),(1424,1153060609405452493),(1427,1135007169977524287),(1428,53332421566534),(1429,1044945626281066641),(1430,13490241681),(1435,9076798002144061571095),(1436,125909249663177),(1437,47834460635158),(1438,67626139820100),(1439,9076798001593970114583),(1441,15772459172),(1442,3800421139085892444185),(1443,140750441676945),(1445,7896071205259382882324),(1447,7047480491656887853192),(1448,1153052360249286801),(1450,9076793500193768792262),(1452,129757741613220),(1453,9076798002144061104275),(1456,8560262142083443769353),(1458,9298154428528259072029),(1461,139650796011665),(1464,29319919527919614859747397),(1466,31435797966661147397750805),(1468,9224480046622017118371),(1469,3579060210200169652249),(1470,1153052361323290800),(1471,972888031169290388),(1474,130307497607292),(1476,972864940955304072),(1477,968378385771675807),(1478,4482947375374627096552869110947985),(1479,563017030879158357),(1480,572010484829044758),(1481,130306759041148),(1482,1067421839351619669),(1484,7969817686545936883848),(1486,423386199232012313),(1487,423386199433338905),(1489,109958210052154),(1490,968391031162069145),(1491,495453140528439334),(1494,128657491853370),(1495,1139548708125474840),(1496,1053962173263740972),(1497,609133602681357536389220491319),(1498,1135005522187026556),(1499,9445804950007443751057),(1500,954852191444303900),(1501,1053962173263904832),(1502,50583239335955),(1503,1139541013557887076),(1504,130307497607301),(1505,2576128492272046993798200480104454),(1507,3837377677628094578708),(1508,463926291855884326),(1509,3763460089245669244944),(1510,2576128492272047016320048250077190),(1512,572010484828979259),(1513,8449581680390435315910),(1514,436895898602283033),(1515,1053962173263822902),(1519,1677885447),(1520,436896998315237401),(1523,139103993372892),(1525,53332421550100),(1526,139103792046273),(1530,9445872506202085826686),(1533,9335119975917640220700),(1534,21103969149531304465220683371974770718),(1535,141304223744064),(1536,5704802324),(1537,105784551419031454325391380),(1539,1499284),(1540,1004359347591520278),(1541,486444290798067748),(1543,9335119974269178839068),(1546,69826370822199),(1550,1139541012483932224),(1551,1139548708125802560),(1552,1153060609606852828),(1553,105564190425152),(1554,1135035763589218428),(1559,13490299033),(1561,125906362662940),(1564,138546787131421),(1565,85771705942044),(1566,38387896044061079367925786),(1567,9335178522158611300416),(1568,563009333223923732),(1569,139648446742653),(1571,486447590608248900),(1572,549493036313624595),(1573,999917328065290387),(1576,1126035161941237907),(1577,130307497607226),(1579,549500184615862322),(1581,12214255644),(1582,972894631594885267),(1583,15369142316),(1585,3984965149814021595204),(1586,140750441783456),(1587,572024230268117079),(1588,5192928283521803164900276073914438),(1589,1212563),(1590,1139541563179401409),(1591,10268131356),(1593,1022435876964696212),(1595,14499438109751106387972),(1596,436884902143959057),(1598,10537345068),(1600,138552760500348),(1601,3579091739247999885385),(1602,982954919705794484847643869190),(1604,8191327264457341788313),(1605,954863736786714770),(1606,9445881521099733590183),(1607,138550679920694),(1610,1026937276964839561),(1611,1876116),(1613,990910679572963476),(1614,14295531653),(1616,1745029),(1617,11074158650),(1619,3579060193705750372372),(1620,534852968530387177594783252633),(1621,140754468700379),(1622,117108861214778),(1626,140754468831443),(1627,140754468692181),(1628,4058752127208774099017),(1629,4685909891718998056985),(1630,1139531116745236628),(1632,4058752127208035762198),(1637,138552760500289),(1638,51682885673030),(1639,1026941124987101316),(1641,609131789255712101706524459157),(1644,972894630655066265),(1647,563003286043729945),(1648,2150175607069896720337866078683142),(1649,127554490114181),(1651,121501739794452),(1652,4612172464368527310916),(1654,58337164622344032837402711),(1656,391851654649405465),(1659,12013568058),(1660,3800421132487614578713),(1662,463922444504735766),(1663,900816142943199364),(1667,1153052360450842800),(1670,15368953901),(1671,864789545618538560),(1673,1148555360443310255),(1676,1067478470241067140),(1680,1026909785482362908),(1681,139649050886270),(1682,11611086981),(1683,9445777915215808602288),(1686,125357748199527),(1688,68916741670855885104251017),(1693,9445809455258419200176),(1694,69827377872990),(1695,959355791273533464),(1696,12886155328),(1697,572010484829044798),(1698,1153060607592955928),(1699,463926292795432998),(1700,436899746289295377),(1703,3726679198787327729689),(1705,15053110669932885622814),(1706,94566389129260),(1708,9335106465120168443968),(1709,83572817018904),(1710,74357535088955371766227094),(1711,1044945627421900945),(1713,9371846778646071795783),(1714,11946590341),(1715,11946631301),(1716,16912842817),(1717,17046904958),(1718,463926292661215268),(1720,139102986444973),(1725,15235055764),(1726,11007139924),(1728,1335444),(1729,140754468946155),(1731,1212549),(1732,17181450400),(1735,11007107219),(1736,69827176415279),(1739,140754468823260),(1740,12953567392),(1741,3984965149813551734804),(1742,486444290798067732),(1746,4612235513113774563373),(1747,8449599694786998206597),(1752,9335106465120168362038),(1753,69822948237350),(1754,140754468946125),(1758,391859901523484697),(1759,671105071203450965),(1760,11007139993),(1761,77380661420849021799080155),(1763,31435871780660140518457367),(1764,30239120105491),(1765,1062946280693735557),(1766,572024229194113057),(1768,90716957892709),(1769,1212453),(1770,15369511078),(1771,303125),(1772,1135024214958579836),(1773,1417364),(1775,1053962173262864413),(1784,1053968221517553861),(1785,391847256401567769),(1786,14228332628),(1787,1053962173935091798),(1789,9224480046622352752787),(1792,7969961812175077490743),(1800,905319193217540233),(1803,1053967671761666148),(1804,1053962173263577112),(1805,7969961797884983795848),(1806,572024230066839614),(1807,68916741670855888258367625),(1809,9445795942808658911377),(1813,68916741670855888258506900),(1816,15369183365),(1817,463926291520135173),(1818,69825498669118),(1821,140754468774089),(1824,6308945927),(1826,64683877601354501627150358),(1827,139105000005852),(1829,16911966237),(1831,84117001969692),(1832,117658818330710),(1833,9335119974269178806296),(1834,116559306702932),(1835,9445872513894505971736),(1836,6752080344761731047497),(1839,4058752127208773902383),(1840,3579051173862111911956),(1842,7822320263809481760790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480438 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcd444387b30ef5 0x21944ae82d111b6 0x1ece19788f28ef7 0xcd446d8887049a) (w 0x9363bd88c111b6 0x936126867912b5 0x1c3c45c82d10565 0x934393872d0e1a)) (q (w 0x5060a082968ef7 0x50403e8335110d 0x236c3bd895b049a 0x11144ca41418846) (w 0x93416881410d86 0x1ec60d287b08283 0xd405b818100fd 0x8a46ed829b18ca))) (q (q (w 0x2dc3d8418185aa 0x602432c29b052a 0x256c3d98141049a 0x2aba0a0c8db0ef6) (w 0xb44133418185a2 0x93611482530416 0x18ba3bdc42d0abd 0x76c31747b386ce)) (q (w 0x39520edc385070e 0x1b32441cd7d14fa 0xe32450c69b03de 0xd9c32b862f03de) (w 0x66467086ba9167 0xb6c45441998b7a 0x48609084ce917b 0x146c461cdf510cd)))) (q (q (q (w 0x1cd473248c59182 0x187c08f8cf11982 0x257446183cd07ba 0x23164ab88c1118a) (w 0xc26366830903b5 0x16da464c8c51cb2 0x256c3f48e59066e 0x229446488f30672)) (q (w 0x236a2dbc8c50282 0x50445288c98656 0x1e6c11e87d291af 0x1bc446b88f306c6) (w 0x16f446285b712ba 0x37426d45b792ae 0xc2427e8e5501ae 0x10451e8c071082))) (q (q (w 0x16dc4a986f707ba 0x1dd409b8588918b 0x1b8438684db09aa 0x4de37b8b550e5e) (w 0x1c3409b84fd0ee9 0x85456186510e4e 0x2a6c3f4813f05f2 0x254c1ee804112ae)) (q (w 0x231447982ed0b6e 0x199c46f413792b6 0x269c17c87270fca 0xbb44ad813712ba) (w 0x23cc19c85b712a6 0x4de0a088a5118a 0x7cc17180a10b8d 0xd0c0d2802d11b6))))) (q (q (q (q (w 0xe344418385110e 0xb6c0a088a51212 0x219c4ab88d711e6 0x236a016c1371182) (w 0x50445281378666 0x1f941da88b88b6f 0x23163b5870d0e1e 0x23cc01685b712b6)) (q (w 0x168c26f402d91ae 0xe341808cd30296 0xb66fa802c8b47 0x1fa246ec2ef05f9) (w 0x72c19c859b0a3e 0x23be34d838491bf 0x237c479891385b6 0x504452846508f6))) (q (q (w 0x37d4433802d1252 0x270c579895291bf 0xbe428f8e5500e6 0x72c19c895b0fd2) (w 0x504452891311e6 0x237c1768df510ce 0x1c343b5407392ba 0x256c3b5c7e90eea)) (q (w 0x50445283770672 0x23cc34d81da8fd3 0x1ce4ae80730fd2 0x76a200c2dd0801) (w 0x1b1447986470bea 0x18e423d87e90f2a 0x237e016892912ba 0x220c1c281a503e5)))) (q (q (q (w 0x24a42008913871a 0x237e6fa88df005a 0x237c464c8c911e5 0xdea46fc141114a) (w 0x23cc1a587e90396 0x230446f82bd05b6 0x24a44ae840100e6 0x1ce6fa8867005a)) (q (w 0x50445282db1191 0x11fc32b83848fd3 0x1fa4039802d1252 0x242a039c8d711e6) (w 0x1a1c5618607042a 0x1cc36386c50ca2 0x18e44ab861f0b7a 0x23cc3f4802d1252))) (q (q (w 0x21400e402d91ae 0x11ec2be83470c2a 0x15042a888b880e7 0x174c44e86c4810b) (w 0x24c04880bb0186 0xb6c489838d070a 0x23ca1a3c02d0416 0xd1e09f834711ae)) (q (w 0x15e43a386f30d2d 0x1c2c2468621088e 0x23143b5448d8416 0xb41a3848d12ba) (w 0x229409b88c312b6 0x111c2c3402d8282 0x16dc4ad41418c42 0x15e431043479232)))))) (q (q (q (q (q (w 0x123616b8726888f 0x1ca016c3470059 0x79404f407389ce 0x16de3118cb8868f) (w 0x1c922e9c6f30d85 0x4a446c46978a9a 0xb2c0c4472581f2 0x9fc435826b0e8f)) (q (w 0x9ae118800f00c6 0x129413fc2170b99 0x12bc244848b01e2 0x14dc22540f18952) (w 0x3a425487790a52 0x311c36785c1004e 0xe9c2ee8d9b0bca 0x195413f44a58c4a))) (q (q (w 0x944537427f8cba 0x5866e981608a6f 0x1dae31c847b081d 0x66c1528aa50f19) (w 0x2cec6a38605153e 0xf342de83a70582 0x348c0dd83008ef3 0x31920ddca7d1452)) (q (w 0x10c461f47e98ece 0x147c29c852f12f6 0x6ec44980ed095e 0x21ae6b5887300f2) (w 0x25ea44ec1bb1885 0x21cc03c889d17fe 0x2cfc0a148c59ad6 0x23262af81c30a1e)))) (q (q (q (w 0x139c108859f09a9 0x84611b83251192 0xbc671874704dd 0xc0417c80db100a) (w 0x127c1088ac3042a 0x19446da8a290742 0x259c25584850e4e 0x6ec44980ed14f6)) (q (w 0xe9c49a87290a3e 0x21cc21888c510d6 0xe9c49a86391ad6 0x22744bd421190d6) (w 0xcd44bd42118422 0x224c473863517da 0x1e447f89750376 0x8461088d6b10e6))) (q (q (w 0x28a46918c9d1009 0x21ae4ae874793b2 0x1d9c2d742118422 0xc264fd83088b5f) (w 0x20439584230ef5 0x259c37b86eb0c02 0x35c2ff830917c2 0x322c603843101ba)) (q (w 0x23c451e8a2912ba 0xbb46b588730e8e 0x20644988ff0422 0x6ec0408c4312f5) (w 0x20403c886a8103 0x16e2040cd6b10e6 0x6ee23d81e109e6 0x185a108c6350789))))) (q (q (q (q (w 0x572184c6e905e2 0xbc46fd43c5809e 0x185e22b87f68863 0xe123a3c7671141) (w 0x1dee16d87470ece 0x1fde0808115083d 0xe2a056c56b0159 0x1a3a435c76703da)) (q (w 0x1c0c26583d10f9a 0x15ac53f873d0d96 0x2be05785928d1f 0x28e05180a50b31) (w 0x29c1f584390fa9 0xf2c0bd861d0d1e 0x11a42c9823d0d0e 0xa9436584cb0c06))) (q (q (w 0x260c0918a9d061a 0x13141ca873d0e06 0x15ac53f87051432 0x1740008246814b) (w 0x1df43d6843907d6 0x105404684a70a32 0x11a430e8593014a 0xa941e5860302f6)) (q (w 0x1a1c18684cb047a 0x48c36587050e06 0x260c53f873d153a 0x15ac2628a19072a) (w 0x28a442f40019976 0x23ca02ec10d022a 0x8c43c1826f05b6 0x18745d1885900de)))) (q (q (q (w 0x2462052c61f11c2 0x17f463341238ec6 0x371c07142478d92 0x1b3c12384ca81c7) (w 0x38c18844398ad6 0x1b4c18384cc81c7 0x1a3e02785ec860f 0x233a057c0af0b2d)) (q (w 0x2dc425346c99426 0x129e05784870952 0xd0c1a583530d91 0x147c25146c98002) (w 0x1cf669e88e48947 0x41a986c90ad6 0xd4c1a588ce8efb 0x14b443847838002))) (q (q (w 0x77c6768883173e 0xd0c2b58d9905b6 0x43be87330d92 0x41a982910f06) (w 0xa46000835310f2 0x28a46518cad0601 0x1df6000835313b2 0x256c6cc81b71381)) (q (w 0xd0c2b5877d11e6 0xa4436480010696 0x1df42978c828efb 0x1b52148c2910ad6) (w 0x164c12384330a32 0x333425384a9015e 0xd5c1ac84870a5e 0xc1c72084c5072a))))))) (q (q (q (q (q (q (w 0x38a253c56b0002 0x2f2c21c85f70c06 0x15ac183835706b2 0x134052860881c7) (w 0x1b3c236841308d2 0x2e442658b290616 0xa441a9834b01c6 0x164c25384c5072a)) (q (w 0x10543ef85970386 0x15ac7208357015e 0x15ac39e800106b2 0x296364800106a6) (w 0xd4c052853311c9 0xa3a052c6c90002 0x190c31e833f01e6 0x1f443da84550f5e))) (q (q (w 0xc4430183d10f96 0xf443e6841081e7 0x132436a82470c7e 0x2b4298852301e6) (w 0xd2c07180af0146 0x294148835706a6 0xc1c26283950df6 0x23942b58d3d0002)) (q (w 0x41a986c9199a 0x2dfa000c56b0efa 0xa6421340a389e6 0x29650d8a29101a) (w 0x214c08f89f910f1 0x8f46d940ad814a 0x16d40d9858a81c7 0x16e2079c42108ee)))) (q (q (q (w 0x13e2123c4ed08f6 0xa3e2da85b308f6 0x1a1c2fc82370789 0x1582148c23d0c3a) (w 0xae448d429f853e 0xc1e3a4874d0d26 0xe721caca8f0e4d 0x76404f43c5892e)) (q (w 0x18dc25841d983d6 0x104e2f1883e87a3 0x1a434d888b0705 0x105412f8322882b) (w 0xc541c143238dba 0xc8c16d82651116 0x1f4c36784ce8647 0x143c2c34415879a))) (q (q (w 0x1fc472c8804884f 0x11a607d8439902e 0x742236c2db1219 0x312c313842d00a2) (w 0x10427a871501ba 0x1045d2846880a3 0x1d4401a805103a3 0xc6431a86b902b6)) (q (w 0x994137824b062e 0x1d8c34d836100d2 0xc8c16d8d991152 0x1d9c236841302a6) (w 0x54e34d838280a3 0x222c132832380d2 0x20c40af437f86fe 0x54a0afc7c10e42))))) (q (q (q (q (w 0x1440b1806904be 0x1461bf824f0f82 0x1f040a9c3170705 0x93c028812d0c5e) (w 0x75c445405186fe 0x3ca028c0510d9a 0xc6a079c083089e 0x14412d80690d36)) (q (w 0x28d43e0815a80d3 0x58e51a836c82b7 0x3ee09480fb02b5 0x1fc20ebc21f00a1) (w 0x24a407d81d7045e 0x13bc0b2425b80a2 0x8bc028425f83da 0xdfe72c841286db))) (q (q (w 0x1a6c2408b8d0b71 0x98c10e886b0ece 0x1a6a227c1ed00a2 0x7b443587670f8e) (w 0x113c214858b08d3 0x13bc12f8b99020e 0x144131837f03da 0x3ec2098041174a)) (q (w 0x96c0288e510e5e 0x3ec2098041174a 0xd34402410786da 0x3ec1b6810703ae) (w 0x257472c877a820f 0x4a45798a9912a6 0x209a0ebc41305ea 0x1a6c37c848101e6)))) (q (q (q (w 0x39640f6886b0ece 0x28ac4a9834d12ba 0x104c4148209043a 0x3ce028825d04c6) (w 0x59434d85af0ea1 0x254c72c81ed10d6 0x56c1a6813112ba 0x75c079803b006e)) (q (w 0x98c209825b020e 0x3ce31c805104ba 0x2e64350862f14e5 0x28cc3e084f11562) (w 0x104c085804d01f6 0x205c11e8414820f 0x18bc539826d0fe2 0x1f040b18b990232))) (q (q (w 0x3ec209810b1466 0xd340e841d7820e 0x1fc420a811902b6 0x3ec209810b102e) (w 0x75c277826d047a 0x20ca07dc2db020e 0x29cc317810786c2 0x9b2085c051040a)) (q (w 0x56c096862f02a6 0x1f0402880fb0076 0x13d207dc10b1466 0xc5c56385ad0c36) (w 0x27c026826d018e 0x57c09681310c5e 0xfc01d803702b6 0x28cc3e080510826)))))) (q (q (q (q (q (w 0xe0a063c0f301f6 0x1c94414412d84b2 0x3cc08580fb018e 0x93c3e0812c818f) (w 0x1d8c38a40f380a2 0x14401d824b0e4a 0x1b3418c831506c6 0x93c3e0815b01e6)) (q (w 0x93c3e0838281e7 0x14412c80f3062e 0x245c27a877a81e7 0x3ee07980c7093e) (w 0x143c34d84810b71 0x11a443587670b16 0x41c31781ed069a 0xaea085c0fb01e6))) (q (q (w 0x24aa096c7c10702 0x358a0a9c961178e 0x3940a98b3b08c2 0x2104355812d02ca) (w 0x18742098215069a 0x3cc083862f04da 0x42c07d81630232 0x1441108207018e)) (q (w 0x41c317826d0c72 0x8bc21c40c781e6 0x104c0288917069a 0x42c0b1812901e6) (w 0x1622063c0fb018e 0xec27483630852 0xc6c52386e909be 0x2bcc020815b02c6)))) (q (q (q (w 0x2c09886f71456 0x104c0798107018e 0x544191400b80a2 0x144005826100d2) (w 0x71c19b8c6e8017 0xcac63e88be80a3 0x2c6a08051065a 0x1a61e5860880a3)) (q (w 0x1ee2063c61f174d 0x1f5a01fc61b007e 0x15ca079c06f09e6 0xe8450140fb88aa) (w 0x15e42a085b4820f 0x3ce31c80f28217 0xd8434d862f1655 0x4b60d4851c8253))) (q (q (w 0x136c26b85170b11 0xe0423f836e8263 0x20241c541518d36 0x18dc13741538ece) (w 0x34c08f849082b7 0x58e005885482bf 0x151438784951289 0x21d41158c0682cb)) (q (w 0x71e3358a068353 0x7464ec81150ff1 0x36440578371039d 0x53e2b38705029e) (w 0x1e1a0e7c731030d 0x74460341d78eb6 0x73c103c8a51452 0x32e0e280ca839f))))) (q (q (q (q (w 0x1d5456a873f0e4d 0x27943df42098e16 0xbb43c982fd021a 0x1b8424984970db6) (w 0x88621e85dc843b 0x181430482a50489 0x185440485b48457 0x1d8c4b5424b8eba)) (q (w 0x79c2a7824684b7 0x1d9c3ca425f8ece 0x94c0e2812884c3 0x357c30f81728253) (w 0x98e30e869b0252 0x76a060c0c10709 0x1d1c0e782bb8ece 0x4a40e742f5839e))) (q (q (w 0xc5670887568253 0xe4204823d00d1 0x1b431c8b2d0b7a 0x5cc118826302a2) (w 0x81c24f812908fe 0xe60e7869b147a 0x225c1a18bd1114d 0x1a60e783631162)) (q (w 0x1a6a094c7c10629 0xe60e78039168e 0x464022868d0b05 0x2f540a18bbd090a) (w 0x78c43a80ed0a5e 0xd542b18039036e 0x81c18187390e76 0x1c1c34d80a10686)))) (q (q (q (w 0x13141b188b1112e 0xbd4034812910aa 0xe60e7835f06c2 0x1bdc22e80431479) (w 0x35c3fc40458072 0x35c60340698076 0x54651e80430253 0xc6c1028bd50351)) (q (w 0xe417a8a3d02a2 0x81c02288a7090e 0x229a01cc1cf02c6 0x227c0fa86f71cb2) (w 0x396412940458072 0x4c20a8c039113e 0x2c12984fd0082 0xc841b08151114e))) (q (q (w 0xe4103849f063e 0xbb40e780450e5e 0x10c09a8e448073 0xe408c8a3d040e) (w 0x2a640348c068073 0x1bc41b187f505da 0x73c51e80391162 0x14d429d403985ea)) (q (w 0x11dc2c28bb0808b 0x15f412586150902 0x5cc5ac40698dde 0x4c632988ab0ca2) (w 0xf3c23d88ad14f5 0x4d601c8895113e 0x35b41f580230435 0x18141208135074e)))))))) (q (q (q (q (q (q (q (w 0x1b1c34384650c0e 0xb6c3d287cd0d7e 0xe444a813f030e 0x1bbc2d141358b7a) (w 0x2a2c4538215090a 0x10428d8d6d0b8a 0x4d431c889f01ee 0xb6c42285d50eba)) (q (w 0xe444a813f030e 0x4d410583fe826b 0x61c32882db08b6 0x11444d8411027e) (w 0x19440b9849c826b 0x4d445841519156 0x11f411f8db2826b 0x17340e181c9067e))) (q (q (w 0x14b41d7848b0f02 0x1e440c8a8b160e 0x1bec20d87bb08aa 0x116c01c8895026a) (w 0xe3209ac0451136 0x12bc29c887503ce 0x4d43b3826101ee 0x226c22d8a150baa)) (q (w 0x4fc0c380790ca2 0x305444b4135808a 0x1a20b1c039112a 0x287425788a70a3e) (w 0x2a2c09f81870eba 0x4c41d081631162 0x4d2034c63b0c7a 0x21d2034c0690026)))) (q (q (q (w 0x12bc10a85391b82 0x227c07b862515ca 0x121c45341318baa 0xcbc44c80730daa) (w 0x1d6c23d85cf0b7a 0x4c401c889505c6 0x1ce03488550ca2 0xb941738c850959)) (q (w 0x1cc44b41318da6 0x22c4009804508b6 0x1c6458240739136 0x2542b8407380e6) (w 0xe444a823d0482 0x1e5c44f89ad024a 0xebc369848b114e 0x29ec208845b074e))) (q (q (w 0x4c0228a8b160e 0xe444a889b1032 0x1cc29688b100d2 0x4d60f6838c80e7) (w 0x3dc54581638ece 0x2a6c44c8855142a 0x226c022845b0baa 0x1cc24f80690026)) (q (w 0x8f4245812482e7 0x98448b8001160e 0x21543288a1502e6 0x206420881310f2e) (w 0x11422d8a9b1132 0xe444a80131136 0x116039849f00d2 0x72039c2e71891))))) (q (q (q (q (w 0x542092c47b09e6 0x1fe2098c0450ca6 0x18d4054826b07de 0x1a442a86510262) (w 0x11602286531156 0x15f430a88090f41 0x16cc0f0887480d3 0x13a4620851f0a72)) (q (w 0x1142be8069030e 0x1e2c07b40698eb6 0x14e450e88750376 0x22640c38c410a3e) (w 0x229c3ad80450e2e 0x1d6c1c6413180d2 0x2e720a8c13105b6 0x7b430a88550ac6))) (q (q (w 0x121c09881511012 0xe444a8069114e 0x21d429c87fc80d3 0x1d9c6c4413183ce) (w 0x1a445880450262 0x4c44be88988263 0x1e7424f80691162 0xcd444b4045808a)) (q (w 0xc0453e804280d3 0x114072806910ea 0x4c6073817c808b 0x54637e86ff0821) (w 0x13bc453851b10a9 0x5ce01c889509c2 0x40bec4ef1605 0x6ee2b186ba8353)))) (q (q (q (w 0x5f20e7c10d18bd 0x22620bec10d07ba 0x333a102c75d1aaa 0x1b9c0a084c11ace) (w 0x81400386df0dca 0x662102c10d07ae 0x2a7c57b86590046 0xe842f085dd07d2)) (q (w 0x90430287cf0982 0x16f46a383cd0486 0x226c40c817d040a 0x229c1ee8039112a) (w 0x22ac31288af00a6 0x22c2011c10d039e 0x225408680230352 0x14c45383dd0072))) (q (q (w 0x1d8400088b08047 0xe444a87e702d6 0x594547872c82fb 0x22c436484ef0ec2) (w 0x2254011817d0412 0x14c45383dd0072 0x1fe410786128047 0x37c020829d01c2)) (q (w 0x13ec2c086ef0a3a 0xf0c01c802307ba 0x1d3206fc713092a 0x1c241a188990ebe) (w 0xb8c01c889515fa 0x229c3898579112e 0x8c42a8a2109c2 0x35a2070c039112a)))))) (q (q (q (q (q (w 0x5cc3af88990eaa 0x288406f80e104ae 0x123c02c85d881bf 0x64c2678145153e) (w 0xf3467c82410486 0x1bbc31188a7023e 0x225444d881904ae 0x47c67e40e18072)) (q (w 0x334c06c88a70ac6 0x13c2e580410ff2 0x2254011885507ba 0x1fe206cc4950072) (w 0x36437580db05de 0x37c07284b701c2 0xe8401188550e26 0x225206cc4950786))) (q (q (w 0xf6a06dc03915fa 0x2a7c1f481ff00b2 0x137c0b383cb187a 0xa4415285630a3a) (w 0x36cc39c873b0232 0x229c383889b061e 0xe444a835301b6 0x1d6177807481bf)) (q (w 0xb8437180df112d 0x13c00a812681bf 0x158c45384df0082 0x27e433780db0232) (w 0x1bec1ee82e306a6 0xe444a802310aa 0x125406c88b1112e 0x1bac2f3872a81c3)))) (q (q (q (w 0x37c07088af05ae 0x12541d0802310aa 0x391a06fc0d91162 0x226206fc0df0dae) (w 0x36cc197823d1baa 0x225c4578039112a 0x37c406c80df1162 0x13c00a85ee81b3)) (q (w 0x37e33985f0802b 0x225c457833510e9 0x208406f8bb081c3 0x13043728497092a) (w 0x5ac06c80e10226 0x4044d487f881bf 0x229c24984c1022a 0x37c458835301b6))) (q (q (w 0x215406c889705c6 0x36601c88950046 0x27e4458860b1131 0xe444a811f0e12) (w 0x37e301878e81b7 0x6840fb83e50142 0x2bdc0c7818d179a 0x44c26083a113a2)) (q (w 0x206444c832d10ea 0x19bc1a886251136 0x13846d98c15054a 0x229c24983dd1036) (w 0xe444a88ab01b6 0x37a070c02310aa 0x2f341f583e500b6 0x16e152862515ee))))) (q (q (q (q (w 0x40434489030ff1 0xe942608907022a 0x38402d83a10752 0x19bc40d811b09c2) (w 0x1c1c6d989f9182a 0x229c2498ad51162 0x2064171835101b6 0x22ac24f83dd1136)) (q (w 0x2254011885501b2 0x228c17f405b8072 0x225a06fc4c1121e 0x1641f4405b80b6) (w 0xf4c17289ad098e 0x1a343e68dc9061a 0x159c39c8411054a 0x18940008bc306ae))) (q (q (w 0x3862868dc080b3 0x51612f80451149 0xbbc17883bd0ff1 0xbc453c41679612) (w 0xc040b5c8a50086 0x12fa0b9c8a50226 0x59c17f4107820e 0x8c44f84f102d6)) (q (w 0x229463e81868047 0x59e196887506ee 0x44c2ad849f0045 0x68400681748047) (w 0x10b40c7818d078e 0x130402d89d10846 0x156c58c8493113e 0x36c453405b8226)))) (q (q (q (w 0x8c42a855b00b6 0x227c11883d08047 0x44c0118be701b2 0xcb443a81670ab6) (w 0x16e037815a8047 0x8e011832f115d 0x4740cb856f033d 0x8e011889681b3)) (q (w 0x36e0e385410fcd 0x198208ec64118ad 0x138425e415b89da 0x10b454741678926) (w 0x153438e824682d7 0x28543ee41758ec6 0x61e0b9887482fb 0x64e1de8115097d))) (q (q (w 0x1fe20cbc6e900ea 0x1f620ccca2913b2 0x21d20cbc19713b2 0x1d2034c0e100d2) (w 0x10c18082f90212 0x36c24640759436 0x36e01188990ec6 0x1c9c2a0870d1761)) (q (w 0x22643b183b50e5a 0x46c52d40e18046 0xbe4170830f061a 0x2b0c2ee82150056) (w 0x187c2de81db0686 0x8c44c889b1032 0xe32015c039112a 0x71450a847b0dea))))))) (q (q (q (q (q (q (w 0x22ac07086510056 0x8c44c876301b6 0x46e37187288057 0x39443a82ff0aaa) (w 0x302c10a8d9d094a 0x384328802b113e 0x20643b180db1156 0x229401188991136)) (q (w 0x36e3878a8e8057 0xe520cfc72d0e52 0x15242ae8bb10e1a 0x3dc507419f833e) (w 0xd6406c40f78baa 0x11445740d9837a 0x1140cb88a48353 0x8c44c8763115e))) (q (q (w 0x124c0c98198832f 0x6f60cb819e8333 0x24420e3ce3b1155 0xbe417d80430936) (w 0xe419282370612 0x143c59b41cf80ea 0x70c2af86dd0286 0xac3948db505f2)) (q (w 0x854452887501da 0x73c2de861f0bbe 0x6f403a8855038e 0x194406d8199032e) (w 0x3840e1878081b7 0xebc076872d0a3e 0x36c396851f095e 0x6f443a81c701da)))) (q (q (q (w 0x21540cc88a5032e 0x339c39440db80ea 0x3b406d84850dc2 0x6f443a807510aa) (w 0x6a40cc88a5032e 0x21d206dc199114a 0x8c44c8335028a 0xebc2e3843681c3)) (q (w 0x28444b8a0f05c6 0x163c0e383430cae 0x226444d87590e16 0xe444a84e70046) (w 0x21d40768045115e 0x138c45284eb10aa 0xd5c2e3414581b6 0x158c055858307b2))) (q (q (w 0x46401284850da6 0x2f5450785970b36 0x22c406c81430292 0x14bc07681c3028a) (w 0x139c1ee889b10ea 0x13ac42a84e3114a 0x9601c889501b6 0x22640228763115d)) (q (w 0x22bc012819f0046 0x36c27188a5008a 0x67c6538874804b 0xac00088b10eb2) (w 0x28a403a81d110aa 0x226401c889501ca 0x36e01288a70046 0xc0417d82f10085))))) (q (q (q (q (w 0x67c5bd88748087 0xac00088b10eb2 0x226401c8895114a 0x36c02141458046) (w 0x225a0cbc1a901b7 0x38606d88af01c2 0x1a442a8ca7030d 0x65c45280db115e)) (q (w 0x229c01c889501c2 0x14341804025804a 0x229401280e500d3 0x7440344025832e) (w 0x3dc1d940699452 0x21540a280ed0056 0x229402288af00ea 0x225444d881900d2))) (q (q (w 0x9643a80250072 0x22bc012804502e5 0x22643b1819e8057 0x8e01580250046) (w 0x21a2012c707024d 0x1302015c8730002 0x1b84386870f103e 0x1160ea83468073)) (q (w 0x3c2034c4e11035 0x195431283a71596 0xa9c72f40758cba 0x38629084a881b7) (w 0x16f4312828d0bc1 0x3de6a485c281e3 0x516267819b0d75 0x11c3d6848f011a)))) (q (q (q (w 0x181415280490456 0x123c08e408d879a 0xa241438ac282e7 0x14f44718d42830f) (w 0x20043f784d30d22 0x65e22a84570896 0x26141858c79082d 0x1344247876d008e)) (q (w 0x26b2023c3cd0d76 0xdec3f6830502e6 0x9146a481cd0a7a 0x5ce15287a9082e) (w 0x352408e82e70119 0x1f6c3b6853d091e 0x61c023856d02e6 0x195456182170752))) (q (q (w 0x2ca46a382a5032e 0xe9c1d283cd0c0a 0x16f402480f10722 0x2ca023c3390c4a) (w 0x472046c46b014e 0x8ac63b8a7101a6 0x10bc6a940a787be 0x34e2cb837b033a)) (q (w 0x1eac2ba80a70b25 0x6fc26983f10ff6 0x14f46a480d306f2 0xe4402487db0eda) (w 0x73420b40a78d12 0xf7c11540d3837e 0x5ce0ce83490b32 0x5cc20b85750119)))))) (q (q (q (q (q (w 0x1ea43f980d306f6 0x2b0c10b828b014e 0x16f402486550d12 0xe9419c81870752) (w 0x3c41d380470c4a 0xdec29e80f6811b 0x200406987ef0d22 0x61c046845508ae)) (q (w 0xce41d385bd0092 0x18940788391074a 0x29e2808598811b 0x1a4207bcd4908d6) (w 0x2f220cbc80308ce 0x140c1ef86d50402 0x5cc2cb85990a0a 0x66631285bd0ad2))) (q (q (w 0x1b545e482010455 0x165c2cc850307be 0x1e3439a87330696 0x1240cb87ab0332) (w 0x189407b84190b7a 0x3dc0c3837a81ef 0x1c146e640f781e2 0x6fc0e6878d0ace)) (q (w 0x124046841901ee 0x164a046c6250b7a 0x91207bc5090a0a 0x164a0cbc20118ee) (w 0x354a0ccc5070a06 0x166c2c981bf09a6 0x115437e87030a7a 0x2b0a07bc7db01ee)))) (q (q (q (w 0x67632a8645050a 0x65c36a819908aa 0xf7c07b86070752 0xe94023808d0c0a) (w 0x1240788391074e 0x6720cbc6250b7a 0x29c2cd41998b7a 0x6fc0e683f0814f)) (q (w 0x1ebc0cc844b014e 0x12407b81970f56 0x11c1d283a70722 0x16f4046860507be) (w 0x105a07bc62501e2 0xa2c1bd80b302e6 0x19545618217030e 0xce429e87ef08ae))) (q (q (w 0x1ea4069859b014e 0x18141ef83e101ee 0x16f43128049011a 0x3c41d283a70722) (w 0x214c2ad8a96811b 0x2bea053c87110ce 0xc4c18680d118ee 0x29c0288c5b0486)) (q (w 0xea41c880490672 0x36c1bd81cb010e 0x11c04682bf0b7a 0x189407883a1074e) (w 0x13844cb4047866e 0x11c40a2846e810f 0x17741f28af70cba 0x16f431280490c0a))))) (q (q (q (q (w 0xa9410b8047079a 0xf3431285bd0c0a 0xf343128a9f1a8e 0x202023ce331406) (w 0x124c034408d8f92 0xe1c3d9838c80d3 0xa6464e880c814f 0x1c2059ca2913b2)) (q (w 0xd9416440d18806 0x1102069c0a70f82 0x276c0a08d130312 0x45c1cd854d096a) (w 0x182c514870b0852 0xbc436e875901a6 0x18c43a640d385ee 0xbc32b8c8d04de))) (q (q (w 0xbdc069806119c6 0x52c30581830dba 0x1d64053870b055a 0x157c0478dc280c3) (w 0x7bc40781890dd6 0x1b6432b836501ba 0x11345148ae90f7e 0x60c38582ad13be)) (q (w 0x8bc3ac80a70c16 0x203a030c06105f2 0x22c32b83650312 0x29c38582ad1452) (w 0xe6c1ea408b8eb2 0xbec11786e705e2 0x22c12b80610602 0x36443f140619452)))) (q (q (q (w 0xaac3a5408b815e 0x29e16a8022811f 0x2be0738535072d 0x34e1e68c690581) (w 0x36e1db82530b21 0x300a06ec6b30045 0x72009c0130c2e 0x1d6c2d840e783b2)) (q (w 0x155444240f188f6 0x154435840f7984a 0xcb449e40f781ee 0x8b40114141865e) (w 0x21a403c8952828b 0x5ce151839e8297 0x21b20c3c9bb0045 0x641cd419780f2))) (q (q (w 0x8a0ccc01b0022 0x204c347419d844a 0x67e0548a1b0ab2 0x2a820d4c50f0039) (w 0x11ec07341bd8aae 0x6fe33a802281cf 0x30820b7c16f0045 0x44c02a41c78ec2)) (q (w 0x216419688530ab6 0x28c443889050046 0x2cf41d64055950a 0x7142b241cd8756) (w 0x7465a88022839f 0x10720ffc5511c31 0x15040ff4201879a 0x103c273804c83ff))))))))) (q (q (q (q (q (q (q (q (w 0x2ebc3b08726840b 0x35140ff86670aa2 0x71437a41ff8ec2 0x22cc0ed420788f6) (w 0x8261f38a8683b7 0x17660389d900b9 0x83e3b1840104f5 0x216a112c3a1141d)) (q (w 0x135a115c2090246 0x1044348215169e 0x842b1856b07f6 0x2ec39d886109fa) (w 0xd0c34d8707041e 0x1b343e4838510e6 0x1be442c88530a5e 0x17443381ff05b6))) (q (q (w 0x21b4104885b0ec6 0x15442d405d8456 0x1ce411e817e8413 0xacc6b8417f9b66) (w 0x1c34341876305aa 0x1d8c4c8422b975e 0xcc4429422d975e 0x8ac0118859045a)) (q (w 0x276469f8d5a8457 0xfcc636422d9452 0x4643438d5d09be 0x1cbc01589f90e72) (w 0x17442b83530e0e 0x143c5d981ff09fa 0x1d8c6a28db50abe 0x17442b802b0456)))) (q (q (q (w 0x157a11fc1ff0e5e 0x35146da823f0932 0xac11587631cae 0x7fc397805d10ae) (w 0x1763af81da8057 0x21cc3a486a300c1 0x151428788590056 0xae11587270e52)) (q (w 0x8ac6da8d831c31 0x1d8c01540618ec6 0xee4408402b80c2 0x76e427802280c3) (w 0x3c62a0857901e1 0x7b411fc7e90045 0x92e1cc84be8487 0x7140658ab10d41))) (q (q (w 0x8dc095832500de 0x986149802284bf 0x1744124827d0425 0x17fc0948c8a8427) (w 0x14b45ba8a8a8253 0x9246eb8a8a8493 0x5866df81608493 0x8a131c2d30045)) (q (w 0xb4401142298452 0x8d611a802284d7 0x8a111c2230045 0x19e4011427d8cfe) (w 0xa1e33d8022850b 0x8a144c6690045 0xa54011428b8536 0xa463418022851b))))) (q (q (q (q (w 0x8a149c6810045 0xa5c011407d80fa 0x1ee03d8022852b 0x8a14bc2810d09) (w 0xa0404142998cda 0xa6e16280228107 0x8a13bc2770045 0x1dc011427984f2)) (q (w 0xa7650b802280ef 0x8a153ca5d0045 0x29b401142ab949a 0xb165338022857f) (w 0x8a164c2811411 0x1abc01142d19ae2 0xb56632802285a7 0x8a088c1110045))) (q (q (w 0xb3c01142e79326 0xbd65c98022859f 0x8a17bcdcb0045 0xf9c01143058ede) (w 0xc2e61780228613 0x8a18ac4070045 0x1a2c01143178ed2 0xc6e14088d28633)) (q (w 0x8a140c2811339 0x211c01140f581ea 0xcae4df80228647 0x8a1a3cd250045) (w 0x934011434990ca 0x8e611c8022849b 0x8a0c0c1810045 0xacc01142c7858e)))) (q (q (q (w 0xcd404d887a8047 0x65e0cb88f88137 0x34a159c2350789 0x43469f40d38b7a) (w 0xd36314885e8697 0xbfa1aac0190022 0x1304159c2c50566 0x3bc572435791d6)) (q (w 0x65c4ab40ef875e 0x51413e85f0832f 0x9f65ca85f0828b 0xd6624580e90955) (w 0x2eea1afc61f0499 0x154452b43618a82 0x6c1aa436d8cfa 0x336066878886ab))) (q (q (w 0x26dc30d803f1a31 0x1e4494403f8122 0x1e44ad436f90c2 0x6f41aa437990e2) (w 0x2df20dec72f17ea 0x11dc28a437f8bea 0xe560cd85748703 0xe5e17881010609)) (q (w 0x45411c86e70609 0x16d42bb84f8860b 0x6740ed43a98b72 0x1c9c37182e6833b) (w 0x53c2e641db850a 0x198c20d87fe829f 0x1c340f980f685cf 0x1c9c5b581a50e1e)))))) (q (q (q (q (q (w 0x1d8c38b838d070a 0xede4ef80a505b6 0x11041c282b50311 0x8544408a250c72) (w 0xedc3288ac31602 0xede44682db0ec6 0x1ca4396867712bd 0x22021dbc763076e)) (q (w 0x147c34d83fb041e 0x1ca41568385042a 0xb6c3b1888d147a 0x19dc4af820f876e) (w 0x1c341bf895e855b 0x83c4ef872d070a 0x48c3b182db055a 0x2d406884da841f))) (q (q (w 0x99413380d704aa 0xa2c17b8191101a 0x121432886ef051a 0x29ec2558c411112) (w 0x8a40218a2501ca 0xc0c09f852d014e 0x83c448889300ba 0x3461998878816b)) (q (w 0x2241078891016a 0x226449820f1122 0x22442988bd1125 0x286c718880c8113) (w 0xebc0a740b59352 0x8fc296824905d6 0xa3443c82770f82 0x3e440681f90446)))) (q (q (q (w 0x19641a380a70086 0x187c2de865b0ca6 0x205409f80b5111a 0x22437d837710fa) (w 0x2d6328820f1122 0xd408b82f105f1 0x8a4053849f0516 0x83c448865b0086)) (q (w 0x2d620a7c0b50ca2 0x1dc201dc03b007a 0x127c01d811705e2 0x8ec178880c8077) (w 0x26a401d830105f6 0x194405a814f111a 0xba41938e1c8077 0xebc25085270daa))) (q (q (w 0x2c042ee871f075a 0x223430f85bd05d6 0x1bec40a83331866 0xec10788910112) (w 0x344448403d90f2 0xb9436a40b5841e 0x1cc3db84a10012 0x187c2de8ac30bba)) (q (w 0x19bc34480128013 0x39443c8351182a 0x2d4004888d18be 0x2b45c787fd0a6a) (w 0x2054429803d10ee 0x224404486fb10fa 0x90a004c03b041e 0x224404486fb171e))))) (q (q (q (q (w 0x2d4004803b041e 0xcfc3de844a8013 0xee13587948027 0x8a46c783471875) (w 0x1e442982c9007b 0x24044c87b00e7 0x36d42878c0e8013 0x1d543108ad50e4e)) (q (w 0x4a205ac0090e16 0x2104004849f05da 0x346039887b0ec6 0x1c40d281f3040d) (w 0x9b41c683850176 0x29410582db0062 0x21dc6d9823d0ec6 0x21e405a889301a2))) (q (q (w 0xc6004807310f6 0x8dc44980ad1111 0x11dc163407384ae 0x13743898884814b) (w 0xfec55f40b590de 0x85401888910a5a 0x9ec44082670ef6 0xb6c004820b04a6)) (q (w 0xeb457b8bfc81a3 0x1b544468489074e 0x30541a885bb009e 0x82c43e812705c6) (w 0x2b400480730df6 0x54a039c0311122 0x1a1c17987390686 0x1cc44040ad8df6)))) (q (q (q (w 0x2b4362847b10f2 0x224416d80090416 0x1d9c06888770062 0xa9431e806a80e7) (w 0x21e46d98c150cde 0x21f440a8073171e 0xc444886fb0012 0xf2035c0d110ee)) (q (w 0x19440cf888d0cb6 0x224437d820b171e 0x1ac42980090062 0xb6c035885302c6) (w 0x195c5c78480807b 0x194443c80b50e02 0x1d741ff84430d8a 0xb6c01e8893012a))) (q (q (w 0x2410580311122 0x4ac35040098112 0xc60e2806f0196 0x221a01ec49301d5) (w 0x34fa004c0090166 0x43408081150c52 0x1ce3aa869680d7 0x1aa044c6510519)) (q (w 0x18e45db40ad93ca 0x25946f988e48167 0x79c00440b590e2 0x3ae2a7800881a3) (w 0xc627582370061 0x202093c61b013d 0x2b9c0044129888e 0x1292095c0e5020a))))))) (q (q (q (q (q (q (w 0x53e297807580ea 0x101420680611929 0xeec0ad819c80c3 0x1662358058833b) (w 0x572089c1130011 0x1b7437382510416 0x1d846c1419f85e6 0x15446fb41f98e16)) (q (w 0x52c47a420f8a82 0x9561d380468447 0xd82136c36f11d9 0x1c2c3b081c706da) (w 0x15445dd41c783f2 0xab656a82778a82 0xcdc14242e583f2 0x7843a286c30012))) (q (q (w 0x7fc2da83070d32 0x1c2c3b082e500f2 0x15446ef80f683c3 0x1c5c17281e10a82) (w 0x25ac01641e183f2 0x786385876103c2 0xd5408580450591 0x1d840fc8677050a)) (q (w 0x1cb2164c1e10126 0x1d8416481bd010a 0x2142da41bd83f2 0x1d840de84ef03d6) (w 0x8420dec1e103f2 0x1bc40698e171282 0x64311839f134a 0x1544107801b0022)))) (q (q (q (w 0x7ac4bf85b50216 0x1e40ff84f309d2 0x18840fc81bd093e 0x6f60f0870b0ec2) (w 0x24c026803f09f1 0x1044d7883a8593 0x307416484e70932 0x9dc04889a514ae)) (q (w 0x1d8431081c703f2 0x23ca048c49f0e16 0x1a64022809112d6 0x6f413b85b503d6) (w 0x1d840fc81e10126 0x2ec15040918e16 0x6842db809f11da 0x2eec32886a31076))) (q (q (w 0x2c8452b85bd0c3e 0x9dc47c88f50b6a 0x188402681f9038e 0x1a1c36d870b0ec2) (w 0x169c56a41bd8d3a 0x1d4404181da838f 0x1544008835505ba 0x71c2da810b0aaa)) (q (w 0x1d343a781bd03f2 0x1c2c04881d70ec2 0x2742de8e168107 0xd54279897f0b6e) (w 0x16d40858551041e 0x1c2c3b0862103f2 0x2c8428e83548217 0x42c2d381d90342))))) (q (q (q (q (w 0x1a740de8083013e 0x1d3c0ab86db0d0e 0x1d8404881d70e9a 0x385a041c1f90e16) (w 0x169456a409184aa 0x167439640838106 0x1a085c7610106 0x13bc4d187e50122)) (q (w 0xd541cf839b09e6 0x6c00880191bee 0x42c33b8285183a 0x15f42bc859d1842) (w 0x7e438587610106 0xe7c1cd80068107 0x15e400d80110032 0x7e438587610c42))) (q (q (w 0x150456a40078cee 0x19dc33881f91c2e 0xd541cd80f28217 0x55e00d80110032) (w 0x7fa078c1f901e2 0xb403c8b0112fe 0x1c2c3b0857902ca 0x40c580882882cb)) (q (w 0x6c00880191346 0x20c0fc80f102ca 0x42c33b86710ca2 0x1e0fc82ad000e) (w 0x3c600385411541 0x385a081c0071541 0x188c06986ad0bd6 0x39c0ec89a3003a)))) (q (q (q (w 0x1d2426a869d041e 0xe745dd83550106 0x641cd839f0732 0x1cc45c80110036) (w 0x18840fc80f1000e 0x34e081870b0ec2 0x641cf809d0121 0x22e40ed801b0022)) (q (w 0x55c4d140918ec2 0x34c377820f0122 0x2eec3b086210206 0x3c4385800700e6) (w 0x1d0c2e9409183f2 0x167c003857f0ec2 0x23c36140d38122 0x121c0dd408f8d3a))) (q (q (w 0x1cc45c857d1bee 0x34c0478ca91346 0x167c3b0870b000e 0xe641cd80910afe) (w 0xd5400c801b0022 0x7e407880831776 0x1c5508007018a 0x1c2a88102800f)) (q (w 0x1d846c4400780ba 0x96c08b405d83da 0xc0454086e303ce 0x2aac10a82db05f2) (w 0x6402e8bbf0ca2 0x14da039c6770022 0x81c40481ef00e2 0x20e10582db1502)))))) (q (q (q (q (q (w 0x19dc008805d00e6 0x385c0768ae080bb 0x147c07b854d010a 0x268c38b872d0246) (w 0x7fc3b082db0f2a 0x1d8416d805d026a 0x177a02ec05d076a 0x1e52039c5bf0caa)) (q (w 0x1724108408585b6 0x25b2047c6670846 0x17602e80918ec2 0x24bc23b808f1345) (w 0x187c4a080850d8e 0x17430e87610c46 0x18944d1408f85b6 0xe4c23b8e17018b))) (q (q (w 0x18743b080850d8e 0x23c42682db00ba 0x1fc4079808281a7 0x4400c839b0c4a) (w 0x34c33b8bbf0036 0x20e02e808f109a 0x1cb433b80c5177d 0x17430e884d02ea)) (q (w 0x23e3b080830a9a 0x187c4a08085125d 0x15343f3808f0c46 0x17602e87610106) (w 0x244157877510b9 0x1c040805d0ec2 0x17610c827e800f 0x1d8400385411955)))) (q (q (q (w 0x9cc13a85cc800f 0x2162bb883c8107 0x2b02047c37911f9 0x1c1c0bf40918a96) (w 0x982062c6db0dca 0x34e14e80a715a6 0x6aa078c5470011 0x152400440f78a9e)) (q (w 0x42e23f8e228207 0xe1417982b502f5 0x63c0044135859a 0x59637182fe82af) (w 0x5d625e8c9b0565 0x58a0bfc0a704c1 0x3e470d416385b6 0x6ae278825e831f))) (q (q (w 0x2d820ddc57d0101 0x4642cc814708ca 0x184419283730ac6 0x6f62718493038a) (w 0x66416186e50121 0x11ec3198bd31566 0x2460ad84ed0776 0x220e3c75b0101)) (q (w 0x75e46d832d1106 0x349a0f0c7550101 0x30418f41e788ee 0xd52060c2ed0f36) (w 0x2020fcc2930532 0x7e411c42078af2 0x7e603c81d7027e 0x23f2022c0450011))))) (q (q (q (q (w 0x75c479420f800e 0x9564be81d68423 0x197a12dc11512dd 0x1504428425f8c66) (w 0x9d61e2876484e7 0x3d213bc2dd136d 0x1a641a440f584d6 0xa4e105853684ff)) (q (w 0x16a14cc6351259 0xb74059405b8462 0x5fe114817e8167 0x1ce2150c49718b9) (w 0x122407042ad8df6 0x39e27980e681c3 0x2c5a157c3910761 0x14406d42b38f9e))) (q (q (w 0x73629a81cc81b7 0x1eda011c4230045 0xb7401f42c38b7a 0xe0018004807f) (w 0x202002c4e31369 0x1bbc04042c98de2 0xb763888080859b 0x202172c7130101)) (q (w 0x1d74040425784ae 0x25604a808085d3 0x20217bc6950101 0xd8c04043078d3a) (w 0xc9e2c08080863f 0x20219fc36b0101 0xd94040434786d2 0xd861b380808693)))) (q (q (q (w 0x2021b1c75f0101 0x1d3c04043658afe 0xda63a5808086cf 0x2021b5c74d0101) (w 0x1d4c040436d8e92 0x12e397804a8103 0xdd21b7c72f0b11 0x1cbc2c643738e5e)) (q (w 0x5c60b8800886eb 0x221bfc55d0011 0x414004407d80fa 0x3f607e8008820b) (w 0x221c9c55b0011 0x78c00441df83be 0x60e0c1800883c7 0x22087c10f0011))) (q (q (w 0x614004407b80f6 0x1de03b8008830b 0x220e9c1d30011 0x154c00443ad8a86) (w 0x7960f280088763 0x220eac1d50011 0x5dc03f4009831a 0x45e0bb811680ff)) (q (w 0x7ca0c6c17703e1 0x25435e417782ee 0x2c6c40f41f1838e 0x16c40d382070de6) (w 0x7ce23d82470c72 0x2521dac307013d 0x266a100c6870402 0xa2416343b78de6)))))))) (q (q (q (q (q (q (w 0xee63798d06858f 0x186a1e7c20b012d 0xf46379863903ce 0xf4403681e70409) (w 0x18e423d809f0de6 0x81657e88f483cf 0x16cc49f81d5013d 0x6ec16088f487a3)) (q (w 0x36f447a43d38ac6 0x2eea192c3cb064a 0x3f441a43cb8206 0x1f414543d5821e) (w 0xf2e1bf83ca80fb 0x136c1ecc1b106dd 0x6c465e836e87b7 0x124c01e86111222))) (q (q (w 0xf86326828a86df 0x160a1f2c0f11441 0x1a7a1f3c5630232 0x138416681bb000a) (w 0x33c39d40058926 0x1cb2067c7070652 0x2e4241432986fe 0xdfe1058ada8173)) (q (w 0xe140cf81a506e5 0x1d8c603838d05f6 0x77c1c643e985b6 0x84149837283bf) (w 0xfa41c28b1d034a 0x863b182db071a 0x77a1f4c1030e59 0x18645eb43eb85b6)))) (q (q (q (w 0x138c1f7cdf70002 0x1b7c37084bb0332 0x1cb4394881f0cee 0xfc665b80071b2e) (w 0xfce3b1869b0181 0x205c01e81ab1091 0xfcc6d8800105b6 0x64008801b0216)) (q (w 0x1c36b870d0e46 0xfc42ab8cb7038a 0x1842085c7630042 0x36c201ec03d07b2) (w 0xf46fb80010c56 0x4400d83c502e6 0x42c39386670032 0x1d8c65b83f10aae))) (q (q (w 0x1a01ec021000e 0x69c1c4410b87de 0x27c42484df0366 0x186430d82db0062) (w 0x42c11b81cf05e6 0x5cc1cd8399083e 0x843b1839d0856 0x42e33b837e8063)) (q (w 0x42c00841ab88e6 0x42e0e2876312c6 0x42c239896d0021 0xc601087630062) (w 0x1d8c4b681ab0035 0x6ac00c410b8042 0xc4010876312da 0xf2409340318216))))) (q (q (q (q (w 0x160c424800d0266 0x18413d891709ee 0x5ec17986a90d4e 0x8471d81c5000e) (w 0x14443938421007a 0x1d8c38787290a1e 0x68c04f400d8062 0x182085c2db007e)) (q (w 0xe2427b81b702aa 0x147c71d8007139a 0x49e16d87630e52 0x1c3c09381a50719) (w 0x27a093c2db0ec6 0x42c26f8127007e 0x8471d81c504a2 0x1ca42878511007a))) (q (q (w 0x3401887630e1e 0xfe1518b78801b 0x11fc35b8a4b013d 0x13dc3e08d888217) (w 0x1c9c09a810b00c2 0x714003800d046e 0xf401087631c76 0x27a006c0310e1e)) (q (w 0xf6179835d165a 0x1b141fa82930215 0xe140d281c5007a 0x843b182db071a) (w 0x1c3c3b18727001a 0x138c1b7400d8062 0xc60d8812c8043 0xf633b84790d85)))) (q (q (q (w 0x66400c8173079d 0x27c01e884d0022 0xda41b0862f0692 0x3404a825713a6) (w 0x143c394403d8ec6 0x95c4e9836d007a 0xf63b1800d012a 0xb74030c199012d)) (q (w 0x42e12b86df05ca 0x2382093c11305fd 0x1ff4612412d8666 0x239441589648267) (w 0x4d63fe88711196 0xdb20aac04f0c55 0xb7470b41738592 0x964362417b85ca))) (q (q (w 0xd545dd41a384ba 0x6c618383668357 0xc7c1c581530b42 0x120403841538ece) (w 0x5ca0e2c6c504de 0x95c0304173838e 0x1860e3810b0252 0xda42cf81b30f09)) (q (w 0x73e105825706da 0x18e423d876713e1 0xd841a4809e84b3 0x1f3c7158cd884f7) (w 0x3441c64293821a 0x8c414b822885e7 0xd7644789f486ab 0xd86277810d0dd9)))))) (q (q (q (q (q (w 0xd721b7c809047d 0x24346c7806306c2 0x6a45b2406384de 0xc04086810502b2) (w 0x11340038355054e 0x1a9c32386a50d46 0x1ff447e415983b2 0x99e1aa82668353)) (q (w 0x11340038159056e 0x56635486470d46 0x23f43fe80c70129 0xcec1bc40c78d0e) (w 0x14fc1d68197018e 0x8f415b836f0356 0x147c003815904ce 0x191c351844d0ca2))) (q (q (w 0x233a063c1bf0d52 0x2c044994159866a 0x1c1aa806284cf 0xa5c35486470d46) (w 0x11343238007018e 0x223c11886d0854f 0x1a8c29f80110032 0x1c22680c7052e)) (q (w 0x2d94179435d8c8e 0x89c46e43618356 0x375208bc1170852 0x54c18380950312) (w 0x113406382970d52 0x37520a9c647000e 0xde60258227856e 0x55462882370269)))) (q (q (q (w 0x147c0a98379009e 0x144c06382970ca2 0xa9c1ae83610a22 0x113435286470d52) (w 0x54a00bc017000e 0xeb400b8117001e 0xd7435286a906c2 0x11340638297054e)) (q (w 0x201a007c647000e 0x8ec02580150066 0xd841d68017022e 0xa9c1ae86a50d52) (w 0x1c22680c7052e 0xa5c113800f0c8e 0x191c003844d018e 0x82403c81a8801f))) (q (q (w 0xeb419e80c6802f 0x113432386a906c2 0x1c15386a506ba 0xa9c1ae800f011e) (w 0xe74125400f800e 0x434008801b0032 0x182063c53f09de 0x147c00381330416)) (q (w 0x641cf800f0ca2 0x113429f801b0022 0x184105860e80c3 0x387c7158056822f) (w 0x124c01f842b022a 0x57412c83d709c2 0x199400781170416 0xfe03086490c96))))) (q (q (q (q (w 0x240c21581151ac9 0xfe030803f0dba 0x96415985a50d89 0xbc4080820b05b6) (w 0xfe3b3800f007e 0x9bc00a80330389 0xb541aa829700c6 0x1b145b285a9085a)) (q (w 0x1c16d825905e6 0xfc3b3800f089a 0xce0078258802b 0x25cc49980ed1b39) (w 0x82c00a403f90e2 0x1ff41338972802b 0x54328851f000e 0x201c4f781c480af))) (q (q (w 0x1d9c16d86350462 0xbd202bc00f00ae 0xb429f80eb144e 0x1ff4003876700ae) (w 0x18a02bc6510a3e 0x58c02b40618c6a 0x18e0e381ce80af 0x21e0dd82cd010d)) (q (w 0x26b4122848f0241 0x1a4410c88030f56 0x16dc56181fb054a 0x21c4b28d47079a) (w 0x24cc0e780410b7a 0x1944003884b123a 0x192c323833d038e 0x1c22682970c76)))) (w 0x11781d6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69825498636343),(1,17780534069264881301672475809391337476),(2,968391027940376672),(3,2072672),(4,990876590350106652),(5,12953510041),(6,139101173964902),(7,131407546130528),(8,128657491853445),(9,262470491963644319402568286236),(10,1067474620674523232),(11,76169410870062912071499861),(12,128657491853459),(13,128657491853475),(14,9445732883617782431840),(16,5131982008323481636112199580434529),(17,9445795936761143492652),(18,74357498213433237096063031),(21,1139545958608207896),(22,17181605972),(24,9224362949183414722711),(25,1067474621212139616),(28,9335183025764078002324),(29,1153051260468592684),(30,16980123750),(31,623990695950931937216267198493),(32,13423403111),(33,1212460),(34,95668316930076),(35,31133566489232894897692717),(36,57181517660167),(37,1076488965479981159),(38,14362927207),(39,15369789542),(40,1499289),(41,120960709206169),(42,83571407069208),(43,8744752096420092174432),(44,11602029736067659326807039755094706603395811319814),(45,125907571703961),(46,269901457261869364899290955782),(47,1188989885118226436),(48,1031421082698195040),(49,9224444015070581407840),(50,9334782164709875376193),(52,64987622018051469314842679),(53,117108861214785),(56,900803498022609028),(57,481942341511651364),(58,250091696365773243590967009286),(59,79724055724060),(60,5704785945),(61,77524495597596),(62,8707786537482548772892),(63,918813498284212253),(64,9224480053219892379774),(65,1825605051164074658084740332044292),(66,77379370009135229238321248),(67,968391031161602144),(68,792727003912314924),(69,172883715272948066174305816511253284372486),(70,139101174423678),(71,1135023667216056444),(72,125908377215072),(74,16040050790),(75,9076870068534930620518),(77,58033937034232852793221164),(78,16980418786),(79,11678236816),(81,905311496300560480),(82,77380034168477575533035564),(83,12953460780),(84,129757943210147),(86,74356834072130578078146625),(87,20771236202649517957442891528949252100),(88,436899745752399889),(89,140753461911697),(90,9298122867041077018679),(92,941364485729394785),(95,8781713156152967176329),(96,1153056757490630839),(98,63778142467338109878493239),(99,8634071639125398855776),(101,118210990202982),(102,14757800630218742456341),(103,1416187164954275450548284808926752039459930116),(104,106113677393948),(105,8633945511393502494764),(106,382836206641291283),(108,572010482681241625),(109,1108011415837794406),(110,1153027619761160236),(111,586852495510515058780119908500),(112,53332421550148),(113,91817744228407),(115,9445732875369163464800),(117,121510329843740),(119,3837377677625611460613),(120,121510733455388),(121,110514207400032),(122,140752857989164),(123,995412624026632257),(125,311992929976338370547667189790),(126,10000424988),(127,860218),(129,139103053766684),(130,10268876828),(131,65289853518002668224421924),(133,9261337509270549151846),(135,10000310300),(136,6494037630451750895660),(137,14295408668),(139,4807495643524370771353716212367405),(141,140754468700339),(142,61030076661810),(145,16980418753),(146,9445732875368223940704),(147,117109935079452),(148,9445858986051112845408),(149,5645374778431448457289),(150,125352714993709),(152,141574247968184522471087592073047790632964),(155,116556621840429),(156,819742003801809042),(157,74356833937019841417511061),(158,65289890285392777876488328),(160,9298212976964091256891),(162,1139536614974324780),(165,963886878691082305),(166,118761551487129),(167,250093207523047761877435392006),(168,1783494180170465346),(171,990879888884989980),(172,105561505398813),(173,1031444725486919776),(175,119989208389033215431745559),(176,4612172464368527310933),(178,16845668500),(179,990910129816895584),(181,139104127639596),(183,129207985799212),(184,120406926319644),(185,9224444015624162623584),(186,990910679572709420),(187,5940563244048148340765),(189,1130528864486801508),(190,9445804952206466089004),(191,106114281734188),(192,1153051260939214892),(193,121506840616988),(194,121506035245084),(195,127558718603308),(196,819750800901554279),(197,1004350551364132889),(198,7084274890716094791709),(199,972895727280873608),(200,100067035111527),(201,972894631594893445),(203,1026937276159164516),(204,128657491853511),(206,8449568162991462678572),(207,12013920358),(209,1153052360450564261),(212,9298023774104306024512),(213,1053962173263904920),(214,14966546578),(216,1153043563149647998),(218,563001636575420442),(220,247715023881969684),(221,122609975935072),(222,64987622022541325113753625),(223,15906676780),(227,17248010336),(230,68726255427661),(231,77380476899351337762603104),(232,1153052360249057324),(233,106113677910044),(234,88521357131804),(235,14227767361),(236,95668317397088),(237,17181941804),(238,47833453600787),(239,1153027619291340828),(240,17249050750),(241,106113677795356),(242,88520417607708),(243,77378816525725681314488416),(245,88520954880096),(246,106113677860960),(247,106113677795424),(248,8707908152262124159072),(249,5192883708612338930402480419225696),(250,16577388646),(251,7084274890716094791777),(252,69219342083116677621710873),(255,139098422247448),(256,1076429586952806473),(258,64684615187371430018170905),(259,122610244370528),(260,105563317854232),(261,1908838),(263,105561438552128),(264,14228652116),(265,1058443780712333475),(270,14295916727),(272,3837377684776262672452),(273,963886881375977558),(274,887262458610425876),(276,1351724),(277,1139548707387277336),(278,14295433240),(281,1044961019846369413),(282,11074052140),(283,16577650790),(284,8707894651364685422636),(287,106113610285100),(289,106113140523052),(291,9445723874768790487136),(292,4612154448320481894468),(294,12281757740),(296,11745419366),(297,12282290278),(298,14228119617),(299,16576921702),(300,130855374168160),(301,14295687301),(303,125907840344228),(304,792727003912568876),(305,106114751537196),(309,1450028),(310,954873085051469896),(313,139102919336032),(314,990910679572824196),(315,140753327693969),(316,129204361715756),(317,106115691053182),(318,567044849533374728412867600469),(319,1062954526427062316),(320,16913006637),(321,4612122914322634711060),(322,16980484140),(323,15906480172),(324,15906725932),(325,1062946280089681964),(326,1062946280492531756),(327,633892403614634591978979000416),(328,139104127393836),(329,8412688192242479300761),(330,1062946280492335148),(331,9298226494919463764013),(332,1925349),(333,106114751782956),(334,106114013265964),(335,1807979099049630498822),(336,118761551626387),(337,15235047526),(340,3800421132487614685207),(341,127556301946924),(342,69827377872958),(343,32039855012065095822385156),(349,12953567328),(351,15369044012),(352,463922444504834121),(353,486445941273698309),(354,10939957292),(355,9445804951657180807212),(356,16577388670),(358,16577650814),(359,140750441922604),(360,139102986444844),(361,106114751643692),(362,140750441676844),(363,16980599013),(366,16846250110),(370,16846119038),(371,37480722275692616723480620),(372,17248559230),(373,549493036313698323),(377,1153027619290873884),(378,130306758639660),(379,16040943742),(386,1062975420436095020),(387,16040452222),(388,1499180),(389,13490135084),(394,125908377215020),(395,15369535532),(396,11946590252),(397,138551350525997),(399,106115691372670),(401,139104798384172),(402,497712046936257836510888779801),(403,122610245099646),(404,1153060608667131932),(405,1335340),(415,105015642677374),(416,1026904834391244828),(419,105015642808446),(420,106115691307134),(421,117108861214744),(422,729666712316706881),(423,16911966253),(424,32439284260889),(427,990909029164417068),(428,50583239368723),(429,1458197),(431,100612361199660),(433,141300197212256),(434,122606217838688),(435,1153052361390276734),(436,9445859000902036734078),(437,9445859000900962992254),(438,9445859000902036996222),(439,106114549809196),(440,572024229395660831),(441,860287596064129151),(442,1157563655585259617),(446,1031442525658071142),(448,9445777926760680521824),(455,89070240825411),(457,139103053717532),(458,12913288357382577635351),(459,125908376772652),(460,108312768168068),(463,124805442584708),(468,5192841618348624176098336503431264),(470,121510732496924),(472,121509792972828),(473,2028481146727829771642927361236998),(474,131402243899518),(475,633895425966095133300089233566),(476,1153052360450842782),(479,972894630923616409),(482,117112149655684),(483,1026932878649892996),(485,9335106465118758109212),(488,77379443800615671177150492),(489,552179290609664534924084453440),(490,864780198896730140),(491,14362935495),(493,4990024949650259334720143267717217),(496,8670762442197157642284),(498,986407079945338908),(499,7933045818124619472919),(500,1153060608667246620),(501,140750441619484),(502,31133492715769044853112836),(507,68726658211932),(508,1134996176539451420),(509,454914145604149284),(517,138549539258492),(520,1783483732595408962),(527,112710814679172),(530,3726467505962992566307),(531,1004424227301081185),(532,120407396073604),(533,129203489095812),(535,1841997538375368710),(536,1126035161941205139),(538,70124191539250145991589913),(544,127556302192804),(545,1153052362061488304),(549,1837526928123854914),(554,1769972933713297474),(555,1806001730732261442),(556,1751958535203815490),(559,172881056776391677436787119654297764478982),(561,14462819345579271913478),(570,35738087776294),(571,14027432032),(573,14027399264),(577,941364485729419361),(593,130306959990909),(601,8154420255612885737608),(624,119311441764448),(627,119311441666144),(628,119311441272928),(630,119311307448416),(631,119311307055200),(633,119310501748832),(637,977398780306587745),(638,977397680794959969),(645,454916894383251476),(658,572010485097168925),(671,121510733455456),(677,121510330736736),(696,1071974922304405606),(698,12913288357382577635358),(701,122610244640864),(718,122610379333728),(720,122610378874976),(725,141302076547168),(728,9445732885817342951520),(729,9445732885817342558304),(730,9445732885816805687392),(731,495452590436966473),(742,262470491963644302907209203716),(747,130855172620390),(765,32039854998554296940249104),(768,1067478471247413351),(774,1108016365787439206),(775,1108014716520284262),(790,100059853537308),(791,12953460894),(823,69825297080375),(848,70125667436400930001584260),(861,463922444504809545),(870,140750441865376),(889,1450142),(923,90166128189508),(928,490945691066671136),(947,17248559200),(949,972888033585070176),(950,14499438098204019703812),(952,1876146),(953,14794586003383372529668),(955,33551713334923474141462572),(956,311992325771710000214114377734),(967,3763523139640452431888),(968,38387896264766051968630826),(969,14161322130),(970,1153051260469248096),(972,1044935730676400291),(974,563009333559468052),(978,3252517),(979,1253509),(984,105014837387408),(988,110512596877470),(992,106114550341785),(993,89070240825351),(994,1458213),(995,9445732883614561083488),(999,14295916692),(1008,110513200857246),(1011,140754468774108),(1013,60452784982333112796184708),(1016,900808995714924616),(1019,117111747002517),(1022,69827377856604),(1027,15369371784),(1028,106114550341728),(1029,1026909785281298532),(1033,108312969625746),(1038,12214222855),(1039,1053962173867958469),(1041,59380608049219),(1044,954852191243370580),(1045,572004985391734809),(1046,9335119974268909715500),(1050,864780198695960640),(1052,819744202422255670),(1071,729666712316706840),(1073,9445633791779448987785),(1087,1134996176338190460),(1095,125909316288644),(1115,12214853699),(1116,1053962173800874068),(1121,14227767320),(1126,105561505398829),(1141,990909029164671124),(1143,1153027619761291408),(1144,1876151),(1147,563003834994483255),(1149,8449626715836416032900),(1153,12953346150),(1158,110512731095193),(1163,110513871962265),(1168,6567707480166834651204),(1183,9445732885817342435424),(1184,139104127500388),(1188,120960574849172),(1190,990910679573217413),(1204,10268680257),(1220,391858252256043033),(1228,900825486979563565),(1233,1053962173263970376),(1234,105565935550609),(1238,14647012050793696116740),(1240,9445732883618118344800),(1244,131406605836410),(1249,572010485164728352),(1250,14295531673),(1256,125357748953229),(1257,16980598910),(1260,1745043),(1266,1108003168359571608),(1274,70126147164364328548991108),(1276,69822948237334),(1281,56631627382820),(1287,436895897662758932),(1290,11878793260),(1293,1253523),(1296,990912329042010260),(1299,16911802397),(1300,163),(1304,83571272851480),(1310,1499300),(1311,140754468774052),(1324,999917878962077875),(1333,37480722275692617059024940),(1337,127555161317512),(1341,50583374045204),(1349,563003285440069652),(1353,68725584339012),(1362,499958389490360388),(1366,140754468831325),(1377,59380540940324),(1381,6174711875),(1383,12013568054),(1387,14295646361),(1391,108308070047764),(1392,454914145604149268),(1393,454911396825079828),(1394,3837377677627759034388),(1399,486445941273698372),(1400,50583374045252),(1406,391847256133091353),(1407,69219341839917901845012500),(1411,563003285440184340),(1414,81915763957768),(1415,990910129817329812),(1417,74357129229057803381031049),(1422,109961968525449),(1427,1135007169977524287),(1436,125909249663177),(1437,47834460635158),(1438,67626139820100),(1441,15772459172),(1442,3800421139085892444185),(1443,140750441676945),(1445,7896071205259382882324),(1450,9076793500193768792262),(1453,9076798002144061104275),(1458,9298154428528259072029),(1474,130307497607292),(1476,972864940955304072),(1477,968378385771675807),(1479,563017030879158357),(1494,128657491853370),(1498,1135005522187026556),(1500,954852191444303900),(1501,1053962173263904832),(1502,50583239335955),(1504,130307497607301),(1507,3837377677628094578708),(1510,2576128492272047016320048250077190),(1519,1677885447),(1520,436896998315237401),(1523,139103993372892),(1525,53332421550100),(1533,9335119975917640220700),(1535,141304223744064),(1536,5704802324),(1539,1499284),(1540,1004359347591520278),(1541,486444290798067748),(1546,69826370822199),(1550,1139541012483932224),(1551,1139548708125802560),(1553,105564190425152),(1554,1135035763589218428),(1564,138546787131421),(1568,563009333223923732),(1571,486447590608248900),(1577,130307497607226),(1585,3984965149814021595204),(1589,1212563),(1593,1022435876964696212),(1600,138552760500348),(1604,8191327264457341788313),(1607,138550679920694),(1611,1876116),(1613,990910679572963476),(1616,1745029),(1622,117108861214778),(1626,140754468831443),(1627,140754468692181),(1637,138552760500289),(1644,972894630655066265),(1647,563003286043729945),(1652,4612172464368527310916),(1656,391851654649405465),(1659,12013568058),(1663,900816142943199364),(1670,15368953901),(1671,864789545618538560),(1680,1026909785482362908),(1686,125357748199527),(1688,68916741670855885104251017),(1693,9445809455258419200176),(1696,12886155328),(1703,3726679198787327729689),(1708,9335106465120168443968),(1725,15235055764),(1728,1335444),(1731,1212549),(1735,11007107219),(1742,486444290798067732),(1746,4612235513113774563373),(1747,8449599694786998206597),(1753,69822948237350),(1754,140754468946125),(1768,90716957892709),(1769,1212453),(1770,15369511078),(1772,1135024214958579836),(1784,1053968221517553861),(1785,391847256401567769),(1792,7969961812175077490743),(1804,1053962173263577112),(1818,69825498669118),(1827,139105000005852),(1829,16911966237),(1831,84117001969692),(1832,117658818330710),(1833,9335119974269178806296),(1834,116559306702932),(1840,3579051173862111911956)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480438 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c08b833d12e5 0xcd45d6411781d6 0x113408b828905ea 0xdb208bc0eb0a7e) (w 0x318a090c1bb059a 0x25cc4ad8625074e 0x318c01641339266 0xb209ac6510a3e)) (q (w 0x45c0e38135074e 0xb9416e89a2826b 0x22ec47b88d482a7 0x143c09481730b7a) (w 0x121c32881331346 0x48449589290a3e 0x71c2268153001e 0x5560038117026a))) (q (q (w 0x71c1b686dd05fd 0x654199816882bb 0x17343b981b50f3e 0x5742b184cd0192) (w 0x20bc4808215042e 0x71c090892b090e 0x3261d5802901ca 0x32456180151331)) (q (w 0x2bc453d86510266 0x484495851f1252 0x4d40e38153001e 0x10b45b282890c76) (w 0x1c08b844d02aa 0x25408581ce802b 0x113400a861d1a5a 0x54438f4015838e)))) (q (q (q (w 0xaa41868241135a 0xd9c0b98343118e 0xf342b184cf03ba 0xa41d180630582) (w 0x258453d848715e2 0x71c328851f0242 0x194409989151086 0x255c49780070a3e)) (q (w 0x113400a817b022e 0x14fc09b4015801e 0x3aa031c015037e 0x6fc03188b9067a) (w 0x18e22680150cca 0x18c5c2853f12b5 0x3ea031c015000e 0x16dc0cd82a9023a))) (q (q (w 0x1aec1d183ed1676 0x2bc41e6802901d2 0x232c4b28a7b090e 0xcf4425891d1266) (w 0xeb409481730242 0x1c27f850f0a26 0x540df81c70a3e 0x314a014c063001e)) (q (w 0x1c61281bf0666 0x54332844d0052 0x6ac18f8138802b 0x137c2748367035e) (w 0x6640dd82cd09aa 0x9ec0d540298032 0x167427980bd06ce 0x1b141cc84050812))))) (q (q (q (q (w 0x2f040cc801b0032 0x71c22686650c66 0x6aa031c01508f6 0x1b1420280a709e6) (w 0x441cc819908f6 0xa5c31c801b0032 0x18c00a81c7089a 0x18e400a4019800e)) (q (w 0xa24003828080c7 0x9ec1b28366817b 0x1b1405e82df0c5e 0x11ec0e3801900c6) (w 0x96400a4019802a 0x2f60e080ea80c7 0x13602680f30295 0x136026803311e9))) (q (q (w 0x18c108835b14f5 0x4a41b686dd009a 0x6428785130a7e 0x6600a81c70a3e) (w 0x1b8417282dd0051 0x71c22680190242 0x1e40eb400f801e 0x5a026c0550033)) (q (w 0x194428f80070066 0x1ff44ad4055801e 0x147c003805500c7 0x15629f800f0ca2) (w 0x1540318057002d 0x3c328851f000e 0x15c47e40178a7e 0x1c09981bf066e)))) (q (q (q (w 0x14fc00786510a3e 0x194428f87fd075a 0x7b40924055801e 0x143c00388fd00aa) (w 0x5c007853f04aa 0x3c328851f0ffa 0x5c3b381a8802f 0x147c003853f04aa)) (q (w 0x3a00bc00f0ca2 0xcdc47e40558946 0x4cc0758057000e 0xbd400786510a3e) (w 0x1c00b8055170a 0xcdc07540338066 0xbd401988fd04aa 0x1c007801700aa))) (q (q (w 0xce10f8798802f 0x15e6658a2900d5 0x41c0de406384aa 0x3ac0ba40c989c6) (w 0x361c03240e98226 0x95451489d900d6 0xe4c0898b0e80cb 0x196032806281e7)) (q (w 0x166c3c785fd0441 0x10bc2258bcd08be 0x1b8406f40fb954a 0xcdc1c940df8dc6) (w 0x45e1c98728820f 0xda208eca291bb1 0x23f2092c09505d2 0x2d605a88e5068a)))))) (q (q (q (q (q (w 0x13843838e010e75 0xb841878119000a 0x4a604a83688233 0x67a099c11b069d) (w 0xa2c088865115de 0xe8409ac26b05de 0x235431289d11026 0x369c47088eb077a)) (q (w 0xbbc178834d00d6 0xddc03c8211027e 0x4ce099832f026f 0x6840fb89a506d5) (w 0x55c00484e1035a 0xd1457e832d12ca 0x4cc47280631196 0x1b8c36e82e10236))) (q (q (w 0x2744374894d05da 0xd346d388eb077a 0x844035813f05e2 0x18e177837700f2) (w 0x239208dc339026d 0x18c08d806503c2 0x18c03281e08237 0x4ce197897280c7)) (q (w 0x27441d0834f0269 0x23ac1de80631026 0xbc41a6806b1b4e 0x1e4108813f05de) (w 0xd346d3813306ee 0x844035813f05e2 0x46c177837700f2 0xcbc499413780c6)))) (q (q (q (w 0x18c09b81330c4a 0x23ac1de8da70236 0xbbc178834d00d6 0xddc03c8211027e) (w 0x8440e580bc80c7 0xe5205ec37700f2 0x11540a389890fe6 0x10cc15783e307be)) (q (w 0x3dc674859b0b2e 0x1c6c47088d101fe 0xcbc37d86fd0dfe 0x147c1bb80790422) (w 0xa7a07bc6cb017a 0x11d41bd81190162 0x239405a8b2706a2 0x147c00f8c8f01ee))) (q (q (w 0xd3440e8063017a 0x84409f82ef05e2 0xbb4170837700f2 0xaf41f08260803f) (w 0xcb40a0837b00f6 0x2f403c88e5164e 0x1ec135828a8163 0x2c438f833b0ca2)) (q (w 0x18c28f82ed003e 0xbbc178834d046a 0x784393401f827e 0x1514032801102d6) (w 0x844371801f0aae 0xd34031837700f2 0x4609f82ef05e2 0x7e40a28e4b01e1))))) (q (q (q (q (w 0x18c37380110786 0x4fc17782f1069a 0x461bb80790422 0xddc03c81070421) (w 0x44140801100c6 0xccc43f401186ee 0xbbc1788ca119ee 0x18e1788bb4803f)) (q (w 0xcdc058c1050601 0x122c02e8d9c816b 0x18942948ae5095a 0x24cc4b98075074e) (w 0x2474425890d00c2 0x4344ad810501ca 0x23ea02ec0f90816 0x3222030c973111e))) (q (q (w 0x2d205ec4e906ca 0x17205ac0f90816 0x17605a88fd05b6 0x14bc499807500c1) (w 0x23f416d805d121a 0x2474425840b016a 0x256c08280f90212 0x42c092405d821a)) (q (w 0x18612b809504f6 0x1fa03ac3710115 0xde14a828d006e 0x65a045c1e103b5) (w 0x22a05ac1050226 0x3de19d897300ca 0xd0417f801110d9 0xddc11480f7016a)))) (q (q (q (w 0xbc46c3880a81ef 0x3fe1bb80b505de 0xbea083c3470639 0x2d607f8377016a) (w 0x3fe117821f1015 0x231a084c20b03e1 0xcdc05a410b980e 0x7bc5a340b581ee)) (q (w 0x454177880a81ef 0x4664ec830105f2 0x202200fc01f05f5 0x46e1c283870536) (w 0x9fc01a845100fd 0x1ec4114804302fe 0x2d447c80d103de 0x23e4096811b05aa))) (q (q (w 0x10ec3bb4035816a 0x3944ab879d1516 0x38d411483010232 0x34648a8353182a) (w 0x23ba01ac03511c2 0x3740e981e305a6 0xd446388e1066a 0x30201ac0b511f2)) (q (w 0x2382060c31f0592 0xe1c16981d3066a 0x46605a88f9070a 0x98c19a81e30719) (w 0xd408c827b11c2 0xd609680b511f2 0x34208cc11f0621 0x2d447c82e90666))))))) (q (q (q (q (q (q (w 0x23e401a8767006a 0x42c01ac8e1016a 0x87c19e8d2081a3 0x231c51e822901a2) (w 0x159c03a4035806a 0xbca03ac6fb0a46 0x3fc22040d185b6 0xdb418386a30312)) (q (w 0xbbc17886dd007a 0x1c9c4a0850f05da 0x23e43b186e30e52 0x42e01a8973016a) (w 0x41d987a710d9 0x25042a289570216 0x1c9c39488c71016 0x1b8c17682f105de))) (q (q (w 0x23e43b189151086 0x42e01a8973016a 0x68c12e8d3b0095 0x231c37b808d0642) (w 0x14bc53d89610766 0x5dc4ab80930186 0x3e408080d710da 0xe140d280e501fe)) (q (w 0xb6c1c682fb05f2 0x1d8c01e89151086 0xd44b980b511f2 0x28a4690408d8216) (w 0xbec178880a816b 0x23405a8a291b0e 0xd601a8973000e 0x1daa03ec29100f9)))) (q (q (q (w 0x1542d8408d83e6 0x3e61b285b4816b 0xeac37f87010025 0x4e674871f07ee) (w 0x170422c87a30435 0x17942ee8c47004e 0x9e1d386251b3a 0x21c207fc10f0699)) (q (w 0x7440d5410b83fe 0xbdc090411b858e 0x24fc0c6412585ba 0xb9429f80310b66) (w 0x13844d881250356 0x160dd80050926 0x6ac40f828708a5 0x81c05b811b05ee))) (q (q (w 0x91c23d81a7031a 0x2b8c0bc8af08063 0x81c2d8411b874e 0x292007c00f05ea) (w 0x136417a8029025e 0xb3409086e105ca 0xa609284e90376 0x233a052c54b018d)) (q (w 0x844021809b8136 0x4b61d38736818f 0x8f41b38c090bad 0x93c083412f8686) (w 0x31c0898300820f 0x16ac09241338452 0x34c405284b3027a 0x363c17e87cf1936))))) (q (q (q (q (w 0x13bc086814d19b2 0x2bf40978118814b 0x80408f88cf05c6 0x4661ee83d711ea) (w 0xb244f281011069 0x16c2092c25b0602 0x11ec01d80550062 0x22d408c88ed09da)) (q (w 0x216c0e38005024a 0x8a40638035014a 0x175a018c20f0266 0x18943bc820104a6) (w 0xd441288ed07ae 0x110c5dd403b898a 0x95c10580950c1e 0x177410c80ae80ab))) (q (q (w 0x2a4c6058d9d18c6 0x2961d386250cb6 0xeda057c825041e 0x742d881d5075a) (w 0x6ec273863908f6 0x2eec17b86bc803b 0xeb41d88017802e 0x7941da83b8818f)) (q (w 0x62c063828f03aa 0x7447a863908f6 0x22d410880af11da 0xd40188d4110b6) (w 0x14e4620401d838e 0x23f432d801d01da 0xc46a0885b0422 0x15200ec007006a)))) (q (q (q (w 0x81c26886f3079a 0x175a02ac56306ca 0x33c418983cd047a 0x80402a83670686) (w 0x23d408f88ed07ae 0x27c109827480ab 0x125c3c983bd103e 0x130c64d81d503ca)) (q (w 0x13b41238a21097a 0xd4089816700aa 0x3ac6a088b510b6 0x5a057c1c7003a) (w 0x9da00bc54b0a7e 0xd940c6806d011a 0x11ec00b82470b62 0x1402a84ed0c72))) (q (q (w 0x350445a885b006a 0x160e380af003a 0x5e0ea8365051d 0xc1c04a81e7052d) (w 0x1bcc1dc879505ee 0x18e423d80c7002e 0x350401888f50076 0x29200bc211000a)) (q (w 0x16c200ec211104a 0x18e423d84e7018e 0x5c0dd801d11da 0x350442d8031006a) (w 0xb24083401791fa 0xee19f8b8a803b 0x5e00381c7002d 0x2b0c23b84490211)))))) (q (q (q (q (q (w 0x130410a84ed078e 0x96c10e8125097a 0x3ac0028d410226 0xc447e865b002e) (w 0xd1c0d84055806a 0x1540dd84e107a2 0x1c00b80eb000a 0xcf41074005838e)) (q (w 0x23f2002c0050062 0x8a40584017867a 0x1e5202ac33b0063 0x9ac279847b001e) (w 0x3c08d8932801f 0x84402a89650062 0x236518810a80db 0x1b4052c21100f2))) (q (q (w 0x2d43ca406d838e 0x7ac3e340af88f6 0x27c02080bc816b 0xa405a8307012a) (w 0x71c27481bb001e 0xd4002806d12d2 0x12007c005014a 0x1b9c49040298672)) (q (w 0x80410580970b76 0xe9c1eb804704ae 0x11e4b283dd0c4a 0x71c23d83070771) (w 0x1bc0518b8903b2 0x174023893309e6 0x11e01a80050052 0x2d6c205805d0601)))) (q (q (q (w 0xa416684e90376 0xa60078211008e 0x3c03c83390215 0x3e00280290422) (w 0x3a014c2410b99 0x44c18c400f800e 0x1b619d8011008f 0x2b418040a38672)) (q (w 0x15c00240a58592 0x3da002c007001e 0x3e002827b06c6 0x1600782bb0009) (w 0x2ffc3948bfb0e4d 0x3f407f400f93a6 0x2b612b812880af 0x2d63938cb71839))) (q (q (w 0x8a4185812d11d9 0x31e47e852d017b 0x844075c2291389 0xbfa063c85b018e) (w 0x1ec07fcd811a1e 0x4c04d86510516 0x2854114852d11d2 0x35ec04b40138422)) (q (w 0x23b430683d5064a 0x189445a8257012a 0x4c30e835f0c3e 0xa0a009c2110452) (w 0x84400981c301da 0x1faa009c005006a 0xa3403b807b0322 0xc9c21340978516))))) (q (q (q (q (w 0xa1c04083570356 0xc1c13c82b10742 0x4d4130828b0132 0x3fc36e807b0222) (w 0x44c0238165058a 0x285409f81590452 0x67c03d81108103 0x8a4089804701fe)) (q (w 0x95c04a860d02b2 0x2854040861d0c3e 0xd447e80c70026 0x14b40b04013800a) (w 0x15451840818422 0xc443840558026 0x15600980551872 0x15403c806d0421))) (q (q (w 0x30e4023406d8026 0x1e4008821100da 0x318a009c01300aa 0x14ac01340558756) (w 0x9e1d380e118c6 0xa04009c08b0025 0x3504727801280db 0x40c33381aa80f3)) (q (w 0x7843948db50e4e 0x1b603c806d13a6 0x1e603683370025 0x350204dc2410405) (w 0x2ac2ca40c780f2 0x1dfc3f9805f0aea 0x85c120800280bf 0x1b4c02f876d08aa)))) (q (q (q (w 0x6e41ac84ab17d6 0x22d41d583af0292 0x23a44128be1141e 0x3b4297861f0386) (w 0x1804218400390b6 0x27c0198c2304ee 0x1e401d86f30fc2 0xb240f089d30c72)) (q (w 0xc5a582ed003a 0x216c002852f01da 0x4c03683dd018e 0x842001c079006a) (w 0x784001801d816a 0x4c00b807913a6 0x812001c07900da 0x22d4467857105c6))) (q (q (w 0x6cc04f8347056a 0x2b4059836d0686 0x25412b89d303c2 0x31c42d8003002e) (w 0xe03c806d0026 0x4c002814f0069 0x23b4474882500da 0x78400e80790006)) (q (w 0xcf447e807913a6 0xe03c806d0026 0x992002c1e304f5 0xd2405d81891ba2) (w 0xb6c1c6838504f6 0x1c9c06086511452 0xc01a876313a6 0xe14002838c8027)))))))) (q (q (q (q (q (q (q (w 0x9ec0e98386800b 0x1600282d90c5e 0xcf447282e90662 0x4c00182e9000a) (w 0x4e00588c0800b 0x1b1403080c30719 0x25410582db0886 0x16001800505d2)) (q (w 0x34a00bc0a703bd 0x2dc05d817f0c9a 0xb3c1c6827b04fe 0xc1748229014e) (w 0x7608980428007 0x2b5a018c03110ce 0xa009c013159e 0x197402a4003800a))) (q (q (w 0x24c0bb40058a56 0xe341c281a506e6 0xee6a082088067 0x102a02ac00300ca) (w 0x1d8c1f5405f9436 0x41402f830080c3 0x394a02fc05500c2 0x1ca46da87270206)) (q (w 0x17c43887630456 0x20c067405f80aa 0xb8c1a982eb13f2 0x5b406a40618e0e) (w 0x1b622b85cd0f3e 0xbac6d98e350051 0x233c014c70706a6 0x2094474807301de)))) (q (q (q (w 0xc30f80050b7a 0x38d40304079806a 0x85c10c88cf06a6 0x16f430f800500f2) (w 0xd406c882511d2 0x3141f340798006 0x233c1a9866f13f2 0x14840984095864a)) (q (w 0xe9c00280ef178e 0x254476862507f6 0xd400088f5104a 0x1b204ac0790006) (w 0x23b40128d9d0caa 0x2fac28580cb0546 0x209447480e507aa 0x23d411b803501b2))) (q (q (w 0x233a036c0030002 0x1b417f86e7004a 0x25410a82170432 0x23d403c82370416) (w 0x9600180350002 0x36cc71a82a501f5 0x233c1a9866f182a 0x6840db81f70142)) (q (w 0x2744312800902ae 0x3cc4a488ed0742 0x9410881130726 0x23d441288e9027e) (w 0xc01a80d90002 0x9651483d48013 0x17c004862d180e 0x26001806511fa))))) (q (q (q (q (w 0x1b4c041809b1071 0x2eb400d86cd0b9a 0x1c340c18bbd0956 0xfa43968329155a) (w 0x3bc03986510e4e 0x1d8c30f85bd1586 0x2fac600810f01fa 0x33dc17c406d81ca)) (q (w 0x28f431680d900c2 0x1b410a82170432 0x3940878c0117d6 0x124002800900ca) (w 0x187c00185bd00be 0x1c345d64061806a 0x1c9c1f483290052 0x1cc50186510722))) (q (q (w 0x1240028ac301de 0xd430f80030b7a 0x184603862d1ba6 0x17c00180650ec6) (w 0x28a41fc40618012 0xa4472406d80c2 0x301c3164029923a 0x19407780730052)) (q (w 0x16f402f8049000a 0x18401a861f0006 0x160368dd300da 0x14006890307f1) (w 0xbea014c0030012 0xc0068d8700c6 0x160148009000a 0x45c396803901bd)))) (q (q (q (w 0x1d8c01681130726 0x256c0898c808053 0x1600480050052 0xd2004c90310bd) (w 0xc00286fb1b4a 0x1c5c19c831a8053 0x43c51488288073 0xa4089804981fa)) (q (w 0xc046358e5480bf 0x1438b805f003e 0x95401d40058052 0x398200fc003093e) (w 0x7c014c0ed0386 0xad448b401f800a 0x107c3e0814f1346 0x1f0c1c7842b0852))) (q (q (w 0x28a450d838d070a 0xee3d382db0ec6 0x13ac539818f0d41 0x24cc4b2863900de) (w 0x2474465814f0002 0x2c3d3803b1096 0x14001803505b6 0x1f14561400b803e)) (q (w 0xf439386dd0ca2 0x21c4115802b0ec6 0xcf400f80350016 0x2e0028029000a) (w 0x425f84e51ca1 0xf1400983990602 0x8b43d389d90696 0xc46180551452)))))) (q (q (q (q (q (w 0x85407f40138016 0x124c27180c90326 0x1419888ce803f 0xca015c00300ca) (w 0x32b2019c2db0ec6 0xcc603802d0662 0xc09f87631452 0x2c002802b144e)) (q (w 0x1d8c4ad40058026 0x1f3c698400b805a 0x289c1794013821a 0x83c003876705b6) (w 0xae002800300ca 0x1d9c06840338072 0xcf400280330073 0x1a447a40058056))) (q (q (w 0x1ec401b402b9056 0x5c16782d503d2 0x5e16887630046 0x2c4c0d381b30705) (w 0x208c01340238f72 0x9e01a8625000a 0x24ca00bc285002d 0xce6a080170616)) (q (w 0x307c07f81850e55 0xa2c014807d00f6 0x23f410482850452 0xde0028a150006) (w 0xee002876303b5 0xaac017806305f1 0x24cc31c80430452 0x285401980370076)))) (q (q (q (w 0x4ac0214033800a 0xa7201ec005006a 0xa34106807700e2 0x19441fc810f0516) (w 0x9c6a780430452 0xf401b803b10e2 0xd450a803307ba 0x9e0018255000a)) (q (w 0x230200bc0a7002d 0x166c60a81b70d9a 0x604343846511b6 0xa14001825502fa) (w 0x1d8c00282d10a3e 0xf6c26a40338422 0x6dc06e403796aa 0x254c00089c31182))) (q (q (w 0x10427e8cb5006e 0x3428f80170066 0xa1416883230ec6 0x14013895b0422) (w 0x11940c0400d8006 0x143fe859b0ca2 0xd200bc52d0006 0x9e2968005017a)) (q (w 0x5f423186870559 0x194c0e4807508aa 0x1ff400b81cd0ca2 0x14b40018035000a) (w 0xa34327804a802f 0x20404c865102fa 0x22d4126835f0fc2 0x23a401a88ed002e))))) (q (q (q (q (w 0x82438b8375104a 0xc12a8a15004e 0x8a409680050452 0x342968035000a) (w 0x9e002830a802f 0x8a4058833511a9 0xe9c1244033800a 0xd401380330c4a)) (q (w 0x2245c74033801a 0xc37d80050322 0x126c06b8022806f 0xdc004823704a2) (w 0x8a4155802f0882 0x1405388690086 0x18e400180010606 0x8e07280428013))) (q (q (w 0x1092017c0051516 0x8f413885cd0da6 0xa345ef8beb160e 0x10c11480e50882) (w 0x2ef401783af0bb6 0x73432886531596 0xd431c80090ffa 0x14053852d0006)) (q (w 0x3f448187f08013 0xa43288097021e 0x218402182290ffa 0x14b400183030012) (w 0xbe2004c005014e 0x8a41558067159e 0x22ea017c0050c72 0x14004802f0612)))) (q (q (q (w 0x2600680170066 0xd4004802315c1 0x26002800d0a5a 0x4fc018833511b5) (w 0x360028009001a 0x1400bc11d0085 0x1fc0694023800e 0x4043fb8b1d0856)) (q (w 0xb5407b832b022a 0x1d9c02182290072 0x26e4057402f800a 0x1bec01784ed04b2) (w 0x1413580030046 0x1ac41a402f8ece 0xce00283088063 0xae45a802b119d))) (q (q (w 0xac00140378676 0x4401b8046807b 0x8c0028033007a 0xde001802f0412) (w 0x13b4002815901d1 0xf419d80e8807b 0xbc01b84ed000a 0x168425940238046)) (q (w 0x14c149801314b2 0xbe01184ef077e 0xa8408680130279 0x8c2778041005e) (w 0x4c137402f8066 0x9ac017820b0452 0x9c01184ef000a 0xcd465640138046))))))) (q (q (q (q (q (q (w 0x8e02181131452 0xc009825502b1 0x4c0018255041e 0x9c0028242804f) (w 0xde1688932805f 0xb3c328827f047d 0x1c10a8767007e 0xd401b8625178e)) (q (w 0x42c0768027000a 0xe3201bc51f005e 0x8a405382cf04fe 0xdbc15c8258807b) (w 0x1401b803f8576 0x20b401e4037804e 0xfc499876304e6 0x42c076803715c2))) (q (q (w 0x140138035005e 0x19443b3803c805f 0x9c00180050ffa 0xb2017c02f0a72) (w 0xbc00980270ece 0xc02016c039004f 0x9c0028229004a 0xc0098255005a)) (q (w 0x8d408782fe8027 0x127c0048012804b 0x3600680128013 0x1400480490085) (w 0x57c0668142804f 0x9c002801c805b 0x9e45b8002803b 0x10a011c0050045)))) (q (q (q (w 0x1642fd80ab161a 0x194c32c8cdf0a4a 0x23040e187fd0b36 0x14011883710ce) (w 0xc37d80350012 0x8e00e80130a66 0x14011801712b5 0x8e01d80178012)) (q (w 0x141738a6b0e81 0x740e180030a4a 0x3054467402f8026 0x1c5c017863d006f) (w 0x1a1c01b402f8006 0x1414280030d82 0xdc22280b8806f 0x2854142820b0516))) (q (q (w 0x23d40108013000a 0xc00988b50002 0x18e421a801e8043 0xd4009801d0386) (w 0xc3200fc0050452 0x7ec36a86070e66 0x1e94016821b03fa 0x24002841108ae)) (q (w 0x70c00185250002 0x187c2de8013003a 0x1c0c3c8401d806a 0x7c47683a5003a) (w 0x177414682710322 0xbc1428ac30586 0x22d400088f5142a 0x1411480030026))))) (q (q (q (q (w 0x8401a861f0b7a 0x82400b80050452 0x842000c0030046 0x1c5c00480010016) (w 0x3aa000c033002e 0x2005c001000a 0xa000c00b001a 0x9c000400380ca)) (q (w 0xcac1c7400b8006 0x2c60389d9022a 0x400280091212 0x4417f40018006) (w 0x1631b80008007 0x2004c3bb0001 0x19c4000400b8462 0x4e31a8000801b))) (q (q (w 0x200bc1bf0001 0x172c000401d830e 0x862f98000803f 0x2011c5ed0001) (w 0x17a400040278786 0xbe1e08000805b 0x2019c6730001 0x199400040358bde)) (q (w 0xee15f8000806f 0x201ec7710001 0x2ce4000403f8be2 0x11e3f380008087) (w 0x2024cbe70001 0x34340004053992e 0x16604e800080ab 0x202fc2330001)))) (q (q (q (w 0x2bfc0004061947e 0x1966ea800080c7 0x2033cdf10001 0x2a4000406993ea) (w 0x1b618a800080d7 0x2037c3170001 0x201c000407381ea 0x1de1be800080eb)) (q (w 0x2027c04f0001 0xa64000407991e2 0x1f60ad800080f7 0x203fce470001) (w 0xb5c00040818246 0x16e02d80008107 0x2044c0db0001 0x8e4000409582de))) (q (q (w 0x2660a28000812f 0x204dc19d0001 0x9f4000409d8702 0x2861cb8000813f) (w 0x2054c3050001 0x369c00040ab9686 0x2460488000815b 0x2057c25f0001)) (q (w 0x7d40444001911e 0xc608080308113 0x19c0d58287007d 0xc608a8030807f) (w 0x13ec0b883270a39 0xb9407883e50852 0x12e41624067878a 0x20c050872b0732)))))) (q (q (q (q (q (w 0xa1404b8099050a 0xbc402f8398812f 0x17e01e80531452 0x82c027800b006a) (w 0x14b459e8b8e809f 0xd401183a10ca2 0xbc407e83188133 0x15e02b83d48163)) (q (w 0x22460380770275 0x14417681f504a6 0x3f417d404f809e 0x941cf405185e2) (w 0x7e05886e7003e 0x26407e810f0001 0x1b9c01a402585fe 0x14005805f007a))) (q (q (w 0xadc025400580f2 0x12433b8e18807b 0x2522024c0830e56 0x17e00483930226) (w 0x25c05080a90001 0x12c05f4077850a 0x5c055802700e2 0x13c114806f0076)) (q (w 0x2ee41cc809e80e3 0xbe4089810f0dce 0x144514800b0602 0xa340c8806480a3) (w 0x13c1148017014e 0x1bec0288089867a 0x13a01cc0890072 0x38c472403d807a)))) (q (q (q (w 0x14601c808100ca 0xe402880811195 0x1443180528073 0xe417482db00ea) (w 0x33fc038400580f2 0x9ac01d806d004e 0x12a013c01300de 0x2ac35f84830126)) (q (w 0x8a4135806d005e 0x4c00b807300de 0x14466402f809e 0x1438b8375005e) (w 0xe600282090146 0x20c03d8d5900fd 0x1401c88fd000a 0x1dc1ba802e8073))) (q (q (w 0x2c001402f800a 0xc19b81128007 0x141048039005e 0x44c603802a805f) (w 0x824013833d000a 0xbc00388fd0122 0xcdc0934007800a 0x9c00282090022)) (q (w 0x120a003c0070016 0xf4049826907fa 0x1cc35f843f0096 0x4c00b806f04d6) (w 0x2c03d8055009e 0x46002871706ea 0x1404183cb00fd 0x844104807b0052))))) (q (q (q (q (w 0x1c008808f009a 0x7c00e4011800a 0x7602b82fe802f 0x13400888cd041d) (w 0x140098017000e 0x3b456f806e803f 0x84400f833d0a72 0x134008820f0412)) (q (w 0x1302003c005000e 0xbfc39587cf005a 0x4604181130726 0x56200bc013002d) (w 0x1c04588fd000a 0x11a00bc005002e 0x1c18d8bff0726 0x2d200fc005002e))) (q (q (w 0xcf447e808317fe 0x1c00b801f000a 0x1bcc02280f8803f 0x1b9c01240278596) (w 0x3c00588fd0132 0x82007c0050026 0x3b4009800b044a 0x3c19e88fd001a)) (q (w 0x216c00b801f0422 0x9a006c005000e 0x114147400f838e 0x6ac1838207010a) (w 0x1b1c04e86c5006e 0x1c0e3847b001e 0xeb40d5400f800a 0x3e002800f015e)))) (q (q (q (w 0x8c03586e70039 0xea200ec0050016 0x71c18386a7008a 0x88a00ac007002a) (w 0x5cc09088b5168a 0xcc0d582e5002a 0x3c13683d3003a 0x216c009807b0016)) (q (w 0x340e3801f0422 0xcf4002804f000e 0x1400b800d041e 0xc4639803e801b) (w 0x1f4276809b012a 0x2600282290012 0xe08980030019 0x3e0018a310019))) (q (q (w 0x2b402f8d8100cd 0x21c41c980110092 0x1c0898003001e 0xcec03b8c38801f) (w 0x3c19b800f001a 0x2c9c6f9400f801a 0xa008c8e51196 0x4200ac00d0676)) (q (w 0x2594114800d014a 0x540038041010e 0x13c03b800f0012 0xe001800d066e) (w 0x34001800f0119 0xc00c8a308007 0x7840304009801a 0x1c004808f0016))))))))) (q (q (q (w 0x14a001c0050006 0x842003c003021a 0x160318007000a 0xa003c00700d1) (w 0x1e9c00140099436 0x3e02d8002801b 0xa008c0e70005 0x341cc400380ba)) (q (w 0x56004832b00de 0x1bcc00d857b0021 0x1ad41cc80050596 0xd4001800f0086) (w 0x39402c80070046 0x2ac00680530002 0x54004800b0026 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h90 h92 h93 h94 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2480438 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3820,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z825 1),Z1862,Z2610⟩,⟨⟨(R Z296 u69 69),Z3968,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1076,(R u120 Z2057 120),Z2798⟩,⟨⟨(R u90 Z476 90),Z4079,(R u90 Z476 90),(R u90 Z476 90)⟩,(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R u37 Z2278 37),(R u57 Z3112 57)⟩,⟨Z689,Z1642,Z2420,Z3359⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3907 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z894 84),(R u101 Z1891 101),Z2650⟩,⟨⟨Z334,Z4006,Z334,Z334⟩,(R u7 Z1139 7),Z2122,Z2858⟩,⟨⟨Z509,Z4101,Z509,Z509⟩,(R Z1391 u92 92),Z2330,Z3187⟩,⟨(R u71 Z733 71),Z1712,Z2465,Z3469⟩⟩,⟨⟨⟨Z88,Z3926,Z88,Z88⟩,Z932,(R u101 Z1933 101),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z368 71),Z4041,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1196,(R Z2168 u122 122),(R u120 Z2908 120)⟩,⟨⟨Z547,Z4119,Z547,Z547⟩,(R u30 (R Z1525 u26 26) 30),Z2358,Z3247⟩,⟨Z770,Z1755,(R u57 Z2497 57),Z3610⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3948,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1008 84),(R u101 (R u71 Z1999 71) 101),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z430 65),(R Z4059 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1235,Z2250,(R u121 Z2940 121)⟩,⟨⟨(R Z596 u92 92),Z4141,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1585,Z2380,(R u120 Z3304 120)⟩,⟨Z797,Z1822,(R (R Z2565 u58 58) u178 178),Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3825,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z845 65),Z1867,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z315 7),Z3972,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u30 Z1091 30),(R u57 Z2070 57),Z2817⟩,⟨⟨(R u90 Z480 90),Z4085,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1355,(R u37 Z2290 37),(R u57 Z3123 57)⟩,⟨(R Z701 u94 94),(R Z1656 u94 94),Z2432,Z3385⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3912,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u90 (R u84 Z901 84) 90),(R u101 Z1898 101),Z2676⟩,⟨⟨(R u7 Z340 7),Z4010,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1161 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2889 120)⟩,⟨⟨Z522,Z4105,Z522,Z522⟩,(R Z1473 u157 157),Z2336,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u71 Z742 71),Z1728,Z2476,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3930,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z944 84),(R u101 Z1937 101),(R u101 Z2732 101)⟩,⟨⟨(R u1 Z389 1),Z4045,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1213 84),Z2185,(R u57 Z2923 57)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4123,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1559,Z2365,Z3258⟩,⟨Z776,Z1763,(R u121 Z2519 121),Z3642⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3952,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1019 84),Z2026,(R u120 Z2783 120)⟩,⟨⟨Z447,Z4065,Z447,Z447⟩,(R u57 Z1253 57),Z2256,(R u121 Z2944 121)⟩,⟨⟨(R Z620 u5 5),Z4147,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1597,Z2386,(R Z3313 u124 124)⟩,⟨Z801,(R (R Z1842 u44 44) u164 164),Z2586,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3895,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z856 65),(R u37 Z1873 37),Z2641⟩,⟨⟨(R u71 Z320 71),Z3978,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1109,Z2086,(R Z2830 u56 56)⟩,⟨⟨Z484,Z4089,Z484,Z484⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2307 101),(R u121 Z3142 121)⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1666 1) 37),Z2439,Z3413⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3916,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u90 (R u84 Z905 84) 90),Z1905,(R u84 Z2683 84)⟩,⟨⟨(R u7 Z344 7),Z4016,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1169 71),Z2145,(R u120 Z2894 120)⟩,⟨⟨Z529,Z4109,Z529,Z529⟩,(R u30 Z1508 30),Z2343,Z3225⟩,⟨(R u71 Z749 71),Z1734,Z2482,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3938,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z950 84),(R u101 Z1941 101),Z2753⟩,⟨⟨(R u1 Z401 1),(R Z4051 u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u120 (R u84 Z1221 84) 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z2927 57)⟩,⟨⟨Z577,Z4131,Z577,Z577⟩,Z1565,Z2369,Z3262⟩,⟨Z785,Z1788,(R u121 Z2532 121),Z3651⟩⟩,⟨⟨⟨Z189,Z3958,Z189,Z189⟩,Z1023,Z2048,(R u120 Z2790 120)⟩,⟨⟨Z458,Z4069,Z458,Z458⟩,(R u121 (R u90 Z1271 90) 121),Z2264,(R u121 Z3038 121)⟩,⟨⟨Z632,Z4153,Z632,Z632⟩,(R Z1602 u93 93),Z2404,Z3322⟩,⟨Z805,Z1848,(R Z2592 u122 122),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3901,(R u65 Z32 65),(R u65 Z32 65)⟩,Z883,(R u37 Z1885 37),Z2645⟩,⟨⟨(R u71 Z330 71),Z4002,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1127 u94 94),(R u121 Z2102 121),(R u120 Z2837 120)⟩,⟨⟨Z493,Z4093,Z493,Z493⟩,Z1385,(R u101 Z2316 101),Z3166⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3427⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3922,(R u65 Z68 65),(R u65 Z68 65)⟩,Z909,(R u37 Z1910 37),(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨(R u71 Z364 71),Z4037,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1175 71),Z2161,(R u120 Z2902 120)⟩,⟨⟨Z540,Z4115,Z540,Z540⟩,(R u30 Z1515 30),Z2348,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z759,Z1751,Z2487,Z3602⟩⟩,⟨⟨⟨Z156,(R Z3944 u93 93),Z156,Z156⟩,(R u84 Z997 84),(R u37 (R u7 Z1973 7) 37),Z2770⟩,⟨⟨(R u65 Z418 65),(R Z4055 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1225 84),Z2219,(R u121 Z2936 121)⟩,⟨⟨Z587,Z4135,Z587,Z587⟩,Z1572,Z2373,Z3294⟩,⟨Z791,Z1814,Z2553,Z3666⟩⟩,⟨⟨⟨Z288,(R Z3964 u93 93),Z288,Z288⟩,Z1053,(R u120 Z2053 120),(R u120 Z2794 120)⟩,⟨⟨(R u90 Z469 90),Z4073,(R u90 Z469 90),(R u90 Z469 90)⟩,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R Z2273 u124 124),Z3105⟩,⟨⟨(R u30 Z671 30),Z4161,(R u30 Z671 30),(R u30 Z671 30)⟩,(R u30 Z1609 30),Z2411,Z3327⟩,⟨Z811,Z1853,Z2601,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3821,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z833 u145 145),Z1864,Z2613⟩,⟨⟨(R Z298 u69 69),Z3969,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u30 Z1078 30),Z2059,Z2799⟩,⟨⟨Z477,Z4080,Z477,Z477⟩,Z1341,(R u37 Z2281 37),(R u57 Z3116 57)⟩,⟨Z691,(R (R Z1653 u92 92) u94 94),Z2421,Z3376⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3908 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u90 Z895 90),(R u101 Z1892 101),(R u60 Z2655 60)⟩,⟨⟨(R u7 Z336 7),Z4007,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1146 7),Z2124,(R u120 Z2886 120)⟩,⟨⟨Z512,Z4102,Z512,Z512⟩,(R Z1392 u92 92),Z2332,Z3192⟩,⟨(R u71 Z736 71),Z1723,Z2468,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3927,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z935,(R u101 Z1934 101),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z369 71),Z4042,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1205 u20 20) u56 56),(R Z2169 u122 122),(R u120 Z2909 120)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4120,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1553,Z2359,Z3254⟩,⟨Z771,Z1758,(R u57 Z2499 57),Z3613⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3949,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1009 84),(R u101 (R u71 Z2000 71) 101),(R Z2777 u56 56)⟩,⟨⟨Z436,(R Z4060 u93 93),Z436,Z436⟩,(R u57 Z1248 57),Z2251,(R u121 Z2941 121)⟩,⟨⟨(R Z597 u92 92),Z4142,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1586,Z2382,(R u120 Z3305 120)⟩,⟨Z798,Z1831,(R (R Z2566 u58 58) u178 178),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z847 65),Z1868,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z316 7),Z3973,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u30 Z1093 30),(R u57 Z2074 57),Z2821⟩,⟨⟨Z481,Z4086,Z481,Z481⟩,Z1358,(R u37 Z2291 37),(R u121 Z3132 121)⟩,⟨(R Z702 u94 94),(R Z1657 u92 92),Z2434,Z3386⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3913,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z902 84),(R u101 Z1899 101),(R u84 Z2677 84)⟩,⟨⟨(R u7 Z341 7),Z4011,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1163 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2890 120)⟩,⟨⟨Z523,Z4106,Z523,Z523⟩,(R u30 Z1502 30),Z2340,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u71 Z745 71),Z1729,Z2477,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3935,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z945 84),(R u101 Z1938 101),(R u101 Z2734 101)⟩,⟨⟨(R u1 Z395 1),Z4048,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u120 (R u84 Z1215 84) 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2924 57)⟩,⟨⟨Z573,Z4128,Z573,Z573⟩,Z1560,Z2366,Z3259⟩,⟨Z777,Z1765,(R u121 Z2523 121),Z3644⟩⟩,⟨⟨⟨Z185,Z3953,Z185,Z185⟩,(R (R u84 Z1020 84) u92 92),Z2029,Z2784⟩,⟨⟨Z451,Z4066,Z451,Z451⟩,(R u57 Z1254 57),Z2258,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z621 u5 5),Z4148,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1598,Z2388,Z3318⟩,⟨Z802,(R (R Z1844 u44 44) u164 164),(R Z2588 u122 122),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3896,(R u65 Z25 65),(R u65 Z25 65)⟩,Z859,(R u37 Z1876 37),Z2642⟩,⟨⟨(R u71 Z321 71),Z3979,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1123 u94 94),(R u121 Z2093 121),(R u120 Z2833 120)⟩,⟨⟨(R u90 Z485 90),Z4090,(R u90 Z485 90),(R u90 Z485 90)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2310 101),(R u121 Z3143 121)⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3417⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3919,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z906 84),(R u37 Z1906 37),(R u120 Z2685 120)⟩,⟨⟨(R Z360 u136 136),(R Z4034 u93 93),(R Z360 u136 136),(R Z360 u136 136)⟩,(R u71 Z1171 71),Z2154,(R u120 Z2896 120)⟩,⟨⟨Z532,Z4112,Z532,Z532⟩,(R u30 Z1509 30),Z2345,Z3226⟩,⟨(R u71 Z751 71),Z1735,Z2484,Z3546⟩⟩,⟨⟨⟨Z141,Z3939,Z141,Z141⟩,(R u84 Z952 84),Z1957,Z2758⟩,⟨⟨(R u1 Z402 1),(R Z4052 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1222,Z2201,(R u57 Z2928 57)⟩,⟨⟨Z579,Z4132,Z579,Z579⟩,Z1566,Z2370,Z3263⟩,⟨Z787,Z1791,Z2537,Z3661⟩⟩,⟨⟨⟨Z264,Z3959,Z264,Z264⟩,Z1028,(R u120 Z2049 120),(R u120 Z2791 120)⟩,⟨⟨(R Z461 u26 26),Z4070,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u121 Z1276 121),Z2267,(R u121 Z3039 121)⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z4156,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R Z1603 u93 93),Z2406,Z3323⟩,⟨Z806,Z1849,(R Z2593 u122 122),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3902,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z885 u20 20) u26 26),(R u37 (R Z1888 u5 5) 37),Z2646⟩,⟨⟨(R u71 Z331 71),Z4003,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1128 u94 94),(R u121 Z2106 121),(R u120 Z2839 120)⟩,⟨⟨Z496,Z4094,Z496,Z496⟩,(R Z1388 u92 92),(R u101 Z2317 101),(R u30 Z3167 30)⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3443⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3923,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u90 Z910 90),(R u37 Z1911 37),Z2700⟩,⟨⟨(R u71 Z365 71),Z4038,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1177,(R Z2164 u122 122),(R u120 Z2903 120)⟩,⟨⟨Z541,Z4116,Z541,Z541⟩,(R u30 Z1516 30),Z2353,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z764,Z1752,Z2488,Z3603⟩⟩,⟨⟨⟨Z159,Z3945,Z159,Z159⟩,(R u84 Z999 84),(R u37 (R u7 Z1974 7) 37),Z2771⟩,⟨⟨(R u65 Z421 65),(R Z4056 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u120 (R u84 Z1226 84) 120),Z2220,(R u121 Z2937 121)⟩,⟨⟨(R Z593 u92 92),Z4138,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1577,Z2374,(R u120 Z3298 120)⟩,⟨Z794,Z1817,Z2560,Z3668⟩⟩,⟨⟨⟨Z290,Z3965,Z290,Z290⟩,Z1056,(R u120 Z2054 120),(R u120 Z2795 120)⟩,⟨⟨Z470,Z4074,Z470,Z470⟩,(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R Z2274 u124 124),(R u57 Z3106 57)⟩,⟨⟨Z679,Z4167,Z679,Z679⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2412,Z3328⟩,⟨(R u1 Z814 1),Z1854,Z2604,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z840 65),Z1865,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z306 7),Z3970,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u30 Z1081 30),Z2064,Z2804⟩,⟨⟨(R u90 Z478 90),Z4083,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1352,(R u37 Z2284 37),(R u57 Z3117 57)⟩,⟨Z696,(R (R Z1654 u92 92) u94 94),Z2424,Z3382⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3909,(R u1 Z39 1),(R u1 Z39 1)⟩,Z897,(R u101 Z1895 101),(R u60 Z2661 60)⟩,⟨⟨(R u7 Z338 7),Z4008,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1148 7),Z2126,(R u120 Z2887 120)⟩,⟨⟨Z515,Z4103,Z515,Z515⟩,Z1393,Z2333,(R Z3205 u122 122)⟩,⟨(R u71 Z739 71),Z1724,Z2472,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3928,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z938 u20 20),(R u101 Z1935 101),(R Z2722 u181 181)⟩,⟨⟨(R u71 Z370 71),Z4043,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1210,Z2170,(R u120 Z2910 120)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4121,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1554,Z2361,Z3255⟩,⟨Z774,Z1760,(R u57 Z2503 57),Z3632⟩⟩,⟨⟨⟨Z182,Z3950,Z182,Z182⟩,(R (R u84 Z1017 84) u92 92),Z2011,(R u120 Z2780 120)⟩,⟨⟨Z440,(R Z4063 u93 93),Z440,Z440⟩,(R u57 Z1250 57),Z2253,(R u121 Z2942 121)⟩,⟨⟨(R Z598 u92 92),Z4145,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1588,Z2383,Z3306⟩,⟨Z799,(R (R Z1839 u44 44) u164 164),(R (R Z2567 u58 58) u178 178),Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),Z1869,Z2633⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3974,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u30 Z1094 30),(R u57 Z2076 57),Z2824⟩,⟨⟨(R u90 Z482 90),Z4087,(R u90 Z482 90),(R u90 Z482 90)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2299 u173 173),(R u121 Z3136 121)⟩,⟨(R Z703 u94 94),(R (R Z1658 u92 92) u94 94),Z2435,Z3388⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3914,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u84 Z903 84),(R u101 Z1901 101),(R u120 Z2679 120)⟩,⟨⟨(R u7 Z342 7),Z4012,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1165 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2891 120)⟩,⟨⟨Z525,Z4107,Z525,Z525⟩,(R u30 Z1503 30),Z2341,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u71 Z746 71),Z1730,Z2478,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3936,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z947 84),(R u101 Z1939 101),(R u101 Z2736 101)⟩,⟨⟨(R u1 Z396 1),Z4049,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u120 Z1217 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z2925 57)⟩,⟨⟨Z574,Z4129,Z574,Z574⟩,Z1562,Z2367,Z3260⟩,⟨Z778,Z1773,(R u121 Z2525 121),Z3645⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3954,(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R u84 Z1021 84) u92 92),(R Z2034 u56 56),Z2786⟩,⟨⟨Z453,Z4067,Z453,Z453⟩,(R u121 (R u90 Z1265 90) 121),Z2260,(R u121 Z3036 121)⟩,⟨⟨(R Z623 u5 5),Z4151,(R Z623 u5 5),(R Z623 u5 5)⟩,(R Z1600 u93 93),Z2389,Z3319⟩,⟨Z803,Z1845,(R Z2589 u122 122),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3897,(R u65 Z26 65),(R u65 Z26 65)⟩,Z864,(R u37 Z1879 37),Z2643⟩,⟨⟨(R u71 Z327 71),Z4000,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1124 u94 94),(R u121 Z2096 121),(R u120 Z2834 120)⟩,⟨⟨(R u90 Z486 90),Z4091,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1378,(R u101 Z2311 101),(R Z3155 u93 93)⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1677 1) 37),(R (R Z2457 u44 44) u176 176),Z3424⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3920,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u90 Z907 90),(R u37 Z1907 37),(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R u71 Z361 71),Z4035,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1172 71),Z2156,(R u120 Z2900 120)⟩,⟨⟨Z535,Z4113,Z535,Z535⟩,(R u30 Z1510 30),Z2346,Z3231⟩,⟨Z754,Z1749,Z2485,Z3599⟩⟩,⟨⟨⟨Z152,Z3941,Z152,Z152⟩,Z958,(R u37 (R u7 Z1962 7) 37),Z2760⟩,⟨⟨(R Z410 u137 137),(R Z4053 u93 93),(R Z410 u137 137),(R Z410 u137 137)⟩,(R u120 Z1223 120),Z2217,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z581,Z4133,Z581,Z581⟩,Z1569,Z2371,(R u120 Z3292 120)⟩,⟨Z788,Z1799,Z2541,Z3663⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3961,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1032,Z2050,(R u120 Z2792 120)⟩,⟨⟨(R Z465 u26 26),Z4071,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u121 Z1277 121),(R Z2270 u124 124),(R u121 Z3040 121)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4157,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R Z1605 u93 93),Z2408,Z3324⟩,⟨Z808,Z1851,Z2594,Z3753⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3905,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z891 84),(R u101 Z1889 101),Z2647⟩,⟨⟨(R u71 Z332 71),Z4004,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1129,(R u121 Z2109 121),(R u120 Z2841 120)⟩,⟨⟨Z499,Z4099,Z499,Z499⟩,(R Z1389 u92 92),Z2325,(R u30 Z3178 30)⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1703 65) 101),Z2462,Z3445⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3924,(R u65 Z70 65),(R u65 Z70 65)⟩,Z917,(R u37 Z1913 37),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z366 71),Z4039,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1182,(R Z2166 u122 122),(R u120 Z2906 120)⟩,⟨⟨Z545,Z4117,Z545,Z545⟩,(R u30 Z1520 30),Z2354,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z765,Z1753,(R u57 Z2490 57),Z3604⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3946,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1000 84),(R u101 (R u71 Z1988 71) 101),Z2772⟩,⟨⟨(R u65 Z422 65),(R Z4057 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u120 (R u84 Z1227 84) 120),Z2221,(R u121 Z2938 121)⟩,⟨⟨Z594,Z4139,Z594,Z594⟩,Z1579,Z2375,(R u120 Z3299 120)⟩,⟨Z795,Z1818,(R (R Z2562 u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨Z293,Z3966,Z293,Z293⟩,Z1062,Z2055,Z2796⟩,⟨⟨(R u90 Z472 90),Z4077,(R u90 Z472 90),(R u90 Z472 90)⟩,(R (R (R u90 Z1338 90) u92 92) u122 122),(R Z2275 u124 124),(R u57 Z3110 57)⟩,⟨Z680,Z1640,Z2414,Z3351⟩,⟨(R u1 Z819 1),Z1857,Z2606,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u65 Z843 65),Z1866,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z314 7),Z3971,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u30 Z1087 30),(R u57 Z2067 57),Z2806⟩,⟨⟨Z479,Z4084,Z479,Z479⟩,Z1353,(R u37 Z2287 37),(R u57 Z3118 57)⟩,⟨(R Z699 u94 94),(R (R Z1655 u92 92) u94 94),Z2430,Z3384⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3910,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u90 Z899 90),(R u101 Z1896 101),(R u120 Z2674 120)⟩,⟨⟨(R u7 Z339 7),Z4009,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1149 7),Z2135,(R u120 Z2888 120)⟩,⟨⟨Z519,Z4104,Z519,Z519⟩,(R u30 Z1448 30),Z2335,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u71 Z740 71),Z1726,Z2474,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3929,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z940 u20 20),(R u101 Z1936 101),(R u101 Z2729 101)⟩,⟨⟨Z386,Z4044,Z386,Z386⟩,(R u120 Z1212 120),Z2181,(R u120 Z2911 120)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4122,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1557,Z2362,Z3257⟩,⟨Z775,Z1761,(R u121 Z2516 121),Z3635⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3951,(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R u84 Z1018 84) u92 92),Z2022,(R u120 Z2781 120)⟩,⟨⟨Z444,(R Z4064 u93 93),Z444,Z444⟩,(R u57 Z1251 57),Z2254,(R u121 Z2943 121)⟩,⟨⟨Z599,Z4146,Z599,Z599⟩,Z1589,Z2385,(R u120 Z3310 120)⟩,⟨Z800,(R (R Z1840 u44 44) u164 164),Z2573,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z851 65),Z1870,Z2639⟩,⟨⟨(R u71 Z319 71),Z3975,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1099 u150 150),(R u57 Z2080 57),(R Z2829 u56 56)⟩,⟨⟨(R u90 Z483 90),Z4088,(R u90 Z483 90),(R u90 Z483 90)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2304 101),(R u121 Z3137 121)⟩,⟨(R Z704 u94 94),Z1659,Z2437,Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3915,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u90 (R u84 Z904 84) 90),(R u101 (R Z1904 u69 69) 101),(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R u7 Z343 7),Z4015,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1167 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2893 120)⟩,⟨⟨Z526,Z4108,Z526,Z526⟩,(R u30 Z1504 30),Z2342,Z3211⟩,⟨(R u71 Z748 71),Z1732,Z2479,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3937,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z948 84),(R u101 Z1940 101),(R u101 Z2742 101)⟩,⟨⟨(R u1 Z398 1),(R Z4050 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1219 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z2926 57)⟩,⟨⟨Z576,Z4130,Z576,Z576⟩,Z1563,Z2368,Z3261⟩,⟨Z779,Z1787,(R u121 Z2529 121),Z3649⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3955,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R u84 Z1022 84) u92 92),(R Z2035 u56 56),Z2788⟩,⟨⟨Z455,Z4068,Z455,Z455⟩,(R u121 (R u90 Z1270 90) 121),Z2262,(R u121 Z3037 121)⟩,⟨⟨Z629,Z4152,Z629,Z629⟩,(R Z1601 u93 93),Z2392,Z3321⟩,⟨Z804,Z1846,(R Z2591 u122 122),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3898,(R u65 Z31 65),(R u65 Z31 65)⟩,Z871,(R u37 Z1880 37),Z2644⟩,⟨⟨(R u71 Z328 71),(R Z4001 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1126 u94 94),(R u121 Z2100 121),(R u120 Z2836 120)⟩,⟨⟨Z488,Z4092,Z488,Z488⟩,Z1384,(R u101 Z2313 101),Z3158⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3425⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3921,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u90 Z908 90),(R u37 Z1908 37),(R u84 Z2689 84)⟩,⟨⟨(R u71 Z362 71),Z4036,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1174 71),Z2158,(R u120 Z2901 120)⟩,⟨⟨Z538,Z4114,Z538,Z538⟩,(R u30 Z1514 30),Z2347,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z758,Z1750,Z2486,Z3601⟩⟩,⟨⟨⟨Z154,Z3943,Z154,Z154⟩,Z969,(R u37 (R u7 Z1971 7) 37),Z2762⟩,⟨⟨(R u65 Z415 65),(R Z4054 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u120 Z1224 120),Z2218,(R u121 Z2935 121)⟩,⟨⟨Z583,Z4134,Z583,Z583⟩,Z1571,Z2372,Z3293⟩,⟨Z790,Z1813,Z2547,Z3665⟩⟩,⟨⟨⟨Z287,Z3963,Z287,Z287⟩,Z1050,(R u120 Z2051 120),(R u120 Z2793 120)⟩,⟨⟨Z467,Z4072,Z467,Z467⟩,(R u90 Z1322 90),(R Z2272 u124 124),(R u121 Z3041 121)⟩,⟨⟨Z652,Z4160,Z652,Z652⟩,Z1606,Z2409,Z3325⟩,⟨Z809,Z1852,Z2600,Z3754⟩⟩⟩,⟨⟨⟨⟨Z35,Z3906,Z35,Z35⟩,(R u90 (R u84 Z892 84) 90),(R u101 Z1890 101),(R u60 Z2649 60)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4005,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1135 7),Z2117,Z2843⟩,⟨⟨Z503,Z4100,Z503,Z503⟩,(R Z1390 u92 92),Z2329,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z728 u143 143),(R u101 (R u65 Z1704 65) 101),Z2463,Z3446⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3925,(R u65 Z71 65),(R u65 Z71 65)⟩,Z928,(R u101 Z1932 101),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z367 71),Z4040,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1184,(R Z2167 u122 122),(R u120 Z2907 120)⟩,⟨⟨Z546,Z4118,Z546,Z546⟩,(R u30 (R Z1521 u26 26) 30),Z2356,Z3246⟩,⟨Z768,Z1754,(R u57 Z2493 57),Z3609⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3947,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1002 84),(R u101 (R u71 Z1997 71) 101),Z2773⟩,⟨⟨(R u65 Z424 65),(R Z4058 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u120 Z1228 120),Z2222,(R u121 Z2939 121)⟩,⟨⟨(R Z595 u92 92),Z4140,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1584,Z2377,Z3300⟩,⟨Z796,Z1819,(R (R Z2563 u58 58) u178 178),Z3689⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3967,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1075 u69 69) u93 93),(R u120 Z2056 120),Z2797⟩,⟨⟨Z473,Z4078,Z473,Z473⟩,(R (R (R u90 Z1339 90) u94 94) u122 122),Z2276,(R u57 Z3111 57)⟩,⟨Z683,Z1641,Z2418,Z3352⟩,⟨(R u1 Z823 1),Z1858,Z2607,Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
