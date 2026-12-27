import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2484982 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 136351656640566) (lf 141839281831940) (lf 141839281831940)) (lf 35737416605737) (lf 123709890977949) (lf 17114816747)) (node (lf 14228357266) (lf 12953542829) (lf 6913024035) (lf 3178785)) (node (lf 6375596055) (lf 180325276221448) (lf 68727060930661) (lf 3359067)) (node (lf 56628003282983) (lf 9003002018649834406084) (lf 132507192074417) (lf 3383707))) (node (node (node (lf 10201727113) (lf 117661971955796) (lf 10201727113) (lf 10201727113)) (lf 132504104607919) (lf 1826911) (lf 8523735135)) (node (lf 100615985488019) (lf 4362559519) (lf 61029808365639) (lf 3457325)) (node (lf 53328528777241) (lf 7315496973) (lf 139104127639725) (lf 3375461)) (node (lf 1035927981531652258) (lf 123709622509781) (lf 1666398938913718322) (lf 138548666662936))) (node (node (node (lf 11678236816) (lf 136354743648356) (lf 11678236816) (lf 11678236816)) (lf 3959840787) (lf 123710025162911) (lf 3449251)) (node (lf 14563877015) (lf 11732696716321784971294) (lf 136904835916005) (lf 3547567)) (node (lf 106113677893785) (lf 62128917192721) (lf 62129856929895) (lf 3211631)) (node (lf 58827831877675) (lf 6241869907) (lf 16980549845) (lf 116559507521576))) (node (node (lf 1204243) (lf 106115288719529) (lf 123710025212121) (lf 3522835)) (node (lf 981871590655615122) (lf 125908377247941) (lf 7315742763) (lf 3457357)) (node (lf 1368227) (lf 14430150867) (lf 1080995317913796782) (lf 3408249)) (node (lf 7449485359) (lf 51133398294557) (lf 136904768684216) (lf 1736788)))) (node (node (node (node (lf 4630585349) (lf 126456320278586) (lf 4630585349) (lf 4630585349)) (lf 62126769446957) (lf 139103322218709) (lf 16846119099)) (node (lf 47830433718291) (lf 16980074669) (lf 15772475619) (lf 3522851)) (node (lf 10671579287) (lf 1925325) (lf 68727060930605) (lf 3211615)) (node (lf 10846928735012546469922) (lf 1540282755446358038) (lf 1085498367919587536) (lf 3506559))) (node (node (node (lf 24740957888517) (lf 138552693194836) (lf 24740957888517) (lf 24740957888517)) (lf 132504104607917) (lf 69825498701911) (lf 17114808558)) (node (lf 963857191877664914) (lf 8523358263) (lf 1612345298024710182) (lf 3359031)) (node (lf 35736342700049) (lf 15906513101) (lf 139104396091597) (lf 3506533)) (node (lf 1333091880732508168) (lf 123709622509721) (lf 2007219) (lf 1277980))) (node (node (node (lf 2214731785) (lf 138554572243056) (lf 2214731785) (lf 2214731785)) (lf 12550824099) (lf 140202699579551) (lf 3547567)) (node (lf 7969822190145161576584) (lf 12953526449) (lf 136904835915945) (lf 3375433)) (node (lf 123708011454621) (lf 132505178579089) (lf 69826572574767) (lf 3375473)) (node (lf 129204361715875) (lf 6376087579) (lf 3080313) (lf 136350717116456))) (node (node (lf 1237139) (lf 136901614297257) (lf 123710025113761) (lf 3326231)) (node (lf 1279072873855819802) (lf 6912925767) (lf 16040960235) (lf 3375445)) (node (lf 15235080355) (lf 14430134419) (lf 62129856946257) (lf 3506553)) (node (lf 909359) (lf 53332555767837) (lf 8389615723) (lf 1884262)))) (node (node (node (node (lf 22541666164741) (lf 117660629778496) (lf 22541666164741) (lf 22541666164741)) (lf 62125695639569) (lf 139103322218653) (lf 208915598884972)) (node (lf 47832446984211) (lf 16980123805) (lf 1603340847750594628) (lf 3375401)) (node (lf 18144022470681) (lf 5436448837) (lf 59930162339885) (lf 3342687)) (node (lf 100617059377319) (lf 122610110881943) (lf 1085498367650955440) (lf 94568200896536))) (node (node (node (lf 112710479126669) (lf 126458199326806) (lf 112710479126669) (lf 112710479126669)) (lf 132503030800529) (lf 69825364418591) (lf 3187075)) (node (lf 1261025489527685128) (lf 3959873567) (lf 131407277777063) (lf 3277119)) (node (lf 87045020344130017658339344) (lf 8707854109071898083468) (lf 139104127590573) (lf 3424615)) (node (lf 11879653543) (lf 136903762026649) (lf 1859795) (lf 123155772080156))) (node (node (lf 5436088337) (lf 3691307031) (lf 1843297) (lf 3162383)) (node (lf 50029725442067) (lf 5704884293) (lf 136905372803241) (lf 3490121)) (node (lf 123708011454609) (lf 131955422757008) (lf 13503584177088541573166) (lf 3482023)) (node (lf 1351106279510458380) (lf 14967070931) (lf 136905641238745) (lf 116559775957036))) (node (node (lf 10403111059) (lf 136902151184537) (lf 1013431976714698912) (lf 3473689)) (node (lf 1319069) (lf 5436399685) (lf 9224444023324234498218) (lf 3490133)) (node (lf 15369347241) (lf 1531274456545771588) (lf 1657386792662171696) (lf 3375485)) (node (lf 16040452263) (lf 68725718556749) (lf 8523833435) (lf 2080894)))) (node (node (node (node (lf 1677860873) (lf 131954281152576) (lf 1677860873) (lf 1677860873)) (lf 106114751783085) (lf 8265136760400524181660) (lf 16980599021)) (node (lf 118207768879251) (lf 138550948757660) (lf 195720318328900) (lf 3506473)) (node (lf 53328528793625) (lf 6241755205) (lf 139104396091627) (lf 3473761)) (node (lf 127005875298467) (lf 999917878962176150) (lf 1007667) (lf 116558433779736))) (node (node (node (lf 148437157003280) (lf 125359358771296) (lf 148437157003280) (lf 148437157003280)) (lf 3959873587) (lf 123710025195735) (lf 3285391)) (node (lf 153933775577096) (lf 8523276335) (lf 1044962122311188646) (lf 3440961)) (node (lf 123705863954589) (lf 62128917192781) (lf 8855504637150434525356) (lf 3359083)) (node (lf 15637815465) (lf 1117012018962530456) (lf 16980582645) (lf 139648446742556))) (node (node (lf 11879587985) (lf 101167352135830) (lf 1585320401457348688) (lf 3293455)) (node (lf 10404369013426501148690) (lf 6778560517) (lf 1117024664621465768) (lf 3244363)) (node (lf 3422871587) (lf 5704933395) (lf 132507192058031) (lf 3391859)) (node (lf 1450157) (lf 53332555817045) (lf 136905574121688) (lf 126455380754476))) (node (node (lf 14295474323) (lf 1116998273120665752) (lf 6913040483) (lf 3277083)) (node (lf 2080595991) (lf 180325276237892) (lf 62129722712109) (lf 3424599)) (node (lf 25841275035683) (lf 121510330785989) (lf 1657386792527724592) (lf 3473789)) (node (lf 62125695688749) (lf 105181121531399715726917660) (lf 17114833147) (lf 123157516910646))))) (node (node (node (node (node (lf 1335443) (lf 138550679928886) (lf 1335443) (lf 1335443)) (lf 26941055115281) (lf 139103053766869) (lf 17114816731)) (node (lf 14228357272) (lf 12953542813) (lf 15504023779) (lf 3211553)) (node (lf 778271) (lf 876635) (lf 62129722662989) (lf 3178845)) (node (lf 56628540153895) (lf 1761367) (lf 132507191877809) (lf 3408255))) (node (node (node (lf 11275468937) (lf 123159530176596) (lf 11275468937) (lf 11275468937)) (lf 106114751766697) (lf 53332690034775) (lf 1720444884832075870)) (node (lf 118209782145171) (lf 8523358267) (lf 61029808136231) (lf 3522861)) (node (lf 35736342732817) (lf 100344827939109294114897932) (lf 139104396091621) (lf 3391845)) (node (lf 1384489) (lf 136903762043093) (lf 2056437) (lf 139648178307096))) (node (node (node (lf 1187857) (lf 138553766936676) (lf 1187857) (lf 1187857)) (lf 12550856883) (lf 140202833862815) (lf 3482023)) (node (lf 119307817394327) (lf 1581121) (lf 128108608659625) (lf 3227973)) (node (lf 123705863938201) (lf 12396716473473078755344) (lf 69826572574827) (lf 3244399)) (node (lf 58827831861283) (lf 8255152219) (lf 16443547861) (lf 117659019165736))) (node (node (lf 1812127763) (lf 106115288719513) (lf 123710025212113) (lf 3211543)) (node (lf 981886983818403986) (lf 14228750533) (lf 7449960547) (lf 3178833)) (node (lf 1400995) (lf 14698586323) (lf 1144046262788374702) (lf 3424633)) (node (lf 385067) (lf 68725718605853) (lf 1121530463204868280) (lf 1753174)))) (node (node (node (node (lf 4630618117) (lf 131953878499386) (lf 4630618117) (lf 4630618117)) (lf 62125695672337) (lf 123709890928797) (lf 2072701)) (node (lf 30238650343447) (lf 16980074653) (lf 15504007331) (lf 3211559)) (node (lf 14966579351) (lf 1925339) (lf 62129722466349) (lf 3244383)) (node (lf 10847144912193109418018) (lf 1540278906820018198) (lf 1085498367919587504) (lf 3539327))) (node (node (node (lf 42334217805837) (lf 139652204838996) (lf 42334217805837) (lf 42334217805837)) (lf 132503030833297) (lf 53332690001951) (lf 17114808542)) (node (lf 963870386419851410) (lf 8523358255) (lf 1612349146650951718) (lf 3473719)) (node (lf 53328528744465) (lf 14832738501) (lf 139104396091565) (lf 3539301)) (node (lf 162730472685576) (lf 136903762043033) (lf 2056419) (lf 100066027552796))) (node (node (node (lf 3288473609) (lf 138555109113976) (lf 3288473609) (lf 3288473609)) (lf 12550824083) (lf 1008928926708973726) (lf 3383707)) (node (lf 1269787) (lf 12953526433) (lf 136905372803301) (lf 3408201)) (node (lf 106113677861009) (lf 132506252353681) (lf 69826438324327) (lf 3408241)) (node (lf 1053937981860438178) (lf 104576584825608357357961242) (lf 3080313) (lf 1409068))) (node (node (lf 1269907) (lf 136901614297241) (lf 1013431976714764496) (lf 3375385)) (node (lf 10478164982626875817996) (lf 179227241136199) (lf 16846266603) (lf 3391829)) (node (lf 11611218083) (lf 14698569875) (lf 62129856946225) (lf 3539321)) (node (lf 11879702695) (lf 68725987057741) (lf 8389615707) (lf 1966192)))) (node (node (node (node (lf 1677795333) (lf 123158187999296) (lf 1677795333) (lf 1677795333)) (lf 62126769446929) (lf 139103053717709) (lf 208915598884956)) (node (lf 10256777031044749778962) (lf 16979959965) (lf 195720318328930) (lf 3408169)) (node (lf 35736342749213) (lf 6241787981) (lf 68726792233005) (lf 3375457)) (node (lf 127005338443943) (lf 119311441649815) (lf 1085497268139327664) (lf 1245208))) (node (node (node (lf 112711552868493) (lf 131955757547606) (lf 112711552868493) (lf 112711552868493)) (lf 132504104607889) (lf 12913153249393756520478) (lf 3195139)) (node (lf 153933775577110) (lf 8523309111) (lf 128108608413863) (lf 3350935)) (node (lf 87046200935750735069642768) (lf 1712209) (lf 130307497500845) (lf 3457383)) (node (lf 11342766217) (lf 136904298930329) (lf 1859763) (lf 126454307012636))) (node (node (lf 5436219409) (lf 1396146124410372118) (lf 53332690051153) (lf 3211535)) (node (lf 50031738724379) (lf 6778626117) (lf 1117024664621465828) (lf 3539273)) (node (lf 7084274890716363292816) (lf 1728595) (lf 132507192090855) (lf 3506545)) (node (lf 1351139265060642858) (lf 16846151899) (lf 136905641238713) (lf 117659287601196))) (node (node (lf 14161240211) (lf 136901614182553) (lf 1013431976446263456) (lf 3490073)) (node (lf 1302559) (lf 4765294601) (lf 1941613) (lf 3539285)) (node (lf 11544101026) (lf 186923151433810) (lf 13577312605488510795824) (lf 3391869)) (node (lf 1450033) (lf 68725718556701) (lf 8523833403) (lf 102266795671606)))) (node (node (node (node (lf 2751602697) (lf 136352327729216) (lf 2751602697) (lf 2751602697)) (lf 132503030849709) (lf 9298167940976811344028) (lf 1139548161054703836)) (node (lf 100615985504407) (lf 138551351410844) (lf 128108474425541) (lf 3522857)) (node (lf 53330676293663) (lf 7315497029) (lf 132507057873069) (lf 3490145)) (node (lf 127005875364007) (lf 972895731106496662) (lf 811091) (lf 117657945423896))) (node (node (node (lf 1302673) (lf 126458870415456) (lf 1302673) (lf 1302673)) (lf 3691405347) (lf 140202833862875) (lf 3350935)) (node (lf 10805780631) (lf 8523276319) (lf 1071984270166769830) (lf 3473729)) (node (lf 106113677910169) (lf 7584096337) (lf 9298226494919463764140) (lf 3441003)) (node (lf 15637881001) (lf 1117015867454570648) (lf 16712114405) (lf 1376296))) (node (node (lf 14027071633) (lf 828762948696850582) (lf 1585320401457348640) (lf 3326223)) (node (lf 120409073901723) (lf 55531042086981) (lf 1925227) (lf 3260747)) (node (lf 6644097059) (lf 6107619411) (lf 140203907735727) (lf 3473779)) (node (lf 11879686285) (lf 68725987057755) (lf 136905574121656) (lf 1490998))) (node (node (lf 14295474329) (lf 1531963) (lf 7181475939) (lf 3391773)) (node (lf 253979) (lf 1477224662940811272) (lf 68726792478821) (lf 3473751)) (node (lf 30239321546787) (lf 14832804051) (lf 132507192107241) (lf 3506557)) (node (lf 35737416622121) (lf 105181121517887267174711324) (lf 16980599019) (lf 125356540198966))))) (node (node (node (node (node (lf 1327250) (lf 105565599039546) (lf 1327250) (lf 1327250)) (lf 62125695672361) (lf 139103053766813) (lf 17114816699)) (node (lf 1237015) (lf 16980123835) (lf 15772459235) (lf 3359011)) (node (lf 10805829783) (lf 181426532859980) (lf 62129722662957) (lf 3195229)) (node (lf 56628540137507) (lf 52232641372183) (lf 132507057856721) (lf 3441023))) (node (node (node (lf 11275534473) (lf 125358553464916) (lf 11275534473) (lf 11275534473)) (lf 132503030833321) (lf 69825498701915) (lf 140204578824415)) (node (lf 118209782210711) (lf 4362526767) (lf 1612349146651181126) (lf 3178801)) (node (lf 53328528777233) (lf 14027432133) (lf 132507057823949) (lf 3424613)) (node (lf 26940786663433) (lf 119311441764505) (lf 2007267) (lf 92369446043676))) (node (node (node (lf 1140957193) (lf 136354877866086) (lf 1140957193) (lf 1140957193)) (lf 12282388643) (lf 140202699612375) (lf 3514795)) (node (lf 12416458905) (lf 4362477601) (lf 136905372803303) (lf 3227975)) (node (lf 106113677893777) (lf 132506252353741) (lf 69826572574823) (lf 3285391)) (node (lf 10994736881380318601250) (lf 6376087635) (lf 2039929) (lf 123156577386536))) (node (node (lf 5570224147) (lf 136902151184567) (lf 123710025179345) (lf 3227927)) (node (lf 1286173) (lf 15302492357) (lf 7449960491) (lf 3211601)) (node (lf 1466531) (lf 14295916691) (lf 1144045712696983726) (lf 3449251)) (node (lf 385063) (lf 53332555767885) (lf 2056315) (lf 1835104)))) (node (node (node (node (lf 1170973287317045253) (lf 138550948364346) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 35737416572945) (lf 139103322218701) (lf 68727732019293)) (node (lf 47830836387863) (lf 12953428125) (lf 15772442787) (lf 3227943)) (node (lf 999887088878043286) (lf 15705260236) (lf 68726792429645) (lf 3277151)) (node (lf 100616656707747) (lf 1540282755446259734) (lf 8892402629997261095088) (lf 85772107743256))) (node (node (node (lf 9887797112474236461060) (lf 123159664394326) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 106114751733905) (lf 69825498701855) (lf 17114710238)) (node (lf 1253401) (lf 8523358239) (lf 13208364209366475784230) (lf 3522871)) (node (lf 53330676293657) (lf 15906480325) (lf 132507057627309) (lf 3359079)) (node (lf 1333091880732508168) (lf 136904298930389) (lf 2056403) (lf 102265050841116))) (node (node (lf 5435957257) (lf 1499191) (lf 1144037465621479582) (lf 3178765)) (node (lf 32437673631771) (lf 106115221553312) (lf 132506789388457) (lf 3424585)) (node (lf 123705863905425) (lf 131956429430988) (lf 69826438291503) (lf 3441009)) (node (lf 1417261) (lf 14967087323) (lf 3080313) (lf 100067101294636))) (node (node (lf 1466515) (lf 106115288604825) (lf 8302034753247350751392) (lf 3408153)) (node (lf 1279072873855819788) (lf 1753287) (lf 16846282987) (lf 3424597)) (node (lf 15369314467) (lf 981902380739747986) (lf 62129856716849) (lf 3187075)) (node (lf 16040468655) (lf 53332555702301) (lf 8389615675) (lf 2031736)))) (node (node (node (node (lf 2751537157) (lf 125357211287616) (lf 2751537157) (lf 2751537157)) (lf 91882494582086001678942224) (lf 139103053717661) (lf 1711436586065690716)) (node (lf 10256777044239291965458) (lf 105565599924380) (lf 195719848542276) (lf 3424553)) (node (lf 53328528793629) (lf 7315529805) (lf 110016382146554406048989228) (lf 3408225)) (node (lf 127005875314855) (lf 122609976533143) (lf 1007715) (lf 100065759117336))) (node (node (node (lf 94568470151309) (lf 136353804124246) (lf 94568470151309) (lf 94568470151309)) (lf 8855234388183685070992) (lf 12913288357932669026334) (lf 3227907)) (node (lf 153933305790472) (lf 8523309103) (lf 1071984270166999238) (lf 3375425)) (node (lf 87046201075363972919820304) (lf 6510223437) (lf 139104127393965) (lf 3506535)) (node (lf 15637749927) (lf 1117015867454570708) (lf 1728691) (lf 131951865233436))) (node (node (lf 82209907429036952849055752) (lf 828762948696850582) (lf 53332690051105) (lf 3244303)) (node (lf 50031738707987) (lf 6778691653) (lf 1080992019110461608) (lf 3162443)) (node (lf 8264866511433774596240) (lf 5839167571) (lf 140203907735787) (lf 3539313)) (node (lf 1351139265060642828) (lf 9224371956933029675162) (lf 136905641107641) (lf 123156845821996))) (node (node (lf 10537345171) (lf 864792845495894168) (lf 1013430876934635680) (lf 3522841)) (node (lf 2214846487) (lf 5436399625) (lf 62129722712165) (lf 3359063)) (node (lf 15302230184) (lf 186922681647172) (lf 13577312605488510795824) (lf 3416479)) (node (lf 26941189365801) (lf 68725718491165) (lf 8255266875) (lf 116560447045686)))) (node (node (node (node (lf 2751668233) (lf 138551351017536) (lf 2751668233) (lf 2751668233)) (lf 106114751783081) (lf 9298167940976811278492) (lf 2089087)) (node (lf 118208171548823) (lf 4362559543) (lf 9003074085041039229124) (lf 3195179)) (node (lf 18143888220177) (lf 5167947789) (lf 139104127639781) (lf 3514795)) (node (lf 819750800968704162) (lf 999917878962077846) (lf 811059) (lf 125354526933016))) (node (node (node (lf 1433745) (lf 131956428636256) (lf 1433745) (lf 1433745)) (lf 3691405331) (lf 123710025195679) (lf 3391749)) (node (lf 10268893321) (lf 11732417493144888000542) (lf 1071983720075411622) (lf 3506497)) (node (lf 123705863954585) (lf 6510223377) (lf 9298240007367613317292) (lf 3457387)) (node (lf 8560118009301034123400) (lf 1794139) (lf 16712114389) (lf 102265856147496))) (node (node (lf 14027202705) (lf 101167352037526) (lf 1585320401457250336) (lf 3490065)) (node (lf 120409073868947) (lf 55531042021381) (lf 7449976939) (lf 3293515)) (node (lf 3422904355) (lf 5839151123) (lf 140203773485287) (lf 3252619)) (node (lf 3288719399) (lf 53332555816989) (lf 136905573990584) (lf 1523770))) (node (node (lf 10470228114) (lf 11585104749883086422042) (lf 6778806307) (lf 3490077)) (node (lf 6375596059) (lf 180324605132808) (lf 59930565189677) (lf 3490135)) (node (lf 56627600613411) (lf 121510599237829) (lf 132507192107217) (lf 3539325)) (node (lf 62125695688745) (lf 123709890978005) (lf 16980599003) (lf 126456051843126))))) (node (node (node (node (node (lf 872488965) (lf 125356808634426) (lf 872488965) (lf 872488965)) (lf 35737416605713) (lf 123709890928845) (lf 16846250171)) (node (lf 30238247673875) (lf 12550774941) (lf 15369789603) (lf 3424547)) (node (lf 14966595743) (lf 1794253) (lf 68727060930637) (lf 3277149)) (node (lf 56628540203047) (lf 1540282755446358086) (lf 132507057856689) (lf 3473791))) (node (node (node (lf 24740957921293) (lf 136353669906516) (lf 24740957921293) (lf 24740957921293)) (lf 106114751766673) (lf 53332690034719) (lf 140204511707358)) (node (lf 819742003801809042) (lf 4362526751) (lf 1612349146651181094) (lf 3309873)) (node (lf 53330676293661) (lf 14832771277) (lf 132507057823917) (lf 3457381)) (node (lf 162730942472230) (lf 136904298930391) (lf 2007251) (lf 94568469331996))) (node (node (node (lf 5435957261) (lf 138553901154406) (lf 5435957261) (lf 5435957261)) (lf 12282388627) (lf 140202699612319) (lf 3522821)) (node (lf 14564139161) (lf 175926222913568) (lf 132506789404841) (lf 3342663)) (node (lf 123705863938193) (lf 123709085556881) (lf 62129856897071) (lf 3309935)) (node (lf 129205167038635) (lf 8255168603) (lf 3080313) (lf 131952670539816))) (node (node (lf 10109185075051814371347) (lf 101717107875993) (lf 123710025179297) (lf 3277079)) (node (lf 1279039888305635340) (lf 1630279) (lf 109412288176133265261609002) (lf 3277139)) (node (lf 11476983971) (lf 14698602707) (lf 1974385) (lf 3473785)) (node (lf 7449468967) (lf 68725987057749) (lf 8523849851) (lf 1867876)))) (node (node (node (node (lf 1122313) (lf 116561118134336) (lf 1122313) (lf 1122313)) (lf 62126769446953) (lf 123709890863261) (lf 1711436586065690716)) (node (lf 47832447000599) (lf 16980123821) (lf 1876069) (lf 3326247)) (node (lf 1318945) (lf 1679437) (lf 68726792429613) (lf 3318163)) (node (lf 127004935774371) (lf 122610110881991) (lf 1085498367919390896) (lf 92369177608216))) (node (node (node (lf 9887797121270329483268) (lf 125358687682646) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132504104607913) (lf 69825364451415) (lf 140204511707358)) (node (lf 18143619768329) (lf 3959873583) (lf 131407277777095) (lf 3359035)) (node (lf 53330676293649) (lf 15906611405) (lf 139104127590605) (lf 3408231)) (node (lf 162730942472200) (lf 123709622493337) (lf 2056371) (lf 117658213859356))) (node (node (lf 3288604689) (lf 3691405335) (lf 1144036915530088606) (lf 3195149)) (node (lf 32437539397651) (lf 1613893) (lf 136904835899561) (lf 3457353)) (node (lf 123708011454617) (lf 123159329734800) (lf 13503521126143666995246) (lf 3457393)) (node (lf 59926672416781) (lf 16846135515) (lf 3080313) (lf 102266124582956))) (node (node (lf 1728659) (lf 136902151184553) (lf 1013431976714764448) (lf 3424537)) (node (lf 10805813403) (lf 1884359) (lf 16040943787) (lf 3473749)) (node (lf 15369347235) (lf 1744981) (lf 1657386792662171728) (lf 3219847)) (node (lf 11745452199) (lf 68725987057693) (lf 8523833451) (lf 2064508)))) (node (node (node (node (lf 22541666230281) (lf 126456722931776) (lf 22541666230281) (lf 22541666230281)) (lf 91882494649641645491191824) (lf 139103053652125) (lf 208915598770268)) (node (lf 100615582834835) (lf 138551351525532) (lf 1603340847750594628) (lf 3457321)) (node (lf 35736342749209) (lf 5436448781) (lf 132507057873125) (lf 3440993)) (node (lf 100617059360931) (lf 999917878962176198) (lf 1007699) (lf 105563317338136))) (node (node (node (lf 112161730035853) (lf 138552827412566) (lf 112161730035853) (lf 112161730035853)) (lf 1466419) (lf 12913288357382577635358) (lf 3252619)) (node (lf 1261025489527685128) (lf 8523309087) (lf 1071984270166999206) (lf 3408193)) (node (lf 106113677910173) (lf 7583965261) (lf 9298240007368016167084) (lf 3539303)) (node (lf 128105521160359) (lf 1008925627905638552) (lf 1126034062429536434) (lf 136349911810076))) (node (node (lf 14026940553) (lf 101167352135846) (lf 53332555735073) (lf 3260687)) (node (lf 10404368998033204142098) (lf 5704818693) (lf 1117020816129425576) (lf 3195211)) (node (lf 2886000675) (lf 6107603027) (lf 140203907735783) (lf 3359091)) (node (lf 1417387) (lf 1810525) (lf 136904835801273) (lf 125355869110316))) (node (node (lf 14295441555) (lf 1116994424628641944) (lf 1859683) (lf 3195163)) (node (lf 270367) (lf 5436383241) (lf 68727060930667) (lf 3408215)) (node (lf 1368103) (lf 186923151433796) (lf 1657386792661942320) (lf 3441021)) (node (lf 35737416622125) (lf 105180088500219139439820828) (lf 8255135803) (lf 117659958689846)))) (node (node (node (node (lf 92919001391241) (lf 139650862661696) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849705) (lf 9298167940976408625308) (lf 8523833455)) (node (lf 118209782161559) (lf 4362559535) (lf 1892455) (lf 3391789)) (node (lf 35736342732825) (lf 7315628109) (lf 130307900350637) (lf 3539297)) (node (lf 1035923583082487970) (lf 999917328870719638) (lf 679987) (lf 131951596797976))) (node (node (node (lf 1433759) (lf 131956697071716) (lf 1433759) (lf 1433759)) (lf 3959840803) (lf 140202833862871) (lf 3416479)) (node (lf 12416393367) (lf 11732696719620588290078) (lf 132506789404901) (lf 3522881)) (node (lf 123708011454623) (lf 7583965201) (lf 1957999) (lf 3309933)) (node (lf 32438613270563) (lf 6376104027) (lf 16980549861) (lf 105564391079976))) (node (node (lf 7674638256168252833928) (lf 100617260679318) (lf 1585320401323032608) (lf 3358995)) (node (lf 837756402579759250) (lf 11953940565911115702276) (lf 7315742819) (lf 3342667)) (node (lf 10699552943005631823907) (lf 12470404365078758055954) (lf 140203773452463) (lf 3375481)) (node (lf 401455) (lf 68725718605909) (lf 1121530463204868280) (lf 1572928))) (node (node (lf 14228324498) (lf 1126002723126591642) (lf 7181492323) (lf 3522845)) (node (lf 253975) (lf 180325276237832) (lf 68726792478765) (lf 3539287)) (node (lf 30239724216359) (lf 14564368581) (lf 132507192074449) (lf 3359103)) (node (lf 62126769446959) (lf 139103322218715) (lf 16980598971) (lf 131953610063926))))))
set_option maxRecDepth 524288 in
private def p2484982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x142441f441f867615e20c9c1930abe12da20dc41f060e106a50ac3270b25284e2f38a1190b2184a507c48313f5283604284210731282e2d281930ab212da49fc5a5127d28261ad8423070d1c8e3b187610eca1dd43bb872312b51b0e3ae86c2940f023c05a49ff8eea27fa502c7630eca1d32501c7790c2d2806042838a93ff1bac4ea49fd8eea1c8c24c49fb8aae12d24fcc48b0b6d27de37a86c88df3116c320c6410df127d6294861a91db098447649f387360e741b3844c93e321dc34849ef89a217824f6c5ed13d70fbc30946df8dbe0c124f4c0b712c60b1a4f3c40307a9279619e82fe93c7140442d49e193aa24a430949df8676236e2e788db0ec5277638b845e93b70d5416a837511de12424ecc2d713ae12a425281850a82218a4ebc47f0902218a4eac3e706e5274e04580870c6d27460bb825a93230b544c849cf92520dca4e6c3a70bb9272e2d18874939305dc0d649c78c222716458857893870ba425449c1844e086402049bf8e4e124247bc12108bd23ae307872791ee1c9a339c8eb0ce519d628086108cdf1d9433746498c9219d24dec20911f9194e329803893770c942c949b985d226de23c84a4936b09c443f49b384e621fa4d8c20111f926be16782fc920316b42d180c707011a5e48086968c87190c34b487d90fa17324d6c75f0b9926ae0ca82569353049c47e49a78b46176a4d2c59b0925268e1aa85cd11aa0dca439c873035d1a563b2869490e721cc34a49a1803a06ba4cfc33b08bd267624a899b91de0dd24ccc0a304b51b6636c8304932f083c00e81af0172265634b87510ce1225644a86ea93272384349499188f212424c7c09f0735263616a8498931705dc0d34989825a02ca4c3c2d5130b12542cd837493070fa44bd4981841e0b1a4bfc5f90fe125f616a888892f70b541bb4979875617724bbc12112eb007405c497384d60ecc2ee4971813e099c12c496f831a095a36dc7070c730c1431c86da92db00742e7896b92ce02d24b4c5cf0166259e3b489658e3a19ca433c5bf0b561214433861a92c721cc33749618b760eac465495f86760bfa4aec09f04b5256e24985950c2125660c181a692af060c0d549558b76132c2ed48bd825a22f43084953870e1d2437ac7810de925460a5822d04da0b32318c051034e06bc0f280390ca218c4340801d0265253e01c82c1129b195c3a286b09297041c02c8040929316b44a442e185c20e024a4c3810bf617f44a3c2e10619251621c8367072d250e04d8040843f087c02049418a2e121424e493f832a12e249ec5ab0c5124ee2fc8904927308cc1108040926f038413f49358c1e24ce2cb83728dab18c436a830492631dbc319492f868215e2496c5e70c21138e26e84e3092124ae1aa8388809b0bf402682f892531ddc376c7650dd9249e2a58622924b0d4c1cc49238a8a15ba33ec6d706091916322867c8c7f18fc3758374924310fc315491f8566207a334c2870f9518ee33483050c761b7a48ec5050fcd07160e881d509c2071248dc5fb0bfa0c3248cc2910fdd245e0b081bc918b0f9c22f472d918a1cb248ac1910081244e2dc85d8922301ec3db490f8906127233dc7750cf5243627983d70c35242e112852b0b252426196832b0c35241e2fc861a920b155c31449038b76177a480c6430ecd23fe2f3850f0c2121e643c84a891fb1afc16348fb8bda184a47cc5970c251a860ea86a10c2123de3a8877891eb11e424a48f388f21254478c6a50b8d178e2dc85e291df1c9c3a886ee91db064412e4255831a091412a48eb8e3a1dea474c21d032206f233fc6490cfd1a863bc87510d411a96352872291cf087402048e58af21264471c74b11c31dd439148df80ee23760b6800491b7117c320c6410e2d22261aa83748d7f1afc44485c88cef1dbc33b469f8eea1a7a46cc45f116b22d437548d78006020234ec76f0d392356434876091a71f9c468c1710f95233e13987ec8e4b1d9439248cd845e162a465c4c10bb12326311877f0e25231e1d185dc918b1e043a448c380720c14329876f0dad230626585d8917f13042ed48bd910a0b1a45dc6bd0e371c7438d48b98762177a45bc45b0ee71dcc45ac7750e2922ce1b0839a9163220c3a548af8efe1d22325c3890dea192c33580b2915b1a440d347318eca1cc2356c6490d5922ae1f4812708b51dfe3c0877e91531d943b148a78e5a129a452c8770ebd228e214845a9143047c163489f8842188a44ec483096d226e3c287650df122660c184a6912f0d841cb48958eea19b2449c3f30c251d5e3ab85a0912308bc09d82cc911f129c2ce8252911b0f5c30746c78d8e196e01c863b0cb5222e1f7845a911319243b546f18c8a1bc2443c4070619221635b88838eea1dca440c26b10ff0ec42de85dc90fb1aa43af487b86d616da43cc72110ef1e0439646a98f021aa243ac4d10bb521ce3b286b890e303b40748029019e033431bc001007218cc3b786528c6b000431b863490df1d44393486d8c921afa435c413061921a63ba86ea90cf0ffc206830c90cb11e4249486380020c1431a875d0db121863b085ca90bf17b4308485d88f217243b0863f0e46124a42dc61110b3172442bc7730d4b1dd43b0421580720854328876d0d49215630086030619214e0a381390081214626381950379213e19c83ed08bd21361ee842308b5) (q (ReplayFast.packedGroup 6 0x7455987cb0a560a4c30d87a90bf617f44cd830d0fca0d145504ab58b7217641d387e5003a2ac43f3899b0f520a4c3e58ab3840221cc551499b87d2266c4bb4ab18a462a4e30d82a312fd2a3e17e8495151323843654a6f8e5612524cdc66d0c7721a44bd40cd81fa1e4c2dc8a890fb61f7c3ee8a6f04ca1f2c2ee85db040a0a443d480cd0fc60d541db801d0c761fa4260891d13361f9a31dc35505d218ec54785710aee13cc199861b08e21794549897e951f14fc2a287f112fe18a2066c383074e03343f2499b85aa266c4c6463b85d21d243a686f50d9a0e1c54782fe819b04841f4801d0676117c38f87190cfe192436780e901da02c42bc857700c603340698321012a137431d4a898fba1e4c1078a890d721a544d04aaf85261ea2556c52f0a3a0c32555c247048a0012544c20f0b720b1c151812d0fe225fc3f286290c3618ac29f84e909e610ec186852f0fce2a242b84aa9810a02d2553c17704ad2a9603480a895470b1c09682a30fca1fc44bf89208f6304b408f87b095430e9c23a4a9f90d20dda471c8e30ae12a76052844d072d2a2e545857695371c6c3a94a9987d20dca2b1c4b5097207c42b14a97896a07c454ac16103392a4e210889b8c46226c1c348e5840a141419d88e4952307b42b04a8f88420ccc2384a8d867a0cd453e4a8b8ea61c6c22f4a8991c62632543c4830d0e1b3c2bc857709e614fc24e84b5059e0b9c17c40fd81fa1fba542c6cd0e992a0e23c84a8950305dc0d540fd81fa1f7253fc3330af103f607e87ec908316fc4204a7d884a10b44614a7b802e04ac05c40fd93ce03f43c94a79837e120432e4a77802206aa53ac203004e07523adc35906e503f653787df0f961f8414887a90eb603f2539c2910f5129c634d86d294df0a3c3ef4a6d8a0a26322a7c0390e8e153a535c339118529a626285da94cf04b44ba49dd8d7204b44ee4a6584ea17724f3c29d0fb927763378974924b1084492495f803a257a31ec02905ae005431e476f82fe1dba3c0c70d08651d6e3ee87a90fde1d6c3c04871884218aa3c0c7e3074e1f9400e812107d202e433686710cf6190c07680270e9e1dd615788708edf05ec4e9476d8b721fba3b2c2d706ed03f607e875b811e1d6c335875d803a02d23adc6f50566297c4bf84210ea318ac3f8458587d204844bb833b0cde277207ec5b90bb2007407e81210fca11d41998751016a19c436782b312fe186c27985850fd61d6610285788ea30ccc00e85b9056609444bf861b09e616143f58205035a15e439ec6950e9907d64e9817f03ea06b207ec5b9003a176405c866d0ce219bc33d88690c861c5c39e87e507d2116c1bb80e901fa0b5c06780d30e9e0acc21b86350e151d3e0bd81aa8e7b007405c86710d0e19ac354823908ea0ccc17f873d056625fc30d858506520d4402182b1055e1b1c0c182528e7b0074321825103551b1e36382ea8e7708242bc4739898a176211ac03b04690156013833d00a91cce1f7812701d11c761a584748e1f07fc27b88c28e0b0d2c2c947018cb61c4237ec5c3090a16da373c24b04920012370c47b0ead037606e80048c6303dc31846b38bfa279a347c6b30d1d0c16387830480731c3c01c468d8eba1a32332c75d0cc91b163ae86c48cfb1dbc33e46338ede18ca360c76f0e09193e3b7864e8ca31db4328415f8d82057a033c6c100cd0036360800c8d371b0434d46a38d821a8a32cc7650cb11b363b286cc8d0b1dd4342463d8eea18f202ac71d00a91b7638e86fc8da31c74368465f8ea2197a191c75106451b3e3a8874e8d131d4439946878ea21b3a330c7810cc10f2e3c083ca8cbb1e0432e46558f0219522d0c75b0b411a163ac85a089cf1cec27346618e72139a32fc73d09cd0f2e38083ca86bf1b9c1af43238dc20c8a182c6dd0609057e344815e8cbb1a140af46598d0e057a033c66100cd195632f806680ab197402a40398cb200e2328c6510071191e32a8038801b191c006463d8c7a00324ecc2d113b128be1338a2e912309b444849e786c6279a474c26111d1282e2638a0a939709bc4e548cb8b76232a463c5bd118d22fe2dd88be94c71514530c479094d297e1aa8931811e0e2232bc6570071000600089310cc51d1629f862e857b1d1415e46338c66000252ec2d505f91abe3c086ae94b7028c12c47578f021d5a13ec22b0436010206bc0d704f9287e1f38a1e8daf0c142a786d70ede1d0252cc77f0ebd295e052825894ab16bc31543cf879e0f3431544ed89da18ac0c88a538b5e095a528c55b0b1d293e04f839c949b179c2e488570c1d292e02188c2949310c421788c2948f108422c4a458aae162a520ca410071290e22c82f1070d04c601c8131148319443b68680947f15743144a3d8a7e15da04ec09d08820e724a6c1830a8a12aa15fc2bf0e8b253401c46578e8a195a51dc251071528e62ab893d13f528de1eb8a12914f1e044534a35810a094a519c5e70c2528c604c83988ec7021449546eb8b8e1d8c3b087650eea1ddc37589330c2528be12c825701362452516c19104ad28ae4e78612945302141c44a2786aa0dca512c9390b1d239e11688e689db18b431585af09da095c0ca856094471bd43af4a2190b2185a50fc5cb10ae23ea50ec01f00bd286e3b187610eca1dd43bb86eb1433184c2cb8370942f0d541c5483f8a1e) (ReplayFast.packedGroup 6 0x2ebe43b84a4975b132c24e83251757164c2c481ed0ac92ea6173838c974f120c54bca9709712e4623c8b90974b0ba42524ba38992176a5d0cb930aed2e7e2108626973b14fc5cdc33b0aed2e662828570972f21a41b94b9590da0b1a5c9c72d09492e4637b88e109292e3e25287350e621b743c283870b2e2cfa5c6c35506e60e1c5c5c8690ded2e264778370970f041c2274895823e0dcc44a80b2970b0eb42ee4b5190ee2d425c1c76b0c9225da5c0c12101652dfe36e8734932b06bc4ca80b68e331a1c38c4b7d841e26825bdcb73058d2d165a2862696f3120c25c487390e60b1a5bbc97f14492dd63f985ed10052dce36786ba939f0fcc4e7868296e30e8c44b4b6f83e218a2118c8ef0931072e0f781670395087e118821e96db176426282ee96d709942ee498590d223844c24b69874e10fc1cb85ad12412d9e08f899696cb090c12c4b63893e13525b0c08f0165193e07480ed01f600bc32786528d571a243554b5f85ca0e025aec01101712d6e131894384ae09640cd8942958313f45604b59848e00125abc08d011218da11dc23b047a18ca5aac6f914bd2d4e31585ad072d22be31188af0add280e4378a0296a3060c57a84a6969f1c942494b4d925a2d2e458857093ef27dc17f4b49830606b25a3c2e905fa0bfc1678333093a162423b8b458a7e12925a1cb370a1e2d0643787790c212cfe2148622917b140445e4b3d87ce184c3bb86ed12f52cee1328ab10b52096258cc3f316321a0a59cc01d12ad2cde2878492966b12e425a81f103392cce1d385d896630dd444a80b4965f12442cd8370965b047c4ba4b2b8a1208144e348c991921162594cb190c1d2c9e34386ee964b083c45048c5868204ac4624b238d9a1dda590c50105aa184458fc777163b1c9424c48bd8bda083c45e4b1b87e6284a58cc7770dda0dda58bc7770dda0dc2589c3e71421138610088bc826b1f743c987e10196138416185cf0ec2220c34187a90cf2173c3b088830bda184c1f883df07ce184434184ff026919e614687ca89c31f842f685cf0ebe1dac3b0886d0d36192444186830c2618443ef83df07e22c1c14f82a11186137c2708678826b173c3b586490d3625d409a804f002e06ba341c5ed112504d633e89750d062c4c09a4b1588f61242589c96d01ea25d2588c59b09512c3e36c847d0c6919e635786470cae19e45878757047e090431a801115ce0b1405c4b0f8b3e0d6406b4b0d84a206b2585c48b033212da16ec8e110d20b744c2473f87e61a9e3e58515851a1ea210bc6a7042d0c1628a83050e7d2c261ab8370960f0834582c129058d2c0e0f985709603046404580b68db7007417e43f78db60fda57fc3f115fb141c3074af988fa124a065c0cb0f752b365668ae70c692b360bd81a6956b033405b40cb81961fba066cab50359032e3f08793019a032c3ee4a258b7e148c30d40cb819628945664acb840606ba512c5cb0ed619243af877f0be617143f58acb0f520a8c3ef8af70fce2b742df861b123625dc3f2834508e211d421083b90c46110429f8a2495ef172c3b0898790d223844c34ae5802e047405c4add8fd6148c3f34acd819625fc2e7876110d22384566861b0b7e0fe2566c5cf0fd61d8447088690a460fe64c387e681970fe40654acb85220a8c3ef43f98b9e1d7c2f982b50ece1b3c3b088690ed6192457282b70ca60fe415187df051e0a443e587a9040a2b2a1fcc5cf0ed619244ba812107f21ea2565cae11596194c2f985790ae22bac2a189750cfa2b8456643f985222b743ef40cb92fe173c3b386cf0ed61a6c06587f115ee186c2d483f90fbe0a3c3e58aa3840a26821fcc5cf0ed619243b0886910da1d7c37a85c505860a841078aef15460a7c47e82790fc6047c14e835507f21f6c1c4808504b12bde2798af90fbe0a3c3e5820515ed247614e87da8197173c3b587690e361d8447088690cfe2b7406585bf0fbe0a3c14887cb123a2bf2065c61b09e61f7c14887a915fa04840658aac95fb1f9c3d489a515312bee52f87e295f313cc1078af78ae22bd629f862895e71f2c29a852106192bc615d82b90ca52bbe00b812901712bb600e81aa95d70c4c188837695d307f40f281a695cf00440d7470386e60c641ba43f995a2194432b87030e1a10cc1aa888906e60c641fc4ae58b961dac32480170172013c571c69b035d2b861ab80d307c22b441e54adf95a210ca56ec12d15b7083c47e4ad98e1210ca56bc7a915ab0a4c3e54ad3822e04040594ad186ae0efc1b94acf8c920a444bb87a880030d541ac800101292b365208134959713e4285867c819b1eec06687ee93bb083c09689dd058d2a2e09083e906762a2a0c5c68d0315033606687ec959305dc5304ac788422b162a28622958713d4560c47b09252afe04280b2957b0d5c1ec837281970fa454c80e908b60d4c065842107a9033606687e0957710841c44ab983aa074c01681c1156f1b543264ab582ee2ace042825e956309942ed4a9d811218d2549ca9d073503f615582ad0c8d033607e87930b7203343ee87db0fd62a4c3ef826512aa0a442ee85db0fce1ea426287e9003a0b5423c84950e521b4437882fd06ee0ba41f487e315430e9c3f24a938fd62a842dc87eb15621f9c54987cb04021f8c1aa801d05aa06bc31f8692952716e42958a92954316e455a84cb0fce))) (q (ReplayFast.packedGroup 6 0x11e41aa82e905aa12a460bcc1706e926761aa847905aa2672687c9230d952e060478b809a1b0cec17c4d0b92c602ca684c1830d55341e10881a6815700ec00f80ab0191336e2848cda9a0b337c3f14d0385d22ed637a8877176a0e2a680c0a3000933fe0ca8b78831b06340024cfd832a095c4b78b5899f7090c12b4cf982d6001267bc079000933d62808cf38a0a33c667587ee97b70fa45394b7989862de25ddc33b0bce14043078bdb0eee1de43bd842d0d9a1b3c38d856f08be150c2a4812b177522be2f3850107d60f6c5f588ae91d314244214563890612d42b1830909d21932010c03d004223a252bca57008133be3e5816f00092c9e593837099db0fbc3534ceb851e1f2a674c2570b6a0e5a673c50510c933963f38ce38a122342670c1710f99337e2a2889a91b304841f488d913053376245818f096d336e441861699b307043304cd7867a04bc22f4cd5867a1172320c6410719334e23c89c2980b0b4c16c886287270e4c6024cd18bce188a667c6050c51139e2a081c109cd119616a833b164e25ea02fc46708ca017a666c38d173f14fc5cf4ccb85d2023c5e884a49993091c0544cb1867632c2663c6150eee1bb43928b2e998b27ec2ab82ed071e189a5c9cb930add280e1f38a03132130262dd8c0897c30fbc0938be0943321a44418a18996304841f78be197c2117a5a0c501168232c24b7c24512dd2c46588838a91a7142428088d28e5b1cb42b84cc38bb633062d1862a997f0a2c3d44ca58a1224b2038c071194932f6145878c872706541c94b97824e0fa45cb4cbb87e628aa65cc81104121f4a5fdc50117f632c265bc2830fb932d62dc85da9967156c3144cb18a0221925cbcb9708b532be2798592995314042f38ca8995b220c34140a1848e0282654cca90c1d028605080409957010416681070c5532a62a2877110ee2982050c0a104b1329e2de87e0994b04240544ca38876180c3154ca1848a066412d40238046032264fc3f3144d24fe5d185a90992065449f85e10727096c1c982ec993b049c2f38c9b87de22da4f5c5e713d526661238998916b22d422c40738486120c26085bb0972158c25a81990c0e13bc2db827f00e600125c7c4c9127e177a44dc2e908522e3c2ca859b11353266294851906190dae1b5806b07a9325e2f484fb0c21125e24b8374992b0f74212845a99270cec22c4b0f88f62c3a10ec22d043a0104648c09b04b9323e04f83a511653236210888a98530f8c6144c8b87ba109422c4c89834e321e34b85cc990b140442bc5c910ae24b2641c55f0c513206133809b019131fe08782c683bb07840ee84a698fb12fc63dc48318f316fc24e4c75828a31d263bc553091212da63ac1370081283e25f8a0e982b30543084c7396220e1a638c697035531be45284aa98db08942c54c6b8bd213fc3084c69825a0b1a633c4c905dd31963868436970b16f45c24c63821e0b32630c501125923e6441886907ce23e44ea4c5f8a96230a387c2130a0e1c3a62ec4c918b70bbc6234c5985d20e3262bc709086931560bf817b0c6d029e08580a68d57023c1748c550716167c2cd82530d5612a262ac6ff0df61ab434482530b3a12a2629c4c51471314616a8b91188930f661e8736989f04b46254c4d86c22f2a625c3e708b5312611d8652988f0d841d18bca988b023c621c2e9142d310604780b6961b192434d8b0d016d30fe28d852d061930f634d81aa987708ec1294c398622230a5e7cbcf13f530de4418692917316f445c4a8989222a2417c4c1b8bd6282460d8612986b185c2cd89be986721bc6004c31899e240a617c3e70c2530b61f3845898570f6c614c5eb0c25309e3098611063e0f6c36c4c258af227144e3875507b60fac2f4886d1841308e397892390d20dc2458c5e70c1e22c44914c21858e0a9c152812f1185307e34d81a6974f13045d34c1d8982240a5e0c20d1781306e44186f697b32f6422c4c198856108c4614c178d121bba5a2c87708422d1260ac5950921304e10289c4982300744394c0f84d221d25fec86d0d362ff2606c9390b0218a43168a558b5e042c12c4105820a041c52a4c0b8b7609a4604c4cf0bb527164e28616980f142430b4c0584d2132449f8ba2980716543074c0185aa23d2256c17709592ffe3158391872209625fec1ad160e0b1c0f28117129d2fee392877712592fe616a837497ef0d6c217854505d2226a5fac2ab17e70ab44614bf18a8e15da5f6c4f717d92fbe0ff870f11862fb62f4861097d715242a188c297d31c6c5e448b7916e184a3b9c7730c252f9e19d892297cb04844454be382ee12aa593cb2706012e5e5cb871497c31dcc30b4bdf87ae0e02542c01b067e2f74542857693c30d541f389e097bb0ba417f4bdb8c1e1dcc22c4bd98c820e1a5ebc545136d26e62a289b897ab0f5c3094a5594aa09625e9c2450332097a5e8cb7f07192f3e2d285d8979b11e45a14bcb87360e5c0858069014d27ce1cd89f30b6a295a326c2e3093900b6328864d00592f2619d845c93a3084c16348b5916a0dc211bc23713a12ef62f78bbc978f0d541c34bc582e21f3a5e1c2f9094a21dc3644b95972a1c7a5e0c12f058d2efe1b08380977b17c44614bbb885229f436382d305f12ee6042839c976f0e1c5dac59b09492ece555825a976317c43114a6b868229aa24bc59b092d) (q (ReplayFast.packedGroup 6 0x16dc0b4825e924f17fc2e085b6909b049c21485cb11fa1d7c3b4877f0e360ab422e8d8f109a249a72cc4290b96284c3af876b0ed20fac1ed877f10da1c6c1558cd1055a152c461812f058e395e029845c9c331f7c3f68e0f0b961da438d876110d202fc7148e571c321ea43f183e9115624941b94e578516384a70cc4290706172c71f87690e3622ac70c87a49cab0ccc22f4cb589a232d2729c7410aa139463a48570982f0d5416a8c171371168634485a09c9f34143f54e4d8e361da26d8c6f510ee0e1c2cd8db10951392e133825516b20962724c7e90fc60ba4511c5c714460e325f9c07b0a9a211c64e87b2924f0aac0298bbd124e230a2a6c7a90fc60ba409385c711361d7c3b4854b0a9a1bd438d8a09024a363c5f94e479c1a20da71fce3f0fc539164958e439446172a48ac91504b9390604f826700eb01d40c6caab031a096a5c4c47905aa2e2424a4e3f8a7a1fba71ec7e10fce38ee16a8b909c7317b44f0463f85aa18fa624c1ef189138de1f389a29c6b38343f04e298fbe03047144e338ebe1bd44954e31855a38be0d78e2d80922902714ce290fe138ae10089a89c5338a41218e0e9c53031c12c4c9b824e326a6c6c201058d201671189ad102210a40ca86f50efe33542cb85f3071236344024e279792389669987169c47099c0ca809f133232840024cd588520654311853f04ae16cc40c4125824a3352710c20d01f9387e08981230c8d387600d81ae9c37116c6c783d90cf938663d489a90402385e3e582891c1d38561958e0a9c2738343f74e118fe2383e15187dc9c1b179c5894e0b85c631f2704c2a319f61f7236bcd310dae188a703c1cd02e5158e26085629c0b16e45344e0382e637862458de09b4b17046d24dfd9bfa18aa700c2eb05f937fe224862c947f180451f4dfd889201026fdc3490466164a6fcc077000937de0a5813b008137d6199830098db131c6364df38c0611143134df1882e0b8a6f7c6cb05f137b613983ab0bc126fe28089be9bd716ec4604de98a7e352a6f3c5f90c512ece0ca8267176537962c48de380ba162a3a2c07b104d15d63a285749bc3066425c4ddf8dfa251a6eec4210c592d2e5a586109a97083c5cd44b39a9612cc4c74ddb80ea00126ecc4c50bc1375e1d58dd70b5217726ebc3ab013e352c2f084b313e5375604f82ef13e5374e2418aab0b6d374618c82f89b9f090c12f4dcd8742251c5df4dcb95520e7a6e3c5bf081a371a6e4c5c30826371e29789069b8b121c2db4dc38aaa0c326e0c06900f936fe10786969b7b19245334bff8b4616a45ff4dbb8c9226226d1c3a71b4536e63158629089236de2ad80409b6b15ec3144daf87ae36ba6d9c0ff016d36c60bb825c9b5f13cc4834dad841231a26d5c557096d36a600e81ac9b4f19b405a4da58812367239ec73d03590df61be849d090a0c326d1c43f072d36863888436814f029c1cb4d9f88be0efc21b49f98c0a09244fc4d9d870224241724d9b90de12426ccc5b916651eae14587aa9b2f16e42ee41bd80ae01740de4d9585161e925c7c2ed171d071e2448607038d364e2dd84cb166536464c984949b1f116c189845c9b1b02146c5c24304b50e4e1348ba30bc216a41c945df84d2177a6c4c12d1379361e1748d0c92e3090c4b8465f8a86197a4e8c12f13a136160bb8d83810a0972458c33b07ce22c26c0c2090a122d326bfc2e9070d35f62f68b409af7141c30b4d79995a1d826bbc50707ea185a6bacc5504a535ce28486109ae3060c5314d6f87ae28ca494c2d50a020dc40cec9290c1d059e0b3819c9adb0a143ee4d6b85aa0d5421482e917220e1a6b4c0850719359e04b825a9acb014c4614d63840231a26b0c12f0cb5357e1f78a128e471c8c2e44d5d89e624b26adc8e1132121e623c82e910f226426acc2071185339e08f88fc99bf19f40fb82070ca532e61388978847b22144964087847a021c12948f191e2339a3eac54519721f5410488e29973151465c88e319be1f4a65cc2c319be32e2471c50511c5355e1d685d891c7238c6734d55874e0bb26a9c0ff016535460cc8bd3017e095a6a7c26519f5353647088649a9709ac4ae418b831603f26a4c6a511e9207e3f5820f0f75206617684bc9027204c40c881f19be205a6a3c501093135161d582ec9a87006c4f24d41842207f453e4d3f8ad2152422f8459025629f234bc5cf0d2e2682472c2d511c934f62d78cb29a7718146594d398b220ca42c54d3785aa125a69ac3e706ed1a8628786a09a6722a42e34d3183d2188a697c017016d1d1e01c87469a5b143c16a8cc694630da451846678cae199c04a4d2b8a1a230a694c50d07d6185a693c5e7192e24b4309850d1a4b0f6c461493d927a12d2691c5250a2e0c32690c26304b1290652081329a3f06bc282898d9326263268ec29d0c5618143ee4d1b850e1f7268cc55705dd345e00e869b12ad071e0e3851b0aa613c268ac5bb15612fbe4bf8ae18b82100c30d4a8584222a12521c52515c114f61f385e70c261dc437a835508521ddc37683710ef61c6c52145378a6e0c2429e4bad84262fba2b1c5bb0ac52b862dd8bac8bef17dc5704bf78be22fda02ac12500a92fc60fe8bf094f308fc53c4b8f84d22e3a49fc269127d2f3e2628bce98fb148c63e4c4982ce067a008c0170022312244ac3f31129344e03480c89a23) (ReplayFast.packedGroup 6 0x6643c98097000900a63f780290f7510ce388843280531fac3f48029102e09ac15187dd110a1e4a4f8c9f1035922162a28a6f110900a601488168ce719cc0594a6f9b0219a2442c5e70f5201fe5928885112500a63f487eb05461f74121836f04b2095c04281770052027c6b487e28053090c12c806900fd00360148013001a29ba732c2b30fb92c5e1aa8b169cc323fc28787770e4a26426adcb990a0a356c3a54e5790d225f25ccc209173139562df84cd0a46219c24e423790ee11e454182370ead26764ce88369c9326743f14b1f91fe143c58f4b1787e62c5c4494e4186aa35fa71fc3df0c2538a6174854517ee15dc2b884a5062a0cfc23f88c29b77354417486210b8e2ed43af4d698a8a2dfa680cd5105d21884637cc6f0b8d01ae035827e993b14044c84b7f85d2285c5bf84aa812b02543f247738252194a04ac61d058635a464e82a30fba0aa43ed82430fde01d43c9809504d209644b780850ee6313c2148d010fc51dce6dd871e812b1fbc1f385e70ee61eec3f783e714661df43bb86490dda1d6c04a866590da2c1a04acc4f08520ab415480fd0cca02544c44e2389961f9a64ecd691939387e72a858e9c2b0cec46c4e0d8a4613342c64dd5840206ba6b4ce0d0fca35a43dd8dd505520a8c3ed87dd04d2090c1448cb504b21f2c3f58085041226244b18c689bab38343f2812d0fda172c3b587610ed21924434871b05461f7414587a907d237526b4ce0d0fca04b46b487a907d219ee596866d0cde19ec43486b901da0ddc16382ab160e002c18e82010c9d227644e87e89c1b01d43c94e0983ca129a6f8c53f0b1937561bb845f05ee02e26cdcc6b1ab135865128e1518f901d603a87f099bf09cc6184c21854e337c6104d49854e31ac6ac8c209a1f05c414a4c9b944a148c64d45a188f216822f1c5e30b822dc44598c3102161134183840319ab0b945df4c9d8fde38343f645e398ce178a64dcdf1093931ce6b487a88e77141419d873a97e7014c22f48bb917622aa5dcc2e918e52ece3b886128917122c12489268fe7100c4a347ab8f561fca5c7c2d51a1e0be243dc24b10f52a1e46587e894831fa42608a86924b0bb45d34911830612ac44782e7177120f60c18a60907708043e548398306334a416c11b1ac101d603a88278fbe205e15487da900b014452047d58dde16546cd4745809e395a2a6c2a905461fca29ec5cd05aa352226ac4a30aed01d603a87f084ab0bf405fc6870ecd01d605f8e2900ea09542a6853d04ce22e426884d48a9b14f470f8811101e099c6188815133a205a12ace29017e01d429e82551c3e099c61888391076153445c84d1107a1f540b58df88a9b208c29e8e1f105a099c6188839133a20ea29ece23171d095603a80bf0a7a099c45c825509a2240a29ec0bf00ea38a470f87e10fc6099c61887e7133a1fa203ac0750fc90956133809f04aa37e203ac0bf04ce20142a680bf04ce38a403a884b0bce1d1471188350a7a33544138783110627ac48847459096249441a84290e8a32743db4745909614f43a2492584ce375203ac54d017e01d471189250fc610a4723492580f6099c64d8bb3010a38244d640758a9a249403a8e3f1c8210a45f94e478f5232743f74e41906e357c3d74e3f9c7e1f8203ac07b0a9a249405f82671c82021403a4e41993610a47244c9b9c8e2082492c0bf04ce38a404f8e4104aa37e43f087a90fde0f9c2f389251935153605f82670a9a201640d8805017e099c40b8e611b1620426a8c2e91aa139861338e291ba9382621486f50efe0e242cb8cd48a9b02fc2a6819504ce38220c6c9990319397e2df87e69b63362c3f148a5914a171a6c5c2e9085235466a885c68a9b35a42a649f384ce362a2a6c0bf04ce38a417789f30fc610a43f6854d0fd135466a8875e9ad30a2c70740bf817e1f924f8c9f10955354637a8d691b61204e2f38b3c89ab0bbc4098d51102102fe05f888109a92f4666982e917a1375e03d87a89207393c3f444d58fc2135472f8e3e89ab02fc1358dd71c5202fc70f826b09aa240c7304e638a7a1f8a26ace29017e387c1358e6309aa16ec2ee4e63899639863f487e10fce35ac3f14e5f817e09ac7148d969c430fa45574e1f85de354613589f3813e27ca05fc7e50fbe1fb405f85cf1c42384c404c7a900f61f8205fce0f0b9e02fc40480770fd2090c6a880049013202414587e10fc610a43b4871b11561ea2404c0bf1c3e01dc1b08aab000a397c1518d511011397e4938e5d89161fa270fc5cf1c1e1f8404f80bf1c520a2c3f48e1f0f5138de106812f11f938863b0888313d61fba70fc7690e361d84434812711560fa4210839906a60dc44cf82cf05aa1fac63e87e6817f02fc3f24e198556387c71082c6817f1f7c05f8e0e9b17027c426caab04b102fe3f68e19093e38a405f8e37013e0bbc45940bf9c3201dc03d80bf1b161f8c4268e1900f6173c3b5886d0f52049c6c68e5b85121f2a6c5c243013e0d846c5800502d2249a72cc479166d38de3f18e590fdd213642687a49c33383c3f68e37017e38a472d8e190fc1396e24f8dd4924b24945154e378fda1f8405f8e370b961da438d87e3085222ac65f4e37813e2d9270cc7e31c6e1fba05fc7df0fda383c70c87e1017e01ec03b87a9000a396c6af87ee9cb7396c42687e29cb717042ff824306c2)))) (q (q (ReplayFast.packedGroup 6 0x283214dc2c30535177e1b089450dfa1eca039c029047a01cc2dd83ad099e177a039ce0f102e00a411e8533075a16ec46082430c3a1eec3f5881f110e2c5c24185b706c20bb403948878c0e18244438d3e962f007412187e918361f2c14387a9023e2c9455ac6b90cde1a5455a4ae38a5a164a506c33d17e908f611e87ee93930804439423d847a1f9a37cca0907b61be2393c45d0e320bfa11ec23d102d138626885d8847b08f401484e116da1fa2270cbfb0b7a1fac60787ba847b14cc3938029169e08f43f487a90a66179c5be87eb15c61f942708b16847b0e8c1b0801d01ca08f43f487eb15c61f947238a0d13912d3e39380290a661f8c3f4801d0bce2df43f58ae30fca04b42148873116e07ec10682ad07d60f6c6938bf50eee13ec23d8b4e96fb140461b8b7c95c716f41d68738847b140411e8b248e4f14cc01480ad093e0bbc3938c4715c614ca4f4cd090fb51c9e29987270051272608f85e713d202dc106866d110636543084727893e0bbc30e8727139216f41d1836116e22a4c18383cd19a9272600e85e70fc60ba43f2812d0852226c4868873116e152c1f5820d17e91c9e24f82ef0bce2f342de83ad0f961c9c45980a31b3a27243d44d9d815a366e072807c9b2b325c6148a9d8a1a2fd2393c01d08a211e41b7861d0fc60ba454e87a908161c9c6ca8d9b0d921dc417f8c9706660fdc23a846b077a04e42274d9b8dea21dc1c384a50a960fda6cac2d30a1a0c4c5444387877e0d6c1c3472785d211e42f3872714660b3c16987710efa0e0437a886d06a62c1c1c3842f1b292a76174801d08f2047c43981fb041a2a741f183f51b2a19ac3488b5d016e06ac0be8b569b2b21dc252854b17e92a7608f801d0bce1c9c51982d90ee21df443b886d0c92334c70c80b702fa2a72270c50f09c1364e1f087ea805300a43f04d81841a28026b4c5450949355625f8de1000912b617486f510ee285c72080850c4212b412e45338a661fb22efc5df102d126e1c0849b0b6d34fe2d686070c12251c1c045338a661e4c44088169a370fd446145338a661f8261bcc37125932f624c81af05ee15e2393c479092a1c9c3094c1b8a8a36024b9c50d09210f861f08e0e8f57065412f43e187c232fc4b940f981f2018c33343e18f560dbc05680e5010503661f080d892e7159c4b94b6d927e1eea46ac8d511112d9e2e787ec8f57159c3d54b2d83ee366a58fc5c31ba5139e27c84e69317150c69f400d85b20032486c3db183522162e08d9c8bc70e8c2f144b3875612ca273c5f509cd04d60d181348f67170c6e6409d875202720f7cd5516d9059e0f781668f5725cc15182a913161eac7078885131614cc4b985c90ece1b3c12182ad055602542288cbd04ce26ac144828b0f4e1ecc10485451219221615187dd0a6602544b9898b0b921dac34d886d055a0aac22888851b29262e15487db0a660a8c4b9898b0fba090c3c9826712e226ac3f187e90b961d9c367875f10ee0ab41558e29058a172c3b5886d058e082472d498b85461f742998973103e17243b5886d14021e4c15682ab0f76090c72d85c90ece1b3c3b0886913160d544d1870307c22fac46184f90ae1262e2e4876b0d361f8c04f898a9487084c500c123058d262e4c5825e931b047c059497392e61fba486c90d11f925ce4b987ea8fa736ec6c28d008f231e444b887d292e70a8c3ee85330b961d844418ca5163619a633487a8921b20142bb4885841e38bc163453380521fb20c5c93f0fd100a6014818b0a3f302c40b43938a66147c186418b8fce062c01487e9127e205a0c5c39303160254014888509a236642dc8c0f121a1f6a442c7eb0a8a356c70b418b872602540c5881687270e4c3f343a786aa25f411b86e8872722141d38029102e0e4c3f443a7910a0e9c40b490d98a21f8a1d3c029012a09a460789ef0b520e9c486423785d21bd45008236921b1f8c5538d10872713441c948858fd61f9c3f785e716411dce08b877283b309cc3c940298f76221404a80290c3a0dbc48681d90fd60a8c5b38cbf0fb9243644280290fce16e470782d50bfe0a2c3d48b2d0cda21a44708377121a125a0ecc5b90996148c6c9886705da12741718309068a290c2c9892503b2380a4acc479040236444ac4885902e0254014818b8b7225ca014c7ef0f7600a4442898d102e062c3d480951a360e9c4658b1e9a3713141768de103161ea415187dd1c0e19a258fc7e705aa2c7c58bc7cb13930a8c68d498d910a00a44e4898c95c71f6c537cd090fc5272626580950fd216ec59987e3003a062c3d489c905461f74334820115c5272636987370efa35745a3498d910a0a8c3ee87e90fce39843e5828703161ea24c2c11f0ce6224a442c029055226143ed888512a9261615480950fb626143c983b304d637624c2c2a30fba179c04a82ef12e6169c3f487930fce0ecc4c78e6105aa1f8c3e58287162e1ea24b9c9730f251c4613585dc8cf70b545be89850d2500a63f780290fd5062e08f83f30cf500a601487ba80ff26345be40298e2200a415187dd0bce01fc3d4818b0a1219a20c5c49f03161f9c24184c1041e179c308877d0d362d3429f801d139212da0c5c501041e179c308877d10da2c1c3bb87250d360aac1548af9003a062c0d6471185521f6c388888584d61e4a388c2a30fba090c014825904ae) (q (ReplayFast.packedGroup 6 0xc6c52547b78c9e1f7430287e5025a0f9c387c871116d193e32787dd0c0a1c3c3ed85eb0bd20a9415387b68f9f17ac2f487ce8f6f24843f1862b011e108449589330dfe039c5d6886d0cfa1eda387c64f0fba1f6c15282a70c0a2484315842112662fb407380d90c221f8c52f86ff10da19f438787b78ee60b1a327c7dd0c0a193c2f485eb0fd618a465185550fb61edc15282a7126e230a3dbc30f06191e4610f84d10b25193e3ee860506de0b0c056879103ca0a9440087ff0c9e0d545158629194632ec1eb85550aae0c343fe8d110ff62554292870504e91e463ee86050c5610843c882a701ee03fc32783550c951e463ee86050fd60b0c05680630f6e25c413a89630c52155c3fb80430f2225543e4c1cf0fcd1e463c888451a121f223dbc7dd0c0a02b4031836f12e2224c309861107ae13cc382c62b08861fdc10f871d0e0a13443db471d8c52156c315844312421fdc10f88530e0a1c7426883b892e3248431584211266258e4a7893780861fda499c7710dea2bea493cd790b95232e21f8847868a103c42348958a4a132c5a348679cb2307c39548478c5a11c42ad88528c630a7c1628355139e0a840b8877d0d3613dc31889c690770ba44fb8e40901704b441d81df1016040c7128c4a907704b447e480b87ce04b4031894f05821ac40ad86b70e2a2fcc63447f78c5618a42218db68fb304b41f387690e36117c3b088830ed621b463480d90c26286c02985e918711f4e3b5876110da220c06c8bed01ce1f3e4618bad16091bf637a8e40819b083c308877d003a03320b8c1710dfa230a3dece43178d1ed600e8bfc8f5b0fc42a647a783c607a40e9869f0e9615c2277c1e30a121df435181d2839713bc0e547a583d215c23c8c9211069193e49087f68a9b144c30b432187e60c8416386b710d2220c499889286430fcc190877d0eee192433f86ed017203b41bb804b000e0c74327432187e6224c30b89330de6192433f80b901da012c00383210c9d137e4c28597112912b647c87151895073e06c8c9711860fc4286861682e32bbc4b18b0682b7220c06c86130c2e28642f4831b0c71039e1f88d7a81b317ac71f40639c1e00a40318b1b01b2018e03187ee81b30aac15680290b961d844418a1307be0fc43348c6b01b204a446140d98052284c1f883df0b961d84441876b10da2cb416340639c1e32fc2ff827b02b6068c01485cb0ec221a43b5867f0c9221b408f898d02e20b1c05c808505520ab4155804b1b26205c12187ab01ce018c32980f90cee036451340e781ce03a40e783d7144a1f9c42e87e882e300a42e5876b0c9221b41f0811f058e02e415682ab009608520adce0f197e0a243dd80290b961dac08f886d10760b1a04ec927161e125203ac3e10fd6383c03a8a9302b62b640b881a3095a03943c980290bfe28946b083d705de0aa43ed824313461f8c1d4809f131e027412f8369189224da0b8c3e10fd612b4072815b152601d416181711a1e0a8c3de41718bfe289420681710f7512b60ad84ad09be1e9c14482a30f59137e145829305461f3a256c4ad005201d422882010b9626c43b5869b055638c2256c15b0f260f8454980750c3a0a8c15484df0ffe12b42a644df89be1ed4145880a89bf16fc2918867095a1ef43d68e55099a099c64d82e30b5e17ec1a289ab175512b62ff828b144a1e94206817185c639520adc7ef00522c6c0ad86691c1d056e0148b1b00ea056c3dd845105560ab410080290b9623f43b5869b1c5d056e0148a930f260a8c15487d302b62f14014879305460aa43e9815b15260f84670824304ce26ac24785cb14261d7c3b083df07e2220c49681710f221f6418284df09591f4e401880d0486099c4b889ab106e1f4c423415b85461f7415487930fb6068c121826712e226ac15582a90052172c509875f0ec20f7c441892d0fc61fa446584ad1a021a3c0ad818895b317f41ff8a2495271f843f38af70051249e1ef8b08812b2c6c3f740758c3a0b0c03a80950f31240e33e8ad90dad23065d7875e8f6303e407445e384121f1a14bc2c3052d00a601487ec8bbf006417f453389921762039c28b0f622c5c72d402980e614cc056861d05460aa43ee85e30052240c5a783610bbe311c17784830917122c493824b000900a6299807305461f742f180ad0c3a0b0c54980290746177c13a8c1d18b5177e1b083a30bfe090c493848305de230420485de952714cc03982a316461f722f1c5ff055218745498b23169e0e8c1b08da50bc609a43ed4b4f8fb61f8413483e1196a1faa591c2a91526240e01487db04d2090c65a89ab12062e143f24a939526396a58bc7bb003a2722549c7bb003a2724145811f0f5129961ed88ca941b022405a4945925a28cc635831f07ed232e28984ff0dbd0336324869b019a02d237ec3df06ae28aa328cdbd0ef901ce03987ec8a3f0b4c28682fd1646184211ec6510dc60d0a039c7ef047a147c03946f98a4a1272039c073005208f429986fd1c1e16ec05682c314ca187437c88cb11830d8412185bb05de22cc54980690c1216dc24380048df3232c37c46fd80e600a411e86fd0a65226e30485b6910f13743d9c47f09491bf61d182ed0dfa130424184b50a7e0e8c2f387e50f761f8c59f8dbd0f151bf61d186f98fca04b43dd87e30fd2007421482e911361be4393854b066a) (ReplayFast.packedGroup 6 0x24ec6dc862b0c521fa421084450aaa0c340d287ed0b961d843b488e10e36116c1eb8b7718021f9a0d2c3490a5200ec3b68791120e1eec20b87a9052a266c71181a482b70d5c1b940f9825a26a42e7896904261dac07c867f02b512b63d8898c864305f453c42db804a1fba039c073004a0c843f187dd004a1fbc49087e50c5610841458e5b0f5222ec6d64073804a12b416d80730fd5056e1f480e880e700943f187dd0b32056c03987ee8b33018c0128321049a1fb43f2812d1b72010c2e588fd0ed6077c115c64904550b6e3f58025095a0c8416187e305b61f743158629088a11242ad8555015a1fbc3f2830d008214a41a4828b0f221ea43dd8275133625543f342db8fc6009425683210fba1f6c01282db0fde1fb43f287bb025a23f41008e5a85b70a9c152802500c6068c3f787ed0fca0b6c096862b0c522b743f388fd088a15542668b7703e6285418642db8b32172c1f282db0c1b2a7c3b04599825a23f42e5876b0ec2192443488e101722af402588c3042a13f469b44ad864224843f143218bf21814406402580c600943f8405f82ee3442012c05f0c0a1794012864f049a1f943ee812d07ce0a7c15086130efa1ddc3bd886d0c921bb438d875b08be278409682c700a602ce33380b280bf017c01287e51c72193c3ee8243004a1f9402f835506421fb43158421189e2e5c389871f0dea21b4495808504b209a43dd8d630cd108ae0db894e834b0d241158ae282b713441348c0f17fe178202fc0250fca0f9c3f1864f049a16640d287eb00be17b414f82a10c261df43bb886d0c921bb44e8875b0cce262202fc7dd004a1f8c2cc81a50fca0f9c0968063095a040c02f82c70d6e220c0ad80d918c912b609684ac834b00943f283e7025a18ac3148db9084211142248555061a06942f688b6834b0d2432786290aae1fa4021853f0c56108401287e5049a313c38a88830e3e1924436871310ee0f9c096806318d222dc30b81df0b2a13cc4a7879101fe1eec05b81a5094d16663f680250fca287c19044ef8fd2155c3174321804a1f94327824d101507be01e8269145a332448a41b781ee354a066c97d17163902044c6fb1c7a1a1c3448894804b193c16180ad004a022430287dd053e0a840f781b7019a1faa0dbc6030c020c342d785c51196211c3f1842108861894722808504be096413c81b7043e34e20f7c9270f51022601285c508a2193c03182c3015a02243f581ef0b961d843b3886911061b3c06c8bed01ce19f438484df0fa62eb421a829f1c8a1f740428b65144e09e43d2860d0641137e07f81031c8907be04487eb004a193c3f1843f0c5e14fc0f785cf0ed61d844368883058e03645f680e70cfa1dcc2e7876b049a018c14f84df0f6a1eea26fc5cf0ece1b3c46985708643278c672861083df1fac16281df04120c8406682a102e319a43ee40cd8fa6173a044c025124218ac31487e30842155c3de82e90fd1009632787ed194600942d785a30b5a179430286010fba0c3414f82a1061e02240f787e309be1eec06684f702e1137e1348c0b1356095c3f387e902ee140443c41ef887e2ccc6d181e38c5a12bc177408999461804186830f0bca16b42d185ab08a21fac0f78c0f068a1eec00e8da30fc60d5465d87a9108e1084312808903c604a411e82c110761fa2160c4c513f5078e00e85af156a0b1a044c1f30402163c018c52d0f950096327824d00c600943f58031023e045c09482c5011217b43ee894f0cd214243d3408980620b1408f80250fd61fb4314853f12421f8c044829f0fba19a42778d72811304a408b864f049a018c4a7808901b22fb407388c281130b14228864f0ef21b3c04487bb0ae2141c318408998161f9c2808b4a806300943f587ed12421f8c327862b0842093403180310b3216542f485eb0bda1f7402f82c70d6a1adc35c86f5110619bc49580e7010a03fc04486391b9e2d94358817704d20b043dd81e316ba1964431405f8fd6077c104832100bd00c601287eb0fda248432786290a7e18ac26f803103be0b1c35b86b9110619bc33a87e7181625d43dd44df92421f8c1aa8cbb004a0a8407f87dd00be342c163405f8fd6082433440318fd610843f18031058e1ad435b86bb0dea220c06c867517da039c3f388c30b760cfc7208a4080631fac109881f04d2302c4b787c90fce1dc443b8b591356095c56487e8804b24843f1862b084218a4651836f0aaa155c18687e9004a047c72086f70df62384343803109e614944c887e6806318a42ab87e912421f8c17487f71946155418687a90062103c1a580ad0e0a0cc43dd82cf0db5009649087e30c9e18a42ab87e91946155418687f70696010c3158421049a018c01285ed00be03fc4a781df058e1bf435a405f8842137c49587a90dfe051c207803110da192423a82c7016e07cc007805e804b18a42ab87e91946155418687f7069624843f183550c5610841b780ad19761ea40a3840f006211d472086ff0dee21b444182c70c2207cc279805f0e0a0092327c64f0f6e1f6c15282a70b961f643f247b78fb6193c14e87dd0c0a24843f1808f10e23912327c91d0c9e1f6c15382a50fba18143db85eb0bd220043f585eb0bd21f9409683e714d6117c38f871510da220c07387ce900318ac314855b08421f9409683e7189e2d5438a87e31106286422486170082))) (q (q (ReplayFast.packedGroup 6 0x31ac3eb429381ee36ca134c7470aa1084e3b5864916c101ae292859280bf1eec3f6806b00be18bc318829305121f743d4811f123a09a4605893f170a231c3f387e90fca1f8c23c82e91bce0cec29f8b931742129428184f503fe084c39a8c1917d118be02f87ed00d618c42dc861d0fd6196429582251216241c5f7858b064e370a035c06b0f750a5e37f8737176d092e13488c680d718c402f806b052e01e467c406b80be02b4143807d0c0a075c125806a8a670e8c2de853318b516661238a5a80bf1eec3f686310b7a017c1348c0f18162e143e5862f0fc9137e4a386f880bf017c3dd4435867628f4314429b87461ce462d405f85361fb426f84350c621f6c02f87cb023e1f8c2cc83ad1b5a1af438d8bc90c97108468e43ad875a1f922ccc5b90bf2244c29984cf0fd21f9c23c864e80bf187401280ad0b321f443fa805f104636646338b68886b10d43d444df85361fb421a87a90fb6192c26f87eb0fc619843358b808cc3023c37a8d1d1276108462c87e88cb313443f5437d9b921874291843717de0df2325c0ad0c6216661d18c5d1225017e6d686b90cde2e0435e871b023e267c1ee8bc901722b4c152805e85370a6c21ac7bb086a1fb42cc86308c5f1fac3f38dad16e61cea2ccc26912de33da2bac6d90bd6309a256c31307ed10d63ed84350516279a21bc5f9144910d63ed87cb086a1fb43f7829d0fba18c425685bd015a0e8c21b44ad8fc6023c14e87dd0c0a18bc25687eb0b321ad435b86bb0a12082437a88830d9e18442cb83890842114c2ba462f811e0a743ee8605025a347431484210aae18bc63587e905d224341c686ff0dea21b43898d8f184118be09686728b3312b43f58cdb0d6d12b66d687ea886f0d8467b8bcb13f20bba21ac025058602b421a87ed0b32043c01284370fba0a743fa880316ea1f343fc84ad08160eb4284820908ea0ccc4e344378fde1f6c3e586050fca009416289210c5214fc3f085bd075a10dc29984d1099e192c3f4808f099e134441f862f0fd5192e419882f11c620c2317cd031ca110d601282c3015a18bc3ee87ed0b321f9431885bd004a0eb421b8533099e10d414e880316ea1ff45a087fa8c5f009416180ad0fda18bc2cc86050c621f9421b84cf0f96082416386bb0d9e2bd4325464f9a3a18a4210853f1995192e1048b9911d215c2318c0250fc118be3f68025058602b426f85998f821f1413a8b8489bf009421a44ad8fea1fe43ff84d1086f16f46ab44358fc2329c3f287eb075a138220bce5f0fdd033621080cc882314044ed859516410f461e885b910810f4642585bb10850db6659804086af1db43f6434990d225f43f3434188422e3216dcc830081069664e87e682d3172c16a88d481f3108472040638c721c3421a4025804a018c3f8407f921214bc63d405f9792006402f407384f2096202fc701086d009603180ad00e60d5416d8169004a1fb402f87e5025a172c47e876110d22a643d487ed0b961da438d875f0dea077c26f87db12fe0b0c3158629084214fc722874508b602144a7865307ae386c03f85a904b2097c13c81951c821fa203fc5f50c362b54279820903822b7423d866080bf01cc16d80250fda05a43ed806312fe02b4315842100be1ea408f85cb0ed61d843de864910d202e4179888880bf25fc31584210c52328c3f682c300be16a42df87e700fe09e412c85cd010a38ca03fc6290a7e0dbc03f87eb0b961d9c367835680ff10443148ca30aaa0c34294871c80bf104429f897f0c362b542748aad061a1f9c29487eb0b961d9c3678b98804b01cc16d81690fb6018c4bf835507060dbc056862b0842017c3f2812d00fe06943d480f9004a021432540f9903e22ec634402580e60b6c056836f070605a43ed805f00fe018c4bf80250eda03e20d2c07305b602b41b7838302d21f6c02f807f0f761f94096806312fe18ac21080250eda06941a0820f058e1ae433789888683379c4bf87eb1276155404487e9061a1014495861b0dee13cc6a68adc834b039403982db015a0dbc1c181690fb6017c03f87bb0fca04b4031897f0c561084012876d034a083c16386b70d721af434f866f0e362d746c7845b08ba0f5c1ec83410516186c3ee8ad509e62ae20d2c08507061fac07cc93b01f102262948417120d01fe13483b71b2d017e03982db02d21f6c031897f0c561084012876d06aa0e0c044807f0f52047c325807305b605a43ed80250eda018c4bf862b08420224042805f0f761fac65181a5147e0c346e3867b0fcd069603982db02d21f6c012876d00c625fc1c1808500be0dbc07ccaab0c5603e412f405f927e09a460587e904ba017c3f3407f8fd6018c4bf862b0886328c6f380ad0822186c2798aad09d21f9c0d2807f0f75069649f81ef0ac102266518de706de24ec60785550fd21eec1868e41003a02220b4c07305b60a743ee808f00c625fc315842114be1bfc324898d197d03e65b7819f000605a42db83d106d901ce3f1806305b625fc039829d053e24843f281a506921fb42e7876b10da36b407c8ad68693018c16d897f124201cc3f281a5025a0a743ed829f004a1db46f3862b0a7e10841a487a907d222ac38f886d0c9219fc4e884ac86930d244ee87ba86af2e6456a4349981609a45d187e70fd2356c56a41a580c625fc49087e5025a09ec01282c30fd6) (ReplayFast.packedGroup 6 0x11440aa441d88a2107220cc45108310eee22883ba876f11441db434f88a20d3a1a6c45106991136228844c88971144225441b88a2106a239c4730fc911b623687e488e311c43f2446f88de1f92235c46b0fc911d623a87e4829b05343f2415182a21f9209cc1390fc904f609e87e4827f04fc3f2443988721f92200c4010fc90ffe1ff87e487fb0ff43f2414f829e1f92233c4670fc90e861d087e487530ea43f24347868e1f921a5c34b0fc911a623487e488c7118c3f2444188821f92221c4430fc910f621e87e4887710ec3f2443f887e1f921a2c3450fc9101e20387e4881f103c3f2440d881a1f92205c40b0fc9050e0a187e4828f051c3f2446188c21f921d7c3af0fc9102620487e487670ecc3f2414982921f9205fc01d05fe02fc2e64a9d898a292c6a285e0953312c412b4a979c8635fa358c5bd0d621762548c33507d6117a535c5cb14261d841ed83eb11060ab4596495b8906130468a895a91970b9c25c40a79196000c0534a698dde1654437849094cb091c6b34935910621a41f9893494c72b340d680170c8d297e1cb8d190c5926362f688591ae522ee4c688bb14b707ac54a4a4b8fd216941604a458d26238472c4a4183d2154251fc3d70c2d263625f8483131928f624185b69473026c01145a186aa168441c4a2f87e61eca0cec3f3033a327a515c1a300bd2486490836511b9287e263822f0a32154c2c54a1d9bee032208ec0b9016a04744e948519cba09142db400f832a2aac428825b001e2aa250ac5bf0a3a241a4eec8770a8a0ba45f189dc941f0cfc3634a0b84ce25c2500cb450dd127ee13788e8939b09bc604499f939a1f9238cc99f0e32257a4f2c01913c927e637a8877162108b61168a1c8a6f073429b49f786c216da4f1c161033d25e6135897883eb1a6c3248ae5003a07d405a49e1885a03dc22d49dd8a8a360c68149db898e065425c40a7814e0e6a4e7c55b0c591f561f382d50a0230d43ea449f893e2a423f4ca690fd126ae67e87e8934b314c3f4498d9b561fa216dc2db0fd101fe03f87e88917122c3f442c185821fa239cc7390fd11eae3d587e8931335543f4498599ba1fa24b8c9ab0fd1258e67f87e892c335843f4495b952e1fa2492c9250fd1158e2b187e892af2e9c3f449439c161fa249fce050fd124f665087e89277250c3f4493798da1fa2499ca3f0fd1243e48787e892432c7c3f444b389661fa240cc8190fd1247649e87e8838f071c3f4491596f21fa2489cc830fd1242e66287e89213127c5d5490594721fa2481cbd30fd123be63b87e891d731f43f448e997461fa2471c9050fd123565e787e891a7283c3f448cb966a1fa245fcb5b0fd122ee52287e891732c2c3f448b794161fa20c9c1930fd122564b087e88337066c3f4418f831e1fa20ccc1990fd115662ac87e8896312c43f4455f8abe1fa22aec55d0fd1154e2a987e8832b06543f444af895e1fa2260c4c10fd1131e26387e88987130c3f444c989921fa226bc49f09ad067e24f819e8ac3127c2b041a1893e068225ec4bd0fd112ee25d87e8896f12dc3f444b989721fa225ac4b50fd1155e2ab87e8891312243f4448389061fa22b2c49f0ac9134e24f84d285df127c177485190a21fa225fc4bf0fd1131626287e889b3127c26c488d917e1fa23eac2d507ce24a43ea8370911309bc43a4887845e13342c9415b87be056a429c6b71491212e08580228f6f21b43db82c6908f0d8c44248458bda35ca1c2c38512d921064d28388907f012417f483b97d62cfa0f7c03f03dd09ce1398c0890632e544cf482387ce23ea061cdf7018623b2406cbeb0cb215c2405c509182520061078c688ffb098411782cd12a237dc69e8a2e8ff707040e947f98b76132c55847f784e222e23d3c76111061dac43687a68feb17ac1ed860e8fb314243ac47d7823a34ba32ecc6b120511f633d8a6c82f711f40bd81bf0cb91f4e1f488f68fa302144b647cf8a1e216a3e6c50f182912b632f886080eb009403a44578b921d9c3678761110614245f6885b0c2e15e42f58457095907d63a781f48f930cf422c47c58c26299430847b78d36069c0d780f703ca38b232fc8e11106178a248c501092100560c182e91772270c50484ab08561674240847f04a607a4048801486d317cc0e0865e81330da404c839a8f6b0fbc60340159a86230c32983350c66005417f47b39cb2143c4754495980a1252049c25301fe024a3d8c2810fb91e9e15282a70f4b2fb46148d7711862eb4500431d8a22075418e84988a8f151c0c084aa8f2308440d6477b911a0e023bcc3f316511dce23c82d51b22255a3a3c019025602da38ecc3d19a51bf61aa86fc86fb16e4265837d1bd50e3e1c782ec8e0b08e41588d748e0317b469646fd87ce2e2237cca191bdd1b6e10881fd11851afe2f484fb0c1d1af630385b680fb000c03e46bb88520e3218fc0f71c590c163088613063e221c18245338ae215e42a388048497092c29946b78a821eca35ac127058d1ac61d182ec8cf723bc4be467390ee1dfc5318bd7158a05dc173842119d1198643b86a90a8a060c44746598c46077c5de464f87de2842318c12d07de1afc63481df0b961d843b488830e3630a430b861317ca117c18a85e902063592317c5c90ec2220c3b5886d0bce36046148a9d10b5178e287895a8a0708042f144f5992e)) (q (ReplayFast.packedGroup 6 0x2492588c265059a303449c8443198527fe1748387071635fc33e808d18ad275e1b08b1a91eb27fc3a544539c76390421086270a7e2f0c252845318451cc647a8e408df3060c28085e71ae232a443b873107ae1d243c28b1081230ba41f386f905ae0b440488bb28ac318ac31685af0c0215840f8825681231bd443b89f9141212a404889d6908f100c2fe8846951336bc544404798c21dc43be87770d461c940234a658c5218b4301844a943b2b6416649f3814626761d088b292df0c2c2b0495d995e331a0a8c151059925261668149053123d62108472821304241ea48dd9cba0012415c94911b91ff620484748e7723c43f544d38e062b4403143b58a022f846eb42679c96025c002826712dd087667b87a883731f8403a87f0836b27cc3f141b3821e2f220d8c2d513061bbc43788f4831b376c3d441658b92281439d40bd82ca02f40d9416584ce06c40b2809f031905960dc81b5012e001450580c302ca08740dc81b5012e05b41b780810dd60a444ce8842843b06c41338c9111ce2cd20dcc1b104ce3244473816506de030c2e283b5166906c60c88df704ce06c4166416582ca1f846fc826702c2087448b41b584ce28720b2c1b51676299406181b5037217145058267000a05940b6895d09a620843fe882b1b162cd2532c26714c92cee03b8b3b000a030c50585c502da134c3fe87f09677282c1778c8f0fc62cec0dc826716692cee0618a0b04ce362a50ec8ed1439030e3f68b3b01362e0c0618b8a97072cec5c680bb17052e3605e8b3a9717239c1164b3b96761fb20d9c2670366097259dc8ed1bee08b40dc8b3a970b1fac26687e69707099c1668c8111cd2e061f7861694172aac50546a58b8e1a945364b7d955622fa18dc31b062a0be25bdc14d027a01025bcc36500092dd61b7897f00fa2a4a5b9c0f102a52dbe210846e96db113c2384b69868a11c25b0c7e508e112ee54a84ba96b70d74048838893d72d243f782a90fbe0acc3ee89eb0b952d5614187a893d71d84441828313d61ea25a7c2830fbd2d2e53987de96930acc1548b42968f05dc1288ba909751f1e26184bf0f8d093e2cf824f07112d1603e8a2496871f745a0c2850fbd2cfe14287ee83d7098c0a783b3059a269c2ee80410b5207ac12b4b35829e0b32599c20d16911e0631c8780965f18e43864b2b86aa0ba45c74b29841e2dea4c9ce5913262ce252bc261032a33ea44ec4c111391e4600b8790945b28b452b45698a1e185a24bc8e110d2140424b404d85d211e416a875f0ec21da437a887711c21b447208a1719a612944c8804d05f204040f384e30ad209a2591c86911c22cba590c67d1ca52c7e2e084090c352c6e21f8aa1072d23062e682e911810a560e68294962f17243b5886d005d2c462a28ac50ade1084199846a828f051c0204b0b893a0c942c44b09887613ba350c40d0c350f2e0e08268808f179c282820516562d0c3508ac115f20c7424c8b4d0b36011c15a800b056e2fac01680cf07c618841e540d396c62a62067c0cf01a6218a582c5ed10b52bee2e48d330ed61d843a6869b11c214141028cbc95c70bb425a427d84fa163a56cc13f02a2010252cca590c452b563d385c895a70a94461417382e62892545c50f10b929c601e834e90b321644f64a39887e18aa50acaa105d927c61ff8961881a0c32303c07d12c1058e24185530a2e181c27881c71376058c00249a7807628e244ac05708e507260e484f08fcb054409f87e48d8729c44af44578d861b62017c2c701ee14243b0876711061b3c2b8845703d21e92003c007062e00ba31bc509149918660c08c18865737242048a1508d610ec186401385d20cec36886dd17ba0e2c1c6801306ba10ac31b40cb912a249203ec97f02e61714014823500fa1f840b985c512fe00a43ef828f0bfe05cc3ee85c512fe00a430c807d0bfa17ec2d785ab0b7e182c18687df0f961eec14887a913e231e44d3832b04e2032a4f8c5c500521f7c26584c10fd608144f8879304e232e42ee8e4f076527c62a285c500521f7c00e82b30fb609944f88a8b133d27c63f1825705d205dc4f84989954224924b1c1f50fbd05ce4b181730fbd258e4bf807d03eb01d43f0417382e61fb2065c2cb019505ce4b185ff0fba25fc55c81a3051e16bc4bf85ff0fba01f43f087cb05221ea42e7876b0ebe1d8431e89bb03ea1e4c56986f504c626240b0817283eb1a6c324801d016a06ac0fa808502ee097c3ed498984b6257404282ed13121f8a569c7eb120208143c98c8902ee0acc3ed826304ad2b361a2847492c7258c3dd4989988626224ddc00302e5258e48d87ed12fe258c0b680050bfe1f742e6875f15721fac130894913ba16643f149638c3216ac266822f137631e24a4c963032a26641764901840a1a5a11ac7df139a1fb20ddc03f046901f64bf85ff00fa030670787de80fb16fc2fd85fd128e246c2098949037625fc2ff85af05220a3c3ee817302c201f448080c1159906ee2fd85fd128e16ac0dd861918f106ee0b681b5037625fc2ff85af0fba00140348acd84b62ae615987da956b2e0c2e646eb87ce1baa554c3a9149d2a7e1a2840708d5016e237805b08d522ee2358475020e05443f2c041127215642c847238a021c8a3e7c4bf1175137e2f387ce88a30c1c26f422d84ca0b320a5c14b04590ed622883b482ab) (ReplayFast.packedGroup 6 0x1fc42ec85dd04e207643ef87bb16c6207c499869d0fde140414e87dd0c0a178c314862b0a7e15c43a588830c8e2dec221843b00820c341a38a3f08e9191e3f785010676191a34ec7f1126602b42ee81d90f7609c43ef8de712fe14fc2af862b0d3a1b066a5875510da0a7416387dd024e32fa34ecb7b088610ec020830d068e103423a468f8fbe09c42ee468d8402219a323c5670fb6207c612461f866611d22f8cd7d0fb9178e314853f0abe1cb441e40118306094c15c82bb002202d22dec5ad0bca1dea2a8c60f07e61ea20cbcca7004a1f7c13285bb0b4e16a417882ef072e0e6c2f0844101462d8c49c8257143a065c00244578f26007465385bb0fce1dcc3c985bb0fce329c2e28357098a12a422b84f58baa0bc455044a9803a0b543f184a386aa023c5984457849a00740d182d5014e0b9c1ba8a5c814f169c2d280a686eb1b2c43488e105ba02741ba438d85e209bc3dd83c30f5209c43c982650fb617141ab8ca70b761f9c3ea87eb0b46238c14689930f950bc62e28357194e16ec3f387d50fd616f42d185a505e21eec4f784d1078e115c1c643c58bce0f9c69642f18b8a0d5c65383e705e20f143d444578b8a0d5c65385bb0fce1f543f585a3045e0f1c659895119550e361db838d12150f1e2e283570fe2179c65385bb0fce1f543f583e705aa16f42d482c304de27bc1e384570f260edc126818b145a11e402184a3051a1ea44c18b190dd21bcc43b864917a606dc15e44a39a5a1f2a22bc5c506ae329c2dd87e70fe20f9c3ed8a330eee1bb44c184278f520fee1418e64878f17141ab87f1194e16ec3f387d50fd613446f68e62878b17141ab8ca70b761f9c1e288130fe10f162e28357194e16ec3f387d50fd6266c3c98a9d194e16ec3f383e7028d0f0e2dd87e7194e09c44cd8792871b16ec3f38ca715420f9c17881b183621ea2178c5bb0fce329c07282830fba1c0435342df8a0a33aa0e8c2e908f20b545448b2a838b2d0c3f741b588ae0b7a0acc2e91afe0e341ad808d118503f61ad8d7e80eb246c58f404d81fa17343af88770ec2238402687e105d211e4252853f005a23c43f588fd03e6219454584f30fde10242e0861b0b1e0d1448d404d86de01d402640fd8a7a00b42e4876b10da19246c688fd041203f40ac87e282cb0e8444b4159805a1f8417783a1157e22ca07ec2ef02b203f40b287e3075210fc1cb81898b5a28e20b2c7db05521fc207ec7950f321e6c07e879f05520d843d1843f14bd05660ac81b50f2505663e1878f191e1f0207ec79907421e6a016c18903ee00b409385c70ed621b46c688f305a61da438d876111c21d7c43b816508f203f40e282ad0206117417884a510ca13f433e8741148103f62e387690e361d7c43b847902ba03f40ac41c58b8e23cc0c481f7040e0b4c3b088e117c2230a0c4c9a90059056617884a4805b171c01684790ebe21dc5e9402d91e60b4c16a84790b8e1d7c43b87690e361d8444188e1005a1294178815917ae117c0ae85e307f61c1c5f0863882b3171c479875f10ee11e401684a505e20b4c3b4871b02b21a3434788ff0dbe057408d812f0c8d05765f5845e82b3171c3b4871b08f21d7c43b88f305aa0b4c5f1802d094a0bc40ae876b0d360bcc6ea84a705b21d8447081590eae06245f0867c82bb1b040ae867d0bd217bc1fd845f08b2046c4168da083130f141e0845882b3056411d818882bb0f1c1e1845882af10945d8402d91e60b6416985c70ebe21dc3b4871b0ec223843b5869b0d4605940ab8ac10402069c0d784a302fa006c17b8bcd08ba046c5eb8269005a1a7415181c482af05942e388f305a60b643af87690e361dac35184f50606109c08d812f17ae09a4016869d084a17c416282a310ee11e40e281d102ba055c3ab8a8307820bc422c442791e6059407ec5c70ed21c6c5f9830308f21d7c43b80fd0d1a109c13486210c3e0aa422d845d07820bc43ab8a8302b212a2213c5c70ed21c6c3af887708f2109c5f4845b08ba0f0c1e082f10eae056454140fd8e8603f42a84bf399ae0cf45f5c3bf08b92fa608182a708ba0bc42544bd7823604bc32944f582ca171c3b0888311e60b4c27a82d50ed21c6c5eb88ff89fa217227ac1cd091e143c47f87f509ea2c825f1c5c70ec2238472c85c70ec223840b2875f0dea1da438d847910ee23cc16a82d305d212945048cd303ce2f5c5f0c4fd10c92f5e33e86390e821c1c2a883fb19ae2fd25e9c1e91c112f3e0f28188979b11e454184a503ce29f42a882690e82109c33e4bcb8aaa18a21bbc18b0fb5051e16a837718661bba09cc139028d2f165bd84749787378c1a7492f841624ba5dfc50b0add2ece4f587da975f0a443ef4bad867e15e25d5cabd10c52ea609089de91ef0fbc47b4ba7880e0e025d1c5eb07b628425c1c11311852c0e29f8b0288ab1154461854b19a1121e1d08b828493121c12485b69743108454b4973887e0bb204ec59b06b225cc04e48a78306229a35ec07d0d792e5e1228dc4972b239c50e4b93939e2b642384a6182ee29840ca4b8f87422efa254c4a50952079c0c44a3d83be00741068293129d1af62df8a3c8913122435e4b8d918e0e8c1b0826517951ac626286b112092e2e21a8755100321b4400446587d211925c1c14908162efc66a832508e927be13789ee9677068c492c3831a12))))) (q (q (q (ReplayFast.packedGroup 6 0x8a43e544118e72155c46a85a312e6189a0c4c2650fb61e4c1778d090fc6062458d4033803a329c3f085d90e7211e417789d70fc6342417487db16d61f7c1e787cb00661804301830d068a2a7c29684430c4a09f2019c411179610d41868407068a2a7c22186290a7e156c25280410e6a00cc36889af066110d621d862a882315ec313843b187d0f3e5228dd4863b1fbc2fc831d091e05ec1e787e1075a2c7c4238c98879f1fbc18e817b0eda00943ef82650fb60df439c83cb803a1dca1becaa1142a1f8c68489a4863b17e42b387e715ba132c6f5837d086e1f8401287df05920a4431583cf0b261184193841885831db42e282c10f76233c43a42c18fde17e416087df05f61f9c6f5895506fa238c31483ab04d61f8429f87e30fb60ba40c184ab0e6a1b743258e4085f7123c061811d07620eac6a287e10fc626941aa82d508f20ba422942c18fde1db44da8cb904e21f843f18955127e0d543f3811d05221ea41f48b8882f71fbc3b681d30f7600740bd87e1004a1f7c4c386cb14ba0b9c4d2823b980207ae39486f1130629ca0e9c5c51112070651587de82f71fbc2fc876d091e05ec3ef81d30382075620989f483a71ac42fc861d108e2fbc1d187e31a121f6c6da8ab082f71db43588479003a159c3f785f90c3a123c096817b0382211c5f783a309e614ac3f187cb1a120ba41008dd50d221a4c34c89950e3a21dc34f86d1011a060425281d313ca0f2c4a741c197960c320d7c7bb025a1fac40f8b29086905ee2e280290fe2104c4838535029b27243e5400b891e1db43f785c50ace002c3ef80290fe225fc08e8793004a28ac3f087bb075a211c2048b1f0bb22d8c499830d065211d40878996823b0ecc061400b80160eb43f08aa10fc60d543f78bf901a71bbc4378a6d19d5002e161848f0eda1fbc0618b6b0f261f6c08e82850fba0a3c00580d30f75002e00e823908121f2c5d78505040a1ea40d786910d261aa40bd869f11c20abc18e8a7503a6075424c81c100160b3c06789d307021c141a98654823b1fbc3f0848f01861e4c14787cb023a1eec00e82051a3d04763f780d384de365a068c0c301a61eec2e280290fbe2dac0f585490fce14043ed85e700521f7c3c9862104760474335866d0ce21bd447088830c862be4307814d07ae034416782d50fc22e3c1c087e306a60e22068c7e70f2608ec31080d109221f8c2cd83888477007416c8d470e561ca434d86d115ce15b4180411d8a921f9c28085e70f2600743ed87df04760b3c16a87e1140e1f8c2438b8f0f520f5c30787770e4a2be408e423b8fb61e4c00e87df01a208c650387e281a31f9c28080d113fa1b2a068c3830fb60aec2a185490fce140437c85e70f26007411887e1189a121c17387a905f60cfc19b856d15e2230c11d83e30c1e1df43bb869b0e4a06b4248876f18aa166c06880668463007452e8a0f060107ae3ed80290fbe0acc3ee87e70a022d340ecc20502750536128879114ee274a069c5c500521f7c13785dc8187076438885a30fce171406187df00521fc406985e310e2106a069c1d901861f7c3f38ca70b4e034c177898f1c91034e2e2826704d6178465383570b4e16a426284b312761fac40f87e3029a14041aa864707ae11d419985790c7e1d2a061c1d904d617842d185a90b8a030c178814f03d618a458880d283d7076413582f10b8a030c0f585e10fce1fc41188b6304662cd2118c5c506ae179c06187bb04d60bc42f08ca70b4e16a426284b30c3e1fac3f187dd0c8e011c39f41d98fce17143ed81d90b460d5c65382d508221f7c13882f1029e178416087eb0a02154426485f10c3e1f7458e8501029e0b543bb82b30fe218541eb846f087e08c43f1461f8f761fac280814f05021f2c53687250eee1d3430787d907ae187a2f8c50105aa16542f384910fe21c943a6862916060b322a8c7e70fd614040a7827116c6264439287770aa2179c2d0c7f10c560b3422188e68aa314042f882830aa10b0620887df04e20bc42f08ca705aa17141ab85a7098a1684160828105061fc43e587a90bce28ba2d0c7db0bc213144f787bb05de1f742f682390b421f8c58d84ef85661fc2208c4ef0b8a00a43f88ca705aa0d5c2d182c10fd61bb420887e28ddb1714014868d94721fc2118c97d0a0208c2323c35505aa0dc453489288583329c2d185a51982108421f84430fc60bb41b6835505820d2c0a68d7f08ea1bdc1eb892289df171401487f1194e0b541ab85a70b461f541f387eb0bc6106c21084ef0c4e0bbc23c853f072e1f8c1748355184612922f1c5c506ae329c3ee85ed1679106e2e28357194e00a43f887d50fd60f9c16a85a314321c5445587a9050e1f2c2878a0311c50ed619d83b482770a043e5403b807604ec42541d98fb61f9c0ec87390bc61fc42ec84e10bba1eec13887df0c8e279c30286290afe156c2aa86050c5214fc41e81830fde1a343e58669050e106c5e2872f11061cdc43683ef17820a9c30b8c9718520a94695441b8c5214fc41e87350dba1cbc441873710da18ac21087ef079e0c34187841b0fc2101c5e082a70d3b325c6148ad288370dbc720841b0d1f28e43f146478fe213843dd85d90fce1ce46f3857b0aaa241c1e7830d053a104c3ee87e11cb60b544ac45e38b8a178a0ecc5c503b2178e014868e83b31f9c3f587db015a) (q (ReplayFast.packedGroup 6 0x1d243a5874d0dea21dc47086cd02721f8412587e317ba0ba466980191a1a1adc25281e705a630640ac41398faa33cc4c841178272045c3f380330fd6031c19d814d82f605343f7417b8a02107a0a6c5f905be2bd42b941398eaa1a6c4d0411780661fac0d180c7022e1d34366895f05ce256c01987eb022e1d34366895f0ea61c6c3a58883018e0cec17487e307461f8409c87ef07ce1164210862b0bca184a09ccacf0ea9045e01987eb02722e7400e80330fd6053444e811702ee0b9c36181ac829b031c05683b70fc200cc3f5833b029a1f6c0c18da90d321c6c6f3862d0fde1084616414d84ca18a42b085af072104e606380330fd60e8c3f182ed173614fc08b8d090fb609943148a6514aa158208bc483098212d2063c0330fd617143ef802514561f843dd881f018e121c1d687e305da007409c87e7022e053209cc7bb02721faa0a6c483098212d425c853f02ee1cf46a54117867600745ee88010da5031e01987df0b8a28ac40f87bb004a1f8465380ad0fd617642ee8275018e1304177814d13ae1f8c08b85ad0c02180c1868947174d045e17487eb029a00943f0843502521fbc08b8c110fba047c1218ccf0f5219a4315853f08161424210849b0ae20d4c4a94129955a2c7a08bc2e9003a00943f0829f1822043c08f8129022e1ea4205846f08ea10841998bdd0d921b3437a88770e9a35fc35b857906b6141c461414d804a1f840968b8b0b5a1804301894717be20c2063c5c50fbe28ac3dd80330fd61f9c0638139835e18142fc87dd117a1fba063c0330b8a1f7c5158025194e17645b187e70fd6207c3f0800b0a0224cc06385e50c060c3433a89c7080e1df4199886d18fe11d2063c0330b8a1f7c5158025194e17645b187eb0fce207c00589330a021eec3f0862b086a18a4221830d0a7e157c16d8407068e15c423a8755027221b459287a8806717140638deb01861e4c01989ef038100ce0638deb01861e4c3dd80330bba17842d185a7194e131401282ef0fbe0e346598b1b15b21f8c58889e8806705340638deb01861e4c3f3803302f6329c1c680250fbd05ee0638deb018605343f380330f261eec00e873902f61f7c13a83cf0f96062414083eb03a50a063ef824d0c3a0a043ee82870c561ea42108be50e3e21b43248a3d18d10a0609685ed0e1d074e0638deb0fce030c3c9801d029a00cc39c817b0fbe04b40c48281079e1f2c1ed83ef0f520a1c3ee82a1053e074a140c043067a36e417487e283a7230c3288c968313179430286010c061f74186830f14ce19b433788830d72184c64b829f05422f04692417b818e1ce46f580c30fce1e4c00e82650fb634243f18155853606220a6c0c71bd6030c3c987ef0eda365c270831d0f75031e06389550fce05343ef81550fde0b042fc8cb50f2632cc3dd817b15b20df458887da82ab031c0a687df03a625543f3847905f61e4c0aa8ca70fc2176c43a83ad07461eec3f18d0905d21f6c60682cd020a299429f855b094a31d439787a911c2220c72c87cb050227b43ee415585f61e4c063814d0fbe074c4aa87e708361f8c27a8aa10bb621d41f384b3059a124401e803f196605542f280e50f661a9a259c9390b0237fa248c7bb059a31d44cd87a888370dbc17d814d0fbe031c1c183b708361eec4e5822f1966287220dc36f05f60e0c1db80c7029a1f7c0e989550fce0b543c98d0917221f6c7208b110842273c56c42fb818e25540e987e707620eac1d987e10dfa1f8a0e9c7e9098a16942d1890a829b031c243814d05da292a0a6c0c7090e1f8c4aa87e70b8a11e4174814d0f7621d451585a306ae329c3c9835505aa0ecc2f183e7083628041b8414d818e25543f384870fc60ba40a68793004a1f841d6817b096604b400e82e908f2124468487db003a0ba42d785e50c0a1f74486851f03a621dc5538a8283a71dc414f82a1192e230a0a6c0c712aa1f9c16083b107660bec3f085e51679031e0a680c70f2505360e987df090e1f8c2eb85c5004a017c3f0831d075a1ac4174814d0967279433286d2829b1f7c09685c500be00943f086b105d200740a684b30a7e132c296859306660bfc36486cd10ee1c5c25284ab152211fc30c452d8fbe07cc43944cb85d236f414b44b38b120ccc6ee8726829b053400e82e9025a14b4293851b061a1f9c3018479067a1246248871d151e05f40c082d916ad124605b866b0dea33345da433d867a21c4393414d803a04b40a6448787460eac208c7e105c700943c941d38baa222413287bb03a61f9c20882e30aae1f3c6f98d2285c7175444487bb04e21e4c13287db06fa0c7420883a30fc20f9c0e987e70bae0bbc24384910a4a0b8a248c2cf030600743f084910fba08e42598db90b5616b43268b0b16721894348839f0d5228d2259c2331bca164c29f8333164e0c042cd88a70d9112463028d3b1bfa37ec17144879282121c24e84770b562ce45a88690890f14941868603088a18aa208c2650fb609c43c985d511121eec3f184111a121ac2208c2710f2609943ed85d511121eec1db837c83a7175c0e98557120a0e3c31641d384e21e4c00e82650fb634243f183a303131dcc3f040338f2600cc2ea83ad0bae2a8450a81d30fc21f8c48287bb004a34243ef82650fb500ce3c985c500661eec02f89ef0fbd00ce2088793006600940c487de88a7) (ReplayFast.packedGroup 6 0x60c06381050fde0a743ee86050c56108421f87e305d2034c34887491a0e0ba40c182a7054a18a4329853f095615dc2b88735066e13dc36e80fd0cf9041606380f900261e4c06185bb0e221f6c13987bb030600cc08287e10272108421f87e305d2390437d8de70d1214fc25541398bf218aa082c5f91b921024195812906a210ec02d40c7818e17e457a80330fd602443ef80130f26031c07c80c304e6207c2dd87bb0e221b043ed40f980661fac009879301221f7c24383b107661f8c3f0833b018e0d5417485b90bf2041413987bb103e03e437a88771c8228242a386b7084210ac313853f1a962a143a588c310d21c0a082c7e103a21f9a07cc5f90e9203e46d7841e818f02443ef80130f2600cc17780c7194e1f841d888811366030c3ed87bb103e0a740c187dd0c0a04143f182e901a622b2082c09906c2092400240c780661fac19d87ef01221f7c009879307ce1f543f385bb04e61eec40f80c70fc625e43ed829d0fba1814314853f1a961d4c68e871b148d03e619d87130e9211645cf8d4a81a721dc57a84aa818f1fbc1f387eb06760d541748bd9084218ac19d83550fde0f9c1748bd9084610ac30286010c061f741868823138a0c3c3b8877709ee21dc366867d0a8e350c329409180261e4c01987eb04e226d43f080c7139a16ec44687bb0bba32e41d987e306760d5417480d30bca17e43f783e717b210842b087db03060242069c0130f2609c4063888d0b7632e43f182e9136a1f841aa80330fd617741d9833b01a61fbc1f3887117b1034e009879304e2031c44685bb19721f8c17485dd076626d43f08bdb068218aa063c0130f2626d43f080330fd61f9c061811d07561f8c3ea82d506aa1fbc5ed80d306e1004e01987eb015a031c00980f90fc6041419d838d0bba09bc3dd801d029a05ec3f081930fce0b5418086cb11c204e20c9c0c7002603e43f18105071a05345b585dd04de1eec3ed8a8716721a640c9842116a5064e05680c7002603e43f18105071a05340bd87e10bba09bc3dd80330fd60cec4b2871b12ee1ea41488c2d0fdd05ee5b58c46829b004c0638105071a177413787bb003a17645b587db00661fac19d80f90fc60b9c177895f150e12bc36986cb0d9a1f9c6f9864911c2220c3a68b010c5217e430087ef061a1f54280817b061e1f843fa856f042207f42de88c3059e138a09cc01d14da04e2082c0f90fc610fc31580f90fc610fc00985a30b5a17640f18b1a81f3004c06380330fd603e465387e116d617743ed826f011e1eec00e8d09150e1f9c0828501029a0694205814908ea11bc21d8da71106064c30085bd064a0c320d2c01d011e069405a4193922624cc3158193088610ec0208347061906962808d09003a023c335866d0ce21bd447088830d0e069418082cf0b7a18ac0c9842108c60e241a98380834b1ea42808333067e0cdc0c985e50c0a16f43ee82cf05620abc58a861507c6230a0c9c933122618ac56c843b08ea062e203830c829b1f9c08bc33b0a0232c435387d90cbe1d2a082c013018e03e46538b6b0fb6177413787bb1a122a1c3f3801d011e1f8401987eb0fde002c2fc8847052218a43d4855d02420c3405b84130cd6221437a862b06a62aea07cc013018e0d5407c87db011e053454387e705aa045c13781050f75045e009814d150e1f9c07c87db0bc2132408b87ba829b03e43ed80c71a1231143dd86f7139a0d2207cc013018e00cc3f585c516d609942d485a30b760d5c2f082570c521f9c280817710f212c2009c0c700661fac00983ad15421f843f1814d0fb6099407c85bb111a1584210846708c2110c21d8e41045a1bdc4e0886911061f2c0c587ef155a241a0c5cc9f0f52062614188450fb903e6063814d0fb609940098aa10fc60eb43f080330fce395c37b86cb01f21eec00e8a5d05d20624316862b198616bc54c4189818e05343ed801315421f8c01987eb075a1f843f38467088608b44e0847d0f9503e60c580f909d905360098aa10fc6031c01987eb03121f9c0a6800a831309344e68b3b0f7505360098aa10fc60eb43f080c700661fac0a68d09188a1eec37b89cd11c206920a6c0c700262a843f1824d075a1f8450a814d0f76255c08b87e6829b27ec264826f0b4a330c0c984431729045e16a808f06aa041600e8b308027031c01987eb022e004c3f389cd0f76081435380330fd6004c3f380c7022e27343dd82050f960a3c3f7833b024223dc1f787150e32220c173810505d21f8c1d187e10d061ec2082c9cd12b5004e08b80c7071a00cc3f5833b002627ec3dd82050f96041429f828d0f52053414787ee829b140447b8a9b0add04e623286a6820b00cc3f58117018e0e3400989fb0f7608143e5801d020a0e8c3f087d508ca2abc3f74105822e031c0f982ed123a175c0a68a64802700cc247811703e6031c1c6847902721f841d187e305d2004c39a84a50a7e04143dd8b6310722ac43ed41058fc6031c01987eb04de04143ed8c63011e37743208bc8829b18b408382cc820b08b40828a6480271f8c17480c7015a00cc3f586d112be1eec13780130fb607bc2b0822d020a29944b7844a80270ba436889e50d56023c0c28187002504e606380330fd61f5409c81eb0fdd045e06380330fd60cec08b87bb139a1f9c0a680c7139a1f9c1c689fb08f200cc3f5833b015a))) (q (q (ReplayFast.packedGroup 6 0x26d43f08b7f1c82021421080c9112a008a01dc56700261fc40238793014e393c1d580c319be011c3c980130fe2159c0538e4f0756030c17780990b8a00a43ef827100221eec04587e116e20d84647803b0fb6113400283d304923992045c0470f26004c3f88567014e393c1d5854505de022c2f3833b07ce2324210839706a622c428384f71a8223d45cd40a78116171400987f100521f7c023879304e2223443f87e70faa1f82045c5c500261fc401487df008e1e4c13880110fde32e468280f9111a21fc3dd87e70fc22394675404780261fc42e280290fbe022c3d4891900261fc405385f301161ea402387e10b8a00a43ef83e701a6183c44180470fc2004c3f880a70b8a00a43ef808b0f52032c3dd87d50fce034c137874b17ce0acc41587da81a7142433c40cb80261fc405385f3008e1f8419d8567003a03f41f387d50fce041417385630a8a232408b830105a20b5c06587150e9623145f38bf101a5032e1f3833b0a8a2324212842d10d2220c3ad860f09ee1b6c431817d0195045e1f385f30d961b344418717056a2bfc30788c501a504161f3895f0e321b2c366811911061c5c3a68aff0c1e324c27b898b084a1b6c5cd40fd81161ea42e280130fe200a448c87de814f029c3ee40d389ee29f2065c3e70bce00740d686930d321a54441871b0e9a2bfc307898b1735029e2e280130fe200a43ef8b550117011c3f080130fe20cec2e280290b0a23643dd82350fcd011e00987f1067600442e280290fbe022c3f18d050852029c3ed826513f61eec00e80470fde2ebc3d4812108ba1c7c324869b016e0214540825c808f032c3ee80110b8a004c3f880290fbe022c68280a70fb627ec3dd8265111a1f9c5dd804719d9032e00885c500261fc401487df0116341405387db13f61eec132888d0fce0a1408b87ee814f022c3f180130fe2023c15980a70fb9022e06583610746004c3f8833b0022171401487df010a0e64459842105ce0bbc5b589fb150e1f6c3dd87e7011600744af87270d9a048409582b30e2e1ea43ee8c93051622bc3f740cb8746004c3f880110b8a00a43ef88c716d609bc3dd801d016a0e8c05686710d0e257c1738c4c814f004c3f8833b049a00442e280290fbe1f8c1768d05085227ec15d87bb12ae00743f380a70cd619c433786f50efe1a1c38b838906022f242cb835b05a604ac41d40a78022171400987f100521f7c4fd87bb003a0cec3a380b702421ea414587ef115e2eea04ec7a90b8a004c3f88029169d024604885c50fba004400987f100521f7c04e87bb139a09bc14188750fce1ea470a87ea813b1d74336898700261fc4048875d0cde1c5c33886870c8619ac43b87e7013a068c12689e505ce255c0c1888f1b5218843a2409d80261fc4048875d0cda21a42e287dd00521f7c04e82d71a6a2cfa04ec0130fe217143ee80910eba19b443480290fbe02741ac89d5167d027615d8af118aa30ea048c5c50fba02443f1801100261fc401487df1542267c2ec826f0f76007405a866b0cda261c3f384c11bd619843f5409180261fc412680110b8a00a43ef838306aa0bb40488c4513f6255c3dd87e7003a0b5459840918b8a004c3f880290fbe1bdc43480330fde327c5aa40338b8a004c3f8802916810046019879300261fc42e283570bce16ec3f38ca700521f7c0488011013a1eec05387eb13de08bc27a87e301961ea464f86e901a622dc50e40d38dea0d5462282370fb5032e2e280130fe200a43ef809d0f76024405387eb045e00440a482cc814f02743dd85c500261fc401487df194e16ec3f382d506ae179c28087790f520a0c3ee8d7d05660dda04ec5c500261fc401487df0122329c01987930b761f9c16a83570bce169400e80a70ba213d450a87e3013a0f5c1f987a90292032c3f58e570e5e1b2c3c189b9060212d4199853f113e11c2065c0910b8a004c3f880290fbe0d5c653809d07e61ea40a480a709ea1f8c00885bb0fce0b3416a82290f96143c063c67b093102762e280130fe200a43ef80a709ea1f8c0488a150ba200cc3c9801d0b761f9c65382d506ae179c2d2809d018e032c19986930d961fac52e82e9097205dc4ae81f30351029e0198793003a16ec3f381a30022171400987f100521f7c0488ca706ae178406980c70d96297405387e301961fac262819708ae1f6a065c2d50bce1404494860f0b3626fa053cca700261fc42e283570bce16ec3f3835505d2131449487ea8023171400987f100521f7c0488ca700661e4c2dd87e706ae175413782650ba61eec3ed801d01961aa406980c70cda1b2c52e82e70952169c053839b010a0042063c2d510d2238416e80c6813b007416a8b2706021b2c43488e105ba0272069c01d05aa0f5c1f987a9029211d419983750601032e00e82d50d92032c18083d707e60ccc3d4814908e9032e16a86e90e421d94063c09d06e1024665380130fe217141ab85bb0fce00a43ef83c705e21eec1e183c50d4d00ce2dd85c500261fc401487df04e20bc408e401380261e4c04887df00661fac06380d3090e0ec41d987e30fc20d5406587e70faa0b543f7876d01f21eec47287cb0bf20cec7108371116a1bbc21086cf1bd2189a07cc5c5119e23a2065c273111a09ac06540d3950e030a063c0130f2602443ef80330fd603e406185bb04e61c443dd881f0fb6) (ReplayFast.packedGroup 6 0x21dc37a829d05520a9c3ee87f10c0a238c1748099142218441c3851311860234028883e81330ba42ca85971476270a048c5cb054a1d9c367850904121e9c4de8b170af20a9c0128804811b0b1c1538b2c80671f7c00587ed01161dac43682a50ec2220c0468ba3006502363ef829d0fba0aa43f886050d1d022e0058b668077172c5d1876b0ec221b444182a5006735241f5854c80470fac57e40139a621f243294011996e1ea2005c0110b8a004c3f880290fbe002c3f5803313f61eec01d87e900461f9c13887930e72022c3f18aa113361ea42628ab107f61f6a045c0230fce00ec16a80110b8a004c3f880290fbe002c3f5803313f61eec3f482710f2600742628ab109461f6a01dc0110b8a004c3f880290fbe002c3f5803313f61eec3f482710f2600742628ab10fb61ce401187e70fc20eb41d187e30852023c01d80b50cd619b433886f511c2190c5ad83890e9e166c1ad8ac1092900ee008800b0fd6171400987f100521f7c01984c515621f6c3f482710f261ce41d187e3011e0eb421489fb0f7600743e5803b016e19ac35486f50efe0acc3ee824f0512094c3f78b470a7e334201dc00b0fd600440198739075a171400987f100521f7c3f482710f260484353403380161fac00885c500261fc401487df006613443dd803b0f26022c04687e1075a2dac3ed829b14dd023601187e705aa00ec3c9808b00161fac01984d10f76007423c80110b8a004c3f880290fbe2a3c17487e315422dac3b987da8117002c3f5803309a21eec01d8793003a008c3f380130fe200442e280290fbe022c3f1808d04ca05543ed408d81161f8c01187e700261fc42e280290fbe231c3f0808d0f960a340d8408d80461f9c2e280130fe200a43ef83c504761fba045c03b0f26002c3f5803309a21eec00e80230fce11e400987f10b8a00a43ef84291a120ba43ed8265011635fc50486bb0b3e0d74042808d1b0a2d9466987dd0e6e1cd415a86d113ca0bf432d865305b20b4c36f86330386057a045c03b0022002c3f585c500261fc401487df0f2600cc26887bb1a121f6c13282e9003a008c3f384790dfe1bdc37d867f11c21a1c34489e505fa334c25282d905a605dc0be81e70a96353c3ee808b045224e42c387cb01e6095c72c8653118616bc3f78baf0c66186c3d480d507ae0484074408b80261fc42e280290fbe00ec3c9800b0fd600cc26887bb1a121f6c01187e70df61a2466982651b0a007437f864918c602c201dc0130fe2008c3f380110b8a00a43ef811d1972030c1d8803a8067008c3f380130fe200442e280290fbe00cc3c9811d19721fdc01dc7e31ad61f82019c01100161fac2e280130fe200a43ef8ab10fb6008c3f3803300761f8c68487bb13de0eb462887e080772a842ec4033815a004400587eb0b8a004c3f880290fbe2ac43ed80230fce00cc3f1829b11121f841e587ba8067004400587eb0b8a004c3f880290fbe2ac43ed80230fce11e42148d09011e332c3dd8bd10a7e09bc11781770b2234e40de834e8047004c3f8800b0fd6171401487df004609bc00888748047004c3f885c500521f7c00587eb00461e4c138895480471eec01180130fe2171401487df00161fac3fc87db00660acc3ee8b390d3225944bb8b5480671eec2e280130fe200a43ef800b0fd61fe401187db05661f74019877d0c9225dc04e403380261fc400587eb006600ec3f183a30c0e1fbc2f387e1185e008a01dc5c500261fc401487df00161fac3fc87bb124a1f6a019c00b1bd61faa011c00b0fd637ac2e280130fe200a43ef800b0fd61fe43ed801107662a841d687930fc61f8459d87bb012227ea005c0110b8a004c3f880290fbe00ec01189fb0016223454382651311002e00885c500261fc401487df0076008c4fd87bb0fce047400587930bce140400e80d115420eb43f187e10c8e067416a8e5707ae0fc41ef87a90dee1b2c3a5878302920c04199833f08e21084495808d1019008e01d801100261fc401187e70016034455083ad0fc6305c3f0402380461e4c17785c500261fc401487df0076004401987e1075a2dac3ed808b0f7634245c687e2811709bc618403380461e4c00987f101161f8c01987bb18161f6c048cc45011e1bfc35682b3012100ce00987f10066022c3f180230f26342404c80a70fb5022e019842100261fc4011879305de171401487df00760044550839d139a2dac04287bb0fb619840c182b30d2236a40ec87dc806700cc3f780130fe2179c2a285c500521f7c01d8011158a1e2c3c187890f0e1a6c43488830dba1a2457f8e410fc62a844e68b6b0f761f6c0c188991a0e11fc15c82bb00cf056c461403380461e4c00987f10a8a00ec2e280290fbe022c55087e305d20d5401987bb003a34243ed8265050a1f740648d7f052e0ad437d82b70d0e1a245ee82fd095635a435b8311067e0b5c0be8d850b3a230c329863301aa019a064c0230f2600ec0458aa10fc600cc3dd8d090fb6004c3f88099014f021400987f10b8a00a43ef82651099026600e82e90a8a2ed450b8b7f0d921bec0c08bdd05fa1a24188833f10a500ce00987f118161f6c0198e64811700442e280130fe200a43ef8b6b008f1f6c1428e648047004c3f885450b8a00a43ef803b002209c408e83b3029e32e42f08b6b0fc6133c3ed82e90f76060c4a687350dba)) (q (ReplayFast.packedGroup 6 0xf444128355152d03362fc8b1f0fc2002c09c843f0bf211845128b1f019a09d641a882f0a7a2082139c5551bcd09c63ed80330fdd09be014881a84d70ca40d5426985d227e2132cb090fe1050e23b847913b502ae0a187a8803f007c055419787fe065a129c40b0f51093e1028509083d092e19d880a84770cdc2bb414982921ea211bc26d0f7508d62038470845b0aac53e422986320fda113c209162d0406080838a844b0e1c1fb83131ba100be3b5886d040200ba111c5f50dc10406080806282330464461421b94e2163210cc3a1171e11d41678df4801f08bc130800e80a301441a1406b868a01aa10bc22f099a09840108a1c84230e041728307068a2a7c5c3847483df269c0f5c93916690316062847483cf16fc297840d120d030e41280c31029078e196832f070107861c987ca839b07344a441db84fa1f2a0ddc1cd0375075e0e689ba838f071c3e541d3926e1f2a0e5c1cd0395074661f87ca839327043e541c383b61f2a0e0c21b0f9506f610c87ca806f073401b41b18a421f2a0d7c1cd0a7506ae0e6853882eb088c3e54035839a00d20b5c5350f9505760e681748263073414c411d8a361f2a07fc52b0f95035e29887ca815f075c3e54099844a1f2a043c2270f95005e00b8aca80cf0b5450d85cc809f040c031404982d61f2a01dc54501e500e62a28014804717243b08883007600e40248a730046208c3f74023804600e44044049853a1f7a01cc03b00ce0472011c2b30fe2060c3b5869b034e013c0c1876b0d360a7415782b10132021c024878d00760acc3b4871b0ec2220c00a804b0cb61e5c14887a10bda008c3e280388047195c38685410ada008c0d48c1908b9013e0c18c70809304c4024804f0359021e04c81830ebe00ec11c86a904a60acc15787690e361dac34d86af002a14fc043862d084202bc158869b0472057407f865304d219dc18185f509ca035a0aec0170e8a2c32057c0af035503fe0c1845d0ada069a04cc03b053a005429f8859013203fc6f3881c813300ec42c82390ebe1aa4158818304a60abc3b4871b0ed61a6c00a853f0346171427780670f42023c09088371be60264424862d0c521084224860108ba24e418683330b22163c29284d680cf019c27740998242060c2a08791109e230c19d815c80770acc3f8803b0fde019e00a853f1bcd00ee0c182b3055e1d84441876b0d3600542f6803b00ce20240ad86110ad6069a033c03b05661dac34d801500ce2ce43d140678ebe060c11c86a904a6021415882b3055e0a743b088830ed61a6c29f809902b61e4c043808f00ce06bc3e58c6b14c6080c134415b8bda30a4308861309ba0fd459040998a7e060c2a08793108a1f2c042808f0f22019c0d78c291aee230a033c80f10220d841d0843f073100ee2f6875f04721aa4158818304a60acc157829d0ec2220c3b586f5002a14fc341803b01322bfc42287cb00ce06bc3ef4067802a1504434869b03061e8c3c880668133220c34185ed0472056c3e5809901fe0a343dc40998a7e02640d7c62d087e0a343c6808f0f5d056e3d68c6b01b22c8201dc2b1055e0a7400a853f007613ba04cc53f02b618b4408842106aa2f1c250868480771d8444187df0d06053c3168421087e14542f6860b0f96026406c87e300761faa07fc29d123d005643e81b10fbe06bc00a814f01fe0ea40de87f1087e28e423784730c02180c193830c837b06bc00a80ff075217243af88770efe22644888595113d06c600a80ff053a0aa43ee87f10c0a28e208bcb7b159903fe0c187e305d231ba00ac5c90ebe1da435486f510ee1b4400a85c90ebe1aa443b81170306223c07f84ab0ed21c6c64382a50552060c0d882c5034d06c60c181b10cae1c340d482f5035506c600d8b328353367c22e41178b921d7c43b88990b2a06bc08b8b130c9e202208bc5c90ebe21dc41e84170fde06c42e4875f10ee22642cd8183095620f43b386cf0ec221a464387df050a0a3c3ee87cb022e06a456e411780fa186c1eb82b30fe2060c0d381ab040a1fac03e82f306e218a43f08555022d06a62798531035215c20d8c5c90ebe21dc41e87e6835f17243c98d170ed500e601c8216835308143e541a58b9a068616a860c833b14143ac4197887211ba0c9c20b17590626266864c81db1dac3b4886d0e360b1c0f980ec82f72f5409a416f8a4a2c2a0adc43f0c59055601485cb05561d84441876b10da179c53587c5105a0b1a076c3d71c3d03a629387ca808b220c3da88d0800f04844b286450e3602e407680e908b6117c0228007062e0f2455b414d8af207842b7411d90b21fba08bc61d1b922fbc186410587fa0c32044c60b0c3a1f9c20b8b77080a022418640fd8bf2238a07cc2670fb503ce52c85c681ab05cc47587f30c0d034e00587ec81a300a43ef40cb8fca164c238843d127103260b787ca818700943ce40b18f36009441040ab9a2602aa053c5911a72015e1a781bd007a015c48b81a0813b14242b84099908a1fba048c47f09cd02363d887ca80871ea40c486a68077002c3f685cb0ec2220c635875f0dea284430883d709e6143c28987e71186010c01d87e10f7a0b9c72088d280770ebc23a846f00ee0d14221843b000a0c34020848d10aa15540e4403380161fb43ef8033007602443f585cb0ec2220c635876b10da0a943b486d10ebe) (ReplayFast.packedGroup 6 0x1faa098c43b0fe102960528441073104be07281308237170c1848450811302243f081670fde06e404587690e362dd4315842111562b5a044c1690fba1f8404587670d9e1d84434876b0d4621b4012879301120a7410487db04ce1eec08d850b067215e208dcabd04120a7c4e882a1118613e408d40898fc2022c0b487dd054206e43b088e102ce1fbc3f5808907ae0f641f2843702f204bc3f3829f1582230a044c7ef16ea0b0c0c48295179602220c4c1a1011505e6045876b10da00943c9829d1b1a05ce3ed82670f7505a63f0808b0ec205a43d483e902e618ec3f341738fc2022c3b4871b02d21ea41f4812708be0ccc3b5886d02ce1fbc2478e5b058e36340f982090f761fac56e8b850b2505a60b3828b0fdd059e37587e082bf080458b411b858e046c5e0829f0ff6230a057c0af04fd05461218072828f10fc3f8410787e2144c30740f18a860272077cbc30b11036e27e8cd88197170c48785590aa62b644a383fd01960d2c020843d06fe11ba066ca5b04362a52063c16709e102ee121889a816b1104020408388720daa02fc5c3080e0b8200bc0030152240a007c5590b15000600b800f0002020a00bc291002d0006069800107fe017c1d4800b001e05cc066405f801600041ff8173002e003c0a78197006b0334069400f801600041ff8173006a017c00780d280bf1704005800107fe05cc18383a119a9003e005800107fe05cc2fe801700be1fc43c98285163e13cc1de87e70fba1f8c2e6876b0ec2192447082b30fb6126416982d9016a1eec432800e816b124c00e8a0d161d02c642e87e680b31674120823f001a18d200bc05f0fe2005c4134035875e211a00bc00b00020ffc0b9805f0fe20164549805f0fe2002c00083ff02e6016400b803504dd01663ef805f0fe202c41d7879300020c1c03a80ff09e6002c1ff817304de016415180b480b300040058059016202ec1d780c700e502ee1d78071017610f435940c780020d8c2fe85c110a22d6205dc3af154902d605a811f0f520a2c42e8806816b01343f340738f5601ca058c00b00020ffc0b9884700be1fc4005800107fe05cc03dca930fbd0166000843906ce01643c9809f07520e6202cc05f00f6016400083ff087217f41b383d501de11ba03dc05f00f6170405d407b815a00041ff84390bfa0d9c1ea805f0c3603fc14a80db00b211bc02d815280b30e8405d403d85aa031a01acaf7101d000602f87f1001600041378c99016a102403a834501e207cc01e810f00b201ec058803511fa2eba01ac05906fe0cc401a81c2816311ac0838b7280f700f40788001193202d458f85ff00f62dec14a81c0807b017c0008c99016a2c7c2d5840900ea0d14058803d001611d423883af07420e3c227810b028e276c0394147904e1fc2078c001193202d42048b1f0bfe01d41a280b1007a002c2c9858f098e12c42ac80c304f203c208bc42101e503c612b87db13ce1f7a061c3af022d02d602f87f10016000413780b5007a002c0b985bf0a46120c25f840d0812193201ec05f0016000401e8173081202ee0dc87de816b1f843f88af7002d00f600080b5061a14a406187e1163e17fc01e8baf00be384201ec2ef0002017c05a830d13e214a400580c30fc22c7c2d680bb0bfe0d1448484d7052a02642c78565007a00fc0a340bb874222cc56680f1017637020a3c5c10002017c10883af02a62db2061c00100be1fc41b780c3002d02d6184851900ea02d43f040c380be1fc40058af704dd02d602f87f10a320c2403a8017001614f4137401795262052000c0170a3217ec58f80d3050a05a40c4800101862c7c117805f0fe21f843ee87e70be6051c1eb80b1157209841d387e302a228b2000c05f0fe21e4c0c48ceb050a0a4428c85fb163e17343b5876110d219243d4860b0f761f843ee82b30c7a00744ba8ae5016a044429e84170c360f5c1b98a270eb6167c2cd80010cce06fc0bc815e831314642fd8b1f0612250c2e6876110d223841fc87e082d3005c0b48a1f19d614642fd8309163e250c0ae4169802e14642fd8b1f052205a413181eb04c602f401f8c9111ae067a0b4c05f008e1fc207ece650fb5030e28c8309090a16fc0c4401781a6017c3f8800b1932030c0d1816919d625840b980b1050a0a4416482cb061a1f9c3d487dd061e0d1456680fd08e2164c2c7879304ee17343af876b0ec21a6c43488e1002e2b0415a82b7118617dc3f083a109ae113c258810b04bd05a60618c99061a10341a2828501621f7402f87f10b9a1dac34d8ab904ae05dc0d381f30b1e07c450e413983e6318a07ec00b081a05cc0a78acd07520ebc066c7e30fce05a43f040c39932017c3f8830d081a0d1414287dd0f7608bc2c9858f098e15940f880b11572098412b40b18b5216bc30d405f84e6017c29480fc80bf033413989f100be02c406185f9001628945c98443127201042c785930aae254426b40cd869617e406640c38bf2030c1a580cd8272110c1b640c380be17e458f827301622b644f8800b172611d421f83b881630884528405f8bf2002c066827d163e09d420681e7068a2b3409c86291966252c21f853f0aae2dec2c987930186135c0d184790fbe02c4460805e84fb14a413ac27301fb17e421a830c819b04e421d8c9901fa04e423089070bf22c7c512843f0842182c0058275019a)))) (q (q (ReplayFast.packedGroup 6 0x1d4414385af042e127c4b84331828e293a197c08f05d229045da42e1845e131c17040c586520312196c46f027a037a0c2c18514f10cae2fe8ae0864b14fc00a821e86471514178c5c9140a0272170c21f1a720c720e5c421058105160a2804082c304b45828ba311fa077c15084ff0a263562082c1cb04ad01ce2208439020a14fc1b083a10016017c25f8483061a12dc25a851702c20e5417087df05520c043ed8df900e50b8649c858a820b108400087ef0bce188c1788784819714fc00087ef01a6179c08b87e306de14fc065810505c2053c185879285c300043f780d3146e11ba082c5590aa62b64082846e81971f8c1b7853f075e1e4c18585590aa62b6408284710b0615fc2be80cb05c10c2e00087ef01a6179c17480f30b8e10c4217875f0ed61da443b8bb50d361b444db84a50956023c3f3847f03ca1f6c0e187bb003a02fc16b8311036a230c0298ae685c3000406987ef06961f9c18588570a1e172409d86a70ec21f7417088830d061f82185c241047e0104186828304361d42184c8d10f750b86199800101a61fbc29f82cd05c204ec2f387dd0b921d7c3b0877f1106188c1598a3308421f6c1eb846f04c609841d087930f761f8c1c280be85c308fc18681e3843601e60988750802f0a1c09882831272005c69c830d042e0a2200bc287050624e40a387e302621084000800b0512168c2d68211042e0c341a2858f03c6149401883af039a04bc03c800505c2005c263827685c3002c17484d704c20a663ed80d30f26023c51142979aba2332116c0c91bf1042e47d87dc81db0c2c1848299052e03b414287dd0bf6136c183805500461f6c17783d7045a043c090879304c6323c3f1810b059908b62e387690e36117c22d82b5151903b61858309052e0f5c3ef81270b9e1da438d8cd708be0cd41eb87690e36116c28c84db01da08b411f42c986f22aac6ef410b834624e411082c913c6065c12e810b0ea21e4c09082e10b9d0c7616f82dc8633051c179828705ce14fc4db821e862f2d74189c9670b9d00ae19a802a83a3074429b418b87fa062a183c23f05110c0e045876b10da2282180c6e70fba0a7455587da818f0a0410b80c7097908ce25a828b05d9049611982cc81bb1fbc54987e70602049407f8c9901ba383a092c00106061f8c21482a30fba32fc01480010b921da438d876b10da1d7c3bf8127024a11746c78e5b0666363401686b5055a1eec0f98659098e37c2181cc731c2e00a400081270b921dac43685c10b8a0b0c6c6802d05461eec15487dd0fb617fc121826700e627dc05188dc8603383c65f87eb0fce0c0470b41518052171416182a902a21f6a180c02904122bec47e82a90f76047c3ed82670f250bee247815c85eb098c0cb81ea83a3074406984f307ae293417241d183a2145c19780010fde0bd4082c1050fc10bd60e880d30a2e0cbc279830d0b9a1d8449a828e83a31f9c00083d709e6034c0e882f501a613cc2e6876111c2220c24984f307ae300a17ac84310520b5459188608517051c14541d187fa0bd40e8410182022a5a17ac001065e06bc27484eb05110bce0a3816485e322a404542e580021fba16fc21b042e0c3202ac05505bd04260858108801f088400742e19c9a228a02ac00101a603542b3828519d629cc3ee87e70be617343b087690ece238415b82e10f762b041728425056a2a3401588c30036080c02a402b8a220fb401582d306450b962e687690e361d7c3bf80f31a6204942a742e1856607043ed40d5800201f406a8523097e01fc2a980ee834b0fa40d242df92fe0b7610f8288838309844d540dd88060d8c2e083070052171406e87e705522d7c3ed85c904861dac43681c1005a0b7416f41c180020ebc3f58793038232fa16fc3bb04ce1eec10086b5197d0b7601485c505860e841d28793025a01cc042896881bb037424185bf060e00a416e87eb0002250c1b180bb17650b7606e84830b7e0f843f083630176205a06ec3bd01ba151410482dd0aee15c419f831509f22fd216ec0291a661d3206ec0290fd60004044808b0ebe1dac3b48767197e1dfc436871b0d9e049c6c687bb02da00a41de80dd0d6632fc21082dd0fd600044d482ad024e363c0fb820718be196216ec54504122b1452185770ae217bc18a8bf4844f089c0e08cbf0fdd0b6e24b876085b30d841d0814707310b5e17482fc85a314fc210828a858b14fc14442c18a7e0a1a15dc2e90dea21dc35b89fe83b714fc145411d823a076a15cc24105110a6e29f821f08f2230214ac2410081039607282948533039420c429781ca10720a9c0e502a502060728080806f039401b40e181ca038206fc0e501bd038e07280e28523103c3d4428f88021ea209bc1370f5105160a287a8828305043d4428d882a1ea203cc0790f510a2e31387f0851318a43f842878c5a1fc2141c4430fe10a062ae87f084fb111c3f84275888a1fc2139c4490fe109062ad87f0847f15543f8421f8aae1fc210dc6030fe1085e30087f0842318143f840ed81da0002009c9e10025079e3178028816302c406941d591fa00a20e1c0bd042d070608f89bc81b717d406d412980fa04a206ac00b01a901fe2df807e837f13e41b441b98c1221ea0d3c5c103a906862e18d3e804302f4010419784c632420c4c8a5137105e6005858f0b12087c26b41698002) (q (ReplayFast.packedGroup 6 0x71a08ec067006225fc34682850fce03143ee826d0f26098406985cd0ebe1d843ed87e30fc21bd443482390562023c1aa892b0446134a062c0310002019c06282630f2600fc06980df8f7624043f540c5806225fc34680c5001609da062c031007e25fc144803500020ebc58f8409018a13a40d5403f806233ac03340318fde00c4033803f066a098405482cd02ea066c097403f81a600c403387e703621fac11781bb01be2874166803f04820a1c23481cd045e163c14381310239037e3f3806701a600c40d887eb01be019c35387e70b9a1d7c3b0887710d2074418c87e107e625ea0e8c1eb03a20a1a0f5c06705c209b421087e305d20a620e8c7e705361f8a0ddc13b01bf143c06f41b181a606be39187e68337084447382830ea1054e148830c81bf217417040c384360ff41b1836b01be0f5200fc26d003d00c63f787bb0fce00c428780d301860a1c0d8825a8187034c061803102a61f9c0338afb0a1e02b42e28283028e1fac49c885d02d6087c16e85ab05da12f40cd8ad900820d2c2c781d1035e005c1dc8acc82a71f9c2878153050e0b6c0d8c85d043d054e3f38afb0a1e10840a381b110ba173410f876b05120bb434d85ab02a506c63ff8833011e17343af87610dea23841c4859b166d054e25e817715d900c6069806702a607ac0dd8751042e086c14385c50fd60c3410f8031068a06c20f5c7e700ce034c0a986a7028e17343b088690fd61f8c64f829b002e1f820ddc4530fd5047608e8031061906c626b859282a7034c3f3815300cd030e3f382fb0186019c0d887931006053c13182cd010e07240de8b7d032f026c0cb819f048a34820d8c0c30f26034c03387e702a61f6c0c8c7eb08a609a20c3cb050fb9030e0ae80c30fdd05ae10b82810511030e06187ba82b7101c56640c38fce019c06980c302a61fac192801682a7172428087611106217c04640c381a6030c0338105827604120a1c131061904162e487610fc232b43ee40e1843e0ae40974097829e098c16681eb025e06ec108824316ca041403c809701c10436141810c821708443a840c38d4e019e3f387df00ce034c061897f00022c7c3f584f30216050c104815306061e4a0a9c0010fd610241d782090b9226f43b3810f0d9e29fc23a414392fe2c7c0d8816b00f20c3209fc97f163e05ac0d88e5b0321042e00087eb12fe2b5c04587670d9e0b145cc40c38fde061c3ef80d301861f9c033813f0216047c05687db01161dac3b0886d11060b1c0ef87230fd6016c3f187eb05da0a6c0a182b905121f742d5815b1182276a085c10b0fce019c1b7808b04521d82085c0d30fce019c1b7813f02e2022c279850109f61d7c3b087690fd61bd444186d102a60bbc17987e305d20a6c11282b9021505c60b8808a830f1fbc06987df0186019c09f8033030d08a628788830c2217ac2b48c6b11c208a43e641878b961dac43682d5023e0a9c16382a50ed6192416a811f015a068c3d387eb042a016c00c8c410fc5030e3c9813f01f2093413887ef0fbe0b9406987e700ce2b543f5829d0fba030c2e4818b08f20bbc3af876105e621dc44187e31386325c61488c1030e2c82172cdd700cd0646186813103221aca033c06712fe1a3401a42659cb6279a033c7df0fc200943c98067027e0966133827080cf1f9c09f87df00ce10420edc2590fb9019e3f0826701a61fbc0ed83f300cd076e16a87da83a70fcc51041c78dea023c420419188120ebc03b832c82a7087c0e9413f8f7606443f387df027e054c3c987ef011600043b587eb10da2c920a9c0d30b8a09e40a981db0fd617243af876b0ec21f6c43b886d1106071c12182b904ae14fc564821e83b70b94069415381a60a9c2e4818b0ed61d8443688831b021a7209fc7e701a61f7c09f815304fe083c2e48afb0ece1b3c3f7897f163e13cc57985710262076a0e7c29f1185062e1fa850d144104fe3ef80d302a606443f382e50fd61f9c2e4876b10da1d8444181c7075e0ae409f8b7b0315071e3ee82a1038d062e11f818b039d071e64b8c291b021f7414f8d1b11f5030e1088265038e04fc186840701850b962e487611106325c614876b10da360434d89811aee2ba45c14153832200d40a381530fde25fc3a8415382a61f9a13fc2e50fd5054e3f083f300ce034a082c2110572041413f410984820a1a02dc14705b20d841d08a9f05fe0c3410d83fd021211bc02d815285ff085c11f828a83231eec3f3819101a612b4172819101a60b6e3f3825b95f61faa106cdbf0fd506460c880d30b8a1f7c56b820d04f21fbc2b387e705c61f843c983010b9e1d7c3b587610ed21bd4436869b11061b443348b07192e1f7414e85ed10be0a7c15087db142214341fb823d077e0f0400e82ff05ce2bb417981770fc628a412d420d95ae1fbc3f380d30fd614042e781718ec2220c42f8170839f11d4237834b050604fc020419183220b940e780d310121f9c35287ea839f064456b87ee832320243dd87df01a606443f380ad0a7a173c10f876b0ec20ae444187dd0f6e0a7c10682a1039d0b5614e817085730844144419181a61fac3f382d505b6173a09fc211057102a613080bd027e2b640c888ed04ae294c1238751028e02a20f5c26303d604bc04d8b6484d3098c59a42598486096412b808502ee09a219ac14904c20b3411788e70506) (ReplayFast.packedGroup 6 0x29606080068147028c0a84053823e001c3f385c70ed21b443b08883031630a40ea8bf500a6177a04cc099005603aa04cc00b0fda09fc3f58793000e00ac04c85e706de023413081c110b613cc05287e3061618846a840a585de001c1d08361072e029421080f30a7e036a046c7db0056001c159808c81b705e423482cc819f1f7c02cc7ef005633aa01fc6a7005700ac07780d28057016406987e700562bec3dd402b800e03743ef87ef0056016406987e701b61f8414287dd0be604dc3ed80bd04c229cc2e3875f0ece033c15a803f0fc606240ca800700b21f9c06981890b8e1d9c367876111c2141424c849305a611dc40c853f0ae203cc1058a48807f016400387e7074219cc0ca89991b3500ae02c800701a617143f385050b9a0cec3b487670da21c6c3678be7125e06740a6856f0f7614fc2a180db0fc217040a287db017a065452b803f0fba0adc0ae830f00560b4c14682f901f60e0c363415d9186322c5394145800e27ac06940db80b2034c35287e6819f016400387e708f606fa02cc0d300b21fac3f380070002137c3f74059819e034c07f80d30fd6033c2e4876b0c9205143c981370fb60164032c9770f7501663f3800701ba1f7c3f780550b921da438d8121192a1d9c3af847904c20a143ee85f3034a00ac6c580590a96036a02cc5c90ebe11e436c863900b21d5c1af806512d105163f380d3000e03743ef87eb0fde015406781370fb6098c0d28d8b05de1f8464787e2826f001c06e82b3038903fe6af8006819f034c06780ef8fce143c42b8006819f001c06e8b4b0fdd00b633e8af0803f086c13a8750801b0ae429f81d90ae1001e01680d3001a001c04680cf10b2007a075c0491bf1033e3f7800d19d6001a016c00d0d4e001a006c02d01a6007c3f3800d0fde143c1f78a20801b034c0068007003e1f9c02a87eb0a0a25fc2e487670d9e0cec162856e816304dc0a2402d81a600b43f787e70a1e001c5aa8186804f16bc45f400d8fce034c07f80d30fce03bc23c8007003e25fc006879311e2171c3f580b10ebe1dac3b084f30a2213f443b864910d229cc0908b5d051214fc11f84a702fa009c3f081a706560c32013c3e90eb62eaa006c0d30fce1cec00387e7003e03bc0698a730f761e4c090897f0b9a1d7c3b588770c92003413082890a7e298455f825c801b007c06980ef0fce001c53987930fb602c46b6851109e617343b088690ebe04844bf847913061f840d3800d030a17043b5867f0656186c18683d709b6033c07580270ee904762c5832b047e0c32077c7e701a603bc07fca8b0fdd03be06987e711e225fc00380d30b8a007c3f380ff0346135c3f5804d0fb614f442e83250fc213cc0d380ee809b25fc02640ff8fd61eec003897f1122254414a828881730884166404d851200d6120803184c637dc0928197008100b65398006804b25fc01288e6800f001c3ef402584e61d42003c031000e00d400f87e701a601343f5802d04b20092026c209135100b64bf801f01a61f9c00387eb005a0b72018c7df01a6007c07f87e70062001c02680b90fd501364bf8793025a013416e40ff9bae1f843f38af701a500c60038035003e1f9c06980ff0fd61f7c01880258fde1e4c096804d004903fe0698007003e00c43ef80b99b121e4a018c00704b200d2003c0350346007c018897f0fbe001c3f580ff15ae049c06980890b82396c30d87dd07ae23f415081df042a014c46d40078fbe00c401a801f0fce047405c80d301f2049c3c9808b0ed61d843b4886d11c21c6c4278e5b11fa290c3ee81ff0542196c56186df07ba001a08ec7df04ca00c207dc3bb16bd02e656b80308033006446140318fde1f7c018801f025a00d43f380fb0fd6034c318808b0ebe1dac3b0887710da1924441802508f219a43ee8c69192e30ac15081dd1a52230c025c04b0171009631880250fc2131c10f8985043903ee3ef801f0fce00c428080d30c6205c2062c33b17920b442b740318fde1f7c01a801f018a00c406987930346375c076c5cf0ed21c6c1f781271352222c66b81df02060852062c7df003e1f9c0698793076a022201ac0350f75017609689b0807b17044bf87eb01fe0cac30d80c515ad00d60ae803d006a1f842e087df12fe007c56b80d300ba1fac07f832b0c360316209806781da0c3202ec01f041e26a201ac36f006900f63dd87ef007a1f7c02e801f0c62034a02ec03d0fbe007c3f380d30b9e1dac3b0888310da12b433487dd160e30ac64b8d290542073a01ec7bb007a1fba01fc5b106c2206201ec7df006a1e4c00f87e701a6173c3b5876110da19fc4418dd707de049c61486bf058e2f0469481fb118603ec3994035803e1f7c018c08901a5007e033803112fe00f400f8035021e02a434680d30fb61f8c10985cc806b00f401f803112fe1684033401f807a00c4000897f00ce1e4c05e814f006a0ebc58f840908ea0ca42378147003e0d4201ac03100ce1e4c5398035028e0ea45188080807b00c4000806719d6034c01e80df0f2500f6033803112fe1d441418289007e053c16681ed008201740628067006225fc000868d0fce1fac67a87e3007a1f82062c3af0ff900fe018800112fe019c3f380c50fd609b41308793007e0b2c346811d163e102406987db0fc617343af876111c2066c210828708e213a4135419b8a0a))) (q (q (ReplayFast.packedGroup 6 0x1ae035800682c7070c00340d781ae001a0afc1e1000d05765cb800682a30924003414d8d7a001a00cc019036901f603e8006828b05bc00341378986001a08dc483000d01fe03f80068223245400340ff897e001a07dcc79000d03e600c830481eb006420b40ef8c9a001a075ce0d000d0326064800681d32d1400340dd955a001a06dc01915b9033e28e8006819b05b400340cb8a4a001a05dc52f000d02de24e8006814b121400340a381d2001a03dc4cd000d01262918006807f16fc003402b8b86001a006c00d06de034c3f7807b0fbe00ac13387bb007e0124051815f0fd5028e00384bf043e22e46fc4049800e1f7c13387bb01a6120c1b7815f0fd612fc08d82a30fba02940b1830c807f003403d87ef000e08b4015c00701a61f7c1b7830101161d84441802b007e01243f58509005e18443dd85e51241012600384830b8612fc08d821f05be12d44fb82ec807f001c01587df01161d84441830109060a8c0aa8ca50fba35bc3f58049007e0bb44ed402b800e1f7c045879301a600ac468820d0f7500ae015802880f71fbc006807b04c601dc00282450332095a03dc1c10f76034c03d87eb0b9e1d843b388830d9e028c05b8205108a02743ee853f057102de00380a30f260704069807b0fd61eec2e7876111061dac324813b0fba02dc0b581e3061a0324187821d12ea217c6148697022213dc36d40b793da02be00380c90439028e00387930382034c03d87eb0f76173c3b386cf0ec2220c3b5869b0906028c10288450c6e02743ee83d70a7e090c576824f02ee012440c40a381a61e4c0e0807b0fd61eec2e7876111061dac324813b0fba028c10e896d048a066455940a3856a23ec42f8c2907ea13dc05140a5800e170c1b180ba80f7001c0e08483097e046c18e803f800e12fc241811b0ace1e4c3dd80d30b86179c2e5875f0ed61d843b4877f0d36220c368802b003a2bb40bb88ef09720c3417382ed077a0d8c05d80bf05fa0e0c3ee82b7062200fc32e402b800e1da4368876b0d3612fc3c984830b8603a4487801d059e2bb417e8177119500363f7802b0f2600341388072808b001c24184bf01d2087c08d80cd096d0036069807300f602943dd80450fd614242e48b050ece1f74367800c814b237c003407b80e6034c2f3807b075e053c6eb85c910ae1d7c3b085130a1213fc3bf8883146630a41eb8b6f0dad01ee2f380d30c9e375a039c22d000d00ae3f7802b000e120c2e187df0fb609c4180829d0fba209c10885b706ca33ba02fc8d1000d00ae01580d2807f001c3088c6b09e6144c2ba890f0d8a0b3c700402b807e1f6c015807b0fd617243b58649014a017c05780730fc502be00e876b0c92281a039c01d05b202144b5405f803a281c3f180070b860e841b082b300e6017c3ee83fd061a1b9c24440a587de2ea203dc7db008a172c3b586491abe007450983d700f500ae05681a304ee00ac046c0430fd501ee118807385661f74373804880a700744af833b1602014c50382eb0d8e1b14095870b0351014e0bf81fd035900ae00387db090612fc08d804513d6052401582cd05da032c11084ba808b001c24184bf02360c7201fc0d3007e014c0398045000e120c2e187db0f76338c2e5875f0ec21bd4441885f0fba0844373868d0ea216dc3f1842106a624c2022c0070f76172c022876080e7001c3dd8ce310ad014e01f80438b961d8444180428097142442b4049800e120c2e183a1034227da01fc0d3000e1fac24187c7023600fc18e80070fd600a424187c70236179c6af85cb14221d7c3b083d707ea0f8c3bf8883125a31ac27986d7001e108456c846f07421eec06588cc807f001c3f584830f8e046c3ed831d000e1fac24187c70236172c3b0888313d6052401587bb01960a5a015c00704a60e84039846e80530c240034019891e001e069802b0032001c0148d5f01b900ae3ef802b19d61fbc01480ff003100a6003803f01a200ac56b803f0052014c03d8049049a05cc01f802900a6001c3c982ab0fce006400385cb0ec2220c3b5864910da04b463482ad0096349a03dc0070fce172400c876111060aac71b82ad1a4d014e01f87de809300fc0244029800e037440e401981a6001c00c8a930fbe00fc01480190fc100a60298029005617243b088830276016634187dc80a70164014c00700f60066003808d01a20064014802b0cd2014c3ee4029811a1f7a00cc0290032023400387e70fbe215c27d87e703ce001a051cae5056e230a04cc051062d00a6014808d81a6023404c802b0322034c01f80590f2600642e4876b0c9225d44b68ae501ea00ac3f380070b921d84441813b10ae1f7427d850d18520ad44614099835e0162014c00701ba1f7a00cc019000e1f9c04c80dd190a00a204cc0cf01a606bc00cc0190f7501c65098ce70449014e1518006803300640298007055203e2029c0990fbd006604c80190093209c0034019800e0264005826f04fe00ac3f58019032a012417689db0b5616cc052825f00e202ba024c00700561f7c15187dd0092028c00240198f260dbc00c87e30fce001c23c85c70ebe1da436886f50bce1f7c17488c10a96014c1128a108033001c2e3875f0efe0bbc2f383a11166225c042842101e634c42a580a5000e1e4c01587e70fbe0ab433485c70ec2220c3b58649023e062c05b8c290031) (ReplayFast.packedGroup 6 0x4ac15788c2805b1a9c00380138fde1e4c2e387610ed2220c38d89ed17ca1f74210810a800f034c003806d002617243af877f0ece1b3c3b4871b010e1e4c675806f005a1eec05e87da810f0cec3e98a728027001c0368087001a0bbc3f580db14e60a145ed85cd0fba1d7c3b087690be61dfc434871b0eb6026c3c98097017a098c3dd8d8b064218f43f18633013e004c210839f0b6a348204bc09700af09b402b409b8b9a1da438d87d3156a0ccc0b787ba810f33ac036c0d31c26001e00387e080cf003437a88771afe166c5d2400781a6021c04d80070b9e1d9c36787bb00ca01bc675406580fa036c3f58a7301d2069c1958066800f0034130807d007e001c682836102ba01b2003c07d0fd601ec06d80e900ca0cac003409b8fc2003404382ef0136098c647800d1b62034a04dc09b001a034c3f787930f7617343af876b0ec21dfc324869b11062bb40c08a33001a0fac1ed8a7b12ea06dc22a409b810e1fb40068261019a362c03687e280af00343f5807b009203a41178593064e015a016c00d0a8a055c19d8be70aee142c27c820b0059025e04080d2810f2ecc069406f801a15140374081850a008a03fcaeb177d01be19d82050aed01b62cc8004807300e4006406580fa01240d380fb0656007a02ec0a904c21682007c14f017a098c04b81e3059a04ec0de80870392028400740598276008a01cc7bb00721f6a022c3f300b101060d180268063003413180bd017200c2013cb55004700343ed87bb00461f7200fc0a50619003600680d2801f038c04d810c801b003c00f807d001a1f7c04481f50176033a00fc045003e003c0138a0b001a33ac0eb8080803f003420887df008a003c3c981c1004e01042e6876b0c921a6c00f87bb154605a2020cceb001d009e539800f808a02d400780270082282c00687e1049a1fbc3ef87bb07e6059c03f87eb103e23f42e78a1b1422048c089876b0ece17b44a7869b0d9e07a40f2857705ee06b2020c027008a02d4007800d0fc21fbc3ef816700fe1fac505800d02ce01fc40f87bb015a173c3b088830ed61a6c56d8bed01b2039c07b86d50d023874099402780ca003e05a8045001e009c05e800d0fc21fbc3dd83f30082025c070824b0fd501060068104804f01b4007c045016a0504007806f04c60b740928026801f02d40228263017a00343f087ef0f76179c2e7875f0ec21d9c37a88830d9e010400787eb15fe01743f186a7040a02744228509032603c42a487dd14921d8c5b2405d813e24f40c6400f801a1f842e7876111061d7c3bf85e70236159c07f86a7020e24b451980d918d61b5c27983d70842003c5b0826900ba160c57140b5801a02d403cc0790fc102d63f780b5018e00343f083f301aa01664d185cf0fc61d8434688830422016206ac04503820c4c00f40c7808a02d40e087bb01aa078c0b580c681ab00343f085cf0ec21d9c44186cf0d4e093c41187eb0fba084416e40c7829200343dd830d05222d5409a40b580da003420887df008201145aa8149001a1fbc0e087bb146e04d2022c04501a5017656c83a901690116022805d018e035405dc07d007e02ec35040d580fa033e3a8816b0285031e006804500ba0004063804700b9031e3f087eb07c21f7a061c26d012b08bc59a405d812a017400687e10fde0fcc3ed804500fe1fac2e789270ec21f744418c0702761e9c3ef409580ba01b600680950fc1017602e87db0fde01b43ef827105a901b602286a700da1fac03fc0ff00fd02ae147815280ff01fc2d1811b043e051416f407f8236087c119407985c61f7a037c7eb0d4e1fbc036c98d0021017602e8065801a258a02ecb5501f901160698045001a0152022c04514e60034040806d00de0532022c0450b961d8447c87ee80ab02243ef4045801a1f82020c7ef001a38d200fc0650f250036069801f15560034020837b02990106006801f008200ac03e80dd0c35010603e802b06c6214403c401f801a011408d8055003e0ebc09480df0262054409e80c30155007e00680d50082007c02e87df0a0626a40b6404180820bb4088818f1bf2011202ac01f104d014e0668004808300340bf8045003e01740728dd6803f00340228185003e0ebc0a7803781be04a200fc185003e00dc006805d00fa00ac08d80530f760bb419d82050b9e1d9c367857909e6186c5f780c710d500de006805500ba01f4022811b026e29cc176807f097200dc25a834d03e2052c1408041061a09f43a8401f801a06140c480bb019e007c1864189801a01f4015861b17de104c0b5830c830b03f4142800c82ff0d8408d848a82db375c022415180560d8c0dc81510009037e09883fd08dd0176039804580161fb4022800d0f2605fc02e816d01be240406d416d80fa2c7a02ec05d0019037e03e816d0f750176022879302fe01f40b680df0f7601743ef40df8f26015406f417f81922de403cc005048e0532022c0d302fe0034022807d163e01e406e40458f260614022818912021eea0c4c0cd16f20014036814c830b03543f5405380aa1faa022c05f008a1fac2e787690e361b443b5869b0c921f6c02987ba82ff00345a487da82f3173c00e825480f701ec3f541718192001205ac0ff117611bc1a580b482a318240a8400d80160032003c2c9000d035606a8006825304a4003416f910e001a0b6c921000d)) (q (ReplayFast.packedGroup 6 0x5e006800703c61fbc07a807d000202ec06e805d003e2c7c26c80ee8027001c008879300121fbc03e85cd0ebe003401387da8023003400880070012171c3b088830ebe0bbc3c98013002e142460381d30c2235dc3f0859705e60aec3f14017801a004c0048007002e078c008856702be006c3dd84d9001a1e4c2e3875f10ee1bd417780450fc200ac17987e305d21adc2a380bf02f20cfc19b82cf02b202dc21085ab0ea1006e0ba80a904c20b3200bc00d000e00242e3875f05de1e4c3ed8013008a1f8417980248027010c008c00d0012001c0f1801b0b9a1d84434876b0c921d7c30582ef0f261fac00e803b002200d43f18c9f0fc2005c210801300cd005e085812e802300343c98007001217343af86f5029200443f182e9017e0ccc00b87e107721cc200bc0110fc60524129801708e214fc2108066802305240a382ff002202ac5b4403b801a00742e6876110d21dac324875f05de057c22986a7006a1f8c64f82e90fc202fc199858f0a7e08fc1208067061a2b642108234806b051c34685ad1b9500b600687930fd61f6c0c18d09064a36a43f1828b03e60b7c1a280cb0b1d006e3f5800700121eec3c9807b045e01ac2e6801b0ebd009e34680258fc60ba4047829903962ed200dc00d0dea1eec16f805d0fb600443f18c4505d2023c3f08bb5002714fc00b401185be1a32004c0070012004c008800d04fe068c17787ef00720a1413187dd0be626b4006877f13ba2b143f184211551004600680130012001c00d8011040a0c8a008c01b034600e413186a70b9200343af89dd0021006e012814f03461fac2e480270ed61d8434d888310ae30a46358a330a2619f41f987e1075e006c3ed826303dd006e006818315e2080c00d81ac804f00340208263004e1f8c680817705e9009e04f8aab1a4100963f5845304d2068c02c40138012004c3c980250b9e1dac34d8aa319e10096003827e8027003400485e70b921d7c43b877f002600942a28ac5085e10c4006879305d22a1405f86b70a8e194c19b867c804b003400980090b921d8444188690ed61a6c324875f0dea001c3c987eb05d2007405f817906660c440128aed146605f41c38a0d18d6218c33e83170dca0142012c00d0146114c353858f193e14fc18540218fa22672009c00d001217243b486d10ec2220c3b5869b0c92179c00387e30f2600745768a3302ee060c0c083d70fb60a4c0098021021e25d2010c17b00560862009c2c304f6090c15e825f010a1f5c5aa4009800e002400987bb004200341368545029e17243af876710ee1b3c1748bf71a0635a435b84ab090209445e782cd0d1607cc11d867c80431fac3dd82370129004e0048021002626b2010c0090fd61eec00381630b961d7c00686f50f261f6c1748c45053218841854013801a15143dd87931a06023c3ed826113b9004600685e70ebe1d843bf8883158a30a45f68d7702061e02004c0070f761f8c00480130052004405e804700961fba008c00d0a8a1f8c0038011050a1f742f980210fc2173407987610ece22a408188690d9e024456f8ad100fe2cba010c07d08122c7c06e80831b35004600887ee80271f8c0048a730fde1a9c008c00d0a12179c191803b149a07e41058103077e196c2194009801a1eec17787eb00f600043f785e70012030c50885c707e61d843f08883074224b46cd84f300d223341ce853f022d002621381630fb5001e0698013000e0024008807d0ea20a24210853f0042098c19d85cf0ed21d9c38d86cf179204e42bb4021800e004403e87510842004c53987930242389a008c01300221fbc3dd85cf0ec21d9c44186cf049e04ec3ee89ed0d4d00460098009017a17243b4871b0fde1e4c19d88f716aa1f744c6805e80130044040800d000e00440098a7300420a143ee826d0fb633ac2e788a9012200343b4871b0da21d84434875f10ee1bd419d8a73004a1f8c6c38bdd05d20024504802700320fa43ad89d8804f1d9c36787690e361b4419d831b109e04e42bc402580fa00943a882cd084206ca010c07d007e1e4c2e78ba902421da43b383d70e361b3c30d84f3018900460068013000e0b0c3f787db0676173c3b587690ece1a6c38d86cf0022008c3dd827b049e2fc40c18d070cd20fbc22f8115057d00462e787611106017c4c687b50021004e069800d0026001c0138021017a01343f540218fd6003400980e907ae001c142802700ae02b45398ceb0fb61f743dd823900ca1f842e6875f0ec20c84434863d0eb60082013c013000e29cc03e87eb01d21e4c1448751047e0f340748049061a0c9c0b78ab50f75004e00980d2804318cc331800d03061aa437a887701262ee41748421058212aa009c0070026008400680bd0fde1fac2e68031006a1da4143810f02821c6c64640218026001c00680270fde1fac3ed83ef0b8e1d8444189ed0fba04ec6158c6b1442144c33e874100421eec520801480430034136807b045e008405382411bed009e0a087eb004e0086136822f0599004e0038013001a01b401687ef0fd61e4c2e3876b0c921a6c01087bb16aa061c27f851317462bb40c0897514f60462010c26100f608bc1668021016101b60038013005a001c3f787db004e00342e587690e361d84441875f0fd61e4c5aa87dd030e0ac45d18c6b09e6144c33e816f0e121d04199832f0352) (ReplayFast.packedGroup 6 0x34c00080110b92000c002800900fa1d7c37a87510d1a108400387e2800b0014044400987c20062003c00d1c820062001c005001a005400880010b921d9c36780890ace1fbc00187bb103e00240038509001e26c2003c0110002159c40f87bb000e1f8c3348005003200540068011000217243b386cf0ec2220c3b5869b10da0f8404487dd01ce03645f68981053e013c150831f0f7a201426a81ac8013006400187bb0fde004400085c90ec2220c3b5886d0ebe21dc1f08ad51126290c4c081130015001e00c8005001a0044044800107c219a401182ef0035000e003800904b2017a000c005000e000c00087ea800700440098017000a004c0088089003e000c010805f0039004e00382710022008402f800501121f6c00987ba804300140fa401f800a001c3f5801f00030154000401f8022007c00b8170803f001c1388170802f001400c800d03ea022400b827f0402172447e875f0ec21bd444187ad18d6036407b806305de006c72087e2803b006400682ef00361fac13f85c90ebe1d8437a887711061f8c72082e9142e10840428109033e373c00c800d0fba03642f680f8803700241d4833080271fac192829d00261f743f18211051500663f08005800a034a009c00d03060c9400940058012006400284090022008400f8dd70b9200743af876713621dfc367810f0226048c0138009001a083c00c83af0a8a0aac2bb857106660c542368bbd158d00160048077000a007c008802106de006c06440218012375c00880190fd6007c03b83af04fe00142e4876b0ec221b44418d81185203246c68c6b021e00840ad80df05be0c1c186402194260fd45fa401f801201dc02987ba803b002400c8e5b1c1e04fa00dc5c9005e1fba00cc0d30032006c00f801d040a26a4008401d80e6002200dc0190022006c715801e8037001c00d80190fde00f472d80c08033007c00c8011024e26f4010801104ca007200cc7eb0042012400f80110f76007403d89a903e60aa400c402180361fba00fcdd7001100760b980088037034c004801b1bae0fbc008812713bd006e0698009000e375c00d87df0b8e1da438d876111060fbc09389a91702236c4458e3714222e8c0fd8103062a17a4461401b8012375c305801b002f001c00b80088037001c076805f0f7d005e12c87ba802b02b4004400f81ee14ca005c00d0b2a17b45e9894e8013001c03c8793000e003400d80170022034c0058015001e047c181808b136226f40f9875f0f761fac03d805b00d61f8c16f82890ea20ba429f84210011006e00a800b0022003c3f7807d011609fc58f8767041213cc06e86cf0ae204c41604017801a034c005801506de003c045875f0ec21da437a88830da231ac17782f30fc60ba41128a110c2e165c2f585130201005600580150fde005c3c98011001e0c0c0f9820104121eec3f580db00f6006607484130239005e00a87ef0022002c14680e90fd61e4c045876b10da36b200ac793000e002c00880d3001e04b4045803311fa05843b581f7040e08aa005c01500161fbc05d80d700e9002e3c9801101a602bc08f808b11fa1dac3b0886d0c92220c0ef800b036e1e92005c007001a034c057808b0ed6002c3b0888318521a6c3af8877002a003c3f5805b0fc60ba402f80f90f7609e42f681db005900560578011002a1fbc3c9808b0ed621b400b805f164a1eea00bc0d3001e00f4014401581a602bc00886310f25003e0078793002a005c3f5801104120c0a00bc00f0fd60054008808b0ed61d84436888305460aac3ee8e5b0fde0ab43d24015800e01e400380d1001e1fac00a879306de004415182270fb900560038079001a001c56b800f01a217143f587ef0bce017c13c85c90ebe1d9c3bf86cf158a108400a82ef007205944ee87e2802b001c00687eb0a8a1f7c40f8b9a801f001c03c8793001e1fbc0008011025a022c3b5886d002a1eec6c68e16802b1e4c00787ef0002004404587690e361dac436875f0efe04b400a805f002e1f8c214845d1b1e0ccc15682c703e6081c32c853f01d5005e3c9808b0ed6017c324812d00fa00ac126838306c231cc0ae830303ee081c156800500c202ca007c007001a00542b380d10b8a1e4c00b82ef0b8e1dac3b486490da2006413c800f05561eec00e80210fc60ba46a882d7017e10c41888aef0479003e003800d01a2171c3b486d10ec2220c3af887705de179c1b785670f7e007401087e305d2354416b80bf085e006c0078944803700342b380f88033001c00680d10f26005c2e387690da21d84441875f0dea179c1b7801500be00441558c6b0c22144c00c87e305d201c41038a4902b1006600682ef13e6014a00bc00701a21e4c00b80110c6219a4060401782aa004200ac8170023001c3ef400f862231ac61486d500321b8c04c40078016001a004c00d0dea21dc5db400781a6001c0048011002a005c0a780310c16003c0464015800e002400d801f001a1fbc3ed87bb00fa060c0128014803f001c00480110036007c3f74027875e00da00fc07d04da053c2d0401b800e0044004800d0fb6006c00f87bb0046060c00a8211004b14fc34680130fc5007e02f826d029e0b340f988e705060a1c29f82f0803700343ed87eb01861eec0c1832500261f8c0a38286802700342e6875f10ee270c2cd8ba1050d004600480110026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484982 : (runProg 6 (evenMask 217) (s2484982,get4 s2484982 0) p2484982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h28 h31 h36 h44 h52 h58 h59 h64 h74 h82 h94 h100 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2484982 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4047,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1193,Z2359,(R u121 Z3142 121)⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R u94 Z1528 94),(R u57 Z2503 57),Z3469⟩,⟨(R u7 Z723 7),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2764,Z3733⟩,⟨Z924,Z2164,Z2892,Z3881⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z4132,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,Z1217,Z2382,(R u31 Z3231 31)⟩,⟨Z531,(R u31 Z1556 31),Z2606,Z3531⟩,⟨Z771,(R u37 Z1915 37),Z2788,Z3775⟩,⟨(R Z969 u67 67),Z2250,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3958⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4155,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u57 Z1254 57),Z2415,Z3333⟩,⟨(R u74 Z576 74),(R u31 Z1579 31),Z2675,Z3620⟩,⟨Z796,Z2031,Z2807,Z3820⟩,⟨Z1032,(R u37 Z2281 37),(R u121 Z2978 121),Z3990⟩⟩,⟨⟨Z387,Z1425,Z2462,Z3410⟩,⟨(R Z647 u69 69),Z1755,(R u37 Z2710 37),Z3675⟩,⟨(R u82 (R u65 Z840 65) 82),(R u121 Z2093 121),(R Z2855 u103 103),Z3859⟩,⟨(R u7 Z1139 7),Z2336,(R (R Z3103 u123 123) u128 128),(R (R Z4025 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4060,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1197,Z2367,(R u121 Z3150 121)⟩,⟨Z497,(R u94 Z1535 94),(R u121 Z2525 121),Z3486⟩,⟨(R u71 Z742 71),(R u101 Z1892 101),Z2768,Z3752⟩,⟨(R Z938 u3 3),(R (R Z2193 u44 44) u59 59),(R Z2906 u128 128),Z3885⟩⟩,⟨⟨⟨Z264,Z4138,Z264,Z264⟩,Z1223,Z2388,(R (R (R Z3259 u95 95) u123 123) u128 128)⟩,⟨(R Z541 u67 67),(R u31 Z1560 31),(R (R Z2618 u52 52) u59 59),Z3572⟩,⟨Z775,(R u101 Z1934 101),Z2793,Z3782⟩,⟨(R (R Z993 u18 18) u52 52),Z2256,(R u121 Z2934 121),(R (R Z3962 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4163,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1279 121),Z2427,Z3339⟩,⟨Z597,(R u94 Z1643 94),Z2682,Z3652⟩,⟨Z800,Z2053,Z2815,Z3826⟩,⟨Z1062,(R u37 Z2291 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3996⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1429,Z2470,Z3430⟩,⟨(R (R Z675 u10 10) u30 30),(R u36 Z1773 36),(R u101 Z2729 101),Z3707⟩,⟨(R u65 Z853 65),(R u121 Z2106 121),Z2862,Z3863⟩,⟨(R u31 (R u7 Z1149 7) 31),Z2342,(R u57 Z3110 57),(R (R Z4029 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z155,Z4071,Z155,Z155⟩,Z1201,Z2371,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z509,(R u94 Z1542 94),(R (R Z2562 u52 52) u58 58),Z3508⟩,⟨Z759,(R u37 Z1906 37),Z2772,Z3757⟩,⟨Z948,Z2203,(R Z2910 u128 128),Z3941⟩⟩,⟨⟨⟨Z288,Z4142,Z288,Z288⟩,Z1227,Z2401,Z3318⟩,⟨(R (R Z568 u10 10) u44 44),(R u31 Z1565 31),Z2627,Z3610⟩,⟨Z779,Z1957,Z2797,Z3787⟩,⟨(R u82 Z997 82),Z2265,(R u121 Z2942 121),Z3973⟩⟩,⟨⟨(R u7 Z343 7),(R u31 Z1358 31),Z2435,Z3382⟩,⟨Z606,(R u36 Z1723 36),Z2691,Z3658⟩,⟨Z804,(R (R Z2060 u100 100) u103 103),(R Z2830 u39 39),Z3830⟩,⟨(R (R Z1097 u18 18) u30 30),(R u101 Z2313 101),Z3092,Z4008⟩⟩,⟨⟨(R u65 Z424 65),Z1439,(R Z2485 u128 128),Z3436⟩,⟨(R u94 (R u74 Z690 74) 94),(R u36 Z1819 36),Z2748,Z3713⟩,⟨(R u82 Z903 82),(R (R Z2138 u44 44) u58 58),(R (R Z2881 u52 52) u64 64),Z3873⟩,⟨(R u71 Z1174 71),Z2346,(R u57 Z3117 57),(R (R Z4033 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z159 36),Z4075,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1210,Z2377,(R u94 Z3193 94)⟩,⟨Z523,(R u94 (R Z1551 u90 90) 94),(R (R (R Z2567 u18 18) u52 52) u58 58),Z3514⟩,⟨Z765,(R u37 Z1910 37),Z2781,Z3761⟩,⟨Z958,(R Z2219 u123 123),(R u57 Z2925 57),Z3951⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4147,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u57 Z1248 57),Z2409,Z3324⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R u31 Z1571 31),(R Z2644 u123 123),Z3616⟩,⟨Z788,Z2025,Z2802,Z3801⟩,⟨(R u82 Z1009 82),(R Z2273 u100 100),(R u121 Z2973 121),Z3979⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1390 u95 95) u123 123),(R (R Z2456 u44 44) u64 64),Z3388⟩,⟨(R Z625 u5 5),(R u36 Z1728 36),(R Z2698 u100 100),Z3665⟩,⟨(R u1 Z825 1),(R u57 Z2074 57),Z2839,Z3835⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2330,(R (R Z3099 u123 123) u128 128),Z4012⟩⟩,⟨⟨(R u74 Z473 74),(R Z1446 u90 90),(R u57 Z2490 57),Z3446⟩,⟨(R u7 Z716 7),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2757,Z3719⟩,⟨Z918,Z2148,(R (R Z2885 u52 52) u64 64),Z3877⟩,⟨Z1186,Z2353,(R u121 Z3132 121),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1194,Z2361,(R u121 Z3143 121)⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),(R u94 Z1529 94),(R u121 Z2516 121),Z3470⟩,⟨(R u31 (R u7 Z725 7) 31),(R u37 Z1885 37),Z2765,Z3742⟩,⟨Z926,Z2170,Z2895,Z3882⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z4133,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,Z1219,Z2383,(R (R Z3232 u59 59) u64 64)⟩,⟨Z535,(R u31 Z1557 31),Z2613,Z3534⟩,⟨Z772,Z1931,Z2790,Z3776⟩,⟨Z970,Z2252,(R u121 Z2931 121),Z3959⟩⟩,⟨⟨⟨Z334,Z4156,Z334,Z334⟩,(R u121 Z1274 121),Z2418,Z3335⟩,⟨Z579,Z1606,Z2677,Z3635⟩,⟨Z797,(R Z2035 u39 39),Z2808,Z3821⟩,⟨Z1041,(R u37 Z2284 37),(R u121 Z2980 121),Z3991⟩⟩,⟨⟨(R u1 Z398 1),Z1426,Z2463,Z3424⟩,⟨(R Z650 u69 69),(R (R (R Z1760 u66 66) u97 97) u100 100),(R u37 Z2712 37),Z3689⟩,⟨(R u82 (R u65 Z843 65) 82),(R u121 Z2096 121),(R Z2856 u103 103),Z3860⟩,⟨(R u31 (R u7 Z1143 7) 31),Z2339,(R Z3104 u128 128),(R (R Z4026 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4061,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1198,Z2368,Z3158⟩,⟨Z499,(R u94 Z1536 94),(R u121 Z2529 121),Z3500⟩,⟨(R u71 Z749 71),(R u101 Z1901 101),Z2769,Z3753⟩,⟨(R Z943 u3 3),(R (R Z2194 u44 44) u59 59),(R Z2907 u128 128),Z3886⟩⟩,⟨⟨⟨Z267,Z4139,Z267,Z267⟩,Z1224,Z2389,(R (R (R Z3260 u95 95) u123 123) u128 128)⟩,⟨(R Z545 u67 67),(R u31 Z1562 31),(R (R Z2619 u52 52) u59 59),Z3577⟩,⟨Z776,(R u101 Z1936 101),Z2794,Z3783⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z2259,(R u121 Z2939 121),Z3963⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4165,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1280 121),(R Z2430 u103 103),Z3341⟩,⟨Z599,(R u94 Z1644 94),Z2684,Z3653⟩,⟨Z801,Z2057,Z2817,Z3827⟩,⟨(R Z1072 u69 69),Z2299,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z3999 u26 26) u90 90)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1430,(R Z2482 u128 128),Z3432⟩,⟨(R Z676 u30 30),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u101 Z2734 101),Z3708⟩,⟨(R u82 Z891 82),(R u121 Z2109 121),Z2863,Z3864⟩,⟨(R u71 Z1161 71),Z2343,(R u57 Z3111 57),(R (R Z4030 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z156 36),Z4072,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1202,Z2372,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R Z515 u3 3),(R u94 Z1546 94),(R (R (R Z2563 u18 18) u52 52) u58 58),Z3509⟩,⟨Z761,(R u37 Z1907 37),Z2773,Z3758⟩,⟨Z950,Z2205,(R Z2911 u128 128),(R (R Z3942 u26 26) u90 90)⟩⟩,⟨⟨⟨Z289,Z4143,Z289,Z289⟩,Z1228,(R Z2404 u39 39),Z3319⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R u31 Z1566 31),Z2630,Z3613⟩,⟨Z780,Z2011,Z2798,Z3789⟩,⟨(R u82 Z999 82),Z2268,(R u121 Z2943 121),Z3975⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1365 u28 28) u59 59),Z2437,Z3384⟩,⟨Z609,(R u36 Z1724 36),(R Z2694 u100 100),Z3660⟩,⟨Z805,Z2064,Z2833,Z3831⟩,⟨(R (R Z1098 u18 18) u30 30),(R u101 Z2316 101),Z3093,Z4009⟩⟩,⟨⟨(R u65 Z431 65),Z1440,(R Z2486 u128 128),Z3437⟩,⟨Z705,(R u36 Z1822 36),Z2753,Z3715⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R (R (R Z2140 u10 10) u44 44) u58 58),(R Z2882 u52 52),Z3874⟩,⟨Z1182,Z2348,(R u57 Z3118 57),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u36 Z160 36),Z4076,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1212,Z2378,(R Z3205 u128 128)⟩,⟨Z525,(R u94 (R Z1552 u90 90) 94),Z2570,Z3515⟩,⟨Z768,(R u37 Z1911 37),Z2783,Z3762⟩,⟨Z961,(R Z2220 u123 123),(R u57 Z2926 57),Z3952⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4148,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1250 57),Z2411,Z3328⟩,⟨(R u74 Z573 74),(R u31 Z1572 31),(R Z2645 u123 123),Z3617⟩,⟨Z790,(R u36 Z2028 36),Z2804,Z3805⟩,⟨(R u82 Z1011 82),(R Z2274 u100 100),(R u121 Z2974 121),(R (R Z3981 u26 26) u90 90)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1391 u123 123),(R (R Z2458 u44 44) u64 64),Z3390⟩,⟨Z641,Z1729,Z2700,Z3666⟩,⟨(R u1 Z827 1),(R u57 Z2076 57),Z2841,Z3839⟩,⟨(R u94 Z1116 94),Z2332,(R (R Z3100 u123 123) u128 128),(R (R Z4017 u26 26) u90 90)⟩⟩,⟨⟨(R u74 Z479 74),Z1447,(R u57 Z2493 57),Z3452⟩,⟨(R u31 (R u7 Z719 7) 31),(R (R u36 Z1841 36) u52 52),Z2758,Z3721⟩,⟨Z919,(R u74 Z2150 74),Z2886,Z3878⟩,⟨Z1187,Z2354,(R u121 Z3136 121),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z4050,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,Z1195,Z2365,(R u121 Z3144 121)⟩,⟨Z493,(R u94 Z1530 94),(R u121 Z2519 121),Z3477⟩,⟨(R u71 Z736 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2766,Z3743⟩,⟨Z932,Z2188,Z2897,Z3883⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z4134,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,Z1221,Z2385,Z3251⟩,⟨Z538,(R u31 Z1558 31),(R (R Z2615 u52 52) u59 59),Z3545⟩,⟨Z773,(R u101 Z1932 101),Z2791,Z3778⟩,⟨Z976,Z2253,(R u121 Z2932 121),Z3960⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4159,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 Z1276 121),Z2420,Z3337⟩,⟨(R u74 Z584 74),(R u31 Z1614 31),Z2678,Z3645⟩,⟨Z798,Z2051,Z2811,Z3823⟩,⟨(R Z1049 u5 5),(R u37 Z2287 37),Z3052,Z3992⟩⟩,⟨⟨(R u1 Z402 1),Z1427,Z2466,Z3425⟩,⟨Z652,(R (R (R Z1761 u66 66) u97 97) u100 100),(R u37 Z2716 37),Z3690⟩,⟨(R u82 (R u65 Z845 65) 82),(R u121 Z2100 121),(R Z2858 u103 103),Z3861⟩,⟨(R u31 (R u7 Z1146 7) 31),Z2340,Z3105,(R (R Z4027 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),Z4063,(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,Z1199,Z2369,Z3166⟩,⟨Z500,(R u94 Z1540 94),(R u121 Z2532 121),Z3501⟩,⟨(R Z754 u95 95),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2770,Z3754⟩,⟨Z945,(R (R Z2195 u44 44) u59 59),Z2908,Z3939⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4140,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1225,Z2392,(R (R (R Z3262 u95 95) u123 123) u128 128)⟩,⟨Z546,(R u31 Z1563 31),(R Z2620 u59 59),Z3579⟩,⟨Z777,(R u101 Z1937 101),Z2795,Z3784⟩,⟨(R (R Z995 u28 28) u52 52),Z2261,(R u121 Z2940 121),Z3964⟩⟩,⟨⟨(R u7 Z341 7),Z1341,(R Z2432 u103 103),Z3372⟩,⟨Z602,(R (R Z1657 u95 95) u128 128),Z2686,Z3654⟩,⟨Z802,(R (R Z2058 u100 100) u103 103),Z2824,Z3828⟩,⟨Z1076,(R u101 Z2304 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4000⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z1437,Z2483,Z3433⟩,⟨(R (R Z678 u10 10) u30 30),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u101 Z2740 101),Z3710⟩,⟨(R u82 Z894 82),(R Z2112 u97 97),Z2869,Z3866⟩,⟨(R u71 Z1165 71),Z2344,(R u57 Z3112 57),(R (R Z4031 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z157 36),Z4073,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1205,Z2374,(R (R Z3183 u30 30) u58 58)⟩,⟨(R Z519 u3 3),(R u94 (R Z1547 u90 90) 94),(R (R (R Z2565 u18 18) u52 52) u58 58),Z3510⟩,⟨Z762,(R u37 Z1908 37),Z2776,Z3759⟩,⟨Z952,Z2214,(R u57 Z2923 57),Z3943⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4144,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1231,(R Z2406 u39 39),Z3321⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R u31 Z1568 31),(R Z2641 u123 123),Z3614⟩,⟨Z782,(R u36 Z2022 36),Z2799,Z3791⟩,⟨(R u82 Z1000 82),(R Z2270 u100 100),(R u121 Z2944 121),Z3976⟩⟩,⟨⟨Z360,(R Z1388 u95 95),Z2439,Z3385⟩,⟨Z618,(R u36 Z1726 36),(R Z2696 u100 100),Z3661⟩,⟨Z806,(R u57 Z2067 57),Z2834,Z3832⟩,⟨(R (R Z1102 u18 18) u30 30),Z2325,Z3094,Z4010⟩⟩,⟨⟨(R u74 Z467 74),(R Z1441 u90 90),(R Z2487 u128 128),Z3439⟩,⟨(R u7 Z710 7),(R u36 Z1825 36),Z2754,Z3716⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R (R (R Z2141 u10 10) u44 44) u58 58),(R Z2883 u64 64),Z3875⟩,⟨Z1183,Z2349,(R u57 Z3123 57),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z4077,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1213,Z2379,Z3211⟩,⟨Z526,(R u31 Z1554 31),Z2588,Z3519⟩,⟨Z769,(R u37 Z1912 37),Z2784,Z3763⟩,⟨(R Z964 u67 67),(R Z2221 u123 123),(R u57 Z2927 57),Z3954⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4149,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1251 57),Z2412,Z3330⟩,⟨(R u74 Z574 74),(R u31 Z1574 31),(R Z2646 u123 123),Z3618⟩,⟨Z791,(R u36 Z2029 36),Z2805,Z3806⟩,⟨Z1021,Z2276,(R u121 Z2975 121),Z3983⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1392 u95 95) u123 123),(R (R Z2460 u44 44) u64 64),Z3397⟩,⟨Z644,Z1732,(R u37 Z2703 37),Z3668⟩,⟨(R u1 Z828 1),(R u57 Z2080 57),Z2843,Z3854⟩,⟨(R u7 Z1135 7),Z2333,(R (R Z3101 u123 123) u128 128),(R (R Z4018 u26 26) u90 90)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R Z1472 u30 30),(R u57 Z2497 57),Z3456⟩,⟨(R u7 Z720 7),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2760,Z3722⟩,⟨Z921,Z2154,Z2888,Z3879⟩,⟨Z1189,Z2356,(R u121 Z3137 121),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4059,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1196,Z2366,(R u121 Z3149 121)⟩,⟨Z496,(R u94 Z1534 94),(R u121 Z2523 121),Z3481⟩,⟨(R u71 Z740 71),(R u101 Z1891 101),Z2767,Z3746⟩,⟨Z935,(R (R Z2191 u44 44) u59 59),Z2898,Z3884⟩⟩,⟨⟨⟨Z261,Z4137,Z261,Z261⟩,Z1222,Z2386,(R (R Z3258 u123 123) u128 128)⟩,⟨(R Z540 u67 67),(R u31 Z1559 31),(R (R Z2616 u52 52) u59 59),Z3550⟩,⟨Z774,(R u101 Z1933 101),Z2792,Z3780⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z2255,(R u121 Z2933 121),Z3961⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4160,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u121 Z1277 121),Z2424,Z3338⟩,⟨(R u74 Z588 74),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2680,Z3651⟩,⟨Z799,Z2052,Z2813,Z3824⟩,⟨Z1058,(R u37 Z2290 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3995⟩⟩,⟨⟨(R Z410 u10 10),Z1428,Z2468,Z3427⟩,⟨(R (R Z673 u10 10) u30 30),Z1765,Z2722,Z3703⟩,⟨(R u65 Z849 65),(R u121 Z2102 121),Z2859,Z3862⟩,⟨(R u7 Z1148 7),Z2341,(R u57 Z3106 57),(R (R Z4028 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4070,Z141,Z141⟩,Z1200,Z2370,(R (R Z3179 u58 58) u64 64)⟩,⟨Z503,(R u94 Z1541 94),Z2541,Z3506⟩,⟨Z758,Z1905,Z2771,Z3756⟩,⟨Z947,Z2201,(R Z2909 u128 128),Z3940⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4141,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1226,Z2394,(R (R Z3263 u95 95) u123 123)⟩,⟨Z551,(R u31 Z1564 31),Z2626,Z3589⟩,⟨Z778,(R u101 Z1939 101),Z2796,Z3786⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z2262,(R u121 Z2941 121),Z3972⟩⟩,⟨⟨(R u7 Z342 7),(R u31 Z1353 31),(R Z2434 u103 103),Z3373⟩,⟨Z605,Z1712,Z2688,Z3656⟩,⟨Z803,(R (R Z2059 u100 100) u103 103),(R Z2829 u39 39),Z3829⟩,⟨Z1092,(R u101 Z2310 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4001⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z1438,(R Z2484 u128 128),Z3434⟩,⟨(R u94 Z681 94),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u101 Z2742 101),Z3712⟩,⟨(R u82 Z897 82),Z2117,(R (R Z2880 u52 52) u64 64),Z3868⟩,⟨(R u71 Z1167 71),Z2345,(R u57 Z3116 57),(R (R Z4032 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z158,Z4074,Z158,Z158⟩,Z1206,Z2375,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z522,(R u94 (R Z1549 u90 90) 94),(R (R Z2566 u18 18) u58 58),Z3512⟩,⟨Z764,(R u37 Z1909 37),Z2780,Z3760⟩,⟨Z954,(R Z2217 u123 123),(R u57 Z2924 57),Z3945⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4145,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1235,(R Z2408 u39 39),Z3322⟩,⟨(R (R Z571 u28 28) u44 44),(R u31 Z1569 31),(R Z2642 u123 123),Z3615⟩,⟨Z787,(R u36 Z2023 36),Z2801,Z3792⟩,⟨Z1005,(R Z2271 u100 100),(R (R u121 Z2945 121) u123 123),Z3977⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1389 u95 95) u123 123),Z2450,Z3386⟩,⟨(R Z621 u5 5),(R u36 Z1727 36),(R Z2697 u100 100),Z3663⟩,⟨(R u1 Z823 1),(R u57 Z2070 57),Z2837,Z3833⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2329,Z3098,Z4011⟩⟩,⟨⟨(R u74 Z470 74),(R Z1444 u90 90),Z2488,Z3443⟩,⟨(R u31 (R u7 Z713 7) 31),(R u36 Z1831 36),Z2755,Z3718⟩,⟨Z917,(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R Z2884 u52 52) u64 64),Z3876⟩,⟨Z1184,Z2351,(R u57 Z3124 57),Z4042⟩⟩⟩,⟨⟨⟨⟨Z184,Z4078,Z184,Z184⟩,Z1215,Z2381,(R u31 Z3226 31)⟩,⟨Z529,(R u31 Z1555 31),Z2594,Z3528⟩,⟨Z770,(R u37 Z1913 37),Z2786,Z3764⟩,⟨(R Z966 u67 67),(R Z2222 u123 123),(R u57 Z2928 57),Z3956⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4154,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1253 57),Z2414,Z3331⟩,⟨(R u74 Z575 74),(R u31 Z1577 31),Z2674,Z3619⟩,⟨Z794,(R u36 Z2030 36),Z2806,Z3816⟩,⟨Z1028,(R u37 Z2278 37),(R u121 Z2977 121),Z3984⟩⟩,⟨⟨Z386,(R (R Z1393 u95 95) u123 123),(R (R Z2461 u44 44) u64 64),Z3401⟩,⟨(R Z646 u69 69),(R Z1737 u33 33),(R u37 Z2706 37),Z3670⟩,⟨(R Z833 u18 18),(R Z2086 u33 33),Z2850,Z3858⟩,⟨(R u31 (R u7 Z1137 7) 31),Z2335,(R Z3102 u123 123),(R (R Z4019 u26 26) u90 90)⟩⟩,⟨⟨(R (R u74 (R Z490 u66 66) 74) u90 90),(R Z1499 u95 95),(R u57 Z2499 57),Z3458⟩,⟨(R u31 (R u7 Z722 7) 31),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2762,Z3724⟩,⟨Z922,(R u74 Z2158 74),Z2891,Z3880⟩,⟨Z1191,Z2358,(R u121 Z3138 121),Z4046⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484982 ok2484982)
