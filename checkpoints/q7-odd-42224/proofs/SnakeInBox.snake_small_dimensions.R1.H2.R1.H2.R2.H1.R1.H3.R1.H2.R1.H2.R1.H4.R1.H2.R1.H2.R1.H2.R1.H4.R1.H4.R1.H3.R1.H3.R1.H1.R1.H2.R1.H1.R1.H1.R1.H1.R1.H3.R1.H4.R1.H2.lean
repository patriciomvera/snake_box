import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2458819 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 125359358771296) (lf 141839281831940) (lf 141839281831940)) (lf 1515685) (lf 139103322218701) (lf 17114816731)) (node (lf 118209782210711) (lf 35738356162593) (lf 130307497681093) (lf 3260687)) (node (lf 11476967587) (lf 1679555) (lf 7449960491) (lf 1695879)) (node (lf 1342130966160039970) (lf 1810643) (lf 508967238281003088) (lf 16912842876))) (node (node (lf 22541666230281) (lf 9076653869361651925142) (lf 123710025195679) (lf 69827243663423)) (node (lf 51131384602653) (lf 1614019) (lf 128108608413863) (lf 3326257)) (node (lf 15369281699) (lf 7315628109) (lf 68727060930637) (lf 1695768)) (node (lf 4228243495) (lf 8191327264458147414166) (lf 1007715) (lf 12885549120))) (node (node (lf 1433745) (lf 68723839311901) (lf 436899747296051232) (lf 9445881521099733975230)) (node (lf 12819112095) (lf 1468220762757857351) (lf 62129454243881) (lf 3211601)) (node (lf 10847144912193109418018) (lf 1712335) (lf 139104127590605) (lf 14362001436)) (node (lf 62126769446953) (lf 15101272279) (lf 1728691) (lf 16107724912))) (node (node (lf 10805715081) (lf 69823216672815) (lf 6778806307) (lf 1157564758318907584)) (node (lf 35736342732817) (lf 110514274869385) (lf 132506789404873) (lf 3211631)) (node (lf 57727649128487) (lf 123709085556937) (lf 140203907735787) (lf 125355600674856)) (node (lf 106114751733905) (lf 16846119067) (lf 16577781975) (lf 15301640271)))) (node (node (node (node (lf 872488965) (lf 139653010145376) (lf 872488965) (lf 872488965)) (lf 30239992635415) (lf 53332690034775) (lf 68727664902236)) (node (lf 48929945346057) (lf 35738289045536) (lf 1044961022799544484) (lf 3277083)) (node (lf 12013854883) (lf 1925327) (lf 16846266603) (lf 15436144742)) (node (lf 128654538793122) (lf 1810629) (lf 132507192107241) (lf 109963377180726))) (node (node (lf 9740205152083120300036) (lf 12953526455) (lf 140202699612375) (lf 572024230804963390)) (node (lf 2214846491) (lf 1613893) (lf 9076870068535266394278) (lf 3227973)) (node (lf 15369347237) (lf 14027432077) (lf 132507057873125) (lf 15435874328)) (node (lf 12819243183) (lf 9076798001593970114710) (lf 811059) (lf 125357211287616))) (node (node (lf 1695919) (lf 4362592287) (lf 123710025179345) (lf 141304359002353)) (node (lf 12819095703) (lf 7896134315035445444742) (lf 7584161893) (lf 3277139)) (node (lf 127005875314855) (lf 1712209) (lf 1957999) (lf 16107044892)) (node (lf 11216124826914795094032) (lf 123159866687688) (lf 974951) (lf 13893173320))) (node (node (lf 14027071633) (lf 140200686117047) (lf 15772459235) (lf 3195139)) (node (lf 53330676293657) (lf 8560262142083443769540) (lf 132506789388457) (lf 3252619)) (node (lf 468400752277372936) (lf 132506252353737) (lf 140203907735727) (lf 139649252048936)) (node (lf 8855234388183685070992) (lf 53332555816989) (lf 2056315) (lf 16107044943)))) (node (node (node (node (lf 1122439) (lf 139653278580836) (lf 1122439) (lf 1122439)) (lf 531458844581576726) (lf 69825498701855) (lf 68726725247036)) (node (lf 396334361072549896) (lf 141300197744825) (lf 61029942616103) (lf 3227941)) (node (lf 55528088969251) (lf 1053962173398220994) (lf 16846250155) (lf 229400)) (node (lf 1062946280693907596) (lf 48934106488855) (lf 9445818464107210014896) (lf 123157516910646))) (node (node (lf 1207006482650996740) (lf 549473243426603050) (lf 9371950412022486253726) (lf 141304358985967)) (node (lf 2080595991) (lf 1459221259950268420) (lf 9076870067985174806694) (lf 3342663)) (node (lf 56627600613411) (lf 15906611405) (lf 130307900350637) (lf 11274616860)) (node (lf 16040452263) (lf 53332287348761) (lf 2023651) (lf 139650862661696))) (node (node (lf 2214731785) (lf 69823350956087) (lf 8302034753247350751392) (lf 141304358904001)) (node (lf 18144022470681) (lf 40136939708425) (lf 7047258153) (lf 3244383)) (node (lf 8486285992611741450374) (lf 53331750395921) (lf 62129856897071) (lf 100066832859176)) (node (lf 106114751783081) (lf 6241869851) (lf 8523800663) (lf 126457259802696))) (node (node (lf 1237015) (lf 140200551833759) (lf 15772442787) (lf 3293443)) (node (lf 123708011454623) (lf 8560262142083443753096) (lf 1080992019110232232) (lf 1105948)) (node (lf 128105521160359) (lf 8265082710607389065360) (lf 8855513644349823500462) (lf 13423181896)) (node (lf 3691405347) (lf 68725987057693) (lf 1024123) (lf 17046683727)))) (node (node (node (node (lf 1122313) (lf 138554572243056) (lf 1122313) (lf 1122313)) (lf 105015642841239) (lf 105785658228184424664121374) (lf 140754468946140)) (node (lf 6107144219) (lf 1153027620231119008) (lf 4353927054535982596134) (lf 3195179)) (node (lf 11342749859) (lf 7315529805) (lf 68727060930667) (lf 12885426200)) (node (lf 3288719403) (lf 4353827965996922093590) (lf 9445818463007429755056) (lf 138550679928886))) (node (node (lf 647199) (lf 549473242755448858) (lf 53332689952801) (lf 140204310257855)) (node (lf 6375858207) (lf 15369609413) (lf 57731273498697) (lf 3260747)) (node (lf 56628540137507) (lf 663631) (lf 132507057823917) (lf 1597468)) (node (lf 35737416622121) (lf 6510288969) (lf 2056403) (lf 14362894422))) (node (node (lf 5436088337) (lf 4228309023) (lf 9445746396616225063072) (lf 141304224555201)) (node (lf 53330676293663) (lf 3837319128084159971336) (lf 7047028777) (lf 3342687)) (node (lf 1384489) (lf 62128917192721) (lf 110620845065368920025317422) (lf 11274936360)) (node (lf 132503030833321) (lf 16846135515) (lf 7986667575) (lf 14362001487))) (node (node (lf 30238650343447) (lf 1144019871287591070) (lf 486445941139456036) (lf 3326221)) (node (lf 2617548835) (lf 745551) (lf 7315742819) (lf 12886007872)) (node (lf 8560118005452542083208) (lf 1522266157846519826) (lf 62129856946257) (lf 15033794656)) (node (lf 1466531) (lf 139103322218715) (lf 17114833147) (lf 126458199326806))))) (node (node (node (node (node (lf 1335431) (lf 126458870415456) (lf 1335431) (lf 1335431)) (lf 12349489316) (lf 16980353229) (lf 1144052860663447770)) (node (lf 100066162565254) (lf 292768064666468384) (lf 130307766132901) (lf 3293455)) (node (lf 12013838499) (lf 1794253) (lf 4501501009324950700074) (lf 14362402902)) (node (lf 96218878664867) (lf 1728709) (lf 508967238281003056) (lf 17047060606))) (node (node (lf 40133852274697) (lf 9076626847213796245654) (lf 140202833862871) (lf 69826438225983)) (node (lf 414364153214640154) (lf 1630403) (lf 131407143526599) (lf 3350935)) (node (lf 11611218085) (lf 14027432133) (lf 68726792429645) (lf 14362001432)) (node (lf 7449468967) (lf 9076798002144061571222) (lf 1007699) (lf 13893107776))) (node (node (lf 1695889) (lf 1564735) (lf 123710025212121) (lf 9445881521099197104318)) (node (lf 14966595743) (lf 1468229558850879559) (lf 7047274569) (lf 3342673)) (node (lf 100616656707747) (lf 1695943) (lf 139104127590573) (lf 15033171996)) (node (lf 62125695639569) (lf 14564384969) (lf 1126035161941164210) (lf 16913031292))) (node (node (lf 11879456905) (lf 69823216672799) (lf 7181492323) (lf 1157563658807279808)) (node (lf 53330676293661) (lf 119311039013063) (lf 132506789404841) (lf 3285391)) (node (lf 26940786647049) (lf 132505178579145) (lf 132507192090799) (lf 126455112319016)) (node (lf 132504104607913) (lf 9224371956933029675162) (lf 16577781943) (lf 15302516836)))) (node (node (node (node (lf 2483101701) (lf 126459138850916) (lf 2483101701) (lf 2483101701)) (lf 34638307581975) (lf 69825498701915) (lf 68727664902204)) (node (lf 17593863946248) (lf 35738154827808) (lf 1062975421309026468) (lf 3326235)) (node (lf 15235113123) (lf 1794243) (lf 15906726059) (lf 16107233392)) (node (lf 792728653582860428) (lf 120960776290500) (lf 132507192107185) (lf 12214460470))) (node (node (lf 110512261177481) (lf 12416639145) (lf 140202699579551) (lf 572024230268092478)) (node (lf 2214846487) (lf 55530505183301) (lf 8781695141208057757862) (lf 3342661)) (node (lf 1026915284316102818) (lf 14832738501) (lf 139104396091627) (lf 16107044888)) (node (lf 11745452199) (lf 1777753) (lf 679987) (lf 126456722931776))) (node (node (lf 927837191354318982) (lf 8523358271) (lf 123710025179297) (lf 141304359002337)) (node (lf 14966579351) (lf 8486430125394151096454) (lf 62129454227529) (lf 3342675)) (node (lf 100617059360931) (lf 53331750395977) (lf 62129856929895) (lf 16912449564)) (node (lf 11216124835161333678096) (lf 1794139) (lf 974935) (lf 117661166649416))) (node (node (lf 14027202705) (lf 140200686117039) (lf 15369789603) (lf 3227907)) (node (lf 53330676293649) (lf 7969930299079227113608) (lf 128108474212521) (lf 3187075)) (node (lf 468400752277356552) (lf 123709085524113) (lf 140203773485287) (lf 12215222326)) (node (lf 8855301943827497287824) (lf 68725718605853) (lf 8523849851) (lf 16107823216)))) (node (node (node (node (lf 1237127) (lf 131956831289446) (lf 1237127) (lf 1237127)) (lf 531454995955236886) (lf 69825364451415) (lf 141304224768237)) (node (lf 48380659310600) (lf 141300197695665) (lf 61029808365639) (lf 3309861)) (node (lf 55528088969221) (lf 1679437) (lf 9224444023324234498218) (lf 11274616856)) (node (lf 1062944631225090188) (lf 52232641372183) (lf 8892402629997261095088) (lf 125356540198966))) (node (node (lf 11543904397) (lf 549473243426603034) (lf 1843297) (lf 141304358985919)) (node (lf 6375596059) (lf 13758963909) (lf 1908841) (lf 3162443)) (node (lf 30239724216359) (lf 14832738445) (lf 139104127639725) (lf 1409052)) (node (lf 16040583343) (lf 5973401673) (lf 2023635) (lf 13423370312))) (node (node (lf 3288473609) (lf 69823350956079) (lf 9445746397716005191840) (lf 141304358772929)) (node (lf 35736342749213) (lf 3837319128084159971396) (lf 7584161865) (lf 3277151)) (node (lf 8486322021408760414342) (lf 62128917192777) (lf 69826572574767) (lf 105564391079976)) (node (lf 132503030849705) (lf 6376087635) (lf 8523800631) (lf 131954818023496))) (node (node (lf 17044108140563) (lf 864796144030826654) (lf 1876069) (lf 3326211)) (node (lf 123708011454609) (lf 647245) (lf 1080992018976014504) (lf 11275395112)) (node (lf 6789194545579406164104) (lf 1728595) (lf 9372026984762365821102) (lf 1409103)) (node (lf 3691405331) (lf 68725718491165) (lf 8523833451) (lf 17047347326)))) (node (node (node (node (lf 22541666164741) (lf 139654083887216) (lf 22541666164741) (lf 22541666164741)) (lf 105015642742935) (lf 105785658223678075989245982) (lf 139105000063196)) (node (lf 10404368998033204142098) (lf 1153027620231053472) (lf 4353900032388126785574) (lf 3309867)) (node (lf 125905424130211) (lf 5436448781) (lf 68726792478821) (lf 1597464)) (node (lf 3288719399) (lf 4353854988144777674774) (lf 1007735) (lf 139650191573046))) (node (node (lf 647215) (lf 4362575901) (lf 436900847076180048) (lf 140203773386943)) (node (lf 3468267126628559306774) (lf 1026932878649893058) (lf 57731273498665) (lf 3293515)) (node (lf 56628540203047) (lf 647239) (lf 139104396091597) (lf 13422362652)) (node (lf 62125695688745) (lf 53332287234073) (lf 2056371) (lf 15033983072))) (node (node (lf 5436219409) (lf 8523341879) (lf 1859683) (lf 141303419248833)) (node (lf 18143888220177) (lf 3837319128084159954952) (lf 132506789404901) (lf 3178861)) (node (lf 26940786663461) (lf 101553310987325458780586000) (lf 110621361578709332567638062) (lf 13892911144)) (node (lf 106114751766673) (lf 14967070931) (lf 17114783975) (lf 14362992726))) (node (node (lf 47830836387863) (lf 1581121) (lf 468429893160960036) (lf 3162383)) (node (lf 3422855203) (lf 876623) (lf 7315742763) (lf 1597575)) (node (lf 8560118009301034123400) (lf 1761491) (lf 62129856946225) (lf 15302230116)) (node (lf 12282388643) (lf 16980353243) (lf 16980599019) (lf 131955757547606))))) (node (node (node (node (node (lf 1597603) (lf 131956428636256) (lf 1597603) (lf 1597603)) (lf 1499191) (lf 1135030266232520908) (lf 2072701)) (node (lf 117658348609670) (lf 35738289143856) (lf 1062977070778040516) (lf 3326223)) (node (lf 15235063971) (lf 1925325) (lf 16040960235) (lf 15033491552)) (node (lf 129204227498147) (lf 1810649) (lf 508967238012370992) (lf 105565330604086))) (node (node (lf 40134926016521) (lf 9076653869361651826838) (lf 123710025162911) (lf 572024230805094494)) (node (lf 414364153214640140) (lf 1728707) (lf 135805726941383) (lf 3178821)) (node (lf 125905692598437) (lf 14832771277) (lf 13429734148749317144652) (lf 15033171992)) (node (lf 7449600047) (lf 9076770979996205891734) (lf 1007667) (lf 117660629778496))) (node (node (lf 1433759) (lf 4362592311) (lf 123710025212113) (lf 9445881518900173848766)) (node (lf 10671579287) (lf 1468229559387799623) (lf 7047274537) (lf 3195219)) (node (lf 127004935774371) (lf 1827023) (lf 130307497500845) (lf 15301640220)) (node (lf 62126769446929) (lf 123709622509769) (lf 2023543) (lf 17047249022))) (node (node (lf 14026940553) (lf 106115691372719) (lf 6913024035) (lf 3162371)) (node (lf 35736342700049) (lf 114912455614601) (lf 128108608430249) (lf 3309935)) (node (lf 468400752277372964) (lf 132506252353741) (lf 140203907735783) (lf 131952670539816)) (node (lf 132503030800529) (lf 1810525) (lf 16577650871) (lf 15435874383)))) (node (node (node (node (lf 4630585349) (lf 131956697071716) (lf 4630585349) (lf 4630585349)) (lf 279253416822489110) (lf 69825498701911) (lf 68727664771132)) (node (lf 48380659310614) (lf 106115691389105) (lf 1062977070777794724) (lf 3178785)) (node (lf 8338730055520019054755) (lf 1925315) (lf 16040943843) (lf 16912539772)) (node (lf 1062946280693907620) (lf 1761367) (lf 132507057856689) (lf 13893025846))) (node (node (lf 92368641532038) (lf 12953526441) (lf 8265145767599913156766) (lf 572022031244836926)) (node (lf 4228128799) (lf 55530236715013) (lf 9076843046387410583718) (lf 3211591)) (node (lf 1368103) (lf 15906480325) (lf 132507057873069) (lf 16912449560)) (node (lf 12819226795) (lf 53332287348809) (lf 549504032302579762) (lf 131954281152576))) (node (node (lf 1187857) (lf 35738356211759) (lf 123710025113761) (lf 141304359002305)) (node (lf 14966841503) (lf 8486466157489704943750) (lf 62129454227497) (lf 3277149)) (node (lf 127005875298467) (lf 62127843418185) (lf 69826572574827) (lf 17046683676)) (node (lf 106114751783085) (lf 6376104027) (lf 974903) (lf 123158724870216))) (node (node (lf 1812127763) (lf 140200686117023) (lf 15772475619) (lf 3252619)) (node (lf 87046200935750735069642768) (lf 8560262138234951729288) (lf 132506789159081) (lf 3219847)) (node (lf 101716705222823) (lf 132505178546321) (lf 140203773485231) (lf 12886310976)) (node (lf 1466419) (lf 68725987057741) (lf 8389615723) (lf 16912449615)))) (node (node (node (node (lf 1368199) (lf 138553901154406) (lf 1368199) (lf 1368199)) (lf 531458844581478422) (lf 69825364418591) (lf 1153060609606910172)) (node (lf 1269787) (lf 869299194036617376) (lf 61029808136231) (lf 3227943)) (node (lf 1315073083908046852) (lf 5436448837) (lf 1941613) (lf 1409048)) (node (lf 1062946280693858444) (lf 4353854988144777773126) (lf 9445818464107209818288) (lf 126456051843126))) (node (node (lf 13691388045) (lf 549473243426537498) (lf 53332690051153) (lf 140204578824415)) (node (lf 4228112407) (lf 125907840344261) (lf 62129454243941) (lf 3195211)) (node (lf 56628003282983) (lf 8707854109071898083468) (lf 139104396091621) (lf 12214255644)) (node (lf 8781505959783715651750) (lf 48934106505241) (lf 2023603) (lf 1597519))) (node (node (lf 5435957257) (lf 69823350956063) (lf 9445746397716005126304) (lf 141304224686305)) (node (lf 35736342749209) (lf 3246987285079943315464) (lf 7584161833) (lf 3293535)) (node (lf 8486322024707362447494) (lf 53331750363153) (lf 69826438324327) (lf 13087604776)) (node (lf 132504104607919) (lf 6376087579) (lf 7986798679) (lf 138551887888456))) (node (node (lf 30238247673875) (lf 1144019871287656622) (lf 59930162274341) (lf 3350935)) (node (lf 105563922088080) (lf 745549) (lf 1925227) (lf 1409159)) (node (lf 8560118009301034123428) (lf 6107619411) (lf 9372022478413690945710) (lf 1695916)) (node (lf 417827) (lf 12839366271999406604316) (lf 8523833435) (lf 123159664394326)))) (node (node (node (node (lf 40133852209157) (lf 139654889193596) (lf 40133852209157) (lf 40133852209157)) (lf 7010591510958326464662) (lf 123710025195735) (lf 140754468831452)) (node (lf 1294491) (lf 9445602264933327044768) (lf 4353927054535982366758) (lf 3178801)) (node (lf 11611185315) (lf 6241755205) (lf 68727060930661) (lf 13422362648)) (node (lf 4228259887) (lf 122610110881991) (lf 974947) (lf 13087801408))) (node (node (lf 1216014783430770704) (lf 8389140541) (lf 436900847076180000) (lf 9445881521099734106334)) (node (lf 10805829787) (lf 1630279) (lf 7584161895) (lf 3342667)) (node (lf 10846928735012546469922) (lf 778319) (lf 139104396091565) (lf 647196)) (node (lf 62126769446959) (lf 6510288921) (lf 1859795) (lf 15302418532))) (node (node (lf 10805715085) (lf 8523341871) (lf 6913040483) (lf 1157564759124345024)) (node (lf 35736342732825) (lf 114912455614661) (lf 128108608659657) (lf 3309933)) (node (lf 22542605918217) (lf 101553901283135817486237712) (lf 110621361574202983892762670) (lf 117659019165736)) (node (lf 132504104607917) (lf 16846151899) (lf 17114783959) (lf 15033172047))) (node (node (lf 47832447000599) (lf 35738356260913) (lf 486444291670442020) (lf 3211535)) (node (lf 2886000675) (lf 1486246157188972620) (lf 7449960547) (lf 13422878792)) (node (lf 8560118009301034107016) (lf 1794259) (lf 62129856716849) (lf 15436447846)) (node (lf 1515699) (lf 15101305037) (lf 16980599003) (lf 138552827412566))))) (node (node (node (node (node (lf 13020446854) (lf 138553498501216) (lf 13020446854) (lf 13020446854)) (lf 34638307680279) (lf 1826911) (lf 68727732019293)) (node (lf 18143619768329) (lf 35738289143840) (lf 1062977070778040484) (lf 3244315)) (node (lf 11476983971) (lf 1794255) (lf 15906726115) (lf 15301927012)) (node (lf 129204361715875) (lf 1777861) (lf 508966138500743216) (lf 13087719478))) (node (node (lf 40134926082057) (lf 9076653868811560468630) (lf 140202833862815) (lf 572024230805094462)) (node (lf 1302559) (lf 1859779) (lf 9076870068535266394310) (lf 3195205)) (node (lf 15369314469) (lf 15906513101) (lf 13429788193594314408012) (lf 15301640216)) (node (lf 11879702695) (lf 9076798002144061472918) (lf 811091) (lf 123158187999296))) (node (node (lf 1695903) (lf 4362592303) (lf 123710025212065) (lf 9408965512754617893054)) (node (lf 12819095707) (lf 127008023060679) (lf 57731273269289) (lf 3227987)) (node (lf 100617059377319) (lf 1958095) (lf 139104127393965) (lf 15435874332)) (node (lf 11215908654132681310224) (lf 15101272265) (lf 1040503) (lf 13422420040))) (node (node (lf 11879587985) (lf 106115691372703) (lf 15504023779) (lf 3187075)) (node (lf 53328528744465) (lf 128107668906183) (lf 132506789388489) (lf 3342703)) (node (lf 468396903785332744) (lf 132505178579089) (lf 132507192058031) (lf 138549740404776)) (node (lf 132504104607889) (lf 68725987057755) (lf 1144050110474928310) (lf 15436734566)))) (node (node (node (node (lf 4630814725) (lf 138553766936676) (lf 4630814725) (lf 4630814725)) (lf 531458844581576742) (lf 53332690001951) (lf 563017030879117372)) (node (lf 48380189523976) (lf 106115691389089) (lf 1892455) (lf 3277089)) (node (lf 1351717) (lf 1925339) (lf 16040943787) (lf 17046757502)) (node (lf 8707655931444491223180) (lf 52232775720983) (lf 9445818464107210014928) (lf 117659958689846))) (node (node (lf 109960827576454) (lf 105565532897448) (lf 9371954918371161129118) (lf 4686022498755334094910)) (node (lf 6375612447) (lf 1459208065542299652) (lf 9076870068535266164902) (lf 3227975)) (node (lf 30239321546787) (lf 13758931085) (lf 139104127639781) (lf 17046683672)) (node (lf 16040452267) (lf 6510288983) (lf 2056439) (lf 138551351017536))) (node (node (lf 1140957193) (lf 35738356211743) (lf 9445746397716005191888) (lf 141304358904033)) (node (lf 1318945) (lf 1646665) (lf 7047258185) (lf 3211615)) (node (lf 6715398561535624495238) (lf 62128917192781) (lf 69826572574823) (lf 11544100904)) (node (lf 132503030849709) (lf 6241869907) (lf 8523800679) (lf 125357748158536))) (node (node (lf 5570224147) (lf 140200551833775) (lf 15504007331) (lf 3285391)) (node (lf 87046201075363972919820304) (lf 8560262142083443769480) (lf 1049465172316979368) (lf 1105944)) (node (lf 97318121824393) (lf 132506252353681) (lf 140203773452463) (lf 1597612)) (node (lf 450611) (lf 53332555702301) (lf 8389615707) (lf 16913129596)))) (node (node (node (node (lf 1630343) (lf 139653412798566) (lf 1630343) (lf 1630343)) (lf 135802102669479) (lf 105784551419033653416149022) (lf 140754468946156)) (node (lf 1946378259) (lf 1153027620231119024) (lf 4353927054535982596166) (lf 3309863)) (node (lf 95119098552483) (lf 6241787981) (lf 62129722712165) (lf 12214255640)) (node (lf 1433647) (lf 4353854988144777773078) (lf 9445818464106941382832) (lf 131953610063926))) (node (node (lf 647185) (lf 549472143243821082) (lf 53332690051105) (lf 140204578693311)) (node (lf 6375596055) (lf 15369576645) (lf 7047274597) (lf 3244363)) (node (lf 56628540153895) (lf 1695823) (lf 132507057823949) (lf 12885426204)) (node (lf 1450033) (lf 5973401625) (lf 2056419) (lf 1695939))) (node (node (lf 3288604689) (lf 4228309039) (lf 9445746397715736690848) (lf 141304224686273)) (node (lf 53328528793625) (lf 3837319124235667931144) (lf 62129453998121) (lf 3318163)) (node (lf 8486322024707295297670) (lf 62127843385361) (lf 69826438291503) (lf 109962437656616)) (node (lf 106114751766697) (lf 14967087323) (lf 7986798647) (lf 139651399532616))) (node (node (lf 47830433718291) (lf 1144019871287656606) (lf 486445941139456068) (lf 3211529)) (node (lf 1335331) (lf 876621) (lf 7449976939) (lf 12214919222)) (node (lf 8560081976655523119240) (lf 5839151123) (lf 1974385) (lf 14362706006)) (node (lf 1499315) (lf 15101305051) (lf 1040507) (lf 125358687682646)))) (node (node (node (lf 40134925950981) (lf 9076653869361651925158) (lf 140202833862875) (lf 2089087)) (node (lf 51129505521691) (lf 1153027619828400288) (lf 128108608643239) (lf 3309873)) (node (lf 125905692565667) (lf 7315497029) (lf 62129722662989) (lf 647192)) (node (lf 7449485359) (lf 9076798002144061571270) (lf 974899) (lf 109964048269376))) (node (node (lf 1302673) (lf 8389107741) (lf 436900846807679008) (lf 9445881521099734106302)) (node (lf 10805829783) (lf 56630687899719) (lf 62129454243913) (lf 3178833)) (node (lf 10847144907794660253730) (lf 909391) (lf 132507057627309) (lf 1695772)) (node (lf 35737416572945) (lf 5973286937) (lf 1859763) (lf 15436636262))) (node (node (lf 14026940557) (lf 8523341855) (lf 7181475939) (lf 1157564759124213952)) (node (lf 53328528777241) (lf 128106595147973) (lf 128108608659625) (lf 3342701)) (node (lf 26940786663433) (lf 101553901350691461298487312) (lf 132507192090855) (lf 123156577386536)) (node (lf 132503030833297) (lf 14698569883) (lf 17114783927) (lf 15034081376))) (node (node (lf 47832446984211) (lf 35738356260897) (lf 486445941139210276) (lf 3244303)) (node (lf 11208532131) (lf 1695949) (lf 8255299691) (lf 1105999)) (node (lf 1400875) (lf 14698602707) (lf 62129722499121) (lf 16107536496)) (node (lf 1466533) (lf 16980386013) (lf 17114816747) (lf 139652339056726))))))
set_option maxRecDepth 524288 in
private def p2458819 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4324c2c5a908f11a1e2118369078a113a0e7c1df039e012a335c185021909de04d80010cd61a1a13ac277008a09d235ac2fd0ab21ad437686e0930725443c149818bca0204110497f87b20f5c320419186620ccc0c8497d8ad216524bdc5eb0c1125e619283310b2925de29c848c821304242e14413882a104c43e497588d6122a346c68d007925ce03889008d1b19ec375868c92e314e4092848c9287189c2a48590874f15ac31f43a1874216cc1d346e38bc20b1c1d346818dc61a02472c56511ca250a4b7c5150c1124562e3891492db043c0ca49658a7e16524acc95912c925ae27085650b2d25a622380f310aa05f42b4864292cf006417749658b2e166419885050621258e038839692c31524435495f84ce0994025495d868e0d143c6875b0fce190c121885292b716e431e485f90be1364261876292b30a8415182e890bf217c3ab464584de09c402546438c8a16bc3214957868e0d042cb495586a6161a4a9c4e7090925462f5860c929f119c4a1494d80e2101c1d1494b8bca170a4a4c37508120e524a3c5eb0c511996375866500011aa637486a8928b01f404749438bb61594253494183ae0a5a49fc061005d24f62f8893b87e2183235ec6bd05f924e62d9838a926f0fec1f1493586aa0b62499c5bd096124c62318465107924be03c8075108524b61a982da92530aa428a848a9217050c43d48ff80fa176410841db857e126a0e6c1db039a012a41ac1c7106a00f245dc5490b2921061dd8910905f1cbc3a688950c26242c494820110821f5c417876911fe244406e88bb101120be38787c5105d210644a890b0c261f143878841078e202406f88ff0ed220be417822b0f621e6c495c2451095242e2fc890a925317e43e2870f0b76001c4588782917719643d8486d912a184c2fc87f30f8a22ec38785b7057221b4245490b87560efc42087d68cfb19f401e48958bf21fcc3e288bb12162252417c5bb045a20ba493c2bf124b117424b492383d20a6a490c13703de09142e6820e923f052410f491d81c60a2a48dc5bb1233049c1168202922f0d4c220484b8476212a48ac5cd0f351ade35b82fc9097037414346b385fa212c359491388ba11da488c0df121f009c049490d89be121a485c5470f0524262a3861c908317e43e287f3117617ec2dc8840920f050c10f46cd8572122a35cc6cd0cdf0bf433786b8920b04cc12b820e91ff1f143f988bb0126009c3eb808d00e223fc3d882290f3601f43ff84030f8a1fcc45d89038b720acc1e1838a91ff17ec0ac85bb0b5e09ec11d822f11fe0a1c0db82430f06089c0c681898356041c0c44901804e0efc04748ff8516037439748fd8b4211e226bc4d706a60b6247dc4670bc20b1c26e84ac90a7175c42948f9826e131c0b348b99172185c19588ba91ef147430548f58186019c02548f385720e2a478c467056e137424448ef8a56163a476c251050923ae1be838a91d3074c02548e78a5211a424248e58b6e18fa420c84105660e2a471c1e703aa012a470c36d0095199e33386b305f9237e22e847891bb07141ac858691b717ac30540c7818e027245cc61d0c3214ac29d88b8905b174c128854f098220b246cc05300a20a2246bc4f709fa11da316c2d700aa0b4a315c62d0b3618aa46ac5f70461234e2cf85a50c5123462b481d30b2d233e2e9825b0421233615b84849197153c2c048778c9a21da464c23d0e59231e11d8710918b11ac24348c38d6a0bf2460c4230bba190245fc25b0f6122f62068628917717ec45cc5fd062121e63a1874b0e9a1ccc325887882fb09ac136804a82f705ec07f817c916f0764092817c916b0dec2ee83a4916704a42a184869163047410148af8bf21852456c2c70bc20e92455c5f10c1921e62fc887891530adc24448a784d2177c31f48a588ba12dc23d48a3800e0a8415182ec914307dc10142258b6a089244fc1a90182012a44ec1190405226e0fc8202913314f430b4897856e122a44ac6170c3a17ec42048938bba0e8a448c1d7024608b40b9488f911e075c0ec87ac911f1db40f1877e911b150c30b46998dda1a62445c1230ef522262de838a910f192c3d348858bba18f2441c1e30b2d220612d862890ff15442a5887d807a0bf433e86ed0d6921ee10f82230192021243cc6170c3214cc42048778bf2185a43ac37b074920be417820290e703140414871881a10f2437c0dd051521b6090800690d7101c312486986f60e8a433c137093121961db87ca90c70dec1cf48618a2a182a42fc4c50fa121762eb84990b52084a42dc51507ca1842342c6b10ceb00f433a868490b30fc421e4157820e055a42bc1dd0535215607880f30095214e09b820e90a314e40948486909f175c4164101832a06440808188909b03a41434845824e2112425c6670db71b6c293484981c60a1a423c22d052d211627481e502fa01942cc4843800200f433486ed0cf919b6000866b8cda19aa420c3fb08060c4241fc03f008209ca41ec00105fa19ac37486b6907717c430548398be220de11e860a839300f40e488358cf61bac34e4833824604a427748318246080a417c119000d0c361868006905b04dc24c85a9041d20ae09d8551093120a61cb85ab0421209e1a783ef088120961f484090879208e41183af07721f2a411c7f507661f32410c3af077a1c8a40fc2b70715) (q (ReplayFast.packedGroup 6 0x14843044a87845207dc542c203150704a4540c1210da929fe19c833d087529f619c833f0b0129162308a4494f71f8443e4a798c3a186429d852b0bfa280a53bc023012527fe114829f13fe0a6234ec69d039529d610789a1042129ce0f7821094e303943384a6f8036044c0b54a6d82d603e40b44a6b81ee19b2534c0df0119299e0a0816894cb172424b4a6384b20842530c1f7045209a410f4a5f8fde00143b74a5d8a6a185252dc5fb0bfa26e2528ca5514a1296601080db012526fe4df8a578a7a151c5294a558a6a1504529c7eb000a001a528c80d0fc614ec00286ea949f06dc14d49bd937a1db2526c0e90515292e0e0876c9493277c1454a4784c6098433e4a45822211e2521c1f70452080a520c0b50119269639085fb0bfa26924e8c58713a20d6433e4a3f823a1c52424c23b1091002e0b2800b02d128f611d891c9477009c0b34a3988ca126a51bc0e5012528d632686591011221e44387b0946728cc40d8655101128ce3258649100928c619c833f0b0928be0748a2a945b0a9415385c294570ce419e843e94531fc432687a0944f196432b8804944b0c542204a23900204a43bc4a2181aa287e1248286943b1f7432a87e8943706e41238284943328643d886490f59286632686571035285e2a1861a93ef17dc50a808d0bee02dc4fb4a15815a02bc3144a138d1a03ba508c33f067a1892507c5f7082227da4e8c5870b060d3c4e84a0d8bee0974505c5530c4d280e3ad8a02941315242544a078a3e1ada502c24b0c51280e00286d69403092c4ec49ff84ce238a4fec2430c4d27ee2a785cf0c4927e628b845f08f127de12f862892a70ad44a949f5856a137424241eb808a00fc0f549f38032024a4f8c24b109527be14f829904ce07324f6c12d00e2089a4f5c4b10fcd27a61ae86670d7d279e2fb824b117927960fb8169025a088c4f1c071011d2786282857093bf03a406e874293bb1e34002875493b717dc45e49d98bee264a4ebc1290405275625384ad036215ca4e9c24b05090d561aa834b138d27462a686c4917b174445e49938b9e264a4e7c6710d5e0b0a4e6c5d7026e12ec4e5c45d0935272629e861c8d1300f4340869b0d12060404d8238938f102c208887c938b00840738092926724cc1d449c381260234010892e9383006c0b349bf8eea1dfc29d89ac937b18642fe861d1377151c29989b98f46001439c49b783f21dba4dac34f10f926ce20389b1857a0e824d7c0010d3606024d6c0050da926ae2de839e9353070414449a784b6174c0f788cf1342083a4d2c0050e35268e00286ec89af009c1dd84d6934304cc097892e92b30cec34282c483d300fc0f449378ba6083a48bc1bd0a3221f2461c5eb128e0a1c142860d015e0f3420b80570cea1b6243cc71b076e1c02432c787077a1c6a3e2c8210fea0edc39247c38f120efc38b47c18e5e0efc3eb47bf8f7e219438e47bf87660efc39147bd8f7a1c941df87cc8f7b0ef41dc871c8f770e841d185e105951ee623485c28d07102c20686bd0cde1a0c33987b788c216b23dac7610a3a1d92257c6110c160fac1f985ed0d6d12ae25585b1095d1ece39f88788f3b0ee448b40078e16001a3c3c7050f651dbe386879c8e371bbc38d47558dee1e1a39cc6f90edd1c0638187548de31c2439c46ed8de21bb2375c7070dd51ba638786e88daf1bcc36b46d58dea1b52365c6fd0d951bee2fe893686231c0418846a38dfe1a8a151c0170545055e00a8156859b0d0c16642c986860b22165c34305951b2638086c8858b0cec16242c386760b0a160c33b05810c4637d8310800b001418840078f82001a3d9c7bb000d1e763e180068e371c6c00347878f0e001a3b7c79d000d1d563dc80068e731efc00346ed8e72001a375c7bd000d1ba63e280068daf1d5400346d58ede001a365c7b3000d1b263db80068d471ed4003430b8616001a151c2a3000d0a96152800686030c0400342a18542001a153c2a7000d19ce35186728d431a8c350468b8d461a2a33cc6a30cf10bf636b82fc807b1b5c01e40018dae0002363c6d70da90de637483788d2b1ba434a46918dd21a42357c6e90d5d19fe376867e8d8b1bb446146698dda19a2353c6ed0d4d19ee375867a86f31b1c1bc46bb8d960de2341c6c906f119fe362837885fb1aec17e403d8d0600f233dc67b007919c633f803c800319c400046738ce600024abc95712b121e639c887892d3196c4b446b5867e1ad245cc2a1117120ae2eb882a926f0df449b48df896e237a467c1ef119d22de27488b68ab70cfc2ad435d86720d722acc33f0ab1157619f855c88370cf420d4417867a105a20cc33d08310d6e19c835a86bf0ce41af48f5868a23d2458c1f9116100b6008802c805f0044017437186820dc2042c0130109020e009808282af06ac0ab4155802a05520a8c01502a115c61a38570829f00540a7442f868a10ba15dc2a1057515ce1a3857288630d14218442d868a10b2166c2a305990b2615182c88aeb0d1c2ba4153802a054a165c2a3059520be2fc882e927f004449f4873802621ca4cfc54f133b117424c499b8846114a4ccc5e1058e129a340c6810079265e03e8212932b16c424546698cd200024c9c54f0c4d264609b8166931f134426a880c931b16042c3854d038621f24c5c185031926262038646913f019c44f498788d6) (ReplayFast.packedGroup 6 0x1b22450c22b11412f362ef8b6683e707cc5e5c07504252f262ed8b6692671784499493783de24da5e3c64d0c852f163268b66978708b444e459f931e1d9210ac08702d1083610a859f04192f062d4859d041d2efe12182848d9b047c2a286cc977714c45dd48a780fa229a5dec5470a6600125ddc54500092ee630b83310c3124d60128934926f096c49b4bb787f6100c4ee4bb580a6024a5d9c1c30376271a5d8c5f5081618942bc843a864f165c19385909723139c5c84baf8a5215842ca4bad83f21d525d5c629034a18925d4c02101212e9e01e86e4974b009c3c44ba3853e0a640f3817c974314a42434b9f8a56185a5cec81104a21e4a453c02701211a362ed84ab094e16dc23788a7169a053a076c68d01d92e6e2a2848a973304743b74b9791a6214a5cac37b160528260968a08972714fc2968a5e972316f42424b8f89921612505c5d314152cce0108b328777008c1dd4ae380062b8a5c6c343068e12aa341c33d0d05245e0e2891694172844505498d94fa263243fca3110fd2d2e5158b4a87770eec49a4355867a0d5258bc33f162d26d619c89b49053176441443678bb20d9a209c33d0825271e19e89c695c3175457049cb867a272a5b5c7f110f92d8639e887c927b137c5b0490b8006242a2e8c23f127912d625a85d091cb176c4724a798cae29e24c5c5311315295e3288b6a93eb119c4fa49538a6e254a4ccc4e1133129562998a56946b14bc52a4887946a221a5c5c657139126b63ba89ac894300542504b89865e00d2166c01705990b2e00b82ca9317047c4c54b2d8042006c5964b8780ca00b25c2c5330c2d2e0e03e83b114d12e0609b8b2a96ff0fdc1fe800495ef1fcc00286e895c32bdc1cc4ad98b62121a43dc1490bc621ea4e5c40d08162b6243dc4df15c10b265bb887a82f3005c164406380c600bc0bc44b98972272a0edc4b908ba076a5bec2ab055a20f25bdc5eb0c492de631f863d019a10b25bbc013002a088a5bac23f0e6d143628685c2921707ec485490783f6241a5b9c5cf04a6155c3134b718bd6264a44ec1f911392dbe12d89d896db0a841c54b6b84d615a431f4b698b9e249a5b3c347068a18f25b2c0e916b90b9e25482e709612d8e20f86010c81128625082ca80c705d4031817896c3119c08d82a30959268e39f89a2844b0704142421d844a08725afc14f0bc605425aec0270776024a5adc23f0e99256e1a18345068e17744ad83a896b3048444d4b578a5a262a598cb3104252d563288269052d2d4e2f6851b0c152d461f4840b0879118622f8460969b176c5a64b2387d62c8a5a7c561114d199633286a58d4a0aba5a6c56f04d618fa5a5c19d088210f402d80b90ce12d2634a8670968f108c2ee839e968b067c0cd8498968717e432486189563136c55849998abe11b44cc4b4183c608b40ba48e192d62cfc470405580a601542c3494f89b6253a58fcb1f0c152cfe2b285db0c7a033431f4aa995520e5259ec2bf07292cee0ec8590967301040174b37857e0e6a59ac6cf08312cce0738090908704cc0978842966305740474b2b8bae01f41da82bf16552cbe211839f074216e404180c90c812cb60f8867c9657084c594c5ab0731082e1058090964f07c41094b2587ce2c8e2f7860c96430f9c35b40eb837e03ac1454b1f8b4211da58ec2bf07312c6e58484769633094c12a887c922f06f448b887d0bda182a58bc5530a9a21f258ac353097e232a589c0df10b12c460128357161f12fc586c2bf05b1267e25a85cf0a9e2492493c4b5133d17462e8854f124d2c2e1f2860c961316843044b07855211da582c353087d2c0e1d2839f0196020a580c9930b42125a57dc5f315f5281e28b8a0695ff0dec1c54afd8a9e264c31585f3138d2bee2fa887c95f301c41d04af78b4e125a57ac46d0b852bce2fa8624936b0d644da4af1857e125a577c5fd07f61862576c0e9051107860f0829e95d717ec30b4ae9826e265a573c1b30ae12b962fe861895c707e4115890a917314d430b88b90b6e1212570c46709592b7e03884070f752b762f8879895b719a4474c6ad058107960f288e895b30b0435786b68d0b126424b81350d092536046894d08791a1634282c095af02fc0414ad585760e2a569c01b01252b462d28626959f0dd41bb883c959b07ec150496580f601dc42141f183e207cc3344677855e1a9c33b436780fa08520efc1df06ce2592565c42310c52b262b6863e958f17442068624958b147441c4ac383ba0a7a560c12912ed2afe235885089f708c411984fb01361a2c35e4abd838221ba55dc4fd0b5921fe2c3858306b20d3c43f4ab984b6276a55bc1ef04b6214a55ac25904ae19c2559c7dd10f92ac623388508f6f158c2ca40a9849202a414341f583ea1eda054c0a904652abe0cf86b4955b117c23b4aab8fa61fec47d8812920b07bc4824a6383de01e45314aa98b4e126a532c5610bfe18f2523c33f0676116c2338a650fc9118635b84610cd9082e105816894171b145238a0b10f92a9e0dc825305092a9634c867c95471384550c5e308de05342544a9f8be214643054a9d83de214a54dc25b0c4d2a6612d82388a4b149417e86dc952f072c0b44a9580ae024a549c1bf01ca0a2a548c80d1002193c4084a8f81ae01e404846b9877e009c16b43f58d720fd2546c02705b12a2e46787829513))) (q (ReplayFast.packedGroup 6 0x21d242ac441079a106a3f9c1c105151446288810c868b0dec1a2404380862ef23f7c04317751f9e0218ba28fc7010c5bf47df808623823d1c0431171079602181e48f1b010c4ff4775808627ba0e6c0430399001602180048eb7010c4af473f8086227a322c0430c8905f6021817c8e43010c4b441cf8086073a364c04311c51a4e02188548097010c025466388ce14e446644cd89be24f4031434787ba170a1a2c3c3103d0d062668478861301840164307887a0c5c21f404787f6100c4d14043808e1e8c021878d048a1cfc425872080872f4402142ff85a2023a0c7c23f12a1011e5e6804280030004349811480871d6c02187a3008e08f40c780430f4607041a0878d009309141424043808e010c17f830706122f62021c3410f1a07bc02385f1031e1734024804306120d141a3860b0a2a14743f1877513561b245ac846b09161c84461824304b61fcc3218293171204021a0c3410fce1e8a1a0c3070fde011c30283090c061f7c0ac818f0aee09ec0e085b70be20d041a283470c16145428e87e30eea0a14145860d1356121c12180cf07ca190c3318451078e2d2427847ef808e1f9c3d1823d031e1f9c3d181c1068a0d1c14282430496274c3f947e78eea2f9c52147df847a011a3edc52107e618423e4c843042509561208abc808f1fbc12a87a3008e1e343e487df0b9a07bc4538853041e24cc3f387db13b61fcc3268b671791229e1a283470486096c5e387f28f931fbc12a87a30cb2011c3c68341068a0ffc22783c7114e1f22416c137124d011e12a87a30452011c41687e716932d540a686c8905b063c3f780470bf21fcc2d785bb04aa1e8c0ac8049091e2764121821f02a203fc521404784aa1e8c0c781590092011c41685df0bca178c3f987e70452290c04289d90486087407f8b5e905b1c843f782550f462f143f985c7060e0c2417f8bdd03ee08a44d18a59105a1f7c4fec65913d70ffc30c482d8bee063c50780df16a202344138071162e27f4110434381be10f212ac7ef06860954416878c82832d240a04255831e0704183830905fe0952416c243105a0d141a385f913a7177c323482d84961fca1a1c7ef13a61fcc1a182510fbe063c183830905fe268c07189a8890707bc107434384a208140c781c104f605641a08345105a0a243f380cf07fe11441e383c10e4208bc3e484830fb60d0c1014483831e070426a81590aee043c0b2812d16ce2e3430d848309e5274e12287ef040a07bc2fc827b0092011c1a2834710a61f9c2ed8bde868716d40ac834300920d1c2df81f703f21e340a78b8113d5256e083814e918724cc47f87da8fd701c41cd418f91860d1c1a08bdb0fd6063c2c9895b0eea1f7c39087ef036e07743d1895d847a29324adcbdb0fd60d041a3818f0b26163c32787f30cb61e8c0db89d317b61fac1a08347031e163c32d87a3118608f43f748ed8b720ea2461c18f17b61fac1a083470b26163c32b86490fe61e8c0db8bce831f25740c787ef11860d045ed83470fd619542ca81b711da256c3f98bcf860e0c2417f824b04a923b61a08bdb068e1fac32a8595036e0c1c18482ff0f1a23b412ac2550509230e0c787ef12ba230c3f5878d179e1f7c183830905fe21244d14bcf868a0d1c12182510fe619243214bbf848a21224d5c11f0d91230e3f587ef12b61fcc3ef88c304962f5a4adc5df17a5230e183830905fe095611d89a2831f25743f58be50fbe230c0c7878d047a0952476c345068e090c12887f30c9e190a19bc9ab0961095619b8bbf0fe617ac12888ed0c52189c46d8951050e13dc0cf8321079a285402b887c831f2f944ae823d0fd61f7c4618bdb00860bfc12a875b09da08ac5e78775024600bc01a86c902e6041c0c748c38b8e256c32787f284ab1f7c3f58bbf0fe62a9c2f8860b0c1a0c8419b830706120bfc5f481bf1186095433a86d913462c8c43e84f717d6105c3124beb896613e427b851b0fc6139c26d87c915e21f9a461c60d06420cdc3148627118613dc2094be9860e0c2417f872110de268a5dfcbdb0fd60d041a283470c9e165432181b7177d2f96183830905fe17444d14be387ca22aa5f0c13704192f3e0ec877492bb25743ad87a3179b08b45e7495d8f462f6c3f58341068e25745e687de96cf16bc2db8343068e04b409b89ea96ab0d0c1a385b70b5e12c24aecb550f4625743f5493386860d141a38853041e08443f3812d00e224ca4aec78d0b9a05641a18345068e07bc5f087f30ca2190c4ae85db16ce090c5f14be183de0d0c1a2834704b624dc46789db10a604b403887db12661f9a5aac7a30e422f843ef8be50fb62f743ba822917b61fac183830906820bfc1a381dd0b2a2d5432b87f30fde103458989a297cb2f943904be7823a1b225f2c5e506860d141bd886307520f0c03889010f912f761a1834507560edc5ee4be18fd60d045ed8347179b196c5f0859492b70d0c1a283470b8a171c2e485cd0b961fcc3f3878d0fb6190c5e6895b0b6e086c25848a787fe229a597c5dd165d2f8e10785b7025a12c2453c341068a113c22a83c10756033c3ed88a70e4125763c681ef12b92f860ee877497bf09cc3234bdd8fb617944314bdb8fd61dd41838a5517261454183830905fe17c43058bd9847e268a5ebc84d0e412f56274812716812f4e2fc864916cd2f461158bcf913a) (q (ReplayFast.packedGroup 6 0xcda5d3c1270bba2b2c64e82ca8ab70cfc5d3855a8fc71dac3f18779143e091442647e38fc61dac3bb899b83de230612288fe907f0f341cb47e384f60f04211837b112617741d2899b0fc617fc460863d107e03240d9804a93370f04211837b1126266c22780bf1935327e03e87fc986714c4619499b8782266a4bbc4ed024a0adc4bb4c9d98f613ac2df88a8890b2d7c2424bd382922f4a64dc06901e9249e2fc892699330f941a24acb87822b2a64bc39907360f4c20c4a558fde122a528c07d17c119ce339841883cb07940ec80030da926fe52a89bf0a561dfa1a0c5a1068128d651a8a510a562032594c5d916511a1e32786869747193c1b4842317453256011801d10e1324e3988c3b0e65324661d8782991f09143c849898b0a10fc2a4898892ff0f5c30c45718c7e18644bf8bb90c2e141464641af8a1e06bc2b84c8d8622307a645c2450f3129060568a4099131f6443e4c87836e0a2a642c0270e75320e291861099032d4c3bd4c7f942217ac3f64c7d88c211ea624cc490c2d21c61078211027604e449743b1876221c263dc2b709d6049c24485b10b6e11ac51649b581ba26d263cc38b16b30acc5ac4c77856e0bb45c382e898eb16f42378b6c98e7148c5594c718bf62f22637c1ef11fd2abe46d895106420f345574c6d87962d7a583c45d160d31ae33d86bf06bd121629b84848d7713dc345c463092d026e04d868b0d7519fe20b867f0d9d2ca603e8b2898d303741444a098ba6282256fc5f715be233a5cccb990f012ca659488fe98cf148c58c4c17855a0b5a568c07d15a2305c1064ba188d22e82632c3f30a4905ee27681e502f5318e0df8c5c98ab0fcc35a4c538086186a27dc32109f5247e115891e95a3174c56888fe983f001451640ab815628542d2821091a707bc2fb8c53126d154e2a98133183d02c605980b111a60842611c287050a015c62a4af98bae2be2566c5e5159926762eb899c8593178c1644c159552308a1a8c33f06a10eb62ea83ac8d670ce43594c118b9e3052580c5cf1601267625d899c83b717640ed42c983f60b22416c5cf10591f9e32887e697df00ac60848e189be2382331c4db0cc51b3623586cc97930ffc5e448af8c9622ba5f5c5dd17dd2f7e2ee8bea874f176c1d34bd18bb62f425c9c5e317bd256e29e8b9285770cbc15d41ab8356256a5d6c1f71759318626a816898bf160c2c2831906b53176070828a93db07c410840e593da024206ac0d501c904f634a813c98b71dc402186ca98b317ec2fe89a2921310044844c578a8e277262ac0af01d929c606a8a7094cf29b45334c53846203f409f4c51804e05a2627c77f023a001a626c34d0825312e2f586269893145446f491f8bc6247a622cc45188f048c08c86d4988b1d3c08e86d681cb039433e4a09926e282431348c582422312621cc3b0e2931063cc822b0ecd30fe29c859882d7009c26c816a987b146c3044333863211020c8c191066625e40d7810085ab0b5416d84c3058930ee0fb822b106127ce4f981768a7714ec30e4c39934a151c38a4c378342126261ac6a9055d30ce23484869863151c30d46738ce61b62617c5f5081618a260dc31d183530b60df81b916d52c062a78b009857133c46b4c2985762bfa613c46b115100c618d80308a0715542814925896e2492612c0f9027d2aa619f833d0c550eb61d684c7057e2aa256fcadf0c5126d6120828686a326d42ac86b50dce0d4433a4337915a0b1c19b46b386321aca60ac54f1829308e58b8afb0c4d2be609b84c5093a217415e8af8933b04dc4ce4c218336067c60fcad1041d0cde0388336983b048437843378bc20834108812d0b4a234c31384070a920cda5e4c3fb1791076e09b81da98370c8423f4c19825a24da604c0571811305e2a4812d0955287e11e878081b3036450f4c15893216844fd4c1189da3042609c373072930461b682ee914f0fec4534c0f82fe0432606c0b5072d28162038a0498170adc27382e89813016c21f4c078dc2156a602c407180717dc5024c0191621de25ffc2bf0e752a964a88780846f16b4119823708be091c5528180939f0cec4e74bfd848225424f3c9e70e812eae5d586b50c492fee2fd8af497bf11bc5ef4bf988062fde002871a97eb17fc300800480cb01942c94bf386920b4a5f8c53109150e9e2ff83a697df1804214864697db0d2416d4b3b89c62cea5f5c601085218f25f4c24d037a0a125f3c0050dd52f963bc8533171101ae2c7806b0b212f7e0a684ac97bb090c2a48bdb880e190a5ecc72f0ba61c5a557c4f7155d2f5e2fc864b0c792f4e271856509552f462b5846d096126ce03889b2979f17242e587f8979b033c0464bc988062e225e3c0470e952f165af8488977b100c5ddc3fb15ed1f8e1e087e30546218a5d1c3c508ad22be20088ae971b00143804acd87fe0dec1e085c3159a2bfa5c4c0050f0d2dfe1a4859496cf136426887ce96bf0ae45acc311000a0a825aac51510ed2d2600286f0915f150445749ff88d6170a4f7c2b90a8a12324f5c9e310e9274e0f3836d12ad25a63258968935714d430b47a389ce1e8a4b4c5f913d50b260a682c892bf1594270858e927b0014365493389b213543e949278c9229721d2c013002e0e92471c0b50121238623381250911230e07f814e9173159425448a7880626e244fc09100e2) (ReplayFast.packedGroup 6 0x8e619084408153139c466409f824e123204dc72901361eac04f8795048a212c3a3409b813e1e543f280a9045a1ca43b185cd0ae2200c1de850d06a2204c32b8651102a205c2f581ef14c624142e8825b119e276c343862700ea102c2ac84fd0a0216b404d823886a302a428685711006027c3ca822d0ec6202c1a885cd0e520ef440a864d102e154c3f28a630bee096c46789370d0e189c03a812f081613dc2bc868908820c84569883c86a3027c3ca80a9045a1d8c2e6850d0e5215c440183bd1016205432688170aa61f943e88a630bee096c343862708161534344835108811f4604f8795015208b43b185cd0a1a1ca42b88803077a135440588150c9a205c2a9874701be209c1f48a630d0e10d44c6477d8bde0f9c3044689926e04bc467807504b617dc0f780df01ce1a222a9c2610aa51b9e2e686878bee22022acc5590dce102c20883510d6a0fb422080e70ce914362b8880317ae143430c861717721df429983fb16911436286868708061872343c5470ef915c634388150cb215c43be4687813e1e5439486870ff201f4467809f0f2a02a439486870ff201f43e884330b9a08b43b187e518de095c12c89cf12d22956013808e939f027c3ca80a9045a1ca43e886870ff201f43b188af0e8d25a634089cf0da6325a4a4c24318dd242e1f2851512f51c8643983a08d0f202c409865b013e1e54384872104b61a1a390c09f1016204c32d870912161a1e40b868705961c82485c5f1101602a404f89490f291f46054809f0f2a202c4098729076e1fe41df87d10be21c243438817121625263a3822d0ec608fc0f785cd126e04cc46a8627164618342808c5492171c2439483b70ff20efc3e88687102e027c12d87949017202c3a3490980f2023452080af105122be06d8ba88f9301f42e68a5901a22404047801b115e0e642d583770f9122be16189cf0d5a04cc59340d180f20344046480b901602a404f87950b9a08b43b187290fca08fc5318905153e1f6c5918a5910f9202e39483b7077e1fe43e885f1047e23dc3068c9910151c861e08b2e8d0f2e8c39086868de3066c4ac45719212143430c861707f214cc5a4450d8bfa17ec5a444fb8bba18fa054c4fb0de1027e054822903ee027c10144fb91621df2054c7ab03ee1434054881512921d8c11584fb040502a62b880a912d2200a286c5710bbe02a4401850d07fe192c2fc88af124e18542978ae7169114362b885df0152200c38488150a1a08ac5d3890b0de114363d587630ae21d1c12085df0152200c0fb87090de21ca460e80dd157a0a1c409877d0486193c36689af0a1a2d8c5a445718f561ca42b88746935f0df41c18a548ae327c440b40a98e8e02a43d589f10e5102a63d58817135e2f5c44a88170e5202a407485df03ee1d8c30b8619177215c41fd8243169226a4295881297af20542e88746935f1eac05487630e8e038c2e888150c92204c370c23b0fe513ee08c86f0815330ec3be409f8dc21df2036c5f1047a09140f785cd042208cc05482870c16183403683d1013e13ea370c11d0de11a6612d85d303de17ac2688937025e233c53182390c4e01d42808181135e1a6c34c8a6f007a1b840e185588fdf1fbc4ba4a558b7a295415249498e8e09046318b2310162d4c3f285f11436182c291887d14421ca2265c51d099611da1d6c5c909860afc5eb401f89b2172c09b82bf075a32744a4849d081e16a423284631782084c0d2807f003d2bd62ed8af4921b119c4864c5d8376070c340401f926a21f433e834b0cd2007c16c4337866e1ca2286c5ff0a1a18fa61ac00f1869309654f8b230fb621f448b8c5c959317fc56449bb93761db2188c311000a0a84152838a82bb05746124cb18aa204d424e4c51838605a256fc25b15bd2a6e2fb8a9a966f101c59b439d873a05e2613c4e7184d30f60f78a630f912f762638c5097af01f45948ae117ba0e6a566c1c3037621f2557c5ed18790db61b68596947f092c11e838e866f2f5c1d586ef066e28fc1ff871118ea1c6c5578cb1159a17f44d2832f049608ec38a8285036e010a557c71b07fe0eac3778c7503ee178c3df8aaf071616e41be8c530e292abe1c182b3134a170a51fc72d0e22092c120848f071f17ac2e389470c4e0a1446d857b155d0cde1d586ef0b8e1c5c12883370f7e0dec56f43378e2e171c12883370e4628fc39681ef071d28fe1d5871b0dde2f5c1ff8c750e2e09442e381f9147e1c4411d85f704bd33062f0837b0b8607e45b6438f84a2171c108838f128d32ee0fc85c2981f2fe430c4bd78e4a092c65d46bb8c16183419086bb0a49097e0f7820f046204b460740b384be08cc059862895cf2f5c5738b6297f30fec5fc468b8a961a2a65fcb23050a0a1c069891697af107c5eb4cbd8a822fda65dc8490e2132e61f88710808704740218194996f138c45cc5db117132d630e86190bfa010a659c739023a1db2658c3c115fd32be1ff838a995b153c260813710b932ae312862b033a2bea61fc4e9187d1fae2ef863f0b761fac1134ca9988a290a633c5eb0482318c5918c670c15329e09082a4943f287c3b64ca591561e02651c8f102420a8a650c0bf01092bd62ff8af4843f18041f141998be208c4054828503320722081c0ff0206087a64ec5cb057e130c24d4c9b83ee08a410f48e3815a238a19bc37b0786)))) (q (q (ReplayFast.packedGroup 6 0x275e5e48c7893ab024c04780db125d273e23784e103f6170a139c6570a7a2e2c638861683530924069828680d718fc31e859100d603340d4864504e526be04180c9017e0a6a4ccc17d0c81264603b808e834f0a640d380bf00ce012a4b5c37b09e2170a4b4c40307f6294a001c003135d257e0018ca691f3000c47c494f80062b7a4a1c00318f52206001888082f7000c0bd491f800628b2486c00316d91e5600187948f1b000c3c6477580061dd20e6c00303990a8600182a0854f000c153430b80060c2a451c00311450c36001830c854b000c152430180060c023ddc0030f751d6e001875a8e7f000c39f4645800619120bec00302f9073e00181ce8d93000c36448f5800623d2025c003009523060d3814e90cb0b0451c47e78822285421e469387860e7a286c71b03ff07fc20d876e83ff000c28688c10dd20c3437680dd0ba209041458287011a1e1c0db824300e207fc3f385f1048a182c3aa8515044e088436a818904020632286c003054a0eac2868b6d0dd20f945fe86ec8a1b000c15282a307561a4c432441b91f6000c351830d118214345e480e907ca10f43748943050e02e4145819d0882016c34086d3008e028c1ea841b121a247a286c50d0dd1250e001830d0476011a48fc00313362eb451685f90dd223064f886ec8fcf243438d4693968e21e20ffc6e903fe1ce415185b50e362b2c38081ed11822eb20ffc0030b7616d437481ff14ae1a4c0fe87e683ff000c00385bb054e0a8437681ff13fa1dbc2f8823f0c1623dc28a848b0dd5143600185f906020c2c186850d0e721bb44868c1f12562eb2486c5df0bba1d544cd87008fd72f6c3f5462f800617dc12d81ef054a0a9c1518937119e214c47f812d00e212c438083a90a92101c31748fb80060a8415283ab195e2192247c56904d6190a0d7c48f035d026e486809a91f3330404d48f195ea026a472cca30135238665b809a917322e404d48cd891e2782456cbd301352266504809a910331d404d487b95a2026a42fc91f013520ce43d809a902f2fec04d42c98592026a40ac48f179d204e59d809a874f0e9c04d480b92be026a401cbd101351fe6470809a8fbf2e4c04d46e38dc6026a331c66301351336266809a8d1b1a3404d42e785ce026a3e4cb4d01351eae558809a8f2b1f7c04d470391ca026a37fc9d501351be64cc809a8def2cfc04d46f5929e026a379c9f501351bbe551809a8d0f2a8404d45e7891e217a2f1c96b01351786478809a8bb723ec04d4575915a026a0a2c145013505360a6809a858f0b1c04d45678ace026a2b7c56f013515ae2b5809a8abf157c04d44a38946026a237c46f013505260a4809a8acb176c04d44f18bc2026a271c4e30135137e26f809a89cb139404d44ef891e13ba270c5e30135137626e809a89b7138404d4157891e055a0aac48f02a905462478150896312c404d44ab8956026a254c4a9013512b6256809a894f129c04d44a58aca026a24fc4a5013511b624f809a88cf11b404d43a588ce026a166c48f05990b2e247857482a7123c0a9412b891e0b2a00bc4db0135005624784f08027123c2f3401184862a72001c6ef000604ac009899b0e05000e37c80030dda04ac001871b00261c0c03e81ef119e1ba41d280130e061bdc095801500221bfc00186d51122005c37943a58dea194c00987030256173400183a50d0e0a6438d870b848623fa343c12b000608b438d8ae90de50e9600987030dee04ac00180cf0e3601f404640178f921c6a009c6f50256173400b801306f60f0434383a48e1301f4467470582ca014c0b346f5825607bc37a46fd804e264237ac7ab0e061c141e186fd00061c6c3c386f50e721e543848b6518891c26001873902561c6c2e686f70ff20a240db87ab0e061c141e186fd06f61e1c401812b002e005400886ff0026325401387090de617840bb83a909c6101c582870a9007000c37b80930e351bc6013816b11f21bc40b346f580061e1c38d87ab0e061c141e186fd0ff200540088b5d0de91fe6001871b0f0e037c37647e5825211a45f847ab8256000c38d87e50f0d1c3e46f800f08ed1c16001871b0f0e005c00987f90e060e8420387ab0bba1c1438747f98256000c3f2cb830dd91eae00b801310e91e56122812a8e1b14742c0470780f2035c04647058dce04aa37bc3ab0256173400b8003002621e443a86878742177420386870e1d04ae37b87ab0bbe04ac38780030e72092c3ca871a82571bdc3d585b5002a000c00986ed0fca0874121812b047e1b543868a4313ae043c382870682570054008812b0deb1bcc44886f48e0b1bdc3d585df0e1e17dc2f1809b0b5e264c3858657189104ae37b8013002a1f9410e82430f56177c38785e3013604ac4ec870a825704ac3f287ab0b6a275c37a412b82b2000c3d587f90256200c382870c900716bc32b88988e0b000c37687e50f56056438387f90256077408786f70bc6026c0098015043a090c2ef870f0bee171449d860d0c16229438283e50a2a0aa432d894312720f1c41947f994861bda3f2c2290ded1f462dd86188f571eac37c86f7175a08a45bb47ab8dee005400180130e362eb411382430f2b212c3764257847e20ea09fc257027d1d8e02882d88e8f0d64394c1c30b0d1a262f888f68ae317e4286c64d0c31140658b8cab0b050d4630b83fb137d) (q (ReplayFast.packedGroup 6 0x10a22ac4550085114e2298042889f113c021445988b2010a079c0f3008503c60788042883b107402143f987f2010a1fbc3f70085112e225804287830f0402143c5878a010a224c44900850dbe1b78042889b1134021436b86d6010a1b4c3690085111e2238042888b11140214425884a010a213c427008510862108042883f107c02144238846010a1b2c36500850ff61fe804288031004021436186c2010a327c64f0085110e22180428cb7196c02143ff87fe010a32ac6550085192e32580428ca7194c02146598cb2010a1e3c3c7008522662af88ee9017010c1ff83c70f9a1862404c40307f62002402c33d067e17a42fc86250fe1200600286a28feb1d7c38f47dd89921602392c7250f151f362dc85fb0bfa275a3e2c12501351ef62698a7c8f4f17dc508479187ca29fa311c4d90c451e1e1ca87798b4e120a3afc3bd145d1d0e0ec87728e4b09445544623877e2a3225fc3b3167912ee262833f067207042c2448386760cfc24b42e794562d2c1f68b2081532ee430c8533177501ee12d8898808701ec559880513b21d7c3c387250086202425280a90ca21e9c56589df0f221bbc31187cc8087010c3a1823f0ef21e1c08e807b08de0b9c2f885c7147e1e9c51c87910337096c12f40a980861d0c11f87790f0e047403d846f05ce1c945598805094a159451985c317ea14fc054819b156620143bc81b703ba29243d340a986c6202a03dc743008608fc05487f500862acc4ec875f0fba01ec5118483100212fc39287c50f4e2a4c4ef8ad30f0e023407b896480f71de422e84bf09762acc03d880513b21d7c57587bd0f4d2006559880513b21d7c03d87bd8ca2290c55844bf80f62acc4ec875f098a17244028135168a12640d28557050a12fa241cb230b42118c3068c650c1502a62418725015228e44ef87a6815302a43e689d90ebe1c94311c0270f7a024a241c9d90ebe1e4409b807b15661724402848315d212fe3d38651101102a64ec875f15be2004167838d098a172439280a90f2204dc4e682c10d5a1a9c25f88a511be059c18f801b055d12fe08981110cd207c45e540a995be20043bc80a9097704743c340a994862bd203dcab3100a1de425d807b0c461ef203dc9d90ebe12ec03d8adf0f9a009c392407b93b21d7c25d807b026e1e443bc812914861e9c516872480f727643af807b0fea02a41e187cd0e4a009c25d84c50b92059c0878bdd036e1de455988050a7212fc4ec875f00f61fd405483c30f9a1c9401384bb098a059c08787791566201429c845b132b0e1c24544bf897e1262054c9d90ebe12ec03d84c501520af42e487f50ef22acc402853910461f3439287bd004e2f740b381b7021e265415482db069216542a484990b42278c1bd87bb10ea101c2ee8625101126564ca89ea9047139c63b40a9897617243bc8ab3100a14e441187cd0152116c24d482393b21d7c1678725004e1de45598805097614e43de849d17ba0b642a481b716fd12fe2a4819b8b2a12fc0ca407b89760e344ec875f098a2b7c3e682bf10461de455988050a7211cc3ee8725004e0b6416b831500f6003c15886a70d82024c3a180db06bd01ee1a48027057e13140b58167036e066c02d859518d6152403d8ae095bf1de455988050c47139c15b8ac08977188c3e6880108ba27643af84bb0fba1e1c3a187250f7a03dc2e48adf004e1e9c51c87910dfa04dc0898bdd168a2752311c8010c462bd63d38adf93b21d7c02187430e4a090406e8af48c47200451c87910c460f0c1bd879113b21d7c4e682bd1606177456f4af5851606e4575c04313b21d7c1208b531646318c2f881a918e6182a574c9d9156e1d7a311c72513b21d7c09b85c909761fd43e2807d17c2084c42e82430b5615241cb84070c46190c4044adf956e2022559c0430be227643af8adf0f4e1de43c387430e4a047411f8a430f22173430585150a3a148428c8801120a298c591897515660adc3de8a58868314741a0860895cf0ed45874adf808627643af874304aa1c92568c23d00912b2e02187dd00d92ac64048ab70f2112fe02f8ab0897308fc306413d88ba12fc34584b9092e1adc0d1813c908f075c4234ab186520dc2551c51511b52a8627882c71605120e3c88c8f09052a7627388a8823304640a284e316812386237814511c129862b2814d14c128ce2dc837b06fa2de2513c549096112be264860b0b4211dc23c87db186a12ba44dc22d11351e5652b86f70d921e52504c46b054d201e00b83a51171184e2b284a50c7d0cbe1d285c285cf07e43c34043900e28cc2fe85fb153a1e1c550861300862d7c4ba4043946616ec4038a090f4e17ec2fe8b891792289c4ec875f153a080c55082930c2617e44048a430f222adc12d87870aee17a42d785b90b6e1de4021818d11320cbc0c4818309e60e2c2b982e6954328cc40385fb17921e1c65a8778944f2014513853a953b1e1c1008c00947308a4600878694671de44ec875f0e4a1e1c0fc880714121e9c45882290f2228cc44381ef156e096c237896b11fe1fd2519cb85179232d2516c9df012528264ec875f0e4a201c3bc87870e86282465a840317920fec5f28aea941308ec4f88abd146527f611d804893eb129431e49d993b21e9c3bc8c3b0e4a1d0c647884a837b06f4126828893c3138c25549db878615d24eccbc30f0d) (ReplayFast.packedGroup 6 0x1e1c35187e9035e051403187e1013e0cf419d87d909060eac1e3839d0e3e1f1c3e284bb0eb20e6c63f807d0fe222b43c544838fb206bc0a280630fc2120c3e385c50fe9120e35187e9035e051403187e106d21e9c3f884270906178c0e787728907117424146a3813e1fb4031870d0fc1018e0d780630fd220243af87c7078e0adc37a877302521fbc351475f8ebe04a43b9475f828a0bec17c82f3007600e401b875f076632243c3c7a708461fc23bcc1270ebe0efc38f475f867e0cec19c8a4705a624a42c04063835e1d7c03187c68ebf0f1c15b84e711ce1bd440083fd1112254a37ac3d707b60e2a031c1af00c61d6426c82cf028a1e9c3f884230fb205e41d987870de912ee19d83390c45051617d82f905e600ec01c80370b8e172c3de87f080c713a403184e9024e2e8404f81af045608b43c587a10e3e173463f87f1083e1f8c5af865e80c7049c167833f0676018c351812d028a1724261849c83671d7c3f841af89761f1c0d781b3110a277c3f880bd100229942b285dd0ef102f6300837d07ee114c1f180bd013912ee25d81af036622141b482b709ce113c47383f7100112ee3f084bb0b8b12dc22e85c9090512ee04f81af036622142e284db06d2113c02183f71002255c37c855f0e7e1f6432185cb097517160d781b3110a0bec17c82f3007600e401b88330b8a171c2e587f1191229942528bdf100120ce3e387e1036606bc04f888505f60be4179803b007200dc4198c8909e230a41fb880114ca12ea442c36507fa113a419c1b3099e1fd61d9809f067a0cec19c839518fe0b4c1b987f50fe106ce0d7809f067a0cec19c83ab07820f1c3ec871f0f8e05e42e581b30fc2133c3e2839b18fe0b6403e87f1004e1e2c45687588f8b133c3c341b39472172c04f86f5097506be19e833b06721fa40d987d9101222142e581af07560f1c38f87c702f21e1c1cd82d900fa009c3c588330eb106be3f481b3110a1f64404833f067206bc3d08a470b0228c428a81c10ee61d6409487c5090e1e1c27583b30f8d06be0d789df0fe106be3f481b3110a1f642e58809067a0cec19c81af05da1f1c1d9839505a60dcc3fac2a90fe90bb626e82ec835f1fa444288090fd20cfc19c8581146214540db8773025206340ca81af0c8605f4079805f008522163f0809f0fda1fa428e8a7d1013201426487e0900b12f425982ed09a61f1a176c3c711ca0adc2f082ed05d2049c5c347dd8a3a1f720d9c09f036617142ee84bb98fe1fc20d9c7e907820dec17d82f905e600ec01c803710c612ec0d9812b100a29ec1a282b707fa0fdc40084690d4607e409087b90a12122a402c09f0fda1c3619f83390e1906ce3f484bb07820dec16387c713be1fc43fa82a903661c7a3fac38b07fa0fdc351880103f223c23afc7ed067a0cfc2f5875e8f230b1c34944bb897a134c16387c6875f114c034844e813f0ebc04f87e9143a12ec40487258bf62e7a30ac5dd0846299225dc3af013e28743f489c90ee507fe4b886610a5618520d9c33b06720efc169409f83fe0ebc04f857709761fc42fc85dd0c96108c320863d0366233430b44bb83fe12f425d87a1075e027c1bd83ff0782243451881c10eb2227411587248977277c25d459b8802187225dc3af0cb2027c3f8889510ee108c519850511090ebe1d787f514221e821d7ca290eb21e440ff85c90b360ebc17d82f905e600ec01c8037067a0cfc19c84830c4a10ec22e87f107ca12ec53d89270fd11e463d08a230fd2195c0ff8a290b9220143c8861894471e843ac859b075e07fc19e833f067227ec2c08b550fe1166e26281fe875f16842cd848303fd027e0ff82fb05f20bcc01d8039006e0ebc25984c5098612f425b87590f8e1fa453d82b70a6a027a1d7ca230fb20ebc3c381fe94471f645178a229473130c3c34a2f83fe287425e81ff0f0e0edc38f4a2387fe07fc2ea88050c311e1e2ea833d06761e1a4f5c3690b311de63ec84c30766175419e877912c91ef62118c8883ff277c3f885f903fe1f1c3de8bb90c2e186428a83fb100214ac4f547bd93be1fc42fc81ff0f8e192432587e907721ef428a87910c3527ae3de87e88ebf171c31241ff93d61e8419f83390ebe07fc26d84e509ba28e43f4475f93d61e842b284e10e4a1fc20ffc1ff0fb228bc2e389eb0f420cf419d850d0e3e07e423783b70ebe198460985c283ff27ac3d08a23058e0dec38f8aa10fbe07fa51cc75903822e3c3f04a2f8fe21c7c517864b101528be4f5875f0f41288e3fa83c693d70cf45118339145e27ac51c861907ca10ea511c9eb144628cc51cc8950b8e2012519c61917720fe44004a2393d617ec30b85150a561fa45118a7c945f27ac514880a945b108c31e4a2b87fe1862514c3bd0e3d288e26a875914232f0c35149eb84f628a44efc5c70f4d276602586c90ace165a280ca7d0a01066611e819893af090465f44af8a3a12ba317c5d30c5d21c62eb887091a7096c46943ad876a0eb2059c5f7016502ae05680aa897f175425f46fd898e1bf22a9c5d30aa5121618184848163174c0584971878e275a0d4c23b035125962ea8b3c91df130465847cd8ba62a6a330c3c70f99123e328848e8cbf13a44b844338866197a202c43308090f2621983c888af10cc330437188660dc2217c433085d10b6219842c8087115c021445188a2))) (q (q (ReplayFast.packedGroup 6 0x11ac4d04a7584960a1a50fca1f149708ac44e86d4943f1db43c087150e9e1ccc2e880dd0482287c2f885df149621bc425860d0fe606e40df824907d60fcc3bf855f14e23202525c5f1078e1db4120837b08460e7c15e82c70b9213143058287051609241238a4b037e2c8c30686bb07c20fcc28d849e943f1e043c185eb0b8e1db450f824b147e286c5108a9311b62544313862907c20f341908555093d29c61b483c705da0b34605473d92a21cf455380ae94cb193c3094a49858e15d443180cb085d056e0ad858291d70fec475406f80de01f41bc429d8ca6210c14e4a47878221d251cc4070085144623885110b85031606283e2946f0f043e3416f82de0f8a519c64b0c3128c65df8748945f05e42584a298a46157a0a8c21d044205442704a2385522fca50ec49f1669284e2d485a1046510b61eb842c912f0f041bd85dd112d284618f831905a5281e0368796934f0dac02540c18bba108c22983af0c7a03042b6804a892304b42598549092213c44d349f5878e0da422c49d58e121c4227ec9d50e65124e1bb807f072d0b0e24982c3158e1ab42f9849e892718842d6849309fa0b0c4f6c6af07b527ae38c822d0e2527a61d284868d3b0f7c34e49df89be005c3b242078b56081c1cb4493881a169c1ca85a109262b1a4ecc52b17f114d629a861a93af1cdc3888023077e28da4eac8b10dd901460468051011d27460f78a6304b61b9c3e688ff082e153425186d290cb01f403c834705f61abc43249c383e227b41078075025e19a2054c8950152185a4e0c113138126ae09385430c362ef41c487e4934f0e9425446db8042314225dc4bb0db5268627588a892e317b4305895789f213dc48b49538a92245a498cc91126208b444e86e892631ec43cd874d048a212c397492f8cb62b0a494c49f180d132e28e8b090995249e208840b138e147c333491789862bc247cc56114ca109c4364039878a00e247ac41f0fb923c60788425008500e61b48423006e123c01c804291a313b446848d389da078c4ab432588a60c9402146c783de17dc46982330d2e0f543638416919b05e425348ad847e2c8a44bc423073d222e121817d10a60dbc2528594835b06540c6805d018206b2444c23b1579220616384f290fb08fc46d4871826e131403e885c90db073c2ca484381e203cc025483d8c9628aa0cccad1050e015c0cc41ad835a012a41ac4ed13d520ce2ee84230c8107960f2859690130c84404473d84822d4c39e480989ee1492402c65b01e603c44ec480197422f123fac37d07ee207a3f8c2b7068a239c3f6c3fd07ee2bda349c7c10ffe206c19dc37b09e20b1c34984db06751fa609389aa8fc707dc27085c28fc303cc0f3829a8fbb15944fa479189e20dec3c847d9855e19de35483da805319dc0144185830a14cc0c640af928e0a1414383cd015e06fc2af47c7910223e23e2c6a7055d1ef62998c5680630ff41fb89dc80130024018413d8cda0d1a028c0510b8900ae015813c895f00ac25747a7805627522acc02b0ab101b6015806c8d3300ac34c401f8056007a0a0c02b02811e860158c5c8f1700ac503478780562b3235dc02b0d751de60158c3c8ee700ac655475f805627a20ccc02b03311d660158c248e8700ac4eb473d8056319a38fc02b10791c360158c6a8df300ac63e46f5805621c2368c02b1631035601580d48d8b00ac53846bd8056308a0e4c02b03911ade0158afa88c300ac2304237805608da076c02b01d91a8e0158b2c8d0b00ac41a468180562df233ec02b122d19ee0158afc8ceb00ac421467180562b3a337c02b0d09199e01589d08c5f00ac55a45c58056284a2cdc02b14e91496015852487eb00ac1fa455f805621f217ec02b05f912ee0158666894700ac337449f80561b1224dc02b0d79120e0158674884300ac34043e1805619f201ec02b00790f7e015867a87bb00ac4d043db80561ada1a3c02b0ce10cfe01589c2867b00ac4d34339805624c217dc02b125d054607f815085f30d9422c42f38cb2166a178c0f30eb50ba6067845885c32834507835305a60b6c012895883d315243e641d3808a07a2093c86d0bfa17ec2d785b716be049c0e9848b0a820014501850d13721c6c521862f0ea9074e0e9820982420c020e9c5fd0bf604a44d641d1937206ce002850c824f17ec2fe8b5f0b6e049c2458541000a143448d8738835f16a4104849a82f70f6c1a3416f87be0f842e1414589d22afa04fc1271115018e01586d10d9e1abc36282c10d1500ee116864d10ee0a5c14c81e303a223d44668642807303c4025403786d603cc021402b806e28a40154037813e1fb4015833d067210ec1f8873c8057027c01580370ca606ca01bc02b13be1fc432787e90f420bec17c82f3007600e401b833f0672018c53d88051462160452381c10a2a1d643bc8127112e1f1a031c09f0fda0cfc19c87dc8057018c3f081450966202426884cf096e1fa43ac87c706d200ac2af87430b2d00ae0b78369078e06bc0bd859703ca074c210802b16b20bc20bdc16f06d20f1c0d7849f0ace128c01582f116b20f741eb83db0842170c48681fd02f500ae1e381af00560b8402586f5018620041fe845882df0da41e381af17de0ba417782b302de159c2af804b084220020b7c59702de12aa19dc369078e107416386f916b20ba20a2c1af028a) (ReplayFast.packedGroup 6 0x107c05e4033878e04143b689ad16b20ff41b086cf066a010401941198076120201fc03b0a2a20ec3c0403b8aee04143b6857110ee17e45158bb907f626b42838505023200fc01d83a6823317741bd86e0807f090c034876b03de1ddc47f8714807715c42fc870309f600ec321842d007e030c08c4703808a09ac27d842d0c851b3e421845308b2109c4d3468389e22922338c54f013d185655c85ab8cb2202a29ac51d09922c7a132c64f084613fc4428265089d143e0e9861289ff193c30a4495878e1fd222fc4bd10fd106627f8aba872f101c0ae424d905604ec1268bc0817704dc1288b97041a101c03887ba816301e4058841101750dd6157800d01250bfe1b48042820b0bfc082878085ff01a43b582ff177e1cca17fc3ff05fe1e0c13d849486ab132425e82ed0ef50bfe2fc8a328347318c3088b53164628a20d0c50f096105762b58646823305f4491408f9822101c57c4001800203f424040018e2a057414c80690ed61ddc03e808f02ba1ddc07e878101361dec000851d0efe148c28d8715004e1d3c00e80690ed601f42e68299011a1ccc36a80dd01ee1db43388b1d0231057607e878101361dec000851d0efe148c28d80690ed61c5414c82cf06f60f04558890d18520c8c07b873301a205743b689b50482093406e8b2314ee157a0aec65b08b2033c421808d0126065c09ec01d00460bea000c0fd0f0201a43b5871501361dec267829906aa00042d485a708ba117c584813d0eee0f0455887c709e20aa42dd8b9508fe0af4399810f05ae090410180270eda08b43a7413d8b9a133c03e88ff0346084c1cb80b9027a068418b8c1b063a0b6c011815d0d2a0d1a000c0690ed61c542e6809b0ef6133c14c847908ee0aa41568ab10eee01f417f85ab06ee084c07c890100010bfe17f8398834717bc1ba883f0c1104f603e85cd093e1b3c0d18609027a0fd20d1c07d0b4a168c2f581a286ab03f43c080690ed61c542e6809b0ef6133c14c8c8111b6182c2d285a10b4617bc23b82a905562ac424f87770d9e01f40d1c8ff072e02e420c413d8142023209cc0e911ba0bec04640fd80d21dac38a85cd01361dec14c82cf03de298c07e877706f604e43c185f7126e233c3e686e7129e01d41e08495027a0ab415586830a9a155439986d50efe0464546413d8346133c615835505b60b4c011813c892b1c54034876b04b62a9c3b6413d892a256209cc06902721daa07ec0690ed601f44cd88cf0f0615c43b6409b80d21dac38a80fd03de026c3c1825b027a1ddc55887330daa27c442081f90eda24643a744818f021744399409b80d21dac38a809b027315c43b68245154d026e3c085f101fa1c5414c8733047e24ec5588777047e17c423980690ed601f443085d1011e009c3a7899b01361db432983ac81fb01a43b58715059e2d7c09c878301fa120429a877f0e0613c400b877702f2096c43d47038f061dfc3c080690ed624dc55b806d025a1d3c5ea876c8a6b01a43b5871516be04e43c180fd16de01a43b584f10e121dda240c0fd027212043c1449190e61eea240c7150b5e01a43b581ef04b617dc09e877709e2264c29a877e81fb04e43c1837d05521c5414c80fd09221e0409385c30902186a248c2a906fa04e43c180690ed61c5414c85eb059e07bc12d8937119e1f34373813d00e2101c3bb83a3075212441e082bd02560b5c16983a500f6009c1a989de81fb07b42dd80690ed6096c09e87770bee173410889370c4e18a403884910346101c1f183a9012a0af454c862d05ae03f400e82fa827b01a447f876a82730df415487150532180409c813d0dc3170c352c1f90da904f623586d4827301a43b585cd0aca1774261877700fa0afc5958139027624241cc808f0c5a0ddc00e813c863f11dc556845d0ab90b264df861c85330efc38a42958b9a253a133c3fd04cb0fdc4d6421d8c9e129427186430e06108c0bc41d3875a1dda0d3c0690ed60f043bb83ad0e2905462ee8a46820b01a4036876a8207160c566858080c7018c20b409f8b9a1314433409b813e026a07fc4d91475021632d8299010a0a5a063c1a7052d021607886c880d31b8403480c719361794114821d010a328414a40c78dc2290c07f86d4810b1b84521806903ee1b8411480850efe1b244c08777014e07540db8a4b0e9e1ccc087815100e21c5454083b70ef613440b2812d19361384457816b14de229446f8135063e0f7c3524085949615dc0e980c700d21b8411486d5020603fc2f280850439031e52186e080d31b8413487830bee171c12182290c4e18a42a484071496290c36a8a81018e041407f82650f021bec034877f132613841648687110212c2034c75b04ce15dc3648657137e1e34034859484cb1b8439982690f06290c540877b0bee099411f85d111ee210c3bf8adf8cb61e32568c3bf121d29261bd83c314912b3e18f831905b523361e383c109e62332566c05b0d0907ee0fd89fe959719645154ab58ca2123c42184548c6b194431a84270d921652559c6510bfe2d3a1a8c5770bf20d42558c3c115fd2aa644a8a2a8dc31c543b6873301ba1b843b883bf1496243c3a74aa790961cca54dc40313592a36420874e943f17e41a8877e8dc31db438a8a1f0e660374525874f0dc21dfc4f88783105e0d463248351168529fe1b4844e94fb0ffc32a861894f7)) (q (ReplayFast.packedGroup 6 0x3427f826484c707bc12d88d484a3094413142dd87fe2bfc2ee84230c96218c16e844e82930524266450f826e175c433885d08ca0bea27fc51d12a913960ee8000890314b447c4443863e160a218c67909350eee3578346875b00dc4cc439d8e9a0d5632685f9000218645c2804685630a7c0ebc1d700010a665e186ec84cf20bc30d42658cee0ac20ffc02305b2016404841fb8782218a0e9c22b120e1c6a0d3c3c10e4506860d08440834b102c57941a1879a10fa0cdc1a5186d01ae37b8565094a1644364806a830f150c000416583ee16f42d9837b06fa257c243848b16be0adc1868179002a05340d08986823717dc0cd410588de053427086ef145d03f608d8a7a817b1cbc55c8722816317940fd409b90e60ea2034c5f700f500ee1dd868480031ccc0b2878109021d3c38a80010ee20a64082876d007603f44888186807700043b883e507fe030405e40018002026c0588777020a1db4034876b007618543c1403b820a1db4326803b143d02c61e180b082cb08fc00040b18e6602c41c682cf000201a43b5823f0f02202c38a84810e9e05943bf87a3085a1b843bd4165807615b2058c001020a1db405887830c9a026e04d8780816302c4082876d034e1dfc32b81d30e6604143b6822d02c9074e3c080690ed61d3c1c682cf0e661c5421683f102ca1b844bd877b0a2a139c15b82010919023e26a854f011d069e0ff85f703a601a43b584f100f6233c2de81a684c712f413241d381620e34167810500d21dac25981d302b213ac272877b0a9e11744158265133e098c16081030d5e145c28f878b139617d44fd42658a9e17344c985a5160208444d9862a83ff01a45b7876a83a701a43b5874f156e1b9c467840700e21b8a0d3c0710ae9023e09b808e81af096c5b840b1820a1db432c87810002026e11f8732807f0f142118833006e05f2019c0d704c602c2000c0330ee2026c01f8781017a00041f287330e2a030606f879c8003026c0198771007e1e0405e81050eda01a43b580010ae217ec3c1861b157214542838777162a1a944b540bd817a0c3c1fd8000817b04143b6877f0cae26fc30b861d0bf62a6a01fc5f1007e026e0198771020a1db40ff81870f022f8c082876d00661dc404d877f03fe061c3c0871504ca069c3c1865303a602f43bb83c10181074e082876d0ca601a43b583a71066074a0d3c0330ee2026c3bf81ff020a1db40c387810e2a01a43b585cd12a2069c46d426580d21dac2e685e90bfe18343058783034f148437383cd13a1061e32c83ff0bf6186204dc0330ee207fc04d836f00661c540c380690ed61c543c185cd034e1ddc103c37b0782253a0d3c0690ed61c243c14187820a1db432d877100d21dac27f85ff02fa143a04dc0330ee204143b6865b030e1e0404d81ff034e010c227884307ca123c4c141ff84ce00020d3c0330ee21c541e08777020a1db432d81870f0201a43b5807d0136081c1f289510f0617fc0d381fe840f04143b680690ed62ad4545418787fe18642fd80fc813701a43b580330e2a1dc404d83c108860e743bb807d0eee101c14c80690ed61734414839b040e0afc109812d000201a43b5880304b61e0a04dc0690ed600cc38a81050eda196c3b8809b030e11641f283ff07fa0fdc3c089ad12a21e0c13285ff0eee0eb40ffc0bd0c25061e38a8771020a1db432d80f11086111c00081050eda1b24034876b0ee20c141878563185216543bb84310a120eb43e4409b820a1db432d80330ee2061c22c809b01e2210c29486c90f6d061e082876d0cb61fa43c083e507fa0fdc4a889ad0f06109c3648bae80671c54019877f030e0da4082876d0cb60d54034876b0b9a07fc3bb83b700fa1c0c1f283ff07fa0fdc4698781135a1d3c4a887830bfe158405e86130c8604dc5f084070da91c0e3bf80690ed61ddc03e83b7020a1db432d8bcd13e90d9e1b386d5840e084a0ffc0330efe061c1b481050eda196c1aa837b04ca23c43c186c90daa27d457f844f10860acc20e89ad03fe158c3c08aa30b291b56019877f06aa061c1b482650f060f941ff8aa4830f0d54019877f059e04143b680690ed6061c3bb87150e660594116874f085a1b843bd8201184e1b52370c0df077a2b4c2d8c4d10b9a04dc4ce89cd03e60b0435689c30cd207c40d2811104261c1443241658d4a1c5406f83bd00d21dac1bd82030daa2a046228aa1021e03dc3bd84c5026e11740b2809f033e0cfe569833e830f00cc034876b15721e0c50f81870f010d5601980690ed60f1c1e1877715721e0c1aa8a1f0f010d560c383c6806701a43b580330f060d541e383c315721dda1aac03306aa15b63c180690ed62ae43bb8715077a1ccc06f8b51104e10b42a784810e9e32b404f8ad300ea0ce2240c1050eda2f0c36a442d86f62a821aac1050eda0d542d5878086ab0d5435280690ed61c5401987830bd6182c28e85190a421dec176894312a2264c4fd874f04c2098c1e681370db6157a019c1050eda00cc32687810ca6061e2f8803e817b01a44a4876a806700ec3c085f1007e00ec3c081050eda00cc2f8826b078e2c2c367403380761e0401985b90c0217fc4d68b59017a0f1c08cc3fd071502f62f4803f92761cca019c1050eda00fc08c8033017a0f9401d8ca4817b0f1c3678ac90ada16c42d98513030e2432019c3c70066) (ReplayFast.packedGroup 6 0xcae32d8039807204ac44b430f80f62adc170c72f0c9a1a1400040bd80f60a5c38b830f05c210b405e854117720cac43b86570e5e1cac1bf845b0b7e0e9448c832e86ff122c090871a817b0c3c21682970e2e01ec0278bf70a5e11a443b80bd06f6151c2e142e1861e01ec30d82e10e4e14bc65e430f80f60fec2b8861905c2195c1878726865f19c4389430f809e0a5c38b80bd0e561cbc18785f704b60cbc4c983a509ba0b1c37f432f86fe186c28a804f0e3a134c1a988cb065e151e0fc871a85c301ec1708618885b1c9c170807b1772105c5fb42e18c9a047c397407b8b5e01ea0e3c45d0a9e174c4cf882b034a0b0435886af0d421e2c2c0858306b2071a08fc04f052e1c5c55c85d300f617dc12d80010d0a195c39584c9085a1c741dc89930dce189c617854d03ba283c506835305c20aac4e3898d023e24d2216c04f0c3e0a5c38b80bd078610b455b81dd8e2606465e1871a80f700044d285fb04f60644395807b0e2616ec4f588308323151c32b81dd03222e2a03dc6a500f61c72352c04f0bf20a5c38b80bd0bf21cbc14b8bd90bd216dc38b825b156e0b1c49b8627025a289a03dc1270bf21cbc14b85e90b6e1c5c3528ab700f51a96167857702b213ca342cb85181d19e60708718852f000414b8719045222c438d43519282000214bc04f012a1c4c14b872b038228f4388429781c20d4439740f180021dd407880f3039a1d6c14b4337838a1872027c3370c961964397804f0e3114fe4218a4e866f0cdc30e83371872186219bc401066e269420b45338a660002288c36909b6201220bcb8500010cde1fc833687ab0afc3154171971600020a3c2bf04d20b3c239845d12a60c9c3f584ef02e2051c14e438f8a7e000219bc40117ed031e063822083bf077c00042538a2a2a0c245422590620002070c71104962124027409598760002027c04f012a2322027c0950e5a17ac070804f0496171c35e862881c317ac5b98253071d013e53a80950e5a17ac2e3860d07d6236c190851501a603843ac84830abe1cac36c851b09ee1c9c3128417009e005c27389710e3902ee1e3881e812b02544d280bb038b151c00040bb80020ffc30e8711047602ec32a872a8177025412585c70bd2189c2a68a0d132618a44d28313050a0a1c11281c5142a1c4c2098c3b0d8e1c5a04ac0950e4e061c33740a38caa297204ac09514fa1caa04ac0010176171c26483ff04f619bc61885150a6607441e585f70496283431486270a9a02541e381a70e3a105419b8587038207143898c1518760aac38b82d30726233a04ac5c704f619bc29983ff186207442fb824b0c52101c37d80950146231c50943378b8e0d341ab84130da218a210dc8b1000102ee38880bb07aa1cac125884903a70ffc32a853c82471f9400040bb8e5a17ac05d860b04821c4205dc72d024602ec38987270e22146c29185c704821cf205dc72d066e048c38985c70bd60f5439583ab1192182c4a8851507ca074c15b87bf02560dec05d87170bca281443141d387562bfc1c58b910f7d048e39688c907aa1cac09187270bd613a4430804e8247048c036871682470f54395800103b2074c09187be83a70f54395800103b2074c091c4ed024608ac0ba81430e35074e2f283d50e5619e400081d9066e11cc1d5871d02560ee44318875083a086c0e982bb000214544b688a483a70eac19b871d07721794095887510c610740e980008437000415481d38bca0dec09181f703a62bfc10d871b07fa14445fb46798bd620da218c3cd07e90f5650083368637285c00040a58bca07ea051c3ff0cde30c428a853303a211dc15488ea809f231438d400981be024c05280a3087a1104027800906360f54218466f87fe186a0cfc587033e160229cc539000118ae2e489248a7b272400044ab8a7a000223ac36f082321b40004199847a07bc122819882c313042a7835306b20d3c0d28161182218ac31281350b42168c2f986b7092e127c23a88e882c313042a7835306b20d3c20684110cde118c4e389cb11dd047e16289590d5a0094567849e80d704dc25984d10956047c4c78b6700d6204455c836902c21ea432d88050cf20f94342880f1572196c4bd851509ca1662342c40111320fe45f346799572196c4fa41618956134408f806b102208145ce81610e4e31a44ea4119878e2f9c5ac811880d7047c5b3898f09aa13442598137025a22e42db86630f5201b4407864900d61f744bf8a348cc715943288794823f047c09b84b312660e9454188a88bb701b43d8411f823e04dc2ed411f826e12cc26c80010a7227a408f86ca8c2b1fdc2fac3c30859176e3318000895704b425981370c2a2d9c26887f7058e12ac2a484d909aa17d43e685da8c2b04b409b84d909aa12cc1d28615155519de08f80008c5b001415143ad8ca6180420f83ac80d722e42db806a8c2b214400045f589b212cc2fa87cf0fee263c16384a50955176e3ff88110bb61f5a2fac807155516ce23782a68b4b049c4464125824a00022b6cba50ea1158e21380428a87134c4aa4475881e30321cac0590ec50b0e2068ac7034a18ac2d285a305860e52056c51f0a2e13542e38353004e0b6c23a816b0af62ecc0e18b050c5602b43b944ff87820bcc2d583ff185113361f38bb10ef909961f68a8880a70d4c24f855f0d5a0b1431682d900a6))))) (q (q (q (ReplayFast.packedGroup 6 0x13140f7885306560ef41a68307087a173409b821300fa07cc482800f039e20641f381ca869b0084604820a839709640f7862f0abe0de420c4087877a003c09b84c501ce021c01e81690d3e072c2a5857d0af610ec197c74b0efa0fb45b0430f8c9a1cda0e7c1370db610fc582857d001621920d0c32b03de214c12c82430b9a04dc1098937120a24840078549098a17441878719039e1ebc03e83bd01be17e43d28ad309f6068450c430f8b9a131419585d103de214c12c8243026e084c482800f0a920564197830f0e5a01f41de80df0ffa2b4c5f581a11032194432184fb080e10ac2ff843d087e1b2452f83e50692165c2ca89030a6e13ba187c32f065607bc4298243001e15242fc864d09f6190c4108407061e037c21e83e50ae10cbe2e684c5065617440f7885304b204dc1098937120a2484007872f103a0ef406f8ad30342286405441a181be04dc2a586db104e21942af8353034102a60548000865707bc42982430b9a04dc10989371242003c2a4807f069a0cac40e865915510cae2e681ef042624dc195864308460cbc20f842303de1734109804f0bf201f443b8bb90a662e321a6c2430e32073c3d7807d065617e441987a4865f327c396432b910e194c3d7407f8b9a07bc4298259026e24dc482800f098a01fc397874d16b622b418b8a9f0db61f6c5b542d590ae000203fc13703de084c038885304b2090c49b89051242152403f8317065601f413e82d4865709f438c43178be208fc456860b0c1a13dc1f9892880ff152409b854b062e1c64329827d0c8608fc45687db08461e1c391800b00fe1c7c07b871a862f01c403e86db05aa09f411f88ad05cf1f6c2af42d58f4a0a061bd83c10bba108c1d1427d8ca6190c211824d8e2201f43a041cf848a22fa0a8c5a5000104a60e7800081df24bc00040a38caa22542558616813f1fbc000408f90aa10fa044c19d0d39015e2e88736803f182c592860d01d60c842af400f826e131442e801f0b9a21c404483bd093a07cc03c809f08ca213c047819d05ce0b0437e8027049a015c496800f0a1d022600f80a3025203bc09b84c502b217340f9885d013e1274427807108b6168423282bd049a0eac0448167021e00040a882b7173609f20a8c3ab0f7e0dec3dd8151080e18943e0427d856e125441187e514a509362628137011e067403c824d05821ab435886690906006c54a424d833a01e402b869d0502243a02bc057121d04a609b84c5049a217404f86db025201e42d08463077e009c5ee86fd012606ec2e2850f001e0b6c1a6857f0abe0fac30440a3803e028c13e83bf025109f605184c5003e04dc36d857701de0564094809f10ba0b3c0138bdd0dfa116c2318079002a06ec08783470002143c357800f05aa0d342448c3318da157a094c4c5026e1b6c2e681f3013e127442e8465011e0b0403c81bb0775028e0778473003e05641028129059e1bf4095810f04fa0ffc09380a30ff600541bd83c116062b6451a841d0e421bea13ec0ef02521ff4167812b112e2adc40e412984fa0ffc09380a3025109f63ea87fd1032139c15b8495068a239c0d3c3fd14bd04a63fd83450fa503be00f80ef04fa26744078129101a195409b809f126e069a13ec3bd026e13142e681f3109e217404f849d00fa01e4232808f033a0b9c13e82c085cf1ac44e2848284fb26744208744825304dc26285cd02520ef40f9885d013e127436d807d00f2119404781bb068e143c357801b0582059c1a9800f05b504a62628129049b070409b824d0db6002c2874129933a203c3d4809f026e13142e6849d08ca16a409b84c50b9a07cc109807d011e173409b85a9042601e403e8bc10486119432c81b70376070c1a382fb0d5e0a6c16080cf077e2b4a077c01f026e13142e6812905ce07cc04f884f10ba127436d846500fa01e4047827d03761e841a382fb0d1e1abc00d82c102ce0efc487800f125a0b6c077857f01422c22173c01f025204dc26285cd133a07cc04f884f10ba1274232846300fa01e4047827d033a0c5c17380e7010e00f434f8a9685cf0ef417386af121e0b0218bc7a90b9a131409b809f10ba01f43fb85a1101a196c0d38625080e0f0457c41f1938207cc16086ad03e219a410981110112059a0d3c137098a17342d4845d10222f04109849d048601c403e82bd0fee20cc2ee842311d904a609b84c50b9a07cc04f899d10ba12742d0846508c601f403c82bd0c1a182c3fb808f02520c8423185a10a4a0f9c1e688970c4a2042094c3210f0e2c8c3a2408f97ba002c56d401f803e248438c401f826e13140ac85cd061e1cb44ce8727013e16a42d088530426127405a82bd003e023c38e82bf0e46069c44b8af910d61cba047c45b059e0f1c15b8c7709ce1cac1298b090b02160c18b805b033a0d6c24186c2803f0c3c396808f013e267439381290e46007c38e845b056e1c6c0908cb9091614545844129861e1cb404f899d065632e422d872716121454000812913290cae2e684c5026e0c3c396849d057a027c2d4821300e22be42038b7b116a1cba047c99d0e4e0c3c39683ab011e0ee4410871d06f6207c15b83e50e36027c09085a112de25d2047c3ab026e13142e6832b0e56217424e83910e46023c57c84230e5d0cae1d5899d0e4e0c3c39685cd065e0cac39785eb10d62be2197ca710f7d) (q (ReplayFast.packedGroup 6 0x9c00d873b18be0bb42ae874505ee13dc157831e85e728fc3a6806d0e6a20e428a8a1b0a8e12943a28b5305e60a140df82f505aa193c13884750c890bd62f8860d10720c8406c8b2516c10bce51f874d0be2183441c83211436090c12482d501d72c94075855e823f047c3ee42e586f6276a171c35705b50b5632784a50c260e9c32186011346109c1c783650821082e2b284f10e9a27543a041a5838a0bca0d1c1d9106905ae1b0845882c302dc50e415f8e62021c39a411f883e268a051c4b70b92153c5b48161034a04d45c788cb0386057c28b851f0cf6238c2af408f8956185c2fd85fd112a16bc0a8853d080607445f38005023e23ec1ff804701be100c00282a307ca10f41d88407171a0e144314089834601cc043808902b2139404784a50ca209ec1de85cd0aee028c0be8643080e2c4c39d816b14c62414604869c814717342bb804d0ba21cec0b58a63120a1a72044c15909ca023c5b383bd0b9a082c0138089014605f402685d10e8a044c139c1ef0b35028e1de820b0ca20b54067890e8113129432882430c86101c547827b0aee028c604808884170564272808f0ba21cea051c2430416033c16a408f894a194426d86630bc61a341938bf505c60b944514073811e01cc06f874c811f023c03980a30f621fb427286e9023a10ea047c073011e24c43b480a30f62196c40884d1019e27d43eb87c1004e099c3ff89450f62033c17a408f80e6033c13987b1011e0bd656f879a84e701cc051c0dd0e99027e33b809e811f023c40e85db0a6e1f043eb80a300e6033c32d89310ed2009c26c8267128a1ffa133c3c1156211641548bec82d324c43b48a6d0cda05a433a83470f3604d411484e113c907c602c835e81471fb4234852915060e24245408f80e61d3406f80dd04e61ec2039c57712621da405183bd03e201cc17a8267103a12ac3a683ef011e204426883070882101c3598315069611dc3eb845d0f221ffc4178b830c361ba43cd8381139d099e0f8807301460ef4498876907da110418c8315011e20442688b1a83e3099c0f8881c84cf13d42558bbd04cd07c6051808f10222abc1f8874c811f028c49887690dd210842738b5d0fad01ce05183bd03e201cc046808f07ce103c03e879b07d20cfc3d843e992621da4616895c87cf21643a6408f92621da42bb80a3077a07c425186d3138a2d74046875f011e02dc21f40738aee028c1de81f105fa1b7425186d312621da440e85270afe204456984d1148a1c7c03b89c516ba02343af8073011d07c60f8879b01460ef449887690e9a0fa441287ff0bca0dec5ae894d07861f5a0f8c9310aee08140f8881d0152286432b822f0436106a0f8c3cb01460ef4498876907ce10f420481f11022243c3ff80a312621da43eb8683093713442d88137138107c649887690347021c2a3407780ee0232051c1a3014620720d1c1a303e21e6c19fca43023a1ba20f8c6e90b9a24c43b48905034613942bb80f7023a10ec3f6833f07560edc1df87c10d2619c42628137102207c44e641a38f6201b449887690e9a090414581b915262c8c24d87c10a6e068a24dc79b12621da43a68241051606e45498b2309361ffc2f286af034720445a98a2103451abe1e089310ed214dc2a387d70256009c44f449b92621da40dc824115262c8c2bb838d0b96288424185f1062e183430583f30936146c27c881114e2151c48b87d6834709040d183f316d514de1e3836909ce0adc60584950fe2239c57b82cd0a6e1bca352c38f1405131e2638af08d43073c3b2469f89d22e82347ca83030e122a342c533114d19c6001881e8cd7037c1d8465f86fa0e042a046478f12266c3e545bf8bf6105a2ddc3fd137116a611e8b74865b0cb4198838a80031ef400045a598620002240c481000106160c280008aff26ac00041ad835a00020a2c145000109ce13980008afb211c000457b8ff20002001c0030001151e3d580008a8b204c000454198a6000212cc259000114c661f80008a5f32d4000452d98660002287c65f000113ee4bb800089bb27bc000449d92b60002232c98b0001118e366800088772d5c000442d95860002210cabf000110665608000877722cc00041cd839a00021c8c8b700010dfe44880008307060c00043798a620002080c1010001064e0c9800086bb1514000418d831a00020cac19500010d6e2968000822f045c000411d823a00020ecc1d9000106be4298be100e226c40d7434d8a92003a195c0870f2d0c3e2ee8a2c839f073c116832a839f1eb40e7830f14621e5a187c22b0655073e3d68749039e206c125884b0e55073e187881902b20cac11581ce86572274003430f8bf220f212cc4710cd508561e08892839f06643cb41cb8782108c229418b831600020d0c54f001d021e09b8937010e06843a6408783421c440d085cd098a04dc19581ef10a609641218213120a24840078549077a072c3218407039e021c2fc84fb0499073e09b8259087e0c1c1a681cf007a0f7c34f86bf06ba009c54b41cb8656173409b81ef042601f4038885304b2090c49b89051242003c2a481cb080e08542ee86470b72224c1d483c3025508561de84c50f4a194432687fb0ffa152c36d85f107c21084132849f0da61df42bc857b042a023a0e5c32b0b9a04dc0d081ef10a60964109890512420c3c39b8651010e) (ReplayFast.packedGroup 6 0x8a411687350e62275403f87410676081a08fc0390e9a171c50780ab0e8a15dc00f84fd045208b439a87310e22275437387cd119e24dc55b84d1120a04bc1de869900ea1d04203840b0f22156413b873b055a235a01cc039003d03b611484fc807300e427e82290e6900e601c80ed0c3e007c27e8711045a022439840ed803e1d2c0768bc702e103b62fc801f0ca2105a06ac01f048609a453987348073035439a85cd0072090c0f7821100e20a041264039803e03b439880d50e6a17343888039080e107c2118741049a0edc1cd811f17fe087208fc651078e0da446888d30d9d00e600f865101561d14247864310861524252862b00721d045ff83c705fd03b600f84e5003e194407685b90c0217fc4d1836507fa2ad431a8637065a112c14d40ed81aa1cd42e6801f03de03b4532800f026e152413e821281db035439a801f0ca2090c4458853071e0d6c08f40d5803e2acc076841f13460d942ef80d514ae0e3c31a40d581da108c3a085cb003e2acc20f89a307fa0354134865101561d1442182f913ea0eac39d814705a903b606a801f04d2123c114829c81ab139400f40ab81561d2c00f815101aa0a4c27e40d581561d2c093831b178e119437640ab8156007c54384fd0e6a08b40438730815704e43a683a500b2007c05580d512d6170c3a0895f13aa290c39a40d583f21bb2055c01f12361cc407680d505da1cec00f8711077e009c26c81390e9a016413d8547150e1d2439a89d50aa6024c4808741015601c41e085c510ea0af41ca4139827218042ff8b5f013e1bb209cc05902720d741bc89a306fa02bc376413995060e9402c848b0dda0e0c05740ed803e171c2e485cd0e9a1cd453086ec81ab035439d801f0be203b428a853906ba0de4304874913460f941a984d30a860df454384fd033e1cd411687110e62009c53184d70386021c0b0895905520e341e4838a81db2a0c06a873b003e03b426c8a870e6a1bb4043871112ea151c01382a902c21d22076c01f05321cc206ac01f0dda11ac33b89a10bc22a1c0af40af83f227fa024c441087a0c5420487d8808f2b8c286403d912e0f0416e812a803f03b439a80950e621cdc023874b0e22007c02485eb16e605143a280d50a46146c2e4823d049602bc4a8401f8e9a011c3a581450e8a0354291851b0a3a1cdc00f804908ba12dc2e480ed0e6a07dc04a85df0e6208f42f88a930c1a288450d83f5007a156c1e683cf07a21a6c315849903ea060415e812d046a225c1218741044e0edc4b140ed808e03b43a540d58e6e0354023c01f0e6e012430287b3027212ac02341398c0a007c3d983ff0e6e012430e8655008f28043a4401f8e6e01242e4801f0e9613f4286820103fa1c441de80e90126066c39a822f0e0e05b402381390c3617a462c882f048a2dcc18987cd185e155446c8b608273066c39a8711077a1cdc28680f7003e1d2c0a287450092117425b851509561c3c09c874882db06140b682588337007c3a587370a1a02d427e81fd0402324c0cd8bc70bf6096423882170b85066e39b871116ca1cec00f874b03363164417890313cd066e39b8711077a03a4049850d003e1d2c0a287450092150430d83cb0a2a12ac46f874902c626a4520845e816b16e432f401f8e6e08f438888ab028a1d1439b8b531076181c28e804908ba12dc2e483bd01d22134526808d033602d400f81c9976a07220a2c145030e1d2c28a88390e6d05161058737028a1cd402485c9010e07bc122873104220494286824d000607e4235846317ea17742e1420b828a1cd402485c90e9a09d44ea874115060dec24582b7070e253a0a2c73700921724105874d04ea2a0c286848b090e1c4415482b707120e1c259873b077e28041258749028a17dc31484070e62009c5b2890f05b6033c1a4845084eb09d439b420b8e6e082c13ac46b0a19082e2ef8a830a1a07dc001846317ea170a0b0c35307720b6a0a0c161073104e607481bd02710166270805881ab20e43a54049828207e402484fd0e6e047410587310e2208bc0a6825901aa1d2c5e384ab011e2d0c30d86550e9a17a45b2824b055e1cea105c46f0456138c47087350e9a082c03441418a1a1cda076c06d0e6d035611e82f280b3082c39a40498e6e13f4024873104561c4439a85cd041601b412281ef13361d2c108874100e20dec4ed81fd0a1a205c2d98bc70b8614bc2fc882f08ae081a024c7490e6e070426a80490b521d2c18c874501aa090c144827f019e0bd42c38a45050a0d2402c861f0b8e17dc3148275142a101c21c820501da0ffc0a0845105ee318218cc3a5024e1a3c1c4831a81ab1cdc02485a90e96070426a80d50512033c13f82f50b0e0d2402c82850b8e17dc3148a15080e10e401e83e101da0ffc34b8a6f1386114453382f7878e321213fc5a90e6e070413f85c714190bd628b851f0a2a1cdc0e08289009216a43a584d5050a171c2fb86270c5228542bc82af0e76275c493841301da256431142af8b8e18a420387910e8222f4330866e850b1cdc0e080490b5209fe3d98aed0e2103563a581c109aa092c123824904fe1d343d985650bf21c441de8a6f13120d4c1a78359007a0f8437286a7055e110c28a861b07ca011c1cb843c8093070426a87f300920a1450d824b04921c445268a9301aa1b1401e83df0d4e1a5437286bf14ce))) (q (ReplayFast.packedGroup 6 0x101c038843f01220d244b3415d884600820a5c2e50fed051e0eb818a810b08a432d878d05e2021204ec1ab0a25019e32b808e80c71e4c55c8614808b01ac49b403f86fe075c0c4818a807b01143cf803f0042027400d83e5007a018a022c3bd013a019c1fb893d0f7e0dec0a380210bba108c44b82150bfe04ac233815d008a170a0a3c03d0faa0274090c3e517fa006a058c41d09220f8a04ec3bd013a1efc3e180b1004203262e682068163027403387bf06f60ef42118897042a04ac439821f127a17fc51b409d80ce1efc1bd83bd01620274010889717ea04ac4e7409d8f7e006c1bd83ab00ce30a4058812113e202743cf40b18f7e0dec1d5890c807b019c3df837b077a0eac1ff8c29024e00f43c480b111f500f61de87bf0756019c1ff8c2911f6049c1ff81d30fa628dc01e802103421d5c5e182510f3d019e3df837b077a0eac1fe81470f3e032403387d507160c8c227864b004202fe4f8801a80cf1efc1bd83ab028e1e7c06487bb077a020c1fe8067112e04ac4868a3707160c8c22784510c9e18c43198ad703f21a1c42f84f280cf051c3cf801b04821efc1bd83ab01921eec1de80830f9e0ff401085eb11ee1f4c1b28451017e03d41c7805d00ce01041828100828f0eac1de87bf007e00840a383fd06f624341828303023a180c44d8a43146e1d5c55b87c2828f0eac3df837b077a020c19684fe81930ef43df84230042171c602409d8756290c14a87c281070ff44794063831e1f52022c0c90432020a01fc3bf077a0eac3298045084600fc44b812b00c602741fb83fd1279027632983af08a605f4421856f0c85018e2ff856b061d00fe1de80450846177432983ab007e0eb42dc85ff073e018c1fe862c80c7113c1b08310808b1efc1de8653076e0eac022826b02ee1b3c1ff87fc808b051c3df83bd0ca60eac367804500c6180420f837d013a0f8a031c0630f7e052c5ac4063876e15c43fe83ab077a194c3df86cf12720e2c2dc87c914ae018c3fd414b876e15c43fe83ab077a194c3df86cf074e018c3fd83690295051e1db83bd0ca61efc2d587fd02ee0eac1fb83fd171a0e9c03187fb0fc20da40a3814b86b6052a0bbc3b70be21efc1de8653075605f4135836b006e1b3c31c841f07fa006c5c6823f02ee1fec03188f705da1fda0bbc6530901018e03181770041018e1db83bf077a018c0c2c23f003505de1de83ab02ee177444b812b007e0eb42ff8b5915620ff45fa82a282ef0edc1de81770fee060628e8257003505de3df809f10f1018e25e85c90bd6264c46d89fb12a214841e680b900c500fe329803e81db08c41198181013203b20b8c7f70e121e4a0b4c25d0abd057e25b84c50ec1052e0ea897c828f012c4218562803b007437a414588e61ed412b41398ba2006a04fc2b7092a027a099c3e5003d047e47a802081db0bf434d40db937a10041fc8a5b1376185a056cbe90fb61d6412787428153039c02a809280e706c40bb405986920ba2028c14b0306261a010c9310ed2016440e801b00421ec4397807304aa206a010c33f122a1e6c49887690e5e01cc40d84d500b2207400d80a900a22d6c5318905010e095c45687db153e2dac1d282ed04a600843eb87c105520b8a054c059103a17443a640598afe014639789310ed201443eb8059015a1ec4054865901ab210400d40ad80a21f5c49887690e5e1f0448780dd00350166397881d00b21ec44088073158a206a03fc22f0436143202cc81d00b2206c498876900a21f5c408872f0f820cfc3cd807f099614d4050c90f0142006a03fc81100b224c43b480510fae009c268881b0a3a29141568901121e006c03c807501b61e9c0dd816880a32044028801b0f620cfc48a879b0f6201fc39789310ed216ac1de80df010e17d43ff8ad3015701f403b88af0ef101fe40e82cf00361cbc039881b16b612ba02cc0730e5d0146408872f00e6206c0288ac510390146397807312621da413d84d10152115c1e383ff0cc2186c2d285150a662bdc1be88eb121a0aa410d822f1226273a01cc72d18de1ff200fc23f1155006e00f80ab0e8a00e43a484c900b21d34056874b0a3a01fc39880ed00361cd432985cd09fa17c4043860907ca014408f80d5051e072c126411f8ca6190c2a4856f0a7e160a028c07f0e6203b439a85cd003e01643a6801b120a1c44531827b08461d0412683b700a1006e0558745015a1d2c01c87490a3a1df426480ed0e6a1c4400d8747023d006e1de84c9022629bc00d89f90682306c5478786823f02ac3a280390e9202b43a580ed0e6a1c4408f83dd02660ef42e6851d099217c40f78a630c120cbc59889f8823f02ac3a280390e9202b43a580ed0e6a1c442e6851d099229140f989c10db619b43178272815b01643a68355003d0166055874500721d24264801f09fa01fc11487310e6a1c4441689d50aa61d0402c874b023e00cc1de85f50e76135c1a980ad0e52256202cc01f09fa08a439a89d50e820dec055874500fe1cc401c8749105a016438885c7099214744bd83e502722ac41e082a916062a8415e86b90e7504e62a9877d00660fb4333898d038610d4280411f803e2b2c32c83ff066e3162076c0ed003d00e601c801f0e96195c08f86170c3214ac5e3411f803e1d2c32b85fb18b22f1c29d407f8532007a01cc0390e9a171c00f811f09fa) (q (ReplayFast.packedGroup 6 0x1b2445d42958fee01f41db8a550f9d088e2e6899683c3090c1cd8ae1080e0c8a0dcc14302e7047437540ed847e07bc2f5880d126e182c09785190a4203b20a1c20303f21baa045c0f303c1006600d81b9188e0a54302824106ea07dc115850d0e4e050c06e8c8702e60064169822300e2022a169ca7504fd06e600d8727052a17440dc87f7078209043b082d307ca2af44f88175101a05745488a7f0f9d0b4e00f829483730a5406e82410ec20edc437884b037206fc124834715a601dc33680f70a190a5600d880f03b6023c4068727052a1d8404a892b0f250a564448726811f0a54047402585b20b4c012841314220c744bd437f85060bd21b5c26904fe0bca17dc28905460b1c1af836a82cf090c645816703b609fa13acc8b04fe059e11589070a19044e27382b7083101e63b385cd06fe01e408982fa80f3009c03a807900fa059c13a8c170ce90dfe03e87fd06f601c43ea849b13b50bee088890505f5069e1fb81a686eb0dd4407437983f214321bac06d0f250db60138028813b0a2416e8283013a12c2075c2a909b2009c075436b85460a6417940c784fe09a40634363913a1dba197c3c1065d0bbe30b861d15de17ec20181d08203186c2fd8100843f17ec299866e81c305d407041db817e03820dac37508fe11ec27c852682eb006c06e8ad082a70564077cc4101dd05060848286827b1434049808d01ee04f2084c23b003503be44e850c81970fdc24e801392160fdc1ad81d30196004c1988a5f0a2a087c4dc40cb8a720fdc065849c819b057414080208197033400d83f706620d6c5f3862d000a24f4016870110b609044dc80850196076c4ee40cd80360fdc0c483310a2a0f941ad849d17ce18b4002893d140600b438084cf047e183c2f485a10b4617b42f7847701de0a8c06640ef8b960ecc15f82ab028212fa016c15d050207ea009c175066214541f283f7002600b40ae897b093900b61e381e506d2196c0a98042802705d4065802d01de08a42c683f703ca196c198851507ca074c177844710860a3c17881090a12141c28581b50702004a177c175019600b407782290b1a079432d829b04860bbc389875118de1d72177c3f706620d6c5fb803114a22e32016c3c703ca0da432d85970d9223c4166802c81df03bc1e383f702ea07941b4833102a70d6c5ac862d06120baa08fc1f71295004e0098cbb02a5032e1ad80ca805b0fdc32d8369078e274c01682ee8197021419883f7000a0a9c31681750a2a0f940e981090512047c25884e3019505d6198851507ca074c2a4850502ea0d8c114822d07ee00c4501800f02120a8a0bac175010a0d8e282833106d905d62c585050b120cc41b5817503620d8a1b5c505066214541f2836b06c70d8c1b6c3f703a10dae2a481d30ace0ab44bd836682eb311c0ba43678ece003c3cc4363908603ba163c26d04d6012a0f2c4ed06d2196c44140cd89c60a2401082f3088a03340f2411f83120d7c08f8289058d053e0c4814e83570a141418be6829f09fc010410992f6297a065c28905320a8c08481ab12f20d7c179826b0196053a1afc2890b6e0a1414182c78c5a129a0d5c2a305320a2436488c104da11bc17982f1094e0a1414182c70c5a05e41b183310b1d04261518299021213944bc410987ca019c08485e9050a0a0c52f81850c19042623682a305320a240d582f3004209ac1eb814f000a0d6c28940cb87020422062c0cb01890426237810885ff0b9417f879086b3195c392405f80be0dc21abc4db06d90d56115821a86971eb40e987ae86830dec1e0828102ba09f43dd42d7857e0ed416b41258a2a0494243433f8fb211da19bc3b512890cbe1bd832d18510c9e4de86850c2d0bfe06582fe86471524178432188ce0b7401084b102ba05e218fc3e513790c6e222831986b61042189c3c7089216541898598862b15241ea82a2862713bc15143118a92093c3d2430f8c3e115a182c61f086509e630f82788027187c00943038c3e197217fc61f085d0b2e30f82ca85ef187c2b940218c7a008217ac64100410bce31f802085e3190c01042e9884e0082171c65300410b762b5802084db09b4010426b84d60082137c26f004109c6138802085ab10a401042c788560082157c56f004109a61348020855b15a401042a58ac20082151c4a500410a7631d80208533194401042958c920082149c64d00410a262b28020850b180401042838bfe0082140c5dd004109fe2ef802084fb0f0c434427784821d620d7c5d7035d09d626c86f08237174c08d427388ba1c3a10cc5d9043109862ec86d482db09846104117822e05b2128c5cb12ad093e2ea891682c31754263402989a60582006c00d0051051e623814680a319dc028424d8bb2124a0d6c73f0359091e0ec8530846b0a9448641cb87f2072a118c1cf0b3d00f61df803c843f0f9411e8610843b0e941768a2e84330edc03e8366842f06e41238282842b0ff40d9420b862a1c32103c41f004102062f28081084a0e8a0fec3f7036507d61ae8379036507ce20185a483ab192c01040c7845207dc0638c9a8397196457241bb860a12120cdc5c7180503ae15e83bf05ad036641c823d0a46146c50d80d901d5063e21b843082c7058c04941898c9e00820bec495078e0adc1b484e71816239c31684850b7a020a0bbc3c306f6136c3c882c70aea) (ReplayFast.packedGroup 6 0xb8c13682c7039a03cc026879706de054c073814b08a9054e1b78207053a077c18c89dc809b0b1c026827b0b9a090c26881ef14c6241434e8a6f0b35053e0c0800a80d701ac00982e3018e1c5a0a5c797054a00c2035c06b01a903d607a81a708a503d60ae82070ffa0ecc3ea8a5f07fa05aa076c28905060b7417940db850a0a0c52f406b8026002c00d823f0be21c4c17188f70e5606ac272806b108609ac1788295040e0d6c1c78bf680d71394171829b04da01ac163408985e2114c2a483fd07ee003c16e8a5280d70dbc0ef831901ce081c5fb4063878205741a08ad708a5016e421829a802701ac009808901ea054c07a801301da002c044801b02e2073c0c480c500c6016c023c27f008d016e06e8241007a0a2c4da819d0f1e1e24267883902e61454011805b161a036a07ac01301da03d40a54141848a05020a5c01b040a322c42540f580da004a076c08901da310c38b40ed80261cb4005808902b208f42f888f70331030e1cc839b07a60ddc3394063829e0d6c0d1401986d2006441a401380c61cdc044800b0e3203b43d68189018a04643c280f50f3e0f1c1b481a30026030c227411984fe2b8c39c40f5859e05e43d283150b960edc03e81ef11fe088c121812d05e22cdc4f040db85461512044c08901b602243a9801b0016090407a81890d121a8207ac0890ea6006c120871301ba002c34486a1018a1d741db886f1096067412481c8819b14cc501408982320354044801b019a07540c4888910310336005811901aa022400d8aa91112206406287fd01ea0a9418a814f019903d608c801b01122aa406a814b1112206413f80f4829701fc04440f58296022417982f102da0ba40af83fd05f2077c07a41738be209040a182870c16092428d8b230abd05c6120868882db0a1414181b2829f0f1c1b4814f110a07f4227414b84de09c4025836f0296081c0b6414f840e0854061414387e6320a08cc0890036002c0d4824116a62c8c6318a1b020b007c1f9855e819b1f5441786170c320fe462d408980c6002c00d808903120412061c9f506d2030c07a820700ba052c15281d116b20e3c19a408982320224062c15d06820dec1e08885019a074414283f7018a114c1d780f4819b0a0c15280cc811304643d2814301120f1c1b489f5089e030c10380f500c2052c15282a316b20b34175414b8632077c0e8408980161c6408c87a50296050c3cf808902be0c540a7816d050a0a0c1b281d082db053c1788285050609c40b6415f85d2081c094831306b6057a044c79f004e0edc0448407089e114c1a480cf0c460e4c04840898f3e07dc6598ad10e72033c17c808915aa0dcc25f414b82861c643c281ab02961e7c1e3836913ea113c0618207063205b6208815f871e07420a5c07d076e29520a1c71907fa0fdc0e88283054a050c010814f05e20a243c2824314a1050e15282e906350466005801b020b1eb4076c51d04ad036e3b3806b905e01aa06ac04f0e5902260c482a3020a05340ae80cd04b211541428365000901ae0ea8a2a80c71ebc0ea80da808b0a2414183208033004c227400b8016203c00c87a9008a19640e585bf034a2f9a022c01b02e600643d48a430f2601143938761010e037c1de8ad1011a2e0c3e780710295011600c87a9045a311c0a1400b8e4e00643d481b9045208b43c987610016263c031808900321ea40dc82290f2608b400580450ec1018e00c87a9037208b4005815f04521e4c3b0806b16ce263c32d8369067614443fb83b700fa08341e38a3904c1002e00c87a9037208a43c9822d0ec20354005831d1019002e00c87a9037208a43c985cd01aa17ac00582430c52101c625854900c60a3c146829101ce0da4064817081cf1154009859481ab00643d481b904521e4c005824303de23fc3fb80630b9a02ae10880710681018e005824300321ea40dc82290f261734116876100c60b1c044804d03de021c5318905101a23fc10889590fee01c426b82e50f9d018e00c87a9037208a43c985cd0bd6002c1218629080e2ae43fb822d0ec203541e181af0f21002e00c87a9037208a43c980ed045a1d84055808901ce0cf400c81b90f5208a43c985cd01da15dc055822d0ec2022401980e702da0d34005813700c5039e1a680190f5206e41148793015603b411687610112039c08c434d837200643d480ab045a1d8406ac0d50f9d05b60b6869c8143236c050897a85a716642ca834d09b5046655c87f7077a2adc0bb40ab80321ea407684e5037208a43c985cd045a1d8432d829b019e006c1698ad3023202ac3fb411980321ea406781b9045a1d8408c8ad10f9d046600c87a90cb608b43b082290f260da41e2811885a700643d4865b037208b43b082290f260eac01e83b706d21fdc08cc2d306f6004c1ad844f083a0462191c55f0e3e01d45994295853611342ca41ab8a92003c15140ed8036174400c87a900360c8c0d58843032e00643d481b9045a1d84114879301da021c14482af05e60bc42dc82850506057408c829481db00643d481b9045a1d8411480ed0f2506ae00c87a900360c8c0dc822d0ec208a43c9880d053606dc0e681ab0aa603b20d5c2e905e21524007858505120d2417a845507fa06aa191c139037200643d4822d0ec208a43c9880d05c60c762a9801b01db096c07642d386d20f1419d88f1001e)))) (q (q (ReplayFast.packedGroup 6 0x2c11e88390496066c4f889510a46063c14340cd87820dec57f832f121a020415d811d0252065201fc0190e2600246548751007e02a6384875c807f00640048ca901921d4200cc0ab001200643508679019a025401f80a901b1039e054800881b300243d287090f0900fe0048679007e02a6054801a807f0024005833b08ba0e343c2801b0b8e17ac11f825b03de00fa066c009003219e40558095003602ce04c80a9849626d204cc0a90f09025e1aa87388117143439c403f8b5a02cc1198629012e026433f40198d42196c0ec8009015617ac2e3803f078e07944b08018807f1a8432d8c47045a10b4045821b060224fc1868035007d02ae35081d30012076c1a5876703a6015a01cc25b019200e2054c70901921e92053cab1160e28da04dcbc30ea9023e5e186ca80f706c417b406b8ff617d43e940618ece29e41fd835914f2100c50140438e5a01ec32b861913b2185a004c06b0011004e2af83e10f8a2ab2004c0090026002c0218061011e0ef4053809b0f3209fc13481f7044201c4534801a814f08a43cc809b8036037c03cc3bd09a205644e280790119023e021872c80c3010c004805d8ece015e11683628093311c0eb822d0afa0a7c16381ad00ba01840a3850b007d010e004801300160a4c4178617011e031c2df8619177214541f2804300b6015c1de839d01be2bbc4b48bb7000a0d0c3ce86cb080e01241448791191a0bd45c681ed0e15012606f83bd15a61e7422e800f0dc211dc2a5804880af20bc17080088087002400980430036037c14985bf077a023c350882f0c320f945dc879d08820d2457780ab000a18b449e822d05620d4415082c7070a0184175404384f627ac05e87130b6a089201dc34f18361102015c0c70e690036038807d05ca1ff2004c0090056003404781ce801b00ec015882f00120564009800b014e006c07184c9012a311c38b81f306f20ef4101850d016a045c002805700862edc04d8093104e186c16785150152003423b40a78076004c5df801a8137004c09580a705020b5404d86fa80870a2423785c2807700ac06180090086006c00580130e32037c264802b001203341de882f02b20a041bd803b0f3e0f0c046894d0e7201c41f2854105aa09f2066cb830f49029e1e48ad4808702543c2403b86f60ef43ce8b0507ca101c30d851513761bec1a982050b9a21cc1d482bd14c6161c0cf803a805701ac021800902b203bc0158043002603a40a0406b8272004a015c72d002617443884009814e1d4c00980cd077a01ac074882f0016023c00d81f30d42016c413802b0c360f941fd8a0309ea08ec004402b8ea60ef404786a106f201fc13f820501d220bc28a80b711ba0f2c1be80570b8611dc286809301ee11bc00682d10b9200aa066c0a70e2502de0e280cc815707cc30b8aef0199029e053806b0c0a004c00580b7018601fc00d827f077a03a411d82171442212448e8c630906090c0b186ab0dbe02aa061c82f14320c9a05bc0a7002602dc07481c102120a2a05bc0a700260ef400584d100d620bc39b80df01861e9414080d907ca186c28a89bb05aa02dc22e8477055223ac1e180e596ba1e7a05bc7a50f221e7c013835309ae2c140488587033e02dc0e1895881b30dec06f83bd0f3a1e7c1e1894c8187037c1de84d1104e2b4c412807708c2030c30d8515148a11dc56886648187118426883e5114e1e7427a871f0fb2044423d40a780d6023c395806b0e32006c0e0829713fa1c5a035c01300d604e43b3406b803601ac05387af01b2030a055c4d1077a03a456983790155036613f8013001613441de80e915a60de411d884903521fcc1458a931436090c1a3848302c61aa436f80ab815603640da83ef0665036601380e501fd02ae268823b143606a41f088fd130a291423c80ab0cd1030e03f87ae815716742d38097046d029e389806b0e5902262de837b145d01ae021801301b2002a02bc45b08ba0a242e140438026015c3d74013808620bc00982e31455016e00584c90461010e02d804300d6004a03ac32d15a901ae171857c80b7004c16382e30086022c009822d0087004c17180c700d6010c3b3800b09a2004c1718799009a016c178854906ce0a2407682af05ea210c2db82850536297c0db81cd03de029c03a8a6f064a06ac2e680430ece01ac144808900fa088c096812f01860af425683c709e502261e087fc80eb0eac07a405b8b9a090c0f788ff01561ff2026c7990b9a1d9c171840705d205740e687fd076e01f4414824d0486006c14d88af019e2b4c3bc404380d6004c171804d029e1a84272807500860bc4156805a8087004c171824304d20b1c3a880f306de07bc22a804301ce032c151859909de23fc1e2875c80eb004c0a786a109ca0b8c03a829b040e0ba41718843089a0ab420883190d4901d610382e905c60b1c14e836f03be0c64501404d80260b8c035814f018e004c171804d00ea0bc42a4814b10860a6c2728797001e0a2417a85b703de02241e383c109e605e43fd84ad025a088a0a5c549055a0abc007879680eb0b8c1748207039a0a6c421844d00ea1e5c156841106320e3c4ee407585c60ba40e6829b1086065c226844b088e033c00d814b15a6296404680d1046a01d4535834682970ba40e6820702ba0b8c1db87fb03560a5411a8319071e0012026c00b0026) (q (ReplayFast.packedGroup 6 0x2433c83bd0036037c005806f012a1d4c5a884d115a61eb400e8841001611743d787ad095600041de801b01be1e7c011802900320fbc51284768053002c25d833e8047000400484f50be615544538ac70c361e944818a5a803b01bc3d78009000202543a986790036210425580090b8e00041de801b01be1e7c0bb87a5081a19ac18383e50586186c2a48a5b0dde0c02009c0130002003401f83bd0036037c004800b16a200742688ad3148608a4033821b021e0c04003803b13f20c34185884101461f6449e86f905fe01dc380401d99520032009c00d00de2e64521400d802600340ac822f04361ce2006c00b0012000400986790f0a00cc0388753188e008c25b801d0aee0034187851505dd007600584b708ba1d4c62380090f0a1eb4447801d0956237c1398477031a05fc0ab80290f3e0aac02185f30a05010e00584b708ba00041de801b01be00245a885c707b61a44034811501f603e42d684990c42083a014cc4700020ef400d80df09da27ca011c00900021e1455c87a50cf2006c2fa879f004615dc060830f063d008e00087ad111e12ac271819500460ca402f4023895600240f48592803b0024302801909ee1f3200cc001077a006c06f800916a212ec3598238802701c4302801d00260064021872a80270024000800b003a01c41de80130146019c19540138002006c033884100020ef400485c70016006c06f8b5115a6004c3cb8789104e17d43c7840d058601dc21f854d08c21c7c2bc87d9022211f2009c001077a0024005801b01be2d4456984d1157200cc0358553104e008c28b87470025008e2af8323025e1b6a00ec1dd00e218140008009077a01ec019802900aa00740308074803b000400d80df001208b411281ed0126096c011801c80530024000807b15720ef400d80df16a2019c02d86a1104e01e41a9802880f7026c3a8407980f21d5c2fa875c80f308b444e808f0bea1c0203acb6f0d41015600584b70012000455c8067038e1a82014c0290b022c5c2a680548053006c00080c107ca002455c800b0a2a145c30d80290bd2008c50540718002002c00d806f0e5a1ebc3cc80df00ae01e43b3406f8272000202ac055005101a6037808c805300041a983b900160b6401482c5055627b200cc0010012002c38b8ab9105a02f42788722801b0024005845d0a9e20ac08140018036002400685eb000219e4034801907ca12e2034c9f100110066006823f00120034005801916462d4c0008143078e19e401a807b01ee1ce200cc00d02660004004867913e20064000800d001219e42e3800b010a01a41008235059e01d40fb807109a21eb41b4823f11b62d4c0a18b230a2a127c356809708ba029c05a83b70f4a0b041bd808115fe179424b81290566152421d818d1372164c085817b05be07ea05aca5913ee157a053c5c704ba155c62540978f5a17ac2e3833b0dde2eac3d28549076e10546258a5902d1021603a8001001a002433c800b047e08d45a98143164603dc4f8807b8016006401e807109a200043d6879f093e03340138ad10d821e944c881f10d020b6a03ac019000200340048159045e086c03a81210e7101d600c800102b208bc0344071801603b4006c0010012076c3d7834b0aee00640058159043e00341e083c702f21e943cf84f3096a00d40fb87df09c201c42db891e80e30f1c1e081790032056400488cd00f612b201ac0990cf10036000800903b61ebc1ff834b0032056465987390cf2086c0fc80b5045e003433080350c350036000800903b61ebc1ff838b069615dc00c81590f3e01d400682bb120219bc0838183020201c42d781eb04f2089a01ac9cf0a2a025a000c001006a006c0538019010a03640048797000e313c0fc80ab156e11ba053c035014e021611480850436001a053c0a700021c5c06580b70e35032e00c8ab7001102de08e81f9001211bc055c23f0235029e00c8159007a029c3c4856d006a1e5c32d84e50032002c26880090002171c56889010eaa033c08e829b0876090c018894704ce101c3c7845507260d2431140a78032002c0048001006a171c11f88ad156e24143e6814316a61ad204bc00b09a200242a788df02b62da2034c21b046900d600d8035000100fe114821b0e3500d6055800a801b0e2c03a82bb0325000600c803f000201a43cc8819001a139432d803506d2032c16940698cb20ffc57782c8801b002401f8038800300fc06a80010032002401f85ab0f32068400688ce807f08a452180f10cb22e62000c577003205642798009007219641ff8acb15de18742db85af00022adc0344019801200fc00c81db0ea5006601f80190aee025c3b3800b028a006a04bc65907fe2bbc05b861c807f002400c800b007e1474074403f8032002c2648009007e19e404b81db0f5e0ffc33080950c361e1428a80a70e121e9201fc03f01cd03b628e800901d3061446d40e7812e16ac02b40ab8a3a21f400440978012076c01f80d5001202ac04b80988157015c116865907fe1f44112403980721e6201fc009003217ac005818511ed006605580190e2600fc0738752807f1a8401f80ab003603660998035878e196c27289f5046a210c079811d0306062c0c6838f006900fe00c8009015600fc3a98a3f00321a84389875700160024055803f0ea6048403f80cd0eba117412785550012) (ReplayFast.packedGroup 6 0x16bc05889dc8013002c09c804d0f2e196c00287890096007426285eb0b9e04ac272823f115a095c00f807f00120afc312878f135e101c1e083a0809b002c043801c8097012c00ec01d009a01ea00ec1390d42196c00d85eb000a01443a88c47045a00340f1823f0c161454037801d0b210146350801b016e0094272818d02fe08fc131404d81ae002a025c03f0e69010e0108798806f002c095802d0f7d004600580270a9e0afc573801116221a2c4778c4c805f25cc523401d8016032401780730595005e2e8872c8023002c4b285a702c1003e0058c4700a60094064802f05960192002c005000f000400b4005800a010c396800f05c6012c3b380c70021001600580430036001c166800f000a08fc1f28019000202a4308400585c6012c1e380950032029c49c82350b7a17042dc808500ea007401b8361000900de175830908b10076005850b0a0a04341b582f304d60552007c00b003a010c0678095003200dc1fe800f0156294a01bc043078e027c11a401d8086012c04f86d6800f002c02183c7012a00641bd805f010600dc000801d009a001c007c54f001602dc0558a43001e00c2003c0cf013e001a026c0ab140500de1e3837b01060254171802d02ba0a0401b862d058e0dfa021c00b0086205409c872d1042012c051800b0ece1ff43cc8367001601f409b801b01be034410c88190426103c04885510d45012e04e82a70039010e09c804b0ece002c00c837b00be010c3cc876f0002047403a808f0662206420281a107b20a04057404b936e018a021c01906f6017c000811f07b210141808331011a01d200ecc470125004600581590f320d9c2a4801d10320684171804d00220bc201fc0870015008e5b7800a803b010c0114013988e004c01f801c80530b8c02440238cb60da427280250b31007600e80288017002c2d9801680430a4c05a4017818202ec04b83890c35003601081ce8017003406c800b0b6613843d7804b03ee005c02a802300b202dc0fb80508097008c02c87670faa03843d7400b801601540fb85b3011604740a6804a80b3138411580a08097096402540558b660a141be87e280a30334025828301360152025c06103a200fc019400b8016022c0a6811d00460c0c0fb84e10b66006c02c805104b2174417b8005019602241fb817b078202041d7804a81b30034051c1f70452028a000ca090001034608980008107020c00040cf82fa0002066c1f50001032e10e800081931a7c000409f813e0002057c0af00010306347800080a3014400040bd8776000205dc187000102de5418000816b054400040b389ba0002055c123000102a61298000814f02ec00040a3950a0002050c1490001027607e8000813705940004097824e000204ac4950001024e4d0800080130024404408f953a0002046c2090001000e0018000810b257c000407f80121aea03cc247000101d64ba800080e314b4000406f908a0002035c50f000101a627d800080c7250c000406196be000202fc3450001016e5ea800080b3118c00040578012149202ac7b90001014e1c88000808b1224000404389ce000201fc35d000100ee15c80008073121c000403389160002014c48d0001009629c8000804313a4000401d856a000200cc2b70001004e2758000801b00343968013001a1c5c03687188027003400c800105120e9454181910bc2006c12b85d10a2a0b8c009871b03f2007200cc00d0002151c39580011506178438b801903221c4c00d85530e3a134c11f80c904ae233c3e686e7153e1c8c3df83930af2009200cc0011506178438e84d30b8e17ac55c83b9099a006c132801907e21c4c4bd87e70aa61464029401380020e9424589e916be02742508044801b00340098020802f000414483a5002e0a8c0dd835f094e25ac4728178804300043d787990a8e2a0c00d88190bc2037401e87d5037a04f200ec285040e0fdc1be816e802700041d28a8300ae1d9c009828900061dbc4db85c308c6036a009c001150617843ea801b108200e2006c00d0026006c000854715060074010823f005203743f98a06805300042f085d1047e0e943c2879f004e17c43058253066e1e94075802c804301fc3a9401d80022a0c14484df0af6137429681d1050a0df405782a0802700340008a830bc2006c2e880b2801b00040068159074a006c2e882ed007a004c26a801d05c600843c4856d04ae007c12983e505520e1c16d805915a1008600082ed007a173452c80d1047e22b44828a9f05cd007600085d105da00f400985c7003a1e2405085210a32283445680b4803b0004176803d0b8e154c52c80d1047e096c45687db1829004e00085d105da00f40ac802900261e5c3e98027004200743fd4029800200a42a38796805300041d285471506001c0fc80aa8047000454185e08043009c4a2401d93c60d02009c001074a005c0dd828905460a6417d835f0952129c010804103ce0d5c461817905aa2002006c00d0036004c2e8800105c60e9454180490ea217342f8823f0c1a182c1f283f307d614641298a6300c60bf41508a1d0eba1a5c07b81f904be04fc10c40138ba200643a880130151006600083a509be0494074401381920bb4000400d8d42002e2a38000801311cc000c00103b60022000c00d00020024009806f0f5e002c2bb830f05de2bbc4dd400b8002))) (q (q (ReplayFast.packedGroup 5 0x3e00d800104760004003801b0ba2003c3ea80e300060a1c1218275000217445b28766801f001c00d80010ba2038c0688819047600043f9828702ce1d9a004c5f100fd00160358a2300f10006000800b016e007400484bd0aee1c6400180050ea60034095879f002a00b4013802b0f490036000809f0115001600580010b92001c3d78009097a001400e87190006003c095803d0f3e00b43d282bf0d16004400687848023002c15f85c900fa2cac59481ff07320e6c09d83d301720412007c0010026006404a80ab137100360008003023100260058001001a1d4c3d680250e32000c0078189019e0314095879f0f4a2e043c280b70011003e000800d000a1eb4000871901be003c3a9400d8002002c3d681d9188e00340028025000601a401c812b0f3e116c00887af0ba2062401683110b21004600080c2800b000439b40038002002c00d80030cf2001406e8a01000e20641208a74800b000400d80030cf200143a9800b00021eb400387af0bd617444fd84070022006404a83c7013e02ac2dd82348023002c00081a10f0a12f42e7812b007a1e7c05280110f49001600180010f5a000462388a100461e12001c001000602fc33c4003801600040018753000a19e4067879f025602dc01280210013002c00080270986022c03a82a905ae00243d24021800200d2001c001000a19e4067800304560262002c139003a001406880070faa03843b340058002001c002401d800204e400387ae801f03440724005860a0012004c5e5005d00160058577001a009403c806b188e0764034803b019216441b880410595000e2bb800d03b2014c0348b39001d000605180030002010c00580870006008402e80018016001400487890e2e00a400081590aee005401384c3016e00743c7802b807e0b5a00ec00b001200143c48717005200040158003003900ae005800502b215dc00a80448003002c014800500121e2438b802709861e5c015800b0e2e00143c48003016e0094018878f05ae0aa400080328057000c3cb82990ba200aa014c0090c0a000c39a875115ba08fc49d80288013002c00180870011011605b836d007f0aa400080448013002c002812b02720b8c01b800900921c4c01f802d0eb900260028008807f002c26185c9057e31bc03e81e08063002c002801d825600b2004c0490ead000e00580090aee000c00280310f3201ec0ac8015003900c60118008803b000405e4009800600243cb80670f310026001803f0d42019c3b38c1900b5000e005801d001213042bb8159027217ac2e780050256068400a87c30f121c5c4fd840700221e3c05b80710782000c0fd80b30062) (ReplayFast.packedGroup 3 0x6c06e8003001a00dc00380130faa04ac01687fd00221d9c11d800b0fe6009c15f84c30516286c0df8a2105ae082c16c40118016001c007800d0026000c095802d0ffa000402380108027002c001800f001a04ac01680370002006c06e8241051626d40ce8015002e05d4005824116461d740d4801f107209dc1f98012802f002c2f38001048203742e4828b136a067459180030eae1f2c12a8ad3037e06a400f8077062e0d1c1f9866d067204c424c40158016000400d800f000600341208b2301ba0a2c095802d008e191c0d4801f00da20e41f9867d0f1e004e128805680231e646458c6e801f003c00d8007002d)) (q (ReplayFast.packedGroup 2 0x318c00480d3002223bc13b401180160afc26185c900fe16842f6824f193a04d42ad40098016001c00780d50002172400d800d0e3a130c0028713000604ac0168723057e013c4648b230fe60022002c00b001a1c74001812b005a1c8c15f8001009e232406a80470e2e02b439581890009001e0058001001e) (ReplayFast.packedGroup 1 0x3001e000400680368003002c00085c9001e001c06a804f1192000c006801b02561c74591802d09861c8c15f80050e26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458819 : (runProg 6 (evenMask 217) (s2458819,get4 s2458819 0) p2458819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h3 h22 h26 h28 h29 h33 h58 h60 h64 h74 h90 h93 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u90 (R u74 Z476 74) 90) 106)
  have u76 := (R u106 (R u90 (R u74 Z482 74) 90) 106)
  have u78 := (R u106 (R u90 (R u74 Z485 74) 90) 106)
  have u66 := (R u106 (R u90 (R u74 Z486 74) 90) 106)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458819 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4147,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u90 (R u74 Z1328 74) 90),Z2369,(R u121 Z3143 121)⟩,⟨Z538,Z1614,Z2573,Z3386⟩,⟨(R u65 Z843 65),(R u101 Z1890 101),(R u37 Z2716 37),Z3920⟩,⟨(R (R Z1046 u5 5) u22 22),(R u106 (R u74 Z2150 74) 106),(R (R Z2880 u64 64) u184 184),(R Z4015 u22 22)⟩⟩,⟨⟨Z158,Z1390,Z2412,Z3226⟩,⟨Z668,(R u101 (R u65 Z1692 65) 101),Z2630,Z3551⟩,⟨(R u90 Z899 90),(R u37 Z1913 37),Z2767,(R Z3950 u76 76)⟩,⟨(R u7 Z1146 7),Z2218,(R u57 Z2923 57),Z4068⟩⟩,⟨⟨(R u71 Z321 71),Z1516,(R (R Z2461 u64 64) u176 176),Z3260⟩,⟨(R u71 Z739 71),(R (R Z1787 u3 3) u33 33),Z2654,Z3690⟩,⟨(R Z943 u3 3),(R u101 (R u71 Z1988 71) 101),Z2796,(R Z3972 u78 78)⟩,⟨Z1200,(R u106 Z2250 106),(R u121 Z2944 121),Z4096⟩⟩,⟨⟨(R u71 Z365 71),Z1571,(R u57 Z2497 57),(R Z3315 u124 124)⟩,⟨Z772,Z1848,Z2679,Z3820⟩,⟨Z977,Z2048,Z2834,Z3993⟩,⟨Z1225,(R u101 Z2322 101),(R u121 Z3039 121),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4152,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1355,Z2383,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z555,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2591 u122 122),Z3446⟩,⟨(R u65 Z851 65),(R u101 Z1896 101),(R u101 Z2734 101),Z3930⟩,⟨(R (R Z1075 u69 69) u93 93),(R u106 (R u74 Z2161 74) 106),Z2886,Z4038⟩⟩,⟨⟨(R Z164 u3 3),(R u90 Z1421 90),Z2420,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z707 7),Z1712,Z2642,Z3635⟩,⟨(R u90 Z908 90),(R u101 Z1935 101),Z2780,(R Z3955 u76 76)⟩,⟨(R u71 Z1163 71),Z2222,(R u57 Z2927 57),Z4073⟩⟩,⟨⟨(R u71 Z332 71),(R u29 Z1556 29),Z2466,Z3292⟩,⟨(R u71 Z748 71),Z1813,(R u60 Z2658 60),Z3703⟩,⟨Z952,Z2011,Z2806,(R Z3976 u78 78)⟩,⟨(R Z1205 u22 22),(R (R Z2274 u76 76) u124 124),(R u60 (R u57 Z3001 57) 60),Z4104⟩⟩,⟨⟨(R u71 Z369 71),Z1586,(R u121 Z2519 121),Z3319⟩,⟨Z777,Z1865,Z2686,Z3854⟩,⟨(R (R Z995 u28 28) u148 148),Z2054,Z2841,Z3998⟩,⟨Z1231,Z2333,Z3105,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4157,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1364 u28 28) u155 155),Z2392,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z571 u28 28) u140 140),Z1639,Z2601,Z3491⟩,⟨Z868,(R u101 (R Z1904 u69 69) 101),(R u101 Z2746 101),(R (R Z3939 u76 76) u78 78)⟩,⟨(R Z1126 u94 94),Z2179,Z2907,Z4043⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R (R u29 Z1469 29) u157 157),Z2434,Z3239⟩,⟨(R u7 Z716 7),(R (R Z1737 u33 33) u42 42),Z2646,Z3651⟩,⟨Z921,(R u101 Z1939 101),Z2786,(R Z3960 u78 78)⟩,⟨(R u71 Z1174 71),Z2230,(R u121 Z2936 121),Z4078⟩⟩,⟨⟨(R u7 Z339 7),Z1560,Z2483,Z3299⟩,⟨Z759,Z1822,(R u60 Z2662 60),Z3753⟩,⟨Z966,Z2026,Z2813,Z3982⟩,⟨Z1213,(R u37 Z2285 37),(R u57 Z3011 57),Z4109⟩⟩,⟨⟨Z493,Z1598,(R u121 Z2532 121),Z3325⟩,⟨Z794,Z1870,(R Z2698 u124 124),(R Z3898 u78 78)⟩,⟨Z1005,Z2059,Z2855,(R Z4005 u22 22)⟩,⟨(R u57 Z1250 57),Z2345,(R u57 (R u29 Z3112 29) 57),Z4130⟩⟩⟩,⟨⟨⟨⟨Z141,Z4163,Z141,Z141⟩,Z1379,Z2406,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u29 Z609 29),(R Z1655 u94 94),(R Z2616 u179 179),Z3519⟩,⟨(R u90 Z892 90),(R u37 Z1908 37),Z2755,(R Z3945 u76 76)⟩,⟨(R u7 Z1132 7),(R Z2194 u171 171),Z2911,Z4048⟩⟩,⟨⟨(R u7 Z315 7),(R (R u29 Z1473 29) u157 157),Z2444,Z3256⟩,⟨(R u7 Z725 7),(R u106 Z1755 106),Z2650,Z3666⟩,⟨Z932,(R u37 (R u7 Z1962 7) 37),Z2792,(R Z3967 u78 78)⟩,⟨Z1187,(R u60 Z2240 60),(R u121 Z2940 121),Z4088⟩⟩,⟨⟨(R u7 Z343 7),(R u29 Z1565 29),Z2487,Z3306⟩,⟨Z768,(R Z1843 u164 164),(R u60 Z2667 60),Z3757⟩,⟨Z970,Z2031,Z2829,Z3988⟩,⟨Z1221,(R u101 Z2310 101),(R u57 Z3015 57),Z4116⟩⟩,⟨⟨Z499,(R Z1603 u93 93),(R (R Z2563 u58 58) u178 178),Z3380⟩,⟨(R u1 Z814 1),(R u37 Z1879 37),(R u37 Z2706 37),Z3910⟩,⟨Z1020,(R (R Z2086 u33 33) u42 42),Z2862,(R Z4010 u22 22)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2358,(R u121 Z3132 121),Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R u90 Z1336 90) u94 94) u122 122),(R u106 Z2372 106),(R Z3155 u93 93)⟩,⟨(R (R Z540 u73 73) u76 76),(R (R Z1627 u28 28) u160 160),Z2580,Z3388⟩,⟨(R u65 Z845 65),(R u101 Z1891 101),(R Z2722 u181 181),Z3924⟩,⟨Z1050,(R u106 (R u74 Z2152 74) 106),(R (R Z2881 u64 64) u184 184),(R Z4016 u22 22)⟩⟩,⟨⟨Z159,Z1391,Z2414,Z3231⟩,⟨(R (R Z675 u10 10) u142 142),(R u101 (R u65 Z1698 65) 101),Z2632,Z3613⟩,⟨(R u90 Z901 90),(R u101 Z1932 101),Z2770,(R Z3952 u76 76)⟩,⟨(R u7 Z1148 7),Z2219,(R u57 Z2924 57),Z4069⟩⟩,⟨⟨(R u71 Z322 71),Z1553,Z2462,Z3261⟩,⟨(R u71 Z740 71),(R (R Z1788 u3 3) u33 33),(R u60 Z2655 60),Z3696⟩,⟨Z945,(R u101 (R u71 Z1997 71) 101),Z2797,(R Z3973 u78 78)⟩,⟨Z1201,(R u106 Z2251 106),(R (R u121 Z2945 121) u122 122),Z4100⟩⟩,⟨⟨(R u71 Z366 71),Z1572,(R u57 Z2499 57),(R Z3316 u124 124)⟩,⟨Z774,Z1849,Z2680,Z3823⟩,⟨Z982,Z2049,Z2836,Z3994⟩,⟨Z1226,Z2325,(R u121 Z3040 121),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4153,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1358,Z2385,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z3449⟩,⟨(R u65 Z856 65),(R u101 Z1898 101),(R u101 Z2736 101),Z3932⟩,⟨(R Z1123 u94 94),(R (R u106 Z2164 106) u122 122),Z2889,Z4039⟩⟩,⟨⟨Z186,(R u90 Z1422 90),Z2427,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z710 7),Z1724,Z2643,Z3641⟩,⟨(R Z913 u66 66),(R u101 Z1936 101),Z2781,(R Z3956 u76 76)⟩,⟨(R u71 Z1167 71),Z2223,(R u57 Z2928 57),Z4074⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u29 Z1557 29),Z2468,Z3293⟩,⟨(R u71 Z749 71),Z1814,Z2659,Z3706⟩,⟨Z954,Z2022,Z2807,(R Z3978 u78 78)⟩,⟨(R Z1206 u22 22),Z2276,(R u60 (R u57 Z3002 57) 60),Z4106⟩⟩,⟨⟨(R u71 Z370 71),Z1588,(R u121 Z2523 121),Z3321⟩,⟨Z778,Z1866,Z2689,Z3866⟩,⟨(R (R Z996 u28 28) u148 148),Z2055,Z2843,(R Z4000 u22 22)⟩,⟨Z1233,Z2339,(R u57 Z3106 57),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4158,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1365 u28 28) u155 155),Z2394,Z3186⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1650,Z2606,Z3495⟩,⟨Z880,Z1905,Z2748,(R Z3940 u76 76)⟩,⟨(R Z1127 u94 94),Z2188,Z2908,Z4044⟩⟩,⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),(R (R u29 Z1470 29) u157 157),Z2435,Z3241⟩,⟨(R u7 Z720 7),(R u106 Z1749 106),Z2647,Z3661⟩,⟨Z922,(R u101 Z1940 101),Z2788,(R (R Z3961 u22 22) u78 78)⟩,⟨(R u71 Z1175 71),(R u60 Z2231 60),(R u121 Z2937 121),Z4080⟩⟩,⟨⟨(R u7 Z340 7),Z1562,Z2484,Z3300⟩,⟨Z761,(R Z1839 u164 164),(R u60 Z2664 60),Z3754⟩,⟨Z967,Z2028,Z2815,Z3984⟩,⟨Z1215,(R u37 Z2287 37),(R u57 Z3012 57),Z4110⟩⟩,⟨⟨Z494,(R Z1600 u93 93),Z2541,Z3327⟩,⟨Z804,(R u37 Z1873 37),(R Z2699 u124 124),Z3900⟩,⟨Z1017,Z2064,Z2856,(R Z4006 u22 22)⟩,⟨(R u57 Z1251 57),Z2349,(R u57 Z3116 57),Z4131⟩⟩⟩,⟨⟨⟨⟨Z155,Z4164,Z155,Z155⟩,Z1384,Z2408,(R (R Z3209 u94 94) u122 122)⟩,⟨(R Z621 u5 5),(R Z1656 u94 94),(R Z2618 u179 179),Z3524⟩,⟨Z894,(R u37 Z1909 37),Z2758,(R Z3947 u76 76)⟩,⟨(R u7 Z1135 7),(R Z2195 u171 171),(R u57 Z2919 57),Z4049⟩⟩,⟨⟨(R u7 Z316 7),(R u29 Z1503 29),(R (R Z2456 u64 64) u176 176),Z3257⟩,⟨(R Z728 u143 143),(R Z1761 u66 66),Z2651,Z3668⟩,⟨Z935,(R u37 (R u7 Z1971 7) 37),Z2793,(R Z3968 u78 78)⟩,⟨Z1189,Z2241,(R u121 Z2941 121),Z4090⟩⟩,⟨⟨(R u7 Z344 7),(R u29 Z1566 29),Z2488,Z3310⟩,⟨Z769,(R Z1844 u164 164),Z2674,Z3810⟩,⟨Z971,Z2033,Z2830,Z3989⟩,⟨Z1222,(R u101 Z2313 101),(R u121 Z3036 121),Z4117⟩⟩,⟨⟨Z500,Z1606,(R (R Z2565 u58 58) u178 178),Z3382⟩,⟨(R u1 Z819 1),(R u37 Z1880 37),(R u37 Z2710 37),Z3914⟩,⟨Z1021,(R u121 (R u106 Z2093 106) 121),Z2863,(R Z4011 u22 22)⟩,⟨(R u121 Z1276 121),(R u106 Z2361 106),(R u121 Z3136 121),Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4149,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1341,(R Z2379 u78 78),Z3158⟩,⟨(R (R Z541 u73 73) u76 76),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2588 u122 122),Z3390⟩,⟨(R u65 Z847 65),(R u101 Z1892 101),(R u101 Z2729 101),Z3926⟩,⟨Z1056,(R u106 (R u74 Z2156 74) 106),(R (R Z2884 u64 64) u184 184),Z4035⟩⟩,⟨⟨Z160,Z1392,Z2415,(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z678 u10 10) u142 142),(R u101 (R u65 Z1703 65) 101),Z2637,Z3632⟩,⟨Z903,(R u101 Z1933 101),(R Z2776 u22 22),(R Z3953 u76 76)⟩,⟨(R u7 Z1149 7),Z2220,(R u57 Z2925 57),Z4071⟩⟩,⟨⟨(R u71 Z330 71),(R u29 Z1554 29),Z2463,Z3262⟩,⟨(R u71 Z742 71),(R (R Z1791 u3 3) u33 33),(R u60 Z2656 60),Z3699⟩,⟨Z947,(R u101 (R u71 Z1999 71) 101),Z2798,(R Z3974 u78 78)⟩,⟨Z1202,Z2254,Z2999,Z4102⟩⟩,⟨⟨(R u71 Z367 71),Z1584,(R u57 Z2503 57),Z3317⟩,⟨Z775,Z1851,Z2683,Z3824⟩,⟨(R (R Z992 u28 28) u148 148),Z2051,Z2837,Z3995⟩,⟨Z1227,Z2329,(R u121 Z3041 121),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4154,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1362 u28 28) u155 155),Z2388,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1637,(R Z2593 u122 122),Z3469⟩,⟨Z859,(R u101 Z1899 101),(R u101 Z2738 101),Z3936⟩,⟨(R Z1124 u94 94),Z2170,Z2898,Z4040⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),(R u90 Z1431 90),Z2430,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u7 Z713 7),Z1728,Z2644,Z3644⟩,⟨Z917,(R u101 Z1937 101),Z2783,(R Z3958 u76 76)⟩,⟨(R u71 Z1169 71),Z2228,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4075⟩⟩,⟨⟨Z334,Z1558,Z2470,Z3294⟩,⟨(R u71 Z751 71),Z1817,Z2660,Z3746⟩,⟨Z958,Z2023,Z2808,(R Z3979 u78 78)⟩,⟨Z1210,(R u37 Z2278 37),(R u60 (R u57 Z3003 57) 60),Z4107⟩⟩,⟨⟨(R u1 Z398 1),Z1589,(R u121 Z2525 121),Z3322⟩,⟨Z780,Z1868,Z2692,Z3868⟩,⟨Z1001,Z2056,Z2847,(R Z4002 u22 22)⟩,⟨Z1235,Z2343,(R u57 Z3110 57),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4160,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1366 u28 28) u155 155),Z2401,(R Z3205 u122 122)⟩,⟨Z599,(R Z1653 u94 94),Z2613,Z3501⟩,⟨(R (R Z885 u22 22) u26 26),(R u37 Z1906 37),Z2753,(R (R Z3941 u22 22) u76 76)⟩,⟨(R Z1128 u94 94),(R Z2191 u171 171),Z2909,Z4045⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),(R (R u29 Z1471 29) u157 157),Z2437,Z3251⟩,⟨(R u7 Z722 7),Z1750,Z2648,Z3663⟩,⟨Z924,Z1957,Z2790,(R Z3963 u78 78)⟩,⟨Z1177,Z2232,(R u121 Z2938 121),Z4083⟩⟩,⟨⟨(R u7 Z341 7),Z1563,Z2485,Z3304⟩,⟨Z764,(R Z1840 u164 164),(R u60 Z2665 60),Z3755⟩,⟨Z968,Z2029,Z2817,Z3986⟩,⟨Z1217,(R u37 Z2291 37),(R u57 Z3013 57),Z4112⟩⟩,⟨⟨Z496,(R Z1601 u93 93),Z2560,Z3328⟩,⟨(R (R Z805 u76 76) u78 78),(R u37 Z1875 37),Z2700,(R Z3902 u22 22)⟩,⟨Z1018,(R u57 Z2076 57),Z2858,(R Z4007 u22 22)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z2351 u42 42),(R u57 Z3117 57),Z4140⟩⟩⟩,⟨⟨⟨⟨Z156,Z4167,Z156,Z156⟩,Z1388,Z2409,(R (R Z3210 u94 94) u122 122)⟩,⟨(R (R (R (R Z646 u69 69) u73 73) u78 78) u93 93),Z1657,(R Z2619 u179 179),Z3545⟩,⟨(R u90 Z895 90),(R u37 Z1910 37),Z2764,(R Z3948 u76 76)⟩,⟨(R u7 Z1137 7),Z2201,(R u57 Z2920 57),Z4066⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u29 Z1504 29),(R (R Z2458 u64 64) u176 176),Z3258⟩,⟨(R u71 Z733 71),Z1765,(R u60 Z2652 60),Z3670⟩,⟨(R Z938 u3 3),(R u37 (R u7 Z1973 7) 37),Z2794,(R Z3969 u78 78)⟩,⟨Z1191,(R u60 Z2242 60),(R u121 Z2942 121),Z4092⟩⟩,⟨⟨(R u71 Z362 71),(R u29 Z1568 29),(R u57 Z2490 57),(R Z3312 u124 124)⟩,⟨Z770,Z1845,Z2676,Z3816⟩,⟨Z973,Z2034,Z2832,Z3991⟩,⟨Z1223,(R u101 Z2316 101),(R u121 Z3037 121),Z4118⟩⟩,⟨⟨Z503,Z1608,(R (R Z2566 u58 58) u178 178),Z3384⟩,⟨(R u1 Z823 1),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 Z2712 37),Z3916⟩,⟨Z1022,(R u121 (R u106 Z2096 106) 121),Z2869,(R Z4012 u22 22)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R u106 Z2366 106),(R u121 Z3137 121),Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z4151,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,Z1353,Z2382,Z3166⟩,⟨Z551,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z3445⟩,⟨(R u65 Z849 65),(R u101 Z1895 101),(R u101 Z2732 101),Z3928⟩,⟨Z1062,(R u106 (R u74 Z2158 74) 106),(R (R Z2885 u64 64) u184 184),Z4037⟩⟩,⟨⟨Z161,Z1393,Z2418,(R (R Z3233 u64 64) u191 191)⟩,⟨Z705,(R u101 (R u65 Z1704 65) 101),Z2641,Z3633⟩,⟨(R u90 Z905 90),(R u101 Z1934 101),(R Z2777 u22 22),(R Z3954 u76 76)⟩,⟨(R u71 Z1161 71),Z2221,(R u57 Z2926 57),Z4072⟩⟩,⟨⟨(R u71 Z331 71),(R u29 Z1555 29),Z2465,Z3263⟩,⟨(R u71 Z745 71),Z1799,Z2657,Z3701⟩,⟨Z948,(R u101 (R u71 Z2000 71) 101),Z2799,(R Z3975 u78 78)⟩,⟨(R Z1203 u22 22),(R u106 Z2260 106),(R u60 (R u57 Z3000 57) 60),Z4103⟩⟩,⟨⟨(R u71 Z368 71),Z1585,(R u121 Z2516 121),Z3318⟩,⟨Z776,Z1852,Z2685,Z3825⟩,⟨(R (R Z994 u28 28) u148 148),Z2053,Z2839,Z3997⟩,⟨Z1228,Z2332,(R Z3050 u124 124),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4156,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1363 u28 28) u155 155),Z2389,(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1638,Z2594,Z3472⟩,⟨Z864,(R u101 Z1901 101),(R u101 Z2742 101),Z3938⟩,⟨Z1125,Z2177,Z2906,Z4042⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),(R (R Z1445 u76 76) u124 124),Z2432,(R Z3237 u191 191)⟩,⟨(R u7 Z714 7),(R (R Z1734 u33 33) u42 42),Z2645,Z3645⟩,⟨Z919,(R u101 Z1938 101),Z2784,(R Z3959 u76 76)⟩,⟨(R u71 Z1171 71),(R u60 Z2229 60),(R u121 Z2935 121),Z4077⟩⟩,⟨⟨(R u7 Z335 7),Z1559,Z2482,Z3298⟩,⟨Z758,Z1818,(R u60 Z2661 60),Z3752⟩,⟨Z964,Z2025,Z2811,(R Z3980 u22 22)⟩,⟨Z1212,(R u37 Z2281 37),(R u57 Z3010 57),Z4108⟩⟩,⟨⟨(R u1 Z402 1),Z1597,(R u121 Z2529 121),Z3324⟩,⟨Z782,Z1869,(R Z2697 u124 124),(R Z3896 u76 76)⟩,⟨Z1002,Z2057,Z2850,(R Z4004 u22 22)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2344,(R u57 Z3111 57),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4161,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1376,Z2404,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u29 Z605 29),(R Z1654 u94 94),(R Z2615 u179 179),Z3505⟩,⟨Z891,(R u37 Z1907 37),Z2754,(R Z3943 u76 76)⟩,⟨Z1129,(R Z2193 u171 171),Z2910,Z4046⟩⟩,⟨⟨(R u7 Z306 7),(R (R u29 Z1472 29) u157 157),Z2439,Z3253⟩,⟨(R u7 Z723 7),(R u106 Z1752 106),(R u60 Z2649 60),Z3665⟩,⟨Z926,Z1958,Z2791,(R Z3965 u78 78)⟩,⟨Z1182,(R u60 Z2233 60),(R u121 Z2939 121),Z4084⟩⟩,⟨⟨(R u7 Z342 7),(R u29 Z1564 29),Z2486,Z3305⟩,⟨Z765,(R Z1842 u164 164),Z2666,Z3756⟩,⟨Z969,Z2030,Z2824,Z3987⟩,⟨Z1219,(R u101 Z2304 101),(R u57 Z3014 57),Z4113⟩⟩,⟨⟨Z497,(R Z1602 u93 93),(R (R Z2562 u58 58) u178 178),Z3352⟩,⟨Z811,(R u37 Z1876 37),(R u37 Z2703 37),Z3906⟩,⟨Z1019,(R u57 Z2080 57),Z2859,(R Z4009 u22 22)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u106 Z2356 106),(R u57 (R u29 Z3118 29) 57),Z4141⟩⟩⟩,⟨⟨⟨Z157,Z1389,Z2411,Z3211⟩,⟨Z656,(R Z1658 u94 94),Z2624,Z3550⟩,⟨Z897,(R u37 Z1911 37),Z2765,(R Z3949 u76 76)⟩,⟨(R u7 Z1139 7),Z2217,(R u57 Z2922 57),Z4067⟩⟩,⟨⟨(R u71 Z320 71),(R u29 Z1510 29),(R (R Z2460 u64 64) u176 176),Z3259⟩,⟨(R u71 Z736 71),Z1773,Z2653,Z3689⟩,⟨(R Z940 u3 3),(R u37 (R u7 Z1974 7) 37),Z2795,(R Z3970 u78 78)⟩,⟨Z1199,(R u60 Z2243 60),(R u121 Z2943 121),Z4094⟩⟩,⟨⟨(R u71 Z364 71),(R u29 Z1569 29),(R u57 Z2493 57),(R Z3313 u124 124)⟩,⟨Z771,Z1847,Z2677,Z3817⟩,⟨Z976,Z2035,Z2833,Z3992⟩,⟨Z1224,(R u101 Z2320 101),(R u121 Z3038 121),Z4119⟩⟩,⟨⟨Z509,Z1609,(R (R Z2567 u58 58) u178 178),Z3385⟩,⟨(R u65 Z840 65),(R u101 Z1889 101),(R u37 Z2714 37),Z3919⟩,⟨Z1023,(R u121 Z2102 121),Z2875,(R Z4013 u22 22)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R u106 Z2367 106),(R u121 Z3142 121),Z4146⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458819 ok2458819)
