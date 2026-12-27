import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2376024 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1695808) (lf 155653) (lf 155653)) (lf 127005875364007) (lf 136903762026649) (lf 3490073)) (node (lf 1695889) (lf 12550824099) (lf 6778806307) (lf 3539285)) (node (lf 100615985488019) (lf 55531042021381) (lf 59930565189677) (lf 12483354682)) (node (lf 88521223381137) (lf 1695943) (lf 2056315) (lf 13892911144))) (node (node (node (lf 1409359877) (lf 1884227) (lf 1409359877) (lf 1409359877)) (lf 1044931881915957384) (lf 53332555767885) (lf 3457321)) (node (lf 14027071633) (lf 1107986125593821334) (lf 128108474425541) (lf 3375461)) (node (lf 972865490711134344) (lf 44535120453701) (lf 139104127590573) (lf 2031623)) (node (lf 15235080355) (lf 5704933395) (lf 208915598884972) (lf 123156845821996))) (node (node (node (lf 319495) (lf 15033172047) (lf 319495) (lf 319495)) (lf 385063) (lf 139103322218653) (lf 3244351)) (node (lf 46731190542357) (lf 102266662387868) (lf 9076870068535266164902) (lf 3424627)) (node (lf 10478164980977407000588) (lf 8560226109437932765320) (lf 1657385143260479568) (lf 116558433779736)) (node (lf 55528894275589) (lf 121510330785941) (lf 3162371) (lf 15436513332))) (node (node (node (lf 84122371432581) (lf 15436873824) (lf 84122371432581) (lf 84122371432581)) (lf 3288670225) (lf 53332690051105) (lf 3408201)) (node (lf 117108525703317) (lf 175926222913568) (lf 136904835670185) (lf 3473791)) (node (lf 35736342749209) (lf 6241787981) (lf 2056419) (lf 13892812828)) (node (lf 125906229436549) (lf 1777753) (lf 3244301) (lf 12482773050)))) (node (node (node (node (lf 1106053) (lf 1884224) (lf 1106053) (lf 1106053)) (lf 1384489) (lf 1008925627771322520) (lf 3391773)) (node (lf 1187857) (lf 169328347856916) (lf 15772475619) (lf 3473751)) (node (lf 18143619768329) (lf 117111478853765) (lf 7315693613) (lf 1597575)) (node (lf 725166411895472272) (lf 5436448841) (lf 8389615675) (lf 15436415016))) (node (node (node (lf 2483134469) (lf 16912449603) (lf 2483134469) (lf 2483134469)) (lf 10994736881380318601250) (lf 53332555702301) (lf 3391789)) (node (lf 12013707411) (lf 11585104749883086422042) (lf 128108474179749) (lf 3506533)) (node (lf 50031738724379) (lf 57729259986953) (lf 1135037413930401964) (lf 85772107743256)) (node (lf 29139809902627) (lf 981901281160872082) (lf 141304224768221) (lf 138550008840236))) (node (node (node (lf 1368199) (lf 1884239) (lf 1368199) (lf 1368199)) (lf 16040468655) (lf 9298167940976811278492) (lf 3408193)) (node (lf 29139004465157) (lf 4362559543) (lf 7047258153) (lf 3219847)) (node (lf 14832378013) (lf 12175328519692063703106) (lf 1657384043480219696) (lf 16644243480)) (node (lf 99517413499043) (lf 121510330671253) (lf 3252619) (lf 12214337590))) (node (node (node (lf 92919001391241) (lf 16644866148) (lf 92919001391241) (lf 92919001391241)) (lf 3691421747) (lf 12986944728738332016672) (lf 3162443)) (node (lf 99516339626117) (lf 811075) (lf 7315742819) (lf 10201653272)) (node (lf 53328528777241) (lf 7315628109) (lf 1859763) (lf 15436316700)) (node (lf 8412526040113556504708) (lf 6510288969) (lf 3260687) (lf 12482895930)))) (node (node (node (node (lf 1204359) (lf 13423370312) (lf 1204359) (lf 1204359)) (lf 89464347790445215167578120) (lf 104576584825608357357961242) (lf 3359011)) (node (lf 2214731785) (lf 12148170917) (lf 57731139018789) (lf 3318163)) (node (lf 10330573015638421454868) (lf 7822338331541218279556) (lf 68726792429645) (lf 1695879)) (node (lf 2617548835) (lf 5436416017) (lf 16980599019) (lf 100067101294636))) (node (node (node (lf 11074084997) (lf 116561655005256) (lf 11074084997) (lf 11074084997)) (lf 1053937981860438178) (lf 68725718556701) (lf 3391797)) (node (lf 7748434236364146507923) (lf 16980074677) (lf 1044961022799544484) (lf 3408241)) (node (lf 102814874558611) (lf 99135164195684672269221896) (lf 909359) (lf 100065759117336)) (node (lf 29140078370853) (lf 51132995510293) (lf 17249050845) (lf 12080144436))) (node (node (node (lf 40133852209157) (lf 16912449615) (lf 40133852209157) (lf 40133852209157)) (lf 3288719401) (lf 6510338139) (lf 3522881)) (node (lf 86321931657363) (lf 532511) (lf 128108608659657) (lf 3441021)) (node (lf 6375612447) (lf 1794255) (lf 811091) (lf 98966515908636)) (node (lf 95119098552453) (lf 990909030104334484) (lf 3449251) (lf 12214460470))) (node (node (node (lf 24740957921293) (lf 16913465468) (lf 24740957921293) (lf 24740957921293)) (lf 3959873587) (lf 9445746397716005191888) (lf 3178833)) (node (lf 6641530511650192507012) (lf 1859779) (lf 16040943787) (lf 11275395112)) (node (lf 35736342700049) (lf 15906480325) (lf 16712130743) (lf 98967321215016)) (node (lf 30239724216359) (lf 53332287332377) (lf 3490065) (lf 125356808634426)))) (node (node (node (node (lf 1597603) (lf 14228676692) (lf 1597603) (lf 1597603)) (lf 128104447402149) (lf 53332555816989) (lf 3309863)) (node (lf 5436088337) (lf 1396146124410372118) (lf 13134550210374361710628) (lf 3473761)) (node (lf 84122774184073) (lf 12027628456416746422278) (lf 139104127639781) (lf 15301640199)) (node (lf 11208532131) (lf 941365585509941392) (lf 16846119099) (lf 13087637548))) (node (node (node (lf 13221798021) (lf 16644636744) (lf 13221798021) (lf 13221798021)) (lf 11068532859376786243596) (lf 121510733455517) (lf 3522869)) (node (lf 29139004465171) (lf 12148121757) (lf 9076870068535266394310) (lf 3506545)) (node (lf 51129505521685) (lf 114912455614661) (lf 7449976913) (lf 13087473688)) (node (lf 55528894308389) (lf 12544200348022960848916) (lf 909407) (lf 13893009460))) (node (node (node (lf 40134926082057) (lf 15436775508) (lf 40134926082057) (lf 40134926082057)) (lf 35737416605713) (lf 778271) (lf 3342661)) (node (lf 117108525670547) (lf 450607) (lf 128108608430249) (lf 3359103)) (node (lf 10805829783) (lf 1925339) (lf 2056439) (lf 10469531676)) (node (lf 125905424130181) (lf 1540282755513466902) (lf 3383707) (lf 125356540198966))) (node (node (lf 9887797121271134789636) (lf 12148170899) (lf 9445746397715736690848) (lf 3391829)) (node (lf 3691192343) (lf 55531042054213) (lf 7315742821) (lf 12080701492)) (node (lf 87045020344130017658339344) (lf 647239) (lf 140754200477928) (lf 11274838056)) (node (lf 127004935774371) (lf 136904298930389) (lf 3375385) (lf 548928))))) (node (node (node (node (node (lf 286725) (lf 14227767360) (lf 286725) (lf 286725)) (lf 6715398561535624495238) (lf 136904298930377) (lf 3522841)) (node (lf 1695903) (lf 12550824083) (lf 15504023779) (lf 3359063)) (node (lf 711652314142883974) (lf 97926090784102505085681668) (lf 68726792478765) (lf 524295)) (node (lf 123705863938201) (lf 1827023) (lf 1024123) (lf 116559507521576))) (node (node (node (lf 2483101701) (lf 1884355) (lf 2483101701) (lf 2483101701)) (lf 1044931881915941000) (lf 68725987057749) (lf 3522857)) (node (lf 3422724115) (lf 135252212498582) (lf 125909316706469) (lf 3391845)) (node (lf 972865490711117960) (lf 40136939708425) (lf 130307497500845) (lf 2031751)) (node (lf 8338730055520019054755) (lf 745555) (lf 208915598884956) (lf 125355869110316))) (node (node (node (lf 581639) (lf 15034081376) (lf 581639) (lf 581639)) (lf 7449468967) (lf 139103053717709) (lf 3277119)) (node (lf 29138736029701) (lf 138550948823212) (lf 9076870067985174806694) (lf 3252619)) (node (lf 10478164982626875768844) (lf 8560262138234951729288) (lf 1657385143260479536) (lf 123155503644696)) (node (lf 88255274378863047984037892) (lf 117112149942421) (lf 3187075) (lf 16644472884))) (node (node (node (lf 92919001325701) (lf 16644833376) (lf 92919001325701) (lf 92919001325701)) (lf 4362477585) (lf 12986944728738600517712) (lf 3424585)) (node (lf 99516071190661) (lf 565315) (lf 1049465172316979368) (lf 3506559)) (node (lf 53328528793625) (lf 6241755205) (lf 2056403) (lf 116558702215196)) (node (lf 8412526040113757855906) (lf 6510288981) (lf 3162383) (lf 12482797626)))) (node (node (node (node (lf 1204357) (lf 2031680) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 6376104027) (lf 3490077)) (node (lf 1140957193) (lf 1387137825643986964) (lf 15504007331) (lf 3539287)) (node (lf 18143619751945) (lf 125907571875973) (lf 8389501005) (lf 13422362631)) (node (lf 1008894837821505680) (lf 6510223437) (lf 1007723) (lf 16644374568))) (node (node (node (lf 4630618117) (lf 16913031292) (lf 4630618117) (lf 4630618117)) (lf 96218878664867) (lf 68725987057693) (lf 3457325)) (node (lf 14161191059) (lf 1126002723126591642) (lf 130307497435301) (lf 3539301)) (node (lf 10404224882845128286226) (lf 48933703852101) (lf 1135037413527748780) (lf 92369177608216)) (node (lf 55528088969251) (lf 1744981) (lf 17249050875) (lf 100067638165556))) (node (node (node (lf 1630343) (lf 1884367) (lf 1630343) (lf 1630343)) (lf 11745452199) (lf 9298154428528259072156) (lf 3440961)) (node (lf 46732801187861) (lf 532539) (lf 57731139051561) (lf 3375485)) (node (lf 14832345237) (lf 1695949) (lf 1007715) (lf 138548666662936)) (node (lf 125905692565667) (lf 990910679573217476) (lf 3293443) (lf 12214362166))) (node (node (node (lf 110512261243017) (lf 138553766936676) (lf 110512261243017) (lf 110512261243017)) (lf 3959857203) (lf 12986944727638820388896) (lf 3195211)) (node (lf 117108525670533) (lf 1614019) (lf 7315742763) (lf 10469212167)) (node (lf 35736342732817) (lf 14027432133) (lf 1728691) (lf 16644276252)) (node (lf 8412526040113757855876) (lf 6510288921) (lf 3293455) (lf 13893058618)))) (node (node (node (node (lf 1335431) (lf 1695811) (lf 1335431) (lf 1335431)) (lf 10920940888539839889416) (lf 1810525) (lf 3309861)) (node (lf 3288473609) (lf 12148056213) (lf 59930162274341) (lf 3375457)) (node (lf 10330573011789929414664) (lf 8412634141899923931268) (lf 68726792429613) (lf 14227767303)) (node (lf 2886000675) (lf 6510223377) (lf 16980599003) (lf 102266124582956))) (node (node (node (lf 13221568645) (lf 123158724870216) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 68725718491165) (lf 3424565)) (node (lf 1220629) (lf 12550774941) (lf 1062975421309026468) (lf 3441009)) (node (lf 120409073868947) (lf 99135754527523827993837576) (lf 131407344877774) (lf 102264782405656)) (node (lf 24741763391493) (lf 12544200349672429731908) (lf 1153060609606910172) (lf 13087703092))) (node (node (node (lf 22541666230281) (lf 16913129596) (lf 22541666230281) (lf 22541666230281)) (lf 4362477615) (lf 794719) (lf 3547567)) (node (lf 99516071190675) (lf 483383) (lf 128108608659625) (lf 3473789)) (node (lf 253979) (lf 1925327) (lf 811059) (lf 100066027552796)) (node (lf 125905692598437) (lf 990910679573102740) (lf 3482023) (lf 13893025846))) (node (node (lf 24740957888517) (lf 12282405043) (lf 8302034753247350751392) (lf 3244369)) (node (lf 1237015) (lf 1613893) (lf 16846250155) (lf 11543085063)) (node (lf 53328528744465) (lf 15906611405) (lf 16577781943) (lf 100066832859176)) (node (lf 10846892702916925472774) (lf 48933972287513) (lf 3178773) (lf 15436562490)))) (node (node (node (node (lf 873787397950718084) (lf 15033172035) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104447402121) (lf 68725718605909) (lf 3375401)) (node (lf 5436219409) (lf 100617260679318) (lf 13134568224772871192612) (lf 3490145)) (node (lf 119307280507029) (lf 927851487757353094) (lf 130307900350637) (lf 15301927012)) (node (lf 11476967587) (lf 1728595) (lf 1135045110511911098) (lf 11543371820))) (node (node (node (lf 1105927) (lf 138551887888456) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 123709890928845) (lf 3359031)) (node (lf 46732801122323) (lf 16980025517) (lf 9076870068535266394278) (lf 3539313)) (node (lf 51129505521677) (lf 119310502125705) (lf 7449976881) (lf 109961363914776)) (node (lf 55528088969221) (lf 12544200349672429617172) (lf 210014909087838) (lf 116560312827956))) (node (node (node (lf 79790579942186610048679940) (lf 16644735060) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4362477613) (lf 122610177917086) (lf 3211591)) (node (lf 117110136283283) (lf 450591) (lf 136904835899593) (lf 3383707)) (node (lf 10671579287) (lf 1053962173398220994) (lf 2023651) (lf 13087506460)) (node (lf 99517413499013) (lf 1540279456575832086) (lf 3178761) (lf 15436529718))) (node (node (lf 95118293049477) (lf 12550856883) (lf 9445746396616225063072) (lf 3424597)) (node (lf 84022336846697872777953286) (lf 46734143692805) (lf 8389501035) (lf 12214255623)) (node (lf 87046200935750735069642768) (lf 778319) (lf 140754200477912) (lf 13087604776)) (node (lf 100617059377319) (lf 123709622493337) (lf 3408153) (lf 1597504))))) (node (node (node (node (node (lf 286739) (lf 15033172032) (lf 286739) (lf 286739)) (lf 8486285992611741450374) (lf 136904298930329) (lf 3195163)) (node (lf 1695919) (lf 1482805) (lf 15772459235) (lf 3408215)) (node (lf 819742003734659206) (lf 97926681079912863791333380) (lf 8389501029) (lf 1105984)) (node (lf 123705863938193) (lf 1958095) (lf 8389615723) (lf 123156577386536))) (node (node (node (lf 4630585349) (lf 2031683) (lf 4630585349) (lf 4630585349)) (lf 1400875) (lf 53332555767837) (lf 3195179)) (node (lf 1812127763) (lf 1107986125593821334) (lf 130307766132933) (lf 3424613)) (node (lf 32437539397651) (lf 48933703852103) (lf 139104127393965) (lf 16912449543)) (node (lf 1351717) (lf 14698586323) (lf 1711436586065690716) (lf 15436447788))) (node (node (node (lf 1122439) (lf 15301640271) (lf 1122439) (lf 1122439)) (lf 909359) (lf 121510330736797) (lf 3350935)) (node (lf 46730922074117) (lf 138550948757660) (lf 1908841) (lf 3449251)) (node (lf 10537361557) (lf 8560262142083443769480) (lf 1657385143260282928) (lf 125354526933016)) (node (lf 99517145063587) (lf 121510599237829) (lf 3195139) (lf 138550545711156))) (node (node (node (lf 110511187370117) (lf 138553498501216) (lf 110511187370117) (lf 110511187370117)) (lf 97318457409680) (lf 12986944728738600517664) (lf 3490121)) (node (lf 117108257235077) (lf 581699) (lf 1925227) (lf 3539327)) (node (lf 53330676293663) (lf 7315497029) (lf 2056371) (lf 123155772080156)) (node (lf 8412490009117514285188) (lf 5973385289) (lf 3211535) (lf 13087752250)))) (node (node (node (node (lf 1335429) (lf 16912449600) (lf 1335429) (lf 1335429)) (lf 10920688686960707141640) (lf 6241869907) (lf 3522845)) (node (lf 2214731789) (lf 1387137825643986964) (lf 15772442787) (lf 3359067)) (node (lf 48930482233353) (lf 125908377247941) (lf 8389500973) (lf 13422878792)) (node (lf 1008894837821472912) (lf 6510223433) (lf 1007707) (lf 138549740404776))) (node (node (node (lf 4630683653) (lf 13422420040) (lf 4630683653) (lf 4630683653)) (lf 129204227498147) (lf 68725718556749) (lf 3522861)) (node (lf 10403111059) (lf 12550840493) (lf 1062977070778040516) (lf 3285391)) (node (lf 10404369013426501148690) (lf 44535120437257) (lf 1957999) (lf 94568200896536)) (node (lf 29140078338083) (lf 46734814781461) (lf 141304224653533) (lf 102266661453876))) (node (node (node (lf 1122313) (lf 2031695) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 1826911) (lf 3473729)) (node (lf 46732801122309) (lf 532535) (lf 7047028777) (lf 3391869)) (node (lf 8117288054694580748428) (lf 1794253) (lf 1007699) (lf 92369446043676)) (node (lf 125906229436579) (lf 990910679573217428) (lf 3326211) (lf 13087719478))) (node (node (node (lf 6198790635083801870468) (lf 2031846) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3557187619) (lf 141302345474209) (lf 3244363)) (node (lf 117110136348821) (lf 1630403) (lf 16040960235) (lf 10470088732)) (node (lf 53328528777233) (lf 15906513101) (lf 1126035161941164210) (lf 138548935098396)) (node (lf 1368103) (lf 5973286937) (lf 3326223) (lf 116560715481146)))) (node (node (node (node (lf 1335443) (lf 1695939) (lf 1335443) (lf 1335443)) (lf 10920940892388331929608) (lf 53332555817045) (lf 3211559)) (node (lf 5435957257) (lf 99517749035156) (lf 13134568226422340206660) (lf 3408225)) (node (lf 10330573015638421454856) (lf 8412670172895966150788) (lf 59930162339885) (lf 14228185172)) (node (lf 6644097059) (lf 101553310987325458780586000) (lf 16980598971) (lf 11543248940))) (node (node (node (lf 11074183301) (lf 125357748158536) (lf 11074183301) (lf 11074183301)) (lf 11068262641749675245580) (lf 123709890978005) (lf 3473717)) (node (lf 29138736029715) (lf 16980074669) (lf 1062977070777794724) (lf 3457393)) (node (lf 981871590655615122) (lf 99135754527527676485877768) (lf 131407344681134) (lf 10201071640)) (node (lf 55528357437477) (lf 12544200349672429731860) (lf 1007727) (lf 109963242962996))) (node (node (node (lf 40133852274697) (lf 123159530176596) (lf 40133852274697) (lf 40133852274697)) (lf 35737416605737) (lf 6510338079) (lf 3178821)) (node (lf 117108257235091) (lf 483375) (lf 136904835915977) (lf 3506557)) (node (lf 253975) (lf 1794243) (lf 679987) (lf 102265050841116)) (node (lf 99517145063557) (lf 5570617367) (lf 3514795) (lf 116560447045686))) (node (node (lf 42334217805837) (lf 12550840499) (lf 9445746397716005191840) (lf 3342673)) (node (lf 1677910035) (lf 46734412161093) (lf 9224444023324234498218) (lf 11543830572)) (node (lf 53330676293657) (lf 1695823) (lf 141303956185305) (lf 102265856147496)) (node (lf 10846928735012479320070) (lf 53332287234073) (lf 3227927) (lf 16644522042)))) (node (node (node (node (lf 1089541) (lf 15301640259) (lf 1089541) (lf 1089541)) (lf 1044931881915957412) (lf 51133398294557) (lf 3408169)) (node (lf 82209907429036952849055752) (lf 135252212596902) (lf 13134568226422339960868) (lf 3514795)) (node (lf 972865490711134356) (lf 1035941177349128326) (lf 139104127639725) (lf 1884167)) (node (lf 15235063971) (lf 696403) (lf 2072701) (lf 13892943916))) (node (node (node (lf 73735) (lf 14227767375) (lf 73735) (lf 73735)) (lf 401455) (lf 139103322218709) (lf 3522871)) (node (lf 15944596496389) (lf 16980025501) (lf 8781695141208057757862) (lf 3359091)) (node (lf 51129237020685) (lf 8560262142083443769540) (lf 7449747505) (lf 10201194520)) (node (lf 29140078338053) (lf 121510599237843) (lf 141304224751841) (lf 123157382692916))) (node (node (node (lf 79791760533807327459983364) (lf 138552693194836) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 35737416572945) (lf 1843297) (lf 3227975)) (node (lf 86321931657349) (lf 11732417493144888000542) (lf 136904835899561) (lf 3408255)) (node (lf 1318945) (lf 1679437) (lf 2023635) (lf 109961632350236)) (node (lf 125906229502117) (lf 1540282755513368598) (lf 3227913) (lf 16644489270))) (node (node (lf 9961593105864873607174) (lf 12282388643) (lf 1859683) (lf 3473749)) (node (lf 100615582834835) (lf 55530236715013) (lf 7315742765) (lf 12214919222)) (node (lf 123705863954589) (lf 909391) (lf 136905708339416) (lf 109962437656616)) (node (lf 127005875314855) (lf 136903762026697) (lf 3424537) (lf 13422362688))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322024707295297670) (lf 136903761928345) (lf 3244315)) (node (lf 927837191354318982) (lf 169328347856932) (lf 15369789603) (lf 3424599)) (node (lf 1253401) (lf 125908377215173) (lf 7315693645) (lf 1597447)) (node (lf 123705863905425) (lf 1712209) (lf 8389615707) (lf 125355600674856))) (node (node (node (lf 1409392645) (lf 2031811) (lf 1409392645) (lf 1409392645)) (lf 32438613270563) (lf 68725987057741) (lf 3244331)) (node (lf 3422740499) (lf 1531963) (lf 130307766132901) (lf 3457381)) (node (lf 50029725442067) (lf 44535120453641) (lf 1135037413930598572) (lf 16912539772)) (node (lf 24741763391523) (lf 14295916691) (lf 208915598770268) (lf 16644407340))) (node (node (node (lf 1237127) (lf 15302516836) (lf 1237127) (lf 1237127)) (lf 11879702695) (lf 139103053717661) (lf 3375425)) (node (lf 46732801155093) (lf 138550546104476) (lf 7047258185) (lf 3187075)) (node (lf 10805813397) (lf 8560262142083443753096) (lf 1657385142991847472) (lf 15436283928)) (node (lf 125905424130211) (lf 119311307415701) (lf 3227907) (lf 102266795671606))) (node (node (node (lf 110512261111941) (lf 15436906596) (lf 110512261111941) (lf 110512261111941)) (lf 1466419) (lf 12986944728738600452128) (lf 3539273)) (node (lf 117110136316053) (lf 680003) (lf 7449976939) (lf 10200743943)) (node (lf 35736342732825) (lf 5167947789) (lf 1859795) (lf 125354795368476)) (node (lf 8412526037914533249156) (lf 5973385241) (lf 3244303) (lf 109963645616186)))) (node (node (node (node (lf 1597573) (lf 13422362691) (lf 1597573) (lf 1597573)) (lf 10920940892388331929636) (lf 6241869851) (lf 3178785)) (node (lf 5435957261) (lf 169328347742228) (lf 1876069) (lf 3539291)) (node (lf 10330320810210796666888) (lf 125908377182341) (lf 7315497005) (lf 1695751)) (node (lf 1335331) (lf 53331750363153) (lf 1007675) (lf 98967589650476))) (node (node (node (lf 10000343173) (lf 13893173320) (lf 10000343173) (lf 10000343173)) (lf 129205167038635) (lf 51132995575837) (lf 3375413)) (node (lf 14161240211) (lf 12550840477) (lf 1062977070778040484) (lf 3375473)) (node (lf 102815008792731) (lf 48933703852041) (lf 909419) (lf 98966247473176)) (node (lf 55528894275619) (lf 51133264076821) (lf 17249050861) (lf 12080119860))) (node (node (node (lf 22541666164741) (lf 2031823) (lf 22541666164741) (lf 22541666164741)) (lf 1450033) (lf 6510338139) (lf 3506497)) (node (lf 83418980732527781374738436) (lf 532527) (lf 136904835916005) (lf 3416479)) (node (lf 270367) (lf 1925325) (lf 1007667) (lf 94568469331996)) (node (lf 99517413531813) (lf 972894631594852500) (lf 3350935) (lf 109963377180726))) (node (node (node (lf 7379454313395251101828) (lf 16913318012) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3557187603) (lf 141302345375905) (lf 3342667)) (node (lf 117110136283269) (lf 1728707) (lf 16846282987) (lf 11274616839)) (node (lf 53330676293661) (lf 14832738501) (lf 16712130791) (lf 94569274638376)) (node (lf 30239321546787) (lf 53332287332425) (lf 3457297) (lf 123157785346106)))) (node (node (node (node (lf 1597587) (lf 14227767363) (lf 1597587) (lf 1597587)) (lf 10920940892388331913224) (lf 68725987057755) (lf 3227943)) (node (lf 3288604689) (lf 1499191) (lf 13134568226422340206628) (lf 3440993)) (node (lf 10330573015638421438472) (lf 1630279) (lf 68726792233005) (lf 15033171975)) (node (lf 87650737709102135901454371) (lf 123709085556937) (lf 16846250171) (lf 11543273516))) (node (node (node (lf 13221666949) (lf 15436677192) (lf 13221666949) (lf 13221666949)) (lf 11068532859376786292772) (lf 139103053766869) (lf 3506485)) (node (lf 46730922074131) (lf 16980074653) (lf 128108608643239) (lf 3482023)) (node (lf 1286173) (lf 99135754527527676485861384) (lf 7449976937) (lf 10201096216)) (node (lf 29139809902597) (lf 12544182333624451366932) (lf 1007711) (lf 12080242740))) (node (node (node (lf 40134926016521) (lf 125358553464916) (lf 40134926016521) (lf 40134926016521)) (lf 3288703017) (lf 778331) (lf 3227973)) (node (lf 99516339626131) (lf 483359) (lf 136904835915945) (lf 3539325)) (node (lf 778271) (lf 1925315) (lf 1666398938913718322) (lf 10469507100)) (node (lf 125906229469349) (lf 1540282755513466950) (lf 3547567) (lf 123157516910646))) (node (node (lf 9887797112474236461060) (lf 12148170915) (lf 9445746397716005126304) (lf 3375445)) (node (lf 2080579607) (lf 55530505183301) (lf 1941613) (lf 12080021511)) (node (lf 53330676293649) (lf 663631) (lf 1153058410315186392) (lf 11274813480)) (node (lf 100616656707747) (lf 123709622493385) (lf 3326231) (lf 138550948364346)))) (node (node (node (node (lf 872488965) (lf 15302418532) (lf 872488965) (lf 872488965)) (lf 1044928033423917192) (lf 68725718605853) (lf 3424553)) (node (lf 14026940553) (lf 135252212596886) (lf 130307766132963) (lf 3539297)) (node (lf 972861642219094152) (lf 1646665) (lf 139104127590605) (lf 1884295)) (node (lf 11476983971) (lf 6107603027) (lf 1711436586065690716) (lf 116559775957036))) (node (node (node (lf 188423) (lf 14228774996) (lf 188423) (lf 188423)) (lf 7449485359) (lf 123709890928797) (lf 3359035)) (node (lf 29139004497941) (lf 16979959965) (lf 9076843046387410583718) (lf 3391859)) (node (lf 10477894764999764770828) (lf 7969930299079227113608) (lf 7315529777) (lf 13892780056)) (node (lf 55528894341157) (lf 119311307530437) (lf 17249042656) (lf 125356405981236))) (node (node (node (lf 79791760605864921497911300) (lf 125359358771296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4362477609) (lf 53332690051153) (lf 3342663)) (node (lf 99516339658901) (lf 4362477601) (lf 128108474212521) (lf 3441023)) (node (lf 35736342749213) (lf 5436448837) (lf 2023603) (lf 10469629980)) (node (lf 125905692565637) (lf 1540282755110715414) (lf 3178765) (lf 138550679928886))) (node (node (lf 1302673) (lf 12282388627) (lf 7181475939) (lf 3490133)) (node (lf 100615985504407) (lf 55531042086981) (lf 68726792478821) (lf 12482723847)) (node (lf 123705863954585) (lf 1712335) (lf 140754200363224) (lf 11274936360)) (node (lf 127005875298467) (lf 119311307448473) (lf 3473689) (lf 647232))))))
set_option maxRecDepth 524288 in
private def p2376024 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9b40db85c893a3150c12885bb0a86055c13085e98bd20b722e2c5c5000d273e2a085490a5e098446849cd9102127231fc6db0c7d272e2a984968d7b1b6c35e49c9845a068a2e3c0070b8e181a4c4c989051126164c285a2938f1cac0dc874488b3116422b88d0875b0eb41d9460f8c1e01f24e2c46306420f5a4e1c52d098505e603e81790c1f178c363860e9383074c25a4937819624da23cc38306fe11e24dfc5830b45112e1a58351089519a633486548bd317a403e49bd83721e8a4ddc2f3070e0c5c1a049b988a61fba18ac2eb062926de1458621041d0eb62a883ad0931246e14f829d01fe246a319c5830c6526d60df81b10f0d26ce1ce83da93630e342a445f3890612e2033c0670be524de14486338c6624dc2d145c18d8e170400346578d86195a2eec6c30bb919fe33f869d0daa160c2cf49af851219be45483b4869319bc1a449ad87e2031c4d149ab8b7e15ea4d4c1b90992085a4d3c115134b253417049a3822e26863188288933f10fc1fb83d2933b264c49685a293370a542b583ce9333153c2a985a5132f1a9c24b4995880e138403583429327108c1da4991880615fa4c7c54d076926361348286924b06e4492498b851626262aa83b491e7190c310c8f30c41261e2d28985925a0ed24c1c1ed042926062d0897f917a15224bac4dd0961240624a86a792021a9a4acc3f512e923de1fa89588c0323dc30046038a0a16822fec6c50bf9175e2eb86028bcb179403e497d8c62045a4bdc4d50aed174e2e986208ce301f433886c70bc525e60b480c1084a11ac1da853f0aa2125a4bbc88b042d187e362861e9117222c30f4975871a11aa4b9c8f9076d19b63368348917f22fc4b049718c421adc2ff496f8d4618724b6c4070af91186230811092d70be4263849c92d307b4107496787e205d40884965893215441db496187de25824b1c2f911c9258617c83ba92b305a44ac495f84be24424aec4db0aed256e1f9895980b2045a4abc4050af5255626984ae92a7031c1db41f783ee0a724a8c30d096506ce0d98216929f1a74300430b861612c24a6c88b0bf9228e135889e83b325140ec88a2929709cc15048a3843e12bc258837100660c420bfc17f11450cd6266838d06692526262849d037e06e43d284d70edd1ab624b854b0b4104d62b682ab074a056c09a468382ea23142d04643818e0a3a0f5c6db0d05078e0f1800d03d5170e04c820f042e090403e85e30b86183c338817b00b20e522f4c5e90d5a190a2f9c1d9043d033e00380cf0b821b1c2f9494789060c1c26884b0928b076418784b09287226449c4941874a0f2a277c4ef0ad924fe0fe84be927b03941e746698b8619a41a4493b863a136418d49398b06168249bc6c50da124d61ce83d89267031c1f982890aaa0eda441c54b0a9e1264441828692631f0c0dc8868925f09341248220925b1b4433dc6c50cf524160ac89049257153c2d14929860e12b2493c39f08360ee2098c131016119ae24384ae8c1719ac1a445d58baa182a2fbc3fd0af9173e2fb83490b9e19ba470c4e111c12496134828c89d708d411c84eb0451248e2b383cc872f0e5c23d4921884611aa48fc4bb101124762708916923707ec043491991520eda48bc5710af9245647182e09227120c25646098d9e1822488c2e111c60a3a487c37106de16ca486c1fd043d237620288dc9217160c28985a0921310c42c485a2920f15bc18e490588de062a481c50d11df08e447785a092031adc36948ff860e12c247ec1f704fa0a8247dc2eb05da0d0a47cc6a70d6e19f2151c55f054523de34e86d491eb071c25848f38ba618d2478c37f07020d12306c5d70c1923be369862b8d6e18aa476c549093a1ac4351c6cf0d4523ae1d283cc91d30d141a1836b0629239e2b7878891b3159c24388d9079d23961ce83b68c0b1b2430246298d9e18a245fc46b0cf322fc33c48e3830a1922312c6c90c492386203857e9033206400d48df880623762de857e91b7101c1ff885a91b3035400d40b1874e02c2352c6c50d491f963f287010035235e2b8857a91ab15bc267857691a716ec36c869291a301f41a485e50d9219aa1acc3590891233e2af8294919b159c1df84b0919710fc1e648c987f210f41e648c78ade133c2bc48c591220b8234dc69d0d3512a62ba84a9079d230e200857c91831194366c6cd117f1b3c34a48bd911e1ac245dc6d90d5d18f62eb863c8db31b6c36c48b984e60a7a45bc5950ad917662ec868307b122d622984649167059c17048b184e622be0fe829c915b1b7c343c6c50d0d22ae1d2856c8c73175c31c46318c621b3c2fd48a9912e18da453c0d5074e0f32452c4310b45228e0c380868d7b1af42ab45db834a12ba02fc07d00be178c36385da8bdb01f42e785ec914310ac232489f83620a1a44ec1bf050d226e0dc82869133174436848978baa19fa44ac26b0511224e1ce83b491231924447c6cf0d992236200857a8c771b6c31d488b8d8a192a444c00700fa171436485e4910f17842e4c0070b8f17242e34885892e220e31a88818d6e1a9a43fc269051119462eb865090fb1b3c33c487b800e0d242e386c30cd921e621e85b28ba3174431948778b1216820c2c6cf0c6105f60c2817d010d21d63f387f10fda0be41d9435786ae006a214c38b085211aa227c419089e1192439c3070795) (ReplayFast.packedGroup 6 0x225c44089650ffa100c4ed8804929314842d985610ab21f84256857704d60bcc1f0894913cd28f61f989649443190c318895a93b70e7450a49bd801e276a4d2c1b1137925261ce85db8c6e225c4a945c3818e097c2ed84c5134a28840ba816705961bfc3f8875503720afc3c986430a1218d42e9862b110217c411c89490a920d9c2e149a5898a097c06384db05961f9c02c8a3d057e1d540b389a512b5176e12f89ad018e176c510817502ce0b2c3e387ef0fe21d542b881b9057e15dc3c984030c8614243f38635110225aa510ca210fe206e448845db84be26b406385db02ea059c16587c70fde1d542b8857708061f9c02c84cd057e28f63c981b10c86188410b4a3992a600ac1b38076946706c44f745db944228cc29085b3122215842ed4a21922a22524d6ca210f921f844d682570f2a09ac1ce8a38935b09ac06389ad1376201c0dc828b0c6a174c51dc9a900b228de48387fc9377133c40449ad84d615c44e283f1073a114c51b8a390f2a228c4d6862f0c6e013402c81eb112e1a6c3fe83d712a626ec2344a39938a0afc3ab89e71152285251bc9c508a60e74135858f07e205a43ab82bf0f2a228c31781eb0db21af440483d70b7611f451ac3170a5a12e2510c5bd018e097c16587ef02ea28cc1ce8175057e2882519c793145706c44884a19859e0b442e54973943227dc51589730f5d28b626a87c092e728ac3e48a03057a1d5c06082bb0f2a15c42bd83e10af20e7451684030ffa28c44588807036a0be44b9896a9463231c4044a2f8c46175c5134a2d920e1022515ca0304be0b2c3e387ad0ae215ec2bc83e1098a28ac324864b10fa17f430f8a2700b21f9c20187ef073a0af450a87549457097c15e82e102ce1d524f5c7b913d528a60da8496944f09cc10b8215034a07b414a82a1016603cc0894a2582ea059c3b24a238fa6006400780170d8128662de8a0314321f843d687ef04be05d41f889b9057a0b843aa864f084a1a6c2324a2185c21d54324887d1429287e1ce83f112ce0f6450ec1eb0bf128664fb8a0305961f2450c87ae94371a6c35c4a19938a0fc41ce8453117203cc1ec868510fa285450bc2bd0ead28561f880c1084a0ed2509c967142303cc14f4a0f8906133c2574a0d897212fc126853494170bcc24c4a098176033443d48ad8b7622b41eb48ed84ae14241c688ec940f14b42a14a05918e1d1a501c73305961cd2500c52f0c1527fe26a857c93fb172c329831888c303e41ce83f10c5e18dc0f5894f112e11824fdc6630d65118649d84610769259626582f912c927e6060876c93ef0b3441549f589aa12ea4eac00f13a927ce228845511a127c60298173022d27be02c84cd042d27b61d083b493d7006400b800f0d6d27a600c8017001e1afa4f3c0c705112796284896a93c70e2c46849e18ade25ea4efc2bd0f59277615d87ac93b7006400b869c866b01641fa833493b3059c40a49d790561f224eac019002e1b0a4e2c5bd1009241e26a8808920b15bc40448b18a12201a415c2d30fc1209e12b85489047152440fc61f0d65206616587c6902b0b8432585fd01f20442408c4cf09061fee25884af06e20c423e6c2e10f67253408b4799836a085a3bdc77f0ef222223adc56307991ce640d88410e2e222238ac25309f62342388c4850ad91c26136826f0b911c1e24086bc81630a0c05846fd8a0a1e1a37cc563079d1bd63a681b90ecd12f625e855b09811bb62b582810dd30bac1e845c3829e170a36dc5731161006e393801a8d8b1ba436246c38e461b0a360c6fd0d811afe38286be8d6f1be435b46cf8e2a206235ac71f0d691a76376869c8d231c6c348468f8de21a3a346c6f50d19199638686648d930e04482435b8e220d6a322c03b0c890bb602582ec8d8f0e04483431d87020c7218dc38106351976388865c86330de4172831886b71c241ad401980320d6a007c00f06b5005e00b835a803720ac00d46c58e72006a361c82700351b063e6801a8d7f1fec00d46b78f66006a35ac82300351a763ad801a8d23207c00d468f8ef6006a346c79900351996408801a8cbb205400d46458e0e006a1aac35500350bb6176801a85df0bbc00d42eb85d6006a178c2f10035173632285cc80fb1a4403e40078d22001a30bc6c30c2d17d636185f48ca71b0c32e460b8d92182a2e2c6c90b89178e36385e28c47194c311462d8ca618b22abc6c50aad198e36286628bdf1b3c2f745e78d3a179a308c69d0cc9027635b809c8be31adc35a44118db610420cbc6db032d155e36085568bdf1afc2ab44118d1a10422f5c68f0821065e3088196813b17bc04e45e78be2027203ec5eb00f9178e2f1807c8b97179c03e40078b96001a2e6c5cd000d170e1bb85c292f30fc44bc48fb87d227120ecc00f03b1236617888d891d323ec474405f807a017a49dc3e713a92416176893a8143028448241f5808207d207dc03f01f507ce02081f2860b0b8c182430385c60c0a02ec03d00b9016e01e805a8633010c18c439586ee0e5245cc5711171241e176890686230bac188406f808a01ba036c04500d90e661bf83988207011c0814105808e0412102c0490409080e0248202840f012410343a985de0ea2189c2eb062514ce1c285328a6b0e1429a445b8706116a18ec2ed06390c6e176831a93ab0e7407c83d8926f10c449b49d384de)) (q (ReplayFast.packedGroup 6 0x286c588c2bf0ea92c3e3f085db0fde28ec574c17504be0e345748548946f1944170496b946e1f9c3f0825f0bb61fbc1c685490d761ac431186a3158a15c40da896b0fda2bd4446873295f72bec3f84b0d8bb626e2585c4d70fe5277624b8a29037227743c948bf87ea0e340608169084a22fa584c7ed160b1004399495b884a0e741da83d710fa1a122edcb050b7a2c243f6839d0fc21fcc2b784d5099e15ec3f387f107c2101417c87330bb6256c3aa4b098b7a0fe4577857a92d3174c4b445c3818e170a2edc2bd057e1eb43c981bf0bb5256e1ce895b01820eda583c39d07561f9c1f2887492b71a042eb87f30ade135426b857b0fce1dd4202895b0e652c162de8aef0af1176e2ed86428fcb036c07787e496070fe42bd4b0187ea2c0250dc425071a0fbc0b78a1a95c7192c02c8ae2960305d412f8059071a133408b85ff0bfa17c434b85470b7211a257fc3d9143a044257ec16902212bee46387f295f30b343e34a1b88d6286c2a44af78ae216c42bd4af584be27ba574cae905c12bce0e581df06ad222e445821495db0a544cd827904ee2bb2578c483097d25de4bb82e095df15bc3f94aed861e0baa575c4e10af92ba62f8864c95cf22442d04ae585721e523d9c0c312220b8401187b295c717f408b4ae183820a2a56fc18510fa24ca56ec95b0bfa192c45945c38372170c2a9855112320a2a2e1c1b90b852b6e212816907e222d421280c10d2a21f45504ad987960f3456bc037062502f602780bd022d2a8e2808aa295ab09f413f82ea95a703dc07a888895a30c1c2588acf8ace0f3a462c8c50b4d2b3617287329597141456242e585ca1fb2564c939117b22f42a14ac78a0a06e43218635030a17442f886490da22a4a172c2e5158b1fc4561c4cf0fe50b962c184c505ca28ea55dcabb0a262b0644086d30b412afe2d088bd0a812af628281b90b4222641434a3583d61b641eb8a350b752aa606084311552242255dc51314512ae62b784bf09722ade1268202956b0be42658ab3892a15441d9495b8182059c4ad4aa7873e106c55385a29323136c4c84ab18a1a095c4c048d389b6100c48b40e991a6118a06bc76901d2035a472c3e711c92abe1f884231552167a556c273052922ce12f88b295430f9c4494a7787e20e4c0b98920945b0fcc1c6816912410cce51687b485cb0fcc02c850505f2168436886d30cc619ec35285f106660cdc535849d15421254542804305ca0e240dd855107660edc20d8a769557097c3414aa98da219ec1dd4aa78da219ec1d940d78ed2035c35a4a9384be2a4c2a14aa595162a62551c47f1451090e121823f041d2a8623f8494953f07b414e4a9d8cda12042e44a9b8dd61d644684a99859e0b444684a978c4a179254ac573091607fc25d4a93951616842d382e10b0a161c2168161048a2342548c44d08e52a3e0ff84c2951b0e7c1d94a8b84ba2a260b882e0950f10b4285859e85cf0b9c17183b2950b0ddc1be854094d712045354a838906134425741b3809e06ca540c1710b9529fe24384b294fb013c0dd821694f7085c0c8821494f307d410a4a3994720852526ca03149a141c3054a77816e21ea53ac50709f2124c1a485cd074202dc1db46718ce20e52539c8530032003c00b801a94e316442c9894894df095c12f879494db1c243364a6b8356125a534c26d04de06dc533c5c9143105b60b6846a9403152450083930bc9299610780230429298e20a846494c300fc01e811494bf0ddc1be854694bb0d841af83ba94b70aec15e874e85e30bbc178856c94b30ddc1bd846894af0e2c210846294ab0ed41b183b694a70b9c17183b694a30e7c20a84510821293e2f185e50caa17141d083b5076e0d8c182450f86fa0dec2dd44fd84ae280427e850f0c1528062a4854307162802526ca03093a0bfc3054a4b872e1dd41658776948b163c35e4397872e2912524ca1b0a8d27fe20189fe948f100c4f04a458fee0b2c4064a4388a616ea520c4cd136128f630b81f4872f0e5c4b94a0389f211fc24b49f7873e10541da49e98a5e13e42a149b7848607d24b9c973101526b624b820f08fa07b425d497385961fd248fc57310d90e5e1cb891f0fd919a63348302923f0b2c401439793ee0e5c4b945c389321aac3548639112e0a2c2aa8952872f280c2e18397123e095c3ca491f9406031c4d685c3072e26dc4d2828f0c6a174c4f4891e94771f9c51bc4d50fe527a651d8806936f26b41cb891f099e26dc12b87a4936f247c26789b703621e924dbc91f099e136c06389b70fce27bc30e8185051d26de13589e70c6a174c4f78836923f031c51b81b113d2190c31a88810be21f84135825703621f244038571099214242a18497136e14b423e81ed123d28e60f680f3054927a64f4897992f216ca4f4ca3704ae06c427b86430c6a174c315823913de27a451b81b10c8618dc44b894f091e031c14287c9058215c409b857707c2100c402839d13e2254c51c802b06ce0c1432b85e0946f26ec3c849e98f9e26ee2b8857892f315642bc4949900227a21cbc9ad018e252426289bb057e20043f088070eae09ac0dc89e70c6e18d444b869b0ba6220451d8979100a28dc27b85b30b22164c51e87fd08060e5c4f44a3792d628da51fc4c3109525260638949057e1f243f088070eae15c413581b90aee279c1f086370c6a) (q (ReplayFast.packedGroup 6 0x1fbc4e784070aea10043f387ed08460e744dc8583071a118c349869510fa1fcc58384831469278e1ce87ef084626e42c185a30d961b4436a81eb0cf61a6c47d83b2939f15c42be84c513be016c3fb87f309aa133c26b87e70fe21dd428289e3139d28562cf86cd08c5273e3f7838d00b61fdc37f87e30fd2168455f89810da61b5411f85f10d3626e41278463029e109c20b89ce93c7016c2c187f693bf22b43f789c10fce277c1f287ec93bf1f8445687ef0ae20f842be89c10fce016c3fb870106362b2c562805b0fee24e436886a5098a160c2b887f309ae1dd412f8ac9130214b4195849d092a0e2c23e8a8e938315c44ff87f2915b016c3f2c45d0b7d1f1e170854902e20e52329c6d70bc7194431c8a8b0bc606dc0d485df8ca6177c1444653816a299a2f1c28f050e030c2efc7091431176e324888f00b61fdc49c84f70a0a1fc42c5ca0f0fe513e626d84030af9114621589be871706940dc87ad0fca2ab21b2c27d0ae607fc15243118ade15da127c38d08d1090e5078311095904862f180a78bbe01da02dc7e106ca016c168812080b7176c4dc85db0fde0e2c0538b1f0fc2016c52b84690fda05d4582405b80b6090c05385750fc22bbc38084510fda0ff43f3831b098e13343f887f30eea120c12784be88a31a5443e80a7163e176c3f7839d05ea29543f384070e66285406389df0ea90d9612180a70aea2c7c2ed87e115de1fbc22883650b1613e4349458b88d2118c0ba8415161113e61d184510b1a07ac1ec80f3059a1fcc3e38a350ad20a7a1b2c451071a28dc3f38693080e0ff439987ed02ea298a090c0a7163e176c3f087ef024226e41b2442184c60b821b2c7e707fa1fb41ce84070e6605d437f87e30fd21084336865306320d940f58693059e278c23444218b1614bc52188ad0dc60c6434d8653059e11a41c985ca8243016c12180a70aea1f8457784c7099a1dd43f9831f0fe2120c380824f063612fa02dc243014e15d458f85db0fc21fbc37f87e30fd22c34090816502ea05bc0bb8733080e10043f387ed071a0e7417a82cf0b9617942ee860500b613e430542f588420bd452b86798cf20eca27cc58d082a118c34981eb14a224d4052812a80b70e741c6858b0a5e290c36e86e30dc221f430885f10a8e270412f8337076e008402d41218dfe1f8c3f48121071a0e4c1c587e707fa1fb41ce8a370d260b3c232841505a213e446883190b1614bc4564a37871a1f9c1c986ff0fd207ac1b284f9063127762c58b2689f3194c50c412188d21a4c34f81eb0ca2048429687f309f2093c3ba85ef84be0b8227cc701097a0c5c18d836587fa1fb41ce83d6849f07f457c412188d21a7c16786990be21a5c33185d70d261b640908547059a0b44127825f0f8e1dd44ee804d06ca1f9c20383fd0e661fb408a811701e6031c45c87ac86cb151c12f87750a821bfc3f187e9066e0bcc1b285ef0fe213e4468858d1485277611081fd0fe527062a3825f0eea0bcc17c87f10bdf151c2a0825b09ee27043c940a795de15f40538a3a82430e4c52440a78bb61f84577857d098a2c7c3f7838d0fe6133c26b87f10eea097c22980a702ee015c234869f0d2e1a6431186630be2085c19b84930a91029e2ed87ef0fc22c7c577857d098a1fcc26787f109ae1dd4229825f071a029c34a86b108d215240b785090eaa0afc3c940a78fc2176c3f78b1f15de15f426287f3099e1fc426b877508a6097c1c680a70a9214243c981210b6b11a4283ca370d3d04862ed87e10fde05bc58840a78fc21bfc3f48a190c2e17d42ed87ef163e2bbc2be84c50fe6133c3f884d70eea2c8c2298b130a5e16d412f838d059e0b4435786bb0d7207ac311869b08d2118c0ae81750e66029c2a8848107b207d40798215009a0482053c6a30dfe1f8c3f489dd0a0e234420685ef07b2029c07d4b1384be0e3416782d10dfe1f8c3f48b131652292435886a31486152c2c5858d11a2141c5924a4982ee098c524846896531b8c370869b0be211a416f8546964f16344684b2585ee1252591c2cd0fc12c7e2ed8aef07c22c7c2be4b21891215b258fc7ef07d228ea58ec3091279278e1c989e29443031c5104a09882a1084504431180720c42121c24316371dd458cc7f3162f15bc26b8578962b0ca42a34b13871a13342a34b0f82de032c17088e30511090e3f0824315f125ee2848542913709a444d496b8ade0ff44bd42438ae2090c262857889fb21f41da42438ae225ac399888d0fda15ec2ed87ef080e1f9c1c683e1052e1f8412f8b0f0bb61fbc3f0825f0a8e1bfc3f482430d261a7c0f586510c720b840b2816f02ee09143aa85cb08a60afc15e85f5126a1e4c3d680fb04de227a121c5db0fde1f8412f854709fa090c4dc84688487192c30f8649030a1f842ed87ef0dfe1f8c3f4816502de05dc3aa82bf057a1e4c3d681b1113e0a3c121826f04da033444444fd8bb61fbc3f0825f0a8e1bfc3f187e905c205940b78177048a1d542f282bf08a61e4c231841509f92c3e2b887e10bb61fbc35d86510c72188c170816f0eaa0afc15e87930f5a06c444f820f1437099c54f496b8fc2176c3f7817512d615c412f82e10c92061450d87f1158615e250dc5090f260aec15f87ad0eaa06e405f828e92d715c42bc85710fc2097c2ed87ef12d61e4c58787330af6223420387ed0fce) (ReplayFast.packedGroup 6 0x40a443c2b70e51089e15b805a80ef01dc113888689fb05bc21284fc8a7314e45214b11873a2c2a586c50515910996132822296170304218898496130ac4583c2cb00b52c16401825b0f3d2bee404825b0f492bbe403825b0f45272e1e683cb01b60baa4b9c9c510c924be0f5893489fb13f4232453f962e1d1a29ec58308a614fc521853d0a76285229fc6dd0dc6223c34d859f0a7e118a18ac34b06fe0e0418a833c82b70ac44b9410382b6040a3f9c6a513960a3218ac03306290cee2188aa0843f09f417641e787e6132c3f9400b801600540f341d183fa135c2be8aef15f60a7414d856904fa011c25f82ed06360cec203821f044224bc0e8810295f707f426b84bb15f315a414e4aef83fa26f2574c16f08a62b32571c16f159b160c21588c0937b09fc14e44ef89de14d20e8c1d100fe099219dc33b06351d863b089bc8cf319e423140af84f615bc24184cf097e283425c81ff0b2e13b4278856d141e12b415580af159700e417742a38ade135c2be429b85460a6a563c84f0a32147c4ea4a738b2a16645394ac5802e003c0784ac38f2206c43b94abf837209bc05a828a953b0edc53ac5510929124e2498a75073e0eda549c38d08c5220e23f8a9c8dff107c37f4433851e0a1c05c80c90a9e09b449585c90b42107c21988828cab170432a830282b3048c0ac811e951f185c2e5440f8286103c0964a63835e070438485c5147702e41444a2f8aa612624ffc1b909391fd602d87f48b0b025404884688a07161428185a093f705d417048898a0a24e22ffc42307e219ba0f8c17304c204542a485f10bfd07be0f881ef1111278e0d284b090eb05d443a49c188fa125243ac3f1084611923fbc56f13fd1fc61798ace8fdb02dc06285c48fd3106c46847e78a9227ec19b47e381c20f4a3e6c88f0c391e4e26e857c8eab15741e746ff8b0e168a309c5a30b420da420b866c80b71f8402d8af885cb15bc267857c858b02cc0e1c1a51559016e0e189bb14760b143f887e10fce21d439989c10eea15c40e1857b07c226ec262805b0fee2ba43f78a6307f21aac36b87ed0b420be42a58494858b27043ba88750e6601643f385710c261eb40e1857b07c226ec262805b0fee1bfc3f187e9058a06940ee879304ae1f845748af50fde28bc30f83f90d761b5c3258a930fd90b1630987ad13821dd443a873300b22ab43aa88750e6627043ba81c30c261eb44dd805b0fee0b1407682e48eab184c3d68aad016621d439989c10eea15c40e1857b07c20ae43aa87e102ce097c3e647e790ea1ccc4e087750ae2184c3d681c30af60f844dd805b0fee143428287930fe21f8415c81dd09b61d5455687e71166059c0598ae290eb15c40e1857b07c2016c3fb888d080e10143f687e70fde0e7443a8afa93bf095c45649c183862c624dcc0bf02ce25f64be828e932715c44464987851e0a1c061870892ff17942e585c511171c2405a82888cff14140dc89a90c3a061435189cb050d184e3f086130fda070c2b8857b0af222341fe83f90e661f9c3f7838d0cfe097c58d467f82ea131402d87f705c2193456185f10fe214142a4461380b61fdc0e186130cfe1fc449f8775111610144dd83ab159924fe2b8891989ba15e2445c88b0fce184c1f0805b13c61fda456c97f0b4d222e33f87f1038615c426d85788cff184c1f0805b0fee141444587e7080e100c39987ef1326108c33f488b898e016c3fb861307c2070c1ce88750fde101439987f3163521d617c84c7063e141424783ab084621d433e867b11021b4424a854b0b3d19be063866f0dae1b4431c867b131119be063892b0b46279c2a6866e910713fc33647f385f2170a380c4c9158d184e0e188d68bb706e424e88831581162e26481b9041d070e45687ef038627043f3438b92320a3a0e1c5710e020c7c18d85db0eea2c2c0e184c70fe61fc4241893e8387016c3fb87e10bb61dd454787ed073a160c1c5873313be1bfc3f187e911161eb4063858b1272261c36b86d1083610b431c867b0c86279c4a9826d04de0be417d80070b9a184c1a481c30a5e096c564458b80b61fdc27b850d0a0a1e4c3f881d30b15222e2ed87750db61fca2edca8f0fda016c3fb87e107161ccc4ef85710dfe1f8c3f4825f099a01642ed87ad04e628bc14e86d703da222c4dc45db899a2a3c3f6805b0fee1f841c587330dfe1f8c3f488f3157e069436b85db13712afe31185d70ca21f841c5873313be1bfc3f187e904be016454582cf15ea29ec16885e5036e2b4c2e280b502252a9e183894707a60694552c0b3051d2a3e45687ef07f2016c3fb88ad0fde1f841c5873313be15c42be84c513821f9c3f984cf0fe2141449c86d714c6135c3ba4a638c46097c02c8a2f13521eb252bc4e10bed1c5627d8a5684a7094c38a88d114af16142d04a518a6214bc46849d3851e274c144499d873a108c4ce4993873a031c4c948c19182168a524c02f006a087a260c4d7098128de27f893889fb13f434a49cf8a0a131c4c049b98b0624e42d18a8709f6106c55248f391e62bd2366c6cd0b4d0e2e3f989b90fc215c4202857d13821f9c262805b0fee160c4ef86ff0fc61fa426784d70fe21dd4282825f12722b244c086cb0da214c42978391071207ac352845905a223441d183d707b20c840798aa7093a0d941c587ec9373277c2b8805b0fee)))) (q (q (ReplayFast.packedGroup 6 0x1f4a0c4c1891095112e073840111862bb4254840b839a0784101c3a705dd0626400825f08160d441a9834b16e2211c26481890f3a0ae415d82ad0ec2214c3f58505029616242d089810fa61b5c36886510d4a22cc39f8203105e0e344218357155a22e407e865c84072dc4423838106fe0e1426a84071381062640081891612214a0c4cb71108e06d428484c91002097c2058381070a160c2d08abb15621b5c368847d0c461a9426184b9093a07b426a8211065a20ba0a5c2cd100105261f38b10828f2dc442540858a1a2b22012c801028e0214400825f004a1ee4041808106fe0e0c2b881490312052c4218b0308ee112c1588b74829720041a5835106a602143b080250f72097c0a4873f02ce15c42bd83e11376131417086490c9621f42fe861f144e016441783fd13b620fa0a4c5710af60f841a5835106a61d844ab8993080e210c41f882f02de10941c6850708d50216042840b0af502164008085028f0b343e94085810a210c01287b9137613140a38407105e0af415c838d10a61e742c18ab0828f26ec1d480851086200439f8175004a1ee44dd84c504be20bc204805901da2ab40d28976810b200401287b906fe0e0c0a581830e7e02144178403029211c2042c08500b213340ae825f028e2c6c4bb414b804a1ee4400837f070611e423b8403080a1104417873f10a6052c042c55f0109052e20982b902960abc3ce82950fd614340d285890b3e1f3457a408584120e0404283850ad209cc13b8203147d2dde17c850507661b1e496859e804b009440046af90962dc442341978902065a205c56f10950ea626a884a812b160c35786b10db2223c2dd840b0b45009612f88130e1e0dd44258b71108e13241d485830bb6141433f8abd13020094384809514310ea64258b71108e06e416687d30ae2097c1a883530696214c16587f504f61b1c15b876116821cfc4c98579053a0a7c25b80fd07512dc62678b7096eb0b2c3f54b7383620a3a32ec1c903b61972478c38101020dfc1fe833d11e20c240364b7187020e142b785f296df15c4026879307c2284408a4b6d84aa06c411b4b6b912224e25b4c5f716512d9e2018b2882ab05540884b6590ce06e43e041bb899206ec1808b4292e301641f9821512e2044a5b1c62304292d8631a85d111021b443564b5f8ae6294a4fac56f13e9262e063842307e2167c36b86d10c7219ec4c546318c6204425aec6d10aa61a9424b4b5b85f2176a5acc56f0976130c26a8b2896af101423948a991522492124c2490a690b9e17380bb0b8928f651e8a18868f21a42828870867f0d1c19f84d5040926662d386d70c720a1c13489990fb12d5612f877096a7138c2be49518396148c4a84b51871a273a5a7c25f0f092d365a284c70f0d2d2628d8b4896972ca42614b498a4600625a3c7890992219a5a2c4c9099a20d25a1c50509392d0605f8167122124ae2038b2886b30614447892b05110d3e1a78358967f03243844ae187fa21ca249c0c715c2124c1454b3d816e27b259dc26104a2267259cc61503e92c8e17c88ec95a71c243094a9b837a1c221ddc4230775250e4a1828e94e7144c0da88ee848b09142dd468d8d1a190a4c2c623042d1a3631b88971541199616687d88a23160c51b89390b46144420b88d08b4b10c41ce83e513090d5e2b884050afa131407380e301be034c1398b1f05ca16941568a5306ab0bc41ab83550b351696529801b0d3a1b3c33286910d1a160c286843105f20f942d24a5383fe0a72307c1b7035217220bdc60f02f51e66265879894a31094065839d07c626ba256c567095907c602981f0848715bc121467f899219fa476c1b511d907462b981d091f70e041c284bc8a57108c2c185a30d961b6452183e303d60e7422983d70da219ec1d986d50d3623ec122893502aa0df401f846508c602644fe45278a4e0d3c29549d18a1e2742129c26304a5293e5298a4e83e30e4c0f848ed899a23b24f9c2e3164526f62b989bc93ab0df452841ef808207ba17ac3ef05e9116601f8ad286f70dec22c499d86f627ca3fdc3e31339195617186548ef71d7c54d41d98dde1dea033c06703b11bb614186ec862b0c5447844c18ade1302364c84f13a91b1e2cb8a728097012c364431d80961b1a102c04b0639067e0cf82048ab7156c3fd4b3791d22cd607181d50529033e2ad84db11fd008601080ce868b027c03640a180d6048c1a280a1023d2bf607c83eb15f926861f689a102212cce211866e93830cf425c82f31381176e28285da9663026404b8544965f09fc361431b8e460c6c43681fd0ae62bc2596c0eb0d852cae06382f9076d019e26f806695e3134c5784a49871a0fd42c185051491124e0d784928487120c25c8a0d069e13b41214b2980960c6a0fdc27b03f60a72593c27b00b529262298a14848f114c12742238a0a1f6427b850d141e074c3c84207801a00bc5248037044612c41238483040d2c961d383d081af2ab458580d696470bdc17e887a95670afc3ca43a9875215b2366c3f5071a1b322d2c5a50da219ec3528ab2962707140ea82ee887325141878b13090a111421c800e86df0f3c1e6836f06252c7e023804905411b360b4842b0d9a11aa58dc1a50529088610e803104412c660e9879483ef09f40fb4b13928a03ac2b383d08683143449c4103870e01341a040ad815a) (q (ReplayFast.packedGroup 6 0x1e0c42b876308a62d1412f838d02de093c34c85f10596152402d8509055a1e7a48dc407125610041218b0912360ab45834b2b823622e2529c4011256101c1578b0714211a9e353849c923714ac3c687a9164621aa1c7c573071e07f41ff880b097b0b2c3fa847384f60a72124c4bf097a122412443ff83fa15cc49584d712350e3e2b983e107fe1004529838f0f7a1ebc3dd875108a605bc21284650d2607ac49a82cb01e611cc3d6438f94a6100420383e1071e201440187fd16431d5c229839d019610941da867b0d2e2a4a571c52b10190e3e200892b080e0f841c78785106621543b2839d01960e2c121885e92bf160c2d2438b83720be41c5438f88020f841c784530a562b8c3b1438f87c2100457c892b080e2c84165824300b60ad44af883d102e1c4c4188763071e1e7a4afc95f16312c8642e8a670ed92c66533875c832b06540fa4b1194ce1d9a4afc81316222c8c3a7816f0196257a588c8450e3220743d18767071f114c1c74af98f061d34533c4531589294e200892b080e0f8450880a30f7a1dc43da87bb0a561f1415f878f04862c8c3df4a118eee201440187fd0a56203415f879504862c8c40340a381461e145338a108147028c2c18af90a56294c3cf8b0385662c1a57cc52b0f05028e2b98aed160e09ec15b82b301461ea2576c78d14cf0adc5834a1190ca2154419824310be2d145ad40a388a620a4392885110ba028c323892f83d6284449a40a384aa114c1708177053e028c079892e94a720c453388570487133c12143ff87c21f0c431880b0f16114c529876b02de2b5c56683ff10e220e45768a898f4e0ad44874a538f86294c48780e10e42209442682b7056604c454488710f4e1b0c2c1801d15e219240c2888f113e2b4e2818ad295e306c412a82cf05c20b440bb85cb0e120a1c2e886d10681294e42d852b14a52bb62298721104a21341c7c16f04aa06c417089110c92193c06481850d36227c2348709071e286256bc7c310b62b161ce8016814706c431780a3113d299e0d884cb14cd2a2613d8b5e826309ec07e813094cf2aec2898553110928ae12a8a2a94a711dc4384a3f8b06108c2d186d70c720a1c051c28f014609b40668a66943f07140ea86c292e7164459044fd891625ca1adc0db01de0bc2033c56903fa019c1ad4017819613f2007c00f0032005a041c041010524f6187893c85370a6c52986c294370c3c0ef84b293b700cc1b74017802e1b123f1c4470fc51b2621d86c89383024410a49418966148c28d86c9086a25024b9c1ff097d1c46388830c92df0f8c1f48830917b018409144d3917a1682033c4d300cd246e57c84be922b223c4df490f85961fd247dc777100625cc3fe880716461e52025c4c3009612ea478c0d91659087e2b481fd097e088410f435b83fa2bc410fc27f043d0c36187830d06b6005c00c82ea896b0c3429184b4910b2d84143430986120f4a14dc27d165d012602380490535214e1798336909f096c4fd484b836223ca423c3f31655210e28f8948907f110c4a4482f87da20da409c9b5134a1dba252c3d3094a16ca400c4f70a1a2c6450747eb860e12b45704025804a2d223e9c025158910e60128438801f00940074017804a005a00cc02500311ee6012891a82ff00940bf4087804a021a0bec02502f91e7644282868f03022450c4761879600dc1e6473f87960f344878ad68e1f220424a46af84b624544f3465f89ae133c3c3465d8f12295c41b465389ae13543be46338c660a1a2fbc4d50bed141e02484be8983069450744a98992125a23cca3d04290ea61f082e486c311941b08468870b03cc13d82a08703135c2b788c286eb16f42bd435184c62a221a5c177084105b61c9816c862b173432f4025804a2002042c25b010906362b885bf1231009616687d3004a1e041c08385109607f4260884e804b009442741898a1a16820a5c4531269051e59f828e81072a3c0fa40818c1e1c2405d8288804b00940a587d2804b0d441048025010220bc0a383a911e20c52040c37508a60d4439f83eb07062002012c37508f206243dc83510e7e15c4012820907020e142ba834b010223c441784cd00b2212c5b888fb0972211c0f6847d0372125c4b7821281030dd422983510e7e117423c841303121ee42b882090106020441f80c7084620040c68a1f149603cc239c27b053d0d2e229873f07d61174209834b0412020c04084a910a620040c68383105e0ff415b8a4a870705d41bfc25f0a0e093a1bac47906a21cfc0c487b9004a204c3878375108616f4429880106fe0fe441f87010d5d0dfe01288430b7a214c400825f08260dfc1c1847302ba0b84324888f127212a628286ae88f306243dc83510e7e0094409870f06ea11e425488430b7a214c40085830ca6167a254c3510e7e114c1f5880104be05d4283846488f30d2c0a388470a121e7428282bf10a50d461a5835110a6200423bc2cb056e1fd2235c39b07b10d4e2c58a6b03e90d460c487b90b3a15c41a5802506fe0e0c40085bf04be060c5ab8413137e1b5c31182cb0fea09ec14e81ed0b161aba1a5c6af03121ee41a5835106a61d84235885310261c3c1ba84c9037214145b0843316ba0a1a235c34b06a20d4c3b081890f7200942de8843100205bc12f82e10c92192c0c2861f109615bc5b888470372226c2c582871436) (ReplayFast.packedGroup 6 0x186c3ab813901d216b406441398dca1b8c31c869b051a2a4c09c824e81d307542c784530ae20b5c16a85bb0a5e0a7c14e80e901fa07fc2b1819683ab15ac13f827d032f1d8435f40e98ae215f426a87fd07d21c1438187f90ffe0a7c14e80f301fa03fc10081ff096e1afc043856d01ca0224030839b02460f640ae81eb0d262caa064c26b0b1e0e340dc87030ff21ffc2098437088616a454980e912921a4c34f86970a5a14c429784890c7e18e433184f509860b5c146822503da02e406482a9032e171409489f303aa179230dc7fd100e1f8c17988ed156504ee2b8857d09aa1ff41f482e5100e114c26282b70eae06e415a838d0f2a29bc28485490d761ae4316869b04722a4c09d824e8b6b062c404446b856a1e521c7c0210ae2046c2be84c503161ebc3bb87030ff21ffc083880308d61f8440482e509aa201c3fe82f907de0e341c786610d2a0cdc16b82d508a6015c1278463084a05e2235c18b004215c408d857d0b3a15ec40482e509aa0ad447d418b80421d7c4c985bf00421d7c0c585b5160e008422985711186194c1f4827b0b2a0adc3a6816f049e1a4c0f5829d053e12dc079846b0ad916d60c5878885eb0ad43b7418b823600843af818b0b6a2d5422982f516e9176615f878e85eb15c44618333071a0fa417287bf098a0adc3a8816f049e1a642f882f50a9116d60108b0700421d7c08d818b0236008415b82e50ae2230c26a84530b2a09ec12f85b50bb205bc170864b0c3e0a740f6858a8bb3097c229875d07d20a7414f81ed096e03cc2c5856d0c360e6c2ec45b5906a1d9c1f485b48317062c3e042f58a121dea0c5cb070ae2230c17a84db098a0adc12f871d104221245b2876902de0b8448889770c9202cc02681850246056424c878103150bd658382b705e916d61c6816f0b690bd641b845307d21da40b78b5705e92b5e12f8b508ebf046c010875f0ae226aa3afc0210ae2046c2ce857d0ebe1dc43c187890ca60fbc5768af88ebf046c0108ad7160e15c42be82e50ebe1eec19987bf16461dee15a878e8ebf15c42be84d512de0b9426282b708a60594418876302de2d6c17ac69f049d0596229896f16222c641ce82f9002e1d7c12f838d05ea198434a86b10cf20cdc167846913d210542c281650ef52b5e3e0885905960f8c1ce845300b6005c15b87688043218c010880a907f25cc1e6834f886e20fa0eac057066d008608d886d00420754487827301ce056c14a8573055e0ab414f829d01fa08040ff86c300720f4c56786f9069e08c409a492f8c92189e4478ad683ab114c139857310b62cbc3b5816f084a0f8c49740218f161c84412884d0f860754010876b16f621c4313890e96f711445bcc6d715a7194431c8a3a8c4f1f0c0b785ef0c9206141538721104a213424c89650263189c0c2862904aa06c444f82cf143209b403884ea80431f0c48780e1026e0eac08382a702620adc438845300422a5615987a68043160c4368721104a213416882cf15a60074361837f0c8e192432586d9030a187c2dd80210a5a131454a437f836209542b481770bca18941bf86d706810dfe00186390c5a0dfc1474ad38362160c5788649030a223c569828683ab216c52981d508ee1daa5bac2cb0f592dc615687a896b718e4328883d0e26205c51d4b578c72194438e8821109228ee48d8499893209bc51d491b859e057c48d82e096570d8422788d095af14342d341d590b6114c0ea49fd856e1daa44ac8950fc1259615a87a686ff009c275409b813611a2010c2550362227c10b828f04da09bc01e802083ab0f8c56b411b823621844fe837f023625945958aad038a07545a4c6b501fa22e2533c2af160d259608d880913fa100408d83e114ce27f4200811b10b211dc4b2495b8196256a533c7c112c3258442c46cf8d6e1b3c533869c96231efc5888856959b07140ea86be943f2d5c14a46e985de1ba21bfc11b10120dfc08d886086ff0dfc08d89fd080221644b28a098562243a4fec11b10d90dfe08d880902360dfc43048db856a1e821bfc11b0f82046c1bf896511b621b24b2c52b10dd0dfe08d8789023611dc4b2898906fe236e200885886ff05bc46d83e11072114c1bf49898ed610043b1496587c22586229839d002e1da21eec24b0d2a22d2125c18510fa26220cfc24b033d08be11784f4808702440bd403f807e010c1ee475f8ea21d64375875f0ec61d741c787669127052c42e456984aa0b821c2c4250196224a025c45303fa15cc0f586d9009615342c783d9070a1f82025c45303fa15cc2dd852d053a15a4025494b8906201a48dc25d1431057e0af816b0b951266307814686f30de44fe43ad807e010c4d94147828e0a1a1c7c2f90d4621f40dc8499071e259423f848114110e3e17c86a310fa0eb44b0411b8ae60e3c139891b03fa0ffc4a580fd0236287c14a492f88ca24bc349491b871e246c431880b16921dac0b783e108a6056c566887096af034c07186c296930e3c48d880b167f0abc4874b2f857a294e29588709237294c200892b080e0f84121891b100a200c3fe8757100e114c596c39d084a0be41c686789237101c49584010486294c1f0891b106621543b2885f073a2c24432858308622dda48dc401080e0f8448d88310eba114c0b7842508ca1a544478b09137e20ea48dc4071256100412183e11236))) (q (ReplayFast.packedGroup 6 0x1d609880210f9201d43d78127856220aa03ac0e9074e0e941cd813108a60dfc3bb80210f920eac00b82d305b60b643f082c50166038407283c30eae1afc0c788090d9e201c49286350c7218ac44085f1099206e438187f90ffe0ad43ca8a6f0a1208e45008549093a065c03a8073083217ac093838d0ca90b163e482d30fc209a43bb85ad100e06e440484c90e1e0f4c17982b5058a1e5431a850913991c3e3e482690eee104c16286370d36186c3fe85b112d5186e22983e9152516b62d68b290c3620222d6c55d0ace257418384db0b5a24a2367c4cf1226146442145ad8b5a0f4a34cc2f3163a1ff415a88ed0f2905de246817686ff04c440542c5856a0b12098c021026212220c4c2b90f2104c6098802103120dfc16687df0f561d4c0b7842b03020ab43c88255125e0b821bfc18900420b343d582af03010626098802103120b341bf46798b7e23521bfc6fb0f961f443ef8b7b0ea506260988021059a0b2c16882cf03021f7c2c182b30f220dfc324888f03110dfe3e887cb0df61e441bf8af08263008424480210262060415885ef859a1eaa098c2cd0042060415b875302de17bc324818503020b2c3e887cb0df61264098865d856a1e4231fc2b70ea50c562458177850222da074c17701d205dc40183e308a60c5401087c905a61f8415887af0eee202431f88070cba032c45483848cbb0b4c2ecc5d90fc118fe40183e300420ac43d7861b062e256c2ec461b899e120c2b7822b141a146450745d9856e1d5a0bbc02102ee12221c9c0bb13d905de166817700421f54229802107160e4c233c7ab056206021c9c4250fa21f2c37d816f01962b4c34f846704be0e4c5878a69122105de16681768b6b15bc4d544bd89aa25b21a9c2bd0bb10036594800c82ef00843ea875308a605da040c5830846168c36b82cf0c72172c0408a3e82ef0f8c0bb42e7899214241a94177804206041b78177055e1eaa0bbc7df0846160c16782d10fa21f2c37d85a311821b440bb867b1432179451f81a9036e183c38482e707430e844d741c5842a299402e4017802e10044058021097a005e01080170949059616687d6802f07141f08021002e1f2440187571016101c49581650987130c3d745a985621f82261c2d30fc20ac4571416590061ddc3e4838501961a0431c8809124a00344034017804212240e283e100420bac00b8165059a2ba43ef4165859a1d4a00bc3e102ca0b340c087d508a60e7400b82b10f550596495840713121d743b4800d0ece05945918a5a82cb1d743b384cb02ca1d420e2c1c50802202c0e28021097b100408d41c580420714252c7d7059a2012244c2cd0ee5071618a8407004207144958a111011071616681c4801b15bc267800c871714ac3ef436f856e06020e2c1c50fa90c5640582eb8042046a162c89f0f2908b618a8318845712fc25c8199156d089e04c817a844b09d445b42038cfa152c38741c58a560b2c11387de801b120c55c84bf001a0664408409b812e026a0c0c2cd1031046e16687dc814307840e686c280c70dbc01c83ce808f120c2b9827d03fe072c0d184c3045608b429a4021823600840508045071615c45758793054615ec2df8867057a21844b784530ed221645968836808b09cc0228181008d01160358063008a039c14a81c503ae080c1b7421b81fa0a7a023c0e7023e0a5459a8047038a2c4c17583ce8303034c07e811e8143008408d838b0142046615188088143046c010838b054621843e08021071615c408d87930142018c03581811186086c1128119058a0dba112c8fd094a0a820c0c11b07160084050806b00c606042b8896f044a03f40fb86ce844b01ac4b780630ae223f4367827f0542086c2be40a1830200841c585710236089424485710f260814050896e844b00841c58571023608944c985bf0b5203f425e85710b52114c079899304120394091815d0cba093c34981eb07b20e6c2d883cc8b53047c47e84b781aa039435a40a191c213844ca80a1006e23a2112c961030300840c0806300d200841c58571009212dc07f8224896f15c447e829f094b09fc35a448994ae0fa441b4225894a021a0c0c11b00420e2c2b88049091203fc11284b7010e060409180dd097b07dc35a44b78ae212960fd8b06891308942b8811f11fa037435a438b8716202a1c7c0e50d7d0e2e01082a9855221b2162c56b05390aa60fe85730979089607e80d1023d07563ad84a481930b142d240a38b060954485851311de1b5c16882cf0ca20b84046817a8043028c0108571023626aa051c0c9100a008458480c9004215c408d857d0146135443040a381921e1440287bd004215c408d857d10c20b9442f82cb0fde165405182b711b609ec12f8509053e0a7407e81ed096e162c09a861d044a18a45b641978a9e152c3ce40a3965220cc3c287bd10aa0e741f2838b0196028c3b240c9804215c408d857b019216fa09cc2ad03b607241b783a706a90326010811b0192245c15e818b02721d5c4018425120e1ff440483ef071a0b9440382f908a60e7433c418b8ae209cc58f80e715ee0a541e983cd00720e9c177813b83320a7209cc0211612032601080c9027216fc4c9413983160324074c80d0a56200a064c18b0f5e1ddc0108571023615ec2be84c5071e114c2da82e509aa201c3fe8b2903720fa409d87e104d6) (q (ReplayFast.packedGroup 6 0x81c467440b83ae137420545e184b625ea2dac405054516b620282e48b4b21b446988368ab716f44ab453f83b6072436145118ae210143c941c384e6070c273c38b10d9070e2b88405122e0a8c1ba84c510ce21bc2c184a5038611ba261c571080a0dd4172886e894b02cc06f85a50ed1122e4858513036a1a9a237c2f90a0a2b045a1435786ae2ab2233c1fd09ae15c41518b67043f092410f829c883302cc49343dd87ba237220ac1fd10dd102e2ad879287bb135c3ed43a18ea2257c3da421980c2021c10087c0830f012413985711172101414e895706ea03f448b81990432006c07181e10062048c237817f0402061a1cbc405122e13142b88957033207b410481a50dae188c108804d024611bc0bf8201030e078435a418783ca138c01c833e80d301243dc8069030e048a114c1b5154629ac1088237045200f454b438b8ae622ba1bfc2b116e10526166818105621f7a033c0670756008c3de80e90e860b2c3f782b1055e21943b2858302910c160e6866a82b316fc1d0414b8d362962040c2b30ed5019e1d580670102008c0a5815904ea09cc0c041598756020458381590756019c0118081029603a43a583f1059a1f7c2b8829f01e60abc3b680c1060a259a0acc3ab02b20dfc21189150d29056603380e902b1052e074872f0596016c16687ab04f615c41f8829f01e60e2c34981eb02950e2e3e2837f88a621d2040ca5300cf019c1588b070101030e0e887688103056c0334075803e0482033c06700461ef403a82cd05961eac02d857104f60adc15a829f0ea21e3c07980c104b6259c4a689fa80eb008c3e1406781d21d240118b090e5d012e16582b10e65008e03a8803004603a439a880507e22ccc4064023809603a403a880510061cd41f880c701020e2c1bf87e105aa0b5c011877700ce201c0df8ab280cf1f8416980670f91008e3f0826b10061cd41f880c70e061ffc0618757112a05a44d18637112e008a1c5c8050e6a200c1f880c7056e0dfe3ab8169084a0f72132c5251291012e0748075100a200c39a83f106fe10943ab86430c5e09943bb82b70fc20b4c02587c880cf15c44048067115d099607480750e6a200c40286430c6a220431b869b112e253c1bf84250eae1054209859d07e2031c38187f90ffe27c415b87e1072e09ac16a82d702ba17b42f28a21134619640278265099229321bfc07501d2200c39a80c70d1907e64f787fc818706c4559409d89ba07e2040c0751015012e025880880f3160c0ba8987051e178450c80c31516097402986470c92193434186d9111e26fc30984270a06139c03c85bb08be027203ac08106fe01d4074874110aa21742c1883d102e1c4c2df838b08161e0c58b88588817097c0db89fb0d06192427d8185111e184c445860e87170b343ea82cf05a2160c41e88170e260e2c12f82630f06286449f898710ae17443688510871727ec341864909f6061444789870c250c162fc81eb112509961f8845311ca0d84182408180ea16fc1bf82d1059e020406382650bfe0fc4414872510a20e2a132c0810b7e21941328717103621043c28b4f080f0f0c0d481b7080e24e436b86510c722a2c4bf4407818e142c27d83590c922a2c4bf88d10ba2106c36889be86b306141ac8289083629b21e1c583018e190c48885d102e21b444df8a870e2a1fa21c5c38b0f1a0e8658b886e871705d412f89fb12221ecc324864b035206142fe89f112fd02062df80e90e7a1cdc37387430e96108c4df86d70ca214fc395834b147e06dc0404265962e21820acc52b0e9501d603a885501d21d041bf8b0702ea0ad415b879f160a1d8c166884f168202fc3ea864b037e06c42b8827b0bfa215c3c1829f0f2603cc1f0811080eb0dfc07481590e86099415a807484cb031c3d0825b0596016c15b8765144a2d043578a2b05c20b3416882cf034a06b40df81bd04ce09bc3c2864b0fae217c39c85fd0ae2137404481fb16de0992125c9e71536190a0acc37f07160b2c02d82b5056e0b341258649109e05643a7424b87e2031c0c2824b13ce109413387530e9e213c32585fd0ae2284a1c5c37f01d20b2c02d82b707150e3e0e8874687170564394437f90b60dfc07488630e9217fc43840238046031c0dc805300b206a4527437f90b6218c16587f506fe10944fe437f81d21d24431885b07e205d41bf867b0d2e22d21bfc0c715410dbe3078709050d0c66183894708160f3a098c4d7091604c2175c9b30cb60c62069c27901a60a52074c021094a0bac074801706de0e04404436f90160bae074801700420bac1c082c5859a1f6a0c7c5e50b96298c0a340e981d2200c0108119859a1f52074c0e915c603a41668021071503a60748119059a200a08cc119031e0b1407483e1080e130c3fe8b21056e20aa08cc18f002e04641624315898e1252162c18f101507e62428519095d06460c881f2831f0b34074417781760e82074c0210f92119c01087d50f9203a43a9815988a60f8c562413183f212fa08fc159020a047a074c02106de1f2203ac2cb0fdd005e00b88050042059200bc01706fe01d42da818e80eb01d41bf81310eee00843e480e9002e0b4c3f0818f0ade0c540bb80d5071d05de2ca856f062a0b1440383cd079e20fc21b844302ee2522162c93d09061afc0cbc2830ad9063e098880882ef05dc14186990d7d) (ReplayFast.packedGroup 6 0x1bbc2c182cf05a204042678483025610b420d810d1272094c27b84c10785043624184cf0dae1b4431c867b13ce190c2aa81a509620bcc1d4895282030b4416786fd0f0e24e436b86510c72279c321826d04de07041a881d88077019c2c183ab059a17e43b94037800e160c026825f006e0ddc1be850f08f21b9436e86e1098a132431c888f0be221141a0854509061e6c27b84af034a077432187b6806f001c0268067006e11741d5803b012a04bc38c840681c70b8c174849481930ae43b34037800e0134033845d00760b2c02d8583038a0eac01b80958ade0b9427c808996ce090a01dc50504be160c2d086d70ca20b8454586d10d4a19ec31182d1059e0b342648a6b130200ec10a8041147900ee01e810d0216297430040078b06013403380070efe1cf412f8479099216b4422401d859a1f42003c04d00ce001c39584050ef21bbc2c1856f05960b3402d877304f6012414f829d01fe03f410081ff0d1e021c0bf801d0112018450c812301c603743b8874d0e1224da003c25f0b0601342b7806705960b3402d8007007a010401d86e70df6101413d829f053a16b407f80fd040207fc38c8645010e05fc2648061042a048c30e80dd111e2294375407b8a0a167c36b86d10da6188c33d86a50be2299410a854900ba0cbc55a40378cd61efa003c2cb00b60b4416782cd04be160c026856f00ce117401b87310f96101403d87ab072e1d4c0c18101099e120c04a84cd0f9e05c4064842d0a1604ac46280cd0176001c0bd40c9873a120c04a82d1059a097c033845d0192053406680bb000e106c1d7817d0c921a1430e86b105c2024410681ed097612fc296831716620f6c27d85cf01f505f60c2888f050e1c545364007859e0b342c185a30c661b5c13686510c46001c1708619012207d4106414d8906160c033812b082605320b8c2b315850536241825f0b060a3c488862f0c6a174404886d90ba61b44106893903da13dc29b84bf122616ec19c8a90812b0e5c16882cf04be160c033845d012a10b428588c5044e260204ac0950b0605c409541018f561f6428281b9020213241d8899880f7101416687cb0596016c16885830ade09d415785ad0afa1fdc3a987d9098a1f3c4528505161a260423782f90da20e441c481a50cf6275420c8294806f0134033807b006d04ae2d186d70da218e433d828f051206942aa84b105e60ee204ac0cd0176025420d814d030a223c38a836f0cd90256033845d01920e5c16882cb04be160c2d186cb0dae223c3288623029a0254170839f0b7202442088a7b0b8e04aa0b8c41b029a061434981b7051d0536033845d01920b3c166825f0c9218740b8809505c214bc048860b14f62ce203dc2cb00b609ec16882cf04be15bc22e8049053e0a7410081ff00f616b407f8087011204bc1cb80c902f610b428588c4825f0b8c40e81018992176a03dc2cb00b609ec14e81ed05a20b3c12f858308ba1cdc1cb807b085a142c54388c5111e05ec04881710cfe053203dc0490e6e0e5c394817d0596016c13d829d03da0a7c12f845d019202240438101025e1b1403d861d02e2162c0a6c4cd0e8a13e439d407b803a1cdc2c1888f0d260d042d180b30e5a104c03d814c82e3192430e89c105c103261cb858301a2192444785a30e2a106c54c40378596016c13d825f0b0601342b7806700920a7c14e820103fe032439784050b5a03fc07e817f0f7e1adc28284c90432260409183870166037401b833f074103262b7805b04f60a740f682af0fee032420283570b5a0a4c15681e481931fdc12f87290e76229426686d70c460324107410f82e22a2c029864b0bfa187c51c810e8ce318e454589e714d2190a1acc2e1122219240db8358880f097c16782d1080d180602980590ce111e628788bb14bd013602682c4812b097c564850b09f60e5c033845d05c2034404c80910a8e1aec35880950c4619b410b81b70c1e02ec349404d809a1e2217dc3f30cde10b40638adf05f61a4a16fc2d105be094c3008110809b01342b8829700ce1c74424882110de160c12f81c50d1a1f04063870110ce13e441b83f3099a0164479866f036e06a421686930c9218741678a8b08f11a4e447871506b11a3653387688cd70abc3b341c591662244452404d8f12013443740d184be0b3c17082d102f501360e2857100ce1d1c38e884910421f0420283970afa1da4262818301a2048c026866b0cb7097c1a081b1130a1b5a068c5710166037406886b504fa196c335cb030f49196e12a81b1051e0a744b4863487632d841d8828e894b0acc3b343978b062b4c36b88a4838b0714556839703c207345a48746872f1e240e282730ae21d1c14f80fd10de2ab413985710092019c2c1886704be141416585a1053a016c1568396838b019c25285a50f122d1c25282730ae21d1c06f829d10de07b42c1871d1092219c3b4825f0a0a2c3421888a51302231429886d70132057c31185dd038912963a3886f0b06129232ac4c7052a02cc32a4659898e11ba32ac50505f21684368867b0d4a2a722fcc7f70efa0fcc2fc82430c272d9c17245f98efa1e1c37e8b4d05f211bc2d081a50da22ab433d86a501662a720f2c20103fe05fc0f280310245157e263855e8bd71b4433d86a514ea0ee22afc1a508dd102e2708aeb00d6157c18e8b36840f075c26e87930816))))) (q (q (q (ReplayFast.packedGroup 6 0x19244478715137e2a1c1ac841b019a02ec336860f02f9012e0038871000e1e2c02580070f86160c0e28b3f0ed5012e003878b00f6012a021c03d008501ee00387c30e9221b416582cd0fea1f7413a8573053e0a7407e81ff0142287a025c00700ce11743e18869068e21b4264884d0e42097c2c18b0d059a24e44c085310fba1b5c2b982730ca20b841688099053a089c50c81ed0862177403d4007800e012c03383ab01ae16f449f83a1063e022416240d781ae019c003886f08ce088e16687de81af0ce406b804b000e0b7c16684dd0fb6120c11189390dae18e44f386430aaa06941f3825285bf035c19c80c7000e019c2b8835308ce20dc41788490e3a208417d866f0d0a17ec358842d08360b2c593839d053e03cc4d983d902260b7c2dc83271629035e19c80070096019c1d580d7059a0dba06bc57106a6119c417886f0f8207dc2c181d7073a035a19cc3ab00ce001c02582cd06720dbe04a87da8673144404a874684a712bc25884f705e624e449689528097094c4338067009616f458b800684a70dbc025800700ce094c19c83a180ce16f40c1840313c20b121bec2a3106d0dde2de8747148e1cea19cc35308ce20da129c067000e094c1bb82cd05f22b7c32480c707e60a143e889630d0218e419c437780ce001c12982cd07ba1cc2129c2f9050a16f42b880dd08ce15ec3a3884907c2031c56f89630c921a0431c89e704ce094a1b7c04b00ce001c58487c108ce17ba1a8c4e111bd094e16782d1053a07f41a840b787e60be42638a9d092a02dc062888280972c1c025800700ce094c43384670cc9094e1298007059a1f7c2b8827b082a0a721a9c40312390ce616682cf05a21eac37d87cb0671094e12985050b06001c03389390d961b5c36886d90ca218e433d850f059a0b3c16883510fee119c3d587cf05f224ca1a8c71d10421f0419cc64313ce07040d7832f8e1225fc01b842084a7001c03382530e961014188c2a310dd0b9e39785b50f81094e003806704a60a8c202846705c70b3439842538a0a24e4368867b000e019c3a38405059a1f6c2b8827b123a01a441b80b3029b0f944b1404b829a001c0338b07055a012c43587a315de0d0436b865105c2059c335404b8096138420187f70387245c162404b855a012c15787a9107621bc3b6825b07e61b6c0b380c1102a1f7a025c2750b06012c41b86db0305012e1f9804a829b001c033814d160d0586301874a829b0eac0a6840308161fdc3a3414d84ea05340b082a3106e070c1624161859a1d1c36d8730829b0f84202874b0e761d142c1804b8abe1952003c04b0756019c003814d0b7a058420189e10f1105862de80890f1105360258007029a05843b88b0704330adc15a874d0ede204c0ecc25b16810536025872b0096019c003805b8b7a1014473857a8097019c00385bd009626445838067000e016c0a685bd0096100c4f082b7050a097c5b2818796821da202dc00700ce012c201831f00b62c1a0afc57106e9053600380670b7a012c4c8800700ce16f4025840313c20c7c5838b47056e016c433814d02be05c615a874e82bf06e4065828f0c6a17c42e9825f13520b342c5891114be0b3c01e816b02be177430b805d000607d20a6c7690362032c14786350ba2174c44085f10c96010612a81b1041e01041668a5f059e246c30b82e680b716f4158833306221f02025c067000e16f41d581710096022441b404b82e2001c0a6804b106a06e412f82cb1682016c15b875c82e3012c0338007029a01641f980c7020e16f42ce83ab02e202240c3805b04d6268c0ae81670ed211045254187856e0ad456e884b0e9d05c64798add02e2204a0a6c067000e16f41d5814d161202243e0414d829a1ed40b0cb09000d0536025800700ce053458487be829b2d145848b5500b2041c2ce83ab15ba1d4422082b7149605744bb81b506a5012e03380070b7a0eac025814d0112058406e82c482c30eac03385bd0e8e022604488d4829b16f40a680dd02c2060e16687ce82c305342de80dd08ba0b340b04171857e1bd20b0c7d10df61f2c3ec81b901a20b2c355805b13ca19720a6c6e70e6e1cf439d8745138e0b2c02d814d0d562b4c443414d93ca041615a872c81a3097c328862315a6034402b89a880970eac082804b001a0b12025c067000e16f4025814d0ade255a0a6c4e311b9041603380070b7a0374025c04b0e5d03762b8895680c30404325404d80fe041201bc1611501001e06e8061000e1e3402680670596016c16687df0e4e00dc30980ae825729ec53c40378596016c16687df04f6214441487250ade21ac0dc84c905a20b3c16680c704be190c01b810f0c5e18d43558a190bca174c30b8a4d0b1629f42c6839f03ea1c2438340dd800e019c026878d01ba0182086c4c90c9a17c4325861f0c921a8c12f81b50bc2142429689ac820317f430f8a2681bb1f1412f856f07560b2c166805b0fbe09d445c829d012a1fdc07981ed055e20ec5a289f912e10186003878d009a1d2c08080670037101412f872710a220a4392856f05960b3402d87df04f60a742d6829f03da08040ff886b01fe03f42c5817f0036021c30e861f00c206143258123147603743b6410180ce001c026803b8f8a1fdc16582cd00b61f7c1ab82ad030d00de3288670800f0134003803700761dc4063877f0ef2) (q (ReplayFast.packedGroup 6 0x5bc1e082e100860412068c7450412271c16587330992097c01c8743000e1d0439e87370dce221c0b78ad305c224443558649016606141e9828705e628ba01cc5710b7a15dc2628039099e1d1a01cc0070e8216f421e845d0e7a1cdc37387450e8e0ddc4b580d105961aac35d87330b2a0adc15a873f0e521cb42b38039008301043108a3a807b133412f85830a1a06c4558865b11de0e2401e41e58b06132455e85050aa6265c49c418b85c615c4397806305961ccc13d829d03da062c3a2819f85ca1d1a0c5c25f0a0a162c0b0c7cd127102be28380ae80c71cbc003874100c605843a5820907fa2ca416582cd0e661cc413d85950ae2012414e829f015a0aac057819e82c31cbc03180070e8216741fc85bf1409018e003874107f21d0c3a282cb0e660ff439d87470ade018c3a5825f0e7a1cdc37382cd0e6209ec14e81ed0b160adc30e861f0e5206143258a3a80c7160c56b40438c921a8c26481b50a1200e43f8849c807319342f8864b0c3e132412f81b501ae1784107873b0a5a07b44fa40218072008408d403980720084021806302730b343b983810fb5018e01080630291035e28481b50c92192c32686a30c3e17c424e8217065a152205dc55b0aba2322031c2090072005c01c859d0042018c0fa82c480cb04e414a40338066048a031c58303020b3433287db0992141412f87f70b42260415687cf0dae1e44311848b065a1e62021c0030042046201cc2e30043000c01c804300c6216c3c5804507f60082031c0430072000c0318065080201140c5878c80cb15c442e855b0041018e1398571163e000c02180390b3a160c03180e71326100446182950896011426281a50f0e1bf42df85a10da21e2435284d5092e04e4594847d0ede07944e1808480c71e0c1138858808700e43a4838f0e5500ee1518746807309cc00182090086018c01d885b10e2039c14a886d00ca03a421e88a707a600e40bb406587f6005a01dc063041215c401d855b002d00ee14280030086018c42e886f132600ec2df406380861d24584874a8087010c025c571123d010e0318209002e018c2ce82730006010c032885b01ce012c14a406584e62c7c06e81f508962162021c273163e018c104800300ca216c436804301ce0fec06b829480cb09cc58f859d0412101405d80e7052a01940b0886680cb09cc20280e7052a2c7c2ce820900ca05863fb81438272035e0f2829c80cb09cc0738295034a101448b84c50b0616741048b5304be141458689810b4214b41c386d1053e1a9407e849d09520bcc23e833f079e0f4c37c8065074a10ec35a819b0032072429384f48177101448b84c50b06167442b885904be2c3428287f70a5a26042d0883106ae1b5c36881a50c461a945a184a9065a11f410881ed1695018e00187410e921d1c2b785830b3a018c4d587430b7e0ff4463873b15ae1d12031c25f0e6e1b9c2c1859d04e61fdc1fc873b05ca13343a28b0d139e0584297853107120e4436586d103d61a9405d829500c606941cd8b4306560c841bd83d6817703bc06d81470d89012e10d80a0808709cc0738295043614fa00fc043042d000e48780d704a60a44001801f0c9206143048007109a2094390804b054e259416880bb0182059c1258607143201c409f8143083a04b2148c0070f85007e001816705c2001c00f804a84fb1f0c3c58a2b0f4d094e16587f50562012a05bc50507e62ddc21680b6844f0ffc15141f5918e16b42df41c5856e05c209cc1dd027101d61fa8382807b00f403a419587c60e120beca59165504e61488138811727ec3e34075811601d20bdc2e9110505de2b9829a82b7136c3f5414784fa2d7a0a0c48712a104c62b78130825715cc27e40fb863a2da206bc04b000e27f2065c2b10ef502ee05d826f0511000e0258003000e02963c5808d859602243fa405d82d60b8200fc25b12c9001631c860d028e0a2409f80290e11000e00382cb0fea27f400382cb0fea056c3e180cb011a001c390884d059a056c3e1882515a61a04065825f05a20b3c51d891b05c218dc2fa816b0baa001407d839d000602944ee842f07720d9c0a04005800e056c3e18721109a209412f82e102d60014569868b05a20b3c1ce83e5000616dc1bc83de8007001c00283e510720e7439082d1059e213412f82cb0fea0b340ad87c305c205ac2f28625104a28ec31a862b0ba6246c30b85dd0c5e035c264886d10d204ac02e800303ea083400f84eb12c9017630b85dd0e12017435e8195041904ae0d281b1150614843d340d7859e097c166812b00ba000c0fa8a64800b001c16587f502b61f0c0658005011b19240c2828f03622592002c0070e422134166815b0f86209456986bb0d02032c12f82d1059e28ec48d82e10c5e17d40b5808d01ae03ec1ce8005000209bc0bb8a550d7a107446889d508fe13a452784cd0a8502362a6808c81af001c390884d04be056c3e182e102d6209456980cb000e1c8416882cf0d761a2c340825f073a26cc1ec83b70b720de426683210a8d023652a89dc8097023402540cd84da0cba046c2cb0fea001c044c2cd0fba01ee13d84e680cf0abc3b5404b800e21c402580070f16001c03388250e422134203406784be0b4416782cb0b06001c033845d104a1c8442687f5072e1dac03d817b011a0acc3d381b1120501ee12f858305c2) (ReplayFast.packedGroup 6 0x843e280610f1a1b6c437406180420184111406384aa25da030c0211076003c1f6886b09961f142b8805904be040432588b3167e1db2010c0210f7e199401980610f0e1b6c4334061906a003c02c83ed00c2217c0ba8453059a1f6445c80f3022a269c2fe82550d2e1e8c45080c880c320d4007805907da018459f876680c319941fc8571122e131412f80611165015e3b089ca8043015c010803300c612242df8b170589018e24483f905460b1202bc02100ae1df402ec1d1106d015e0108033001e015c1f6805d00c60fb428285bf12722c5c36a87850d3605d412340638f822cfc3b4405d80ba0744574878480bb2ba4430405787f215c402e84670ee21bc4377827307da015c0a3876f00ca03bc06d868e80bb15c441787890f821c7438f81f704e6015c3d2806501de036c35a4057898e141449c86d10d4a038c36581eb0b06096c04289cf05a216e41c483911172275407980628043008441b87b5030600cc007814700ae20cc1f58ae9167e1d7202bc70d07f2012402e875c8043003c02b802080c70e8c1ec402180920b3401087ab0ea606d40c440578066015c007829700b2018c01081ab0f6e1bdc26582090b062d54282898112720e4436b801916c5018e2b8827300c6069455680ef01b603b414e869d03fe1da2031c021001d0176076843f11962ab41e983a71595015e00780498a0a2dac45940338066001c42e80490f06216408c846700450126003804310ad011e00387ba806700cc00387bb0232001c36d8858806700cc007403b855a243a019c033000e1eec42e88570f06160c0da85050f3e0ae43b18ae7116500ce003883110ba215c3c180218a0a058457a401f886a1b22007c00f008e007c024811a803f011c00f81a5001e1d24010878b00d621b416684d9121a1f72010c047003e0694007874900421f0c074803b07f61c8c49881b100ba0c1c3d3803311b22502023c00f008e1e2c02b831b0235011e00780210f86011c00f81b11511011e4878047001e0222023c00f0f16017416680470fb90176010800f0f8621c401d874901d221343908825082610fc4df8b790ed5011e00780210f86007c0d887a70076015c3a480e907f600cc45386c31652011c4364057801e008400f89310149007e00f800f02350126007803b0e9203a421e83fb114e0124072830880931b0c0a3886c80670c3c024401f803e003c01d874901d20b2c3fa827b087a0fec453872310da012c0bb829d01ca08041e9817f0065007e007811b003e003c154401f803e003c438803b0e9203a422e884d0e421e2c02b876b059603843fa899f060e21a40518a9480af0084007878b003e21c42c187c30e9203a401d83fb109a1c84412813715a61b5c49c85a30dfe13dc1b4841300ae21a418388730596229c1e985670ad615742b187f501ca12cc3618199033604d41524057946e10cc2e8864b1532097402e404981ca0f4a00fc00f011a003c41c82cb0fea003c16782d100421e2c43887c30e9203a422e884d0e42209412f84cd003e1b5c49c87150682142c3d380810dfe234402b816b12ed007e16782d10ca2188c569801f05c100ee007801b8006216a00cc2cf1479003e00780390076006c00c8381003b13740e14019803600ec010800f003212240748039003a16f446a82c4803b018c07480390092088c00e815b09ee0b1449c8899154d0076166801c80932ca4162856f099e120c50684b9045613b4507401980c603a401c8571132613e446185bd098616b441b87890e3a21244108019082610fc4df8b790ed10066424878900920b2c16882cf0fea00643d282c7026e00f206bc63915490066453827b010e006406b853309e205bc14f4019914e09ec04380d70ace006428d822e80330e9418683d301ca0bbc0a0801881af0f2c250856c810f158c2cb859900d30c341e5406381d216b43e0401b8036003c074806910d6035c433401b80d2003c01d80e90072006c1c0886f00b716f421e8351020a0dd200dc021001e00ec031806901d2006c043805b0f19035e2b7855a810f03a416587f500830b34264825f0fa21f2c37d87db0fbe16f415b896b0ea61f3c15a8ad30f221aac35d80d70081006e07489930b7a1e3400d886e80d3003c01d808707020b1401d800f070203a401c8571059607dc3fa827b096e01a2043c00f007600e409c88670cca15bc074871b05961fd413d829f053a03fc07e81ff0402021c34841398042003c01d803903161e2409c856f0de203a4165877504f60a7c14e80ff01fa07fc10080870d1d062e0218062810f05fc04380e51179007637d87cb003a160c209843f0b462de43a9416f8ace158c159813480c7018c3df41058aba156439f406381d2018c3e285bd132617ba031c2e70bde15c44618b55098a0ccc28285830f6e1ec437b8b0d0b42260429785b90d960e241c882cb03d62a643d683a304f60a7c07983df064a0f6201dc00f0076001c08c800701d2018c42b85ad10b1018e003857101d2156c42e80d10b6a018a068c00710b1018e3c180438372079201dc02100061eea01cc40501d1003e0108039001e00ec3954039801e1cac003874105c60ff4594857103ee1d1c26b81fd049226f411086c4801f1cbc031818b0e960b8c0cf80390e8615c400387410e8a1d1c12f82cb0e6609ec0688443086e111c007872912e6))) (q (ReplayFast.packedGroup 6 0x17f408840c390c21da405f8b00814b16f41fc843d10f215dc28f8519093e075445587d2812b1eac59480af0f81018e00387830f760adc15a87630f3e059c02ec0bf1455016e26383f5017e25f414780550c6e18d434d8881049e10a4028ca03133900f612d81bf1681008601082cd007a01743e7403d856e0b340108b09007a018416782d100b62894082807f00c60224028405b87f2016a028c7d90fa21f2c37d87d708a60142044c1d1056a1e92031c25b05c21ecc32585fd00c501fe061875280c702fc5a08117022206fc0d68055103a211422c40618f5609ec1c587c0807b2c2400382cd0f761f54044802280430ac4010803d0efa1ed441a81b9056e1d7412f8b40807b032c15b803c80a3093c34f86510c720d2c0c7403d87da0bd40b88059137206e438c881d108a0182010c2b1059a00843ec87730f9e1eac0df805907da26e431f402184660ac4010877d0f6a09544d282b716821d72010c2b107da0adc16782d1004205d4229806b007a26d403187870efe1de43a680bf168226e4147825900a218dc31a894f0d362204088836108d2113c0be80f502f60cb4280849a80c7016412a89b912ee132c3b3403d8ee21efc265805900c5008615882b7007a008442f878509960164512806280430ac41f680210ae216542de83f9087a0adc43c85770e7e13141d280950ece1d3402c806302ba11d423d845b06da01fc1cc4095936a076201ec7710f7e132c02c8063056e059c3a84021800e1e0c3dd8713107a205c02c8061056e1d8a00ec01d02360074010831b007901ee0de81ad0bbd00f6487801d0f1601ec3e1800f0e42213441282cf05a220e402c83ed00c21dac54a800f003a21c43e188390f160164390884d104a0fb4030803c80f7007415687a7055e1dac12a801d1072003c1f6805910e22134390882502ce269c17080f50c92192c314888f0bfa187c08b80bd127226fc28186ff0a2e04f41a485cd034e08340c982348043243c00e80210235019e0b38066804301ec0104081859e0b4448581bf0dae0204328863905c2261c01b407b803a01ea042c1850109018e0da8062804300743c5801d10e221a401087c312620792019c7cd0f310086007804900cd007600e8021121e2ca443780af04450076010800f0066007404a890f031a04140b28b2909ba0b34574875308721f6c241809a812b0074010800f014a19e404a410587da0fac41940a5803a00cc010800f121e2ca405280ff0912218416680750f9d03fe2b784cf090612e41158ab9095e12c4466828109da15b407ec5990619029659480af012b1e244308075106d01e64718078803b00cc01083f9012a137448b801d03021374241894507f2245c59482cd013715bc0988a0d0d82165c052401d804200cc1fc801d012b243c01983f90042025404d82e50589026e1fc82e5013502be24184cf0ae202ba04dc0ed04f6003c16882cf013604dc0468789106e212401e87a481db1e242668836813715c43c4884910421c743b4825f017e22cc08786491432061424c409580660084007809501361fd41fc84dd122e0b9416987da8137026c1fc84dd122e17ba052c3a7032d026e1fc84dd122e075c13a82ad052a0b9405980ed0fb62bec41789d90ed1025648780330042003c04a83f90136122415680a501cb0b343c840a58a1a097c16687cf0fa21bec02c84cd055e1d4c0b388b312ee192c32681a70c3e17c410a85490722006204ac0330042025405240c98b2e1664043843b13d502961fc809b85ca1f0204ac3f90ae209ec48b82e5098a1e2454f800f012a01642d2409584be085430f864b11660abc3b440338066008c0198021001e025400387bb020e137404d8409040d026e0838409122d0256019800f121e0b3400388310f7621543c187d500b222e40ba83f5055a03cc3cf8255134d00ce01980208113119c42c4085930e183c05a89d280c3059c05f89b91346045c0db80848067000c04a885880430184010878d02b20184019802100ca1e32010c02100c221ac41d800f0066022403a886481130fe4007805903720fb44dc876d087e0224046c2cb05661fd2044c4cb03721ea412a87990c3a0614351828f050e02cc2a98a0b07a5020648582590dae172c31c898680c3018404086650f0e0b2c3fa827b0716219a040c021011a060c04081bf0b060b3416882cf03021f443e586fb0f220acc3a98505011224e444c818e811b0184010808d01361df416587f504f60e2c41b409b810207040d7800f07da029416587f504f6032404d40a58b06143c42086e302ea052a04dc27b059e0b442c180a502ea114c03588c1084e105c0728a3709fe1b5c36a86830c721a6c04d897e81cb19b454c87090b92015405a89a281931de41c58820814b1e141c58860811b0184010803307f202341be877c811b02040d781c1001e0fe404640a3859e116450c87091341023616782d10b06141426389390d961b5c36886d90c721a9428780e3011225fc38e82a30ddd02261318391139d020628284c712722d74442406180420184040407588a601d2040c835001e0fb40078059108a207438c820905960b4416787f5010206dc40982b30ece059c05f8117134602162fe87090c96246a040c059108a26e43b382b3007a1e8a035ca61143a00fa030c043004300843e28061029101961fc831080c3) (q (ReplayFast.packedGroup 6 0xc6406d80a0803f0fdc2b38485003e21ca010c00100361e9c046876b10e221343908825001e178c36b8939137e0da4010401b8002001400e8007060e0fdc4268721104a003c00d86d70ca218e42f1878b09be00a43b5843f133e21cc017c8f10ace23d2014c00f00022134390882502ce02fc170828f04b201ea00dc001068221c2003c001001e2094390884d10d221c400387c301021e9c16587f50566000400788250e422134038876a800f00044348001000e00ec3d340078002046c139800110e2242c36b8651001e0b2c3fa800709ce1e2a003c25500ce0b82002c0010035000e1fe84db060e0d0c19e809f00da00c40178ad08003000c002801d063e003c0038209008200a401b85ef008e05940ba82cb07d6114c16687f500d61f643e882b5056e1e443a981bf05a20b3c05f89b916820a3c049863700be17942ea869b000201cc302844f025a04fa023c3fd09c2011a020c01d000e000c002891d07fa282401b40078006007402083fd000e136c023c57f003316bc2d8815a800f000c00380290bde011c244800f121e05d415a82b7059a1e4402e8752800f007402083fd0006003c2b88029008e012403280070f0e0b2c3fa82b5056e1dbc01e874c800f003c003890f02ea0ad440983eb04be2d0400c81c480cb012400e800309aa1e24003c00f121e0ad415b8006809300740208029008e003c0ba83ab00060c7c3b887bf0f6e1ec416583eb08a61fd415b80cb0ea206d412a82e10c92192c326864f0d4617f42f8869b017a113c1b084c90a1227a4334849c808f000c002800f0f0a217c3de81b9169e0b2c5a080750fe901060028029006f008c02340299412000a00cc453145615a405986470c92193c0c2869b050e11942a785550826248c51a4003803a00142df801909b600a400189bb0231006600e801909c200142df806900530ff42bf4019800a16fc00e800f003225ac1fe85bf11ae0b1200cc00310ba215c42a87830b0614145554005803a00142de8991003a100c00285bd13c200641a982c48033007420180050b7a27840078019121e0ad415b8219000f204c12f8186800b010400c8583003a001c01480850d961b6428786d70c721944002835309c2003c16682cf0df61f2c01b80e503a612d447f8567090a2b8421a8a22805300a4020c00700ca0012014c01d000a0d4c007801903020b3433287d10df61f2c03880810ea60acc3c84005803a010426d800700320a140028049087e2b840ad856711fe00a411d82c2805310fc570855d0ad61c9c0144049803a0a14163807f10dd00a618384db080610fc4cf8ae1010e03ac0a280d90ace0aac178819b11fd001616587f5054e007400c8007001e010418380850dae160c36586d90a1e01243bc86ef0c1a18e432882d1059e00dc3b782b30e9a059c05f82e1051e0a24131826f019a28642f28029000a1814207403789b60a14119825b058e0b8421f803715c2261c2b381a511fd0126328800f003a012416588b30fea02242f186f305661baa044c75905661e5a042c939137e13dc209815a80930a14119834103620b1c36b80d7133d010600e800f000e006418f804910a220a4392886b0f1a06e4264825f05962d043fa876d05661ea4284804110de15c426a810d15160b3c16885e50bda19d404286ab0d7627fc2a4835f011502160dc86390c462afc14381b304da1712024c00f121e01243bf86ef0ef21e1c038874d056602043b740718b06180c36b86390ca2059c17082cf05a2098c0c74049825e010c38c88450bc61b5c49c83410a161e8c01084a4800f001c42e8019000e0074024878306a60462024c817107a1c4c00785e30dae24e41a0850b0f3e0084046876280431c5445986ff0c92021433640198042007400c85bd12d61f04010801d003216f44b5840302be0ac43fa82c90fb5006600e80210092006426d8089087e01c4570815b0586159c11d88fe8113007416387c100ff0c1c4a3823b122501c620180c9060e136c21f899f15c203ac0a280d90ace15ac35b88ff03360aaa00cc7c5003a00641a985ee8033160c3df86030da21a9436b86230c5a194428286f70f6e003c3b88b55116613241668a8b059e1d4453582cb05a2023400c82290f1d012600e840300920c1c03882930eaa13e2038c0cf09f10126487801d08060abc02482cd0ea61da426a891680930ab4007801d02ce01c41bf87a300920b343b783530f2101c600e825b05c2192444787f710de242c4334021803a001c3fb8858803b243c010807f0f86003c00e82b70ed60ad43d38839109a1c8441280bf02ce0fb412d8b4105c21ecc0d6864f014601541c880710bcd01fe158801c80eb0adc3b24069962e0342031c5630b22164c0344061817e25f2010c01d001e0b2c16687f50042018c584800700c201d403f8b2909ba1f6c2418945013501fe003806100ea13742ca81070ae209ec15b81f703f6245c14f80a5144a02241f0807f01e602b411980bf02220aac2fd8231030a02740d2828e80eb1f5401185bd127d018e007801d05961fd416680950ee61f3c03180750fad018e007801d05961fd45848095059a008403185bd07f223543ed4095859a00845848063012a1654083857104f60adc052827b0ae22ca40578789144a0414167825f01da030c416880f0eba02fc5a088b30f66043c0d4864b08b2) (ReplayFast.packedGroup 6 0x643bb40858a3a099203fc287051e09ac05f85d880db01b43ab400381f6000a03cc5d715f901be1578756809b165c07e40479202167a018c0470062201a023c07910061004022c2e5101100c6074807f101a011403c880311121b4448286a512ae230c2628809091e1004073838100ea00c41798b43034a034c14a811f0ad6276a018c0e713360f4c1e7846d074e011c08e8031009a01ba022c0e900fe01e4401840101ce1c14139857113262ab4022844b010a050c404407f80f2200c07380bb01d101e6074807900fe022c2d68808811714ac402407f80fe021603a880880ff03a403f807980f2203203fc8070ffa01fc2c18659034a0a54556827513ad01fe07480df0eae02cc40382f9080a01e44068905086215f426289bf0a0a17aa03cc405120a0dd203ac56f097901b600f867b0da21142031c6570ce500d6135889c805315842b1859114e20d3c28f83d1001612ca00cc79514de28ca00bc5bd0045002e405800b100e01cc01a80170032035407086bf03960b1a00cc017101a160c03987af0032002c40380290eee02cc0d287030ffe1fe439a8087051e1ff431786350ba21b642e986d113de01fc49c89bf0e2a098412887570a1614ec20f88d102ae16ea00bc0190016201c014877700e61ebc01a80b3034a005c39a8087051e1ff431b8635120a253c2e9807f0eae03c447b80a9100a02941fc843d00c5005e00c800b100e00a4200801700ea12ac253806d0aed00660058807005201cc01a801901aa038435f81cb058e16f400b40198016201c014877700e61ebc05981a50e6a0a3c31b8635129e174c00c87fd00fe1d5c47b89c500f2203200cc0b300e61ebc0d2828f0ba21b44005880700320214406408787fa000c18e895c801700a43bb80730f5e00d405981a5091e078c005823b010e03a403a880d0992022a03ac45d087a271403a85b28117160c282860316c21fcc36840878f5e02cc078828f057e174440686d1111100a6014808b101500a6014880a80b72a3c0f94029805203ec0988808805300d435f80d900e61ebc05981a5051e17443688029101a0b1c0e98889100d00a640580350d7e021c0e9823b056a1f8440380b300e61ebc0d2828f0c7203643ab808b0052016a045c4d71011016e4bc80d90eae035439a87030ff2271416a816900b61ff41fe891d01130b4c3e44087901602cc03987af034a0a3c31c80350d7e03643ab80ab03d20b040148ae10b2a02cc03987af034a0a3c31c80d50e6a02ac04385b3007a2712043c4ab07960fe401e8804805310f40144081938a2224406407f806a069407080d90e6a1afc4f781cb14dd01e605980730f5e069414785d10da218dc4a780350dfe01fc402842b11ee169c39a850d01aa01e43ca407f80e61ebc05981a5051e174436887150c6a174c01a87030ffe1fe41fc8939137e14341b484130f2a072c35f80ab01aa02a41e58735094624144f7856d04c2094404388d105ae1f8203dc5bd01d101e60e586be80eb15642ad80e880e706940738073006a036c35f81cd039206640ce87950eee29bc40385090e6a202c26488090ade2d6429685430d76188c4f785f70ff901ce06d8acc80e323e40a6406d8aba10f41e5401b84ae006a035c5bb047a277201ec3eb08a61a7c34587fd1652186c1c6824f1012058c0b9806d07b201ac01e406d8ade1b9435586670e061fe42a68551081a16ec29689d506c60da40368337092a0164403865f0be501b626284c7129612e201ec4530d3e0fac3fe824f02d21d5c404861b08260e34594845d0cce03cc07c81090f9215bc01e88b906ca1ddc3d784cd00460cdc17983d101d6036435f406b901215bc22983eb0d1615ac1cd83d901e603e414f87c880532014074873502d21a7c014406980021e52033c807101a1e543f0851310ed019628986ac80bf201c3ca81b50eed01760f081cd05dd01264a381cd03c20bb2023c0e707f6048a020c3bf095900f626b81fd043d00ee28286cc806f0a3c31a88810c5e07ac1f6897d07ae0c8c194849c805f0dcc2944007800e21fa010c59f0a9612a200fc0c1067500761cf83b4803713240da820e801f053c0aa400781f218c2002c41b15190006000811b0002001c544800100361f0c007801d000e0014010801f0466218c0ba83eb08a60b2c3fa82b70ed602fc13e84df017e05d4183825b109e2d04325864f034a17f434d8947022e11a41028102803f0c1c21e83f7003e21cc1e9856b0aba0e9c1d28ac7096600d409d86c280430004010876b08ee001a014c41307d622d2010c001000e003c434801b0f8600f4544401b9412001e01480210002001400e8007060e21c4007801b10c605d42c182cb0fea00dc3b582b30f4e00ec3c584df07d6114c460841310e600bc1e9402180021f0c4388007001e006c4318175000a160c4268721104a00741f08453004223043b5841300821e2c2f1869f0dae1b94234853912710106183872309be10e402081c711e22c943744041860e233447f83d1090e23c201dc00f000221c400d88630f8600840ba884d0e4220942b481b100f100de000801b10c621c4010800e8053000400788710036218c16587f5055e1dac010c3eb15d1006e000801b00521f0a00dc01d00020014003801f060e0fdc00d80210f4e1e2c0e9894080530004003801d000a0fdc391886d128e)))) (q (q (ReplayFast.packedGroup 6 0x3b20aec0d70ff9055e284882313dd053e179811a826b14142c18134812b141426681850d46223c55f8a6b13fe280c04a814e81d7033c0754125807a15ea06ac055108d0036104831f01aa00f4006412180520462015c8890d961b5c368862d0d4a00aa08ec3a70239029604c815708c901be03787e08133119404c846280430fc421180c70372141401080a51315023e03c85b280c717c4440849d00c61522015c5830a1206d412b84c915622aec5398aa314d6016c24e8ac90aa2023c16a802b05ae27540908125083e16e42084125824a04a40ae41618002200a0afc0291651020e139804b0ad9008e011808280ab008c02a415d804621ea05bc023016d056e011817a82b3008c2f44157804605e20aac0230925053e01189f28297008c0f74121804604820a4c02308b1051e0118a4c8287008c2f2413d8046172a08bc001101616ac05d410f8002202a076c0011291039e15c8068812f188c2eb80530226045c079809713060a8206bc3fd0093033409e4035819600d4024830701ae043c1a1833d03ae0784073834480d72a1403540218a0a0082074c45d08910176238805c814310d402e408d88760172045c43f00b901e621e805c8083101402e403d87f2017201bc5bd00b900d61fb805c8053100c02e40078af216f4003402380021ffa00dc4e111ba03a2003c00100ba202c003801b011a201a00dc007101a010c405805d01d200da003c05d101603a40118007006a00a4403801b006f1ddc0788041002100a62c98591061a00a201ac05d01d2001c2ca87f5156600da003c05d101603a401180070fea00dc39a8089007a011440382bf0f2a00d400d863901da1dda01ec73507fa01043fe803d0c460afc008808a806f1d5c39a87f90e0602fc13582890c5e1b6416b86370d3605a42c783eb08a6290c4d1844f06c216144ea400781d2017440580230e6a00dc13d87c9056e1d5c05f8079000e11aa03cc3fd00f200f201bc2b7006e1d5c23580e90e6a02fc02e880b0046001c1fe803d019a18e445b828f017a050a003c0e90e6a01744058045100e02840df877707d602fc0b48007051e1f2431c80ed923a00f201bc05d101603a4011873507360e941f58453056e1d5c05f816901da00dc20983bd08ca011434f88070c720a3c0df846a806f114c39a82b50b661e540208045116200da076c3eb0eae02fc229816915fe03e43e484f7010a00dc1fe803d0c7203b45b98776806f0fac57f80f90f92011440380a1037e00dc3bb891d0ff905162b88088828706fc4034141821224ac06f41398cfa152c09c413f81ce0a52031c35f0606018c1ca413d815e15f209dc505026904e64408080826b10c4363801e8263019430e8798825f019430e4009874e002446640498092036c087405d80022012004c00900b9015e0048056821f0024087412d80120d6a095c00906a9048e0048af2823f0024178411d80120bba08dc0bd019e12c2056c455029e1192023c423098e0be428280ad0a9a154402340ab819a15ea03ac0750155024604880aa8093012405540ff81fe02aa08cc9e10155043e18c80aa821b04c4055400d801a02aa084c243015504160a380aa8207200405540fd825602aa07dc653015503d61c080aa81e30a8c05540ed83a202aa075c913015503964b580aa81bf0b9405540dd957202aa06cca0f0155035e4a380aa81ab235405540d383fe02aa068c1fd0155033e26780aa819b15bc05540cb89a202aa064c4bf0155030e25c80aa817b120c05540bb918e02aa057c4d5015502b617c83ef08462ddc10183b2803b135c055401388360072008cb170155002600980090022000435f40ab80022022054c6d50d36186a010c6d50d520082052c897131d01ae4ea806b0a85028e28689de80c30fd402c8060812b161c20b859e80e301c44f24025804a29fa032c88f0d4606d403240818a0a0c52013c80d0a1a160c2d086d70c4618e40d8825711de08cc38187f9050e0a3c4c6826d04de020401387c90b8a201c30a80a311a61ff426684d3136e0252051c80d036214342c185a10dae18e41438081100e188c12b820901d2008c2df8735010e07e2040c509099206c42a9826914521f2435586a50c721b44405808101431174074801a8103142440280811272203403f80dd0e69006e28484c904ae1cd438187f9014228a435086ab0d4a1b6431c86230d662afc451801b0366028c2a7826d04d2171430a8509099226dc4e840a38a1213240508a290d5606c439a863900fe028a050c509099206c42a9880b0142028e442880c8143202423e85090992095c39a81b1014218d42e985f113de006c3fe81ed140e27d2050c735036201fa04fc3d907ae03d411640918906255203ec0f505d5015607c80c704d219dc340863b0c72175c14c828b022604440078241012201f430c8054813b09ac5224085810a1e5202dc51504720d9c24e405584160642020c45d00460ff4404856f16521c142ba85bf00aa201c2418a0d0a3201044898973061e0f141e38ad50dda275a02ac45d00460ff459485750ffa16fc39a803d0c7a175c31c83e100fe202439a87030ffe06940dc81af0eee02743e4826901f20b6c16c829900aa016a04ec56f03fa092410e409b8a46146c4a440958f2a29bc0d8820e812709ac2c48abc811b11742df8a3080ab01540b981148117) (q (ReplayFast.packedGroup 6 0x143401c86d50d3629dc1f884230da219ec59e86d70c5a01bc2c480050ff21c0c3bb819f073a1fec1d980c505e6046c0d288ef046e0d9c03b404981b200ae06a80058286003440380050022017c01580c100e2050c01580c1100e001400887770992003428480af023204844dd83e1084a1f240c485fb15f900ae40387f90e06003400280110eee285c043880c800b201c0a1800d0ff21c0c0248a1700de0294406858900ce1b4433d86a500560fcc17c8081000a154405b402b8092285c403800d014a019c36a869b0da21a9433d86d70c5a203403785890a12050c3fc87030ffa00ac1f8842314ee2cf402b819f099206d40dd8a6b14e6016c2e080a680af012450b8807001a02940338143101a01bc3fe802b07e21b4436581eb0b121fe438187770ff6015c3e4804b84e6012a02bc39d014212040bc402b801a1fe4381802901e200ac3bb4049900e015c3fe80d90052012206ccadb0285015e0a183f301b216a402b880c80e301c43fe40d985f222fc55480371019035606680cf011215f2069c0bd019e033406480c301ba093429a84ed0609032e406850d0ffa0fcc1c680cb0d2a28b449080d301aa17fc3d740d583ae046c179806f0b122aba069c3f3018e042c0ba833103ae053a065c4230c4d02ce09b80e880e70af4039409f888a01ca01fc03f013d01fe000807e809b0e9c026401980020062056c4c9030102ae05e80ca80d3121403440a5855e01ca050c2710aad026e2868942813313343fe4069833601a203ac4b1052a0bcc05983ba80970344025829c80831ff4050880c8073108c2d34027806e048200bc027075600040208039002e00c40ba4039819a00e42bd4047833201ca020c04100ea02ac28280270b0605bc36a869b0da21a9433d86cb0db207ac0238423013605d41d580a501a6131405780fb01c61c2c4b781bb14d6114c1c980ad0b8a0262052c001020e0f841d680ad08a6065412280a481a703342be40418002203403a809b02ea000402080b980861dda055c0011019026e000803080f7062c039407580ea009c1d5814102e5009e0138001101a0584066807b1119022e0b287e0804f000401384011005009e2ce8001015600c440187af0172022c07088a7079a0f4c475855d05e6034c0b9830d0f261ddc013809b02460362069c00100621ebc28288890da21a9406984c913fd02e600080310f5e1c0c3fc858300e6037c403850511121b2c36b86d10db218e435280d30372132444d84a9168629ac06b85530aa20bcc3fe828d05ee0bf405980b907a6056c2e4841308ae104432082450252054c16e40d3800203d43bb40ab815616743f240b1811601ca020c04101e1028612b850d14810226014803d02be0422043c02b00dd01ce0008756804b055c012404d809a0a0c05881330e2101b61f6839d01a900360008073001a050c401818301ce01b44064073830601cc0be8001001a050c40681730fca021c21580d2810f039452487fc80e706143fa808700021fd40398273011101ce3fa814500e60a52043c001001a09dc073813f101a1f940a181450eae021c3bb891914ae05dc0b940878fca050c0438173007603943fe4087890e10ac10481430fca05a404387fd07ea01644ac84cd0d9a0e3434b817f0cc6214a039c0ef01b604aa00fc47d01010036039801f0002050c0c1880d0b0600343e488d715ca00f43ab813b02c1003600f8001001a00443bb400d803e00040c1880d052e0334092857b02c2003421882d300dd01ce00f80bb02e5015e2188138801b00a43fe816b001a05ca00fc1a7000201cc01b8143101a0b4c3e48ae50eae015c48486d10cf6007a02bc57104e600dc0b0805701b603bc050811f0ada068414e40d381ce1d5a039c0d3031a01ca069c00100e606940be8191032605cc073875702861ddc2648037101a14142c188890da21a942548b430aa20bcc06983e1007a2c2c40140d38b0601243fe865902c204741e74073955a01ca050c56b0142034c08e81910529034e2b58193052902862b5812d030a1fd408280738002022202bc5810ac615942b08001100600f40788777035205cc28284c900ae104c050808d0b3e2524368859709e61a943fa8187079e01cc06d80ef0d7e068c0698088830f159417983c91636127202bc0010ac615941e6805707961d8403981ad0356061c2cb80d313ad06b61a68049062506ae0c2859a835300f406f41a7830a1fd2034ca1b00d100be119802e8137026c0344019846600620c3c18700d1019e119806680bf08cc02f4123824601a20cfc23314dd067611985288337146c0344199857e01a20cbc52500d1064e0e480688323076c034418f83be01a20c6c1cf00d1062e1598068831321f435183b50aa228a20c3c48d13910616156806880c305a40304025804a01a20c1c2bb00d10606284882682ff13dc28684b302fb077403440cb83c2032c185417b8a9208fc2a0417981f21fb417541738002201a0abc1cb00d105560da84cb04ae0e340ab406b84d6294202ac0c708a60e741f880f9127609a402a846105b62bfc344868705160edc52a815513ee05cc2f886df092201aa0bbc03b0ff9050e01887348133091404c814282eb00043d7417189da030a0b7c4230b3d019603286b082d70f9409cc39d05f20ecc09c8b7682cf14240b2c2b500d103b604785910b26) (ReplayFast.packedGroup 6 0x1ebc0218010803b00140b0800f00120f3c1d283d30826004c3fe8007101a000c3d787f90e0602cc1c683e906ba0dcc07588070a0a131c01d85a70e6a1b4436986d501ea1a942f8869b0eee05ec0b684630372014200dc8070033033c0b880ea802f00140b0800f00120f3c1d283d30826004c3fe8007101a02c404f838d07d2252400c8069100e14142638016803300140b0800f00120f4c003880d0162004c20987fd0a1a02a42d340178a7a22b200ac7fd100e131c003880d0a0a005443b400f801e201c1798007101a004c3fe84c711120056003880d0a0a000c3d780090da21a944ff80108027001406b8160802303c43bb400f8012037a001c0030eee003600480f080070824018800502c2003426280990992000c403400d841200c40028161001e004440380cf017a000c006819f000e203428681430ffa010402c838d07ea1aec3f3862305e6278c4f74011801a067c003880d028600443fe805902610046007800502c2001c3f280e4801f00340cf8209000e20342868143000a0584007805900a6013c3fe8035100e017c2c180630da6180a007c00d033e0824003880d000a058400787fd006a201c02f812f042d003e007800d033e0824003880d063e04c44038b2901a5003e006819f02860024003880d122e02bc06787fd100e222402c80328013001c002816107c20ff4200803d0ffa1cd4066801101f21f240078777099a01640048175001a01040cf81010d6500260028161000e00f40078777101a00240498015100d0026003800502c200f4008800f0eee03cc066880d0fc2004c27b8505100e006400480eb0d7e0f1c0264013800a05842008735002203e4003803d001e1ddc07b8703002e004c1308158802700140b084010e6a0ff43fe8007007a003c3bb8059099a0e341f087e7002626c200bc00502c2100439a83fd0ffa001c01e800f0eee0164266838d07c2094400b87e700271aec1798623002500460028161007a001c00d8007101a0044403801d000a058401e83fd003e05d400680650081007e002816108021cd41fe87fd00b2001c4068011100e141400e80cd007a0e341f087f90e06024c0dc81f10fc202542fd861d0cc2044c08a8213066e00b405a816303da052c23987c8802300443bb80158032002400a86be801300140b0830f0012002c08d4019800a05841fe8b29019e03f43e480ff10550026002816108021cd41fe87fd007a001c187811b0012063c3d78041103e006200ac0cf019a00140b083fd165202f406180c9049a00541d380dd04fe13ba00ec00502c20ff401e80070132006e0078776802f005c40380cf019a00140b083fd165202f4061852d007a1ff41c68007101a05ec2a3810304a21dda00bc00502c200f41fe87fd071a001c40684c70a0a05ea004c00d019a0ff459480cf017a002407580c307a213b40174013800a0584200873507fa1ff402c84cd1352085c40381a5023500460028161000e00f4007c7e50021001e066801f0f5e001c0108807003e1ebc0028161003a02bc3bb87fd0372005c39a8013001e02140cb8437074a2b6401e8061008d003e0028161002e1cd400f87af0042201c00e8777037202bc3fe84c5001e00f403c8037011e03b42b1858100fe0f2c317863505e60dac36c85d3110201744f789ff089a14ec2dd400f815e1ff400e87770036005c39a8297003e1ebc0108807098a05943f0800f017e011a007c26b07ea01640dc828b0c5e18dc31a894f0c22174c00782d5022627c419a821307aa008c240809c80371f240028161019a006c057801d0eee008440380390ffa0b4c0aa808a8043033400f87af019e001a00fc00502c2007c0228117019a033c05e8009044a020c4eb401f803e1ddc02581270f91007e0668021003e201a010c00502ba058200fc14307da0034002816100360e3422980ad0d721a6c127816900e5006e01b8124802706c400c862100fd00160098807019e00143d780cd000e02ec06f87e50111004e01c801b0eee00143d781e70ffa004c282880d004e00143d780130a0a20340b387e10a1201ac0234013800a1ebc00d877703ce1ff406381b909921fe43818013101a007c254849d140629ac01385530aa20c0417f83f1051618bc31b863503d6253c44b85f1007e27c4550899d08be05ea00fc6ab0c7201fa009c01b0eee00143d7802103ce031c0dc84c90ff21c0c1f385c306020bfc009892505161f24133855304da1c242b884a90ce61a8435586a503d6175c04b86b3072a05ec0a4813d0222054449a401387ce079c06381b9099218bc31b863503d6225c44080130952051c03e815a8037007c00d87fd0056201c00287af0e0601b401c401f8f9200e42b8802b100e006c3fe82f9000a1ebc0638b29029a19f400e80d11102001c064801f1019006e01484e10056201c00287af0ff21c0c024880d00361cd402a87c90ae2001a024c029000a1ebc2ce87e511c217fc39a4029805200ac40380050f5e005c48e87350f92031c415804900f604d40b2880c809300143d781bf004e026c406402b805600e600b87348057137400287af019a001c40680df0bfe0222002c00d0286033400280cf017a00ac1f88049142e203428680390da2198c33d805703ae02444ba807506e209e413b819d0d7e13b405580c3062e032a02bc02b0286012450b880d001a))) (q (ReplayFast.packedGroup 2 0x74051809f004a01ec4a488070fc213942828589002a22b450a82f71675005e009800502c2003c00483cf1652004408e810d0eee0e941e98acf00061ebc003880d011a252400b8043100d005e06680188023004c0028161001e00241e78b29074a2b3c1e980cd002e007404689490036001c40680090006) (q (ReplayFast.packedGroup 1 0x1ebc00780090016046c403800d0171002600987fd001e001c4068009000a05843fc870307a60f3c20983a51652004408e810d0eee026400b838d07d2) (ReplayFast.packedGroup 0 0x878001000a0584003880d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2376024 : (runProg 6 (evenMask 217) (s2376024,get4 s2376024 0) p2376024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h31 h43 h51 h56 h58 h60 h63 h64 h92 h94 h96 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2376024 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4069 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,Z961,Z2265,Z3437⟩,⟨(R u71 Z322 71),(R u121 Z1279 121),(R u57 Z2497 57),Z3715⟩,⟨Z531,Z1732,Z2760,Z3908⟩,⟨Z795,(R u101 (R u71 Z1997 71) 101),Z3105,Z3989⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4093 u51 51),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1021 u92 92),Z2340,Z3512⟩,⟨(R u71 Z369 71),(R Z1391 u92 92),Z2570,Z3775⟩,⟨(R Z597 u92 92),Z1819,Z2797,(R Z3933 u60 60)⟩,⟨(R u65 Z853 65),(R u57 Z2074 57),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4118,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u31 (R u7 Z1146 7) 31),Z2371,Z3609⟩,⟨Z453,(R (R u94 Z1547 94) u96 96),Z2645,Z3837⟩,⟨(R Z677 u30 30),Z1867,(R (R u56 Z2880 56) u64 64),Z3951⟩,⟨Z884,Z2150,Z3317,(R Z4029 u51 51)⟩⟩,⟨⟨⟨Z178,(R Z4148 u51 51),Z178,Z178⟩,(R u56 Z1201 56),Z2439,Z3653⟩,⟨Z479,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2693,Z3884⟩,⟨Z764,(R u37 Z1907 37),(R u121 Z2939 121),Z3970⟩,⟨Z910,Z2223,Z3375,(R Z4050 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4074 u51 51) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,Z970,(R Z2271 u107 107),Z3452⟩,⟨Z334,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 Z2525 121),Z3721⟩,⟨Z551,Z1753,(R u56 Z2766 56),Z3914⟩,⟨(R Z805 u96 96),(R u56 Z2023 56),(R u57 Z3112 57),(R Z3994 u51 51)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4099,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1049 u5 5),Z2344,Z3528⟩,⟨(R u65 Z421 65),(R Z1472 u30 30),Z2583,Z3782⟩,⟨Z609,Z1828,(R Z2803 u120 120),Z3939⟩,⟨Z866,(R Z2112 u107 107),Z3187,Z4015⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4122 u51 51),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1165 71),Z2379,Z3615⟩,⟨Z457,(R u31 Z1554 31),(R u56 Z2660 56),Z3868⟩,⟨(R u94 Z694 94),(R u37 (R Z1888 u5 5) 37),(R (R u56 Z2885 56) u64 64),(R Z3957 u60 60)⟩,⟨Z895,Z2161,Z3322,(R Z4035 u96 96)⟩⟩,⟨⟨⟨Z184,(R Z4155 u60 60),Z184,Z184⟩,(R u57 Z1239 57),(R Z2460 u64 64),Z3661⟩,⟨Z483,(R u37 (R u1 Z1678 1) 37),(R u37 Z2706 37),Z3896⟩,⟨Z771,(R u37 Z1913 37),(R u121 Z2943 121),(R Z3975 u51 51)⟩,⟨Z915,(R u43 Z2228 43),Z3386,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4080,(R u65 Z25 65),(R u65 Z25 65)⟩,Z993,Z2299,Z3477⟩,⟨(R u7 Z339 7),(R u94 Z1319 94),Z2557,Z3756⟩,⟨(R Z569 u28 28),Z1760,Z2770,Z3920⟩,⟨(R u1 Z814 1),(R u56 Z2030 56),(R u121 Z3136 121),Z4000⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4105,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1072 u69 69),Z2348,Z3564⟩,⟨Z436,(R u94 Z1533 94),(R Z2591 u122 122),Z3827⟩,⟨Z631,Z1840,(R u63 (R u56 Z2815 56) 63),Z3943⟩,⟨Z875,Z2135,(R u94 Z3200 94),Z4020⟩⟩,⟨⟨⟨Z156,Z4128,Z156,Z156⟩,(R u56 Z1189 56),(R u63 Z2385 63),Z3619⟩,⟨Z467,(R u63 (R u31 Z1563 31) 63),Z2676,Z3876⟩,⟨(R u7 Z714 7),(R u101 Z1895 101),(R u57 Z2926 57),Z3962⟩,⟨Z902,(R Z2168 u122 122),Z3333,Z4039⟩⟩,⟨⟨⟨Z261,(R Z4165 u60 60),Z261,Z261⟩,(R u57 Z1248 57),Z2482,Z3689⟩,⟨Z487,(R u101 (R u65 Z1704 65) 101),(R u101 Z2742 101),Z3900⟩,⟨Z775,(R u101 Z1937 101),(R u121 Z3029 121),Z3981⟩,⟨Z922,Z2236,Z3397,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4086,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1000,Z2333,Z3505⟩,⟨(R u7 Z343 7),(R (R Z1365 u28 28) u59 59),(R Z2565 u58 58),Z3761⟩,⟨Z574,(R Z1788 u51 51),Z2784,Z3927⟩,⟨(R u65 Z840 65),(R Z2060 u120 120),(R u121 Z3150 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4111 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1102 u30 30),Z2362,Z3570⟩,⟨Z446,(R u94 Z1543 94),Z2641,Z3831⟩,⟨Z665,Z1845,(R u56 Z2862 56),Z3947⟩,⟨Z879,(R Z2142 u58 58),(R u63 (R u31 Z3231 31) 63),Z4024⟩⟩,⟨⟨⟨Z161,(R Z4135 u51 51),Z161,Z161⟩,Z1196,(R u63 (R u43 Z2401 43) 63),Z3641⟩,⟨Z473,(R u63 (R u31 Z1571 31) 63),Z2683,Z3880⟩,⟨(R u71 Z736 71),(R u101 Z1901 101),(R u121 Z2935 121),Z3966⟩,⟨Z906,(R (R u43 Z2193 43) u59 59),Z3341,Z4044⟩⟩,⟨⟨(R Z272 u5 5),(R u121 Z1271 121),Z2486,Z3708⟩,⟨(R u43 Z503 43),Z1726,(R u56 Z2754 56),Z3904⟩,⟨Z779,(R u37 (R u7 Z1971 7) 37),(R (R Z3100 u92 92) u122 122),Z3985⟩,⟨Z947,Z2261,Z3432,(R Z4065 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4070 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,Z964,Z2266,Z3439⟩,⟨(R u71 Z331 71),(R u121 Z1280 121),(R u121 Z2516 121),Z3716⟩,⟨(R Z541 u107 107),Z1734,Z2762,(R Z3909 u96 96)⟩,⟨Z797,(R u101 (R u71 Z1999 71) 101),(R u63 (R u57 Z3106 57) 63),Z3990⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4094 u51 51),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1022 u92 92),Z2341,Z3515⟩,⟨(R u1 Z395 1),(R (R Z1392 u92 92) u95 95),Z2577,Z3776⟩,⟨(R Z598 u92 92),Z1822,Z2798,(R Z3934 u60 60)⟩,⟨Z859,(R u57 (R u43 Z2076 43) 57),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4011⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4119,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1148 7),Z2372,Z3610⟩,⟨Z454,(R (R u94 Z1548 94) u96 96),Z2646,Z3854⟩,⟨(R Z678 u30 30),Z1868,(R (R u56 Z2881 56) u64 64),Z3953⟩,⟨Z887,Z2152,Z3318,(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z181,(R Z4150 u60 60),Z181,Z181⟩,(R u56 Z1202 56),(R Z2456 u64 64),Z3654⟩,⟨Z480,(R u37 (R u1 Z1666 1) 37),(R Z2696 u120 120),Z3885⟩,⟨Z765,(R u37 Z1910 37),(R u121 Z2940 121),Z3971⟩,⟨Z912,(R u43 Z2224 43),Z3382,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4076 u60 60) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,Z973,(R u37 Z2278 37),Z3456⟩,⟨(R u7 Z335 7),(R (R Z1312 u28 28) u58 58),(R u121 Z2529 121),Z3724⟩,⟨Z557,Z1754,(R u56 Z2767 56),Z3915⟩,⟨(R Z808 u96 96),(R u56 Z2025 56),(R u63 (R u57 Z3116 57) 63),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4100,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1050,Z2345,Z3531⟩,⟨(R u65 Z422 65),(R Z1499 u95 95),Z2586,Z3783⟩,⟨(R Z620 u5 5),Z1829,(R Z2805 u120 120),Z3940⟩,⟨Z868,Z2117,(R u94 Z3188 94),Z4017⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4123 u51 51),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1167 71),Z2380,Z3616⟩,⟨Z459,(R u63 (R u31 Z1557 31) 63),Z2663,Z3873⟩,⟨(R u94 Z697 94),(R u101 Z1889 101),(R u57 Z2923 57),Z3958⟩,⟨Z897,(R Z2164 u122 122),Z3325,Z4036⟩⟩,⟨⟨⟨Z187,Z4156,Z187,Z187⟩,(R u57 Z1242 57),(R Z2461 u64 64),Z3663⟩,⟨Z484,(R u101 (R u65 Z1692 65) 101),(R u37 Z2710 37),Z3897⟩,⟨Z772,(R u101 Z1932 101),(R u121 Z2944 121),(R Z3977 u60 60)⟩,⟨Z916,(R u43 Z2230 43),Z3388,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4082,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z994 u28 28),Z2329,Z3495⟩,⟨(R u7 Z340 7),(R u94 Z1331 94),Z2560,Z3758⟩,⟨(R Z570 u28 28),Z1761,Z2771,Z3921⟩,⟨(R u1 Z823 1),(R u56 Z2031 56),(R u121 Z3137 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4107,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,Z2349,Z3566⟩,⟨Z440,(R u94 Z1534 94),(R Z2592 u122 122),Z3828⟩,⟨Z644,Z1842,(R (R Z2853 u120 120) u127 127),Z3944⟩,⟨Z876,(R Z2138 u58 58),(R Z3205 u122 122),Z4021⟩⟩,⟨⟨⟨Z158,Z4129,Z158,Z158⟩,(R u56 Z1191 56),(R u63 (R u43 Z2388 43) 63),Z3620⟩,⟨Z469,(R u63 (R u31 Z1566 31) 63),Z2677,Z3877⟩,⟨(R u31 (R u7 Z719 7) 31),(R u101 Z1896 101),(R u57 Z2927 57),Z3963⟩,⟨Z903,(R Z2169 u122 122),Z3335,Z4040⟩⟩,⟨⟨Z264,(R u121 Z1265 121),Z2483,Z3691⟩,⟨Z493,Z1712,(R u101 Z2746 101),Z3901⟩,⟨Z776,(R u101 Z1939 101),(R u121 Z3040 121),Z3982⟩,⟨(R Z940 u51 51),Z2238,Z3412,(R Z4060 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4089,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1006,Z2335,Z3508⟩,⟨(R u7 Z344 7),(R (R Z1388 u92 92) u95 95),(R Z2566 u58 58),Z3762⟩,⟨Z576,(R Z1813 u107 107),Z2786,Z3928⟩,⟨(R u65 Z843 65),Z2064,(R Z3155 u127 127),Z4006⟩⟩,⟨⟨⟨Z88,Z4112,Z88,Z88⟩,(R u94 Z1120 94),Z2366,Z3572⟩,⟨Z450,(R u94 Z1544 94),Z2642,Z3832⟩,⟨Z667,Z1853,(R u56 Z2863 56),Z3948⟩,⟨Z880,(R Z2143 u58 58),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4025⟩⟩,⟨⟨⟨Z162,(R Z4137 u60 60),Z162,Z162⟩,(R u56 Z1197 56),(R (R Z2434 u107 107) u127 127),Z3644⟩,⟨Z476,(R u63 (R u31 Z1572 31) 63),Z2687,Z3881⟩,⟨(R u71 Z742 71),(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121),Z3967⟩,⟨Z907,(R (R u43 Z2194 43) u59 59),Z3351,(R Z4045 u51 51)⟩⟩,⟨⟨Z290,(R u121 Z1274 121),Z2487,Z3710⟩,⟨Z514,Z1727,(R u56 Z2755 56),Z3905⟩,⟨Z780,(R u37 (R u7 Z1973 7) 37),(R (R Z3101 u92 92) u122 122),Z3986⟩,⟨Z948,Z2262,Z3433,(R Z4066 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4072 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,Z966,Z2268,Z3443⟩,⟨(R u71 Z332 71),Z1288,(R u121 Z2519 121),Z3718⟩,⟨(R Z545 u107 107),Z1735,(R u56 Z2764 56),(R Z3910 u96 96)⟩,⟨Z799,(R u101 (R u71 Z2000 71) 101),(R u57 Z3110 57),Z3992⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4097 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1023,Z2342,Z3519⟩,⟨(R u1 Z398 1),(R Z1393 u95 95),Z2579,Z3778⟩,⟨Z605,Z1823,Z2799,Z3935⟩,⟨Z864,(R u121 Z2096 121),(R (R Z3183 u30 30) u58 58),(R Z4012 u51 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4120,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u31 (R u7 Z1149 7) 31),Z2373,Z3613⟩,⟨Z455,(R (R u94 Z1550 94) u96 96),Z2647,Z3861⟩,⟨(R u94 Z684 94),Z1869,(R (R u56 Z2883 56) u64 64),Z3954⟩,⟨Z892,Z2154,Z3319,Z4032⟩⟩,⟨⟨⟨Z182,Z4151,Z182,Z182⟩,(R (R Z1232 u96 96) u120 120),(R Z2458 u64 64),Z3658⟩,⟨Z481,(R u37 (R u1 Z1672 1) 37),Z2700,Z3886⟩,⟨Z768,(R u37 Z1911 37),(R u121 Z2941 121),Z3973⟩,⟨Z913,(R u43 Z2225 43),Z3384,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4077 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z991 u28 28),(R u37 Z2281 37),Z3458⟩,⟨(R u7 Z336 7),(R (R Z1313 u30 30) u58 58),(R u121 Z2532 121),Z3733⟩,⟨Z564,Z1755,(R u56 Z2768 56),Z3916⟩,⟨(R Z809 u96 96),(R u56 Z2028 56),(R u63 (R u57 Z3117 57) 63),Z3997⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4103,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1056,Z2346,Z3534⟩,⟨(R u65 Z424 65),(R u94 Z1531 94),(R Z2588 u122 122),Z3823⟩,⟨(R Z625 u5 5),Z1831,Z2806,Z3941⟩,⟨Z869,Z2126,Z3198,Z4018⟩⟩,⟨⟨⟨Z141,(R Z4126 u60 60),Z141,Z141⟩,(R u71 Z1174 71),Z2382,Z3617⟩,⟨Z460,(R u63 (R u31 Z1560 31) 63),(R u56 Z2666 56),Z3874⟩,⟨Z700,(R u101 Z1891 101),(R u57 Z2924 57),Z3960⟩,⟨Z899,(R Z2166 u122 122),Z3327,Z4037⟩⟩,⟨⟨⟨Z188,(R (R Z4159 u51 51) u60 60),Z188,Z188⟩,(R u57 Z1244 57),Z2477,Z3665⟩,⟨Z485,(R u101 (R u65 Z1698 65) 101),(R u101 Z2729 101),Z3898⟩,⟨Z773,(R u101 Z1934 101),(R (R u121 Z2945 121) u122 122),Z3978⟩,⟨Z917,(R u43 Z2232 43),Z3390,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z995 u28 28),Z2330,Z3500⟩,⟨(R u7 Z341 7),(R (R Z1338 u92 92) u122 122),(R Z2562 u58 58),Z3759⟩,⟨(R Z571 u28 28),Z1763,Z2772,Z3922⟩,⟨(R u1 Z827 1),Z2033,(R u121 Z3138 121),(R Z4002 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4108,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1097 u30 30),Z2356,Z3568⟩,⟨Z443,(R u94 Z1535 94),(R Z2593 u122 122),Z3829⟩,⟨(R Z647 u69 69),Z1843,(R (R Z2856 u120 120) u127 127),(R Z3945 u96 96)⟩,⟨Z877,(R Z2140 u58 58),(R u63 (R u31 Z3226 31) 63),Z4022⟩⟩,⟨⟨⟨Z159,Z4133,Z159,Z159⟩,Z1193,(R u63 Z2392 63),Z3632⟩,⟨Z470,(R u63 (R u31 Z1568 31) 63),Z2681,Z3878⟩,⟨(R u31 (R u7 Z722 7) 31),(R u101 Z1898 101),(R u57 Z2928 57),Z3964⟩,⟨Z904,(R u43 Z2185 43),Z3337,Z4041⟩⟩,⟨⟨Z267,(R u121 Z1268 121),Z2484,Z3696⟩,⟨(R u43 Z497 43),Z1723,Z2748,Z3902⟩,⟨Z777,Z1958,Z3095,Z3983⟩,⟨(R Z943 u51 51),Z2241,Z3425,(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4091,Z35,Z35⟩,(R Z1018 u92 92),Z2336,Z3509⟩,⟨Z360,(R (R Z1389 u92 92) u95 95),(R Z2567 u58 58),Z3763⟩,⟨(R Z595 u92 92),(R Z1817 u107 107),Z2788,(R Z3929 u51 51)⟩,⟨(R u65 Z847 65),(R u57 (R u43 Z2067 43) 57),Z3158,Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4114,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u31 (R u7 Z1137 7) 31),Z2367,Z3579⟩,⟨Z451,(R u94 Z1545 94),Z2643,Z3833⟩,⟨Z670,Z1865,(R u56 Z2869 56),Z3949⟩,⟨Z881,Z2144,Z3302,Z4027⟩⟩,⟨⟨⟨Z163,Z4138,Z163,Z163⟩,Z1199,Z2435,Z3645⟩,⟨Z477,(R u31 Z1574 31),Z2688,Z3882⟩,⟨Z758,Z1905,(R u121 Z2937 121),Z3968⟩,⟨Z908,(R (R u43 Z2195 43) u59 59),Z3353,(R Z4047 u60 60)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 Z1276 121),Z2488,Z3712⟩,⟨Z522,Z1728,(R u56 Z2757 56),Z3906⟩,⟨Z788,(R u37 (R u7 Z1974 7) 37),(R (R Z3102 u92 92) u122 122),Z3987⟩,⟨Z952,Z2263,Z3434,(R Z4067 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4073 u96 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z969,Z2269,Z3445⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 Z2523 121),Z3719⟩,⟨Z546,Z1752,(R u56 Z2765 56),Z3912⟩,⟨Z802,Z2011,(R u57 Z3111 57),Z3993⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4098 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1028,Z2343,Z3521⟩,⟨(R u1 Z401 1),Z1447,Z2580,Z3780⟩,⟨Z606,Z1825,(R Z2801 u120 120),Z3936⟩,⟨Z865,(R u121 Z2100 121),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4121,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1161 71),Z2374,Z3614⟩,⟨Z456,(R (R u94 Z1552 94) u96 96),(R u56 Z2659 56),Z3866⟩,⟨(R u94 Z690 94),Z1870,(R (R u56 Z2884 56) u64 64),(R Z3955 u51 51)⟩,⟨Z894,Z2158,Z3321,Z4034⟩⟩,⟨⟨⟨Z183,(R Z4153 u51 51),Z183,Z183⟩,Z1235,(R Z2459 u64 64),Z3660⟩,⟨Z482,(R u37 (R u1 Z1677 1) 37),(R u37 Z2703 37),Z3895⟩,⟨Z770,(R u37 Z1912 37),(R u121 Z2942 121),Z3974⟩,⟨Z914,(R u43 Z2227 43),Z3385,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4079,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z992 u28 28),(R u37 Z2285 37),Z3469⟩,⟨(R u7 Z338 7),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2541,Z3741⟩,⟨(R Z567 u28 28),Z1758,(R u56 Z2769 56),Z3918⟩,⟨Z811,Z2029,(R u63 (R u57 Z3118 57) 63),Z3999⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4104,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1058,Z2347,Z3563⟩,⟨(R u65 Z431 65),(R u94 Z1532 94),(R Z2589 u122 122),Z3826⟩,⟨Z628,Z1836,(R u63 (R u56 Z2808 56) 63),Z3942⟩,⟨Z873,Z2130,(R u94 Z3199 94),(R Z4019 u96 96)⟩⟩,⟨⟨⟨Z155,(R Z4127 u60 60),Z155,Z155⟩,Z1182,(R u43 Z2383 43),Z3618⟩,⟨Z462,(R u63 (R u31 Z1562 31) 63),Z2675,Z3875⟩,⟨(R u31 (R u7 Z713 7) 31),(R u101 Z1892 101),(R u57 Z2925 57),Z3961⟩,⟨Z901,(R Z2167 u122 122),Z3328,Z4038⟩⟩,⟨⟨⟨Z190,(R Z4160 u51 51),Z190,Z190⟩,(R u57 Z1245 57),Z2481,Z3670⟩,⟨Z486,(R u101 (R u65 Z1703 65) 101),(R u101 Z2740 101),Z3899⟩,⟨Z774,(R u101 Z1936 101),(R u121 Z3027 121),Z3980⟩,⟨Z919,Z2234,Z3395,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4085,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z996 u28 28),Z2332,Z3501⟩,⟨(R u7 Z342 7),Z1341,(R Z2563 u58 58),Z3760⟩,⟨(R Z572 u28 28),Z1765,Z2773,Z3925⟩,⟨Z833,Z2048,(R u121 Z3149 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4109 u51 51),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1098 u30 30),Z2361,Z3569⟩,⟨Z444,(R u94 Z1536 94),Z2624,Z3830⟩,⟨Z652,Z1844,(R u56 Z2860 56),Z3946⟩,⟨Z878,(R Z2141 u58 58),(R u63 (R u31 Z3227 31) 63),Z4023⟩⟩,⟨⟨⟨Z160,Z4134,Z160,Z160⟩,(R u56 Z1195 56),(R u63 (R u43 Z2394 43) 63),Z3635⟩,⟨Z472,(R u63 (R u31 Z1569 31) 63),Z2682,Z3879⟩,⟨(R u31 (R u7 Z725 7) 31),(R u101 Z1899 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3965 u96 96)⟩,⟨Z905,(R (R u43 Z2191 43) u59 59),Z3339,Z4043⟩⟩,⟨⟨(R Z269 u5 5),(R u121 Z1270 121),Z2485,Z3707⟩,⟨(R u43 Z500 43),Z1724,Z2753,Z3903⟩,⟨Z778,(R u37 (R u7 Z1962 7) 37),(R Z3099 u122 122),(R Z3984 u96 96)⟩,⟨Z945,Z2260,Z3430,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4092,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1020 u92 92),Z2339,Z3510⟩,⟨(R u71 Z367 71),(R (R Z1390 u92 92) u95 95),Z2568,Z3764⟩,⟨(R Z596 u92 92),Z1818,Z2796,(R Z3930 u51 51)⟩,⟨(R u65 Z849 65),(R u57 Z2070 57),(R (R Z3179 u58 58) u64 64),Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4115,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1139 7),Z2368,Z3589⟩,⟨Z452,(R u94 Z1546 94),Z2644,Z3835⟩,⟨(R Z673 u30 30),Z1866,(R u56 Z2875 56),Z3950⟩,⟨Z882,Z2145,(R (R (R Z3314 u96 96) u120 120) u127 127),Z4028⟩⟩,⟨⟨⟨Z164,Z4147,Z164,Z164⟩,(R u56 Z1200 56),Z2437,Z3651⟩,⟨Z478,(R u31 Z1614 31),Z2689,Z3883⟩,⟨Z761,(R u37 Z1906 37),(R u121 Z2938 121),Z3969⟩,⟨Z909,(R (R u43 Z2196 43) u59 59),Z3372,Z4048⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1277 121),(R u57 Z2493 57),Z3713⟩,⟨Z525,Z1729,Z2758,Z3907⟩,⟨Z791,(R u101 (R u71 Z1988 71) 101),(R (R Z3104 u92 92) u122 122),Z3988⟩,⟨Z958,Z2264,Z3436,(R Z4068 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2376024 ok2376024)
