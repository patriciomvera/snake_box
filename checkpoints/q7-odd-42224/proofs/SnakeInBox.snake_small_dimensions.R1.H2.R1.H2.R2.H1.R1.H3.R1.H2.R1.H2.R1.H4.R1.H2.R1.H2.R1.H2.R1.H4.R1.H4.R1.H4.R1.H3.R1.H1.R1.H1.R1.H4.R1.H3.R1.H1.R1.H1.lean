import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2459455 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 688195) (lf 286725) (lf 286725)) (lf 7449468967) (lf 6241869851) (lf 1711436586065690716)) (node (lf 14027071633) (lf 11437512780695877238806) (lf 130307766132901) (lf 3293455)) (node (lf 846764701413228684) (lf 140200551866527) (lf 110016382146554406048989228) (lf 3178845)) (node (lf 15369412773) (lf 7315529805) (lf 974947) (lf 14362402902))) (node (node (node (lf 4630683653) (lf 16913129596) (lf 4630683653) (lf 4630683653)) (lf 62126769446929) (lf 68725718556749) (lf 14093884496544902529086)) (node (lf 29139004465171) (lf 9224227824150620029082) (lf 9076870068535266394310) (lf 3227941)) (node (lf 12819095707) (lf 9445602264933595480224) (lf 139104127393965) (lf 3309933)) (node (lf 8486322024707295297670) (lf 1712335) (lf 2023635) (lf 14362001432))) (node (node (lf 1237127) (lf 16174817457) (lf 9371950412022486253726) (lf 141304359002353)) (node (lf 47832447000599) (lf 106115557073053) (lf 15638257893) (lf 3424565)) (node (lf 106113677910173) (lf 112713432342661) (lf 140203907735783) (lf 3408249)) (node (lf 837765199746654370) (lf 14698602707) (lf 974903) (lf 13087703092))) (node (node (lf 385041) (lf 12282388643) (lf 6913024035) (lf 3252619)) (node (lf 10404369013426501148690) (lf 69823350956079) (lf 16040943787) (lf 3473729)) (node (lf 55528357404707) (lf 8560226109437932765320) (lf 13577312605488510992464) (lf 3408255)) (node (lf 130303739076749) (lf 1108007568553853078) (lf 8389615707) (lf 105565599039546)))) (node (node (node (node (lf 1204357) (lf 15436636262) (lf 1204357) (lf 1204357)) (lf 11745452199) (lf 16846151899) (lf 141304224768189)) (node (lf 1812111379) (lf 1581239) (lf 9003056068993060733092) (lf 3277079)) (node (lf 2214846491) (lf 9371810785588483047582) (lf 139104127639781) (lf 3277151)) (node (lf 125905692565637) (lf 7315628109) (lf 1007667) (lf 10469212184))) (node (node (node (lf 11074084997) (lf 15435874388) (lf 11074084997) (lf 11074084997)) (lf 106114751783085) (lf 105180088500219139439820828) (lf 115457101795695841518534718)) (node (lf 29138736029701) (lf 106115557187765) (lf 9076870068535266164902) (lf 3326247)) (node (lf 8191210140627843104918) (lf 811075) (lf 1957999) (lf 3285391)) (node (lf 11879637129) (lf 1712209) (lf 2056371) (lf 16107044888))) (node (node (lf 13490004101) (lf 3691421747) (lf 53332555735073) (lf 141304358772929)) (node (lf 84023517546408279781031942) (lf 139100905971885) (lf 132506789388489) (lf 3359031)) (node (lf 123705863938193) (lf 1026932878448541828) (lf 140203773485231) (lf 3539321)) (node (lf 1417261) (lf 6241820741) (lf 7986798647) (lf 117659824472116))) (node (node (lf 927837191354318982) (lf 6863008549520194945170) (lf 15772475619) (lf 3326211)) (node (lf 120409073901723) (lf 69823216705567) (lf 68727060930667) (lf 3227973)) (node (lf 55528357404677) (lf 876635) (lf 13577312604388730732592) (lf 1105944)) (node (lf 8707709976289488486540) (lf 794711) (lf 8523833403) (lf 12482936890)))) (node (node (node (node (lf 1335431) (lf 13422461000) (lf 1335431) (lf 1335431)) (lf 16040452263) (lf 1126021967331868826) (lf 1153060609606975676)) (node (lf 10403094675) (lf 11585104751532957909034) (lf 61029942616103) (lf 3326235)) (node (lf 2080595991) (lf 1441187619047604256) (lf 132507057823949) (lf 3514795)) (node (lf 10846928735012479320070) (lf 15906480325) (lf 13651140118577370775602) (lf 12482723864))) (node (node (node (lf 11074183301) (lf 126458199326806) (lf 11074183301) (lf 11074183301)) (lf 132504104607919) (lf 140202833862875) (lf 140204310257855)) (node (lf 46732801122309) (lf 103916399665325) (lf 7584161895) (lf 3309867)) (node (lf 53330676293663) (lf 1859779) (lf 62129856897071) (lf 3441009)) (node (lf 1044931881714614408) (lf 132506252353741) (lf 16980549861) (lf 109961632350236))) (node (node (lf 95117487743109) (lf 3959873587) (lf 123709957996704) (lf 141303419248833)) (node (lf 819742003734659206) (lf 1564735) (lf 1925227) (lf 3359035)) (node (lf 2617548835) (lf 7896134315035445444742) (lf 9372022478413690945710) (lf 3391869)) (node (lf 11068532859376786292772) (lf 1761367) (lf 17114783927) (lf 109963377180726))) (node (node (lf 3288473609) (lf 169328347856916) (lf 57731139264549) (lf 3490053)) (node (lf 1286173) (lf 140200686117051) (lf 62129722662989) (lf 3260747)) (node (lf 12148056227) (lf 1925325) (lf 141303419347177) (lf 12214919222)) (node (lf 3288719403) (lf 696393) (lf 16980599003) (lf 13893107776)))) (node (node (node (node (lf 873787397950718084) (lf 688207) (lf 873787397950718084) (lf 873787397950718084)) (lf 35737416622125) (lf 68725718605853) (lf 2089087)) (node (lf 14161207443) (lf 105015911211163) (lf 108203214782563847118569510) (lf 3244321)) (node (lf 10805829787) (lf 175926222913568) (lf 132507057627309) (lf 3539301)) (node (lf 12282355879) (lf 663631) (lf 2007251) (lf 13422362648))) (node (node (lf 188423) (lf 106114751766673) (lf 140202833862815) (lf 9445881521099733975230)) (node (lf 85771907383428) (lf 139100906021037) (lf 7584161865) (lf 3178801)) (node (lf 35736342700049) (lf 55530236715013) (lf 110621361574202983892762670) (lf 3391859)) (node (lf 102816082665643) (lf 132505178546321) (lf 2023543) (lf 13087637548))) (node (node (lf 112711552966797) (lf 12550840499) (lf 140752589553824) (lf 1157563658807279808)) (node (lf 2214797333) (lf 69823350956091) (lf 16040960235) (lf 3350935)) (node (lf 11476983971) (lf 114912455614661) (lf 62129856913457) (lf 3506557)) (node (lf 130304007577771) (lf 1108007568553951430) (lf 25233899624) (lf 125356540198966))) (node (node (lf 10805715085) (lf 1499191) (lf 13134568226422340206660) (lf 3162383)) (node (lf 88521223397517) (lf 105015911309487) (lf 62129722466349) (lf 3342675)) (node (lf 12148121765) (lf 1053962173398220994) (lf 9445818464107209818288) (lf 13422878792)) (node (lf 3154468903) (lf 598041) (lf 17114816699) (lf 131954281152576))))) (node (node (node (node (node (lf 286739) (lf 1597524) (lf 286739) (lf 286739)) (lf 7449600047) (lf 6376087635) (lf 208915598884972)) (node (lf 14027202705) (lf 11437512784544503480342) (lf 9003074085041039229124) (lf 3326223)) (node (lf 846763051944411276) (lf 140200551833775) (lf 132507057873125) (lf 3277149)) (node (lf 15369281669) (lf 6241755205) (lf 974899) (lf 15301927012))) (node (node (node (lf 4630814725) (lf 14362001492) (lf 4630814725) (lf 4630814725)) (lf 11215908654132681342992) (lf 51132995575837) (lf 14093884496544902398014)) (node (lf 46732801122323) (lf 9224227824150619963546) (lf 9076870068535266394278) (lf 3211559)) (node (lf 14966579355) (lf 565315) (lf 9298240007368016167116) (lf 3342701)) (node (lf 11879637157) (lf 1695943) (lf 2023603) (lf 15033171992))) (node (node (lf 1368199) (lf 16174686353) (lf 1843297) (lf 141304359002337)) (node (lf 47832446984211) (lf 139101174472877) (lf 132506789404873) (lf 3473717)) (node (lf 123705863954589) (lf 125907571875973) (lf 132507192058031) (lf 3424633)) (node (lf 1053937981860438178) (lf 14430134419) (lf 8523800679) (lf 109963242962996))) (node (node (lf 9961593105864873607174) (lf 12282388627) (lf 15504023779) (lf 3285391)) (node (lf 102815008792731) (lf 69823350956063) (lf 9224444023324234498218) (lf 3522881)) (node (lf 55528894275619) (lf 1044949476249747592) (lf 13577312605488510992432) (lf 3441023)) (node (lf 6936768500368374268044) (lf 9076798001593970114710) (lf 8389615675) (lf 13087752250)))) (node (node (node (node (lf 1335429) (lf 16107724912) (lf 1335429) (lf 1335429)) (lf 12819226795) (lf 14967070875) (lf 139105067180221)) (node (lf 5570207763) (lf 1581237) (lf 9003074083391570215076) (lf 3293463)) (node (lf 2214846487) (lf 9371806279240076607646) (lf 130307900350637) (lf 3293535)) (node (lf 125906229436549) (lf 6241755149) (lf 811091) (lf 11543085080))) (node (node (node (lf 13221568645) (lf 16107044948) (lf 13221568645) (lf 13221568645)) (lf 132503030849709) (lf 1826911) (lf 141304358985967)) (node (lf 46732801155093) (lf 106115557187757) (lf 9076870067985174806694) (lf 3162411)) (node (lf 1318945) (lf 1614019) (lf 62129856929895) (lf 3309935)) (node (lf 1908903) (lf 62128917192781) (lf 1859795) (lf 16912449560))) (node (node (lf 13490069641) (lf 3959857203) (lf 141302345490641) (lf 141304224686305)) (node (lf 118208171532435) (lf 139100905971869) (lf 16175145189) (lf 3408183)) (node (lf 123708011454621) (lf 1630279) (lf 140203773452463) (lf 3187075)) (node (lf 26941055131685) (lf 6241820693) (lf 7986667575) (lf 105565330604086))) (node (node (lf 1187857) (lf 1482805) (lf 15504007331) (lf 3350935)) (node (lf 120409073868947) (lf 69823216672799) (lf 68726792478821) (lf 3227975)) (node (lf 55528894275589) (lf 12175328519692063703106) (lf 141303419363565) (lf 11543830572)) (node (lf 8707709974640019669132) (lf 712777) (lf 8255266875) (lf 117660227125306)))) (node (node (node (node (lf 1335443) (lf 117661166649416) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 68725987057755) (lf 1153060609606910140)) (node (lf 14161191059) (lf 11585104751532957909018) (lf 108203214782563847118798918) (lf 3522845)) (node (lf 6375596059) (lf 175926223028272) (lf 132507057823917) (lf 3391845)) (node (lf 10847144907794593103878) (lf 13758931085) (lf 2023669) (lf 12885426200))) (node (node (node (lf 13221666949) (lf 131955757547606) (lf 13221666949) (lf 13221666949)) (lf 12953460909) (lf 123710025195679) (lf 140203773386943)) (node (lf 83418980732527781374738436) (lf 103916399665309) (lf 7047274569) (lf 3391789)) (node (lf 35736342732825) (lf 1613893) (lf 69826572574767) (lf 3457393)) (node (lf 1400875) (lf 132505178579089) (lf 16980549813) (lf 10469670940))) (node (node (lf 95118293082253) (lf 3691405347) (lf 140752589668512) (lf 1157564759124345024)) (node (lf 18143619768341) (lf 35738356244535) (lf 7449976939) (lf 3391803)) (node (lf 2885984291) (lf 8486430125394151096454) (lf 1974385) (lf 3416479)) (node (lf 11068532859376786292748) (lf 6376054807) (lf 16577781975) (lf 13893025846))) (node (node (lf 3288604689) (lf 1387137825643986964) (lf 59930162520101) (lf 3514795)) (node (lf 18143888236565) (lf 140200686117047) (lf 62129722662957) (lf 3293515)) (node (lf 15369281699) (lf 1794243) (lf 9445818464107210014928) (lf 12483354682)) (node (lf 3288719399) (lf 696345) (lf 16980598971) (lf 12885590080)))) (node (node (node (node (lf 2483101701) (lf 1695828) (lf 2483101701) (lf 2483101701)) (lf 62126769446959) (lf 68725987057749) (lf 69827243663455)) (node (lf 14161240211) (lf 138001260044443) (lf 128108608643271) (lf 3277089)) (node (lf 12819112095) (lf 12953575613) (lf 139104127590605) (lf 3359079)) (node (lf 15503581351) (lf 647239) (lf 2007219) (lf 647192))) (node (node (lf 319495) (lf 132504104607917) (lf 140202699612375) (lf 9445881521099197104318)) (node (lf 98966046916740) (lf 139100906021021) (lf 13282160193960349040712) (lf 3326257)) (node (lf 53330676293657) (lf 55531042086981) (lf 132507192090855) (lf 3424627)) (node (lf 102815948431523) (lf 132506252353681) (lf 1040503) (lf 11543412780))) (node (node (lf 918820095555379332) (lf 12148170915) (lf 6913040483) (lf 3162371)) (node (lf 10330320810210796666888) (lf 35738356211759) (lf 15906726115) (lf 3375425)) (node (lf 8338730055520019054755) (lf 110514274869385) (lf 62129856716849) (lf 3539325)) (node (lf 95119232770189) (lf 999917328870719638) (lf 2056315) (lf 126456051843126))) (node (node (lf 14026940557) (lf 11437260579116744491030) (lf 13134568226422340206628) (lf 3211535)) (node (lf 103914654638235) (lf 105015911309471) (lf 68726792429645) (lf 3391829)) (node (lf 11611185285) (lf 1679437) (lf 9445818464106941382832) (lf 1695879)) (node (lf 4228243499) (lf 1794139) (lf 16846250171) (lf 138551351017536))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362894422) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 6376087579) (lf 208915598884956)) (node (lf 7674638256168252833928) (lf 9076653868811560468630) (lf 9003074085041039229092) (lf 3178773)) (node (lf 846764701413179532) (lf 140200551833759) (lf 139104396091627) (lf 3211615)) (node (lf 99517413499013) (lf 7315497029) (lf 1007715) (lf 16107233392))) (node (node (node (lf 78582687194285503361908741) (lf 15033172052) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11216124826914795126800) (lf 68725718556701) (lf 14093884496544365527102)) (node (lf 29139004497941) (lf 9224218816401005428890) (lf 8781695141208057757862) (lf 3227943)) (node (lf 12819095703) (lf 581699) (lf 8855504637150434525356) (lf 3211631)) (node (lf 11208532105) (lf 1827023) (lf 2056419) (lf 15301640216))) (node (node (lf 1630343) (lf 132504104607889) (lf 6510338141) (lf 141304358904033)) (node (lf 47832447049751) (lf 139101174472861) (lf 16175145191) (lf 3506485)) (node (lf 123708011454623) (lf 125907840311429) (lf 140203907735727) (lf 3449251)) (node (lf 1053944579064430763) (lf 14698569875) (lf 8523800663) (lf 13893009460))) (node (node (lf 1302673) (lf 12550824099) (lf 15772459235) (lf 3293443)) (node (lf 102814874558611) (lf 69823216705591) (lf 1941613) (lf 3547567)) (node (lf 29140078338053) (lf 745549) (lf 13577312605488510795824) (lf 3539327)) (node (lf 8707709976289488486564) (lf 712789) (lf 8523833451) (lf 109963645616186)))) (node (node (node (node (lf 1597573) (lf 16913031292) (lf 1597573) (lf 1597573)) (lf 16040452267) (lf 14698569883) (lf 1153060609606975724)) (node (lf 1812127763) (lf 12886393012) (lf 9003074085041038983332) (lf 3522841)) (node (lf 4228128799) (lf 1581121) (lf 139104127639725) (lf 3318163)) (node (lf 1368103) (lf 14027432133) (lf 811059) (lf 12080021528))) (node (node (node (lf 10000375941) (lf 16912449620) (lf 10000375941) (lf 10000375941)) (lf 12953460911) (lf 105784551419033653416149022) (lf 141304358887647)) (node (lf 29139004465157) (lf 106115557187741) (lf 1908841) (lf 3195179)) (node (lf 35736342749213) (lf 1630403) (lf 69826572574827) (lf 3342703)) (node (lf 1908901) (lf 101553310987325458780586000) (lf 1859763) (lf 17046683672))) (node (node (lf 42334217805837) (lf 3557187619) (lf 141302345490593) (lf 141304224686273)) (node (lf 118209782145171) (lf 139100905906333) (lf 15638241481) (lf 3424567)) (node (lf 123708011454609) (lf 98530627489893313900199942) (lf 8855513644349823500462) (lf 3219847)) (node (lf 59926672416811) (lf 5704818709) (lf 17114783975) (lf 12214362166))) (node (node (lf 2214731789) (lf 29140480991253) (lf 15772442787) (lf 3416479)) (node (lf 981871590655615122) (lf 106115691405487) (lf 68726792478765) (lf 3195211)) (node (lf 10773348923200854310916) (lf 1679555) (lf 132507192107217) (lf 12080701492)) (node (lf 8707709976289488437388) (lf 712729) (lf 17114833147) (lf 13087801408)))) (node (node (node (node (lf 1597587) (lf 131954818023496) (lf 1597587) (lf 1597587)) (lf 8781505959783715651750) (lf 68725718605909) (lf 1139548161054703804)) (node (lf 10403111059) (lf 11585104749883086422042) (lf 108203214782563847118798886) (lf 3178785)) (node (lf 6375596055) (lf 175926223028256) (lf 139104396091597) (lf 3424613)) (node (lf 11745419427) (lf 15906480269) (lf 2056437) (lf 548888))) (node (node (node (lf 13221798021) (lf 131956697071716) (lf 13221798021) (lf 13221798021)) (lf 11879686289) (lf 140202833862871) (lf 9445881521099734106334)) (node (lf 99516339626131) (lf 139100906021045) (lf 7584161893) (lf 3440941)) (node (lf 35736342732817) (lf 55530505183301) (lf 69826438291503) (lf 3482023)) (node (lf 10994736874783114616866) (lf 132506252353737) (lf 16443547829) (lf 98967589650476))) (node (node (lf 112711552868493) (lf 3691405331) (lf 1153045214564843680) (lf 1157564759124213952)) (node (lf 1677910037) (lf 35738356244527) (lf 7315742763) (lf 3440955)) (node (lf 2886000675) (lf 8486466157489704943750) (lf 62129856946281) (lf 3441021)) (node (lf 11068532859376786243596) (lf 52232641372183) (lf 16577781943) (lf 12214501430))) (node (node (lf 5436088337) (lf 169328347742228) (lf 59930430971941) (lf 3547567)) (node (lf 51129505521691) (lf 140200686117039) (lf 68727060930637) (lf 3342667)) (node (lf 125905692565667) (lf 1925315) (lf 9445818464107210014896) (lf 12886007872)) (node (lf 4228259887) (lf 794697) (lf 17114816747) (lf 117660629778496)))) (node (node (node (node (lf 2483134469) (lf 15302516836) (lf 2483134469) (lf 2483134469)) (lf 35737416605713) (lf 68725987057741) (lf 69826438225983)) (node (lf 1220629) (lf 7010609527555859234970) (lf 127008828350631) (lf 3326241)) (node (lf 14966595743) (lf 17248559295) (lf 139104127590573) (lf 3228009)) (node (lf 15503646887) (lf 778319) (lf 2056439) (lf 1695768))) (node (node (lf 581639) (lf 132503030833297) (lf 8265145767599913156766) (lf 9445881518900173848766)) (node (lf 1237015) (lf 106115557138605) (lf 132506789404901) (lf 3375413)) (node (lf 53330676293649) (lf 97926090784102505085681668) (lf 140203907735787) (lf 3252619)) (node (lf 129205167038635) (lf 8855378520966094717072) (lf 974951) (lf 100067638165556))) (node (node (lf 918828892453707908) (lf 12148170899) (lf 6778806307) (lf 3195139)) (node (lf 1269787) (lf 35738356211743) (lf 15906726059) (lf 3408193)) (node (lf 1351717) (lf 1044949476249747652) (lf 62129722695729) (lf 3359103)) (node (lf 130303739125925) (lf 1108007568553951382) (lf 8523849851) (lf 131953610063926))) (node (node (lf 10805715081) (lf 11437512784544503578662) (lf 13134550210374361710628) (lf 3244303)) (node (lf 6936696433977169445004) (lf 140200551866551) (lf 68726792429613) (lf 3424597)) (node (lf 15369347237) (lf 5436448837) (lf 9445818463007429755056) (lf 688135)) (node (lf 7449468971) (lf 6376104027) (lf 16846119099) (lf 13423370312))))) (node (node (node (node (node (lf 1106053) (lf 15302418532) (lf 1106053) (lf 1106053)) (lf 16040468655) (lf 14967070931) (lf 208915598770268)) (node (lf 1543675923) (lf 1499317) (lf 8707908163813707907236) (lf 3211543)) (node (lf 1302559) (lf 7084410014100092207262) (lf 132507057873069) (lf 3244383)) (node (lf 125906229502117) (lf 5167947789) (lf 1007699) (lf 16912539772))) (node (node (node (lf 10000343173) (lf 15301640276) (lf 10000343173) (lf 10000343173)) (lf 11879702701) (lf 68725718491165) (lf 14093884494345342271550)) (node (lf 46731190542357) (lf 9224227823600260169882) (lf 9076843046387410583718) (lf 3309863)) (node (lf 14966841503) (lf 680003) (lf 9298240007368015970476) (lf 3244399)) (node (lf 1450151) (lf 1958095) (lf 2056403) (lf 15435874328))) (node (node (lf 9731907717) (lf 8855301943827497320592) (lf 6510321697) (lf 141304358904001)) (node (lf 84023517438318590189256710) (lf 103915996946589) (lf 15638257865) (lf 3522869)) (node (lf 106113677893777) (lf 918844288368394372) (lf 140203773485287) (lf 3473785)) (node (lf 1053944579064422562) (lf 981902380672499858) (lf 8523800631) (lf 12080283700))) (node (node (lf 1433745) (lf 12550824083) (lf 15369789603) (lf 3318163)) (node (lf 120409073885339) (lf 69823216705583) (lf 62129722712165) (lf 3178821)) (node (lf 55528894341157) (lf 876621) (lf 13577312605488242360368) (lf 196615)) (node (lf 8707655931444491223180) (lf 5839167513) (lf 8523833435) (lf 13893058618)))) (node (node (node (node (lf 1204359) (lf 17047249022) (lf 1204359) (lf 1204359)) (lf 12819226791) (lf 16846119067) (lf 9445872513900345131196)) (node (lf 10134659219) (lf 1531963) (lf 1892455) (lf 3244315)) (node (lf 6375612447) (lf 35738356162593) (lf 139104396091621) (lf 3342687)) (node (lf 56628540203047) (lf 15906513101) (lf 679987) (lf 12214255640))) (node (node (node (lf 13221601413) (lf 17046683732) (lf 13221601413) (lf 13221601413)) (lf 16174686383) (lf 123710025195735) (lf 141304358887615)) (node (lf 46732801187861) (lf 139101174472891) (lf 7047274597) (lf 3244331)) (node (lf 35736342749209) (lf 1728707) (lf 69826572574823) (lf 3408241)) (node (lf 1908913) (lf 123709085556937) (lf 9224480056518695862450) (lf 94568469331996))) (node (node (lf 9887797112474236461060) (lf 3557187603) (lf 140752589668560) (lf 141304224555201)) (node (lf 118209782210711) (lf 7084401006900703232156) (lf 16175145161) (lf 3522871)) (node (lf 864779649745649808) (lf 127008023060679) (lf 9372026984762365821102) (lf 3375485)) (node (lf 59926403964965) (lf 12544200348022960848916) (lf 17114783959) (lf 13087719478))) (node (node (lf 3288473613) (lf 169328347856932) (lf 1876069) (lf 3449251)) (node (lf 981886983952621714) (lf 106115691405471) (lf 68727060930661) (lf 3244363)) (node (lf 11611185315) (lf 1794253) (lf 132507192074417) (lf 12214255623)) (node (lf 1433647) (lf 794709) (lf 16980599019) (lf 109964048269376)))) (node (node (node (node (lf 1597603) (lf 138551887888456) (lf 1597603) (lf 1597603)) (lf 1450033) (lf 51133398294557) (lf 1153060609204256956)) (node (lf 12013723795) (lf 105016045559979) (lf 108203214755541699262988326) (lf 3211553)) (node (lf 6375858207) (lf 1441187619047604256) (lf 139104396091565) (lf 3457381)) (node (lf 15503515811) (lf 1062963875027648652) (lf 2007267) (lf 1597464))) (node (node (lf 7231862348606289805445) (lf 16174686381) (lf 123710025162911) (lf 9445881521099734106302)) (node (lf 99516339626117) (lf 103916399599773) (lf 7047258185) (lf 3522861)) (node (lf 53330676293661) (lf 55531042054213) (lf 110620845065368920025317422) (lf 3359091)) (node (lf 10994736881380318601250) (lf 123709085524113) (lf 138554908639412) (lf 100067101294636))) (node (node (lf 95118293049477) (lf 12282405043) (lf 1153045214564843680) (lf 1157564758318907584)) (node (lf 2214797335) (lf 35738356244511) (lf 7449960491) (lf 3522875)) (node (lf 11476967587) (lf 57729796874309) (lf 62129856946225) (lf 3473789)) (node (lf 103915728511147) (lf 118211661586583) (lf 16577650871) (lf 117659958689846))) (node (node (lf 5436219409) (lf 9002857884217955877012) (lf 57731139018789) (lf 3244301)) (node (lf 10477894764999764770828) (lf 140200686117023) (lf 68727060930605) (lf 3244369)) (node (lf 125906229436579) (lf 1925339) (lf 8892402629997261095088) (lf 1597575)) (node (lf 7449485359) (lf 794649) (lf 17114816731) (lf 125357211287616)))) (node (node (node (node (lf 2483200005) (lf 16107823216) (lf 2483200005) (lf 2483200005)) (lf 62126769446957) (lf 68725987057693) (lf 14093884496544902529118)) (node (lf 29138736029715) (lf 9224227824150620029098) (lf 131407143297191) (lf 3178789)) (node (lf 10671579287) (lf 17248559265) (lf 130307497500845) (lf 3178861)) (node (lf 127005875298467) (lf 909391) (lf 2023651) (lf 688152))) (node (node (lf 1122439) (lf 12953460881) (lf 9371954918371161129118) (lf 9408965512754617893054)) (node (lf 30238247673875) (lf 139101174472885) (lf 128108608659657) (lf 3391797)) (node (lf 87046200935750735069642768) (lf 125907840344261) (lf 132507192090799) (lf 3375481)) (node (lf 102816082649251) (lf 102157552558725185994768402) (lf 974935) (lf 102266661453876))) (node (node (lf 253969) (lf 12550856883) (lf 7181492323) (lf 3227907)) (node (lf 10404368998033204142098) (lf 69823350956087) (lf 16040943843) (lf 3440961)) (node (lf 29140078338083) (lf 936859236700815496) (lf 62129722499121) (lf 3383707)) (node (lf 130303739125901) (lf 1108003719927611542) (lf 8389615723) (lf 139650191573046))) (node (node (lf 11879587985) (lf 11437512784544503578646) (lf 13134568224772871192612) (lf 3260687)) (node (lf 846764701413228692) (lf 140200551866543) (lf 68726792233005) (lf 3490133)) (node (lf 12148056197) (lf 6241787981) (lf 1007735) (lf 1106004)) (node (lf 4228243495) (lf 6241869907) (lf 2072701) (lf 1597519))))))
set_option maxRecDepth 524288 in
private def p2459455 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x144c246499b87e21f924c8c24913211a761f887d08cd70dac335869c8d2b018c33c874b0d292666289817d0919265e1f9878a93230f941f987a10f1202bc33f89910bb6192417888ea932b0fcc3c7497387e61e72394c5470c6d19fe057897287c3230c3ad86e50d8e243c057886c87b70f6c2d083e08b53174c1a783e085471ca433f429d854616a414e47df8b761f7a3d1c3ef07e61e8a46fc8df1185264e2df85c10fad03f602980fc93230fcc3d6878f0bba09244b9498f8a3215e21a4c32b0691263615582f10641262e26185410af526260258084930f177430249858bf60de24c1c5c10bb21d2437286c710b12606168829e92ff17643a187450eaa181a243c17d08c6121a4bec5290c41222e0ce89330f4908fe294888a845b08fc116463d86060c140344457876e115a31dc63d0b3a18ea4bdc3f10f311fbe1f887ee92f3164c31a448d891a165c24349778336152c25149758992120a4b9c2710d82237c302497188c611942a8496f89c2070a4b6c5b1030612124b5c16f0376078a4b4c1bb02b5259e0ae816f02f622ec00c809d01ca03fa4b2c5930b2e066c2a184a2922f164c2cb891692c7177431149618e96196c00246e98e7a1ba24afc59d0b261454306495d8bc6256e20f86048deb1bd41b5495984b20ac413b495789ca1852140c2490501255616982388eaf029413847178e2e11ea188c2d304a20c4443282388d73092413742398182172c13f4229847208a4034422384461ae403147178eae1c5a4a9c4ef0c0524ee16989448d1b17b449d882e8ceb19d4346467b8cf6018a4a8c38d0af9253e2e085d8929b148449c494b830e09da4a4c3930915251e25e84848fbf17043ef46ef8dde0daa4a2c1330629250e2d2859512831334242493f8982121249ec09d020924ee2f6870387e61eb2378c7030cc70dac33186f0927301640f649378b6216943064935868612220f5c2b9037a07aa48ec46309822472499c4630ba60d3c25f84a69263087c27b892f8bc60b4c3018869062524b601c803b050120c62ea85d710520f94418492b88f616143014847908e09ba494c0ab04e9249e08e868580fe01a2059c0050166196c3a58684924b0afc30849238a0a15ca490c42f07820f6248fc2df0625220644086d0923b05cc242491b8eba1d7c35e4919845e01a248bc19d094d24562a0819d09451afe2f686be9227133c2be4245848a08c40344911877201a2487c78907e61eca486c5bb0bb1242e03f820700d12426125826e920f116c23d49058e9a1972481c355098e0d42480c5dd0c0523fe437860291bf1d143aa48c189b2153c109820d053d189e30986110a0a145446f46258c4e15fc312485d8bd20a4237fc5830b12188a37ec85d04dd1b16415864b104919ce3a286fc8cdf1b04362866f0ce61d5437f88c08c2f171c172827e8c27184c2ca861691fb162430248fb91de01a417dc0e305f60a82477c1b911dd23a60dc88e891f30d3c1f148f788ce121247ac6ed06d523ce12882d3052523c615882a091df0be414f48ed85fe0c0403448eb886a173c31c48e981c601a2473c4850b4a1852472c1bb054919ae33586f4916f0bb445b48d985420a9408d88d891c7089c03448e18576184246fc5f106f1237617a82f700d1236e133826500312366105806891af118c24148d5830e234e28e848491a313942bb48cf8a1e1212466c2370a2e15f2465c44f08b204740a748c98722183235fc5410c6d19b613a866d0d7d225e2fc82a687bf0d3c2e983de8cdb19b444b48c78bba13f430148c58dc60c62461c5e30c0923061e785870c0922fe144878e8eaf1cd43ab47f587ca1fd245ec5c1049221ec13948bb849209ca45cc5bd114922de1778068916b081408d80688e27163c1e746938cea1a4a116c22d00d11a2e3a987128ccf199c34548b3884a181a458c3b50af921d625a83170dc71b8c43a85d8915f17b430648ad896a1762359c7530d651ad636087450d6921e643c8712915716c428e860e9153211436e46ad8e9a1ab2401c8030031229e1da8362914b12c42ec47e38efe206c03447158e8a1c523b9c7e30ee60062451c5b310592286120857a913f048c076489d85ca188a44dc06306d619ec3a686ec913321a418c48978dba0c6244ac7510e5d2216442875c8d9f19d436748938ebe1d72448c5f30b5d223e3a28742911b118c26084a2812b047c04a80d0911710ac30f48898ec61b363a286cc910f048420848858ebe1b6a03dc513047a07b403d857c910719d436348818ebe1d3a43fc4250c091cde39b859090271e641f6881290fb014c0f6468380c619ac341487b8d7e21e633687410bb121de0b3826e90eb19d43a448738522180c0e6831290e3144c0c3848490df213c3aa486d849609c2435c31510d31b743a8c7530ea1219e1e285ae8e371d7c38d48658db6218e3af86c890c31d0c3a286de90bf0014031865d0e9a19ea330c0050cbf198432f485d8d86216e39a871690b3092413848578cea1b8a42ac50f0c191bee3a986fa90a70194033830690a300141b5865f0e7a1bba427c66f0d8119a6002866b0cd121362f186029097180c2ec88498ea21d4c3a048478e8221163a986be908708dc2ba484180c6089435cc6790e961ae241fc149028601a241ec375003114c60c78531092920ee1f4882290730b4c41bc21f0625) (ReplayFast.packedGroup 6 0x23ee174862291eb0cfc4ba48ef867e12fc24148c18bde142430a4897915209ba38ec00d0e39222616c894490fb158c16885290c6d1ffe16586108fe31fc43ff487190da0b64454831490270b8417186648f8b146c28486eb8f8a1baa3e9c7d3002e003400a86f2901f004c00580b8901b17a4402480b8942129c1088374901314a42b148078bd20b641898885100b170c29786208ee700343b948038242049c20842c385861f3e28b86128f0f206c16187cf0f0d1b4e00a86d28dd7005c00a800d0dd51ffe00b8015001a1bb23fec8890c411fb61ed83dd008a0f041e18017065d1ac626b8005800a1ac40da47cf8c22184c2f785f10a4200323e0c34f09421ee62d583d88f2f005c00a86f88ee7005c00a87728f0f184430985ef0be2148438ec0170e391e162e3827c8f0717342a384a08f030adc02981e28eff086c274889a8ef70adc43e47798bba1cfc3a487411126215c3a88963062a0c4c302810f07fa10b403987778d061c3a3bac54708d2138a3b8c1bb1366005a3b6c3f70f1d1dae124873b04e22114365475f8bfa10423aec7d107f21e3a3a9c81307d60fe43d0474d84be0bf444b41dd84ce09941b9403783be077401b474b849a093c33047458bfa1ccc1504743808e021239ec26505491cee124827e8e73092413e473584ce0a92252c4a50b3e12a2399c0eb06e51cc640d81bb037a003438ec0150dc91c46017805a8e1b2584330869f0dde13ec0b6467f856e19fa00cc78500311c2e3c3870c8df31da438546f38ee21be2376c7750de51bae3b686ec8dcb1dfc40146d98f021baa369c7830dc915463b586d887471de4369439b874615421bcc77b06f10cb6022832c86a30e8c1a8431d87460c72151c3a305450d361cd832506990de63bb8378802f005c1bc400d801a0de200ac01506f1006640580188e1b203400c470b8f2e006237cc7cf00311bce3f680188ddb1f0400c46eb900a0062372c80700311b663dc80188da71ff400c437386e60062196c32d00310cbe197801886db0db400c432b86560062198c33100311aee36c86ba8d531b6435446918db21a421b5c70d06d5018e3868062800b1c3400246d18e1a1c2a364c73d0e391a9639e86a48d431cf435046c78e7a1baa35bc74d11e902ae3a680aa8ce31d2c33846ab8e961aaa343c6e50d6d16463a285908cf31d4c33c46818ea61b4a012c711004919f639a87328b231cec2c846798e721642193c6f9064d0dae379836a80c71a0403146718cf2018a332c67d00c500963388024800b1994002467f84be23ea313c39f0dd917261958626874f0e9c46045318b9214c232ec5cd12ed121e260848683d714340f54617895e241a2a8c32d1205153e12f88ee877f094430b4191807606420c9c03b03250c9e19383be8a6f0e7c29b4539873e14e2216c39d08590cf6191833c869b00f41a643ad87320eb2064c0390191031e01c80c68a9b16d44384441898a259221fc3a712e100c617e8030877b0e9c48543a5874a249a1a3c32b068d0e861d083bc81a30104068443d874e15320d0c04303410f861d2843e878f0cbc1e34375874e153a1aac3a508810d4e1d2843c86a30cb41aa431d865a0d42175c3a70aa10a8e1968352844708344b7409580820252013c0270446243c21283e0844726ac144802713560fcc3d187890f1e10944c842158ba60d3c25041b38546018a077c005120a1a1a06ec4250cfd00c62e885f90c7d009e01382891355009e4b989950492009c3d189ab058200c419086490ca20fcc3d487ad0f22177417289bd01ba1394277886d0f4a1af40be875f03ca1b440d9885c815719740024031858209ac01888dd05ee0bd40298101020a024407780bb06ee002c0bd89ae80630b4412485c105820c741f984530f5a1e4421585dd01ba188c48d886c804f1e8c4d582c104d61d7419086490ca21f7c10a80ab0f9e009c018817b02de076c00c80e5053908562ec83f30f2e1ea401384b5133d02ae124826b13561d7416081c90bfe1cfc3a187490ebe1d1437286c90e621b1c496896706620cac1b6801506ea00343ff8797101e202c05d80ab05d6041407f88bb00a6038c0ae806903de06e40f284e50a46085411184ad137e122210ac5290a5e08540cd88088447158c2b08077044526be0e381e292cf09ac4b380268ebb0b044d788b685d71d7436482eb04fe04544b149bd85ca26f24dfc59b0b2a0a7a4dec24b0bc6180c3ad86e50d8e21b406ec09d079603fc46180dd0eb60a4c36bc6e50dad26ee3af86d0916b01fc45a48e3846a238a474c46702b5236e2c6847a804f236c4748026935f014c4d78031820a040401880e50175196e002816d0cb61d2c34f49b988f616341394985886a0ed422748e9856e01644c24027856e23a4082810103c6039c07284dd01760de4013838f0109236e15b81e5127207b40dd81bd00ae00641bc88db01ca17f415047378ebe1cda4dbc23d045601a24dac1bb053d261602b81df11b60a7414f80e7130923a615b810111d2078a4d9c5fb053d1c9611a80688cbf037c002865f0d1d1bb61b585370dda1d3439249b191261cfa4d7c2b702020a640f149ad87ca0fcc3d043e187c2269a4d5c3f30f2526a62a28578934f0fcc3c849a584be237e15b85fb037a0a7a360c8df0d81268e29e86369343177448688490c01267e0be87a4933b)) (q (ReplayFast.packedGroup 6 0x92416f878494a32944361431182660c4237ec6fd08f525ce257897290f312bc43c49738b7a059c43cc8790c2d206e4b9881a9343247c4348900909321242ec496b8ea224024b4c5bd109524ae168831291cb26dc28c81e88b07038c08042839152216213dc2830b0609ea471c6c3109e216c3aa892a8ee316342c0827c8e7b13bc4d04725832e25a2236c94f0492211a107c849121907860dd80110016239415b81e10ee20a7402c80e30022238c4b541e18022078452f88b5040a083c0908724841f0adc08041e18376004400588e5056e099402c8053002e22dc476846d0e7a17ec090867f0612083c10981e109c5297e0dd80110016239415b826502de25ac3c08059002e11b439e820f024201a252ec0a5026619b244bc249112e247a52dc2e50f092966422875111fa09c252bc0ad0e95239615b80e70bfa07744724a558b5616642458485099a0d1a529c57b071e15d2528c85b0c2d073e125873f0e921d044dd88830ea20a5413781cf0c05293e0738100949b09041904a4b8a0a184a524c05703d9291e31182030c3d268e2fa89a28e7b17ec39e4a458a061212521c1b903c526ce2fe80e70541137626e89b2948326543ea441d89f6107430349fb908a1d4413a826f13f60ce234ac695027d25a6132846b02de25a2515c2b7054128862a28574920f0634483475f81ce1d7a004c00f001127ce11089f2847f174c11f433586460cd2296c39f0a591b9e19186e68ee309943b8494989822522473c5b111cd1d5e1258756801317f40044a09899a28aa4a3c647144123d623189468b2316c42c848ef88c623ba460c51111e91f9e2618a088eeb16c4460464d8bea1dd2161c64d05851e0e23487828ee71f9c3b9481f8bf6207a388c3930e210e6e022839a86a301141a842a3808a0a8a51fc1b9053d288e0de82a48e8b0b4c3b541c3859a143430940eb85da0a940ab81c2801303ac133801300120ddc3a28a23054928f603a80730ac928ee2cf8593090928e60ce85d5119d28de06683c307b928d62668482919f1304467431d808a0c72519c2c50c2528c62358197094527fe15b80e502050ce650c89fe866b0cd419c8850945f17e417e8636945b15fc3014a2b80920d0c1b04a2989ee240211fc34f042a08fc1ec45358b860b8429a8620944f17cc12c82b5054128963f9821f0f75288e10581c294430bd42a28636943f1364175430f827a0c3c148815303e2217a130c2610659287605780a50f3d256e2ee895a9293118c0c18173065a129a478c25911e11ffe2d987fe8d0b046434244a98ba6131c1a784a8903f17cc2fe881e841f082c107815a91f317dc2e788f8872b0e544a44269802e09a250dc3c501221042134c015001a0de4134896e9433177c27586028b17162c23c4a038832280a4fac27504de02840568589049a23f433086030832109c4fa4a1782ce13f413785890c0525861f987e88dcf2584373833c9093212448049a7934e1fa250ac6a50cc9284e0fb81f309291afe32085cd0d7d233632588cc9423058c0b5874b01560284138447d84de163423e4a0f82c61982506c463141716c42414a098a7611a410a41a5834a0d824f0c5b113c124464c58a051221281e2d88610940b15042e68635024e18da3bfc5df09da180a1edc13b0631049611084f50efd034621a83d907b6169c1e180d1024a18e23fec5c7094e12840c685290ffa1ce2501c5e10c09280627a860693ff1814301838908261bba4fec27504de27ee054874a93f319ec33280ab0e96027c13849f791b609ba4fac4eb0ddd27c627489f093e7086c3bf889b13e3177c301452d8a6614b444d49ef92020b7c43549ed900a161424949eb8bca179c44d42078afa15cc10382ea93d30c5c432873a93cf13cc2b149e582ce09d24f1c5f10c212786287860f0b92169424149df8fce142428d8772919f118c25345918996233a104c5910ea90566104815884e705ac13949b584ca26d24c7c26701ca0a820acc159038524661218918876721ec13842558b121882129c25304aa02aa11ec23d0766263a44cc8990c0d225644a856293bb177416f85c70c45276e301886f04dd2766233854c8d230a4c04680df85220a4c26a80df0d221bd24ebc0cd07860f7a4eac3c504ba16ba4e9c2d10c752746294861e939f10ac4b149cb85ae272c18a49cd816e02d437249cb82120a4a4e4c1f70c4d271e29e85f50c69271611d802693870b9431047218a020dac39049c182720c624dfc3f9102126f629686208de31bc421449af82220a4a300c42109ea1802496c92d0edd249623184bf09092186430831291f30f042d748558b66249241ac5d311f1208609c8664872f01641cb44f189e21ada40fc821002e003400a870a903b10ac311479d88560ea4228471d90361c723cbc5f10bde1e7400687968da716c442a40198da6143c28d881f002e003400a80188da720d440e8515002e003436947bd8b821ef24cfc74b0ddd264635781b68f2f1e742f785f10f2d25de125829292eb04dc18a4971816a02dc37c496f865e0cc42d74967825e0b5c18a49658a3a16c430a40ef8e0a10b2064c0ef019123ee2f4811511f5249e086810f0c45246e1cf839d0c3d242e2f482e70a661882483c5290945241616c8622901b0b644064885910a0c52481c52f0b86187a05dc0910175139e29684e70ac5) (q (ReplayFast.packedGroup 6 0x2bec59086030aaa29f2590c74f0eb6224c42b86210ab20c4a57dc5dd0bb21cfc44986210bb21d2442b8b2110952b5e56b8afa96570a1c3c6488b87e21e9c4d6888b0f31155636d86df1126223c31085550bb12ca628f850b0dd515ce28b85728d471adc3518192962b04bc58a4af790ae220c18983150442086c57b4b278be61842592c5f3056a18423e7c2c90f9d2c8e0878694904304bc4104b218aae0c4a58fc291163b05540c9432986460ca423c483f853a06e441f81009637008c3a54ae395c617ec00a4b198302154258bc54300d11f062e987c08b17162c1e745518c9615424f3c21f13cd120e2d8864b0996143c49b8482914f133c4534325864a0ca424945518a1e24dc2c8417f882a18120b8c17902e205fc2a84b15827219ea483c8631126296c483862091ef05dc47b4b13805e0d1a4b8c97112b12c464a585ad0a992c3e289857c91a314a44684b0d895e12dc3d38917922e1e62175c20d05d52c2e0ff8494961314a42bb4a5f8efe297a4cfc7510efe267a56dc42515b5267e4228a5904e210544cf48e18be62382583c0d510b12c1628681bd03c92c0e23284849603148430a47358be6078430a85210a1a2a9c073810100ae077c39a86f893731a2c4dc4aff8baa06744464afd8f46209257dcabd020a015c37c4af987ee2aca42fc01f0e76021c18983150e7201cc0f9885e95ef04b450849ed8a5e1c6c44989ec95eb06344994af3862a042c5624af18d7a213c4dd86df13962b12577c0af0d292b262608ac880b7143415c81bd03d6079411a805a942319ec3328a1114ad0e7e12480dc873b0e7c1ce862495db05ec0d846f383061bca521c22714851bce0b986f295cf0a7c57382a495d704dc20f8ada95a30d0c24649eb8a5e2b42296c52d13d61882574c2cd0f9d2b9e09080ec90cf099c4334ae58a0a1c72571c26701ca288c00a4ae18be60aec4b2425584aa09f256fc283062909ee4498863069e16a405e827a94c7061413b46ff840209f213dc5d304f609fc0c685890dfe1884215852914c523562d984bf08c6235256ec0af10b12b6e435898695b300e401d827a95af038c07f4ad580ea1a52448c25911212b4e28e857295a31c6c44984950b0a240a567c4ef10952b362678acc8dfb16242c286fc8f6b0ae43da4acd87720d8a565c40d078d04c63a4888310da04c44844385870a1b9a564c5b10911207e40f88d8915322a45414ac782a2125a562c315062601cc10c8694958702ac35181908263007c12582d90bd21cfc3a489bb10ae0a4c54181310625186e2c2861b09292b060e6847a8ae717cc2b94abf843a0c6255ec00f01ca03f40344ab7825a04d43324ab58572259252bca5704dd2abe02b86e4948f17cc30749af948e189c30f48a991522422348c9af0d210c3e235830e8b8b20bc2e28822851b2abc2de828d0f4d2abe2e0828d0f1e0a342dc819d156a2adc55784350f722aee3cc8ab987e21e7a55bc5bf051a1e821fac3f5102104c60448130956b0a34559c7a30f3d00ce0198488954f003400b8aa69563152c181863e955f16ec14687ac8e5317d439447178e2e180a556c5f9131d210e2628842955717dc21d863491a716c40be88d2954f005437c4aa385b6086c1894a9f837a19322b9c2b90c1d020e2b980830ae919ae335813e861f067c253413182620c3a44ac8950c052a762ba844b0aed1f7e10b85768ebb134c4e4428d851a16f42e0875d05121f6a3aec5c1051a1f7c54e8649153e0a24068875c953f0a244c947df851a0a243ef428d851a16f454f428d954609ac1464aa39546067454e85b9154d0e6e255839b09452aa61fc8816954716ec5514aa7954e10d43dc89bf87e626fa3dcc4c7069e1ee42534aa78b7e2a961f9882295470fcc4174aa185fa23aa54fc3f310512a761fb83f310492a6e17e825f05091b661e185ae84c3098c13040d1869e03421b0c5b11535010e0068015002e1b62014c93300860d3c25f846307820f0c197871d068623bc1c7848900520d8254dc51b115d238e23385ae877b238c137404586ba15f42b9804507792a662fc825f0b5d2a5e1668964952b0a8c1ec45cb9046172c3ea4a938d1a18421edc21f07b52a462a084a2951f20b43dd87b30bda0b3445548e585a223aa40dc81b11c908b640d822c83c3206c0f0468590361a12134c81b04d1244640d891093c3206c4f0491990362462006c81b0019005640d80148453206c11447ed90361fb200bc81b002d22d640d88b48c7b206c31e48ed903623b246ec81b11b926de40d89b6848b206c12245c99036172246cc81b11b119fe40d867e916f206c45b4069903601a241fc81b107d2a3628f81ec8e1b058c3864917898e0d3c48b4a8b88c61dd44054409881216ba544c3c10ebd2a1e26183b506b92a163dd8965104d2a0e16c831495030b4c18941c78016071a09ec13d04420c6253fc233004d29be25a8a6e94fb15741894a7b9376215c3a882930626272c302840113e529e625a894e94ef19e4230816c90bf054442f4a75816e015c0814a7389ea29c6213860694df13bc107494b8b6a252a536c4f70c0503ae07582a094af295c13a4a6b8576184a430c8610bb129a642b831294cf05e44ac41ab83560a12532c5b5030e2562531c7b909552986216861e949305ec5244a5b84a2296a068c5cf01a1297e10e889a8f0b) (ReplayFast.packedGroup 6 0x1b4a01ac035065504d623a8900822b097c15b89a513662a9a067c5150f2d00f601e803b092d031e12888631376224c52d885d0c42080426b82fb0a6e1aa439640c582c2117423d409b8baa0674142400387e6000a03ac09b1595018e006801712dd000e2dd800300c61b6c36f8863111e17640678a7909620fc43c889ad0f4a1e643d38af514b5018e2a98b2f026a20dc3c58063096212d43d383810f49018e00187910bd2154c09a87a3088607ac3cd8767121a1cfc44987088007033c30c8553165e07ac3c482bb00061b7c44785d914f20fc44d684ad09621e943cc87a70eea0d3c23185d31015000e0f58789019e1e8c2a98b2f026a110c1ea878b15c21e9453c84b50e7e1d0443188930d16108c3c6873b0f0a063403a82210436000c08a80c50c4618943d085850a5214bc2ab87a708f212a419b87988007224c25a879b0ece018c34181b30d4e1c3c344833b0326000c1f280c680eb033c3d18553165e04d40f5878907aa1e2c57087a514f21cfc43184230f1a1e140c687470cfa224c38d84b505761e543cd8443062e139c095839d00ea1cd43d385970b260e640308533027e18842b186970bce13c21ccc7670732159c29484a3098e25ea211c1e10b6605e44b843d58aa604d441b439d8216249c2c4827e83d7154c09a81eb019e0f5436d88631376224c56c839d07ca0fc44f6879104a217a41df890b05f623ec35386670526023406343d5819e07ac2a9813506260c545518791025a033c2a9813504a217a41ea873f07ca176425885590c421d9436786d7077e0a4c17d808d0d4e199c06343d590c626ec4498ad9073a2adc352880d05f709442f48b1f14b507ae2a98b2f0c3207ac36e86df108a223c2ec80cf05f62b743c642fb896a12c425683f10be6154c12c85b3056a26b43cc87a70f4a06042318925074e0852067c0cf0f1d01361b384f9009a06dc0e941eb819e154c09a82fb015e20dc1898315025a07ac3b2888310b21e3a0f5c21b044202bc06787a30886154c09a839d03d6156431286210b12179c13886bd07ca218c216892d0eed07ae05780cf0aa604d4597857f121a1d2444188590f6e1f343b787db15ee0e043ec405b83d600b402d42fb8aa604d41898315042e088410d821f025a0bea19dc8630a5e0f5440242fb8aa62cbc17d85f3019e04d43c787670f2a1e343c582590b6605e413b8a9b013a259430a87a509ca148453c84b5154e1cfc3a083fb11261bec345833b0a590e06260842280eb0e7429788050ace158c19286250bca179c1c08075021e19aa2bfc553026a176439f8893073a1c6c297880515de189401d857e8a9f0aec15c87ae819f1e8c2218553026a153c0678afb0f2217a43cd87670e7e1d2444988570e13242c311858b862a0c4c0398b22819f29f42a980ce8a9f154c59786190b161e2415d854f095a12c425a870915fe1e9417c877506e9153e2a98b2f0b161e2415d87a30be6110c09a890d050e1e7439f87490f1a087c449885711061e2c2a781e10f69297e10c8a5e839f178c0e74ab18b662ac255ec38f0c2514b61ce852c84f7171c13d40298b3200a21ccc39915a92ac63258b248f9f192c3e7405b86e2016a4f4c2b715791dae14689e88c370a343b5457f8afe186a3dcc5d30f7121e62de88788e8b0a343a24a5586de2952555c2cd1601293e15d8a4e95370ae45824a9988c62b2253ac04b1599295e15b8ae2912316cc4484a378ba22ac24f5c5d1153126d61638a748e770a3439d4739851a1ce24c7c5b115a5175e2eb8a36922f110c57c48f78b6a23da473c5cf1555222e2e88a9a8e531734394430f8baa0c3a3cec7890bb21d2442b88370f160aec3a3867d0e7e224c3d1831702561cd43ce87a707e2245c4d6479d8a5e159c3ce86248f6b20dc3c587890f361d9c18983150442086c095869515ae249c04e858904e1162e53e80ce8847118c46940cf826a033a19dc4230676162a17dc2b50f69033e2ec874910ae1e6c3b382790f46110c18983150442086c0968665019e2caa09ac2df0f1e0b643c8813505a22cbc30c82fb095a12c425a870984be17cc3c487a715fe1e9415d898f033a17541d3894911cd0bee3b385d90e8e19f43a4885705a20b8c17087a30886097c2f987890576263c4d982fb0e121e2c2a789b5134a1be4553800702f61484034823512711c263cd821f06322b542b385690a5214bc2798afe8147028c20bc24f04e104d616f878f1656105c110813506322c8436f44178ece1e6c17182e105be1e8c221881314fa033e3b3879b03661c243528795015e176439f87490e82220c37d827114ae28442c7824d07ca0f3c0c88417111610b44f540418082033c0344b3184422c6e09a831894af295c58d8270965f0fcc2aa4aef8f46110c29784b10bb21cfc3a4889310ae220c310862506260c542c4810f0442086c57782708aab15543d549ed8962176439f874913da215c1a6831515461b1c55b43d58c4a27b42c485e704fe0f542164b2d88c219e22aac5550c011de62ee873f112618843a488570f46110c1f2831303ee1de2300c3f30f5115562ee855507e60b7c3c782e3165a180448084ef11152bfe3d38aff0f4918064c3841513e2177430087a3088614bc25885d90e7e1c6c44983251236240c35b870507ca10b2596c7551643223c57dc5d914fb12c425a888a8aab)))) (q (q (ReplayFast.packedGroup 6 0x211458341d582a2196a069c72d106e034c14141b78efe13dc30386030aaa0e2c0e981d502a606da3a6c6b902be1d323aec5e30d96218c34087510db621ca3a6c6b902ca27e2396c72d106d1cd618a872d90ca1cea389c16b141d1c2611a87808df7040c03c80fe8d530bfc14f820d0c7d1a5e36d86dd10c61d4413f858912a51a261dc89128cd7046c18346678c8a2612312c86b0c051386464851b141905a60b4847a86f31384106843c80c70de403145e7859222aa031c01500c5137e27084df0e9a01d44f545c982fe21422aac5e10bbe226c4f989c08aa324644c444f98816227a241c0b714c507462948030809f1084241401d83a6074400e804e89a313840ac435780c2080c2b2856306ae0eb2241c4ff0c0d11de0bf8a191136108427d8606861f1084500417f8bc205fa0cac19502b509ee2fd8a2282c3040c07f805900a6207a08ac9ff00b2295a083c3931625031e08380c7007e000c3d48ab30c96143c49b85b1061a2c6424184cb0aa225b43c685c911a6057408a80f1061e0b3c42785f30dbe23241898347042e22c208ac03f1566192c28789370996234c3c5855102ba2c643c685b10f361d9c221878911c205843c885db04962bc44844107818e00fc00187a915660b643c885f302c1031e01f80030f52031c3c58513156616ec3cd87950ece1eac08a847707e21e641da89ad0bb212b42ee846f02fa08dc4ce83410aee0cfc42b8529062a188409587610ea224044c3841508421144390842f09a22a9a063cab300061ea42dd879b0f2a1d9c3d5811508ee0fc43cc83b5135a176425685dd0ed200fc063810712320d0442b827b062a1e3409589270b6a06043b081eb0ea22404272848d08a20cfc2178aa6868317743ad876512022344310427b8bba16ec42b8883062a13e43b08926818f2acc00187a90b76110c063879b0ece1eac08a83f10f320ed44d683e50f1200fc562885704f5045606387890f56000c3d4879b0f2a1d9c2dd803f15660b4416c82df05c61e443c781150f160a1c3c683e5135a0fc43cc83b504f6220c1a080a3043a204c296c33b068b02c40b2827484f7132c2ee87690f361e54221875b0eca24044c3877f04f6139427f84150d6e11443828143085a2464584861e86832acc00187a90b761d9c3ca879b0f560b6401f80c70f120b443c882df0f1e04543c582870f1a0fc43cc83b5135a17743b4885711060c6427c812b0ec20d0219dc6610e96057c13741158ed20adc0f08115067601641a2866706d913e63a88901130e13fc1e5827502ca267a1a0c45104f7132c215842f086e187c48c8529153a14442818aa681bb0cfc27c40c78f56177400187a90b7600fc55980c707e21d3c3ad87991126215c1da84c904f61e2c28980dd0c420c4c29487de81bb000c3d487ab07e21e6426480c70eaa19cc21285dd05be1e3c0be899d050e0ccc3c680af0e26037213dc0030f521eac2dd83f10f322acc1da80c70e9e224c13d8adb12c604ac215845084f71eac063875b1106215c2ee879b0f2a1d9c16f82e305c21e3c143878d01ba0c3c051824d02ca02ac330867b156e2afa01fc03f0f3d072e2dd84b5043e218201fc03f0f4901260b3830e807f0d04024803e818f177443f403f80062acc22187670f361e3c3d4803f0c96031c3c48ae90f16072c3c681670d721af442788630dbe2bcc39d41cb85961ffc067c0cf0c25031e559803f00061ea42dd830d01e209ec3a480c70aaa1e32063c30d0b76000c3d4803f01e209ec3a0868b0e92215c39f89bb15621f3c3c8878b0bd20944063885d08b612bc18981cb158109ee32585d9095e12dc4d687a70a5a1e6201fc7ab0b761d9c3cd877900061ea42dd85d9095a12bc25b89ad0f4e1e642e987e7069e0ed453a8921150e229c553803f0722179c36d8893139e09ea2f3c315062604ac10b84510aee10dc58b430f815e09d2024c0490b76000c1a08ab308861d9c3cd87a50f52192c143878d061e1cfc3a4889310ae220c2aa878915d21e2c0b38ac5062a09bc2c489268aab2acc50e85e6861f192c2ec84ad095e12dc4d687a710621e64586819d0fce0d3c49084a7154e2a1c2d288c8809316ec2aa834115661d9c3cd87a50f5611dc2ec84ad095e12dc4d687a70f32275c1a783b506c62a1c187803f00920caa23bc5bb0ef10d063cf82df0f1e16ec001834105b20b44559830d0f4a1e443d48ab104be192c3c684770f1228741f887990bce1d242ec84af135a1e9c296c34f0a59179e00187a907e21e641da888304ea059c26788cd0f1511de32582bb14d626cc28a8a4b154d0f362f387d486832acc3d28abb0b761e7c2aa87ab05be1e3c16c879105a218943c683cd0f1611dc3c4811503c20adc02c833b06821be4007866781ca20fa23bc5dd0b76287443f842501ba1d6c3aa858f110619cc4478275079e11dc2ec43cd89fa231c0b3875b0eaa220c38a887704ea16341e6847e8c4b0b7c143878e81df246c35b80ef135d179e1358b2a8bab17cc15a86148aff14bc4f3452d876a29d446544f98a221232278c901130e0e241fe875c89cf24044c3877f07121bc222fc4ff09da1bd222ec45f0925108e09980a510e10f562e38906873b07844e68a64873304cc0528ade872f086c410433b876214641cb4337939a2562142c1e1139907ae2328a44836717cc55a41618c96) (q (ReplayFast.packedGroup 6 0x22ae4eb87a6914f23bc3d3489f924a1e9a3c1c7830f4d110622087a68cbb19743d34487890e1e9a44ec98b0f4d226e48e87a6910324cc3d343df87be1e9a0cdc19b0f4d127e24f87a6832f065c3d3419f833e1e9a1a7c34f0f4d150e2a187a68a97152c3d345478a8e1e9a29dc53b0f4d11ae23587a6833b06743d345cd8b9a1e9a2e9c5d30f4d131626287a6898313043d344c7898e1e9a25fc4bf0f4d130e26187a6887b123c21e41a1891e0682255c4ab0f4d129625287a68947128c3d344a7894e1e9a250c4a10f4d15062a087a68937126c3d3449d893a1e9a234c4690f4d118e23187a686a3123c1a842a3891e0a8a25ec4bd0f4d1da6124887702ce2942139c233064100460858314801f02a413940078022001c00786e507e61da243fc0c70dc9011e0238aec90e712c44b448718e921d04441868b10d108ae1158a2090df178c536486b814a13ac27d828d082e09c413a824d02d611d442885d9083229643a046b18bd21ac2002c5e9000921a643b816709e6236a432c189091521863a0868b08f216144254135851a1cfc09a85d8907f0ee403384cf0af6287c344482984960a523e7c7410ea21d2442b87ce8c83190445748258bd2227239ec4250e79207e2e786368d4713f4425455d8bc6206c3a441f98bc60b4c128881b0eb61814301838902aa1b2c43186810db60a4c14883150802135422380f50de105562f185c10bb2206c3ad86030c0a0e24169825104fa035c36d89bb05260a4420081f902aa135435140d785a609442e0827d04fe178c301860507122a0418a81f30aba01cc06b810b088e210434a8a0314bd206e16982510b82215c36786d715020c5413e8291139607cc0398a1516391e9e41483f30f4d1dde14988810c05031e1f980c6889317643a3867d0e821d4427b89f11096181c2b485e108921dda3f1c5030a2200323efc3ff0cf11f6e38989fc86731d442ee83390e2627ea1cbc813062a0e5c18947d989922c4220bc09f082d172605185c88767118c49f43938efe013c0bf86ee86931334568402f805e0e4c1a441618496040e14683b28113039c081816100ae0772002c1fd003e2174149862109ae054c04480048d6307f400f82e5077e296c42e8621010e054435847cf954629cc3e682dd0c991f364f88a0314e6226c4f98b1a8e2f063439c46fd8b1a09c21dec3bd0dfa163438b47b98bd2270a3dbc6370416138a14dc2b700b2040c14d80e31035075e15081d7054d1ed627b86068f5f1ba437b479d877215ea3b5c5fb0b5d13c62ee85bb0e7e1d243a0889310ae1d444b18621062624042ab84f0826b1af43a7813504dd0bb6063879e85d316542cd82ed147d044e17482930226188a3aec22104361a52295c2af148d1176295845c8c9b280c1898315025a27ca30dc24b10ed137645b84dc838304dc18c41578c9a1ca40ab829704160702173c4ef0c3507f6173829103fa18823a6c4c50e5b173454846b58a3e142c00a46ad8e921d0444189b88d530a34456461b851a12d437e884a8aab132c58744578ba2131448a438b8b82212a0bbc18b02ee0cba1bfc5e30bb21cfc3a48a7b0e8108e62f1873f0e921d044dd88570ea20a444e583130472180a141c5e30bb2212c39f87491376215c14889cb062608e60f881cd1081073e14180d701b2186a0dbc72d02ca27f206ac25112a9034e16d8219062503461f9882d01a2034c1f980d50faa19143d183f30f7620ac27b830d144a110c4008819086a0a1c3e3828d036e1d243a08747039e215c3a8867d0fd20c643bf86030c0e00c409985e10a521bc41bf8564836f17644df84b10d5220a206ac3f30f7620043be8819061a0fdc41286451056289449883ed104608e43e38457036e1b744228859143a036406a838b0ed506de4988aa3106e0c6458a82dd02721ab43a686b5036d115e3ad885711060c6406c885884730fcc49887e904b217e427b85cf086a08e431f82d1062626fc36f888f129e12b425887c1105108e61f988010efa206429482390e921d043a388570ea219f455183190c06181c2b2812f06fe155211cc4350b9e0fcc4a78a79137e12c441388290b6a118c3dc8547032e00a42d740d187e603443d141cf8e821d443bf87491106178c0e788c30eae180c20084ff0de1034606883f3105a1eec11c87c708ae034a333c5110af9115e146843508ae1fa42f18667105613dc42584b1097220a440886a9833a1ee211cc28701a1034e1fb882481a30fcc416823907ee1f1c41287a307e61f543dd830d0cce20ac512893101a21fa406985f911c9115e2fc8aa084730fcc41687bb061a1f541fb88250472289449887e904b2034409581330f660acc3d185f907e6173c21a88eb0d520c043f18457137d03461f987d506321b7c1f689bf111e208c068894f096220a211cc3f3104a1f5441687bb10561e743f4825105a61d7411c88230ccf199c4df479d87e620ac412879d0f470fb4411479d8bf20fcc21a88eb05fe0c043f183bb089d1e2e2858b028f0b13bc413478185a6257443489748ef3230c437886c8e5b1d2c396438b89ee0fcc44c83190ef21b7410186b3108a1d4430189f10b121784138826f0de202a404f815f071619844c881d28ef3226418c86dd0dc21d4433e860313e215942f0877786fe1bc239ac1670d711cb6138809f06750a0e18a87350dba) (ReplayFast.packedGroup 6 0x5742f985a50b620fd448480c7108a1d0430485d9096620421fac0c70fd10e8e1d88458872b122c1d183f5003216942d883950c130cfc51a43958c121bac30583948dd700642d284cb04822544505460b858a0c7c0ae868d0be6176c2ce85a50512182c40887b10fa21f9440a80af117622f448a86bd095a0f52305c6eb0972182a375c5bb07e21fa43ea87f9098217641ea873e8c170fc44154591833a22321d1c019063e17c42f785a50b621c7400a8017001a00d451a83f107450fd618f8019090216942c881ad14160cfc1fa459180320fbc240448b83020c7a240c64f0c25006618f85f1003206043e240198c160c7c24085ed0b3a143c2f885ef0a3600540068017065a234c346846f00321c7400186ed0be6277c14489150de5103e0958458863f103c18f85f10bde1bac2d885a50f8a122c19f83958f860fc43e3431f8b221a342f885ef0be616942d8846f063e005400b800d0ee60cac244848b00320a243e9891509810c7e2d285b10a361214256848b067e17cc18f81030496266c3f4431f813a16942d8851b072a16443f082c514660c7c08247e1943a243a2c8c5910be217bc3f8851b12861f822c8c5a50b221a342dd85f10bde17cc2d880c70e3a1fa4415851b0766217c40647f98f8e1fa43ea891510551f863f787f2881f0a2c34685bb0b4a16c4207851b090a12b44dc85d90e7e224c2f985db018e1f842c883b3050e1fe449987ca9373103c28d85b10b4a122c19f89b790221e9e1fc879e881f1a342f885ef002a005c00687a688131fc400a8017001a21fa1afc3b706bd101e2038408881b103420785ae9363241c0f649af89962762382c43507b111763cd87070e0a1b1c35b834d08b9267e1db814d08a9266621a844e93230e94227498b869e0d72252c4630302130424241a98af606a42524989830207aa4c2c3b5089d25c62e9834f07b102062298081089d248e1da857c88d711ac0cb88188d63113c22c811d029a171e03482450a8615ea1abc5c70d610bee17282fa83eb07d41ab4007861a001a351c5dd0d4507f62f481fc822717a40894913861a244a2a8c03b1585019603285508f73171c3dc48258b8e209232ac4cb1331110e22186548caf110c32b4659888619621f0c44307c10d4e221835288a3114457e445588aa2bf2229c45315f9113e2278afc88b3116457e414d829a2bf20a1c14315f905160a28afc885f10bc57e43bb87762bf21dbc3b715f90ed61da8afc886f10dc57e444d889a2bf2225c44b15f910e621c8afc886710cc57e443188622bf221ac43515f90ec61d88afc875f0ebc57e46458c8a2bf20a4c14915f919463288afc8c97192c57e46438c862bf2324c64915f9052e0a58afc8c9f193c57e453b8a76248a3bbc64b0eed25be2d8851b114d20662e9834f094d1e6e40c879a92db2164137801f02d920661f98818925f289441543d585ca0f523bbcaf915f91bee1c1860683f315740fc4227846a089c03443cb8df6236407f401184920a342ec846d02061cfc3a4886310ae004413f41098bc624bc3bb862502121d720fcc5e3103605540fc875b0d96181442283cb10d925962da83b28e1b08440d040d781ae1762173c4b509de0fcc14686a905ce212c3a4874102d6058c2c288830d161d4423c84170e1a0e0c37347af8bba16f425786a28e9b11ac0cb874c875b0df419e87af0759257629484aa92ab133449a4947928e01a23b4c4fd0ed1252614688a48e5b12f4231872c8c4f0a342ee89630c421dfc4c3890107fa0e24313493f8b9a150431b493788c616ba499c2e5100924b62a08634924b17445174921851a12bc43d89e490fb116c14685d90e7e1d2438d885711060b5c50882d514260c4a16bc2d7025a0c52183c21f10fa20da041c541098a18dc31a85750106049c47682050c7a0c1a48ec1590549246e45b82a0923316c428488ae922b14bc14687b910bf26c445240118022217a0dfc8830c35065613281bf0329004e00981bb03c22b9a003c00713890a6e003829a82ef001c0bb44dd800e1372044c007011100d600380349227001c53f4551800e1542342c0070d09233600388cc9223001c48c4733800e1cca0eec00703b908a600382288657001c1954331800e0cc21b9c00706e520f6003883c865f001c197436d800e0db2013c007004d22d600388b48c7b001c31e48ed800e23b246ec00711b9241e00389b6848b001c12243a5800e0e9246cc00711b119fe003867e916f001c45b4069800e01a2116c007045920fe1bc85cc8f0b1e1441540c9807203223d3c87f05161bb2386ca19082e285c47e86050c0e09bc00785e10e191be637c83f30dc9123e247883e85d7123c1754379891e0de21d9c3b30f4d115e22b87a682af055c3d3474d8e9a1e9a396c72d0f4d23ee2478a9489c313843d343d587aa1e9a04dc09b0f4d1f063e087a691eb28c43d348ef94721e9a1c0c3810f4d23ae54c87a691ab23543d3488d911a1e9a472ca9f0f4d210e42187a6805300a43d348db946e1e9a394c7290f4d235e46b87a687370e6c3d345a98b521e9a469ca8b0f4d20d641a87a68e4b1c943d3423f847e1e9a254c4a90f4d233e46787a691a325243d34207891e081a3fec7fd0f4d233648887a6842b08543d3480b90161e9a465ca0d0f4d1f9e3f387a6919323d43d346bf8d7e1e9a458ca050f4d))) (q (ReplayFast.packedGroup 6 0x241c2bc40fd939a03f21efc3f7007d0cde0a2814d00d1024619b809086ab0a2c3f94337917605e419b88ed0c610246205886b09f2209c091842b056220bc04885dd0b760b4414c86230ec605e4113888f03ca22b4241882a8123048c20583e106aa21ac04884f9056222a403488bd0fe620bc01f8259056216ec0bc8227050e09dc3ea80950b320b7c4df83df100a123c415486b856220b42f9886a917b08a40a683209153102c091809104b20ac40dc829f0b2a299a048c091115122ee319862d02f218c615885f904b20a8420581230c6222a601b80ec8c630ac42fc82590542102c091829f037a1c740dc806900aa18c4415886b09f20a2c3f988270efa2004072887d8f66122c384c2870fa918c624189b089171f3c53c433789f2102c15885f910d6209c12c8013024624943ea848b0c6e207c14f85930b9a0d4c398823d10561e1419b87f3045205344c64337895e17043be88010bb221e43e7815d066e1eca245c9250faa102c15885f910d6019c12c801309f20b44178863105321fcc38487b3104e17e424584b5095e12dc08a882b119a2042435c82d11461842245c5c10efa20042ec87490f9e215c41589750916120c2ce470981ca1b940c2870889f30e74532809109f1179e34685e690bf17dc2a086e911ce20ec218481d8bde20aa207c82d0da600fc20788510bdf0fb44df83f710460ed4211c42f089d103e2f7882d0da600fc309860d11461f1c20787b30846217c3f482b90f75103e369803f104e0aec16687e90f760fe40b383f7102222a41da840e8bdf20b4369803f104e17cc2f785f10fd21c744288613103a1ecc16682cb0f761f1c0b383f711520ec4207481d905a17cc3f485f10bb61b4c01f881d08461f1a369c0190da520762dd882d10a2184c15a88a30fd2183416c80190bde00fc38e8889122e1b6c1d88893103a113a42fc1c901e20c3430987c7059e17cc3698827007e059c09980a507ee19b44df82170831214628a8ae490430b7c0e745598bba16ec3f9877d0e9e1d6c3aa889310ae223c310831506261764493807303ee15643d847e78d8a1842391c6430c2114fe1d883bb00d21c7429f85050ae91aee1dd84548d0b0afc416459d877615e22c8c4310e39120e28c85070e390a0e12885c10bb20b4c3a4885715020c5403982828833133c49143cb8b9e10d431c43398bf219fa14dc04b0361089621c8633122215ea0d5c5030a221c7208ac227060218fc09181d6821f0a343898473049e1cdc045827080fb20c42c8403783c20adc12c89cd079603fc08a86e5030a120c4da80570b2a038c08781ab03da078c1c881b9006e01f403441ab916a28fc342410f856e1c7439888df116a078a07fc1e101fe04140728aae811f14a414681c910561df4400810f104e00fc11284191092176427284eb09f61cfc3a487411126220c410841710260b4416f82d906721f6c3d987d50fd208dc37686f1056e07844d2825f07f601ac524871d0cfe1be41d8829b0b3a023c0d585768833043c01f88270a5220ac25684b7095e204411b83f707da0ed441185770f821f9c28c842f0e39089601f88270a520a343be89870e9e1d6c3aa89bf07da224c44788231042176416f84af095206743ea410f861a14a42ff828d10561864289810f130e1d5444788510bb1043e23785290bba0a340e4882b1002043c42f838909a6210428083fb08321c7c39187b30d7621ac311876510ae0c54189807303ee0892435c82b0efa0b4416f82d905c20b8c3ea87e90ce22694035871d0cfe16942ca88c1136d217e289830d0bfe0a3430c884910a312b411b85770aea110c1da89b6821f17743be88010c3a0ff442086251202043c3ad8857062601cc0fb87b090830e2426986ee9043177442b8313062a01cc0fb89270f61206e14387c6900b17742fec85f10090f2e2fe80e707951e6e00c864b0da517ee2fd85fd0e391ac61da84c30d61171e328814d028a171a12bc257106216ba374c5cd12590cf619e86e90cc918264bc860e8917191410b8907062610e44e943f58632043427b87410e8e1d4433e8a2d0ac6112410187cc872b05843e3431f8cc2182a00cc395063e1fcc2f785f10d1a102400c85a50b6218243f7431f8d1a0e5418f83f50302031c3e343f58d1a17bc2f8840906f60c7c2f985db091616ec0ae83f504960b6448480c70d7a213c40089bb11261b7c0be82910526188c3108313080a135c51289c883f31e6c0fc40118f360042084c79b0211035e3cd80d685cf1e6c17348158f3621f2409c79b10d51fe63cd881a872f1e6c1cb47cf8f361f3a0aac79b02a915763cd855c86731e6c19c44498f3611222e4c79b0b911d763cd875c87271e6c1c942838f360a0a11cc79b04711f363cd87cc8c9b1e6c326437f8f360dfa22fc79b08bd1fc63cd885088ef1e6c23b44e78f36139a3f2c79b15ed1f4e3cd8b148fa31e6c410458b8f36162a3e2c79b14211f0e3cd8a5e8f631e6c42047738f362b12098c79b02611c863cd8ab68d2b1e6c34a43358f360cd237ac79b13e91bce3cd89f88d231e6c34840df8f36037a378c79b10251bbe3cd87208ddb1e6c378436b8f360daa331c79b0cc51ade3cd86b68dd71e6c37a46838f361a0a33dc79b0cf519c63cd86708ccb1e6c377460b8f361992092c79b0249122e34685bb0bde17c42048019063e) (q (ReplayFast.packedGroup 6 0x5de3e78449118905c63848123099607040f5882f02e2208c48b81230b9e10d40bb83d9130a0a8a0bbc5b50b560f041e181ab02ee12120b8c79f05161fcc0f5882f024616d403c8305105a143c00c860f06aa1fa406a88630db605c2182c5ff01a107ae1a98123136e132430c81c10b6a06040f58305040d0d562da8019056a183a1a9c123035617bc3cf41c18f3e048c2da8181076604ee2f781aa8247048c09d80790f76070414587f3035220bc2ff80d10f3d06a641385bb007e231c2ee86a30e9e12b425b889310220fdc1da83ed10460d3c1b181a90a52187c215844e8383228c416813b0246245c112882f06aa07041a94355824604ec4168225105e0afc1a9c40f0fe5089626285ed0d7e1ba44588431044a244429f41c18aa60702159c145055310dc22a413b86aa245c154879f00f2034409d81230f4e20441da841910a210c4227413b85521e7c3d38811104e12bc2de8123042e244412087f3118a04ac09d83b508721152154c82f06aa209c25785bd024601e43dd85d90e821d44463840e84f714ac3f441c18fce17c4428848082e30b2c15a87b312761fa2091c82700f21eec41581710fd20a1c3ea8123105e0a2c3f982df0395048e41587d5055212d403c87bb09e610141aa882b0bf21f5412c80790f76087c4a787490e8e215c33e81c11256158c3d9827b054214a44d98123103e0d4a154c77d10020ad415982a9105a1ecc24587f2880b20ac2fc87d5096a01e414587f3125e253c3a4885712560f2c07e417182e220ac41380790f760a1c3ea85c1115a1d243a088570ea220e443786850fe505c61458170859309442f482fb05261a9c20286d1085905c6413882b00f21eec3f9879f02e220e4384417180f21eec0b8882f0dba1d4443780d111462a4a0b8c2d9039501e60b884e500f220b4164861286df16d40c3889e860b01ec1da42bd860a10e431c4079850e01e207ac5bd114a1d243a088570ea20b5c3e682d50c9901e60b884e500f21fa40e4877d10021f542e080f506de0b1c15e87b30fe61e041c58a81042e111c3e788a4888f1df44158283095a12cc2be83b510210e2e16985c104a2178c36d86dd0dbe26ec3a8888f0522280c30288a5129e13541c484af0ddd0dbe3ea80790fd205c4272836f105613d41c587d50a460d521b7c17901ea05c4272836f096612bc4088827046e1a243ec8655135e07b44e6871086df154c03c87e90efa0a2c14187f281eb01e43f488010efa05c41aa82510bc60b4c2ae81550ff21b2c431875b0d021b6c302829105260c541c4840109aa111c07a86ec82e305c403c87e906de20b42f186030eaa223c2b98517105515ce03c87e906de20b42f1828b0c0605c40e485590ae620ba2acc7f305b215622b9c2370ae625a425988110b7f245c20c45738a82210a291c5c104a21df440082d306fd145e1c5894f0e110e2e25a84b1104e05e44b2436f8592184c0b8c171105a228c16485210a1a278c38e41718e1201e43f48171095a178c1c541718b8205c4289882b00f21fa42f1836f102212e4425436f82e2144c415851f0a161c7403c836f0f3e061c2da87e90bc60ebc30183ed10e61d3c411846307aa23e441743af8b6a16b412e825b12aa1b921b7c1710a3e142c38e85b50b3e168c1b7882f11f203f21b7c0790fd205c4289882b05ca1e7c2e088050ba61e8a0b8c1711056209c03c87e90bc60dbc41785bb096a212a1b7c36f071e0244411891713310dbe03c87e90bc605c441586030eaa223c2ff836f104e1c7426c85f5096a29e43ea85d10c6a0ebc41185bf10950ebe48b843486df0dbc1bb852282e31e7c2f7848280f70fdc3cf407986aa21ac03d8079105e145c01f817100f601e44178517075e00fc41384b7046e20442b980370f6515ce09983f7083213944f78708875f209c41584b5075d145e2ee85b5030e0e743d9828707661f54272879f05be04cc312407b80f220bc2dd877d100201ec41584b110d60ebc1ce87b3100a243417082e30e921d0442b87510f990ebe3c2820e80f701ec41688a30ae501ee03c882f00f616d4413803f095e05c6486874910ae00dc3d985c5128901ee03c882f061a07240bc828712b21f5414282df0f662bac2ac807b046e10644db407b89ca145c480882c80f301e42fc807b0c72173c07ec82301230fb43cf407b856217e404880790dd216f416888ed05e21fcc01b87b302f203f418a86df111e176425684af00f6209a07ec1330f3d024603c825905620724415827b05a20c0417f88ed05e20bf43f987d5075e209c53c874910ae02443d981e100a60a1418a83130256085c07e89e9053205c40f1409190560ac412c807904f60ebc41384b5012221aa1d7c2b104b201e413d882b0bf218642da85e7030e0e74532882d0f66024425c84b110221734231872512aa16bc04986e484f717e431c829f107e18ea048c77d10020bc417e87f30faa1f3c4a740798122245c03c8259056209ec3cf83ed137e208c217871d075e116203cc28b0fe6024412c82b100f20b4415085f9105e171616f870880f321ac14587f3025610ac03c882f110a13e203cc86b05161fcc48b812b04b20ac4048827b0bf222ec218843511e22364492871d1046172c45a80790faa08f43cf882b01820c5434b8827030e2a3227cc5bb12c5123e2158431085e20bc2e2896287c3) (ReplayFast.packedGroup 6 0x22b427784b50e82212c34587510b0a181c1e4847885b70b6c37f445d8e36218c298818f05b61dc21c5c3f70c850a4e44188570fca2cc455182dd0f89044645a845481bf170416982510db6218c13f86df111e1b743a889bb0bc6055414986030c0a0444046838b08020e2406f42838bc60b4c12885c10506212c27a837e88af0fcc01f44498eee1b4a1abc3571211111e2ef85e10cc9103e22e842c880b006450343f58ca210621dec645113907de10181f7062508062498497040206421c2c26f08fa27dc126824f00420e121dcc9970f750ebe263846a86fb20c41be43958c8a24fa1c9c5b1126d0df6234876a80cb0ee403243558a36142400a41fd8dc60c52098c24b05b217a42dd873f0e9226ec44988570262188c0fe858a81e71d2444188570e7e26ec541835501e621b21aac5e905b225da1a9c7490e82220c041c75101060e4a18ec593060f18d431c863d11da084c335411b8b9e10d422980810c6a046c2a48068860b180441542d7903216a40c680bd03810b3e3308720859716c401f42a98ca229320c1c18312a90a062318484844b0a2c3c941cd89fa073210dc3b1068d07ae12e86d8839b059c1de41c1851a0a020d4c7770cad04ee3a4874111061d4437a40f58e0620ba045c12b11890086011802104e9020e051852c800b01e43f4808b01060014417879f00f21f1c07a87d505a6073a07ac083105601e43e3877d1002067407a87490e82215c441875112ce2424436841702ba04ec3ab82d105aa1ca40d48827098223bc0e08a8f13e2213446184e509ea0fdc24683b30dda16541fd83cb0e3a0cfc18e41c1843e036418c41a9851a12d438987d10c16054e11088c4827701e43e387491106105c48488570efa200404785e306260c544a28837151e086c3e88713104d03d635489bf07da209c4408822811f092c39f87491376215c441829106260c54484886d082e07c40a987d1003e1982002c82b0fd21f1c125828d0efa200416c85e90f3e073c3ea808f104e072c25a86a9072a1cfc3a489bb1126220c0028908811f023c25c881111de0d3c3d1408f851a1df4400890d00221cfc3ea889312fa01f2041c91700f21f1c3be880101ea20b4047882f03f21f542e6830d08ae16943cf808310be120c068408f81ea20b42f1855300f21f1c146877d10020b640fc87d502761884294808f00fa06a43dd413b85b2178c12587650ec2215c36b875106262a0c42e89cb109a01cc0f881cd0f6103d62ff8225081e20ba055c9110af1022e055808b01ea209c25789b7104e1e7c03c87c70fd20a342ec87491106186c3dd82370aa6207424185be81eb1ecc07a89b70f3e245c09d841883570b4c00840f5936e24443cf891707da0ed40a182a9104502ae03c87c70fd203d436e8845015503d604580790f8e1fa414680f5109e21143aa87410bb212b425984af1022209c0d58217038208743dd85130b7d06ae0d5831883831fa416b80f10aa601e4186877d100206ac18a82d50f62072416789e1105a230c50184270f8506ae095813702ef0ed422c40f580f21f1c055ca1d10d9022e03c87c70fd20a3441584b1114a1cfc3a487471126215c33e880d105e03d4045882702ee20b2045c82b0962022c03c87c7051a088446281390f3d022e03c87c70fd20a3441588a50e92220c48481670f76058c22d873f01ea20b412584b10206007c3a3867d0e821a2c42b89bb0efa200440a87b3059a070c30984e50a4211e438e83fb011617ac05584170f3d02ae05987f112ce1bcc1be821b0ad1022e125828d139619e4045865f015620a414981fb0cf505de2f685b1115e139428e87bb10720c1c2e887d481eb01e43e387e9049620ac2588103051a22943a488831212007c3a0875110ae1cfc4dd877d1002178c43788c3109a254c4e5838906fe0b5407a8221024a19c41ff869f14ed03d63f4877d105612c403c87c704960a3440088a50e821d4442688c307120dfc16a80f50e92215c39f89bb0bc6272c4f881031106242400f88c50f3e245c09c86ed0de60ffc59641718bb21d2442b83f5062501e60b8807902ee1394091882b0f7613dc41680190b6a18320bbc17110560a2c3f98079125e06ac2de84b10f7620040bb882d118a1e7c099844882ef05dc091801905960ad43d9879f02e201e4145892f0fe620ac0d587e9100e20bc258891702660fb418c88230dc210d42e7867d101218d20bbc70902e220ac14587f300f224bc0d585bd09621eec3be8801038220b40bb85d88383048c2da80190c2106ae1458079024605c40d581eb060a176c0e0882d10561eec27b892f112a180c2948755111e253c188c07d0fa90c1609181ab03d620b40b88079060a20bc14387d5051620ac3dd84f70fe624bc4d041c19056118c2da84ad097220440c083b309121e7c1c881c0860b048c48b81ab03d6118c0b885b500f217343d38811097e060432e83b309120e4429384d90f0618d41ac843908b20a8e0a4806883d700643ff41ab936e1ecc091846302e216d403c84bf03020ecc244879f072206ac41785bb03d6006414587f3125e04cc3088319056a1b6c3f488930bd20b64310852900fa08543ea8311104507ae25f84630383149c26c82150f4506ae09185b503020ecc23184bf09120e443cf83af03561e8a0abc0190a12183c0ab889e83570d3c47c87830e39))))) (q (q (q (ReplayFast.packedGroup 6 0xee2044c0890771147e35a83b88a3b15541dc40d18392034228cca43077114363c583b88a1719541dc450794920ee2268c1c909a1016e02d83b889bb263c1dc438187020ee224ccaab077111f654d83b883c307841dc444194ca0ee2205c94b0771070e0e183b880130724004415983920562202c731077108a611483b887d71e1c1dc43078ef60ee2013c0270771088e0e48222860726941dc42cd92720ee2163c95907710b0e33f83b880a7014c1dc405180a20ee20efc1df0771076e0ed83b883b307641dc405d839201720dec1bd07710b0628683b8857f142c1dc405780ae0ee20ddc1bb077108ce11983b8848f072412341c5839207120f3c1e7077107a60f483b880b301641dc405580aa0ee215cc51f07710ade29083b883cb07941dc41ed83da0ee2158c50707710a4e28c83b8852314741dc425585720ee211cc2b1077105ee0bd83b882df05bc1dc4185830a0ee20c4c189077108d611a83b8846f08dc1dc417982f20ee2105c2c1077107c615b83b883c70b1c1dc41d78be60a7a0dfc913077106e60dc83b88367078c1dc41918d8e1a941a68191093106ae2f289bc834f01e43e3418d87e61fcc34683f3104620bc23e89be829f0d3c4054127869e174c2538215031a14a412a411b90c6224c52d8621031a2572088c1b3077103ee10f84b51189022e08c87ad0116173c093408b8f3e044404581190d1a1eb42d983e50f4210d431a860d02321eb421a81110116046c15f868d09b203ea08dc11102321a3404585b30c2104661768111044a022a088c6430c9e1eb4067c2ed0f25022e3c6879f02221e3c4d68ab90f32033c3d4808b0b621e9425a814f0f5a243439f889302321e4c2cd81a70f12052c162845308b2184c215842f157a0edc412811b0a4a13743c841a7819e1ea404585b10f4a12d40a787ad121a1d244418add0f3d053e08c879301161e7c2ca89ad07e211f43cc411b8386184c2908aa68233033c3d4808b0b621e9425a85990ece1e541768a7903561eb43a4879111060a4c39a87890a9e0ee40e186130a422a9c218875e82231e3404585b10f4a1e7c2ca82890f260bb43d68111019e1ea425a828d0bb21d2444187410d1621a41dc82ed0f5a1d9c3ca82d10c7a0c0c17e87e50f221e240b082cd0286014c49e4111879626b2045c08b019e1ea4088860d0a56184c00c868d0f220b143d28789096a046448641118222022c1628789055e046c3c84127935a1e7a08dc28d019e1ea408c85d9114a12e425a87990f4a146c2848aa70f3e26b421783c112e104661258749110628741384111819e1ea42028611164e1e9434687970f2212d448685210e9206fc1dc408b81161e4c176868d0f5a183448c84e50a1a1e941dc89730f3e1ca408d89ac81171e4c176868d0c1a18443c982ed0d1a1eb406787a9051a03ec2188aa70a3614841c787a50772116425a821f011503ee3c982ed0f5a114c2278081071e2a9c18385a10822046407d814e81d70ed426185c6819f192c06f87ad05da1e4c067878d05860ee436987a502ce03ac1578791051a186c35e86c31126216c55d82ed0f2609042f483b5099e0fd42bd84e50a52185c2e3828908aa183c3c740eb8f3e0444325861301be1eb41768793019e1e3416183b9080a1e940b384e501d6185c38c888305121cd43c740eb8c96184c28a87970c221e7c2cd80df0f5a0bb43c982c314962a9c2628241051211042e3832108aa049c1f8840b00d20c2c3cc80eb123a0a6a067c855057e033a06fc64b01be14542828aa70862113c28a8505154e10c43258553077615b431d88dd034e1e4a06fc79f01be04461da897a81bf192c2f680df115e164c2be89110872044431c40df8bda192c06f85050a7a22bc2cb859309c6271c31b820b087201a4488859c81bf075c06f879e83af192c21a843108721e84553851503ae15bc20c83eb0f31075e1d880aa834f1ea43cf83ef0a0a145455382ed0f5a10c406fc3f10b7e1e6206bc25105a6178c06f8315150201cc11c80d70522272c0f887b081af170436a89bb0d9a1d3c06b411f84be0bf42fc81a7044e075c08f888a847b08f41dc46578c8a10d43744631898608520c3c1870771062e0c584bf126918a61468b2a89e3141428a840884871cfc44985dd0a6a0b84278413184860eec2bb40f381e604c2311c4b10b76083c486880509ea13a439f87490e820b84171889310ae1d443e68903130e0ff437645138a260ee2155c1dd0b5d08ee11d82ab0641183e21582e50c51180627b89da86df0dbc1dc417582ea0ee22f8c017001a005419645ef8d8224222f5c3f30f4915362a683b88bcf2a943d0417d82fa0ee22e5c313043a1dfc3b986831406117c53886ea8b7f0ed4322844e8b171d043a8874910ae1cfc44985c105be177442484f9123e261c18a892709fe0ff43e145738a4e1f1a2aec3f30f8d15262fc88ed0c7d14fe0a483b708a114c64ce83b88a5b21941dc452787e61e32291c23b0771117615583b8883f2a8c22e86da826f107c09b8898840b081431b42e985560ba228bc3b50986262a26ac0a513c9125e1018b0a83ff07fc0c842a380322a5a0a1c1430545086e1da821a88fb10d41e5899f11b9043e09a85dd121a21243a4874109d613ec441875104de261c08784730fbe1992235c651076a171c0bb4469915a13bc25a88608793) (q (ReplayFast.packedGroup 6 0x125407740618bc20a3408c8061077106d63f480ff83e203fa0b6c16d036a1aac34f4061937e0fb41fb85e107f60fcc18681d30c06139427b8823099a05f4246833f01261434030815b069e073c16f878301e9074e4df83ed07e60a343a7875510c6223c2ec8949095a118c411815b05ae073c16f81d1886a03d20adc8230faa0d3c47741258bc61b6c3a7831506261814426875d082604920a7c1bb05490416082890e827f1944358413d8ba6053a08ec0af084a296208dc5a10b5617a408d411784920d5c43640a583720cdc13940618b7a154c1fc83f300c215cc2da880107721e14456846910f204643a080230bc2177c3a886fb067901862cc859307da0fe41fb89490e7e1d0438d88930ea2029407a806d00c210d447d40a5896216f42ee85fd0a5e083c4818987064a13d41fe8117081d01864a4873f0e3616642c984b10b7a0fcc1fb843507b20d2c03084f710e616242c280df0206124c0528529121e14fc2a440618b32164c1fb843507b20d2c1ee89490e92215c39f871b04d612c42de85ff07f20fcc3f9877d100216dc173806112c2047408189830b1a1f540e88492823b16542cd80a501b2243c18a853f05a20ce404a852080370fcc1fb86ed0cca04cc05289fd0206036c00d874a823312d456740618bc622e439f8893101a03d43a488830e3621cc27b84e5096216f41f683f307ee179c3be8801086a173c14187d50bae047408c85990b6a0f642ae834b00c2242409bc461158d0476233833103120d2208cc3f302321b940ba894082330d0c29640df8bc61fa2030c883082e058448480a90cb5010e02180f5023226fc030864b076a108c02180f500da0462060c7c710b21f52055c82301821f52053c0a7014a1f1a040c433110d001601f8457000a1f1c3ea82df07320fb448785e7085e2a22036c3f30f45018602180f500c213c40364079832e056a036c04301ea018403c864b00da10241d88081098a15f2040c04301ea018403684090c9608bc1d88991074501b6030879b008603d403c806d0156037a03cc64b0da602043258079021b0fcc0454081821a0184325811d0a0a184c3258655008603d4040864b0156020c3e382bb0fc2248208ec10d076a010c07a80610c96102428a84cf040d043602180f500c2037c030804301ea115c3f740df8fe626fc01f40ab81ea0fcc08c40818fee115c413406d8c960202030c0610c9614140364081876a130c29d406180c2192c036c04301ea090420c89bf0231018628a8092808701b4021851501bd010e021864b0102018419b84588103010c1dd88dd0bda192c32080ab0b2610e44a34061846226a2021c5ed0c96043402183b112be0e8c0408061027a047421a854100d20d4453a8752808701b409b80810e3a10d41f28042827b15141028578810304342f6864b010104de08685ed0c9610c4040c45301020c74320410d8a2a01b406fc0df0b7e10d4218804307ca1c7206fc9bf011502ae2f686390c76164c2b688ae80db14f4325806d0c7602ac34488dc815714f432585ed0a0a01b431d86090c6a167c271829701060fcc06f4083800a1fca036c5050a7a192c21c80ab087214142f6864b0776190403485970b261eda030c64b0a2a15e41d1895f040a0e9200ec0c701ea00743d489ad07e20fbc21a85bf0bd500763d584f7043e1e543b380830dba1cbc1898319021a0dac3ad88830d0e0d14051833b0cee018409b813d0c1607ec101801d07561592030c36b0eb6220c1a287950ece028c19d86f70d321d543398687043e020c36e83130632043439784f700c204fc3058425143a07ec2c383cf03a60e1c0fa406186d61d6c44183450f2a1d9c051833b0e4e1a1c10f80830dba0c64397835309ee031c0308a3d00da074c26b837286d7087c3b3879501061b741898319021a1cbc1a984f7018e27c4303830f02fe22cc331836b08361a6c395813f00c228f41b9c8b90a71020e422808286db0db441e83730e16102432788e08367089c0bd81b28d4f0ae438e4697851a1ef234ac17b0a31172e3e587d500061f721dec3b50779034e36588630ea21b6c0698315128a04b42e542dd8dbe1d545518a730f9a0b74326420b8416243a2c7c15d02fa087c52e45878b1e161c47f82708d1b04cc487414b8296243a30dc2890c351a260a686ba821f16ec1258909109a11d4087468584b6238a340c9010bba188427c83fd108119fe09787b082e316f4258821f02e119ee34a8667836e182a32fc513119103ce07985e905b2023a074c5b31649011e0748733044e011c0344655846e106215ec5d105790df60c088f706920cb21bbc377078e0df20b9c173032e06c231ec3b10ccd0c0e18181f11366024a30dc2491481183e3d583f3105917ae3cc83f31021179625785d90e821a2c22d84790c0e212c1c184468127005c04943b98bd6209a049c015001a1be2019c5ab012600cc197411f823e0ee211dc23b0771171e59483b885470a8c1dc4115822a0ee21cec39d0771072653383b8806f00dc1dc41578392055a1f0c3e10771120e24183b8850b0a141dc459d96020ee207fc0ff07710ce619c83b88027004c1dc456f839224ba113c2270771121e24383b8808f011c1dc45558e4a0ee2115c22b0771153e47283b8800f001c1dc452b91aa0ee2139c273077114964a683b88a4328ac1dc42e985d2) (ReplayFast.packedGroup 6 0x1864400877d061a09ac0d486c50442022448780a701990226416808f0fd2014401f88270d521d2444180c90efa200410b80c304420954292871d01120274066c6a90e92220c42b8397082e1c4c13a40c984aa00fc2f9815d02de05ec43f82670192243c07282a50372076c0a18100819309ac0538274818709542f982c1037a11f430a816f0b3603ba002c0c90012014401f81a7104e20b4061808f0fd2095404083050d521d1c33e84b5024617cc30c8b270c26165c2cd859309ca0b041d382b70ac21c742978005033a128c26389be8193002402883de8187014401f882d061a02ce2b7808187ee010a028c82d011e1fa41868111089215ba004c82d00a2002441384b5060a013648b804280130144256882d011e1fa42f98619061a16c406482910a1e146c28483050e3a12c425c84631022060c09e81dd104601f41f4804d0f8e0ad40c08009074e09dc05c86e51366065447a83090b420202026c619011e1fa441685f30b62032428785090a361c740288305096212e440884630306077403e87d505be12b409e882307f60a4427285bb10021df413583ed123e225c36d86dd0dc205940af886311261acc422867d0e7606ac060856501861fc405985330cc21abc026407d88c601f44188375081a083417c82a6819320b42d88051095a023c3f485f301921f1c0668043060a12c425c83b30702226c465881102ba00d413388970faa056c03e883107a2022c11183930b1e01d448782bb05490336416808f0fd217cc30c830d03521832064c82d0b62023c2ea87e880a301ec416808f0fd217cc2dd88010efa010c18280c90f8e17643a487410e8e220c345867d0ad2159c27285290a5e036c413886904aa155430a85970b36164c07781b914d20b4416f87d5033a026c1cd84ab09460104066832d035a06bc02881ec81df09542f981d7054a0b4409087e5044e243c28380e510fd036e41685b1076601f40ae846d0fa903264168043060a023c3f488a3056a17cc2dd85d90e8e19f44ab8568811f023c055c3f705d9023e416808f007e0c3414780830d8a0b6405587650ec6215c4478313043e22e41c040ab807e0c34147808300861b1416c85e90b762414310880d121614a41c0807d043e172c18982510db6218c4dd83bf02260f4c164408f905a010c186828f01061b1416c85e90b7620043be80ab104e12d42fe81fd0bb204e439f8749011e218c4dd889310ae1f1c4858397050e1a9417d85ca81570c3414780830d8a0b64055876510ae2224189890f043e0a8a055c043061a0a3c04186c505b217a42dd8621101a14a41c084c108c601f410f85cb06261b6c43183d5077e174c055409f813e209c176800f01531f1c18680830c3217fc32985530fd220043be80d70e11027e2ff82ed061a020c3f485e90ab2181430c86530aa6110c16c85bb10021df423786810eca1d8c42b8883111e259c18983150bb2085c03980d9137e12b43d8886d076a07bc3e38577087e1532017c305034e191407a85bb008620b42ee802f09ca15ac2b885130906209c01f86030eaa223c2ec89bf00da12bc21787c0805f0c140d3864501ea0bb43e38239060a069c32280f50b76027c2ec89bf00da12b41da823702f215dc0f681e5037a0bac1b7802f0a2d027e18287c7006e243c0d3864501ea1d2442b894505be206c3ea407190021df418687e9010603cc01ec64501e900961b283690a01008633387b0801f003c1f98800801f0a341fb83ed137e003c27284fd09f613bc2758305076a00842ec84ad095e00943ad8765015208dc07a85dd0682261c01e82e307fa03ba01ec3b5077a15dc4e880f4804b0a3401085d9095e12b41f983f7137e003c27783050efa074c1da84fd09ca215c44182751212204c04e80d9121e0c6410b85770a86050c0da402187e60a341fb83f9137e003c27783050efa074c27584fb0e7e1d243a0889310ae220c3458751082e1f6c13a826f070a23f439384470cca0364257809f07fa0c6430f8217077a03d2007c3f707f20fcc00783050efa0b9a007c03d07da003c2ed85dd0bc603d432b83950fd60b4417e81cf0fad003e1f9803d07da0fe44df877d0aa6180c3ad88571106105c3ed802101521c9c07a802503ee14dc1b4800e804b180c3ad88830042105c3ed87550e2a19d442b874f11261d6401e828d0c42187c170800f0806009403840a98bfe0ef4068823680430a342c6858504de11c4425400f90ae1f4418a82d11106105c01e828d07e60084137800f02c619a4193807101ea02a42ed844701921d5444786a9060a0fdc1ca40c9851a10743038395070611a418240a98412180a038c28d0bba1cdc09a402190ae1f4418c8217062a220c20b86750e4e1c1c01e828d07e6162408c860310960c143a787550eb212dc449871507ee26fc1de80f505c61bc4216807100de187c29b8367004100963938417051a0fcc1b28369013e188417082e30de21f4418c807100de0086064816b0152008401240c98492093437380c908fe09b406d409f83ee14da01ec28d095e116c4b485d90b121cfc3a4874102061c6c4418751013e00f43ed85e483a70a3423a85d90e92220c20b87410ea21cfc449871b08e613ac27d84e5137e0ed42a9816302d6059c1f983ed100208dc26786550aee191429480f50bba090c4108621130e187c171855107fa))) (q (ReplayFast.packedGroup 6 0x2a2011c30d000a17fc30c8021007e209c00781a70ca6110c2dd88c70d461ebc3a784ad096e224c40883b500da174c4c5834f075e0d8c01586e5078622ac1ec87d508562772010c0230042001417680470bba16ec2fe802c80471df4400800505da00842ee82df07ee188c1f6815b137d008601182ed07ee0082011c00505da011c2ee82e110420fb44df87d502b614d43b2876110ae1d4418989451202085c10c890f09ca027c0be830712860b0a010c3050efa200400282ed008e11bc01080230faa016402d805f00e21b7403740718bba16ec3a886050d021d9442b806f862a19fc189405f860a1df4400800505da011c237802100461f5402c805b046e05f4289809f099617742dd82d105c6009434187b1121e1c3c1f68133063226fc36d86dd076a224c3a88577140614a4530405b8efa200400282ed008e132c2ee85bb00be0b4416c82e30de21fa434181b70d7a213c449875512021814272845f07fa26fc0368a030c3e0ed448785290aee04c402d405f808e001417688010efa01bc36e805f12d501be3be8801000a0bb402384cb0b760c541898945025e19ec10b888306820ed44df405f89da13fc2ee86db0dba224c422875109f206dc30283fd0cc901661828047000a0bb423785dd0b7620043be813900b20c5431286db0dba224c42287510c4213e430284d307fa0e2434081b70cc901663ea82d105b21fa402c890f00be144c0be82370049017e487800505da04e40358801099617742dd821d06321b6c36e89bf00da224c3a883b51202181427384e507fa187c294857700b708bc48880410286038c21b812880b30014176813900d61df4400804704d6186407880a707da26fc0ad83b500b2087418c866d0dba05940af88450ea2296420b890114061dfc1c487f080b3132c289817d046e142c2bb871103ce06f41754021860a1df4400800505da011c135846f0bba16ec2ec884b00b21cfc3a4874100e203cc27287d50e36215c44186930ea2105c302802100be04e418c81fd042e087403782d102fa009448780a71406040c07b83f907da26fc420824d01c2056c0c8868e804b097c18181f1059900862dd85dd109617643a087510c0a0e243a4888300b60b8c3788671004206dc380871f118a0094099842880b717742dd85d90e821d4430287491106215c39f889303fa1a044a2812f0cf5011e18680050bfe18640d386530aa61f1c23788010efa011c38480598bba16ec2ec87410ea2181439f889305be162c34040478f8e16d418680050bfe18640d38653099626240c0844305da206c3ea82df008e12cc40883b501ba1c7402c84e511ee0d242468a3b14aa1b941da806d085e1fb41ec80cb06b624440d8870d0aed016600285dd0c0618943a7812b1126123c2284047861a17fc30c865308c623242b589bf0c6201b2011c5dd0b760b7c011875b0eca2404302862109f20e2434084d307fa011c22280d30dd9011e2ee85bb05be1884124873905b61244313402385be215c44186cf123e0c5442c86b90e761ce40398087003e042c0f98151063d0016176800500461f1c41680ab00860c142dd8047104e12d4354816709e6014607d80d90d59011e02382df0faa0b44002882d0156010c186856f060a023c3f485f30b7618642d88051096214bc45c88c50e8e04cc33e890f0ac60aec4ab40518b62097c2f98831013623bc1c983d701320ddc03e83c6808f001401187c7105a02ac0218305106e072c36f8827111e22e4016c3ed137e20840ad4023905a02ac02183050b8a0bb40118827050e1f5401686db0dbe218c449888f0b76176445c84ad137e01b42318126805b20b404787e9056a008c413830d0156228c3ba85d50a36102417685c504b2010c002856f062e011c3464023905a0bb42e280ab00860c34002856f060a16ec400877d096a13cc43a85d90e7e1d043a388630d1619f42b1857f050e14cc3ea87d30fa21a9401180c50325008e13e877102d2094a002c82d0156010c1828005011e1fa42dd877d005a243c02880590f8e228c2e2828702f2072417687d50222016c09988270e3a21d425a8a7907f601dc2ad855f0e7e1d0443188930d1618840d585890b0a09f413f847b08f202fc0a88023066a0eb202cc02d121e023c3f4882d04aa17cc542826b105a02ac0218305000a16ec400877d08de12d401f8133014e231403b80cc80a300b4487808f0fd220b412a80ab00860c142f985bb10021df42ce85b305962a143e38133014e12d40a980cc805b023c3f4882d04aa02ac02183050be616ec1518a85006e12d43e385d90e92220c064802d00b2149428c82270286160a016c08f0fd220b412a80ab061a010c18280370f8e02242dd85f3150a12d42ec874910ae00b402381e110021df42028409058203ba023c08f0fd224ac4d9402d815620b42dd8043060a023c3f482550be62a1425a85d90e92215c01b87c7011207842cd825f04ce126430a87d506da0b0416f80570e3a0c5c0958a4e80130adc3094005905a0c340048051007e02cc0048051007e0fdc0048051007e023c3f480050f8e228c0e48285101e20b414387d5042e05e423e8255104e17cc02183050b3a12d453c871d0baa1d1c272867d0ac214bc1f688230ba610bc1e088911436104405c8095005a0f8c34a849b093a011a002c0050012014401f8827105a) (q (ReplayFast.packedGroup 6 0x23ca016c6b9109e1d5435e89bb10c6092414682d30bc617bc479884d04fe100427a86908017002c49881d48057050c4874029886203d2012c3f30001008e00083f3000a022a00fc64301e9006e05680a10fe1004601c803b03821dba007c2990365002e169827c801323b407a400587de000648b8009000a03d401185f900161f542e882fd0002132c32289a3057a18e448884310c7a1c72000c00501ea008c00587d504be174400f882d0bf2003c400877d060a05c400083710022066421e8a2f0062045421a844d0872112c0348055010a012c3a94011803e20b43be8029001e20040b880090046002c3ea800105720dec45c87410ea227c43a48675110605f4258800501ea0bf4445811f017a1e7c0128061121e287400d8a58800300a400f882d001e22e43a0875113e21d2444188570e7e1c6c3be880102e212c400585bd0022243c5398a030c9a199435b86a50056000405681ff04e216242c6879f0c06125424b87d30aae0c62015c8010efa1d2c3f081028023001407a802300161f5417e825f0605002e00f882d0052008c0078009000a03d4400877d04f200b40be800b060a12c445c87cf13060044487809d05a207c40f08aad0dca015c28c814301fd002e0be84cb0c8a144c11b850b0caa08ac31e8347001600ac0d081b0805b00b400fc029000a03d401185f9001e16f400488010efa0c342d88643008600bc26e83050faa15bc258841f13062314236801f02be00d448782bb0e4500d605082ce806707c4487402f85fa17442fc85b10c860d8449283cb0c72137c2c840298046003c2de8009000a03d4400877d0f8e069c3228643060a20b425881710bb20e74447890f05ba1c22011c00f001211bc00280f510021df418687e9010619143218305105a008c3e387e9001e0c14258877d10020a0c38440238bc612c42de824b02c205c44a489690e7e1d243a084e909ea26ec42b88830ea20dfc4e5890911860b5400f87cd0dda0ffc2008679052a11840b6400f80f626dc0078599000a03d407e85cd069e1c12007c00f0012001407a89b700521f1c017802308c6173412c85af097e061c2208239007e00cc206814e8047001407a8009001e26dc01487c7034e00bc01184630b9a09642d784bf0a5625bc15a803700ea289c152862f0946056428484a4805f00a43e389b7001e002400280f50fd200bc1828035105a14ac4b780371046010436d88630f3e03543844041800a03d40d386430f8e0f6c41c83cc806f118c0c584bf0b9a0d3c0f587830dca1c741e08684806b00bc18287e90052002423189b70f8e062c00788010efa00d43a7875510c6223c0aa87d50122095c41183c31102067c37240358bc6180c43784e506dd00be01481a7136e0024231800501ea1504318883b0c8900a600280f5061a00a4411802f060a00d404183e90c8900d60178305001226dc25f800f08c6001407a85cd006e144c32f803f11ae05d44338034806f001407a8009005e0c144db84631182003c2e680370e3a219c23181830e9a1b9201fc03f031205d4372851f114e153c38e403f897e227c28686a6805f00244db84bf001e118c00280f50b9a060c01f80470e3a00bc47a86e5078a0aac0204047801226dc25f803702fa143201bc9b70012001407a8029104600b401b8156807f00244db800501ea25bc4538023057100be00280f50b9a002401788cf136e118c0c184bf0cba154c0148823001e0c3401f81dd0b5e101c1e288d10dca12242aa835b06b205cc123807f07d2114201fc00501ea1734004802f119e151c4db8463030612fc32e802910460c343f480830082234437283b309120d6c0b9803f0faa098447481c503b100fe00280f510021df401f4041861a020c3f480291046003c0048463000a03d42e688010efa0f142d78263007e1f52017c00501ea151c4db800908c6060c0148823001e1734400877d061a127c0cb819d0dca1f54017871d078a16bc13387e9010600fe0fc882d006f0fa4321402f897e118c453833f071e06942444029801226dc25f800f08c6001407a85cd061a0d3c10a878303060ebc37280290b5e099c04b80830c5a20d2007c009000a03d41868595003217d42fc85f701061c74315800f0cb21cb425e85110502235c1c681a30aed003e00280f5061a17e4041862b0012006441685f50bee1c743f485950c8a003c40888a709ca0ae4426856f0eb6215c5408310801f0c3400280f50bf2020c32283050c56002400c882d0fd220043be84b905060c42004c009001e0c1400280f50f3e245c02180d0801f0024007802d800a03d4011c0d10f3d003e007879e804312d414688710bb1003e0048827000a03d4007838b034d003e27984b5051a059c02886a880131e7c413800f105a0204416800501ea20043be8305004209541fb8643034e1aa43a4802305a223b43f2890f0012070c0a48053149e1c72011c00501ea190c2f683cb00d90086416800501ea0c341c58082801f209c00280f510021df418685ff001e069c01083050f0a196425a80230fd2178c4268283023221cc3aa87d50b7216044df806d0e2a11e41a784350b520ccc1ec85a711b60104025835e8047003c3e38037060a003c3e388010efa21f2010c827001e069c00280f507ee1912002c30d0c3200142ff8021104e00fc00781a70886194c2a98023005e) (ReplayFast.packedGroup 6 0x122026c34f1126218c1728825077e046c05e4049819e00b2018c28b0ae602b41dc802d02ce00c4463875b11061ae402484d5117d00c6056804d005a00dc0188305023e0ee426a83f90d86216c0b38043102e0ee401d84e50c2e04fa024c02d0772231c3ad8883009200d2026c573015a01341dc8167005a256c3ad88830d721db414480a0815b15cc05680bb077200b4463875b1106186c43b40bb877200b4463875b1106059c0678929006902b618280ad009a047c021802d006e1fec09f8aa8809b0c1402680f2815b0c140168037015a010c08f87fb0ca2052c08440ad814a02b41448a40815b00b41dc84af0b760492052c02d01430fdc067408380b60184041809c813f02b414e40758bc60a3408c407180ea0904038409b943a0302016c9170059025e07282c7016a03da035c22d012e027202ac09501ce0404070402d805a0154035409981b602ec0824055812a022c18680548113049c1dc402d805a183a03ec05b01fd01ce119809a805b01ac1448073060a00b4035809500fa0cdc03d80d5013e026203ec06b012a0282039c02d00d60ee4064828b00fa12d40398059012a11740528273053e05142d1812101a101f604a807d011208ca03ec089013500b6016806b010e053404a86bb00d601f403f83b9060a032614589a70d2e048a044c4b5051601ce0e68572805b01ac03e81d11326021c0a6807f0772025401689a70bc60464064402d86360a2c03e81d1132601cc043814d00fe1e3c3c8878d0bc60464182802d0ed20222073c09500b2030c07c809d0b46042a070c14b01860c8206ac07b01cd034604a805908ba029414f829d04ce0342064c3ed137e05dc41940a188b2114c1da809f83a21d4a04dc14b04160c82048c06f00be024404d40898a4602541908089010e0eec11e80d508aa00a4553408f81c2133c1da8237007a00ac03d857a80d700d41f9808b020600d41f983b900d600743c683f10bd604bc0e8828707e6047c3c7808f011a0c12047c5c10791023601e898480d700d409781d100d60c1401e898501dd01ae081803507e60ee4097806b0c52047c14383f30ece04a43c6406b806a0fcc08f87670f2a074402d878f0b82023c18280d7007a1e4402c808d013e0274035852900ea0b44257845b0bb21cfc3a0871b0ea212540c780a103fa04b423b40a181920384077408f87e61e3c2e087670f2a047c25a80a109160a0c3c680ef011e1e42097c5e707ca00d2047c08f019208d40254129896a13bc2ec87491106028c3a0868b065227dc4bf884b0e26108422340a189de12d445687410d160ca43a8874911061cfc4318011014627dc08c830f0e26111a004c1d100b601641d483b70ac214a400480a0824f12d41824125849221ec43b408d83a2016c02c809f011a0272090c0290139006e146801a811f09640474103935600d200dc5d902421d0409d875102c605ac5018a190fe2006c12781028247178c08c4121884e13ec4bf411f81161eaa07bc0b70df1023e065808e81cb0164009408f811e03dc03440e1807a05da046c213011a01a2038c0710986038452980e4821305dc4df402d8482131401640f9829601fc06182a8805b025407c400b85a600942f1824b005a042400584f5016221b43a287790d7a10544dd869081c70d3c2e985970b36038c10a87fd09a2260208ac4db09b20852009c2650025033605c80db019a22dc0ef829c82270d3c2e984c7094e12840cd84d90151043e2cd80b9021e031448d411183a20b5a087c59b05d202e406d80b28217016404c829f013a0de4037408f84b2023a059c91b016601a207cc0750af6294c1dd80e481ef016404680f8811f016404780f681f300cc05982a081cb01bc03a808701ca03e2080c097045903fe0e8809c81f70fcc01a40f980ea01c404d40f783720a7a07ac5990786060c19740f387ee1eaa00ac503002903c607789b6802f0a243ea40158fc617c400b801506560d7204fc1d100b6027a077c9bf12f503b61f980ce810f0224043806881cf133c1da86511141039603785a500c2017c2f884a081c7165c2c984a681c3130c3ce40dd83a2114a06dc053019902f621580bd1069004e01981bb002602e4152408584ea09bc058824d0fe1012e02583b700a6021206cc09700d1035615883e081a71d243a088830ea2043a02ec0f100b9034607880ec819b040448740cb83c6243a064c149121d031e0a0890e80a7014c48740b7816e243a062c147121d030e156890e817f0b1448740b5816a243a05cc0e7121d02ce071890e815b03e448740ab8c320c2a054c61906e9028631f80f4813f18d407a409d8c7203d204dc63701e9026631d80f4812f10e407a40958c9203d2048c54701e9023e17f80f4811b0c0407a408985ee03d2043c2f501e9020e21d80f48103152c07a407f85e203d203ec2f301e901ee2a280f480ef14f407a40758a8203d2039c63301e901c632380f480df173407a40618bee03d202fc5f501e9016e2e780f480b317e407a4057849225b202ac3ed031901462d884e0808f0fac01a40418b6a1a12009c265002500fe231818a807709041fa4039846e1472000c457000100de0638000806b00043f940318ff600be021830480170924012828d05a6178c00586db024a0c544e5810b0daa1b3413f400b8bc60b4c124828d10c626ec005827f011a)))) (q (q (ReplayFast.packedGroup 6 0x3e10580b900620a84010800e801b00040248233024e00342ca82e90036004c0d0829a801b049c02480fb0416036c05e805500621c72001c5a50b5a02a403140018002009c0008003122e00d402789ac80070294000c289122e0004020828b008600640338105024601d406280ff01920384001806f003e020407481c5009a0144195803f001a00a404e88530cd602da028c01900ce275408c404d80ea041412d8078800700040208917051600d401780030fde000448b8041051600d401780030086031408587f48083245c0008041009a009c027803501160f9c2f3404d922e0004020801f00de0064033810f0102014419b804d00a60c6c3084053803e01bc00c8067013a02440148268809f0ebc039404d803e0064157807f00d60c82020c9170002010408680348083245c000808b137e00dc04580430c9e0fcc087869700ce04143ea87c701361af403680a1009a09ea01bc64f0032019c05f86108017097405a81248003245c000800b051600d40628069021e041403a80db07220f942f38037012604540774037806a01bc03083c1008201cc077400b80020a2c0524001800215cc005860f122e290401b8add00a62b744278755084a02bc4c1866f0efe280c3da804f07e202cc19186c90cc9014e4278755084a02bc33788b3066613940904037806a020419b80950f3e0374036402b813203b2000c60f0ae600dc00585dd000200d41cf87ca800315cc0058001136e17741cf869c800315cc005869700560c140008a290eb6220c50e8859148100062ee8001073e2652000ca1d0bba043c08287d500a61e7c42c855500da1af40008893017500ae087891708d5009e0778034801703c448b8027005601c406380351482183c066803507e61e4c3ca87670f22002c06b40c780e200d406380cd87e600743c940c7806a03944d6807380de04140e8834f00020f62038c527006900ae48b8027010200ac087809500e2183c0238305009615cc06180730fa9030e06e89ac80e704143f4879f10de01b43a788630221012e04a823300e6012c0434027814a1a5c48b814b004e15cc0618a40804f009c52040c3821e030c23583048187043c029860f0bba06fc27b83f3135a180c3c8804d0e9d014e082882d0fd21e7c2ee82e507da208c2e9834f0ff9009e48b86970186009c02980c7027e042c4d640c7922e1a5c061802700a6043c01d83050c1e17742b982490c02057408080eb01c626b205dc105047d014e0878105105a1f1c2ee805309ca180c3a788930f3e01b41d78001047d014e12485dd021e00ec182860102ba040407580e301f9009e0a5830d00a608cc06780e70c1e02ec08d80270e3902ee06180308113015405d408180de020404440c580d201d4084401180221f5408b87e880a7082c093823301ea07b4029801a806302e406680c5018e22dc018410b820a044a076c0ed020e07b207ac127021102260cd810a805b0224182400181ea000200ac0150001002e016800a825b0df400041298c7a0002020c0410001049e0be8000824b102c000412387020002090c487000100fe01f80008237171c000411986aa000200cc0190001015e0168056821f1304000410b911a0002084c3b300010416231800080a301440004101913e000207fc8eb000100e601c800081f7143400040f98a16000207bca09000103ce460800081db14c400040eb92860002073c2bf00010386284800081b7122400040d389920002068c5110001033e15c80008193146c00040bd890a000205dc48d000102ce01684ba8157119c00040a988ca000204fc54d0001026628980008113132c000407583020002034c5b50001019e2d8800080ab0cfc0004049899a0002023c07f00a900b62378001922e0002007c20b116e0bbc00740218416031c0628229116e01a40dc809f03d1006e105859b0b2a0ba4059400f80a6036c0078098800300043cf8047005a039c0108035105a006c02480bd10550126119814b0416194406483bb00a61d0c04c402d80021e7c024802d008e20b400d80350296008410588010efa16ec1dc87e901ce1f1c03a80d3109a0c1448683f90e9e0aa425684af102201b444982d1015101260008047105a00d42728785007626fa023c01b000200d40a58021041600b4021864f051212044158089034e011c03987d5056e0b0448685950b321c7439f810f07da200c43188930fd2208c05589150f7220942178067009202de1d08454800f061405b8276800300b407680bb0036052c0108001019e0c140038572819f02f405d401b81a2038441688010efa033c1dc80e70f8e006c25784b7011204fc40840e78516033a070c0cf01a2010c32782890112069c3ea8a1d130503460688001805a00041f9822481a30fcc05d80ef019e0344182802107721e543b3878d037e006c25780ea81a30ee425a802d0e7a0ee2067c0a50059032645b823a817b0ee4537802c815b19544c28293056210bc049403180d206e414e4021805a0084018855301120ee4279820e814b03ec0674021804200d405d80a500430a2c2b980ad00421f5414480348043008405dc3f3023d02b61dc8167006200b42a980890b76092442385d8804300c41dc83ef00421f1a054c5dd12c6188421585290f81028610a81151032084405440498a52187438b84a8806300c401a83f30062) (q (ReplayFast.packedGroup 4 0xe14582890006245c045800b0006193c00c806d03a201f44cf80868017000401b80a7005e12c4486874911060fcc06040038c1e0a2c48b800f0006002c0068001084a025445c87410ea20474461878d0f7e0f9c03f805900fa1f22006c00109621e7c3e380a70029002e182800f000200341a88917076a002c04a800301aa00ec07b833701a2017422a806501b1003648b809503a2016c4cf8087010601f42d3805f07b217c40068304801f005c008800e802f00442ee8917060a0ed406989870e9e224c00086510b86113c22c842b028a09144e8857a8023000400184250f3e1f1c0538011105612c400ac983002d004648b83b50ca2034c008805500da108c1598015048a1062008c00101a6245c32883b508b20d740a28351048a011421181290029003e2b98001130e1d54447894880070a2c30789170ae60a240a580030022006c00783048037000425884f7041e0254061400f8296003a008c0010b7a052c0078305096213dc107884b008e037a007c3b50ca21162001c0010296002c18288b90e7e1d2443189bb0e36224c44181bf0002052c0058305096216f4025852f064a052c02580030021002e04c803a800f002c03485ad0156001c198400d8b4a16540794003802617ec00685970b3e16b400780028027049c02480cf0111) (ReplayFast.packedGroup 3 0x1d9c3ca8069001a001c04b82870f521e4452084b1050500160008003001e003401a802500460014293811f003a002c1f2811d0bce1d044a480f1060a00f4056400b8006003c0118005004a00d4293801d00160fc400085bd0f2a1d9c08f84b112921cfc38d874911061d043a889f1061e00440bf86650d8e0f941a64011800205fc33286a50d42028c04281370b92015c05886fd0401002e001800f0046001401280350a4e00740068305002200f404c812701f208dc0168039020e002c2ba821b03ce00cc03b807b038d0046006808e801f000c0814007813e032c003400d814a000e00180f08017049c182802d0055))) (q (ReplayFast.packedGroup 2 0x3c0128917023e00d40038425000a05e400689ad03a2016c07887670f2a16f40348049002603ec55383c107b2002c3d484b111721f3c4bf8a4109ca175c096400b807a0ed401c4007801e009448b811f001e0094002800d00d205e404b87910ece1e540038287095a0a0c5204007800200140bc800f004a) (q (ReplayFast.packedGroup 1 0x2343d4400180060004002800f004a245c08f800d006a26b40e880f10b7a12c410f84f71172231442587470256178c33e845100121e42002c0010006) (ReplayFast.packedGroup 0 0x3001e003401a8025122e26b407881d10002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459455 : (runProg 6 (evenMask 217) (s2459455,get4 s2459455 0) p2459455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  intro h30 h44 h58 h60 h64 h76 h84 h92 h106 h110
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459455 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4085 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1148 7),(R u37 Z2285 37),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u71 Z369 71),(R Z1365 u28 28),Z2580,Z3388⟩,⟨(R Z702 u110 110),Z1595,Z2776,Z3742⟩,⟨(R u84 Z905 84),(R u37 Z1908 37),(R u57 Z2920 57),Z3924⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4129,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1202,Z2346,(R Z3233 u64 64)⟩,⟨Z446,Z1496,Z2641,Z3491⟩,⟨(R u71 Z745 71),Z1656,Z2799,Z3816⟩,⟨Z969,(R u101 (R u71 Z1988 71) 101),(R u121 Z2937 121),(R Z3952 u76 76)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u84 Z1226 84),Z2434,Z3292⟩,⟨Z503,Z1540,(R u84 Z2677 84),Z3566⟩,⟨Z787,Z1751,Z2837,Z3859⟩,⟨(R Z1070 u69 69),(R u121 Z2102 121),(R u60 (R u57 Z3003 57) 60),Z4021⟩⟩,⟨⟨(R u7 Z305 7),(R u121 Z1276 121),(R u57 Z2503 57),Z3322⟩,⟨(R Z625 u5 5),Z1562,(R u101 Z2742 101),Z3617⟩,⟨Z871,Z1867,(R Z2880 u64 64),Z3882⟩,⟨Z1121,(R Z2221 u108 108),(R u57 Z3111 57),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4094,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1167 71),(R u101 Z2316 101),Z3188⟩,⟨(R u1 Z392 1),(R u92 (R u84 Z1425 84) 92),Z2591,Z3427⟩,⟨(R u7 Z707 7),Z1604,Z2784,Z3754⟩,⟨Z909,(R u37 Z1913 37),(R u57 Z2925 57),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4135 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1210,Z2351,Z3237⟩,⟨Z454,Z1527,Z2645,Z3506⟩,⟨Z754,(R u37 (R u1 Z1678 1) 37),Z2806,Z3823⟩,⟨(R u84 Z1002 84),Z2011,(R u121 Z2941 121),(R Z3956 u76 76)⟩⟩,⟨⟨(R u84 Z183 84),(R u57 Z1239 57),Z2450,Z3300⟩,⟨Z519,Z1544,Z2685,Z3572⟩,⟨Z799,(R Z1763 u106 106),Z2847,Z3864⟩,⟨Z1076,(R u44 Z2128 44),(R u57 Z3014 57),Z4026⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1282,(R u121 Z2525 121),Z3327⟩,⟨Z641,Z1569,Z2755,Z3635⟩,⟨Z883,(R u37 Z1885 37),(R Z2885 u64 64),(R Z3896 u76 76)⟩,⟨Z1126,(R u60 (R u44 Z2229 44) 60),(R u57 Z3118 57),(R Z4056 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4105 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1174 71),(R Z2325 u110 110),(R Z3207 u110 110)⟩,⟨(R u65 Z418 65),(R Z1469 u30 30),Z2601,Z3449⟩,⟨(R u7 Z716 7),(R (R Z1627 u28 28) u30 30),Z2791,Z3763⟩,⟨(R Z938 u20 20),(R u101 Z1937 101),(R (R u57 Z2929 57) u58 58),(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4142,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1217,Z2411,Z3256⟩,⟨Z460,Z1531,(R u60 Z2652 60),Z3524⟩,⟨Z768,(R u101 (R u65 Z1704 65) 101),Z2813,Z3828⟩,⟨(R u84 Z1019 84),Z2051,(R u121 Z2977 121),Z3968⟩⟩,⟨⟨Z285,(R u57 Z1248 57),(R (R Z2483 u108 108) u110 110),Z3310⟩,⟨(R Z540 u76 76),Z1553,Z2700,Z3589⟩,⟨(R u1 Z814 1),Z1813,Z2858,Z3874⟩,⟨(R Z1098 u30 30),Z2170,(R u121 Z3038 121),Z4038⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2545,Z3336⟩,⟨Z652,Z1583,Z2765,Z3666⟩,⟨(R u84 Z892 84),(R u101 Z1892 101),Z2896,Z3906⟩,⟨(R u7 Z1132 7),(R u60 (R u44 Z2237 44) 60),(R u121 Z3137 121),Z4069⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4114 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1184,Z2339,Z3211⟩,⟨(R u65 Z428 65),Z1487,Z2619,Z3471⟩,⟨(R u71 Z733 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2795,Z3783⟩,⟨(R u84 Z948 84),(R u37 (R u7 Z1962 7) 37),(R u121 Z2933 121),(R Z3948 u76 76)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1222,Z2418,Z3260⟩,⟨(R (R Z488 u76 76) u106 106),Z1535,(R u60 Z2664 60),Z3545⟩,⟨Z775,Z1728,Z2832,Z3835⟩,⟨Z1051,Z2056,Z2999,Z4004⟩⟩,⟨⟨Z293,(R u121 Z1268 121),(R (R Z2487 u108 108) u110 110),(R Z3316 u124 124)⟩,⟨(R u44 Z559 44),Z1557,(R u101 Z2729 101),Z3613⟩,⟨(R u65 Z849 65),Z1845,Z2866,Z3878⟩,⟨Z1106,(R Z2217 u108 108),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4044⟩⟩,⟨⟨(R u71 Z362 71),Z1341,(R Z2562 u58 58),Z3382⟩,⟨Z680,Z1590,Z2769,Z3706⟩,⟨(R u84 Z901 84),(R u101 (R Z1904 u69 69) 101),Z2909,Z3916⟩,⟨(R u7 Z1141 7),(R u60 (R u44 Z2243 44) 60),(R u121 Z3144 121),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4086 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1149 7),(R u37 Z2287 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u71 Z370 71),(R Z1366 u28 28),Z2588,Z3390⟩,⟨(R Z703 u110 110),Z1597,Z2780,Z3746⟩,⟨(R u84 Z906 84),(R u37 Z1910 37),(R u57 Z2922 57),Z3928⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4132 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1203 u20 20),Z2347,(R Z3234 u64 64)⟩,⟨Z450,Z1497,Z2642,Z3500⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1666 1) 37),Z2800,Z3817⟩,⟨(R u84 Z997 84),(R u101 (R u71 Z1997 71) 101),(R u121 Z2938 121),(R Z3953 u76 76)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u84 Z1227 84),Z2435,Z3293⟩,⟨Z509,Z1541,Z2679,Z3568⟩,⟨Z788,Z1754,Z2839,Z3860⟩,⟨(R Z1072 u69 69),(R u121 Z2106 121),(R u57 Z3010 57),Z4022⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 Z1277 121),(R u121 Z2516 121),Z3324⟩,⟨Z628,Z1563,Z2748,Z3619⟩,⟨Z873,(R Z1869 u108 108),(R Z2881 u64 64),Z3883⟩,⟨Z1123,Z2222,(R u57 Z3112 57),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4096,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1169 71),(R u101 Z2317 101),Z3193⟩,⟨(R u1 Z396 1),(R u92 (R u84 Z1431 84) 92),Z2592,Z3428⟩,⟨(R u7 Z710 7),Z1605,Z2786,Z3755⟩,⟨Z910,(R u37 Z1914 37),(R u57 Z2926 57),(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4136 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1212,Z2382,Z3239⟩,⟨Z456,Z1528,Z2646,Z3517⟩,⟨Z758,(R u101 (R u65 Z1692 65) 101),Z2807,Z3824⟩,⟨(R u92 (R u84 Z1005 84) 92),Z2025,(R u121 Z2942 121),(R Z3958 u76 76)⟩⟩,⟨⟨(R u84 Z186 84),(R u57 Z1242 57),Z2469,Z3304⟩,⟨Z532,Z1545,(R u84 Z2686 84),Z3574⟩,⟨Z800,Z1765,Z2850,Z3866⟩,⟨Z1077,(R u44 Z2130 44),(R u57 Z3015 57),Z4035⟩⟩,⟨⟨Z334,Z1288,(R u121 Z2529 121),Z3328⟩,⟨Z644,Z1572,Z2758,Z3645⟩,⟨Z884,(R u37 (R Z1888 u5 5) 37),Z2887,Z3902⟩,⟨Z1127,(R u60 (R u44 Z2231 44) 60),(R u57 Z3123 57),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4106,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1175 71),Z2332,(R Z3208 u110 110)⟩,⟨(R u65 Z422 65),(R Z1470 u30 30),Z2615,Z3458⟩,⟨(R u7 Z720 7),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2792,Z3776⟩,⟨(R Z940 u20 20),(R u101 Z1938 101),(R u121 Z2930 121),(R Z3945 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4143,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1219 84),Z2412,Z3257⟩,⟨Z462,Z1532,(R u60 Z2655 60),Z3528⟩,⟨Z770,Z1712,Z2815,Z3829⟩,⟨Z1023,Z2053,(R u121 Z2979 121),(R Z3971 u106 106)⟩⟩,⟨⟨Z287,(R u57 Z1250 57),(R (R Z2484 u108 108) u110 110),(R Z3312 u124 124)⟩,⟨Z547,Z1554,(R u37 Z2703 37),Z3591⟩,⟨(R u1 Z817 1),Z1814,Z2859,Z3875⟩,⟨(R Z1100 u30 30),(R u44 Z2177 44),(R u121 Z3039 121),Z4040⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1312 u28 28) u58 58),Z2548,Z3337⟩,⟨Z653,Z1586,Z2766,Z3668⟩,⟨(R u84 Z894 84),(R u101 Z1898 101),Z2906,Z3908⟩,⟨(R u7 Z1135 7),(R u60 (R u44 Z2239 44) 60),(R u121 Z3138 121),(R Z4070 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4115 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1191,Z2341,Z3225⟩,⟨(R u65 Z431 65),Z1493,Z2623,Z3472⟩,⟨(R u71 Z739 71),(R u92 Z1633 92),Z2796,Z3784⟩,⟨(R u84 Z950 84),(R u37 (R u7 Z1971 7) 37),(R u121 Z2934 121),(R Z3949 u76 76)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1223,Z2420,Z3261⟩,⟨(R (R Z490 u76 76) u106 106),Z1536,(R Z2670 u20 20),Z3551⟩,⟨Z777,Z1729,Z2833,Z3837⟩,⟨Z1054,Z2057,(R u60 (R u57 Z3000 57) 60),(R Z4008 u106 106)⟩⟩,⟨⟨(R Z295 u69 69),(R u121 Z1270 121),(R u57 Z2490 57),Z3317⟩,⟨(R Z567 u28 28),Z1558,(R u101 Z2732 101),Z3614⟩,⟨Z859,Z1848,Z2869,Z3879⟩,⟨Z1108,(R Z2218 u108 108),Z3105,Z4045⟩⟩,⟨⟨(R u71 Z364 71),(R Z1362 u28 28),(R Z2563 u58 58),Z3384⟩,⟨Z681,Z1591,Z2770,Z3708⟩,⟨(R u84 Z902 84),Z1905,Z2910,Z3920⟩,⟨(R u7 Z1143 7),Z2276,(R u121 Z3149 121),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4088,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1163 71),(R u37 Z2291 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z386,Z1393,Z2589,Z3412⟩,⟨(R Z704 u110 110),Z1598,Z2781,Z3752⟩,⟨Z907,(R u37 Z1911 37),(R u57 Z2923 57),Z3932⟩⟩,⟨⟨⟨Z61,(R Z4133 u106 106),Z61,Z61⟩,(R Z1205 u20 20),Z2348,(R Z3235 u64 64)⟩,⟨Z452,Z1498,Z2643,Z3501⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1672 1) 37),Z2802,Z3820⟩,⟨(R u84 Z999 84),(R u101 (R u71 Z1999 71) 101),(R u121 Z2939 121),(R Z3954 u76 76)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1228,(R u44 Z2436 44),Z3298⟩,⟨Z512,Z1542,(R u84 Z2680 84),Z3569⟩,⟨Z794,Z1757,Z2841,Z3861⟩,⟨(R Z1073 u69 69),(R u121 Z2109 121),(R u57 Z3011 57),Z4024⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1279 121),(R u121 Z2519 121),Z3325⟩,⟨Z631,Z1566,Z2753,Z3620⟩,⟨Z881,(R u37 Z1875 37),(R Z2883 u64 64),Z3886⟩,⟨Z1124,(R u60 (R u44 Z2226 44) 60),(R u57 Z3116 57),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4100,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1171 71),(R u101 Z2320 101),(R Z3205 u110 110)⟩,⟨(R u1 Z398 1),(R (R u92 (R Z1443 u76 76) 92) u124 124),Z2593,Z3439⟩,⟨(R u7 Z713 7),Z1606,Z2788,Z3756⟩,⟨Z917,(R u101 Z1932 101),(R u57 Z2927 57),(R Z3942 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4138 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1213 84),Z2404,Z3245⟩,⟨Z457,Z1529,Z2647,Z3519⟩,⟨Z761,(R u101 (R u65 Z1698 65) 101),Z2808,Z3825⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2033,(R u121 Z2943 121),(R Z3959 u76 76)⟩⟩,⟨⟨Z267,(R u57 Z1244 57),Z2471,Z3305⟩,⟨Z535,Z1546,(R u84 Z2689 84),Z3575⟩,⟨Z804,Z1787,Z2855,Z3868⟩,⟨Z1080,(R u44 Z2132 44),(R u121 Z3036 121),Z4036⟩⟩,⟨⟨(R u7 Z336 7),Z1296,(R u121 Z2532 121),Z3331⟩,⟨(R Z647 u69 69),Z1581,Z2762,Z3663⟩,⟨(R Z887 u20 20),(R u101 Z1890 101),Z2888,Z3904⟩,⟨Z1128,(R u60 (R u44 Z2233 44) 60),(R u121 Z3132 121),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4110,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1177,Z2335,(R Z3209 u110 110)⟩,⟨(R u65 Z424 65),(R Z1472 u30 30),Z2616,Z3469⟩,⟨(R u7 Z723 7),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2793,Z3778⟩,⟨(R u84 Z944 84),(R u101 Z1941 101),(R u121 Z2931 121),(R Z3946 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4154,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1220 84),Z2414,Z3258⟩,⟨Z472,Z1533,(R u60 Z2658 60),Z3530⟩,⟨Z772,Z1724,Z2824,Z3830⟩,⟨(R Z1046 u5 5),Z2054,(R u121 Z2981 121),Z3999⟩⟩,⟨⟨Z289,(R u57 Z1251 57),(R Z2485 u110 110),(R Z3313 u124 124)⟩,⟨(R u44 Z550 44),Z1555,(R u37 Z2710 37),Z3593⟩,⟨(R u1 Z823 1),Z1817,Z2860,Z3876⟩,⟨(R Z1102 u30 30),Z2188,(R u121 Z3040 121),(R Z4041 u106 106)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2554,Z3339⟩,⟨Z656,Z1588,Z2767,Z3670⟩,⟨Z897,(R u101 Z1899 101),Z2907,Z3910⟩,⟨(R u7 Z1137 7),(R u60 (R u44 Z2240 44) 60),(R u121 Z3142 121),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4121,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1196,Z2343,Z3231⟩,⟨Z440,Z1494,Z2636,Z3475⟩,⟨(R u71 Z740 71),(R u92 Z1639 92),Z2797,Z3795⟩,⟨(R u84 Z952 84),(R u37 (R u7 Z1973 7) 37),(R u121 Z2935 121),(R Z3950 u76 76)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1224,Z2430,Z3262⟩,⟨Z493,Z1537,Z2674,Z3563⟩,⟨Z778,Z1734,Z2834,Z3854⟩,⟨Z1058,Z2060,(R u60 (R u57 Z3001 57) 60),Z4017⟩⟩,⟨⟨(R Z298 u69 69),(R u121 Z1271 121),(R u57 Z2497 57),Z3319⟩,⟨Z599,Z1559,(R u101 Z2736 101),Z3615⟩,⟨Z864,(R Z1865 u108 108),Z2872,Z3880⟩,⟨Z1109,(R Z2219 u108 108),(R u57 Z3106 57),Z4046⟩⟩,⟨⟨(R u71 Z365 71),(R Z1363 u28 28),(R Z2565 u58 58),Z3385⟩,⟨Z699,Z1592,Z2771,Z3710⟩,⟨(R u84 Z903 84),(R u37 Z1906 37),Z2911,(R Z3921 u106 106)⟩,⟨(R u7 Z1145 7),(R u37 Z2278 37),(R u121 Z3150 121),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4092,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1165 71),(R u101 Z2313 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u1 Z389 1),(R u92 (R u84 Z1422 84) 92),Z2590,Z3424⟩,⟨Z705,Z1600,Z2783,Z3753⟩,⟨Z908,(R u37 Z1912 37),(R u57 Z2924 57),Z3936⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4134 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1209 84),Z2349,(R Z3236 u64 64)⟩,⟨Z453,Z1499,Z2644,Z3505⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1677 1) 37),Z2803,Z3821⟩,⟨(R u92 (R u84 Z1001 84) 92),(R u101 (R u71 Z2000 71) 101),(R u121 Z2940 121),(R Z3955 u76 76)⟩⟩,⟨⟨(R u84 Z179 84),Z1232,(R u44 Z2448 44),Z3299⟩,⟨Z515,Z1543,(R u84 Z2683 84),Z3570⟩,⟨Z798,(R Z1760 u106 106),Z2843,Z3862⟩,⟨(R Z1075 u69 69),(R Z2112 u106 106),(R u57 Z3012 57),(R Z4025 u106 106)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1280 121),(R u121 Z2523 121),Z3326⟩,⟨Z635,Z1568,Z2754,Z3632⟩,⟨Z882,(R u37 Z1876 37),(R Z2884 u64 64),(R Z3895 u76 76)⟩,⟨Z1125,(R u44 Z2227 44),(R u57 Z3117 57),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4102,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1172 71),(R u101 Z2322 101),Z3206⟩,⟨(R u65 Z415 65),Z1447,Z2594,Z3445⟩,⟨(R u7 Z714 7),Z1614,Z2790,Z3757⟩,⟨Z935,(R u101 Z1934 101),(R u57 Z2928 57),(R Z3943 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4139 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1215 84),Z2409,Z3246⟩,⟨Z459,Z1530,(R u60 Z2649 60),Z3521⟩,⟨Z764,(R u101 (R u65 Z1703 65) 101),Z2811,Z3827⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2048,(R u121 Z2945 121),Z3961⟩⟩,⟨⟨(R Z269 u5 5),(R u57 Z1245 57),(R (R Z2482 u108 108) u110 110),Z3306⟩,⟨Z538,Z1547,(R u84 Z2692 84),Z3579⟩,⟨(R Z805 u76 76),Z1799,Z2856,Z3873⟩,⟨Z1083,(R Z2142 u58 58),(R u121 Z3037 121),Z4037⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2541,Z3333⟩,⟨(R Z651 u69 69),Z1582,Z2764,Z3665⟩,⟨(R u84 Z891 84),(R u101 Z1891 101),Z2892,Z3905⟩,⟨Z1129,(R u60 (R u44 Z2235 44) 60),(R u121 Z3136 121),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4112,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1182,Z2336,(R Z3210 u110 110)⟩,⟨(R u65 Z427 65),Z1475,Z2618,Z3470⟩,⟨(R u7 Z725 7),(R (R Z1631 u28 28) u64 64),Z2794,Z3780⟩,⟨(R u84 Z947 84),(R Z1957 u110 110),(R u121 Z2932 121),(R Z3947 u76 76)⟩⟩,⟨⟨Z87,(R u84 Z1221 84),Z2415,Z3259⟩,⟨Z483,Z1534,(R u60 Z2661 60),Z3534⟩,⟨Z774,Z1726,Z2829,Z3833⟩,⟨(R Z1049 u5 5),Z2055,(R (R Z2998 u106 106) u124 124),Z4000⟩⟩,⟨⟨Z290,(R u121 Z1265 121),(R Z2486 u108 108),(R Z3315 u124 124)⟩,⟨(R u44 Z553 44),Z1556,(R u37 Z2716 37),Z3596⟩,⟨(R u65 Z843 65),Z1830,Z2863,Z3877⟩,⟨Z1104,Z2211,(R u121 Z3041 121),Z4042⟩⟩,⟨⟨(R u7 Z344 7),Z1339,Z2557,Z3375⟩,⟨(R Z673 u30 30),Z1589,Z2768,Z3691⟩,⟨Z899,(R u101 Z1901 101),Z2908,Z3914⟩,⟨(R u7 Z1139 7),(R u60 (R u44 Z2242 44) 60),(R u121 Z3143 121),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4125,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1197,Z2345,(R Z3232 u64 64)⟩,⟨Z443,Z1495,Z2639,Z3488⟩,⟨(R u71 Z742 71),(R u92 Z1651 92),Z2798,Z3810⟩,⟨Z958,(R u37 (R u7 Z1974 7) 37),(R u121 Z2936 121),(R (R Z3951 u76 76) u106 106)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u84 Z1225 84),Z2432,Z3263⟩,⟨Z496,Z1539,Z2676,Z3564⟩,⟨Z780,Z1750,Z2836,Z3858⟩,⟨Z1060,Z2086,(R u60 (R u57 Z3002 57) 60),Z4018⟩⟩,⟨⟨(R u7 Z304 7),(R u121 Z1274 121),(R u57 Z2499 57),Z3321⟩,⟨(R Z621 u5 5),Z1560,(R u101 Z2738 101),Z3616⟩,⟨Z869,(R Z1866 u108 108),Z2875,Z3881⟩,⟨Z1112,(R Z2220 u108 108),(R u57 Z3110 57),Z4049⟩⟩,⟨⟨(R u71 Z368 71),(R Z1364 u28 28),(R Z2566 u58 58),Z3386⟩,⟨(R Z701 u110 110),Z1594,Z2773,Z3713⟩,⟨(R u84 Z904 84),(R u37 Z1907 37),(R u57 Z2919 57),(R Z3922 u106 106)⟩,⟨(R u7 Z1146 7),(R u37 Z2281 37),Z3158,Z4083⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459455 ok2459455)
