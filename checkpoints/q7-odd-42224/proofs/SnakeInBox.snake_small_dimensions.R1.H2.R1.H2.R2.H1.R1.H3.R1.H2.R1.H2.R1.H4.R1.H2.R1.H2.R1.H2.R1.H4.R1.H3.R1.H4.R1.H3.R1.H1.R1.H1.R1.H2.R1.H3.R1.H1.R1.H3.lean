import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2295020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13422362682) (lf 57349) (lf 57349)) (lf 303139) (lf 7315497029) (lf 132507057856721)) (node (node (lf 95118293082253) (lf 16107044948) (lf 95118293082253) (lf 95118293082253)) (lf 129204227498147) (lf 123709622509769) (lf 3285391)) (node (lf 30238650327059) (lf 3959840787) (lf 53332622835744) (lf 3342687)) (node (lf 2214846487) (lf 581699) (lf 7449976939) (lf 94568469331996))) (node (node (node (lf 872488965) (lf 117660629778496) (lf 872488965) (lf 872488965)) (lf 25841275035683) (lf 1695943) (lf 811059)) (node (node (lf 1302673) (lf 139654083887216) (lf 1302673) (lf 1302673)) (lf 3154468903) (lf 122060556427418) (lf 3211543)) (node (lf 7895918115861830975622) (lf 101167352037526) (lf 6913024035) (lf 11275395112)) (node (lf 18144022470681) (lf 112163408068740) (lf 62129722466349) (lf 94569274638376))) (node (node (node (lf 188423) (lf 15436636262) (lf 188423) (lf 188423)) (lf 127005338443943) (lf 132505178579089) (lf 8255266875)) (node (lf 5436219409) (lf 35737416605737) (lf 1008927827197264028) (lf 3326247)) (node (lf 119309428007049) (lf 4094124077) (lf 130857454854310) (lf 1106004)) (node (lf 87045020344130017658339344) (lf 468418346611163144) (lf 62129856897071) (lf 100067101294636))) (node (node (node (lf 40134926082057) (lf 688207) (lf 40134926082057) (lf 40134926082057)) (lf 101716168319113) (lf 6174711890) (lf 17249067249)) (node (lf 10134659219) (lf 97318390276241) (lf 140202833862871) (lf 3162443)) (node (lf 119857371898002) (lf 1144019870683611294) (lf 7584161865) (lf 100065759117336)) (node (lf 123705863905425) (lf 876635) (lf 9372026984762365821102) (lf 105565330604086)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362001466) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 335909) (lf 15906513101) (lf 9445818464107210014896)) (node (node (lf 918820095555379332) (lf 126458199326806) (lf 918820095555379332) (lf 918820095555379332)) (lf 1417261) (lf 123159866687688) (lf 3178761)) (node (lf 84023517438318590189256710) (lf 409636) (lf 123710025179297) (lf 3244399)) (node (lf 6375596055) (lf 1630403) (lf 7449960491) (lf 10469531676))) (node (node (node (lf 10000343173) (lf 12885884992) (lf 10000343173) (lf 10000343173)) (lf 56628003282983) (lf 53331750395977) (lf 8121147495)) (node (lf 1695903) (lf 1450159) (lf 51133398294557) (lf 3195163)) (node (lf 1677901832) (lf 106115288604825) (lf 59380608024644) (lf 12214919222)) (node (lf 53328528793625) (lf 98531217785703672605851654) (lf 132507057873069) (lf 11274838056))) (node (node (node (lf 1237127) (lf 1597560) (lf 1237127) (lf 1237127)) (lf 6715398561535624495238) (lf 132506252353681) (lf 1941725)) (node (lf 11879456909) (lf 62126769446953) (lf 53332690034719) (lf 3244337)) (node (lf 7969822186296669536392) (lf 4362575901) (lf 130857387475110) (lf 15033491552)) (node (lf 106113677910173) (lf 128107668906181) (lf 110620845065368920025317422) (lf 13087637548))) (node (node (node (lf 79791760605869319544422404) (lf 15034081376) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 128105521160329) (lf 52232641372183) (lf 141304358904001)) (node (lf 86321931657363) (lf 132503030833297) (lf 140202699612319) (lf 3293515)) (node (lf 51131384602653) (lf 4362567728) (lf 7047028777) (lf 13087473688)) (node (lf 1335331) (lf 1794253) (lf 62129856946257) (lf 12214460470)))) (node (node (node (node (lf 1597573) (lf 983098) (lf 1597573) (lf 1597573)) (lf 303109) (lf 13758931085) (lf 1007735)) (node (node (lf 385041) (lf 126458870415456) (lf 385041) (lf 385041)) (lf 792728653582860428) (lf 1794139) (lf 3326217)) (node (lf 100615985504407) (lf 30239925518358) (lf 9445746397716005191840) (lf 3252619)) (node (lf 14966595743) (lf 5704851525) (lf 16040943787) (lf 13892812828))) (node (node (node (lf 11074117765) (lf 1695939) (lf 11074117765) (lf 11074117765)) (lf 56628540203047) (lf 53331750363153) (lf 8523800663)) (node (lf 1140957193) (lf 1433767) (lf 12839366271999406604316) (lf 3178785)) (node (lf 101715094462613) (lf 67624059232299) (lf 1892455) (lf 12886007872)) (node (lf 53328528777241) (lf 8486430125394151096454) (lf 132507057627309) (lf 13892911144))) (node (node (node (lf 13745036271621) (lf 13893173320) (lf 13745036271621) (lf 13745036271621)) (lf 468400752277372964) (lf 5839167571) (lf 572024230805094494)) (node (lf 14026940553) (lf 91882494582086001678942224) (lf 69825364451415) (lf 3277117)) (node (lf 10404224882845128286226) (lf 12953510047) (lf 7047274569) (lf 16107233392)) (node (lf 123708011454623) (lf 7969930299079227113608) (lf 140203907735787) (lf 11543412780))) (node (node (node (lf 92919001391241) (lf 16107823216) (lf 92919001391241) (lf 92919001391241)) (lf 8560118005452542083208) (lf 531476438915268630) (lf 141303419248833)) (node (lf 85771907383428) (lf 132504104607889) (lf 9371950412022486253726) (lf 3277139)) (node (lf 121506572181645) (lf 35738154827808) (lf 132506789404873) (lf 10201235480)) (node (lf 3615787041520735256611) (lf 1794243) (lf 62129722499121) (lf 123157516910646)))) (node (node (node (node (lf 1597587) (lf 109964048269376) (lf 1597587) (lf 1597587)) (lf 92370051022980) (lf 647239) (lf 1007715)) (node (node (lf 647199) (lf 131956831289446) (lf 647199) (lf 647199)) (lf 1062944631225090188) (lf 6376087579) (lf 3244303)) (node (lf 118208171532435) (lf 64874877337622) (lf 843875) (lf 10201653272)) (node (lf 1302679) (lf 5704818693) (lf 62129722712109) (lf 126454307012636))) (node (node (node (lf 13221798021) (lf 14362894422) (lf 13221798021) (lf 13221798021)) (lf 96218610196643) (lf 101553901283135817486237712) (lf 7986667575)) (node (lf 3288473609) (lf 35737416622125) (lf 14832853149) (lf 3211559)) (node (lf 101715631349909) (lf 549471593488007194) (lf 4353900032388126785574) (lf 13422878792)) (node (lf 35736342700049) (lf 44535120437257) (lf 62129856929895) (lf 126455112319016))) (node (node (node (lf 40134925950981) (lf 126457259802696) (lf 40134925950981) (lf 40134925950981)) (lf 128104447402149) (lf 5839151123) (lf 69826908110942)) (node (lf 7674638256168252833928) (lf 106114751783081) (lf 105785658223678075989245982) (lf 3211591)) (node (lf 87421711769747) (lf 17114259631) (lf 62129454243881) (lf 17046757502)) (node (lf 106113677893777) (lf 647245) (lf 140203907735727) (lf 131952938975276))) (node (node (node (lf 6198790635083801870468) (lf 17047347326) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 32438613270563) (lf 999917878962077846) (lf 3195139)) (node (lf 30238247673875) (lf 417811) (lf 53332689952801) (lf 3244383)) (node (lf 990878240020267148) (lf 17248559281) (lf 131957033582792) (lf 131951596797976)) (node (lf 93469629776035) (lf 5436448837) (lf 508966138500743216) (lf 139650191573046))))) (node (node (node (node (node (lf 155653) (lf 647226) (lf 155653) (lf 155653)) (lf 3020234789) (lf 7315628109) (lf 132507057856689)) (node (node (lf 112711552868493) (lf 983124) (lf 112711552868493) (lf 112711552868493)) (lf 95669055742114) (lf 123709622509721) (lf 3293443)) (node (lf 47832446984211) (lf 4094058533) (lf 53332488618016) (lf 3178861)) (node (lf 6375612447) (lf 680003) (lf 8255283307) (lf 100066027552796))) (node (node (node (lf 2483101701) (lf 123158187999296) (lf 2483101701) (lf 2483101701)) (lf 30239321546787) (lf 1827023) (lf 679987)) (node (node (lf 1433745) (lf 17046683768) (lf 1433745) (lf 1433745)) (lf 7449468971) (lf 1810525) (lf 3227927)) (node (lf 7896026205551489900678) (lf 106115288719529) (lf 6644342821) (lf 11543085063)) (node (lf 35736342749213) (lf 1630279) (lf 7315497005) (lf 100066832859176))) (node (node (node (lf 319495) (lf 16107044931) (lf 319495) (lf 319495)) (lf 127005875314855) (lf 132506252353737) (lf 8255135803)) (node (lf 2951695242168969035784) (lf 35737416605713) (lf 1826911) (lf 3244331)) (node (lf 6789122479188201341064) (lf 4094124061) (lf 1071984270166769830) (lf 14362001415)) (node (lf 87046200935750735069642768) (lf 468418346611146760) (lf 69826572574767) (lf 11543199788))) (node (node (node (lf 79790579942186610048679940) (lf 1695828) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128105521160357) (lf 5704925252) (lf 17249067233)) (node (lf 10403094675) (lf 132503030833321) (lf 140202833862815) (lf 3195211)) (node (lf 1286173) (lf 139650191966366) (lf 7584161833) (lf 10201022488)) (node (lf 123708011454617) (lf 12175328519692063703106) (lf 9372026984762097385646) (lf 12214362166)))) (node (node (node (node (lf 1106053) (lf 15033172026) (lf 1106053) (lf 1106053)) (lf 2751766533) (lf 14027432077) (lf 9445818464107209818288)) (node (node (lf 918828891648401540) (lf 131955757547606) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941055131685) (lf 123159866687640) (lf 3211529)) (node (lf 84023517546408279781031942) (lf 4026941476) (lf 123709890961617) (lf 3285391)) (node (lf 423355959239458838) (lf 1613893) (lf 4501501009324950700074) (lf 13087506460))) (node (node (node (lf 11074084997) (lf 139650862661696) (lf 11074084997) (lf 11074084997)) (lf 56628540153895) (lf 62128917192781) (lf 8121147479)) (node (lf 1695919) (lf 11745452199) (lf 53332555767885) (lf 3244315)) (node (lf 17593863946248) (lf 105565532897448) (lf 59380608024612) (lf 475143)) (node (lf 53330676293663) (lf 98531217821735768159698950) (lf 15906726061) (lf 13087604776))) (node (node (node (lf 1368199) (lf 17046683715) (lf 1368199) (lf 1368199)) (lf 8486322024707295297670) (lf 8265082710607389065360) (lf 17181802716)) (node (lf 14026940557) (lf 62125695639569) (lf 69825498701911) (lf 3309873)) (node (lf 7969822190145161576584) (lf 4094009373) (lf 1908841) (lf 15435874311)) (node (lf 123705863954589) (lf 128107668971721) (lf 110621361578709332567638062) (lf 109962706092076))) (node (node (node (lf 92918464454789) (lf 15435874383) (lf 92918464454789) (lf 92918464454789)) (lf 6789194545579406164104) (lf 531476438915366982) (lf 17248952545)) (node (lf 86321931657349) (lf 106114751733905) (lf 8265145767599913156766) (lf 3342667)) (node (lf 270233571774644236) (lf 4362567712) (lf 66528037642313) (lf 109961363914776)) (node (lf 2617548835) (lf 1925325) (lf 62129856946225) (lf 13893025846)))) (node (node (node (node (lf 1204359) (lf 17046683706) (lf 1204359) (lf 1204359)) (lf 95119098552483) (lf 15906611405) (lf 974947)) (node (node (lf 647185) (lf 131956428636256) (lf 647185) (lf 647185)) (lf 1062946280693907620) (lf 6376104027) (lf 3326221)) (node (lf 118208171548823) (lf 64874877435942) (lf 9445746397716005126304) (lf 3187075)) (node (lf 10671579287) (lf 46734143692805) (lf 130857723322538) (lf 10469670940))) (node (node (node (lf 13221601413) (lf 688195) (lf 13221601413) (lf 13221601413)) (lf 88858040197222780681601030) (lf 62127843385361) (lf 8523800631)) (node (lf 2214731789) (lf 16040452263) (lf 12839352759550854397980) (lf 3211553)) (node (lf 119307280507029) (lf 67624059232283) (lf 61029808136231) (lf 1105987)) (node (lf 35736342732817) (lf 8486466157489704943750) (lf 15906480301) (lf 11274977320))) (node (node (node (lf 22541129293829) (lf 13422461000) (lf 22541129293829) (lf 22541129293829)) (lf 468400752277372936) (lf 6107603027) (lf 69827176611950)) (node (lf 11879587985) (lf 97318524526761) (lf 69825364418591) (lf 3326269)) (node (lf 10404368998033204142098) (lf 17114341559) (lf 7047274537) (lf 983047)) (node (lf 88521223381137) (lf 8560226109437932765320) (lf 132507192090799) (lf 117659287601196))) (node (node (node (lf 110511187435657) (lf 983119) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123400) (lf 122610110881991) (lf 1157564758318907584)) (node (lf 85772108734596) (lf 450611) (lf 1843297) (lf 3178845)) (node (lf 720662262378037388) (lf 12953526449) (lf 132506789404841) (lf 117657945423896)) (node (lf 11208532131) (lf 1925315) (lf 508967238281003088) (lf 126456051843126)))) (node (node (node (node (lf 1597603) (lf 12885549120) (lf 1597603) (lf 1597603)) (lf 94569074278532) (lf 778319) (lf 1007699)) (node (node (lf 647215) (lf 15436021862) (lf 647215) (lf 647215)) (lf 1062946280693858444) (lf 14967087323) (lf 3260687)) (node (lf 118209782145171) (lf 531454995955236886) (lf 876643) (lf 10469212167)) (node (lf 14966579351) (lf 97926090784102505085681668) (lf 7315742765) (lf 131951865233436))) (node (node (node (lf 7231862348606289805445) (lf 15033172035) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100616656707747) (lf 123709085556937) (lf 8523833451)) (node (lf 5435957257) (lf 35737416622121) (lf 15101305037) (lf 3227943)) (node (lf 119307280490633) (lf 4362575931) (lf 4353927054535982366758) (lf 1105999)) (node (lf 53328528744465) (lf 468418346611163204) (lf 69826572574827) (lf 131952670539816))) (node (node (node (lf 22541666230281) (lf 131954818023496) (lf 22541666230281) (lf 22541666230281)) (lf 101716705222823) (lf 102157552558725185994768402) (lf 17249067231)) (node (lf 1812127763) (lf 132503030849705) (lf 123710025195735) (lf 3227975)) (node (lf 120407194837147) (lf 17114259615) (lf 66527500755017) (lf 85772107743256)) (node (lf 123705863938193) (lf 745549) (lf 140203773485287) (lf 11543707692))) (node (node (node (lf 9887797121271134789636) (lf 14362001492) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 10994520702001000833058) (lf 122060287959190) (lf 3227907)) (node (lf 47830433718291) (lf 3959873587) (lf 53332622934096) (lf 3277151)) (node (lf 990879889489035404) (lf 17248559265) (lf 128108541313192) (lf 10201530392)) (node (lf 1351717) (lf 6241787981) (lf 132507192107241) (lf 12885426234))))) (node (node (node (node (node (lf 286725) (lf 1695802) (lf 286725) (lf 286725)) (lf 3020234789) (lf 14027432133) (lf 132507057660081)) (node (node (lf 95118293049477) (lf 17046683732) (lf 95118293049477) (lf 95118293049477)) (lf 1053937981860438178) (lf 119311441666201) (lf 3326211)) (node (lf 47832447049751) (lf 4026941476) (lf 123710025212121) (lf 3309933)) (node (lf 2080595991) (lf 811075) (lf 7449960547) (lf 10469457948))) (node (node (node (lf 4630585349) (lf 126456722931776) (lf 4630585349) (lf 4630585349)) (lf 56627600613411) (lf 1958095) (lf 549504032302579762)) (node (lf 1302663) (lf 7449468967) (lf 53332555817045) (lf 3277079)) (node (lf 1253401) (lf 106115288719513) (lf 7046996005) (lf 11543830572)) (node (lf 53328528793629) (lf 56630687899719) (lf 13429734148749316948012) (lf 11274764328))) (node (node (node (lf 581639) (lf 16107724912) (lf 581639) (lf 581639)) (lf 127005875298467) (lf 123709085524113) (lf 2105581)) (node (lf 9731940489) (lf 62126769446957) (lf 53332690034775) (lf 3309867)) (node (lf 7969714099905612644488) (lf 33539064438813) (lf 127558852591782) (lf 14362402902)) (node (lf 87046201075363972919820304) (lf 119311039013063) (lf 69826438324327) (lf 105564659515436))) (node (node (node (lf 79791760533807327459983364) (lf 14362001487) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104447385737) (lf 6174711876) (lf 17249067201)) (node (lf 10403111059) (lf 106114751766673) (lf 140202699612375) (lf 3244363)) (node (lf 51129505521691) (lf 1581121) (lf 8121032777) (lf 105563317338136)) (node (lf 123708011454609) (lf 1695949) (lf 9372022478413690945710) (lf 13087719478)))) (node (node (node (node (lf 1204357) (lf 15435874362) (lf 1204357) (lf 1204357)) (lf 3020201989) (lf 14832738501) (lf 9445818464106941382832)) (node (node (lf 918828892453707908) (lf 14362280022) (lf 918828892453707908) (lf 918828892453707908)) (lf 130304007577741) (lf 119311374549144) (lf 3227913)) (node (lf 100615582834835) (lf 491556) (lf 123709622460577) (lf 3309935)) (node (lf 10805829787) (lf 46734412161093) (lf 16040960235) (lf 109961632350236))) (node (node (node (lf 13221568645) (lf 13422362691) (lf 13221568645) (lf 13221568645)) (lf 30239724199971) (lf 53331750395921) (lf 8121147447)) (node (lf 927837191354318982) (lf 1433771) (lf 53332555767837) (lf 3277083)) (node (lf 2147688456) (lf 105565532897432) (lf 57181181870116) (lf 1105978)) (node (lf 18143888220177) (lf 127008023060679) (lf 16175177933) (lf 109962437656616))) (node (node (node (lf 1630343) (lf 17047249022) (lf 1630343) (lf 1630343)) (lf 1384489) (lf 8855378520966094717072) (lf 2089087)) (node (lf 10805715081) (lf 62126769446929) (lf 53332690001951) (lf 3326257)) (node (lf 7969822190145161560200) (lf 11658630518499585654812) (lf 7584161895) (lf 15436144742)) (node (lf 106113677910169) (lf 119311039013001) (lf 110621361574202983892762670) (lf 11543371820))) (node (node (node (lf 92919001325701) (lf 15436734566) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123428) (lf 531476438915366934) (lf 17248952513)) (node (lf 85772108734610) (lf 132504104607913) (lf 9371954918371161129118) (lf 3178833)) (node (lf 414348759850500108) (lf 35738154827808) (lf 66528037642281) (lf 10201194520)) (node (lf 2886000675) (lf 1794255) (lf 62129856913457) (lf 12214501430)))) (node (node (node (node (lf 1335431) (lf 12885450816) (lf 1335431) (lf 1335431)) (lf 95119098552453) (lf 14832738445) (lf 974931)) (node (node (lf 253959) (lf 15033368672) (lf 253959) (lf 253959)) (lf 8707655931444491223180) (lf 6241869907) (lf 3162383)) (node (lf 118209782161559) (lf 64874877435926) (lf 9445746397715736690848) (lf 3219847)) (node (lf 1302683) (lf 4899512325) (lf 1941613) (lf 117658213859356))) (node (node (node (lf 11074183301) (lf 1597524) (lf 11074183301) (lf 11074183301)) (lf 88859811084653856798556166) (lf 62128917192721) (lf 7986798679)) (node (lf 5435957261) (lf 1958063) (lf 15101305051) (lf 3244321)) (node (lf 119307817394327) (lf 549472143847866410) (lf 4353927054535982596166) (lf 1597575)) (node (lf 53328528777233) (lf 1646665) (lf 1080994218401956012) (lf 117659019165736))) (node (node (node (lf 40133315338245) (lf 117661166649416) (lf 40133315338245) (lf 40133315338245)) (lf 468400752277356552) (lf 5704933395) (lf 69827176611934)) (node (lf 14027071633) (lf 106114751783085) (lf 105784551419033653416149022) (lf 3350935)) (node (lf 10404369013426501156891) (lf 17114341551) (lf 66528037642343) (lf 1106040)) (node (lf 106113677893785) (lf 8560262138234951729288) (lf 140203907735783) (lf 123156845821996))) (node (node (node (lf 110512261177481) (lf 1695864) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034107016) (lf 122609976533143) (lf 3162371)) (node (lf 1237015) (lf 483379) (lf 53332690051153) (lf 3277149)) (node (lf 990879889489084564) (lf 12953526433) (lf 128108608430249) (lf 123155503644696)) (node (lf 11476967587) (lf 1925339) (lf 508967238281003056) (lf 131953610063926)))) (node (node (node (node (lf 873787397950718084) (lf 13893107776) (lf 873787397950718084) (lf 873787397950718084)) (lf 94569275629700) (lf 909391) (lf 1007667)) (node (node (lf 9961593105864873607174) (lf 139653412798566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 14832853147) (lf 3293455)) (node (lf 118209782210711) (lf 12416639143) (lf 811043) (lf 10470088732)) (node (lf 1826975) (lf 112713432342661) (lf 7584194637) (lf 10469965852))) (node (node (node (lf 1105927) (lf 15033983072) (lf 1105927) (lf 1105927)) (lf 127004935774371) (lf 132505178579145) (lf 8523833435)) (node (lf 3288604689) (lf 62125695688745) (lf 15101304989) (lf 3260711)) (node (lf 119309428007061) (lf 35738222026797) (lf 131407143297191) (lf 1695879)) (node (lf 53330676293657) (lf 360328107062231048) (lf 62129856929839) (lf 11275272232))) (node (node (node (lf 40133852274697) (lf 13422755912) (lf 40133852274697) (lf 40133852274697)) (lf 101716168335497) (lf 51132995625029) (lf 17114718431)) (node (lf 3422740499) (lf 132504104607919) (lf 140202833862875) (lf 3260743)) (node (lf 120407060603027) (lf 105565331505310) (lf 66527500754985) (lf 92369177608216)) (node (lf 123708011454621) (lf 745551) (lf 140203773452463) (lf 139649520484396))) (node (node (node (lf 86321394720901) (lf 15033172052) (lf 86321394720901) (lf 86321394720901)) (lf 10994736874783114616866) (lf 118761685827734) (lf 3252619)) (node (lf 30238650343447) (lf 3691405331) (lf 436900847076114464) (lf 3293535)) (node (lf 1302559) (lf 1153027619828400288) (lf 131957033337000) (lf 139648178307096)) (node (lf 2751766563) (lf 7315529805) (lf 132507192107217) (lf 548922))))) (node (node (node (node (node (lf 286739) (lf 688186) (lf 286739) (lf 286739)) (lf 2751766533) (lf 14832771277) (lf 9445818464107210014928)) (node (node (lf 112711552966797) (lf 123159664394326) (lf 112711552966797) (lf 112711552966797)) (lf 128654538793122) (lf 123709622395033) (lf 3350935)) (node (lf 84022336846697872777953286) (lf 491570) (lf 123710025212113) (lf 3211631)) (node (lf 6375596059) (lf 1614019) (lf 8255299691) (lf 105563585773596))) (node (node (node (lf 4630814725) (lf 131954281152576) (lf 4630814725) (lf 4630814725)) (lf 30239724216359) (lf 1712209) (lf 8523817079)) (node (lf 1433735) (lf 11879702695) (lf 53332555816989) (lf 3326231)) (node (lf 2147688470) (lf 101717107875993) (lf 7315431461) (lf 12214255623)) (node (lf 35736342749209) (lf 98530627489893313900199942) (lf 16175177963) (lf 105564391079976))) (node (node (node (lf 1122439) (lf 983107) (lf 1122439) (lf 1122439)) (lf 127005875364007) (lf 132505178546321) (lf 2105565)) (node (lf 10805715085) (lf 35737416572945) (lf 69825498701915) (lf 3178801)) (node (lf 7969822190145161576596) (lf 4362575917) (lf 1071984270166769830) (lf 15033171975)) (node (lf 88521357631641) (lf 128107668906183) (lf 69826438291503) (lf 11543273516))) (node (node (node (lf 79791760605864921497911300) (lf 15033172047) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128105521225897) (lf 1761367) (lf 141304358904033)) (node (lf 84672462880915) (lf 132504104607917) (lf 122610245099679) (lf 3260747)) (node (lf 51131384569883) (lf 35738221944865) (lf 8121032745) (lf 10201096216)) (node (lf 7084274890716363292816) (lf 1679555) (lf 1974385) (lf 109963377180726)))) (node (node (node (node (lf 1335429) (lf 16107044922) (lf 1335429) (lf 1335429)) (lf 368677) (lf 15906480325) (lf 9445818463007429755056)) (node (node (lf 253969) (lf 139652339056726) (lf 253969) (lf 253969)) (lf 130303739076749) (lf 123159866572952) (lf 3260681)) (node (lf 118207768879251) (lf 1499191) (lf 9445746397716005191888) (lf 3342703)) (node (lf 1319071) (lf 5167980613) (lf 15906726059) (lf 10469629980))) (node (node (node (lf 10000375941) (lf 13423370312) (lf 10000375941) (lf 10000375941)) (lf 56628540137507) (lf 62128917192777) (lf 8523800679)) (node (lf 1187857) (lf 16040452267) (lf 53332555702301) (lf 3326235)) (node (lf 84122774184073) (lf 101717040758936) (lf 59380607778852) (lf 12885426183)) (node (lf 35736342732825) (lf 7896134315035445444742) (lf 16175177901) (lf 11274936360))) (node (node (node (lf 1122313) (lf 13422420040) (lf 1122313) (lf 1122313)) (lf 26940786647049) (lf 8855446076609906966672) (lf 69827243663455)) (node (lf 11879456905) (lf 91880723694654925561987088) (lf 69825498701855) (lf 3244349)) (node (lf 1269787) (lf 12953510063) (lf 8121032807) (lf 16107044871)) (node (lf 123705863954585) (lf 8560262142083443769540) (lf 132507192090855) (lf 13892943916))) (node (node (node (lf 110511187370117) (lf 16107044943) (lf 110511187370117) (lf 110511187370117)) (lf 8560081976655523119240) (lf 531472590289027094) (lf 17248821441)) (node (lf 83572884127876) (lf 132503030800529) (lf 9371954918370892693662) (lf 3342673)) (node (lf 121506572230797) (lf 4362469408) (lf 66527500509225) (lf 13892780056)) (node (lf 6644097059) (lf 1925327) (lf 62129856716849) (lf 117659958689846)))) (node (node (node (node (lf 1335443) (lf 13087801408) (lf 1335443) (lf 1335443)) (lf 94569275629730) (lf 663631) (lf 974899)) (node (node (lf 385055) (lf 139653010145376) (lf 385055) (lf 385055)) (lf 1062946280693907596) (lf 8255168603) (lf 3211535)) (node (lf 100615985488019) (lf 531454995955236886) (lf 9445746396616225063072) (lf 10200743943)) (node (lf 14966579355) (lf 5704884293) (lf 7584194667) (lf 123155772080156))) (node (node (node (lf 13221666949) (lf 14362001475) (lf 13221666949) (lf 13221666949)) (lf 88859811120685952352403462) (lf 101553310987325458780586000) (lf 7986798647)) (node (lf 2214731785) (lf 1450033) (lf 123709890977949) (lf 3326241)) (node (lf 119307280507017) (lf 549472143847866394) (lf 4353927054535982596134) (lf 13422362631)) (node (lf 53330676293661) (lf 44535120453641) (lf 1957999) (lf 123156577386536))) (node (node (node (lf 22541666164741) (lf 123158724870216) (lf 22541666164741) (lf 22541666164741)) (lf 92919941079177) (lf 6107619411) (lf 69827176546398)) (node (lf 14027202705) (lf 132503030849709) (lf 105785658228184424664121374) (lf 3178821)) (node (lf 10404369013426501148690) (lf 17114341535) (lf 62129454243913) (lf 17046683655)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 132507192058031) (lf 126455380754476))) (node (node (node (lf 110512261243017) (lf 17046683727) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 122060287959238) (lf 3187075)) (node (lf 17044108140563) (lf 417827) (lf 53332690051105) (lf 3211615)) (node (lf 990879889489084556) (lf 17248559289) (lf 132506789159081) (lf 126454038577176)) (node (lf 11476983971) (lf 1053962173398220994) (lf 508967238012370992) (lf 12214796342)))) (node (node (node (node (lf 1089541) (lf 12885590080) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 1712335) (lf 811091)) (node (node (lf 1187975) (lf 16107110512) (lf 1187975) (lf 1187975)) (lf 7449485359) (lf 14967070875) (lf 3326223)) (node (lf 6715326495144419672198) (lf 12282290327) (lf 7181492323) (lf 11274616839)) (node (lf 1318945) (lf 112163609419970) (lf 7584194605) (lf 139648446742556))) (node (node (node (lf 73735) (lf 15435874371) (lf 73735) (lf 73735)) (lf 100617059377319) (lf 132506252353741) (lf 8523833403)) (node (lf 5436088337) (lf 62126769446959) (lf 14832738461) (lf 3309863)) (node (lf 119309428072601) (lf 35738222026781) (lf 130857454854342) (lf 688135)) (node (lf 53330676293649) (lf 468414498119122952) (lf 69826572574823) (lf 139649252048936))) (node (node (node (lf 40134926016521) (lf 139651399532616) (lf 40134926016521) (lf 40134926016521)) (lf 128104984289445) (lf 50583239802948) (lf 140754603065566)) (node (lf 369322658980085779) (lf 106114751766697) (lf 123710025195679) (lf 3342663)) (node (lf 119857371906203) (lf 139650863055006) (lf 8121098345) (lf 94568200896536)) (node (lf 106113677861009) (lf 876623) (lf 8855513644349823500462) (lf 12214288438))) (node (node (node (lf 95117487743109) (lf 15435874388) (lf 95117487743109) (lf 95117487743109)) (lf 129204361732267) (lf 122060220711062) (lf 3260675)) (node (lf 47832447000599) (lf 3959840803) (lf 53332622934048) (lf 3318163)) (node (lf 2214846491) (lf 565315) (lf 1925227) (lf 92369446043676)) (node (lf 3020202019) (lf 6241755205) (lf 132507192107185) (lf 1597498))))))
set_option maxRecDepth 524288 in
private def p2295020 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ae31b822b062525ee0208043062d08761a38368842f085c007821c92f306444bbc0d3015925d62e889738b4e181a4b8c5cf0a7d25be26d847692db067c1b5496b85b602b24b4c2430a89259e1d6853e92cb0bc416e80ac8dc3111c05646778cee1b841f14963822a1dba4b0c5bf0996195a4afc5190a55257618a8313020608c411788c692b71c5433c4959859a10d42fc4957876615d41d749558b021614294494d832e127c276494b88a211b249bc3bf01760eea48bc3070c46118a32cc5190c5e14da32bc6590c22195a21dc63f0669015630b861d0ca9014e440866b10f9014616f8950804318cc18a401f83c6245a000c01f00a601443ae80550f5a000407a80b700460094010804f087624dc4a587a6887710ec3bf894b0f4e07540a587b3090a23f43da494b861a23d619d87a4887710ec47a89050f65251e1588272926316fc2f9401f80a2007c011892d8ec6248617a83088cfb0eb423f416b8dc60f8a0a8c5751049007e00080f5016e01540118021009e007c0a8882f0e7219f440c832902d61e340ea814301d20074400895506821f2c16f821304d608ec490416b82d6200233ec80104730cec18641518cfa254c07a8025009e0544398832903aa25340a54151804624b401180af0472247c0a848318fbe0d043e04239803e013c01280230472121407a830d1262050c0748831128e0d044a5801d11fa20e24a5c023004a013c47e87d305be084c135823b129524c60ea881f106323f4410423981ea02bc011804f003e24c449688310296075440e82390f8a23e61a087fa9063205c47c883092ab0bd41854953817202dc1b74239829605240e380e904712546109826a929f247c3ef494d890a1d0447e8744929723f448f87ee928f201c47e88089063249c2bb88308cfb000405b80230042251c4a580f5015e008c012804f0cfa1e1c19487910e3a052c0e6891f015a0d3c3c146878d0e1baa4a5c021004602dc0008947129624b61938329125905ae1a1816a9297013c0108025004602dc07a8001128e252c1a187fb11ee202c48288069297008405b800102d525262658654928f10ec186894586761e1233ec4850f2623f43ca4239815a00741698213047110ee1a4816a85b310ec28b4151903e218c3a089250fd9000616c8051011e008c0018001123e0c2408382f50d46054433e86aa928712f40eb89418886121c28b493f868e0cec3e1493d8aee24e249dc35506ae02b249cc27303e609d2499c48703ae052a16cc2d900a6013c012802301ea01543d680510eba24cc3d387b3120a23d449bc325123e1e8a486c2e3121924d61a4830c85b30b64499c3491263008c18648698d4a1b7638586dc8edf0eb423e42d980aa0144011802510d21dac16c85750eee24ac3bd42d980a221a43b282d906461d84011891e85b301444348765009e008c057876f0e320b64056891f06a21d8216cc2d9123e1d8248bc66f06f924460c7837c90d303d402a80af00460094027891710d2206448883271259244641489110aea24ac412492f84760c82488c81f0e62207448880ad05a624bc1394911920a2442497c23f125b247c3f04239847209aa488c823090e2442434c055015e008c434873910a2247c3f38925869e24c2490c91f0fcd21a607a80af004600940278869124224941a888fe92430d3c4924869865223dc496892f12422414434893186a202b2497c9050e91248647b8920925b0ca447b834f124124ae28c854f0a5924a600e8927870e0e241ea4925923e1fb2491c2f30625248648287f1123f0bcc184491d8552246e0c780ac90630e1c1c483e71062113c1e842d985b208fc139491780aa246c48b87ca923703d4012804f122e1f1419488f70faa24143e8491985b202b248bc02306960c3248ac27504e607cc10d491387ae0f5420283a09223073c0a5490f8946192a486c5af0c1d242e1d6854492131a84354c7150d51241e48382df05c6209a483c7c505da1f62482c4ad08c9240e19482df04d520d641a801c92030ca441448ff8e82218c05648fd88a2118a3ffc7ff0e5a007247dc663104523e619488f691eb1edc47a8487029523de24381e3029523d63d381e30f6d23ce242888c91e30bb430646bd8e161af2477c5c10b7223b604e83e30d2e1c5437148eb895a06dc27f48e98326039408f48e7899613fa472c09d00ce1a54389868891c71b7c34fc09d0d0e1a7a470c2030609237e04080d891bb083c18248db83a2079405648d98716118a46bc2ef00e209ca46ac2090609234e17a830683eb0a6c14b81f5050d160e2c187e706a6234640c88cf9002233617a870386760c1a33dc0810535160e42e865f0baa216431488530e72214441783b10bce0bcc2c18855117a11fa2c1c2f30a9e18a428c882d0e6e114418a83130c4a040c117867b0b060c2410782110a4e002422f8675080619dc38185a48cf7213c41687370a5614a41088397001219ec33e86e51002190432183e291971464464c2050a55231e004809d0cf21c5434b48c585ea2002461c009118319f433d48bf85e60c1a45ec0f5062922ee05080a306b922e61cb88b780120f8c33d87110dc922d634a87130d8d22ce2b9824304e50fce1f9801c916308c42e08536915f041426688ad88da188c18a48ab885612bc28148a98abe153c44c48a78abe1fd2452c2c506d1) (q (ReplayFast.packedGroup 6 0x18fc52e4a67872214b2532c4a509561baa531c2b50cbd10a62188429149d29862dd816a94bf18c44a44a5d8c5e16fc3294a5b8d061a641d44a598a3214e252bc391131926f600889bc94ab06540ce84a094a716bc325484d80222132528c2090611293e26384cf11d9293602d81bb0259292e22a80f901bd29263e787d90b5a28ce0088a32948f11542304a45803600640088710932b167c4ca4a43813a1c342e44a41885623b251fc4c3074611e251ec58914770024362827c9467006400d86da9213036c0a98909021126f600d80190ffd255e00d80190df91da600d87689093089c424484d8036006438a48498446249a422c41911c60eaa420c2c50bf120f631983129073176c29f483585ee0be4461482f80d6036240bc51b0c491f9626384cb0dd61a0422d86850f93147431247ab84121dfa3c5c2f306291da600c871c8dcf121437347498c7228ca00ec75100391d063a4878a8e7b1c643b447158eaa1c52389c7290e251c4639887108e3b1d0441a470b8e8a1c2a37fc74d0dfd1bf638e86fc8de31d6437846e98e421ba236dc7250db51b5639c86d48e6b10844ab43f78e7a0fda1c4c04d07110ece21083b2875f10841d743b188420ec21d5c41907550ea620c83a8874f10641d343ab87020eaa1d4c38107510e9e1c083a687ef1cd41fb401b80360fda008c01107ed006600c83f6803b211400e478b907a00723b4c76900391c56424801c8e271f9400e4711902e0072385c83900391bfe420801c8dfb1e2c00e46f1909a0072374c7ab00391b6e3e4801c8dab20bc00e43f187e200721c4c38900390f9e1f3801c870f0e1c00e46858daa1a12369c6d50da51b3636a86cc8d831b5436046af8daa1aba353c6d50d4d1a4e36a86928d231b5434843e38dfe0f8a04ec6ff0139002637f80088d771bfc37e467f8e1619fa347c70b0d1d1a8e38886ba8d3b1c4435146998e221b6a0b5c71502d519e638a86788d2b1c4c34a445b8de2116a1f1c6e907c5027634e809c8d2b1a5404e46838d320272004c683001119fe33f80088d0b1a14004495d8c6a2572493c041137922be31c88ae8dc7107437146e78c4e1b9a489c9271225232e2a988ca91cb00fc47248b18c6e22c24edc57713b525d633089749473153c4af49578712255a010c2fb004108de02182368467010c11941078082041a11ac0430469116e1c1845a8b9710742e54439882e10e22e4c41d0b91173620e85cc89b3106c26c44d58836135226bc41b09ad0e6e1bf839a80cf00fc0334065807e0192034c03f00d1018e01f8062875701141d543a9808a0ea21d3c045074d10de20b8436821701040854109808204224eec57313b925e6211897880f3011c03c444d883e1132225c41f0895113e20f844e82430124090411f8092047a091c0490245177e21285de8493012c124424b8096092a276c42309d90e7e1c3839e8bc310942f045e3884a178a278c42309e113ae21184ea89df108c27743b387120eca1d7c389075d179621285e487630e241d84285855e0a124a6c423129923a602488e8946f16fc51ac5190a6d28ce22880ff08d927061d689c094631a9434dc69b0139256e004895b0d4119e633c8008945f01ac135491d85020a4a069c0d3123928b6310852a945714ac514c62106110b5e17482d70159289e1c5845e944b0a040fc48c182a6002446086aa8dc70f8c2e486e30e2a1c1a511c413082a0a5a510c10d01e1287e2ec860a943b045423c49e5900a279250dc077029928660fd8292942f08243ae4a15880e104c30546b789a61344476468787c61a1c35b4a13942602720e0c09d0382284e34a87130d6128462db8608941f028c0508362941b16fc406426984d20f4234dc70b0d35267e313899e9417087c0fd826e94130bcc1154a078c5618b43f74a059016204c265880887430e1c1d04a038ae217543064a018ba216a430549ff86520df24fec04f07ad27ee228845e93f3066407349f7833202b24fac49b08ed261e313898693e727cc2b7855b0f7127ce3d6855d10b12466175891893e30d641ad80ac93df04540a549ed80e203624f5c425083e18324f4c45108dd279e30b830693cb1cb405649e381ea2786261847a850b164414249df872215ac4c649dd8482175c2a049db85de276603a827288af115c262846a93af02040e9817a8ceb1c4c33a800893ab0a742fa49d380ee09ca346c7110d1927461d1846a939f175429f49cd882a02224e5c9b5060d1bae37583e2939308242b18254938f10c41e0491b86420ac448d49c58612013c0fd826a93870e4423149c180ee0f524dfc61b08c126f607e80f9118d26ee104891e93370e444cd49b9885e0f0a4dbc309136b188c23049b3898611fa4d8c0ff0c720c524d7c3a50a710b5617282d5015926b616788b5916a027234bc697013926ae1d289a98a3214d20cbc19702c1269e2d98982934b114423049a3885e140a4d0c11b0641267e31687f88dcb1b941f1499d835e0daa4cdc5190a51266608a847c932f13dc0934995872215842974993843e09424c8c1bd024d25fe072897e931f12b44c4498d8a5a187c231498b872223f24c4c39108c901860d880610259261e314889c930b0bb430749638aee183a373c6290c5a22744b187f88d030f8c34086e69307021c14d4981855607dc143497f832605824bec1150641) (ReplayFast.packedGroup 6 0xbcc1824ba985c618225d3c2010609135e37b84d6844f089c11188c6974b138423b4ba3874a27a25d0c6330a8a2e7e10f8922973b0b1c5cdc1bf06e12e660cf8142972f133426288ec972b03d41904b3789862cda5c9c683172320d41834a2d945a0c125c7c39110012cf61c88b3c8ac7158c1048250971b07ec1864b8b8ab217042fb4b898b8616ec4764b878afe22da5c2c029006a09c25c1c215010a0a6c2c7c2910b1e0a1a5c0c557074a0f025bfc54d16fb18bc5bdc5bf13512d0e2a68a36935718c42df89aa93bf15ac1c889df0402118c30f845316852de6217850096ef0d241b54b75881a0e825b9c4f90bed2dc62f78a410c76194a5b1c63b16c52dbe228846a96db087c12187df0c662dae02a83128cb309cc10f82430cb220325b4c2bf06dd2a462cb8a9096cf03740834b658b7e297432b863b149d2d8e31e88ec96c30e3c1dd4b5f906a0c225aec0f508f12d6e15b826a96b318f43284a41886a29025abc0ff1362188c2364a75841229d25aac59f0be92d4e26584fa94df0d542ef40f386aa29ba076c0ed001a03ca5a8c1d9169f0bac1be4b4d856a177a5a5c1b1024d2cde59b865e969306ac1b54b4784220c225a2c6330f1525ae177896a9633081c58c4b43960214a259ec20914522cf25a0c3a7167f1a643724b3d841214b2471c5370a6a08a44714b398b2e22da471c8e3074d23de1928115167223da59dc05702592cb61a183068b37166c5964b3980e6249259bc5b70a692cd631884cb0ca12cce2328a7f071a23b2598c5290c3e117a2c2c5850c4923be2fc85f5086a10ac4774b2f85f608aa33dc2e50cf52cb628d88c8965706040c484fe964f2c9c1b5430186022ca622a8624964f05fc19b4b258a461892591c2fb01fa0c52590c61f0a712c7e2e8865e959313845644b1d8732082c4c64b1b85f60ce258cc69703fa19e258bc1b906e12c562dd8652960f105c20d84fa95cb0e0c1bf845e952b25ec393400394f22ae44764001952a093c3d2800100060bd457287bb14a62bac3d04ae5849e1e9454a855f00012b262408510800723343d3866d0abe1eea000c00300021eec52987a1151b0d0446940018f661d7400187b10e3e1ebc39088cd0f4e2b24313863f1532234c583800106820d0c32587a10efe16cc2d58a8d06fa0cbc32a8925015e1bca564c7b10e421efc46983410686192c3d0877f0b6616ac5468ae480071ecc001866d119a1e9a001c75d0f7623343d386650cde1efc3db80018c4e2a7454c87a90e3e1ebc53f82f511a60c241a08003037604b40938001017229841008b00800729fc3138a9d153218fc34b86950d8e0b3c564816b0b7617dc328842f09f2189c54c86830d4604b409388e50006001417d831314d208d2589c5b90a69000e34188e50d3a000c01288fd02152c4633d8924961f0c4c4248314961b186c320864315861baa585c08500752c2612a81eb04a52c1e3138ab0846f08dc1294a9795022a5c582c59d02d52c0e07b8126960316742cb85270dd61a1457fc45508c5093e1278afa95fb082411c4afb950a201a57bc1bd06d51da64318768849f093c57b8a9495f308241864af78ace2bd6574864a95e729142d6882695e316bc2d98aef90e2006c008801900392bb6315894a95d70d041834ae586fa0d4c197424f952a2a143b1824f0ff61994409866d101e15b4337880b10061ff43958a4d15ca0af410489b706122a042558a4f00a92ba62ca8ae7841228aa572c8030ffa1cac53f856d0412272453e89b70612015c25588350dc9093e3b188030ffa1cac5728ae7101e19ac40581bd025a015c557836f0576093c184883500aa2ab43414ae78c9a0d9440187fd0bce19cc279856d04122a044c689b7061a0c2422e834915ba0152572c7631026198c330880b101e06f45664ae3836a140a530c5f914c210d434b4ae1836e0daa56fc2c906760da256ecaab08c22b6e56184b08b7b19e446186970b7a1b9256cca9f05f61f8a56bc4a509fd04ae020803f02552b56332866f112d23ee47d882a95a7198c330889295a3105c20e85f6959f0fec1fc8464959b0b241b74acb882e106c2804ac9885612ac2fc840108c92b1e43b866510352b1621584ab09f52b0e23083ff08c512c634086f509611bce55586950d361bcc37d84d508a223f423083ff09612b0633c86b8957f19bc3368892957b05a42304abb9556135255cc38306fe118a55bc2bb06d12ad6559882b0cc2209a559c6650cda2282558c63f15462a940934aaf858e06e41b74aad834e06240934aab88a6124c2304aa98996042a553c45108aa256e4ad810a954312645504aa58c7e062432a4aa3830619520e2ca1303892a8606d88c0953f0e0c1c28624953b18fc54dc4cf0ca929862fc85f50856298254cc63f0b86194a54bca810a5e0e5c0b54a9595161ef2547c7b1151d2a4e2db8540952316743724a8f8022006c00c86e8951b0a3416a817b02ee038c0ad801101dd2a2e5428810951316fc3178650950f038c0774a8585ea2942541c5010bde195a540c5970a3614aa53fc453094a118253ec5bb0b2e17d23b4c0110ed129ee1be835105a9291640e8a4492af00444ab4a79808200fc0944a7784060c3253ac5190aa614aa539c4390cee1bb2538c0f5025129be2c685de8fd71fac00d801100321c4a536c4ad08c129ae31f8a5e94d3))) (q (q (ReplayFast.packedGroup 6 0x47a396c0e309411b5e10187a288471094211865e8b5316a448e44a784120be4184445b88c6187c29443b78a4e2c04229846287370d34182416985e605961a588dc816305a44058061049a28843fd88110e561ff4401898306961f0c36b87630362049c1cd87df0c5a0bcc0b2891f01f203fc5a386650cda080433f88c31026203c05888ab08b61b9428d83b688b7129c26384fe876f1b9422d863b0c490e6e40886d70ec605a440581b1130606b4096804f024e03d40308a210ff60d2c3e182df06460d4c40986270736200432c880d0a321cb40fd826b04ea087c2bc85390cda0edc52984a30a051cb60b48bb51015196612183208737204451087fb13060d2c3e183531026189c03083230dae1d8c0b4880b036206b4096804f05be2014396872b0ffa0ed45ee880f115619642ba880d0a320e6c2df81fb0a6e277e10f826a873724ac18480250c460bdc17c8a6d07351b5e0308a210ff6260c1a587c305be20143968329179a2f5403b8bd70dae2f7440786590aea203428c89de8cb309cc32c824314192f7616f866d0b5e15dc30784471249277e19489df05be16fc29b821f04d6014410a8bdb8ffe2f66086832097af20442a5854f04e6090c4064bd582d2202c400898f100d2f363ef880705e62044316806114421fec194898306961f0c16f81691016241448f839103f6200403b826b1797087c1894b3b885e13ea4c1c1691016260c59d4bc58b7e14da5c3c2eb12492cee4e5880693bf204431386d786a6204a0b4c061102205a42a585650abe2004407844317221b5a0b4c9df02d21d8a4efca210ff6018400f86d78f8606861a5816d841e0c3200fc32905be007a0b4ca210ff619bc03088050e5a1b5c107820104221f0c40389df02d20c1c17981a082d328843fd880702d205b440449df900a1cac3fe8803094612ec25a846108ca26f422a8453072e2e1a0b6ca210ff619bc4038811100a1cac3fe88030c96294c2d985ab101e26f44ef84db100212040b6896f10260e8c1d68b7f10191b5e18486210c46201c295846105b31654487406185b21d8c3d282091022159c39587fd178a202c0d8830900c22cec310862305ee0be4295852d14da1b5a5e2c7a5041220442b38a210ff619bc40388f7936e128c57a42d98f4a204416c880111ee201a5c2c4a7098e13ea47bc2090ace295a370cbb112ca0d5437042d985b2202c4c18209136e201a36bc401073719d436b839a85b328843fd866f14421fec10488050e5a0b642518807134a247c40488f70fbd0b662438a210ff6078c28b82d9088a28843fd81e30a2208245c28af89773167c3e14b85900a0d2c32587c30b5626f426f89e5123e0d3c3ef4a2190222884406854f17720d2439587fd10060c341088bca94430d245108af90f4928861a48a21133a1d8a510cbc500ee15d4403834902c62f4c4058487060e0bcc5e687df064e090c1908b8514412f4e1a484ad13952f2e1a48bcb06d12f46193811102952f3e19388b2979b201439682f30fbe0c9c121827301a605325e5c62906920dac0d181b317262f2614f829d0a6d2f165e28800978f15cc4e74bc5900e2f0e1a48bc18722245a5dfc243177b0c9c4be4bbb8c4223525dcc62117670d241834b918cd624325b6c2111721284618286210a59274610489d09407080446149d1841e0b424c1c4ad100d1bb60ec8a108adf173c4b341c98b9e15020d6c811035a18a4315862d0c4e203440487df102616f440785d50a9620444b385411002090c2b787a4835b152c40881ad0abe15942a78567101e200440687a513ba201c1a4893f0f0a16bc17181c90b9e18244b3853f0cd619844048a0507462dba0e4c2e30b5e201439681f5086e021c040864b137a02b4330815b102612840e484c309ce2db440489d10a8910de40284b917650f3617189828393186c228880912ce16dc32941ad902207243d281ad0a9e20320e4c567102106b60d6821f0486248c3ef41ad8ff60f343e1834b0f0a06b410781c8835b204433681ac8393152c40886ed1002157c40782ed039210dc3068a030bae27944ed8323141d10de402872d088e277405641c983920df4191894e879b1fec2a58811100a0b7c1e682150abe159440788010cda16bc486843d088e10dc30485cf0bae26f40fa84b901110f363fd82df0a9609b41378329009e1d8c094854b05be09b4194876306461f7c13780f501fe20242de880f0cda24343768801079a1dba508c1c901591bb62b288108dc3280c5d886e08b7b157c40844379022294c0d6c55f101d05a62288811100a1cb44d28a6d094605a4405866f14a6203c2af8af5024e1e9407f81a185be1f7c191834f11b60df20b6c8050e5a05b42898445127505b6402872d06aa236a0b2c7a506921fec16f82f31022201c39587fd10062d1c48f81fb040202c44078a530b5e128c149846108ca09dc30d861f08aa114c1c883970a4e1a14375880102af162c2bb8a108163247c10082f3168e157c4ef81650cea19fc34486ed0d5a2ee4230846508a60e5c29380b1036206b40d084370b7a17ca058c12d024e019c07e80b102ae05b25dcc169095204b45808067176f02e405d85f882cb115407c8a4b08c2059409349ff83aa27fa5dac807095a26da5d9c4bf137929be24d8a6f0cbd2ec62ea819d0cbd2ebe05d80b70a012eb60ad84a09757) (ReplayFast.packedGroup 6 0x185c52887bc98c7006c36a4af3904e169c5794c618b5a10f43034c5f8ae2273a62ec049009a11f262dc87d097a1e4a62cc4b90b562a3a62bc5d50a81311e281849309b102a60548c4693ef02a44fb49198152246261ac0a9186930ce0548c32962302a45884977815225da5c3c0a9170d2476054891c971702a45c546ed81521bb2370c0a90dc125ae054896a94f702a453d40118152004200cc0a900310b5605482d4803702a400d492581522492069c0a901a527c605489f085af02a416b491b8152246a4b2c0a912c9236e05488da927702a449d40ad815202b25c9c7e10c6e209224ec17302f612740b04b178c4e20143de86330fee18bc44d8631111a242c571c85d0c2a270c441486d81a2035c139481d819a01e2402c20910090fee27f83fb0a01201630b83088aaf0e942ab47b1860e0c343118463004e2e4c1668b16815302a440244258d320e9a211c34711491086166836e843b06fc1668370815302a4466881c815302a421140ab886a2b8a054c7b1043a108405580a9084a1934402836314d221b4121854898ab1b4c1a64c538d0a1b7a3d8cc530f6121e61d2846a8847108c43c4c53950a2012626c4cb1295312e60b830c983b07dc1244bab8452094a570c2b706d10fbe25e864a87cb0d24570421d87ca08721f6c05506110f961f783ed07ca23344de4b9b841226da599c34702d921c61618b9a90c70d1c3e7c20f1755107e41a8ba711850d860df869e843b0874438841f084a20743e787b105da0d82428c215183920f617d883c84a3081412847cf90c6207410e887110a21f3c10189eb8cda21d648789b690a3207410e8871083e109417383618cda182a10ec361043a21c443a87cf040a214243ac3ed15e1214643a854b0b2a21442ca857113d52146428886313270e44297436190ea087443883610cda165420f84250c1a0b9c3e7820513d61084212853e86c321d410e83ed15e220742b385950f9e08141608a3910da264c599421d87da2bc43d88871189a21d410e866d0f9e165433083610486083c4f5ca3910d90d8605580a906c108763e78871083e109410e881d05da18342b98c4a843b21c443a87cf0b2a083c51c886d0ae627ac15b821c98a30bcc41e4c4d8f9e31344384c4b989621b2627c20f0a553136625886d0ae62cca625c8750b2a31261078a38862f0bf407c8316988f12fc25c801a8847199421145e3856a178a18cc7bb0ace227a188c3190c2e0c42622cab91065310e3d98567110531061c887e6987f1884309831293c7278c32a4c3d85e61fda61dc297052216540fd852a987308243dd4c3785e626c261ac5b30b56006a0bcc17502f2031c0454c3382ee020449d43b7968e0edc1844c318bd2170c28184fb0376293a614c63d098e19442f484fa9837306c6088c28985f0ab41484c2d8aca0e4422d4c2b8ace28aa614c7c1151a1f7a613c20f061130962d3864a983b021414d470d813a1c3260dc66d097a12fc60d84b90fd630740fd8209041e1e8c3e082ed052619ec2c8860b0c1215dc2254c1d89463072611c4a31395306e2098c1a9843128c4db4c1f84c6182260ec9b70fd9306e25c8c198b4e1faa4fbc04706fa0aa406789f6982f081c0fe88c29427284c0e14c158b762b72549c21f1525301e2af85f6953f0ca403881428fcb2a7c3f24b71882e2dc256ecab915b92d061c08b40954f0e0c5534b33884210942a147e588361f920c9c41703252b465728b328de7106c37948ef95a223ba56ec41b15b910a620d842897f318c45fc4a6f87ea29ba5c4c41d1711290620b8a40972f106c5cb48ad8c7222b2113c043044d2d5e31c8b568d6f106c35b4a4f8836293a5a0c41b16812e2e1918c069707003c5c146e18cc21b82553c041154d093e126824e92372fc448d49ab857a2e2a2d8c54d13550f362d883cc98270bd45964a4b85fa292a517c2e1145d266e2a8899a908b01144224a4995e229222b7c5710add2bc62d58af091f72b5447d4c118cda294a519c7cf146526f640289bc909b21d44264735809a1cd21d9c04d07650ec602683b0981721e40088c0a9627114c22a86850dbe1bac1d38b12981f126c2784c0d8a3215445334557885e155c1dd4395872a08442964c0b90f2006c00c86f0832717c40c94c098b56192a517c215145d0f1e23f83c708f52fbe5f7826d04261c52485c2430aea242a5a0c4cb098e2d02603cb51124930162518988876f08041db43af809a0eba601c4bf0c95300611e854094b3154452c4bff823611fa5fec431037e140a5fdc4310a0126be2a88519135d2fe62658a5f0c3611aa5fbc19906412fd60ce847e97e703d44f44bdf8b3e083c5ef4b5b83f62d6a5f8c04900960c825f7c26d005609ca5f6c2e100d62c8610a827482432c8423740e581ca04825f5c62f0b8e194a5f4c4ad09fd2f9e20783a097cb16dc2a14be38d9a1baa5f0c63315361a5a5efc5190a9a14aa5a1c62f16852f762c685e48bdf01dc13a458b80ea09d20c9ca410bde162a090c19302412f5e2e7854897ab09141904029828e00a40a5402d805a0e8259ec56916792f3619d836a976b003400b821892af217c4c788848f231e444ab4a2185920da2506c6270ca923c633688f092ef06344bb498390ea16b42d3884c8a8f15d41d6854683f30ab415881f8923b006400d83890e16138423f84770906)) (q (ReplayFast.packedGroup 6 0x192414085930b6e195a669c48519a632e466d4cbd997a06dc453836a997b32f43c94cdb8f262cf43c64cd3827a037424283b1023604fc09e8ca305160214658428b927e0a2a651c49d032a05ca64bc4cb15d92efe40f8b99895a269209bc8210996090c52f861b172a11b206ec137104620ac64b80dd177e2084265832704860c843e6c0f515da207a09bc0dd04861f344538327064204dc1b482b7171a09aa3e6c7cd01ba32dc5708489064e090c08a89a117aa1d041b580eb00da2e623e6c0dd0f9a328c570c327048601dc2ba8ae104e51f3619d881301ba2efc6468327048614c424483b500ee15d43e6827305a60b842a2804d17ee02b25fdc1b517f5330e30e830690d3188c18346a7895a2e6a06ec869103e21a4411882b0f4e205440d853101ba1a9c1da84851042132c66583a919861b62353c86918da1e9a06ecc97104620ac298830f024a31b41da84851042132c6658aed0752060436f86a7020e0374528486990d2334a66cc36b034606cc3414cd785f20c1a66ac369017a284a669c7b7196e2be2662c055060d32de19d880a90d332dc6628869199f23344094869900a325c5a48485076a14c41878125199e1ed42658ccb15da0ea44348cd1820e03741834ccf890a0ed42988ab706d6331c0d581bf14b6332c666c8cd1011332e2658b6e94b7106452d4cc5996e0cec66288129993128c4d24cc58676201c19d8485076a14c440487fd100628146624bf987022fe441b4cc7808201144f48742967f132c52f8bf913f613ec31d863d07520fe459f47cd868e1f4c3e387cd09963316228846b19830ea434c8cc0998713fc1fd84a502d618ec52f4cc188a2297c53f8ac30c761b9265fc79514d61e1265ecbd3119a1e1265dc68305760dba65cc209126932de65b8805919a201a19ac34714ed0a2e40287a50f420bd431f8239066a0a2c1b44805919a20143e14cb7992e32d45338c68996b23d419d8b3d100132ce276847e99631ffc64388d294cf159c46a862105ea20041048a66995f06ac27f4c97992e1962654c2430ae61512651c327048625f42444c97864e090c4be8895111a228c2658c7f8486325c32b4135826a053a637c0e901d61c2a635c0e901d61c72503c79d11d6220a4c3c88d107329ac408480585820da232cc8290f7a185e10482391021184e0548174829f074c48d411b8236039c4a68bfe805700ac01c83d2805300a40a786290c5a1fcc4c38353005218a40a7882518de20320a7c617005218b43098a07100a1e8c0a787610cb21f9c014862d19461fb232cc485075a01dc2ba89c110720f5c20287eb09ca11da30bc61306a631fc30b81150cb231aa381c20f0fa9185e014862b0c2e20843818808991307ec11c4c7f8c26053c63f83530ec931fe0a78c6f0ec5289e3b583911371267e008801b19511b9e2518a268c2700a43158627029e267c3be888f022a31fc0148627029e1df4315888f0ace0824309888507221b9a63fc6590f7d1b9e373885e98cb228c1a987f6805332240a7877b005231fc3aa8355195a31941ab88050f7a24641be4c659912053c3bd83651202319263fc029029e1dec3aa8c890c2e228c31987f7064a204463f8a7b15d61f6a63fc75515c7077c4924a6d85e2183a014cc890052226c3178c7e80533224332802886f7090c5c3827280533224337814f0ef6228c318888d15c62254644814f0ef6228c31987f7064a18c444681150c2a0dec0a380290642091438a80e914da220a656c1df039a02b25d4c573175132ae272865e990b32143ce4ae3890a2b8a651c391194532a600c873c994f1cdc416884f14061a0a652c1d30159328e30a8462923b004448e4c598efe31643d04a6d94da1e72650c1d30286327e07580e90e2932764c1860a993723344084c9992d622ca648c3271921254651782e112a21c5264bc5b7186532563038c9381ae1822343c687038532465f889f08c27184c296407380e602b2645c4b9181519661938658990701b4014814901a600d41354be5843e0e8c5f24c7f8cca228a63bc6630cbd30ce2a487350a812c5e2b985d50a85279e2d5884c914f322c308c3491289053e4f38c830c5a31dc58b8c7f06a61fb439486150c26184430b835506ae24ec48c87df10620d0c3c18c1b0dda020445384611876128c13b8c33029e0ce263fc9e7190618a463f8c8f904a0cec4064c7f990618b463f87e106761f7a643c33b0ffd31fe6468c8318fe321c4858c76991b207c19d880699171fec1a18786990f185464389c31031321e30a833b171e118a63fc62b18fe2082641cb17190e226c31b87f719060d4c4144c878c2e0c1c63b8b17110632241a987f70c7222340928615190e0d543aa8575075a20e41ab893b123220441a183410f3a1f6c3768c85170602046198a8702f5322630b830718f220a2643c9c310b928fe07a8a3e990b12e425f884c9907185c63c830699033204314862b111132064468635113531fe3158c7a98fb157c2b2885a98f70cec4044c798676204258bcb170c2a221463c89c310bd31e658b88a3130e31dc315888f1216267a63bc8050f7a2c5c3df8c6b0c5a0d4c3d14c758022006400d870a98e70064008801b0e8131c600c801b00221bfa637c33b13cd31b659e8818974b12041d68ba498d731ac40287a698d72014634c8cd0f49319e164837098cb) (ReplayFast.packedGroup 6 0xe8c5ae4b7198d22efc3d346cb818202745b886cb05a132d61d185388f9b244c01c83d48417082c3e64c6998d226ec06e8c53919a1f7a61fc98f0f0d0d860d5836097d30104021831097c731a43d34bbf81ba26ec3f04b3f89fe338427d4b1998a60ea2585c9bb0fd92ade1cb89fb0a5f100c2974a67817e284a521c0bd1615281e1c8852f131214b420184a50c32146c28e8c3f0dca194c15286a3046928162338bf91996297c20c83a90c7618f459f86d9095605aa4a6ca0d00aa195c31d8a95083a290a3e6c3990a5911c61c887ca858f0e4449540dd81ba0a2e667882a829f2adc58c413f929a20aa09bc5370c322a2209ac94b08e10376673813f064e037409a88290e620a2c0a78136851704fc06e8825051620841638bbf0f0d0b1e265835f103201dc3e682c686bf0e9462642c7864e2814497814901d61c42145c32701ba04544cc8a0707621e1c03b814b033e11ec40f84c317d104d606e813f026a0c9c5f8814f048630cc5fb82b506bd053e1218327022a26644d0892f19060e2209ac13f064e093406e814f058e1e741458883022a04d2163ca07130d053e09f8327049a03740a78a6705170a2c03b82c694cf04544cc83210746087c5f1414f827e03745038ccd09960c9c5358a6700ee053c07a8aed100d053e0a7814a94cf29ac2658a6710fe262c42c4a67989a0e944004a07864e33d40748a6691d7011c0a4447188e20e9442942c799a6132c50384cb11d60f943c98aed01ea0c3c092814b1236067c05782c697c7046c475428b99a60f941454a67864e045467a8999125e03ac1c44a05821a03a40a449498c3214aa145c79319ba332a09fc13f19b2208a09fc13f0ff618fc1458949104104fe09f8c9a91d733ac43f413f98d223ac09f8125100a0c3c5338b49156e2e744668cc710062814404869b12961a946684a67900a337c19d88031012332c65a83b5198123ae40280dd022a04fc4758b270ede299a593c8cd101923ae19d880d0ede32d21f6c8610e7e20cc625413f824a04fc433883b0e8e1edc411880b18962c9a09fc13f07da04fc145c7fb0c7e045406e828a827f23ac09f8be291d7201406e811511d504fe65e813f199933d608a8149028e033448d4bcd8ff6229c4694b0b818214024f0ca850ff523ae46687a5027e333414584238c3a2942145c9e10ca904fe66584cb0c260a2a09ac9e111d5046e28c854f0a71037609a8885026a20ac44b80dd027e046c44e832717a612243cf8423026603ac074892f0de124f6109826b05a60b84056475991422f7c3ee4423905601dc5e68111021a0c9c3ac86f116161f741a3842306d2228415b893c961708ec193821304d60b4c1af4759822201dc3ac8327161633d44508bdf0fba2fb410a80ad047e09c267ac11100ee0c9c4b58ce9863e09ca585c577079222845ef87dd042a2c2a5e6c3270286067c5e688128237121444283b1112e04541938bd30f3e33a41938115125e046c3788cf300da25b40a14cf3864e321c49f8cf1801601b465282d3042a33b611f826a826b04d4673c78f1045338e1b58369017a0ae4509478f919a202a09ac0dd026a1e3c26184cb104204542428cbf876211fa626cc4d08d51e3e09a878e994b01b407589b30286071c056478f8caa18fc3fd4135826a1e3c07a811510f6132c2368c4d8c3619523c7c1350f1e12145f1c87b14d6201a3c7c1350f1e2f8a163c65506d6186c1a482c70f292f8e1f287928f1f03741d88135027e1e3c24449b380e2074c0a1478f864e24bc6358ce28b8f071c6524135936604d407a85c7189a23ca2e3c9b3026a121407a85c7099633322e3caed19ca202209ac9b3027e121403b8327064208ec09a8cd3099623ac65f42c789961e2438d878f08da258432a865706de0fec163863b0c7a171c5f182d0826b04d40a180e901d632c24d9c0dd027e339c2448115076233b44d989c299df13dc02a49b38c3626ca676cbd30f1933ae5e9879899cf122408a832719ce33a607480eb064208ec6584ce789120ec46714ce58c7e1952671c115064e2fc419081350562050c0388bf5015904fe09f8895027e228c671813f091220e641c88f299c704fc06e88110c7e12141d88115136726cc32a4ce1817e070266fc381070620dc265846a98db2d8c312413f827e31b41f6c821104620ac26587a704120fb25afc6e507322d7a636c7a7090a31b440f413f827e338266cc86710761d1c3db8cdf19b104fe09f87bf129b2bf4409413f827e045407a894d0f6a132c57687b2929b04fc08a894c827f04fc670c86710761d1c3db8ce119b31e5c625c34919ae312c55b8cd899c3225c66fc7b70e8e219c0928163164e202a66ac0b714252c9e31f82f506762f3455b8b2719a904fe09f8cce981712fc6054cdd8f32336e1d2878c8c2701040228470851710641c084510996258452f86570c7618f42e386130515334e3ca8bd310f50a2e20c836f07f60a2c15d83a50dc504fe09f894d197b1e9453587b4929b12241da80dd17f233342658a6b14be195c40688030e56201c30d863b0c7a16fc2e3828b0c2706ac0df8ac316c50b1e1a38b4919a21a945a4865706d6171c0df869a85170dbc1fd8501058e29ca039c04700e504fe09f832101ba0ac424283b117ea0d7a09fcc69197a334c09f813d01ba12141d8828b08fe130c4a681750c26)))) (q (q (ReplayFast.packedGroup 6 0x2d765bd8b5d06292d9e0b586b9046926a61b4836b059a0afc4d446bb8d7608d25adc0190022318a5aac4bb0b66192a5a2c5b30fd52c260c18a12846f2c2411b4b3f86fe0e142944117822e0564073458b8aee25ac2c580ac960f120c4cc4adb8226052a568c071029929661628b548d7b14641d28451061e18945688a5917d60bdc35286bd04652a4e30c8a9318992b46228830f189a18944f484d316cd2b3e2ca8a3895530e5c22f4a938c9e14d2541c381070a14d2511c45110f1285641e8a930ca5281e326836507710a660138464815305c425c80a9186a0a0414c46bb8d761afa4c8ca23082a285415781f492f72b6c4df46ef97ee25ac13543bd877a0f0c2ad83aa8d1f12b4482812d004a02ea339c5ad0c9510e62d98a448773015c33980dd1046281c40f87650e5e20541dc8439060e22fc02a84f704121a3a21cc0571046207c06e8a070ce60ee4256876514fe209c0fd872f102a0c0c10487a70ff618fc1a08a9d0caa1f1448384f70b5e0a4c0968277004608044bd88c106710ee606e87651046209c0fd872f102a272c2308465148e0c0c30d80270caa133c10487a7017606c43fd83410f8a241c2d7829304ee080419c88c30d56264205dc4650a0604b405d8acf077210e403386910ddd25ee180852315fd22e6367834c8dc7080445c468f824e1a3c096467380ae208c40f80dd0eca281c414897b0956128c53f85e70ce6192c52687a70ff629ac5348821104a1b8c10f824312461f82526c59502a125ee53f872f102a206c23089a50c36208432a865314ba130c26785c30b762094216850303762b444bd8819025203d433e4a0780ae207c06e8765140e208a371c72f102a18fc53486550ca61b8c41284f70b6e151c096805d103128c61cc88348dc7194c3718654940f1cbc40a89b70612247c30e862305ee0be402a8a5f08c6133c27b812d024e00944ad499188a611540a9497b80461184232861b08a6194c2e18b8904120e3447248b5916a0b424a6c39708c9233e255842b0a051b8e2678b88865b29fc45b410b8cf21a2c033405799361e3c02b810b06d633bc183410b81ba015c0858af70ee1042e4e5805780ae03746228a070216323419d80dd095612943b187a5037a04b402786e3061e314448f832d06de087c5ad46e3837a2644096868f061208045a381bd1596264409689530dc6186c54d8aa68dc7270c23180670a461a2c31286cb8c7605aa347c62305ee0be44e18463073219e434586a100ce023c5548bae8217015c1a380dd188a281c4a6822702160c3c6288b4512f61b2c0de8771148e1b8c34746cb929a2c1c365468f85e62c1c5a388ce821703744a6805706761d8c40381bd025a264452389b7134a140c01180bb08ca042c1dc86a50d1e019a506c02308470804553405781ba0cec5038c450ec6200c0de812d0846293402b8209061220d454d8cba8a5f0ffc2974a078082264438b42278c7a131c32a41518ace2b9a02fc05f044d03760a880dd0ff221c61798a07060d07fe0ff8870940f20ac502c33b102526a60d18840930f084c11e826e82a303740a887f105e6208c65b830690831a0c5b6830c8d3b15842cf842f1081054641c869d02a2314a33fc54f13510546397881510362dc4126812512461e2c33f84cb1732332c52f81050cae05445f285330c760a9440c854b167e29943608a0703d608d233fc78b12461cbc40a881b024a33e44ae8987095a291c48f8905004e19fa4c3c2f30e5e205440d8b470cfe11545238aff123e0c1c29186250c7e18ec1a686d314c92576179870f83d60c22365c36f0d96140a371c4cb0dc62daa34ec70f0d3a261a4a6c4cf195d1b2e14e86ca919f19fc084822d14611c3e62980dd18a21a745fc8ccd0dc7271c5f484cb0e1e233c4578ccb0cae06fc1d282a51982253234ecc53168a03d46288be90d3a2dc4126812508ce336423d88630c7e18ec31e84c30cae0a944ae8a050ffa195c4e38a650dc61b341b085bf06de290c16846e38956195c4e38a650dc60d845414a05938e31445a28be915ca291c59581090cfe1a94116869b12f706fc1b780c10a052576108891e919f132c5028ccb0cae015429983128d3b1a7441cc805103d1a766298b710d3a20e4244882102a2332a41cc72f102a206c179812508ce121440c8309072208041088aff0f1619fe342867f0cf21a940848097011e2cac5f0863b14c91a7634e848910721a7424483b518a60bcc4bd8bf9138e247c1088ccd0e1e281445781bf12b91a76629869d18f222fa34ec48508ce314c67b8b71123e08444678c51168a0a24126812515721a7422a89c28d3b271c2b2869c938f107420d86568dbb0dfc1c2852c8d3b2fa434e8097011e133c0d58b2b141a2de41b7863b05a21b34532469d82121a84352869d0cf21b74116822f07561a0c4a989c699ef314c1798c2719ed054626589230cae2f94299815097cb132c491865717ca14cc4124cf9841e247a67bc7c519d723343e14ce1841e2652629c0dd18a61f82438c67910e21a5a66ec4cb167533664f1878a8e1f132c506861d0c3618ec31e8313115e11ac32b8501054a14cc216ca410b921b8c387842d0d3d04de2df813699a32e245b186529983195c32a85c3158a2d8a541ca8306dd32f62288455021131a62d3876897cb248c6658be50cad2efe2d38a4896bb) (q (ReplayFast.packedGroup 6 0xda41b581b3034622d414f8b70812f0fb402fc007142a017c1a381c30cd60cec04b84bd14a61f0a04bc05f128a0d2402fc8bf00be025c0038a150fea2c143c189430d8e1f9a19ac66b09a50b46294840308bd025e0038a150ec21de43358a830eb612f452988630ebd017e5ae8a1500be0b4419a86c7012e0d1c1f7844312861dfc2f68780812f001c0b6809707dd1b1e33580570d7b0e4461685950d63192c2518464866b015c0038627069224d4183836906d6335c5e08211041e18740d981a3012e194c14f8ca685a30d941048335126a2cf416883ef1286229a1f7c66b0f1a134c3e542d180ae0cd42b3866b000e0fbc04bc443090e19ac1b4836b056e067c4a08515096a130c32b85b7177e182a02fc057142a001c5ae84f310861d3c5b387bb0d7a017c44c81c319ae2b8463e87010722025a0e1c33b101d025e1b4836b142202f41008211041e19d435886c70386025c168405f942a001c3cd87bb064e210c02b89c709e6189c02f8077126603d408a888b08a22bb45b68a6715b9017e02b854f0a62001c50a87010762017c583888a8d7b001c3dd874f138e0d241b4836b15260c3418381b303462b84107861d0d7a22625b3cafd101d2d7602b8627000e285427987170eda1de43358a830eb612f4529875f068e2d5e1078ce306d60c1430e8aa295072a0c50a4b098026002c39e4b05800e1fd41a48bc10fce110c1a487e30e4e1fa4625830d0f46083c2bb8b910f812b7e1c88a10928719ac4a143ef84122eec296852b072216541f7878c95272f043804a83800e1de41a48bc10ed6110c3b687670e2e312c186875d041e15dc5c8875e942b015c3138a068a5b08245dd852c8b7b0c4c18a8231045e249a02bca151106001c44f864d06ca00a42de8056942b220c003889f142a19341b2802900ae19ac221830d0412083c3de87db0aee243253ec4cb16ad299e2e28652942b00a432683650772220c003889f0b7a2f0442e4a1381b6049a4f1c20f12691c06429800710b51b7623f86cb91d2128235eca5d17d622d235ac51f0a691ace3198a148d4b00a41dc4687843e2d0a327c63f13c600822f6c577172100e601c83868bd703d423e45bd8cd60d1c1a487db0f3a134e2d783ee80bf0e940148a930d79016602c805e870b16b460c4253808a010c29c4109816e0952003c007193606bc08442218ffa18fc56c418386fe0e142af852c8213001c53c8ab9000e189c0dc89c7140e13cc5b686b4800f00a4003409180e60f42003c0070b7a18fc19d85ec800f281c27984d3138e001c0488097057e2a645b485c303861ff432985f50d6629f43274007940e04240c184f309a60884179878b04a63134628821f138e2fa4343833b0ffa203435282cd000e062408286550cae202430c85b70bd6151c5c785288d4b281c084818309e6134c179878b04a61a1c19d880d189a314410f89c717d20dbc0c08a6716d617dc2db8c330a92151c1d183c110011a1e4e38be906d20dac16681811425094e2df8a6916fa195c23484c31012120c5ae4183940e13cc0c184d30e4e1fa43ef863f161104263b1863f140e13cc2698c30800f027434f869b0d7e1c043528253197a08d400381eb03de042455b8c6c8c9f18f4582422189a6193c1108adf102108862b68be9044106060c08aa30c3a0c52327c4d303061fdc3938c58830f0d2445f4185830e061402a831489a7271c1a48183117e1f8c39389a8884316ec5b343fd872e167459842538b7e108452e418384a6313461a8a0709e60d9462988a706761cac2de8183059a0afc1fe880d0c9e202460e8c7e87fb1ff440186dc83070dbc629833b0ffa200c3958a0706ca229c1298c4d186a13cc343880d0c9e202463f84d309a2060c04885c3038617dc2fa86530d660ff4365418383062a0a327c243064e04544d0892f19e5060e0c1864f14ce17da541c243064e194c2db8a8298a730d41b482bf119a271c50384f30e560cfa541c97d18651a1e4e385bf14ba17dc2fa8a830cae18ec31e83fd017e060c343433f867e3312626cc4d186a281c2798c53067623d43958c598ada0882629c36914420afc3d7871f0f4a0cfc6724c4d90222b7c3de4c35919a02c2129ca0709e6094c3b1863f18631db438b8b099532195419d833f86d60da405e8b0884a71d8c19f8252983b134c37941ff841a07fa30ac4510c2926a61a489a8932715944c949c18aea2702589c4070812192a0ffc34703fd185630a8b1296bb18bc5ae4bf9938e33425f8c5bb18612f960148cd8885b107421646ef97e21bba1bdc32306f5299e20b8a66826f18bc09b41358c6a04d25f0c00b19052a7e0058ca48c6318c4665493d802a24f2209c41318b1270624289c0944718d45114a5b808a296a4d7c635135d27260ef8a9e8f1700a43c549238052248a4a9c2ab18391b765b68a5c8443082436e82c906de271c50384f30412158c4e489530612187431082f91546082c1104b7b80e209aa129c36906d60b3415f81a316f500fe01f80430e3e0b242b6825296f71c5c3b6876710810476024811d01592dde0d98370955b2f7c3ed46b58caa2ab435a41af835e2dda5b8ccc30ca5108632b8b7b0c3a18f418a846909a906e60dc84208bdb194c2f6836896db18ec31e897a8d6b194c32a85c30de508865b581c30442230c35a497b8c3625ea5b5c03f19a9) (ReplayFast.packedGroup 6 0x2a6458b8777025a0edc53080b913592c5e08a80e901d62c5a5afc86b107e1d2c5408b5f13192fc60148097113221fc5df88a5119e2f7453f883f0e9610d427a8b89137e194a5f5c0671501229645281bb024a21fc014809711322f7427b846509f22efc2798a0714fe2e44144886b107e1d2c406824f153226b453085f708022fc2452c87f0052025c44c8bdd09ee119452384f9177e13cc5038a7f10d620fc3a5877717d61e6407580e9101a1bfc54c81e9038202f453085f70b0210044524beb90fe2f7427b84610c4611944df8bbf14fe2e440da8a51005213cc5038289012e2264435883f0e96194c2e18b89135a10045304bdd805233944064bbf80522a744064bbb80ce1b925c8cb9110192eb65c4865697232a343eb49ef890a27ba5b8c3430609025e04b8b6f8f722a144064097901a2e4442c8577164e20945b78b7105da0d0c1a087990fae294c2d784a3097212fc304887f18e2164404b829297232dbc5b8880d06821f5c52984a3131221fa5b8cb71117e1fca5b8cb27104a19b4593882516e22dec3cc4b8f8aca28b25bdcc1310192dc63a68b8a96df2c9c336882496d7111c05185770c1a2f745494b67868620320a7cb9d029d2d76012887e96af083c3eb414187a605041e74b4d83ba19c41be4b19970e0df258bc92f0dfd2c3e10487b8960f20344668824960b0c9c11d8b7b19212be6193810d136632422c7c2d5015a02042c7867a95ef179c4544af188da11ac07d8b1884ab06ec02d850301820952570c5710b9e1822089c113028925be03b857504e10cb62af89b70422080417f8397148e0cb2208c02908ee25bc27280dc826304f4098847c832f127c0cb4033806610441d04aaf81d203ac4dd86e894b700a417a863f0c490af615e82cb0d352836087847c84d309a41e74a05843e248a10bc21703e630ca21cc4390f89250e2af89428a771704114853a940718fc32949e7855a164a21cc5ab0871270e0fd820f120e09d249ec6a5105524ce223860c8d6b2d3449945b98b721ad21bbc2b106ee09aa03ec00d127601f4651493389ba31da475c9db13e1231e1f483f50b69134622888b509a21b9445b869902060ea423748b588a22bb4235810316311c36236846b020a296a2f8c23b1279172e1c88565131913a602488ea881306243c541c383c232b406e41b9883a1c342e541b381460b845c141ad8b66279a0b6c243162d04ae07a878a81ef220c012c1c3004a28140b640678422280a012c16d06ca229c0b68025037a32dc49f8663097a2d540d98c090c96165419d8367033e06b44de84dd1266144a012c16d00ce049407b812b067600920c9c4e917590096566816d127e0a240e1872b0ffa200c0d6880b024e0dbc0dc812d057e0092095cacd11ea24fc33184bd16aa302419d89bd09ba0dbc250835906b60adc0ae89e5170602040ed80ef194503de0b6833b02da06cc49f8067061e202c407866114a6049c25189b708c22cac506812c80cf05b41b28067037a03dc0958cb680cf05b41b2806701ee04ac19d836f057e06e445a87de8257198c25e84090c9503de0b6833b0fbe20244ce89b080cf05b419d816d127e06cc3fe88030fbe202c407899d138619845298b47094602ea012c06701ee06245bc85010be2116c515802502170804085406794fe04ac34a869703261a2454b898b0046019a45ac12b116a1e2c0968923123e311407e80f903d6008c4634a4993761e820f7c1ef03d614aa50ac085185e2e0a4e1c2f30052270c103891e93872abc58748df809a11fc3a248c595e229242d387d885ff0edc22d41a789ca11ea035c06b042a00ea0b6c1c305fe212c43b875715f21efc0b681a7114105b60e182ff15ee225c5e0885f088615dc5c8816d0fb922961cc88b685ff2bdc17f89c315c20bfc1ad8359118a233457c880f114a279422280b10f4a0b843c2807503b6237a17fca15119a179c05882fe95c326741834acb917e1fba14ec29d06d12b2617d89b09507109c2f949c39506224a462c3070c46270c4624a15919a2852549c44712c52a0e41d88670e8e069a533c8bf0fe1285657b880a914b22943e1497b8c82190c4bd440989c210240c78c77056a0d724cec2f305ea1f7a45dc99d111910262708ac9117631dc28985fd08111b7627286dc8813102422647b1831e0d720d3c369057e0dac0d387b0942301d41e9499d986e1fda4a6c5550a6d25163308a529287083c51649418832106c2f64935886a140a499c4270bf11a362c882af0bbd09ee229846083270274362869b0df61a0c346812d14fe064c26c827b16f2001403341938d361bec53f812d157213642808b7911ca0094231861b0c3e064a45ac8670e0306f456546f389562532269c86509a51b1e2c6859105290cfe4b5833e8bdb18ac5b744d3906e1d0c47643ed817204b20e1c1c300ae189c503800707da0bfe466880f0f0a0cd4186820f0f8509e617f827908750fbe4e38ab90c4e2db4379865487db070c4ce433f80ea03620e1c0570c4e281c0038365114e06ce49f84bd0676203c3358a52812f07ec4db405f841a0c32029c36500be323402f80970f26285425e84f303661f440e1888100a6294a0e1c05f012e285439f886109e60da415f833e8367015c02f80970e7e218450a84f30c4e2d5a04bc05f012e0d240b688610e7e20cc4d480570c4e))) (q (q (ReplayFast.packedGroup 6 0x1d1432380a7014a027c47f874901fe265a09cc0fd0352049a098c0150016004c3a086470c5a011c024871d027205140a580f114fe04c4251832b06521c4413380dc8657191c00a8aae8263002c0098047009204e40a2814b002a1c7402689a502621d1209cc0150026002c38e8741009a011c024819f027213fc28184c3084e11e43a289fb07160f441c88738827304e42748647002a004c005871d0e8218b418784a3095a129437e81d50e22037419582678c8e0054009800b0e3a027c0268047117e247c1a381fb0db625143a8867b0e72244c13389a70742113c1e8467b8e661cec01e8391185a2bfc0338a908273067c32380150026002c025804701e204e448f81d503f61c44557826b056e0dba323c6470cf60bd4394804b00920c841918a510e4119ee394804b00920c8400a800b00261c4432387290e3a009438c832715fa1c82323c0a7014a027c4f245e38e3a14b601280528213006c14340978b56025a05cc0e3032d025e2ca807d0d6a0064008801b07ee24ec1a9835703ca0b94389891d06fa0064008801b14ea30dc3748329133d01f605c852d00fa22440848b27104a078c014874d0cde178c3dc80970a2e144432584c30b2a082444d887f0ace1ab442c84450a56186449d86551139025e03e8891097a025a296c10900fa2244243848310b2222444d887f0a5a191c3dc867b19921ab632585950412264a33dc07d11222c9c33788248c8f2c9c412807d112219bc2f1c109164e2094194807d1122078c1be82df0fae0d04406452d9722042403e8891113621fc2438859164e209400f87b913e60e4429643ed9846192a1dcc12500a5042643f83b900fa22443bb8025104a19bc44d810907da178c60887d7041e247c3f983230c961ee42ca8c2a8bc701f44488777004a2094337889b021200a4435883f0e962264454864b0b2a28ac22d82090422080410783970a461ee43eb832316aa1fcc63882f3117e124435a889d07fa0af44df8b1487fb1174312863b16da22dc0b38a4a87db0ee403e88910eee0094412866f11360fb432585950b562d5c51543ed8cde309445443b980fa2244435883f0e96128c25d84b518e215fc15ec9b708ca09ec52382110dc5042644d887f02121ee410482bd065b159c4db82d91455042643f8109057b1ddc012882500fa19bc44841a58a46117431241098eee0094412889b0172069444c88a902120b7c3eb82198b3e250a084c777004a209403e88910e9a04241be8309033e236c0fd812d0562013c13541a580fa22441768b4d012d042617a880c8173234c40640a980ee2b8c4f7407d87fa02e403e84bf012f2d9c3cc407d96ce323c0d28777113602e4014879903aa12e4638880d06821f5c2d580a900fa0ca416f885106fa1bfc33280e9113a18fc53586551112130c50a810f197d01f63cc80b910fe025c44c80a90b5620342518a470afe06943bb81d510d620fc3a6874b0f7215b403e859304ee042444e835312760d5c3f980810cf62abc5da849c82130bd4014863f153a2a6432a8339098e054c52086ab0d5a140c60b869b057a042203ec1a50eee075404b874d0bc60ad41a983570b1e1fcc10c8aaf00f902a62d581a50eee075405c80970e9a005c14080a90b26328c2f18081127502a643f84a301d626dc37f81fb01510c0e0fd891e834b069432380b8834b0ff444d8af701720fb4251887f136e07ec0d284bf082a1e641a587d705360b7c58741a58172128c43f89b706060fb404b889910d620fc3a588a9065a15fc1dc8c710f3229bc0d2889c95ef192405c4943841e28aa1fec0b90946272c43f43ed96ba20921dcc0b9097e12e4638857f10fe128c04b889910d620fc3a5889b136e0c0c19640b98172226a079c071192102e643f8097113222a405c84ab07f902e604b88a9113203cc4a18201042229fc435883f0e9602e422d8aff167102e65bd8799005213cc32683b904121ee404b88a901722264435883f0e960e44293852310b2203452d83ed08a21ddc50a888887db00a431f8a99153a0c045038a6103760fb250ac1d5065201dc242814c9287025c44c8a7f131a0e5c5af48a5868e0a362cf894281e7227407985950c96199458340f3812e22644548a7f01e61ddc44e8b7b0f3202e422d8397160e0754332817b0c962d7c10782090fae1ee414689fe81e7227404b88a916f61e6401288250cca03cc32588a50b2a2b9c3dc40f3913a009441286650c961654515820f0fae30242d98c7101e632aa503c68317d623b20d2c4ad0052025c44c83fd14fe26fc41f874b140e06940da8916940f00a404b8899107e1d2c28184ff086a133c48bcb890ca512be2178b8519ba132c257850117f606945d6472d922e009c18640b9812e226444d8af70171108603b832904e902e65b7887f01721e6425684610c462cb440640b98172227443f8b910e5a22942108776914b22243a68025104a19944068b8b05ea26c43f9472d817222745c8842110fe1ddc012882505be227440682f5061207ec332864b181228542d980ef18e213943964421964e209416f866513fd02e643f8029012e226453f8b91051213cc435883f0c9a0ee45df8bdd0996222445288cf17e2140c256879916be082410080b90fe6203431f8a99107a108432940b98f7200a42798a0714fe025c44c886b107e1d2c191880d05ea) (ReplayFast.packedGroup 6 0x1dc1bd416d864e05b42ed8077075d1f56121832313b61d323dbc32913a51e5e1d68a0c8f1f013432f4775877a164a3a3c3b30cda0bb42d383bd0c111c0e3f9814a8b87170c33dc9d51245163e41e8021046a03e4560446985ea2dc20d1c5190052068c4208bc906d10ff62f38ad307dd068e0d1836a82af055c67343ef809a0ecc17fc65f0c1232540ce82a90e960d720abc1570cf61eda0abc87d08d20bfc0ab87f10eee1e5c609880a877f090c0098321009e29c215ec199023d055e17687471076219c48f81fb041e1f5460885af09460a4c15e8465137e09dc28d83910a4e055c42b42ff912a0efc234887d11260fbc3f883fd06ae1cec1aa88bf101602bc3eb82f300521d1c41d886706820d0c3ea87970abe0bfc48f8b47072207ec2de88570b1e0ec403a86ac87fb1fc444a889714ce1d1c41d886707fa26fc0148b1505790ff648f82f300521d1c41d88670946192c2af820f168e080417f87d5072e148c2d585b307fa124463943ef91260efc43e812506ca1c0c1a9889707de0c1a381c2f510150efe23487750cf61edc381880b05d61e3c1b2873b077d1c0e4ff87970e06224453343bf877e224a448c80b0f1e224c1b28353077f225c53483be910f07ec185478f8f1e1fc4374c83f0dd1208e038874c8f1f0bb44ff8797117e1c0e1a1880a8dd30c94178c37d05e21d3235dc20911ed1ade104887488d311a433dca85101511a63c78823157e23ec43e87b708d219ec3f883ef11a6202a1f7c8230eea00a41f7812702521adc05b8aa3101600a43a3886718262a640e243ef912a00a43a3880b18262a64552874d015e0fba33dc7b708d21dd4014887d0f1e208c55f88fb05e622fc48f867b009e04a409680fd01fe1adc52e86530caa0c4c2e18abb03d61aea35bc83b10ce186c55e8b6c8cf71edc234802905e61e3c5e5887d112a247c0fd82f30f6e208c55f88fb0e8e20ec43386b704de19ec1d88857076e30b233dc87d0eea0bcc3a3883b10ce0edc2df854b05e600a441d88670bea17cc060867a8d6f0b7c38144698f1e208c47d8abf077e29a440544338052280a1dfc895077e087c12189230fe10efe2af802910460ca443e86b70fe20c0c37488570722202c0148a99151a339401087d508120b7c135804f077e0f0c234843310891ade194887d0e8e20ec3a6880d015e01c4190826b01ea045440581fb110e2a645408ab70d6e252a444c32704861ba243fca9f10d70444056485981fe0082428cc39123d212617589ec8017002c58c40a9801602a241fc00b15c5163e005858e8387002c0e145c78016171a412c00b11d500e60058038867f002c19f458b8016162a406c00b170d1fce0058cac8bb7002c2ed437b80160dea3ebc00b12311ee60058b108f33002c4bb477780162e2a376c00b0dd9150e00585428edf002c4b54755801629ea16ac00b05a90e1e005838687e3002c1f84751801624a21f9c00b07e50f9e00583e68e9b002c49240d38016034a3a5c00b13e10b5e00582d68e8b002c4b24741801625e239dc00b127502b600580ac8e730a9c1244733869629da398c04112b51ca63f0878318361fd2392c4cf154613fa390c0250e391c664cc8115090632ca389c577088e2842005c00b0ea914c62988b6a8d1b14c4346407d95c201f237fcbc700f9085e10b807c8dd325bc03e46e398ae01f20b6c16d00f91ace359807c8dc32f3c03e46db92e201f235acc0100f91ab64c3807c8cfb32a403e464797aa01f22f2c5311901177e5d2807c8bbb2ea403e45db993201f22ebcc5f00f917562988b928b9f270403e437b86f601f22bdcc3300f915e6485807c8aeb19f403e45478a8e01f22b9cbd700f915c65d0807c8adf259c03e45498ade01f20e4c1c900f915165d8807c8a871b8403e454193ba01f229fc96900f914f64e7807c89d31dbc03e4247848e01f2120c24100f9127629e807c847b08f403e4245848a01f21d6c3ad00f911e62eb807c8817177403e43f78bb601f21dec5cf00f9090e121807c876715cc03e43b18aea01f219ac5310af5099e2b8807c849714c42ef41bd8a62092a098c54900f9042e2a1807c814f150403e40a58a8a01f204fc53f00f9025e29888a8809b175403e404b8a620eca01ec5310bc9007e2988578802b14c41d84013916601f2005c647002a002c00987ff007a1cc400f86fd008f0d0c45f403d802a002c0098cb0803f007c01e804b0cde011a025c8bf0c8d011e0ee80150016004c3ff8647061e029c052809f009a012c1a0849d0db6021c25e864b066a30241fb8175093e144c2888363008e025c1e58544803f005400580130ffe191c01e80ef119a22fc39883410db6007c0854049871a0ef2023c40b089900f601e8647061e029c052835c807b191c18180490c8e00f4023810b93761c82023c04b008e240a024c64719f21c9201ec64705e6099c00a8b090262002c0098741037a123c1da8647025a247c011812701f21ccc01e804909862ebc4dd810a8093012446f41bd802a2c2423c800b00261d040de87310376191c31681310096011c48f81fb091e248c27487210d5a09c41b9826e8d5b191c399873b0aea01f433dcb470b7913a632387330e76081c42444798c8e0cae316831484cf04c4233848a826304c462e87448263029c052809f11fe269400a81311612002c009874118ba)) (q (ReplayFast.packedGroup 6 0x13ec0478695013a1c3443986890d7e0ffc1e1805900c6001411a408f899618b452f863d17d2119c66f86570c7622b4082805506260a9430d846b0a6610b427d8501043e16dc1d1810b0a96040c0478baf036a0f0c1ff86810dca1bd4259839312ba230a059c0b3016a140205fc0bf09f5023e04784cb08ce337c52f86571226186c31e863b08d610b41d484fb0db21a640b58709080617e42e449138996290a47fc63f0c4e297c3ca8655098e194c2db8a9d0e361e2452e8243153216ec5fc8845085a151c5b0878c91cb19bc47246778ce2239205bc127016e04a21e6c6770d1104fe06e813e84073014325413f840604fc3258c051109080e09f85950b5e1f7410788851326228a09fc3cd0f7e080c09f43cd840620ac42f83cd0aee23fa101c3cd0b4e080c3ee820f10ea2212101c85f079a169c173881305ea080c3df85770c12164450c83088407217c1e685a700fa179c1018a090efa1ba43fc49038886240a485c82b004a2212481c1d7090e145a1e6c0dd1206294c48583cd0f7d242e481864b149a228a1e6c7dd10260d041e6882b0eee22fc3fc43cd879a204a481c4b918150f3654682390fba07ec52983cd191523fe2d38813151a08e43ee81fb05c60a4c2c886088bd3150405641b9874a14641c88a2313d226bc29a899b126e0eec0c482a512aa17a40dc4117821a03a44d9811701591aae07580e90de110ee31f82fb1476230c19c843b0d5612641a1815291ef0cec45f48ed8ab60e9429a41a38676153c0d141db83b602b2475c4b509761da2298c2ef0a61101e288840702ad0d7e265835e91cb1d340f2800a91c70ebc04f48df85c6258a46dc29b0526031c156c18f05590b5e16b860a83a307440f280ac919316b463448b788860f5a45ac4490e9912de0ee84b70a250ab615680ac813315dc04c48b380ea09ba454c4b509761072424c67103ca07444244203914622144508025156a080c3ee85af0d6d080e2b38203061221d431085951191227614085ab052507162d58b44816f02dc0e2409381262eea0d1c0930345226e0498a06829f024c0a744d18126134244cc0931521225e0498a728963024c2584891812625ea43ec093116d16f604985bc90f3024c4d440598126016243bc09316d907fe04981fe90e7024c5b1436181260d820e0c093038118560498614876f024c1db486f812626b2432c09314c921860498b6490af024c471484f81262c3240dc09316011ebe0498a60838b024c0e24719812623b237cc093152d000e049800287c7024c1f14677812619da340c0930d0105ae049816a8dd7024c375469f81261a7a34dc0930d351a5e0498696813b024c04e469581261a52372c0930dc91a0e04986828d4b024c49345e3812623922ebc3510e31134e21f8516813719bc04d441d948a006400d80110bc5106e22283d088331d7c01287c4882f024c37c86f70d3205ac1d385b887bf11140f2815687bb112439d43d98a22035428740938d4a024a164c4e1163d026e25d864a8133110c30740938126224442740938836206c430802500a6106c40d887308321ebc43083df0126026c04c83d907ba25042698877075a107420b85d7059221ba31cc4e1143910161eb83d5080a004220dc3650836107431c8657158d18e631c8896909302b43a2883b88f21832327c48703c6145a31cc87308321ebc430841d082e15b42f985950d6d18de31c88b48b7b18dc2de462f8c66193a1afc62f06bd1c3631c870c830b18cc0c248038652215a3f4c63510f114ee2ac853a867f028419f47978aee21f23b6c32910751c0624287968a2b077c42444f38c663392054c3250151002e191800a8387028c0e140dd8cda0372244c4f30911123e279848e891713cc24544c189e61302225c4f30895113e279844e89db13cc27644eb89e613aa277c4f309dd055e28a81568a27144c0ab45118a22055a287c50f02ad145e28b815683c307840ab41e583ca055a0e5c1cb02ad073e0e7815683a307440ab44db89b6055a25bc4b702ad12d625a815683c7078c0ab45098a12055a241c48302ad12062408156890f121c0ab450b8a16055a286c50d02ad11262248156888b11140ab44438886055a283c50702ad138e271815689bf137c0ab44dd89ba055a270c4e102ad10fe21f8156897712ec0ab46678cce055a0ebc1d702ad076e0ed8156897b12f40ab45058a0a055a338c67102ad19ae33581568cc7198c0ab41dd83ba055a337c66f02ad177e1de897281bb198433580dc85930b2460344198bbe055c3528891109e0ec420c87e910ca206c380876d00ee200c19d8369056e248c505823890cb200c43985df02ae1a94448884f00520d94432889790de150c4e3887690cb106c20e84170abe280c27d85f3158e0b6220cc6a51122213c439841b083215e443245df938e177a432c8650bda218244ac3ad0149177e4308873083610642ef85ed10c9177e448884f10ee1a942ef4893848625f2448c8730832105c2b283bb07222182352c8730a3200a42a786a490fb0bb43db46a58832107429a40dd81ba24f2011ccd700522d2c0d88307025a0c3445f861d05ee008c54d8a5f0e61037606e80250d4a221206ec02901ba014c3be486785c20b4c05648579046004a420c00d01d6021465145ef8aee17ba14ac981052920ee0ef8ad09017077c39d47f18762) (ReplayFast.packedGroup 6 0x97e2f38361003e01dc00e882107ca0c9c2648c91014217c42a6825f0e1601fc035454d98de334a264c5e706c2007c03b873507ca121c1e8844519210d861f2864d003a2084193836119220284038846f099217c45f6870b00aa2232264c7d3003a2ccc410446f875e14fa1b0c3e5192211bc4458077003a20841938361048609cc170888d051a1f4a1b0c0af00ee0ed441b8743009614642a683d507a61794243842701ae21b443d8275043e07ec29b85390b820e9c36c86df0df21a7c1b084c90a0111be1f2832719222094389804b04850ffe193887e87cb0074410888f0a5a21ea1e5c01507960f941f8c4830c710f2e5d982f510110d7e31483a510d211ba02ac0551922333a0e1c32712fa08fc08b4055826e18a4038810d064e01540e1814301d222145e1879e80ab01c402a825f821a0c9c57c81430c2225b202ac0e9119a015210bc2d319d9051e58282ef192104de00e88d0815301b459040978a5a214a00ec823064e025c4be81f3015204dc00e825f01ea04341e58217028e00d43858c9706a61bc20a3c01d069e051a10bc097064e0d443eb827307e215dc09b821303e602a41e5801d04be03d42a5821703f60d4c3ac835f192e222a1f8c137042e07cc1a980a90796007412f80f503f60fc4163885487e3303464b885e879719bc0f1800a803b025c19383cb17b200721e5c83f012e0d443eb8137001e084c1e5879706a6122445a86710e9a27b41ff89ff01190f2e09b8213012e0c9c1a887d704e6085c00f848706a61a543ac8a6b12c2203a00ec83f012e0c9c1a887d704e6085c09b801d0e9a0fc41e584890a2b112400f401d8e16085c1a986f10ffe29ac53486770039025e18f809687e300c44174097847e1fcc11d821f03e604dc10b832710e6052c01a874d06a6002c04b80e90d5600e41c483f307e20f9c28a85d715de19dc3898488812f0d4c04b45158c521ec204bc137043e07ec2d8821703e618a43368097146e14522d8c79f08d2204a054c0a90b621c0c38e810d10e603a43c9813703f611a44034703815204dc193803510e604443eb8ce88b630c9c40689388a2b04dc0fd880f08d21e6a1afc6290b7e1c2212fc3270b6102a612f80a910f60d7c403835314d622121afc327042e04dc12f85770a2a078c37a810d0e3a084c1af4515842a0d7e4408bdf0fa1097e09b825904be085c42987030a2a00d4018801f10e60d4c08a888510f60d7c0f1874d116a27b228ac13704b2085c193871d042625f400f887b06a622141af81e30ce21d343bb84490eda1452381c217064e26841a9887b110a201c1af863f0cee297444045b1869e1c0a0f9c919026e085c2d8885d123a327c0f982130f2e1f6c492cbdf113d247648c81d5042e16c442e80a9111a01dc193887305b21d341a9831f13b6228c4b0889e923304dc0fd879d122711a44084873864e0d3c3f981428b6304dc0fd83270b6204541a78823125e20443f98143193e11a43ce45b1842e16c407a888d0bca21ae5d188828b630c9c1a787f3104616c40a54803843e26ba2d8c88d10060d4c45182170cee16c444f4803876a12223f8c8f310b91ec62aa8a368edb02341ffc41507fd186630c85368deb01dc243814a826f04dc41f800a828f1fcc193876d10d6051a09bc1370cdd1a56445888f14d2202209bc3790cda085c09b83270e9a01c400f8274826f0c9c09b82ed0bdd04de1bc80a900ee085c1b28327024a0934210826b0e9a0d4c18f854b043e08ec4e486f50d2a04dc4b08a6b02c6016234ac8850d561a5237ac88b1686223a34acb990f3d04de265813711022e643cd437b893613aa10bc3270486203410b882304d5085e411837b0a9607ec121832712fa0d4c37a8213042e16dc3f88695005221cc384c653129218fc5dc46f584860c9c4be8353064204343a681df01460dec2a581fb101a200c3f886f50062085441784270e1216dc3d885f3005221cc2cf86530c7e1f0a456c85d110626543ed487390be22144ca87dc8f63216c445898b11011c26121857a8deb0fcc2f0857a8d2b20344018695113d12be37a8183095e255c3cf44af8e121cfc3c98853095e21ea384cc970f2a263c42a46f591461e7442e8883111a132c2568b3a8d2b1a54121880f0dea0d4c450863f0ca616dc2bd46f584862ef234ac3270c5218ac121897d1115073e0f081cf015918f6466880e8b931114056453387b21444278c65f0e960ad43d844d189c21d2c161c1e1088a055a15cc2c305721a0a259c23d112911b6241847a88d7063c0564459890213a2216ca630159100e2898511088612321ffc3e9087e144c1d4c19d09e1088e1118c370eb50e4e62a86ea85b3121c50d422384461dfc092800505b21e6c06e839303c60ca4176837c85b31e4c00284510f0a13cc60a843284471e24002862d04461e4c43b865284470bcc115824d05e61c6c3c480050c5a1eac2b383a90f2611445a3866f07fe088c16c852f1551088e111831285b318b416c84d087ff18ec2c242d98722264c16c89fa875304941c9c0530f0d06d622c810308d902fe04781c109fd02d634c86e4805f05d40178176811f02fc27f40598f4a1d8c3fd880f0f0a0bb433689fe80ab02c43c2400594fa132c233862d17d2337c4568a5f0cae015408281030c3618f431d85b7062611ac10f82a5074614cc085842d0a96))))) (q (q (q (ReplayFast.packedGroup 6 0xec416f805504d607ec2bd85e10b22163416f829711ca0204257405581460b7c13280c50af61b1c2f0403985be0c8c1218bef04e626843a68075075e029201ac7bd048600ac3bd889f076600d417180f710520c8c3ea8bef134211ba01ac7db0f7a00ac44f83b304861dec441802510520c8c176881104da0d0417a888680571ef401a889f0056090c1d98038805701543de81f3105200d444f80571146004c2338327009601ac42e80770aee00e411f802b01423242015c5770ede162c056802b122901ae3de801310061ef4193801308ce179419080f510d500e60f9882900ae228c19388d7192100de2bb80368057111c015403580aa01ac01a8017001a086a01ac7bd00aa1f6c408806b03f60c9c0368715007200d40868bdf01e20b6445640f1848600a40f9882900ae228c648807100260c9c34e885d0762220c43680f107a504360f98829067a0b140cf836c80db1f6c5ef823b00260c9c03683b1014a00a4078888281a73384441406d83f622b2035c7bd00aa01ac3ed820f115901ae556888880ab1ef40f9882900ae228c648805506b2171c3ce81e111062e64009405580da07cc41480571146004c193806b021a32440388ca10f3a220c5cc805480db07cc414805711460c9c079813680d70c9c38a806d042a085c09080d30f3a327c04283ff029a01ac1e48bec82431c5403681f31052015c45183271922254410f824310ba004c1d284670bca0c9c0f9882900ae228c6488bed0a9601b402a8489029603d409040d383e620a402b88a31922004c10a8889064e01b40698b99110504de00b823b12a2324208dc4dd096a144a08bc6e3009a099c1d7813081e30e8c5ca89e8810702b403981e10836052c1d18bf280ab01540cf81d70c220daa02ac05507721d2c66740558052004c19380a10be2020c24380f1022e153c09b83a500aa087c29c81210c42187c28f80f50fd2050c183834915ba31ac3c94055826e0c9c05085f105c20494517826b03f6014c02a82c70e39045e19380a10be20b8412185db17b228bc1358c7d0daa1c740fd8a5681e30c9c078824317b22542078c48710ba0c9c05085f10026034c38a880317b1020e1938083021a02842f880f1048628bc65840f1864e020c08680f5029a02842f8801308ce012c06983870e2a03c463586fd08360d241af813681e30c9c0a68083021a0b8400980f10102045c06c8445026d034e17080d2822f30344d781fb13bd034e5f6807f01b2111428a40c795862aac0b584d6806f01dc24388b680270c9c00980c7090a00dc00a8892806f004c063848501a600dc08a847f0986067408b81c3028e015c42e888311461e7432d865d09ca046a0a3c013018e045c19389a10486045423f84c3090a00dc0a38cc500a9045e0098115028e0c9c497811711a61ffa08bc013022a034c01b8147064e052454f8117036e0c1c17a87848293004c193823f12f9045e01b81170025046e25681b7134613f444f84270ede3272063c0c70026067c01b8117828e0daa063c013022a0c9c0a5807700e225f411f8243018e02b2069c013022a0c9c241897d047e090c041891b015a1bd4063c19d002a2872041c07103c2052a01bc01d0026034c2418083064e045449780c70e22207c01b881901d630fa069c01d00260c9c08a892f018e1c4401b8be1048600544cc4037864e01b44f78083006e173c24280350052045428c806d064e2f84069818f043e08fc13a80ad0a96035465a83d0818f004c00e8029064e268410f8243018e121450683a3023620a2063c01d0026020c40f80e90f0e0c9c4d08243103200544cc898f0905020e1938115125e00740418711134233d411f8243090a005408b4083803a0454193806d029212140a1814712fa246c06980c70ff60bd418581fb041e00ec3e28083073d045e1938115022e039c5ff8195093e057a0a3c147003a1fec0a38327022a24bc00e8341114e1f140e18cf10e21051e19d8327022a24bc49f8611038633c43ff4013803a208463d83e5003a20841938013047603cc404814719121bba0a3c147002608ec26487d317be222a0a3c013047613243e983e5064e2fdc00e882102da222c446855f0a99004e0a383e5003a2084193801304b22f64079803904e2152c377888b0a9a0c9c1f2825917b203cc0a380390dde09c400f8147064e0f9412c8bd9070e00dc079803904e209ac1e480d3029909660a3824300260e2c107892b1119068e144821a8027051c1f2801d10420c9c3e9801317b2324440482e10346322404141a3801a0e82041c3eb081e020c14a40138fa6051c1f2832700720e1c0098a2f0e95004e3e983e501e6004c0a38037064e085c12181a30f2a171c1ff814d17da0f2400f41a38fa60f9407980131116090c404801d104220dc3a1888d03460b345bb81a280270c9c171888d002617bc2eb414787ca0c9c1b0888d04be222c1d985770b621f4c0a383cb04b208545ec870a87970f940a383e50c9a0074410832700aa0f2c079870b0f2a085c637808500d60ffa2ebc3e5028e0b8c326801d10420c9c02a83cb01e61c2c3ca82171705051e10981468b630d8412f888b0aee0ecc4468855041e0b1c43d425f911a097c3e9859f1892007412f87d310420d842a582430a9b15ec2db8a5884bf097c12184c987ca0c9c5ec80f319222fdc51785f10e15) (q (ReplayFast.packedGroup 6 0x140219bc1ab037e1a5a196c4a508bd0cae22f845508a621f217fc545009a18243a282fe85fb151402683b307de1f5c3044035806a1fda0edc1cb03b50a865db806284f3324c22542718efa00143b94265951a201a10cc55f043103062df83a70d32099449885f5018210ac43042658b3216845a08b590dc908362cf8a2a81b718fc1a082f30052008419b82790caa2a7418280db09320834460425f80561fda036c63f0d6500e63e887db00721f2c67587c500da1f6433686bc80db01b43e082f300721f2c3ed87c70e4609661db8c2c834f29fc43e406b840201aa01cc0390fa61f4466487db00da1f0401c87d3034e001467587c50cde19343258259118e097c61b875e84bf121c0f183a90a2109663ed80390fa601b43e081a7000a33ac3e2866f08860964327875e84b301b461b87c0834f00e43e987d11992069c67587c50fba199403687c105e600e43e989b10ebe121c1aa832c834f33ac3e287dd0cca1f4401c87d300da1f0417982fd17321e044d8875f034e192c12c8193118e1d1413842598b2a33ac3e28665118a09642db85f5056e097a12cc65f06ae13aa0d3c7d1007233243e940e1898a18da01cc35f01c200e43c040bb836212b417989b701fa26ec5a38201120a29fc52380bb0a06206c4618525086a170c34140e181c21f4403687c10fb612143af848106be33ac3e287c70e46058c12c8665034d09660b180e10fa212143af848106be33ac03687c10fb61f1c391825905fa069a12cc06d0f820bcc3ed835f19d61f1431687c70e460c2410882010de629fc12c8a47137e019c367834d164623041b087dd05e61cec4918315067202bc15086a484b31f6c03687c10c5a0bcc184820104220d7c3e387230946192c2ca845b0a461174312825902ff21f43758a4b0d5e0ccc509817f02a9096632087c2845715fc5a38309040209ec52381b78de621f20d3c3610fb90386070878100720d7a070c32b04ca06dc67587c50972192c46380e10ebe240c03687c105e60964274822b0f4103861f481630fb61f441af8ceb00da1f043e38723024a03840d3847b0fba0d8426d40e180da23a415e800d01c205e2132c06d0f821f6c179862d117a09943af81b719d61f141b6833d097a1f7432588c509d229a43e1436d80da1f043ed8ceb0f8a1f44179816306be1f1c39183610fba0c2410884e90b7a02bc39d436185e618b418a8b4706121bcc53f80f90402019c43e86cf0c760d3432a82330ca5099667587c503aa0cac132832904b21bd2195c0f50fb601b43e082f3065506de67587c5036e19943ee41b799d61f140db87c314d21f0c31f836100da1acc3e043618fb601b43e0854b06c20ec42df862d14ba18745be8315147e195a1b0c06d0f821e84504806d0f820eb42f5878a848309043db42fd99d61f1417e87da86bf01b445f87c0867b120427083df0e7503f60d480fc865b0744288851709c61722185c5e7120e15dc30442fd8a9e157c2a187d88593199c16442d98aaa23ba168c5870b090b1634b8a7f02d50a665cb870c852b291c33c8299123d062e5958314830b06fc49a40fd81fa0614267818a84eb19bc325412b8256050a138c06d0f8227fc524425f84ca0ca403687c10fb60bcc3e8862d13fe19bc06e87d90f160c4c48f825f043e07ec3e5826b0ad610bc0278471078509960368a490f81097e03687c101ea292412cc1d500da1f043ed832900ee052c24287d3000a1f743328b510e7508ce41e82a5004203e417d8b470c5a2c8c4dd891f03d610ec2e2858e843723a423d41478bea051c2f941a5834a116a078c2fd165101b6078806d06461e843ed821b0cda1f642b68ae701e201b419187a10fb6086c33687d90ada1f443378a7f0f8e1c8c58e8899106a0eda10dc7d101e201b419187a10fb607ce104832c8387165443a41b78cda1f620b6c07313dd020e228848701462364041406d80da03c43e183530fba1d343e381e503be07643af87810686008a036c0f106a20d4c3ee87c30c7e1f6c31387c70e4605b40db837d00160adc3a287a10fb215b432a8a99153a131c3d7859500da192a0dbc0f106a61f0c3a680af0cda1f7431f87db0c4e1f443e387230fb219543298a9d098e1bcc5c4416d81e219bc07883530fba1f0c31f87db0c4e1d341be80d70caa130c0368512829315f44714147818221ba09bc66906aa074428940f181e21f1457e87c28243087c51a8242821b14d429c82a5046503c63d087c50f8624fc3e8852d08321f74009845101e211c423140f18832004c17a8451168e00a43e3872300ee03c418281fb0402222466b85190d0a189432186410dd60e5c16840f18fb6157c2a787d919220bbc37040d3876212ca036c7d1094601b43c084b9097e12f45198a470afe1f1c39189b7012729fc379809280db1f4425189cb00730d0c3e1402b80da00ac01c87bd06a62044069889f14d2228a069c81105ea0c8c06e87770f3a2bac1a187db06161d542d781fb11b501ae2bf887c805700ac3bd806b0f7a00e416f87db05da2492062c4df0a2501b6015806b0ef500e6015877b007201ae07b882880731ef402a803910b9015612183b106460d443a687d713b100e63de80350072034c3ed40398e9a0b7c1918243145e0c8401c89a10e2a254410980cd018a0a6c32289f680730c8c1218353064203d405185e70072) (ReplayFast.packedGroup 6 0x92a024c0490f36304c40740498ada203c0248779113e058445088430e9e06cc3fa843309e6234c1a0823283670bd41848365151a241c01c877703f619143dc416182c201243bc81b31102009441383c90c9a2aca0d9c63d104e0d5437641618ada0dd4407856d00921de444f83230fea210c3a78a8d02c22284219823309e505862b686650ada203c024888106461fd4179873b06ae06cc0b0808100720d043e741b390861d3c25184bd097e12e41158aee82c3192c0bb817b01c603bc0b081b3118d05fe25182948277186c31d84631586009c0bf40db84c6029a024c049065215b2024c89f009218f4413801d0fea0bcc06d83e511420014445830903f6248c10f83df04d604ec317880e87bf18f4483827d951a203a06dc89f0c7a209c00e81d5110219bc25e83e513fe192c1ef89070b2a1bd4107899310b5012631e882703aa012433784bd13fe05d40ca87d6809318f441383e51142058c024801d0fea210c3a780db101d012644f863d104e00743fa862d07ca2284002888b142a216c44082f303aa04940b188430e9e04ac3c58923044e013c407863f08662a7427982a512120ce40f68589085209f436186c50d3201241f1456d8c7a209a1f2c66507c909b6135826d00ee007a2acc2a512450a4614880388a8b1f8400987a688d318ec58a43c7841211a21e2cc470a010b3e0e088ce818314642df863316fe22c41cf83a701821b7c34c86cd113217cc2fa8435059d09c629d8167078a1de43b0864d04e21e2c07a84f3098618fc52e8be50aea123a1e2c53b0ec218fc0b3864d04e22f9427984c302ce123c29d87610c7e193413886330042194c07a85b7078e15d423f8b2f078a23c43ae42e78b6619b41738991182114ee3bd851582ce1c5c3b380290a9a1d943b885150ef21d8c2a2855f0a761df454c8a9d0e9a089c05786f90d2d14ee2a687650a7615143b186650eee11a43ad45458a9a1d9429d87630a2a1de43b8854514d21dc41d4854582ce157c12181fb0646083c01c82df04da09ac1d8804f144d14ee50b892c8a2b153428a8a170eba159c574876513d61dc229cc1c3147114562a687650cda1dc40b387770eb612b41a9874d0a2a14e2298c4cb0c7e2a2228ac66d0a621f52254c21d16920da415f868282cf059c331866f0efa0cf6029876482cf1d9c3b885450ec20bcc19e877d0a7614543b9816708a200a41848877164a23f20b3c77108a20bcc5a380290e2e1d9c4d288bf061223f456184a902ce080429186250c7621f42aac10301bd14ee25e857a8a2b14543b58481067a1df42aa87650ada1d6c0ee8511098613cc3b1451d89b6144228ac77107221ac429d87790ef6157c1c8859508b50cf62aa876505e61dec29d87790abe1dc4014851d0cbe0ad40e8831501ea15643b9833d08fe1dac1d1801507220eec1fb84270a2a144a2acc5550eca14743b18a8d0072197c15a81d10e76119c2ac84b502360f642c2c445091914761798771168e1dec29d87790e2e1d9c26184dd09c21dcc28e8559007114762af859f041e2f7c670852b0a3a18da2acc5590af71d6c2b6c8bf06861d8a2acc4bd1812192c2d9899e8aab23dc3b145458a8a1d942a6c8cd0ec515164728a170a9a15143ad454d83ba12f4000453b8cd614843be80530eca14ec60880390c96165410787710ef6153422189930ed51536335853b0c961dec290877d00a61d946088039041e165451c866b0a7614843be80530eca15341d986770a822124289819d06c51536335853b0c961dec290877d00a61d946088039041e16543ae8567145a0d043b1453b897a1d6c29d8a170a8b11a43b1453b8a2a169c3b884a30a421df402987650cd60bb404c853993121daa290c66b0a4214e428a89750a0e2c7a29cc66b0a4a16542d685af0b4e00e44cf84dd0f1e14643bd854f189d1496335864a8a4319ac2908c250cd61484292865f0bf6192a292c66b0a421374339899e8a43128c3b88515059226943b94515896a12ec4cf44fd8cce13843c744e984ce15ba26bc679066d08b61168922853f17e414f85f2899f18a433f441988861062264c5bf0cae15642df842f086a10ac26584cf10ae147c5278b410a75131e17385af11b512ce221864e895f12d425d884c8913121c28844718036004400c838888df03fc4f4445f8ee6009443d443b89961d220dec939037910c625d84bd0f21109631486188833073c0ab440f8a4208945e243ff8eaa00e21d2c635074a2cdc51143ef85ce00e21f2c32910160f221efc37d141e066415480ac850b0a1414182ab014d088e111879c879714641c883970c290f261be83570fad088e1e4878304461e7c1e5875b05f618b43c4871b151a2d1c01c82df0f260c240fd82590f1a1cec18980af043e16f41d888b2879719941948a8d00720b7c405837c84470f243c182230f2a0bec3168a69086616dc189821f0a8e1e343c987890e3609621e4c35311ca1e7c2af874d015e23fa1dccc1301610ea61a98813075204fc609879e87530ea42338353114200a440982f510961d5c472830f049a00ac2aa8519168e0c24100888514fe096437986150c4a213c32086c10dca109408643a986a600743be888f10260bd418383090052212c3ab8519168e080444284510c4a213c199868501f6037a1afc35f0a050e7e2638b5886db2ff4218835f8926))) (q (q (ReplayFast.packedGroup 6 0x1662968545024a11442968a5b00b1060606e827c82af00a4204818116f104fe0eb800882730b7c1be412b8a2e303c0ab405591460ee402a82f302561df409f88a10abe00a444283090eae212c1db845b0a46096442f8211040204e4409889113621e2c312888f01ea0f2c22c4139827e22842af805502561df409f88a1053a212c3ab8885025304e41798309168e09641db820104c60bf435285e302510bf60dd8bb702590b8625a851c825704ac14e87be8257015417e812b105623ec1704337890a0622095c055025621c217ec8f71025062e10082f30052019c34286790d061b7c35c818b115e248c43283a70b7208d20dfc2f3168e157c57f898d04021a1422d85970b3a219419540638abe0e442e589b915fe080403386790d16018c0df836d11322562095c2fd0012093409f86390abe221419b885f072233844dc804f02550cde17e800900aa0bcc03b8c27025707541948055124604ac10f80510d550bf6442805505e6093409f8639168e157c4258757095a2e644828957123e1184447838b04020f2c2e742e180aa204c54682df13fe011c004428b8a4e098a02ac29d0f7e1fe417e828b05c20152145c28b12161df2145c29d0f7e1fe400e828a85fb0a743fc802b10be0a744258757102604fc17a863904b22212170c29d0f7e0ea43fc4277890e01dc13b42bb8172144a14eca8510250a260ee800884d70f1c058400980121e4a131c5590cf5096e2e1886f0bf1088e2bb8932843b17bc12d85b28417189c54c4189876201dc06987010ea10386070887c820f037417182fc81e70afc5b98b68806f0e2c2e740098f0a00dc3c4871b00520bd40838787114e0094296875b0f3e2bf45468b470472335c3bf81fb0402002435f80f30f060c4c14e823481e7090c1938c9101e60b8413541078f0a0bd401b879d0f121c6c1b28a8d150a1dfc11182df0f3619b42cc82e307ca1d1c30882fd0eb60c1c3c8879f096a0efc1b08782818f190440b40378416229c01b4073898a2b5a01bc8bf006d01961318098806f1e2438d8cd70e5a019433c803680cb0bdc5d3403784161e1c012875b0f061c6c3c4879d19ae00dc3968073076a01943bf80130d420dac0d5810715da13dc4e54065804a15745ce80c70cea19e4344806503120cdc1b5418985762eaa039c20b0f0e00dc3968cd70f061e2438d878d00e603743cd821d085e06240638c671356135a0c4c78d085e1e742ad820b0f0e00943ad86290f121dfc0098cdb0aae2e0422b85b9071a0f3403140738f1a1e0c1058787004a1d6c0398b3d00261dfa063c1fd05ee0c12039c79d0f1a156c10587870a5a031c3cf40378f3a082c3c3852d0f3e1e0c012875b0cc600dc3bf855d00e61e3400a83f10f2a031e1d28621060d01ce10587870a5a1e7c331835b004a1d6c24384d10f2a012c22880c706b202b4039844508361b9c28b40c786b2073a01bc79d04161e1c2968783004a1d6c31483270026119c02580c7090e01dc01b879b051a06240e7827797a2020c0564189971a085a063c20b0f0e00943ad8783002611443ce879f0cc618a43c4878d19b6153c3f483a513d2062428f80c68417082c3cd878507c61dfc13b83230cda0bd418481fb041e0a241ff42778f0a082c3cd8277151a166213bc20b0f361e1413b8a8d05c509de25183e304161e6c3bf82ed0cda09dc23283910f1a2a4c39d42778f3a082c3cd83e307ca1d6c3c184a3148e1e143148b2305f61dfc17685190f121c6c3cf863f107a189411784530c7e0bec5a38309151a23040fd833904ee0a4a1f2c77f05da1e14336801d06522a34171859907ca0df450782ad0bd60a5c10a89cc87c72a143c2439f8b4a0f8c382420b8a321e742a786290f121c6c34a86650cde1e7c2df839f0f0a088c31f877f06021324207820b1186226449846958d2a1dfc11187848d3b0c9441f83fe8d2b09343d581c314e919fe2a786290b7e2d0c2648229180e24c4165859d10c119c615a81ce877f0bb419183be8cd3145c28984db0919199e0c484d8827f04fc3cf8c131025150600a85408cb708bc11287a28caf1dac0128852837b06f4139464581fe0c4231ec7170e4e1cbc00e871e8c7301243dd40bd8052153c28c836906d62f2405e89d0898f006c26342818502164a31ac2fb031518be3f087ed004a1d8230dc399079518661d183ad0c622082263c01900221c8439e42e78a320e9201cc2e700710a262638038815302a401c428585120a1210bc217007118464c88038838b071401c42d785ae00e22f8c8df007117be44e80388bd7236c01c45dd90ce00e22edc8410071175e35680388b93177401c45b58be200e20bcc28902f116ce5128038835b06b401c45b1928a00e22d7ca53007116ae144893e8b5330ec01c45a18b5200e216ac2d50071166660880388b0f280401c457b93ae00e2028c051007110a6144883087bf243401c4081810200e203fc07f007109fe13f803885d30ba401c42d385a600e2046c28901190a061408038851f0a3c01c43c98b5600e21a0c2890b690216042803885bf0b7c01c408b8512022a141c289050507d60fa8038852f0a5c01c4087810e00e2172c5b300710a4e149803885370a6c01c42e38b5e00e210ac2150071084e109803885c30b8401c426385c600e2119c2e5007108ae28c88ec8367120c2884161856a) (ReplayFast.packedGroup 6 0x5dc017808a80b301640488055011a1f8404d809799f20b8a046c52d1009016602c809b16660b8a02cc05905c6026a02cc097103e024402a866b00ca12d4095818101320fa42f38059091a026c22185951286152c0c6854f0ace1e9c121813709be127c28480ad067e22cc01881a3011a005c0778178826f024402a866b00ca12d40c0881f0bce016404b809b0b2a250c04c812b091a110c0c6840303b60742095c66b00ca12d42d7809100aa06043358065096a026c2ca81370886143c09581d183420022095c06509be024402a866b012e060404c8137088604ac0ed8943031b152c2a7883a826f039442981158aca250a072c52d185a206204dc66b00ca12d4325409780ca136c04b8167022a11b204bc065096a024402a81810cd6026c2d780e50902025c41c85ab0c9620642ca8c2c81cb019425a84db0cd61444287847703b6110c00a8479048e192c30080a68137049403284b509b61284335809b0a220634072409b812219ac03284b5001216bc1a58097890201540c080970b2a026c2968bc11031039628883d903cd025e02a820f171e025c40c40cf81ca128204cc66b00ca12d42d7809100aa19ac03284b5026e04940c080990c9616542ff86050c0619a428b85130902137c067876f0a5a06be6218942826f059c0488055030219ac03284b50bce014c40f80590b5d02660488055030219ac03284b50bce192c17181370132059a09bc66b00ca12d404880550c96180c2ff82e30b2a067c15b8181026e136c250879905b60a9c08b88cb014d04de067834706e1033e09288211286153c2b380a70f4e087c12186450c5d02660298059103d019604c866b03a2169c32584bd001206bc0e885a70cd60264067864b097a0194453813683a3024402a80990cd610744548672835f09144f1881e826f024402a88390a5a1fec3d382f511a9033e0488055013219ac09b841d0b5a026c04c809100aa04dc20e85ad019d04de04880550cd6169c04d80cf8a5a20641c8866b0d61026e40f8053035e316c32540998cd6033c2a5809b130604dc17680990c1e217421f884d0aa21d1a09bc09b1306033c3de85530ad221740f081d08137033c2a78137019e159c2b287ad03c22a3c2d6809a826f08ac3a382a90b5a006c008801907120b8c33e8136855308ac3a382ed019e152c33580990c1e10fc2b28b5a8457153c0674205840a0b1a0f0c66b03c1033e11580ce853b26740b24291933a1b5c182428b8b4e1dd44a9857284a326943f74245841e21d2115c22b07720022115c66b097a30920f0c44304ce177a04cc2ed0131074604d884c819f033c335864b11d6128c5cd81d1019e026a0e8ca8f019e19ac176809916b6192c251898911d5033e17180cf01ee04de67c838481ef16b4008801b00320e2417185950cfa2a3c1028a2a819f0b8c2ca820f12bd0246067809101ee1654171813709ba260c0f08942826f074404883dd026d07862d685650a9e150c5ad41d18c9203da08dc34b139503de335864b03c219ac04880f703a2046c06783b9086107861ee80908373128c1b688ea81ef0b7450f40918cd6078414e8091097610fc26982c905160aa43a084e10b6e01340e7860f0a4203dc41c80250455045e3d380250f6503de2a582450a32179432680f70e5e207c0dc882081ef117c47680f681230a7429280cf053a0b0414884e109c619ac283809107fa0bfc0268117151e152c30582d7043e0adc1284091819e0b040f08a45098e006400d8011070e0e2414884e30a0e19ac14e82a901222d6c3b484e106c231d2154c5d90552182a148c2c90cd61e3c06782c1109a1da4008801b00320e2452284c703c2197c23b85d9052210641738b5a8593078433585328583078433582c0853b0a740f0866b0582260a14ec2e3041e2b3c14e42c189ba12d4299429d85c616b4067866b0bce1e3c27e84dd15e6006c0088019071214f408b86ff0a960b020f0c5e703c2137414e82e316662bca160ca8f043e0b04128429d8cd60784282864a8457207c43a8209041e17c43d341e1819e19ac3c781e1087e1124221850b0e960a7424185830bca197c2db85d9015a0654250884d045631d214ec66b053a16dc32f429d8cd60784285878f0886005421f80cf053a20a452288190baa146447686dd10410a76335878f03c2110c00a850b087e033c26386dd03c219ac285850d0805078633580cf0592028c0f0829d0a26076c5e641e1859219ac3c780cf107200940b38487090607842c18513023612ec1488361909a0b9e2ad82e6859320e40678361004a059c24182c909460db64d28290859319ac16443618cd6033c14e82c989e2144a14ec4b509762912067c66b0ba2033c32f42458cae2062067c5a70ba2164c271866b0ba2169c14e860b0ede0aa416b82c9019e045c4a982450505033e1b085050cd617442d3829d0c16138c15480ad019e1dbc4ba82d70592012c19a83d116ea003c14143618cd6309214ec4e30b4e11244f380ac852312d425d8c74851719ac2d684bb0c16134c154874083170e641c8828b031509f61c085ed106d075e1d8856e8387177410a8290800f1f843f680070fe9060602b882882a70bec26a86f70d5205ac0a98589067101660d0820f145201540c0820f0386247c02c4189890a01dc2bb8549075a062420884048387083c2b381c30a55)) (q (ReplayFast.packedGroup 6 0xbc33682c3109a2cf454783b305da172c0fd820f05c60f7c14d80cb08950b0e017866d0b5a263c160c2470c950afe33682028573099c49942a98c7e0ce45508654825f00bc4134111822204bc2da42a7810205da11dc4c301ea15d203ac3d5079e01d4227419b88fa066c11d427d848e09f2152cb9709ea0a7a151c213042a1c42043c087053505860b0805484fb0264522427981d603a438841cb843602b20b9c51107b2072c056416382c61302044c1630111057e0b1815e81db058c076400982e600220bbc177001105d60ba80088397072c004424b897a00220e3c1c700110206040800882e305c40044085810a0022075c0eb001107660ec800883a7074c00441d583aa0022074c0e90011021e0438008848f12fc004416f82de00220adc15b001105660ac8008848b19341b1423b8c9a13b211cc64d09dd00f6326803c846319342f040558cbe0152115c3f700a9088e1ab8054843b0d5402a421b86b20152103c35b00a907fe272805483fb102c02a41e786a601520f0c5d100a90136026805483bb197402a41d18cc201520e6c66500a906fe3098af0836b187c30a40b794f202da0d9c25310ad06ae3138650834f0fac30841a3842608720c9c02908dd0636314894c831715ac4dc418588a60cb20bfc04910a105e61bc837682bb0bbc111403987d600e20aac4870585053e1778a928267169c3ba410780920c6205ec0491871026e2b3809a81430a8c51e409d804a201202fc4dd00a9014e0298805004a1532029c34900120cec1a3805f03a6020405080a3024a0d94408809d086e15ec0bb80eb01d2065c6438027005e014c02a86630a22197c09e81330496191c1ae405f824a017c19d834900120d1c408809d004e10dc331815d137a064c26e842c813b0f244028027097a14b432580638cc6015202fc05300a900fe23383b500ee1fc448084210fae073456d4027807e083c01340438082010c1888726804f00fc0138805031a017c1b2815500c613fc52381ab013a1c9c3ef833b029e1e8c03381790d9215b405e8106813b00a427f82f3152a06ac012846112461e2c65e81eb052a1a82031c05f004e00fc0aa8805031a00a401283650946129425585b10ada05e43ef82f304020824108855f152a018c0df85270a4611744ac8263031606d4491878b02021a7c04e87190dbe1afc16883a70a6a08d20bcc02906760bd466b8a9500ce12a20aacab9100900fe0138239129d009e402805f004e3084402802916660634012853b15720d942d8856d0abe2b1401f8a8101e729fc184898d14621b92013c80500be2ccc012818d0a7600a41b28155004e16c4079856d067606cc01f8cd70e5a12a446182090f51009e02f8155100a2f4c0048b33004a063429d802906ca128c27d842702f205fc2b68ac5007e291c57280270f4a23d425481b30e5a230a013c57f148e2b940fe8207004e0caa0bfc0dd0b0e0ba43a540278afe009c1fc81a682f312e425f8209151d05565998805004a14ec014801308ce184c576827d199203d44668365100a06345e980090b6215b4012853b064e05e412681fb0422018c4008077042e171c54f814301d21ffa079c2090f49017e46684c3100a2f4c0048365031a03cc2b680dd163e1cac3fe84370b5e0d1c02f88dd06d60da441a81ab057103ce402802501e614ec014803f114a055201fc041008a068c01f4155919a03cc0aa8805136a2014466818d01e6009429d815502fe10ac27c855f148e061455c8b4703ba2da40e841dd900a0094079853b099a004c1b58acd11e90746014889b07c207420bfc55f148e06145e980091572140c0cf81ab02fe301c2fc85810b3a176c1b482c5054a17042b188f5064e05e41218bda83a31a5c38c867908a6125c3e4417f857e0d9c341872d083d05564028029004a14ec55c84a5095613dc27a855f159a1e940098451099a0dbc15f82cd172e226c2cb82f905a217ca079c805119a00a41b281d102fe15b43ef82f3152a2ae4402818d0c9a0bcc2048bd30abe06fc5a380f302aa25640edc527123d055617986830d2e1a6c46186a9052a1bec22a84a509b205542aa40f38ab203ca0bfc80503a223343ef89230086063426180dd0f1e1024118891f03b60634326838308a6114422a84d903fe1bdc0bf85b083b7063445f8461068e128c2d841d185ee1c3c46689230fbd06ce1008238834727a4009407f8142177403f82150535063629680548303268c429417b805e15b20bcc327042608ec5828bf70bb900ee10a803a82bb0b946014141884e27f209bc4e100a904ae13c8606823f17f42fd814081ff05ec00440ef888e29b2062c9530b25026e2b4885c813312e400440658436128202cc4db036500be03284b500b216640178091951a2042045c87b01fe1fb2017c0990122019433584b500b216641f481dd0c96165404584430a26127c0178a0f0cee083c6158a8d0f49022e3358065096a01640ee809b011616641f480910cd21124017849f02b605743a6840306c6047c197854108fd022e032866b096a01642cc81e30966022c24183af01320994325809b0b2a0ca409e8175093e12dc30085fd013e232c4cd87ac81330264004409b80b2019425a866b0c960df43a286050189026603284b500b206842cc408b8cd6019425a805903c616641f485170a22112424f81d1005f) (ReplayFast.packedGroup 6 0x8242b38ade81ef04fc031824b0c96165421c883900be08242888993090e2062053cad5014d03be02988be81ab0d943a680af059e2fe2043c2e5010d003e0078287038503460ea81ff14aa00443c582d5010203d41be80ff027a11ea02cc4b503c60162067c49f054e0042036c57d075e01b404f805f0b6e2a0c28940cd87de1684149829b04fe05c40b78081010a02b44fc83f2818b092c325400983aa03fc0a18009013225fa05bc0b71546049a050c0a10551029e026860d0892004204dc3ff03b21d32044c1e5169d01f6175801080f3023403e80791042099c01785a701ba177c213890f16a501f62a4808d00f30ef41f58819005e169c06e812b07661e9c59e883880630a5c1498031011101be223860a807331f4083856110b900d61d384ce806708ac0628130805b09043f9401b8c420e5200bc13700a90046111821d01590036336800b009a088c3a2821d015a0ae40f38055001a126c0ff8599075e027c09883b3043e004449182908023248c214400d8cda002c02682230e8a0874056800d03ce0044238801b013e04c41d98248802300bc005866d009a088c02a84eb03ce1d1410e80ad001a179c1b287470b4e3094145860b02c611cc23a80d101aa1ca41be832f028a03ac07483f319f20a02006c5ad0882182a005c011001600341d683a304ce00bc2f38365002e1ca407b80050229004600882e30b2a00b4005800d075a0e8c0178323035e18c454688088023004433683b903d500b6005800d075a0044133802f0cda00b407781eb00661d1400b82f112360c7c5fb40338c120df423c818f006900b6324800b0022099c336802d014e00cc1be82b9031e0ac401ac74d048900ce52a8744805b1924005800d075a0044017866d08f212742ff837d0fe6063c11c80ad019e0764190800b001a0eb401780178032005c0028c130fbd005e3f780471011003600883e9001619b413380a5013e16dc23c8039001a005c1948249001e0e8408f803503d5005e0058267013e11e400687f30b6e0044336802f06fa1d142ff8199033a07ac2ba806f0c7e201c5cc8808801b00e40058267013e11e405280110cda005c176800d04ba095c488858a801b00bc005826700220fa404f80790bfa00b424580a50072005c176802908f216dc24883b50bce0f4c5f38033001a0af423f84c309ce02b405780d9033e0884328850107f618ec44b40798016099c0528011013e00e400b866d005e07ac325811b0946109c00c807d0a05005e23c83e90cda099c0178249065e005c00783a1013603bc325807909360f5424582bd0ae9026e2ff85fd06fa20741e940398016099c04f8479014a00441f4866d005e1ba401c864b0bfa00b4245831f013611fc0c880ad0772076204dc31d05e100b61e7802d07ad00e633686e90a76002c133809f08f2004401784a30132192424d81b101de026c245801900720504281409b823a15d203ec1b100c309c43b1403580de18fc030401998262042008c00b04ce19b40668011001a00d436d8019087a16b463080ef0c96046c23c840d07a601e43748249014900d6066800b04ce19b401a849d18c211c42d3813300fa0a141f74035819a0044005826703920064336800b087a099c2d686070c1e0fbc07782c1013600d2066c00b0cda099c01780cd075a05a40e4801b087a16b416080ef0c1e181c1f785b70e9a059430e82f3166a1fba0b4c26703ee12740998c61003503360058267013e002c133866d0b6e0ef400d843d0b5a0b0430783ef00de026e30e816480df00a432940358b6e002c133802f075a05a2008c00b04ce00d4037809b0392033400841698e9a2cd43f7811580da202207bc8830c622232066c00b087a099c33685ad0c1e0fbc07782c10e9a0a7204dc2670cda026c21e8011077a169c099860905560a0c1f7409b84ce00bc33685df002216b41ce811b0c1e181c39c849d0dd2122c1e7406f801619b4133802f0a920eb4008843d0b5a0b041ce860707a6046c3078479009e01bc1f78895049200e4399802a807314540d8812c806b002c13383f307120e1c38a83e7006a13a444a8479007209243898337015a0af45fa403984ce19b433e8a8f0ace03dc077874c806b002c133802f0cda31d400287eb0dd219f424583cf07aa111c03c400b8072002c04d8035019a165408a82e2819b002c01c809b07d219b40f580cd06960fb40b440cd8b32128c1f7802f0cda263c3d9811b084e112c28180d503620df41948770806b19b401785e7110600d404b898f03d5026e0058039013619b406681eb056a263c01742b583d6304c40341eb8132192a066c2e30b2a250a005c66d10a6002c3d6809b0d75002e336803910a607ac17683b3005e179c42e83e90016063c16284ad019a028c15a844b11e103361b280ad019a270c4db42c583b217a20f5c02f105a1cdc19183290fce1dac05d8099123e083c2cc400b90a620b439b849100160df43f38329000a0bcc183876b091e215405d8be51246247c0f5813a85870ca40ea837c807319b401c87470b4e0b0c42986b70f590b0e01c874705862bec3d942c38cda00e42d3820282370ecc4c240398cda00e45ad88530b5a243c160811b0cda16b42cc83ef082a0b1201cc66d05861da446482c1007205a64198883005e19b41a5816900461fb43748514858b0a6c0fd88748587)))) (q (q (ReplayFast.packedGroup 6 0x1b0436c80df021a03ec1d34003849a1cbc40a882900761f843798a7f0052157c3fd82f506122d1c1db825904020bf440c8579104211444d281bf018e13d4266829f000500ee2af8128802f003c02f824d0eca005c3f0854508a22e644c5881900ee00dc01d87fa80cf0e64108892a807701a4414824d023e157c28c82f50c4a190c06388150e5e00ec0334069864e09e4088892e80cf2d1c66b83050402019c43e8899095601ca01dc2f5168e20a4126811f0a3218940638327102a1cbc198833300f601a40f4820103e224ac10f838b17b21c44042803a80f70c9c06f830901ea07ec0a1821703a6071c05640698c8606da01bc32704862f641518888802f20a42af88150e5e00dc03484ad08c2119400b891e80d320a42af824d0eca047c01b851911621cbc40a82f3168e029c0348279117e247c53f86f303d206d43fd80c70c4a118c340887d02d60ccc29386fb01be040416c81030cce290c34b4069806e1d94126872f102a20a408f82f3168e029c40c80770ff614641798b47102a1cbc03d806908a2031c3128643062a040c0db40699052157c40c8765102a1cbc410848500d2067c45e814480f70bcc117831280d3233c28c88b1036a031c3128643082e21f418a810114820f1201bc24d0e5e2054414876505e62d1c053881900d212b45cc8465006e2082034c24d0e5e2054414876505e62d1c0538819076201dc034827903d2034c35a85d7104216dc15b8637134a13d46034073872e2cc2034c7650ff6093439788151052157c08f82f3168e029c40c83b100ee01a40cf807b060609bc15b85dd02fa01cc4108451018e02c42ac822d0bee13e431b40b18abe070421a8c070bf216dc2e6859d02161c1c1d1845702d501ee1268765023e2e7a034c24d0e5e2054414876505e62d1c053881900d20c0c05840698eca093439788151052047c1798b47014e206403b82b70bba05f40e38069062901ce242811280d320a43b2811f119e1cbc40a82f3168e029c40c80f5028a1214410845100e6040c06380e10dd608b434986910d3e290403d8069018502c6126811f076201dc1798bcb04dd029e2af83910b962bfc0c2818b0402019c33a88990d120a8204fc0850e2901fe0c4882080bf01fc02f87a70113009c007407f80be1ef2038c2e5022d018e4db8a81095603ca02fc00f13c2009c30b405384fa192a00bc2010c35004e2628898801f004c007801715aa0224008401780262b5400881e5001e0df406b80c9002e079c00981210465005e12580ff057605da007c01300c62b54007832902ce0c8c017837506e6014c325805f026e005c289858d0229017e45d802f0092167c053894280a7004c0318ad5001e00bc02484a3049602c41a2805f002e0a34029405f851a02e2007c01300c60ca456a805f026e088c008821d06ea01c432585130792032c00783b9054e2a1c07f40718772092a02fcad50652059c191822300220dd4091809f016203b402f807106522b540088375013e03b41918223024612d40af81b9079201fc07381a307e502e644689a51105017e008822315aa017c0ee815f0172192c17283c9038a2b2463a40b98c92039c03f81b905020fca04fc24b017201c61ec85850a25018e03181e70025018e197801315aa0dd40318071013e0164241801701ee101c12580b1068a0a4408382fb04562384547409f80c6027c2148290813f004c0088ad500e205541d7802f0afa018c1ba8107013e08ac095802f04960314289811596260d02038c06300e2004c56a8011026e077408a824b024302c41a2812b0521045601780830292041c3d187ed040a1f9a083c02f17be05fa031c01300e22b541ba821d0022018c058810702aa011c04e87ed0fce0d0c08a4107826e017c09587ed038a243c12840ef8abe041a031c24b00c501c6009807104d61ef2038cad5002200bc125832f113e220c0388ce101062172053c55f014e012205cc081054e02e407f40e3986e1fb2053c54b0a9e029a04ec1e70f45020e222864e80e30a2456a82230022087416a837d00c7020407f82a701d204f40cb8172804b0c9404d4013813a00bc0248025002622940904053895e2f7c1154025813a0484126802b0fee218c009c09d024220e401281670262018c0298c35002618ac193813f0496081c0e5808300e2020415385b501fe038c0758bc10da9018e04e802f0092048441c802502ce018c24180f70496014c45f87270fc621e2031c09d024220e40178049004a059c021814101de1f8c0ad848710f2018c09f824b0c96144402f81c482b7262c3f3414180a62b2a098c1310282061c3fb4141805e018c125864b07920b94426805f0942056c02a816103fa0d72099c1cf00260c9c13b4131849a00aa090c1211052027401782190091048604e88390772018c4148029005e01242af824b0c96165421c83c9185a28ac02f84a102c220640fd8055032a0ec40fe85b70bba02b4459812106b9020e1938083039504ae02380b0823f20a4315862d0a89047602685c8813b02745f1411787922a3a04ec1171972027208dc2070159045e41c806303e620a207bc063026e005c3388510813b03dc04e81170eb9027604e856700c6092c57a409d81ee20a404e816681ef00bc07b86590ada229447c828c81ef03dc5f14033875a00ca07bc65901ee014c510817a822b) (q (ReplayFast.packedGroup 6 0xae42e8003011a20a402a802b010e23cc2658a890c7e2042043c003011a20a4065805505be00ac2f3808703f61a1c13640878006023441480cb122620a400e805500060754007885d00ee05340a58199002e084c0bc82448057032c31c87bd10ba00ac1f78577001a01dc02440858d2e1a0c33c86a3046a0c5a040c3b111290156048821900a901f6159823080af16dc5028546807f0eb43bd84670006015c41488f3007e01dc3e6407583621a3a037c4f304760082033c02f0c7101560d08054806b03c433c887d0db2171401a405580060244046805500ce04bc017866f01bd019e2b3820f0b36019c3a7884311021bcc079406b81ba07ca033c06b00ce0032035c003011a209c06e81f304c9019e2b380030c4e166c107851914ea24ac12985a306fe03cc13240558c7200bc02a86390006024467c800b000602343d380790fc203741d9827d0c96165441c853f0c32039202ac0910c72083c02a8265041e0196336853880ab037429c8838809b0754192866d05e1012e001851b0fca1952019c3b10841004e09380f90d4a230c17e843506be2262001c3b900060192008c2f5106a22e2007c2df0585000e03e8003001e093400980d3039a02c411980108027003c00181cd00fa1a745858003039a07ca007c00300fa003c0098033001a18e4077804b0f521c7c3d9804d0eb9012e0068639039a0b7c0f380b10052012c3b887ed00aa192404c82470ed208ac00889230102087c06d829a80ab073439f83650c96165417283c904c61da44038b23028e16dc02a8375019d012e0f3804b094602641238ae500ce1c9c3f58a47136e15fc049406783ce012c2518ae5048e0264006863900be003431c81cd0e2e267c1798b470456029c11180550ed6075c1bd404b839a003431c80290c96165417283c9167e012c3b087270fd630b417e8a2b0de61f9c3ef899d0422080403587ef08a206fc4d280c70549012e0e6864b0b2a2cfc00686390096017e021803a8097073432583c905ca1654006863906ca1c5c4cf8263185a1dac035877308a2012c26180cf0e1a067c0598435175e290c061404b84c601542db8147020a1e2a019c00f0026000c0e6807d00661ea438f87b30eba14e40fd804b0c72013601d809c8097073417183ef0b32087406682c103d6042414940338a9e0ea416f80330bce01343b887ed10660bcc5a3806f0986012c251808f0b79012e16f81cd00de130c3b880b107521464325859505ca0f2429487690716033c0ff81d90096122c045887b089e09a409a404d875200cc2f3854f0c52146412981cd05be02c402f87e300ce14e43798a7f03f60804043881b133614a43f381b507161184251890f07920714026816080bf00cc2f3854f039a0b7c058805f0946192403784c309f613fc213819f0022020406c8261053501be28c81cd00aa1a3400880810b51017e0e6854f0c52146412980330bce192c2ca82e50792266c2948b3f02c20e2c01d82df0162267c3b5804d819e07fc0ec804b0916113c134403385be073431c82e30b32087401981f501020042019c2df011202c2009c003039a01f40078125009a1a743d4871f0f661e8c01482f30026003431c80ef168e029c3d6805f082602641238033151d017e026871f0f5204940068639039a1a743d182f3168e029c325859500e2098c06887a50f6a00444d28451015e12ac06382988027000c02681cd00fa1a743d182f3001e1c7c3d4812506ca14642a78b4700be18e445880a700de128c00980550f4a130c31a80be8027291c28c87a30c7222c41798b470e3e1ea41b285b7031a133c32d87a5052a18d446186d9028e02fc00983a680df073402681d50c960f2403880cf02c1017e001804d039a01f417182c103d6017c547406580de0192019c03304560322037c0850005017e00881e1192a017c19a40658006073403e800f01ae179c03780e10056220c03a885d091e262c4468c050c9606b40ff806480eb00ac3bd87bd076201d42b788ba80eb1ef41d8802b0ef6220c12f822b190a192c17281ad00d6223424588fd071601d41d1819280d707fc365806a81c3000c037802b0ef6000c42387f7187a00440578b470b79035e0e683650c721ef448382e3016216646428089819a078460f407b80f61eca03ec07d0112000c00680ef039a083c06b820d01bf07cc44040d7841e0224001800d01de083431c40d383ce0cba065c3290f790326111837b00a902c61be81d900210226001807d039a083c29c826480fb000c03e80859376319203fc91f04bd01f667c825e80f700743f6406f809a1ef202fc22300221d14037404d839a01f41614049928e06f2001c04900f6000c02f820f009a209c077820c809b20e40e8820f0b96206467c87e10a7201340ae821b023501ee044804980be093412f882910c6000a013c07f1031000e001800f004e0122035c1ff0ae9012664d8002802f03ac07487148007017c007800300922ad4171811d077220a440a872f0c961fec41c84a304fa0bd4184806714fe1bcc523806a800720e4007805f0006005a039c55f072210bc0c2818b077601741d588450d32226414f4069895a2e645a58905136e291c595839904021cc2001c24d0e5e2054414803b0de629fc014855f0006146403387fb05ea234c1848259040206d423080c70c4a21940b5887d0666) (ReplayFast.packedGroup 6 0x943b087a314d211a40198c41009d009e490801f8086007c3ef80258422000400480030c4e29fc3798ab9011a22fc015803515fe148c078401f80020024001855f14fe1bcc55c808d00aa2a044c686e50dd60e6441a86d30735006600480010abe0824021818300c5005e00080090006157c0c18a7f1502023402a898d072e1bac62a830c801300045458008802b02bc5fc40018002015400f8003011a20a40f1802500aa000c0468001105200644088015049a007c0f1802f0cde092c06281ad079201645978027090e020c288849f09be05d40bb80ad002e0a3c0fc4027800615f40a483af004d009602387f6802b000402a801f0006023441481e3019600543de401f803e0004545825e803f01540008003011a20a4179830f02ce0064144802f0cde092c06281ad05ca295412280a3003e00944d8888c804b1204170401f889a19a200cc0190003007c01c83b9000220e402a866f004a2c2a00fc0390772007a01cc0010f660ee441c828900aa00f400087b30ee20ee4000883905120154001802f0cde092c472827511021fb417283c90ed2038c52a880710f60914534843309b6028c02b844d0a25000601c8001000602344f04039800219bc0f940118412159c02a8b1d06120c3453c8010803f092c12740018002000c046812f003e00fc01c8166807f0004001808d003e04bc01f87fa809301541db862308c60e642938011061900fe001808d0002157c1dc881510ee1cbc31382f515322ac45a38309076e02dc100845b154e2c9200fc003011a000409780030abe023400082f3168e1cbc40a83b708b601841cb827b00a1000603383b90512015400185e70abe0174337824b04ea165403880010f4a012401f801f14d213cc03684c30911017647283b90512015401e805d02cd01861dc80030c4e28ac179887703490176001855f0772189c046822100c218fc54c866f018a165452e84690caa01d459883970732017451584611562108c05b405d8c7e20f45f4858f03da017203ac3b9092612c41cb845a80c3157c00183b90c4e023402a87df0cde031445f859505ca0f241a6845b137a1b44234839709221a0202ec4f300ba126458d405d8c4e2164591802109e610cc07c815280a70d0c40340518006291c313802b136d01260f18047864a19bc1ff403f83c61e8c01ec3290029007e3378059003d00ce16f80328057080401580028073000c04687a71072189c02a87e10a8a0c9c4c5881900ee04cc169823f042e09cc0fd83b10612187452e403180aa000c28c85bf1162051a016cb03005711a443e402780fa029200fc0710c9500563378138801f18e4001800900aa007c41c87b30b3219b400584a3001e009c00a848f005621ec00288e70fda067c19183fe805727d40cd8476804f20e4336805505c6000c046830b0b6e10cc403400f87de0ca4171800e803f18e40018009011a015400f87a705c600ac01382bf0f5900ae0018639001619b402a859905c61d7403a8539048e02640fd80cd151d009e00187a700aa1664251866d0d3a1e8c00287b5090a26fc5f2401f8c72007c02a82e30059007e00f80550006023448380090c7200ac013803100ea1ca419180dd013500d602a80030c7618fc1c9402780aa241c31c800310320cf417180dd00ea0c2c01388748057000c01a8329003a1f9c015800a806b000c02a88190fc2151417180dd00ee15dc19384cb06161b8413985b70a9e087c21281aa803f002431c801f185a1654016c0dd0405007e0018055011a241c00f8c45005a003418780030086015419e807905c6037405d8052805b0bcc0018b47061e010c00286270a3200b401880bb060e0c243798a7f040204ec01a403180c2000a016c30f0006010c02a8819067a0b8c06e80bb0a720c2c013c64b04fa07ec2c88292803f000c002808d003e0034013401f85e6000c5a3830f0086001402a808d120e189c28c801f005a18fc023883d08662b641808021153a08bc050402d86520c3c02a8907100200ae03b85770091007e2a785190006189c04680551032208417180dd00ee15dc242830b0b6e133c29b83a3043e1f3413740098f7a000c04688290012211c3a9888304be1dec00f800d0c7200ac4c484a5095620443198a9d086613cc5c484f700ba04b2015c85d0762097c004877b1106000c21d888d075a15c200fc01f0c7200b4408401f80aa000c046882900120b7c17185990cda243c05c801f002a123c03f89f503f60a6c20a8163019a213200fc003011a20a433680550b320b8c16f830b029e17c421e802b190a007c2e9846b027100ae02a800302c600c41fa82af0079007e2cc82e305be32140d180cd0ba6164410a80ad052e0fcc08c815902e2039a004c7bd110600ac00f8003011a20a4065800d0c72263c001808d10522044004863f14be2232004c055085e0ed40068039072200fc004404f95fe1bcc4c6821110f900260ea804f002e050c004810f013d013e11e8050803f007c441402d94d2000a00fc02b07221544001808d105201541da80cb04be00b431c801f085e007416f8049007f013c1e1402d80aa000c046882905be025c007c5990cda069c007813903be0ab4018402b8f7a217402a88830056000c046882905be00a4065812500ee0ec405487b7007e175c016825f043e223438a82f3063603d40a18b9901d1))) (q (q (ReplayFast.packedGroup 5 0x6c2af873f0fda03f41798b47003a00c41318013107a07bc2c740138006189c00580010036157c00387ed003a098c1b280fd0e7e00c41798b471456004c10081bb0109007600580070006189c00082f3168e1cfc2ce8597100e18fc279802101f21f92009c00b0036157c0218a2b0fbe084410080010abe098c009401b801e000200bca750a32129c00080550006006c392839f0b8a14dc59a8229044a06cc34180171185006e30e803511a9006625380070002000c17a8a5b168e012a00bc01b168d002e003800b00321dc40018007009a005c44040198016000400180070fda26ec007801794d2201a005c365000e0004001800b001a14ec0ea8325003a201c3d9873f1102310c01482090c7e2a7454c8a81069e1d341a88a6b0caa02bc43d8a4f038205b429781808017003400480ef0002000c3138055000e1dc43f68881000a21ec179800b0f660b7c1948469044e248c10f808110a62714008c001085e0f040c583ab071e02d2005cb0b000f002c00480070ada0004035800e8017001c02a800b10862b94251859880170004003800f0032005c00180090002001c007808d0022002c012804d0a75009600380bd1241002e0048001000e003c104800b00ca203a005c0070006002c40740178002001c0078019000e000c04687290002001c4dd800e800f31140128017000e000c00486270002009c0208045012a1c7c6638c9716fe15e40398736804f001c00180090c4e000453f8027095a06c405589bf11561c9448b4027800200242af800314fe005c0038627011a015402486f305fa28ac22d82010422148c0158b89004e2a640a3402b8006002431380010de629fc00381a90059009e00080550012000c313855f002e30b440087a514fe00940468bad1712132c0a385f510122f242bc4025802e001c0048001188a009402f8726804b005c0038009000200ec0348017000e0004004803b0006189c2af86f314fe023402482fd1456116c29187df0c7e2a6454e83011135007e35c869700b60b2c11b40178032005a003c0030012189c0008007095a02ac572808d14fe1bcc4df87250032007c187863d122d007e00480070002000c31384ad137e1c943798a7f01562b94021891680331a9c0004007800e0c3c0018001011a015400b80190f4e0cf42a2898b10321fec29880368033001c0048515000e0c3c001808d002e18f40048627000200743d487a514fe2a6454e80d4802f08244908016800f000c00480010abe179c04680190086007c40a8007000a0bcc5a38821014e2064060806f0ff5007e00180090c4e00042af80190086015400f863f15b229fc01381fb0402) (ReplayFast.packedGroup 3 0x4001877100a6008a008c001085e000c00280550be6096c2dd80108017001c41c8007106600240058365000e000402a80030c4e1cfc00a8567002619fc44085990946082453a82551256100411380168027004c0a880148027001c0068881002600542b3800b0e7e0c3c00c8806802b006c00180070026201c313800104162a7439f801f0026001c00d8003100e189c000855f04162a7402a873f06ca007443787af07b6005200fc59d002900662cb859d0006189c000820b153a18fc00f816b1852125400c4011976e004200ec0af0e99005600080030c4e1d341138014802700240038b0b001600040018365000e)) (q (ReplayFast.packedGroup 2 0x2c003801310720004135807a8003001c41c80130002000c02a80051376003c3d98b430bce0b7c194821f060609b2002c9bb0002001c41c8013001a2204001800510f61ecc00a8853085e03bc39f800b02ae2e1400888990d320eac0ed83ba802b001c41c8055090a01dc01983ad07621f32009c00b000e) (ReplayFast.packedGroup 0 0x12001c00188330001000e04680028003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295020 : (runProg 6 (evenMask 217) (s2295020,get4 s2295020 0) p2295020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h26 h28 h44 h50 h64 h93 h94 h95 h122 h126 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u62 := (R u126 Z3158 126)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2295020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4053 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u50 (R u26 Z873 26) 50),(R u37 Z1911 37),Z2897⟩,⟨⟨Z287,(R Z4136 u106 106),Z287,Z287⟩,Z1056,Z2254,Z3324⟩,⟨Z505,(R u57 Z1254 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3757⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1672 1) 37),(R u37 Z2703 37),Z3961⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4071,(R u1 Z36 1),(R u1 Z36 1)⟩,Z918,(R u101 (R u71 Z1997 71) 101),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z320 71),Z4164,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1141 7),(R (R Z2325 u105 105) u125 125),Z3424⟩,⟨Z541,(R (R Z1391 u89 89) u123 123),(R u57 Z2503 57),Z3900⟩,⟨Z759,(R (R Z1763 u106 106) u114 114),Z2769,Z3980⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4094,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z950,Z2053,(R u57 Z3123 57)⟩,⟨(R u7 Z344 7),Z1193,(R Z2377 u106 106),Z3506⟩,⟨Z592,(R u26 Z1505 26),(R (R Z2642 u113 113) u123 123),(R Z3922 u106 106)⟩,⟨Z779,(R (R Z1843 u44 44) u164 164),Z2813,Z4000⟩⟩,⟨⟨⟨Z161,(R Z4114 u106 106),Z161,Z161⟩,Z1010,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u126 Z3292 126)⟩,⟨(R u65 Z415 65),Z1220,Z2414,Z3661⟩,⟨(R (R Z651 u69 69) u93 93),(R u95 Z1604 95),(R u50 Z2659 50),Z3943⟩,⟨Z802,(R u37 Z1885 37),Z2856,Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4057 u93 93),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u50 (R u26 Z879 26) 50),(R u101 Z1934 101),Z2907⟩,⟨⟨(R Z295 u69 69),Z4142,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1076,(R (R Z2270 u106 106) u124 124),Z3351⟩,⟨Z515,(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),Z2468,Z3821⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1698 65) 101),(R u37 Z2716 37),Z3966⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4076 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,Z924,Z2022,(R u57 Z3001 57)⟩,⟨(R u71 Z331 71),(R u95 (R u71 Z1163 71) 95),Z2336,Z3443⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1437,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3906⟩,⟨Z765,Z1788,Z2783,Z3985⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4098 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z964,Z2057,(R u126 (R u122 Z3201 122) 126)⟩,⟨(R u71 Z363 71),Z1200,Z2386,Z3547⟩,⟨Z596,(R u26 Z1512 26),(R (R Z2646 u113 113) u123 123),Z3926⟩,⟨Z787,Z1858,Z2829,Z4004⟩⟩,⟨⟨⟨Z165,Z4119,Z165,Z165⟩,Z1016,Z2188,Z3299⟩,⟨Z467,Z1224,Z2424,Z3668⟩,⟨Z668,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R u50 Z2663 50),Z3947⟩,⟨Z811,(R u101 Z1891 101),Z2862,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4062 u93 93) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u50 (R u26 Z884 26) 50),(R u101 Z1938 101),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z305 7),Z4148,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1123 u94 94),Z2276,Z3359⟩,⟨Z525,(R (R (R Z1362 u28 28) u31 31) u155 155),Z2484,Z3854⟩,⟨(R u71 Z740 71),(R u50 Z1726 50),(R u101 Z2742 101),Z3970⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4084,(R u65 Z67 65),(R u65 Z67 65)⟩,Z935,Z2029,(R u57 Z3011 57)⟩,⟨(R u7 Z335 7),(R u95 (R u71 Z1172 71) 95),(R Z2353 u62 62),Z3469⟩,⟨Z575,Z1456,Z2594,Z3910⟩,⟨Z771,Z1814,Z2795,Z3989⟩⟩,⟨⟨⟨Z152,Z4104,Z152,Z152⟩,(R (R Z992 u28 28) u148 148),(R u57 Z2067 57),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u71 Z367 71),Z1205,Z2394,Z3602⟩,⟨(R Z620 u5 5),(R u95 Z1585 95),(R u50 Z2650 50),Z3932⟩,⟨Z794,Z1866,Z2834,(R Z4008 u106 106)⟩⟩,⟨⟨⟨Z184,Z4125,Z184,Z184⟩,Z1020,(R (R Z2195 u44 44) u171 171),Z3310⟩,⟨(R (R Z491 u90 90) u106 106),Z1228,Z2434,Z3703⟩,⟨Z696,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2679,(R Z3951 u106 106)⟩,⟨(R Z833 u145 145),(R u101 Z1898 101),Z2875,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4067,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z914 u90 90) u114 114),(R u37 (R u7 Z1971 7) 37),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z315 7),Z4158,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1127 u94 94),(R u37 Z2291 37),Z3385⟩,⟨Z532,(R (R (R Z1366 u28 28) u31 31) u155 155),(R u57 (R u50 Z2490 50) 57),Z3896⟩,⟨(R u95 (R u71 Z748 71) 95),(R u50 Z1732 50),Z2757,Z3975⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4088,(R u65 Z71 65),(R u65 Z71 65)⟩,Z944,Z2034,(R u57 Z3015 57)⟩,⟨(R u7 Z340 7),Z1184,(R u126 Z2365 126),Z3500⟩,⟨Z584,(R (R Z1473 u31 31) u157 157),(R Z2618 u179 179),Z3916⟩,⟨Z775,Z1831,Z2807,Z3994⟩⟩,⟨⟨⟨Z157,Z4109,Z157,Z157⟩,Z1000,(R u57 Z2080 57),(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z386,Z1213,Z2408,Z3644⟩,⟨Z626,(R u95 Z1597 95),Z2654,Z3938⟩,⟨Z798,(R u37 Z1873 37),Z2841,Z4013⟩⟩,⟨⟨⟨Z188,Z4131,Z188,Z188⟩,Z1028,(R Z2218 u105 105),Z3319⟩,⟨Z496,(R u57 (R u26 Z1245 26) 57),Z2444,Z3753⟩,⟨(R Z703 u94 94),(R u95 Z1641 95),(R (R Z2694 u114 114) u124 124),Z3956⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1906 37),(R (R Z2885 u64 64) u184 184),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4054 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u26 Z875 26),(R u37 Z1913 37),Z2898⟩,⟨⟨Z289,(R (R Z4137 u106 106) u124 124),Z289,Z289⟩,(R (R Z1070 u69 69) u93 93),Z2256,Z3325⟩,⟨Z509,(R u26 Z1293 26),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3810⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1677 1) 37),(R u37 Z2708 37),Z3963⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4072,(R u1 Z38 1),(R u1 Z38 1)⟩,Z919,(R u101 (R u71 Z1999 71) 101),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z321 71),(R Z4166 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1145 7),Z2329,Z3425⟩,⟨Z544,Z1425,(R u50 Z2551 50),Z3901⟩,⟨Z761,Z1765,(R u50 Z2772 50),Z3982⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4095,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z952,Z2054,(R u57 Z3124 57)⟩,⟨(R Z360 u136 136),Z1196,Z2382,Z3521⟩,⟨Z593,(R u26 Z1506 26),(R Z2643 u113 113),Z3923⟩,⟨Z780,(R (R Z1844 u44 44) u164 164),Z2815,(R Z4001 u93 93)⟩⟩,⟨⟨⟨Z162,(R Z4115 u106 106),Z162,Z162⟩,Z1011,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u126 Z3293 126)⟩,⟨(R u65 Z418 65),Z1221,Z2418,Z3663⟩,⟨Z652,(R u95 (R Z1605 u93 93) 95),(R u50 Z2660 50),(R Z3944 u93 93)⟩,⟨Z803,(R u37 (R Z1888 u5 5) 37),Z2857,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4058 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u50 Z880 50),(R u101 Z1935 101),Z2909⟩,⟨⟨(R Z296 u69 69),Z4143,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1077,(R (R Z2272 u106 106) u124 124),Z3352⟩,⟨Z519,(R (R (R u26 (R Z1313 u10 10) 26) u58 58) u154 154),Z2472,Z3823⟩,⟨(R (R Z728 u31 31) u143 143),Z1712,(R Z2722 u181 181),Z3967⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4078,(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,Z2025,(R u57 Z3002 57)⟩,⟨(R u71 Z332 71),(R u71 Z1167 71),Z2340,Z3445⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1442 u90 90) u124 124),(R (R (R u50 Z2563 50) u58 58) u178 178),(R Z3907 u93 93)⟩,⟨Z768,Z1791,(R u126 Z2788 126),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4101,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z969,Z2059,(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩,⟨(R u71 Z364 71),Z1201,Z2388,Z3550⟩,⟨Z597,(R u26 Z1517 26),Z2647,Z3929⟩,⟨Z788,Z1861,Z2830,Z4005⟩⟩,⟨⟨⟨Z179,Z4122,Z179,Z179⟩,Z1017,(R (R Z2191 u44 44) u171 171),(R u126 Z3304 126)⟩,⟨Z477,Z1225,Z2430,Z3670⟩,⟨(R (R Z673 u10 10) u142 142),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2664,Z3948⟩,⟨(R u1 Z814 1),(R u101 Z1892 101),Z2863,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4064 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,Z891,(R u101 Z1939 101),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z306 7),Z4149,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1124 u94 94),(R u37 Z2278 37),Z3380⟩,⟨Z526,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2485,Z3866⟩,⟨(R u71 Z742 71),Z1727,(R (R Z2748 u113 113) u125 125),(R Z3971 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4085 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,Z938,Z2030,(R u57 Z3012 57)⟩,⟨(R u7 Z336 7),(R u71 Z1174 71),(R Z2354 u62 62),Z3470⟩,⟨Z576,Z1457,Z2613,Z3913⟩,⟨Z772,Z1817,(R u126 Z2799 126),(R Z3990 u106 106)⟩⟩,⟨⟨⟨Z153,(R Z4105 u106 106),Z153,Z153⟩,(R (R Z995 u28 28) u148 148),(R u57 Z2070 57),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨(R u71 Z368 71),Z1209,Z2401,Z3604⟩,⟨(R Z621 u5 5),(R u95 Z1586 95),(R u50 Z2651 50),(R Z3933 u124 124)⟩,⟨Z795,Z1867,Z2836,Z4009⟩⟩,⟨⟨⟨Z185,(R Z4126 u124 124),Z185,Z185⟩,Z1021,Z2201,(R Z3315 u124 124)⟩,⟨(R (R Z492 u90 90) u106 106),(R u57 (R u26 Z1239 26) 57),Z2435,Z3742⟩,⟨(R Z699 u94 94),(R u95 Z1637 95),Z2680,Z3952⟩,⟨(R u65 Z840 65),(R u101 Z1899 101),(R (R Z2880 u64 64) u184 184),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4068,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z915 u90 90) u114 114),(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z316 7),(R Z4159 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1128 u94 94),(R u101 Z2304 101),Z3386⟩,⟨Z535,(R (R Z1367 u31 31) u155 155),(R u57 (R u50 Z2493 50) 57),Z3897⟩,⟨(R u71 Z749 71),Z1734,(R u50 Z2760 50),Z3976⟩⟩,⟨⟨⟨Z87,Z4089,Z87,Z87⟩,Z945,Z2048,(R u57 Z3116 57)⟩,⟨(R u7 Z341 7),Z1187,(R u126 Z2369 126),Z3501⟩,⟨Z587,(R u26 Z1501 26),(R Z2619 u179 179),Z3919⟩,⟨Z776,(R (R Z1839 u44 44) u164 164),Z2808,Z3995⟩⟩,⟨⟨⟨Z158,Z4110,Z158,Z158⟩,Z1001,Z2086,(R u95 Z3247 95)⟩,⟨(R u1 Z398 1),Z1215,Z2409,Z3645⟩,⟨Z629,(R u95 Z1598 95),Z2655,Z3939⟩,⟨Z799,(R u37 Z1875 37),Z2843,(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4132 u106 106),(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1044 u5 5),(R (R Z2219 u105 105) u123 123),Z3321⟩,⟨Z497,(R u57 Z1248 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3754⟩,⟨(R Z704 u94 94),(R u95 Z1642 95),(R (R Z2697 u114 114) u124 124),(R Z3957 u124 124)⟩,⟨Z864,(R u37 Z1907 37),Z2886,(R Z4050 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4055 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u50 Z877 50),(R u101 Z1932 101),Z2901⟩,⟨⟨Z290,(R Z4139 u106 106),Z290,Z290⟩,(R Z1072 u69 69),Z2258,Z3327⟩,⟨Z512,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2462,Z3816⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1678 1) 37),(R u37 Z2712 37),(R Z3964 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4074,(R u1 Z39 1),(R u1 Z39 1)⟩,Z921,(R u101 (R u71 Z2000 71) 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z327 71),(R u7 Z1148 7),Z2330,Z3427⟩,⟨Z546,Z1426,(R u50 Z2557 50),Z3902⟩,⟨Z762,Z1773,(R Z2777 u62 62),(R Z3983 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4096,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z958,Z2055,(R u126 (R u122 Z3195 122) 126)⟩,⟨(R u71 Z361 71),Z1197,Z2383,Z3524⟩,⟨Z594,Z1508,(R (R Z2644 u113 113) u123 123),Z3924⟩,⟨Z782,Z1849,Z2817,Z4002⟩⟩,⟨⟨⟨Z163,Z4116,Z163,Z163⟩,Z1012,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u126 Z3294 126)⟩,⟨(R u65 Z424 65),Z1222,Z2420,Z3665⟩,⟨Z656,Z1606,(R u50 Z2661 50),Z3945⟩,⟨Z804,(R u101 Z1889 101),Z2858,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4060 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z881 26),(R u101 Z1936 101),Z2910⟩,⟨⟨(R Z298 u69 69),(R Z4144 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1118,(R (R Z2273 u106 106) u124 124),Z3353⟩,⟨Z522,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),Z2479,Z3824⟩,⟨(R u71 Z733 71),Z1723,(R u101 Z2729 101),Z3968⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4079,(R u65 Z65 65),(R u65 Z65 65)⟩,Z928,Z2026,(R u57 Z3003 57)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u95 (R u71 Z1169 71) 95),Z2342,Z3446⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R Z1443 u90 90) u124 124),(R (R (R u50 Z2565 50) u58 58) u178 178),(R Z3908 u93 93)⟩,⟨Z769,Z1799,(R u126 Z2793 126),Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4102,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z970,Z2060,Z3211⟩,⟨(R u71 Z365 71),Z1202,Z2389,Z3551⟩,⟨Z598,(R Z1524 u62 62),(R u50 Z2648 50),Z3930⟩,⟨Z790,Z1862,Z2832,Z4006⟩⟩,⟨⟨⟨Z181,Z4123,Z181,Z181⟩,Z1018,(R (R Z2193 u44 44) u171 171),(R u126 Z3305 126)⟩,⟨(R (R Z489 u90 90) u106 106),Z1226,Z2432,Z3689⟩,⟨(R (R Z674 u10 10) u142 142),(R (R (R Z1630 u31 31) u64 64) u160 160),Z2665,Z3949⟩,⟨(R u1 Z823 1),(R u101 Z1895 101),Z2866,(R Z4041 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4065,(R u65 Z26 65),(R u65 Z26 65)⟩,Z902,(R u101 Z1940 101),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z311 7),(R Z4150 u124 124),(R u7 Z311 7),(R u7 Z311 7)⟩,Z1125,(R u37 Z2281 37),Z3382⟩,⟨Z529,(R (R (R Z1364 u28 28) u31 31) u155 155),Z2486,Z3868⟩,⟨(R u95 (R u71 Z745 71) 95),(R u50 Z1728 50),Z2753,Z3972⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4086 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,Z940,Z2031,(R u57 Z3013 57)⟩,⟨(R u7 Z338 7),(R u95 (R u71 Z1175 71) 95),(R u126 Z2358 126),Z3471⟩,⟨Z579,(R (R Z1469 u31 31) u157 157),(R Z2615 u179 179),Z3914⟩,⟨Z773,Z1818,(R Z2802 u114 114),Z3991⟩⟩,⟨⟨⟨Z154,Z4106,Z154,Z154⟩,(R (R Z996 u28 28) u148 148),(R u57 Z2074 57),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨(R u71 Z369 71),Z1210,Z2404,Z3613⟩,⟨(R Z623 u5 5),(R u95 Z1588 95),Z2652,(R Z3934 u124 124)⟩,⟨Z796,Z1868,Z2837,Z4010⟩⟩,⟨⟨⟨Z186,(R Z4127 u124 124),Z186,Z186⟩,Z1022,Z2214,Z3317⟩,⟨Z493,(R u57 (R u26 Z1242 26) 57),Z2437,Z3746⟩,⟨(R Z701 u94 94),(R u95 Z1638 95),Z2683,Z3953⟩,⟨(R u65 Z843 65),(R u101 Z1901 101),(R (R Z2881 u64 64) u184 184),Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4069,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z916 u90 90) u114 114),(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4161,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1135 7),(R u101 Z2311 101),Z3388⟩,⟨Z538,(R u95 Z1372 95),(R u57 (R u50 Z2497 50) 57),Z3898⟩,⟨(R u95 (R u71 Z751 71) 95),Z1751,(R u50 Z2765 50),(R Z3977 u124 124)⟩⟩,⟨⟨⟨Z88,Z4090,Z88,Z88⟩,Z947,Z2049,(R u57 Z3117 57)⟩,⟨(R u7 Z342 7),Z1189,(R u126 Z2371 126),Z3503⟩,⟨Z588,Z1502,Z2639,Z3920⟩,⟨Z777,(R (R Z1840 u44 44) u164 164),Z2810,(R Z3996 u124 124)⟩⟩,⟨⟨⟨Z159,(R Z4111 u124 124),Z159,Z159⟩,Z1004,Z2122,(R u95 Z3257 95)⟩,⟨(R u1 Z401 1),Z1217,Z2411,Z3647⟩,⟨Z632,(R u95 (R Z1600 u93 93) 95),Z2656,Z3940⟩,⟨Z800,(R u37 Z1879 37),Z2850,Z4016⟩⟩,⟨⟨⟨Z284,(R Z4133 u106 106),Z284,Z284⟩,(R Z1046 u5 5),(R (R Z2220 u105 105) u123 123),Z3322⟩,⟨Z499,(R u57 Z1251 57),(R (R Z2457 u44 44) u176 176),Z3755⟩,⟨Z705,(R Z1658 u94 94),(R (R Z2699 u114 114) u124 124),Z3959⟩,⟨(R u26 Z866 26),(R u37 Z1908 37),Z2888,(R Z4051 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4056 u93 93) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u26 Z878 26),(R u101 Z1933 101),Z2906⟩,⟨⟨Z293,Z4140,Z293,Z293⟩,(R (R Z1075 u69 69) u93 93),Z2267,Z3328⟩,⟨Z514,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),Z2463,Z3820⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1692 65) 101),(R u37 Z2714 37),Z3965⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4075,(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,Z2011,(R u57 Z3000 57)⟩,⟨(R u71 Z328 71),(R u71 Z1161 71),Z2333,Z3430⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1428,(R u50 Z2560 50),Z3905⟩,⟨Z764,Z1787,(R u126 Z2781 126),Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4097 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z961,Z2056,(R u126 (R u122 Z3196 122) 126)⟩,⟨(R u71 Z362 71),Z1199,Z2385,Z3545⟩,⟨Z595,(R u26 Z1511 26),(R Z2645 u123 123),Z3925⟩,⟨Z785,Z1852,Z2824,Z4003⟩⟩,⟨⟨⟨Z164,Z4118,Z164,Z164⟩,Z1014,Z2170,Z3298⟩,⟨(R (R Z436 u89 89) u105 105),Z1223,Z2421,Z3666⟩,⟨Z662,Z1620,(R u50 Z2662 50),Z3946⟩,⟨Z805,(R u101 Z1890 101),Z2859,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4061 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u50 (R u26 Z882 26) 50),(R u101 Z1937 101),Z2911⟩,⟨⟨(R u7 Z304 7),Z4146,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1121,(R (R Z2275 u106 106) u124 124),Z3355⟩,⟨Z523,Z1341,Z2482,Z3825⟩,⟨(R u95 (R u71 Z739 71) 95),(R u50 Z1724 50),(R u101 Z2736 101),Z3969⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4080,(R u65 Z66 65),(R u65 Z66 65)⟩,Z932,Z2028,(R u57 Z3010 57)⟩,⟨Z334,(R u71 Z1171 71),Z2344,Z3449⟩,⟨Z574,(R (R Z1444 u90 90) u124 124),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3909⟩,⟨Z770,Z1813,(R u126 Z2794 126),Z3988⟩⟩,⟨⟨⟨Z141,Z4103,Z141,Z141⟩,Z982,Z2061,Z3225⟩,⟨(R u71 Z366 71),Z1203,Z2392,Z3601⟩,⟨Z599,(R u95 Z1584 95),(R u50 Z2649 50),Z3931⟩,⟨Z791,Z1865,Z2833,Z4007⟩⟩,⟨⟨⟨Z182,Z4124,Z182,Z182⟩,Z1019,(R (R Z2194 u44 44) u171 171),(R u126 Z3306 126)⟩,⟨(R (R Z490 u90 90) u106 106),Z1227,Z2433,Z3696⟩,⟨Z687,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2667,Z3950⟩,⟨(R u1 Z827 1),(R u101 Z1896 101),Z2869,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4066,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z912 u90 90) u114 114),(R u37 (R u7 Z1962 7) 37),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z314 7),Z4152,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1126 u94 94),(R u37 Z2290 37),Z3384⟩,⟨Z531,(R (R Z1365 u28 28) u155 155),Z2487,Z3895⟩,⟨(R u71 Z746 71),(R u50 Z1729 50),(R u50 Z2754 50),Z3973⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4087,(R u65 Z70 65),(R u65 Z70 65)⟩,Z943,Z2033,(R u57 Z3014 57)⟩,⟨(R u7 Z339 7),Z1182,Z2359,Z3475⟩,⟨Z581,(R (R Z1470 u31 31) u157 157),(R Z2616 u179 179),Z3915⟩,⟨Z774,Z1825,Z2806,Z3992⟩⟩,⟨⟨⟨Z155,Z4107,Z155,Z155⟩,Z999,(R u57 Z2076 57),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨(R u71 Z370 71),Z1212,Z2406,Z3632⟩,⟨(R Z625 u5 5),(R u95 Z1589 95),Z2653,Z3937⟩,⟨Z797,Z1869,Z2839,Z4012⟩⟩,⟨⟨⟨Z187,Z4130,Z187,Z187⟩,Z1023,(R (R Z2217 u105 105) u123 123),Z3318⟩,⟨Z494,(R u57 (R u26 Z1244 26) 57),Z2439,Z3752⟩,⟨(R Z702 u94 94),(R u95 Z1639 95),Z2692,Z3955⟩,⟨(R u65 Z849 65),(R u101 (R Z1904 u69 69) 101),(R (R Z2884 u64 64) u184 184),(R Z4047 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4070 u106 106),Z35,Z35⟩,Z917,(R u101 (R u71 Z1988 71) 101),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z319 71),(R Z4162 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1139 7),(R u101 Z2317 101),Z3390⟩,⟨Z540,(R u95 Z1384 95),(R u57 Z2499 57),Z3899⟩,⟨Z758,(R (R Z1759 u106 106) u114 114),(R u50 Z2766 50),Z3979⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4093,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z948,Z2051,(R u57 Z3118 57)⟩,⟨(R u7 Z343 7),Z1191,(R u126 Z2375 126),Z3505⟩,⟨Z591,Z1503,(R (R Z2641 u113 113) u123 123),(R Z3921 u106 106)⟩,⟨Z778,(R (R Z1842 u44 44) u164 164),Z2811,Z3998⟩⟩,⟨⟨⟨Z160,Z4113,Z160,Z160⟩,Z1009,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3258 u123 123) u125 125)⟩,⟨(R (R Z410 u10 10) u137 137),Z1219,Z2412,Z3651⟩,⟨(R (R Z649 u69 69) u93 93),(R u95 (R Z1603 u93 93) 95),(R u50 Z2658 50),Z3941⟩,⟨Z801,(R u37 Z1880 37),Z2855,(R Z4034 u93 93)⟩⟩,⟨⟨⟨Z285,(R Z4135 u106 106),Z285,Z285⟩,Z1053,(R (R Z2222 u105 105) u123 123),Z3323⟩,⟨Z503,(R u57 Z1253 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3756⟩,⟨(R u7 Z707 7),(R u37 (R u1 Z1666 1) 37),Z2700,Z3960⟩,⟨(R u26 Z869 26),(R u37 Z1910 37),Z2889,(R Z4052 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295020 ok2295020)
