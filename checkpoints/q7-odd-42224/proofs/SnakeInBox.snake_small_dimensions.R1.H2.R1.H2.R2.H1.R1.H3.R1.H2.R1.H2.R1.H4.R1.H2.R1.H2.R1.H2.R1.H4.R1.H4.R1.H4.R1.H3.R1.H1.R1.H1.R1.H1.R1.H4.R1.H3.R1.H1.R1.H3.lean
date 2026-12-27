import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2428345 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12483354682) (lf 286725) (lf 286725)) (lf 56628540203047) (lf 15906513101) (lf 59930565189677)) (node (node (lf 9961593105864873607174) (lf 13087637548) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040583343) (lf 972894631594852500) (lf 62129856913489)) (node (node (lf 116558702747780) (lf 17047249022) (lf 116558702747780) (lf 116558702747780)) (lf 8389091373) (lf 123710025195735) (lf 1153061708850118878)) (node (node (lf 6375596059) (lf 17046683768) (lf 6375596059) (lf 6375596059)) (lf 7822338331541218279556) (lf 8707908163813707907236) (lf 3277117))) (node (node (node (lf 4630585349) (lf 15435874311) (lf 4630585349) (lf 4630585349)) (lf 58827026554915) (lf 62128917192781) (lf 132507057873069)) (node (node (lf 3288473609) (lf 13422362678) (lf 3288473609) (lf 3288473609)) (lf 16174686381) (lf 9076770979996205891734) (lf 9445818463007429755056)) (node (node (lf 18143619768329) (lf 15033172047) (lf 18143619768329) (lf 18143619768329)) (lf 11732696719070832476190) (lf 53332690051105) (lf 3162371)) (node (lf 18144022470681) (lf 468418346611163204) (lf 131407143297191) (lf 3293511))) (node (node (node (lf 188423) (lf 13422362648) (lf 188423) (lf 188423)) (lf 1417261) (lf 8855446076609906966728) (lf 8855504637150434525356)) (node (node (lf 1812111379) (lf 13893058618) (lf 1812111379) (lf 1812111379)) (lf 3959840803) (lf 4501428942933745877018) (lf 17114783959)) (node (node (lf 102814874558611) (lf 125358553464916) (lf 102814874558611) (lf 102814874558611)) (lf 17248428193) (lf 1153045214162190496) (lf 3162383)) (node (lf 1008894837821505680) (lf 8560226109437932765320) (lf 66527500738633) (lf 3277149))) (node (node (node (lf 1155085) (lf 13087506460) (lf 1155085) (lf 1155085)) (lf 1062944631225090188) (lf 14430134419) (lf 132507192090855)) (node (node (lf 46730922074131) (lf 14228676692) (lf 46730922074131) (lf 46730922074131)) (lf 34088551759894) (lf 68725718556749) (lf 17181941996)) (node (node (lf 3394345040695296950284) (lf 15033368672) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 55530236715013) (lf 57731139264549) (lf 3277089)) (node (lf 6778298403) (lf 1925327) (lf 7315742819) (lf 3244399)))) (node (node (node (node (lf 1204357) (lf 13422878792) (lf 1204357) (lf 1204357)) (lf 15503515811) (lf 15906480269) (lf 68727060930637)) (node (node (lf 1695889) (lf 116559775957036) (lf 1695889) (lf 1695889)) (lf 62125695672337) (lf 52232641470535) (lf 508967238280806448)) (node (node (lf 47830433718291) (lf 117661166649416) (lf 47830433718291) (lf 47830433718291)) (lf 1024029) (lf 123710025162911) (lf 1148553160883421374)) (node (lf 3468267126628559306774) (lf 98530627489893313900199942) (lf 1892455) (lf 3244351))) (node (node (node (lf 10000343173) (lf 983047) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318601250) (lf 62127843385361) (lf 139104396091621)) (node (node (lf 5436219409) (lf 14362001462) (lf 5436219409) (lf 5436219409)) (lf 1450129) (lf 119311441764553) (lf 811091)) (node (node (lf 13745371906056) (lf 15435874383) (lf 13745371906056) (lf 13745371906056)) (lf 17114325167) (lf 436900847076114464) (lf 3252619)) (node (lf 53328528777241) (lf 468418346611146760) (lf 9076843046387410583718) (lf 3244363))) (node (node (node (lf 1237127) (lf 14362001432) (lf 1237127) (lf 1237127)) (lf 7315267629) (lf 1728595) (lf 1957999)) (node (node (lf 3025491222364862709779) (lf 125356808634426) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 102266595197074) (lf 122060489244826) (lf 8389615723)) (node (node (lf 120409073901723) (lf 138552693194836) (lf 120409073901723) (lf 120409073901723)) (lf 581699) (lf 6778806307) (lf 3293455)) (node (lf 2886000675) (lf 647245) (lf 128108608659657) (lf 3244383))) (node (node (node (lf 95118293082253) (lf 116558702215196) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 46734814781461) (lf 132507192058031)) (node (node (lf 46731190542357) (lf 15033983072) (lf 46731190542357) (lf 46731190542357)) (lf 8254873627) (lf 105181121531399715726917660) (lf 17181941996)) (node (node (lf 88521223348365) (lf 131956697071716) (lf 88521223348365) (lf 88521223348365)) (lf 97926090784102505085681668) (lf 57731139018789) (lf 3227943)) (node (lf 10773348923200854310916) (lf 1053962173398220994) (lf 4501501009324950700074) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 14227767303) (lf 1335431) (lf 1335431)) (lf 1450151) (lf 778319) (lf 68726792429613)) (node (node (lf 1695903) (lf 126455380754476) (lf 1695903) (lf 1695903)) (lf 11879702701) (lf 47834259308566) (lf 141303419363537)) (node (node (lf 47832447049751) (lf 131954818023496) (lf 47832447049751) (lf 47832447049751)) (lf 34638576148527) (lf 140202699612319) (lf 141304358904033)) (node (lf 14966595743) (lf 7896134315035445444742) (lf 61029808365639) (lf 3178821))) (node (node (node (lf 11074117765) (lf 17046683655) (lf 11074117765) (lf 11074117765)) (lf 102815948431523) (lf 132505178579145) (lf 139104396091565)) (node (node (lf 11879456909) (lf 16107044918) (lf 11879456909) (lf 11879456909)) (lf 1466419) (lf 119311374647496) (lf 2023651)) (node (node (lf 50031738707987) (lf 983119) (lf 50031738707987) (lf 50031738707987)) (lf 1144019321196232862) (lf 123710025179345) (lf 3326211)) (node (lf 10625756950164884652048) (lf 128107668906183) (lf 62129454243941) (lf 3178833))) (node (node (node (lf 40133852209157) (lf 16107044888) (lf 40133852209157) (lf 40133852209157)) (lf 97318390292621) (lf 6107619411) (lf 69826572574823)) (node (node (lf 14161191059) (lf 138550948364346) (lf 14161191059) (lf 14161191059)) (lf 3355738132) (lf 68725718605909) (lf 8523833435)) (node (node (lf 981886983952621714) (lf 126458199326806) (lf 981886983952621714) (lf 981886983952621714)) (lf 1630403) (lf 15504023779) (lf 3227927)) (node (lf 11476967587) (lf 876623) (lf 15638257865) (lf 3342687))) (node (node (node (lf 112711552966797) (lf 126454307012636) (lf 112711552966797) (lf 112711552966797)) (lf 7449600047) (lf 46734747664404) (lf 140203773485231)) (node (node (lf 5704491029) (lf 15436636262) (lf 5704491029) (lf 5704491029)) (lf 104466155454634) (lf 69825498701915) (lf 69826438225983)) (node (node (lf 86321998758028) (lf 131956831289446) (lf 86321998758028) (lf 86321998758028)) (lf 125907840344261) (lf 468429893160960036) (lf 3244331)) (node (lf 11611185285) (lf 7315529805) (lf 16040943787) (lf 1105944)))) (node (node (node (node (lf 873787397950718084) (lf 15033171975) (lf 873787397950718084) (lf 873787397950718084)) (lf 1908873) (lf 1827023) (lf 110016824881924623630434348)) (node (node (lf 1140957193) (lf 139649520484396) (lf 1140957193) (lf 1140957193)) (lf 16174686383) (lf 135804116066455) (lf 9445818464107210014896)) (node (node (lf 117657878806662) (lf 14227767375) (lf 117657878806662) (lf 117657878806662)) (lf 69823216705567) (lf 9371954918370892693662) (lf 17249050865)) (node (lf 14966579351) (lf 44535120453701) (lf 495453140528414758) (lf 3293509))) (node (node (node (lf 13221798021) (lf 442392) (lf 13221798021) (lf 13221798021)) (lf 129205167055019) (lf 132506252353737) (lf 130307497500845)) (node (node (lf 14027202705) (lf 12482797626) (lf 14027202705) (lf 14027202705)) (lf 417811) (lf 6376104027) (lf 1859763)) (node (node (lf 10404369013426501148690) (lf 17046683727) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 17248542881) (lf 1013431976446263456) (lf 3227913)) (node (lf 10805813393) (lf 128107668971721) (lf 62129454243913) (lf 3342675))) (node (node (node (lf 9731907717) (lf 94568469331996) (lf 9731907717) (lf 9731907717)) (lf 792728653582860428) (lf 14430150867) (lf 69826438324271)) (node (node (lf 14161240211) (lf 1695811) (lf 14161240211) (lf 14161240211)) (lf 34638307581975) (lf 53332555767837) (lf 8389615725)) (node (node (lf 6241361947) (lf 139652339056726) (lf 6241361947) (lf 6241361947)) (lf 46734412161093) (lf 15504007331) (lf 3244315)) (node (lf 15235113123) (lf 1679555) (lf 16175145161) (lf 3178861))) (node (node (node (lf 385041) (lf 139648446742556) (lf 385041) (lf 385041)) (lf 12819226795) (lf 119311307530389) (lf 9372022478413690945710)) (node (node (lf 117108525670533) (lf 1597560) (lf 117108525670533) (lf 117108525670533)) (lf 483373) (lf 69825364451415) (lf 69826371108926)) (node (node (lf 2214846487) (lf 16107110512) (lf 2214846487) (lf 2214846487)) (lf 125907571875973) (lf 130307766132933) (lf 3326257)) (node (lf 1026915284114751620) (lf 7315628109) (lf 62129722712165) (lf 11543830572))))) (node (node (node (node (node (lf 286739) (lf 1597447) (lf 286739) (lf 286739)) (lf 10846928735012479320070) (lf 14027432077) (lf 68727060930661)) (node (node (lf 1187975) (lf 109962706092076) (lf 1187975) (lf 1187975)) (lf 8781505959783715651750) (lf 117112082825364) (lf 62129856913457)) (node (node (lf 1237015) (lf 13422420040) (lf 1237015) (lf 1237015)) (lf 8389091357) (lf 140202833862875) (lf 1153061708850118846)) (node (node (lf 4228112407) (lf 139654889193596) (lf 4228112407) (lf 4228112407)) (lf 8412634141899923931268) (lf 1044961022799544484) (lf 3309885))) (node (node (node (lf 4630683653) (lf 15436144742) (lf 4630683653) (lf 4630683653)) (lf 10994520702001000833058) (lf 53331750395921) (lf 139104127639781)) (node (node (lf 5435957257) (lf 647222) (lf 5435957257) (lf 5435957257)) (lf 11879686289) (lf 9076798002144061472918) (lf 1007715)) (node (node (lf 18143619751945) (lf 15034081376) (lf 18143619751945) (lf 18143619751945)) (lf 12819325103) (lf 53332689952801) (lf 3187075)) (node (lf 53328528793629) (lf 360328107062231048) (lf 9076870068535266394310) (lf 3342663))) (node (node (node (lf 319495) (lf 647192) (lf 319495) (lf 319495)) (lf 3020251173) (lf 8265082710607389065360) (lf 9298240007368015970476)) (node (node (lf 5570207763) (lf 116560715481146) (lf 5570207763) (lf 5570207763)) (lf 3959840787) (lf 14967070931) (lf 16577781975)) (node (node (lf 120407060603027) (lf 126458065109076) (lf 120407060603027) (lf 120407060603027)) (lf 140750240481440) (lf 1859683) (lf 3211535)) (node (lf 1335331) (lf 8560262138234951729288) (lf 66528037642313) (lf 3342685))) (node (node (node (lf 9887797112474236461060) (lf 109961632350236) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1062946280693858444) (lf 14698569875) (lf 140203907735787)) (node (node (lf 46731190509587) (lf 14362001475) (lf 46731190509587) (lf 46731190509587)) (lf 1531963) (lf 51132995575837) (lf 17181941996)) (node (node (lf 88521223397525) (lf 138553498501216) (lf 88521223397525) (lf 88521223397525)) (lf 55531042086981) (lf 59930162520101) (lf 3178789)) (node (lf 3020201989) (lf 1794243) (lf 7449960547) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 1695751) (lf 1335429) (lf 1335429)) (lf 15503581351) (lf 1695823) (lf 68727060930605)) (node (node (lf 1302663) (lf 117659287601196) (lf 1302663) (lf 1302663)) (lf 1369121227842879504) (lf 47834326425623) (lf 508967238012370992)) (node (node (lf 30238650343447) (lf 123158724870216) (lf 30238650343447) (lf 30238650343447)) (lf 8388976669) (lf 140202833862815) (lf 141304359002353)) (node (lf 10805829787) (lf 98531217785703672605851654) (lf 61029942616135) (lf 3277119))) (node (node (node (lf 11074084997) (lf 1106040) (lf 11074084997) (lf 11074084997)) (lf 96218878664867) (lf 62128917192721) (lf 132507057823949)) (node (node (lf 2951695242168969035784) (lf 15033172022) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1974449) (lf 123709622509769) (lf 811059)) (node (node (lf 17593863946248) (lf 15436734566) (lf 17593863946248) (lf 17593863946248)) (lf 17114325151) (lf 53332622934048) (lf 3260675)) (node (lf 53328528777233) (lf 114912455614661) (lf 9076870068535266164902) (lf 3260747))) (node (node (node (lf 1368199) (lf 15033171992) (lf 1368199) (lf 1368199)) (lf 3020201997) (lf 5839167571) (lf 62129856929895)) (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (lf 417829) (lf 53332555817045) (lf 8389615707)) (node (node (lf 120409073868947) (lf 139652204838996) (lf 120409073868947) (lf 120409073868947)) (lf 680003) (lf 7181492323) (lf 3326223)) (node (lf 6644097059) (lf 745549) (lf 15638257893) (lf 3277151))) (node (node (node (lf 112710479126669) (lf 117658213859356) (lf 112710479126669) (lf 112710479126669)) (lf 7449485359) (lf 51132995510293) (lf 140203907735727)) (node (node (lf 1677893637) (lf 15301640259) (lf 1677893637) (lf 1677893637)) (lf 4501284809600976371738) (lf 105181121517887267174711324) (lf 2089087)) (node (node (lf 720662262378037388) (lf 15301804132) (lf 720662262378037388) (lf 720662262378037388)) (lf 97926681079912863791333380) (lf 59930162274341) (lf 3309863)) (node (lf 11611185315) (lf 1679437) (lf 16040960235) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 14228185172) (lf 1335443) (lf 1335443)) (lf 1908903) (lf 909391) (lf 59930162339885)) (node (node (lf 1695919) (lf 131952938975276) (lf 1695919) (lf 1695919)) (lf 11879702701) (lf 51682885550102) (lf 141303419347177)) (node (node (lf 84023517438318590189256710) (lf 13422755912) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638576148511) (lf 140202699579551) (lf 17249067249)) (node (lf 10671579287) (lf 8486430125394151096454) (lf 61029808365607) (lf 3195205))) (node (node (node (lf 13221601413) (lf 17046757502) (lf 13221601413) (lf 13221601413)) (lf 129204227498147) (lf 132506252353741) (lf 132507057627309)) (node (node (lf 14026940557) (lf 983094) (lf 14026940557) (lf 14026940557)) (lf 450611) (lf 123159866687688) (lf 2023635)) (node (node (lf 10404224882845128286226) (lf 1695864) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1564849) (lf 123710025179297) (lf 3350935)) (node (lf 10805829789) (lf 114912455598217) (lf 66527500755045) (lf 3342673))) (node (node (node (lf 40133852274697) (lf 983064) (lf 40133852274697) (lf 40133852274697)) (lf 130304007577771) (lf 5839151123) (lf 62129856897071)) (node (node (lf 10403111059) (lf 139650460008506) (lf 10403111059) (lf 10403111059)) (lf 34638307680295) (lf 51133398294557) (lf 8523833403)) (node (node (lf 1286173) (lf 131955757547606) (lf 1286173) (lf 1286173)) (lf 1728707) (lf 15772459235) (lf 3277079)) (node (lf 12013838499) (lf 876635) (lf 132506789388489) (lf 3195235))) (node (node (node (lf 918820095555379332) (lf 131951865233436) (lf 918820095555379332) (lf 918820095555379332)) (lf 4058562945784431853606) (lf 414377900465750036) (lf 140203773452463)) (node (node (lf 5704425477) (lf 16107044931) (lf 5704425477) (lf 5704425477)) (lf 104466155454618) (lf 69825498701911) (lf 69827176546398)) (node (node (lf 87971467526284) (lf 15436021862) (lf 87971467526284) (lf 87971467526284)) (lf 112713432342661) (lf 486444291670442020) (lf 3309867)) (node (lf 15369347237) (lf 6241755205) (lf 15772442795) (lf 10469212167)))) (node (node (node (node (lf 1089541) (lf 15033491552) (lf 1089541) (lf 1089541)) (lf 1044931881714614408) (lf 1958095) (lf 110016824868412175078228012)) (node (node (lf 2214731789) (lf 12482723894) (lf 2214731789) (lf 2214731789)) (lf 16174686383) (lf 9076798002144061571270) (lf 8892402629997261095088)) (node (node (lf 117658348609670) (lf 14228774996) (lf 117658348609670) (lf 117658348609670)) (lf 69823216672815) (lf 9371950412022486253726) (lf 17249050849)) (node (lf 14966841503) (lf 40136939708425) (lf 468430992672604198) (lf 3342661))) (node (node (node (lf 7231862348606289805445) (lf 12482723864) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129205167022243) (lf 123709085524113) (lf 139104127393965)) (node (node (lf 7674638256168252833928) (lf 13087752250) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 6241869907) (lf 1728691)) (node (node (lf 87421711769747) (lf 17047347326) (lf 87421711769747) (lf 87421711769747)) (lf 1450145) (lf 1153045214564909216) (lf 3326217)) (node (lf 123705863938193) (lf 119311039013001) (lf 66527500755017) (lf 3178845))) (node (node (node (lf 13490004101) (lf 10469425180) (lf 13490004101) (lf 13490004101)) (lf 1062946280693907620) (lf 14698586323) (lf 69826438291503)) (node (node (lf 7748434236364146507923) (lf 1597519) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34088551858214) (lf 68725987057741) (lf 8389615709)) (node (node (lf 2214830101) (lf 125359358771296) (lf 2214830101) (lf 2214830101)) (lf 55530505183301) (lf 15772442787) (lf 3277083)) (node (lf 8338730055520019054755) (lf 1794253) (lf 1080992019110461640) (lf 3195245))) (node (node (node (lf 647185) (lf 11543167020) (lf 647185) (lf 647185)) (lf 16040452267) (lf 119311307415701) (lf 1974385)) (node (node (lf 85771907383428) (lf 16912449603) (lf 85771907383428) (lf 85771907383428)) (lf 483357) (lf 69825364418591) (lf 572024230268092478)) (node (node (lf 4228128799) (lf 138554572243056) (lf 4228128799) (lf 4228128799)) (lf 125908377247941) (lf 130307497435301) (lf 3178813)) (node (lf 1368103) (lf 6241755149) (lf 68727060930667) (lf 442375))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1105987) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10847144907794593103878) (lf 15906480325) (lf 62129722662989)) (node (node (lf 1302673) (lf 11543371820) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 118761551593620) (lf 508967238281003088)) (node (node (lf 17044108140563) (lf 13893173320) (lf 17044108140563) (lf 17044108140563)) (lf 368669) (lf 123710025195679) (lf 1153061708849987774)) (node (lf 6375596055) (lf 1630279) (lf 1062975421309026468) (lf 3326269))) (node (node (node (lf 4630814725) (lf 16107044871) (lf 4630814725) (lf 4630814725)) (lf 10994736874783114616866) (lf 62128917192777) (lf 130307900350637)) (node (node (lf 3288604689) (lf 1695798) (lf 3288604689) (lf 3288604689)) (lf 16174686381) (lf 9076798001593970114710) (lf 1007699)) (node (node (lf 144128933447761928) (lf 15301640271) (lf 144128933447761928) (lf 144128933447761928)) (lf 12819325087) (lf 53332555735073) (lf 3195139)) (node (lf 53328528793625) (lf 468414498119122952) (lf 9076870068535266394278) (lf 3162443))) (node (node (node (lf 581639) (lf 1695768) (lf 581639) (lf 581639)) (lf 7315234859) (lf 8855378520966094717072) (lf 9298226494919463764140)) (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (lf 12550824099) (lf 14967070875) (lf 139654554501334)) (node (node (lf 120409073885339) (lf 131955623329876) (lf 120409073885339) (lf 120409073885339)) (lf 1597507) (lf 6913040483) (lf 3244303)) (node (lf 2617548835) (lf 8560262142083443769480) (lf 13282160193960349040712) (lf 3162463))) (node (node (node (lf 86321394720901) (lf 10469629980) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 1744981) (lf 132507192090799)) (node (node (lf 5704425491) (lf 14362894422) (lf 5704425491) (lf 5704425491)) (lf 4228341803) (lf 68725718556701) (lf 2097405)) (node (node (lf 88521223397517) (lf 139653010145376) (lf 88521223397517) (lf 88521223397517)) (lf 46734412128261) (lf 55531981545509) (lf 3326245)) (node (lf 6778363941) (lf 1925315) (lf 8255299691) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 1105999) (lf 1597573) (lf 1597573)) (lf 1035923583015338118) (lf 663631) (lf 62129722466349)) (node (node (lf 1433735) (lf 123156845821996) (lf 1433735) (lf 1433735)) (lf 1369155862660497424) (lf 51682885648454) (lf 508966138500743216)) (node (node (lf 47832447000599) (lf 125357748158536) (lf 47832447000599) (lf 47832447000599)) (lf 1423205655862673436) (lf 140202699612375) (lf 141304359002337)) (node (lf 10805829783) (lf 98531217821735768159698950) (lf 61029942616103) (lf 3309887))) (node (node (node (lf 13221568645) (lf 16912449543) (lf 13221568645) (lf 13221568645)) (lf 102816082665643) (lf 101553310987325458780586000) (lf 132507057823917)) (node (node (lf 9731940489) (lf 15301640246) (lf 9731940489) (lf 9731940489)) (lf 16174686353) (lf 123709622493385) (lf 679987)) (node (node (lf 17593863929864) (lf 16107044943) (lf 17593863929864) (lf 17593863929864)) (lf 140200551866543) (lf 53332622835744) (lf 3285391)) (node (lf 53328528744465) (lf 119310502125765) (lf 9076870067985174806694) (lf 3293515))) (node (node (node (lf 1630343) (lf 15301640216) (lf 1630343) (lf 1630343)) (lf 7315234853) (lf 6107603027) (lf 69826572574827)) (node (node (lf 10403094675) (lf 131953878499386) (lf 10403094675) (lf 10403094675)) (lf 417813) (lf 68725987057755) (lf 8389615675)) (node (node (lf 837756402579759250) (lf 123159664394326) (lf 837756402579759250) (lf 837756402579759250)) (lf 811075) (lf 6913024035) (lf 3178773)) (node (lf 6644129827) (lf 876621) (lf 132506789404873) (lf 3293535))) (node (node (node (lf 112711552868493) (lf 123155772080156) (lf 112711552868493) (lf 112711552868493)) (lf 4228243495) (lf 50583239802948) (lf 140203773485287)) (node (node (lf 46730922074117) (lf 15302418532) (lf 46730922074117) (lf 46730922074117)) (lf 105015911211163) (lf 1826911) (lf 69827243663423)) (node (node (lf 87971467575444) (lf 138553766936676) (lf 87971467575444) (lf 87971467575444)) (lf 97926681115943859833552900) (lf 486445941139456068) (lf 3326247)) (node (lf 15369281699) (lf 5436448837) (lf 15906726115) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 14362001415) (lf 1597587) (lf 1597587)) (lf 1351817) (lf 1712335) (lf 110016824881924623630630988)) (node (node (lf 927837191354318982) (lf 11543707692) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849709) (lf 122610110881991) (lf 141303419347153)) (node (node (lf 84023517546408279781031942) (lf 138551887888456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 69823216705591) (lf 8265145767599913156766) (lf 17249067233)) (node (lf 12819095707) (lf 8486466157489704943750) (lf 61029808136231) (lf 3227973))) (node (node (node (lf 11074183301) (lf 10469212184) (lf 11074183301) (lf 11074183301)) (lf 129205167038635) (lf 123709085556881) (lf 139104127590605)) (node (node (lf 14026940553) (lf 16912449590) (lf 14026940553) (lf 14026940553)) (lf 483379) (lf 123159866671304) (lf 2023603)) (node (node (lf 10404368998033204142098) (lf 16912449615) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1564833) (lf 141302345490641) (lf 3178761)) (node (lf 123705863954589) (lf 128107668906181) (lf 57731273498697) (lf 3227987))) (node (node (node (lf 9739988966106397196292) (lf 16912449560) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 95119232770189) (lf 6107586579) (lf 69826572574767)) (node (node (lf 12013723795) (lf 13422362691) (lf 12013723795) (lf 12013723795)) (lf 34638307680279) (lf 53332555767885) (lf 2072701)) (node (node (lf 18143888236565) (lf 14362280022) (lf 18143888236565) (lf 18143888236565)) (lf 1859779) (lf 15369789603) (lf 3326231)) (node (lf 11476983971) (lf 12175328519692063703106) (lf 16175145189) (lf 3342691))) (node (node (node (lf 918828891648401540) (lf 10469965852) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819243183) (lf 50583239688212) (lf 8855513644349823500462)) (node (node (lf 83418980732527781374738436) (lf 16107724912) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 104466155389082) (lf 53332690001951) (lf 69827176546366)) (node (node (lf 1302559) (lf 138553901154406) (lf 1302559) (lf 1302559)) (lf 125908377215173) (lf 486445941139210276) (lf 3178801)) (node (lf 15369281669) (lf 7315497029) (lf 1071986469458690218) (lf 10470088732)))) (node (node (node (node (lf 1409359877) (lf 15301640199) (lf 1409359877) (lf 1409359877)) (lf 1400875) (lf 1712209) (lf 132507057873125)) (node (node (lf 5435957261) (lf 548918) (lf 5435957261) (lf 5435957261)) (lf 1450157) (lf 8191327264458147414166) (lf 9445818464107209818288)) (node (node (lf 18143619768341) (lf 14362001487) (lf 18143619768341) (lf 18143619768341)) (lf 69823216672799) (lf 1843297) (lf 17248952545)) (node (lf 8191210140627843104918) (lf 57729796874311) (lf 495453140528185382) (lf 3211591))) (node (node (node (lf 1105927) (lf 548888) (lf 1105927) (lf 1105927)) (lf 1053937981860438178) (lf 132505178546321) (lf 9298240007368016167116)) (node (node (lf 1204243) (lf 109963645616186) (lf 1204243) (lf 1204243)) (lf 3691405347) (lf 6376087635) (lf 135255098540210)) (node (node (lf 102815008792731) (lf 117661971955796) (lf 102815008792731) (lf 102815008792731)) (lf 2105521) (lf 1153045214564843680) (lf 3178765)) (node (lf 15100813469) (lf 8560262142083443769540) (lf 66528037642341) (lf 3195229))) (node (node (node (lf 13490069641) (lf 102265050841116) (lf 13490069641) (lf 13490069641)) (lf 8707655931444491223180) (lf 14295916691) (lf 110620845065368920025317422)) (node (node (lf 1220629) (lf 1695939) (lf 1220629) (lf 1220629)) (lf 34088551858198) (lf 53332555702301) (lf 8389501021)) (node (node (lf 6241394717) (lf 126458870415456) (lf 6241394717) (lf 6241394717)) (lf 55531042054213) (lf 8634112179769926238370) (lf 3326235)) (node (lf 1351717) (lf 1925325) (lf 1925227) (lf 3309933))) (node (node (node (lf 647199) (lf 102266124582956) (lf 647199) (lf 647199)) (lf 12819226791) (lf 118761551708356) (lf 62129856946281)) (node (node (lf 116558702747794) (lf 16913031292) (lf 116558702747794) (lf 116558702747794)) (lf 1024059) (lf 105784551419033653416149022) (lf 141304358887647)) (node (node (lf 6375612447) (lf 139654083887216) (lf 6375612447) (lf 6375612447)) (lf 117111747289221) (lf 1062977070778040516) (lf 3195197)) (node (lf 30239724199971) (lf 3984911095072614285324) (lf 62129722712109) (lf 1105974))))) (node (node (node (node (node (lf 1106053) (lf 1597575) (lf 1106053) (lf 1106053)) (lf 11745419427) (lf 13758931085) (lf 62129722662957)) (node (node (lf 1433745) (lf 13892943916) (lf 1433745) (lf 1433745)) (lf 62125695688749) (lf 1761367) (lf 508967238281003056)) (node (node (lf 30238247673875) (lf 116561655005256) (lf 30238247673875) (lf 30238247673875)) (lf 1024045) (lf 140202833862871) (lf 1153061708313116862)) (node (lf 6375858207) (lf 56630687899719) (lf 1062977070777794724) (lf 3211583))) (node (node (node (lf 9463472261) (lf 16107233392) (lf 9463472261) (lf 9463472261)) (lf 10994736881380318609451) (lf 53331750363153) (lf 139104127639725)) (node (node (lf 5436088337) (lf 14227767350) (lf 5436088337) (lf 5436088337)) (lf 132503030833297) (lf 123709622509781) (lf 1007667)) (node (node (lf 17593863946260) (lf 15302516836) (lf 17593863946260) (lf 17593863946260)) (lf 17114325179) (lf 53332622934096) (lf 3227907)) (node (lf 18143888220177) (lf 468418346611163144) (lf 8781695141208057757862) (lf 3195211))) (node (node (node (lf 1122439) (lf 14227767320) (lf 1122439) (lf 1122439)) (lf 3288703013) (lf 8855446076609906966672) (lf 9298240007367613317292)) (node (node (lf 5570224147) (lf 123157785346106) (lf 5570224147) (lf 5570224147)) (lf 12550824083) (lf 14698569883) (lf 8523849851)) (node (node (lf 102815008776339) (lf 14228062292) (lf 102815008776339) (lf 102815008776339)) (lf 565315) (lf 7181475939) (lf 3260687)) (node (lf 6644080675) (lf 8560262142083443753096) (lf 132506789404901) (lf 3211615))) (node (node (node (lf 95117487743109) (lf 13892812828) (lf 95117487743109) (lf 95117487743109)) (lf 3288719399) (lf 51132995625029) (lf 140203907735783)) (node (node (lf 1946361877) (lf 15033172035) (lf 1946361877) (lf 1946361877)) (lf 4228341787) (lf 105180088500219139439820828) (lf 2072812)) (node (node (lf 86322065875085) (lf 126459138850916) (lf 86322065875085) (lf 86322065875085)) (lf 55531042021381) (lf 59930430971941) (lf 3211559)) (node (lf 6778298373) (lf 1925339) (lf 7449960491) (lf 3342703)))) (node (node (node (node (lf 1204359) (lf 1695879) (lf 1204359) (lf 1204359)) (lf 1368229) (lf 647239) (lf 68726792429645)) (node (node (lf 1433759) (lf 125355869110316) (lf 1433759) (lf 1433759)) (lf 1369155862660481040) (lf 51682885648406) (lf 132507192107241)) (node (node (lf 47832446984211) (lf 126457259802696) (lf 47832446984211) (lf 47832446984211)) (lf 1564735) (lf 122610245099679) (lf 17249067261)) (node (lf 12819112095) (lf 127008023060679) (lf 57731273252903) (lf 3350935))) (node (node (node (lf 10000375941) (lf 16912539772) (lf 10000375941) (lf 10000375941)) (lf 129204361732267) (lf 101553901283135817486237712) (lf 139104396091597)) (node (node (lf 10805715085) (lf 15435874358) (lf 10805715085) (lf 10805715085)) (lf 16174686353) (lf 123159866687700) (lf 67076786634802)) (node (node (lf 1269787) (lf 16107823216) (lf 1269787) (lf 1269787)) (lf 140200551866527) (lf 53332488618016) (lf 3293443)) (node (lf 10625473221738958618640) (lf 110514274869385) (lf 1908841) (lf 3342667))) (node (node (node (lf 1122313) (lf 15435874328) (lf 1122313) (lf 1122313)) (lf 3984712917445207425036) (lf 5704933395) (lf 62129856929839)) (node (node (lf 12013707411) (lf 12483231802) (lf 12013707411) (lf 12013707411)) (lf 303125) (lf 53332555816989) (lf 8523833451)) (node (node (lf 981871590655615122) (lf 125358687682646) (lf 981871590655615122) (lf 981871590655615122)) (lf 1614019) (lf 106993846205060452603936802) (lf 3211543)) (node (lf 3615787041520735256611) (lf 745551) (lf 16175145191) (lf 3318163))) (node (node (node (lf 95118293049477) (lf 125354795368476) (lf 95118293049477) (lf 95118293049477)) (lf 7449468967) (lf 50583239802900) (lf 131407411994799)) (node (node (lf 5704458261) (lf 15435874371) (lf 5704458261) (lf 5704458261)) (lf 102816351084699) (lf 53332690034775) (lf 69827243532351)) (node (node (lf 87971467575436) (lf 139653278580836) (lf 87971467575436) (lf 87971467575436)) (lf 117111747322053) (lf 486445941139456036) (lf 3195179)) (node (lf 125905692565667) (lf 6241787981) (lf 15906726059) (lf 196615)))) (node (node (node (node (lf 1597603) (lf 14362402902) (lf 1597603) (lf 1597603)) (lf 1908901) (lf 1695943) (lf 110016382146554406048989228)) (node (node (lf 1187857) (lf 138550008840236) (lf 1187857) (lf 1187857)) (lf 1450159) (lf 135804653084887) (lf 9445818464107210014928)) (node (node (lf 86871553228934) (lf 139651399532616) (lf 86871553228934) (lf 86871553228934)) (lf 69823216705583) (lf 9371954918371161129118) (lf 141304224686305)) (node (lf 14966579355) (lf 1646665) (lf 495453140528414790) (lf 3260741))) (node (node (node (lf 13221666949) (lf 11543085080) (lf 13221666949) (lf 13221666949)) (lf 102816082649251) (lf 132505178579089) (lf 139104127590573)) (node (node (lf 14027071633) (lf 17046683702) (lf 14027071633) (lf 14027071633)) (lf 417827) (lf 1794139) (lf 1859795)) (node (node (lf 10404369013426501156891) (lf 16913129596) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 2105535) (lf 1153045214564909264) (lf 3211529)) (node (lf 15100813471) (lf 119310502109321) (lf 66528037642343) (lf 3277139))) (node (node (node (lf 9740205138888510980100) (lf 17046683672) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 130303739125901) (lf 102157552558725185994768402) (lf 69826438324327)) (node (node (lf 12013756563) (lf 13423370312) (lf 12013756563) (lf 12013756563)) (lf 30239992635415) (lf 68725987057749) (lf 68727732019293)) (node (node (lf 51129505521691) (lf 138552827412566) (lf 51129505521691) (lf 51129505521691)) (lf 1613893) (lf 15772475619) (lf 3195163)) (node (lf 12013854883) (lf 1695949) (lf 15638241481) (lf 3228009))) (node (node (node (lf 253969) (lf 138548935098396) (lf 253969) (lf 253969)) (lf 11745452199) (lf 119311307530437) (lf 9372026984762365821102)) (node (node (lf 117108525670547) (lf 983107) (lf 117108525670547) (lf 117108525670547)) (lf 102816283967642) (lf 69825498701855) (lf 69827176415294)) (node (node (lf 2214846491) (lf 139653412798566) (lf 2214846491) (lf 2214846491)) (lf 117111478853765) (lf 130307497681093) (lf 3211569)) (node (lf 125905692565637) (lf 5167947789) (lf 1941613) (lf 11543085063)))) (node (node (node (node (lf 2483101701) (lf 15301927012) (lf 2483101701) (lf 2483101701)) (lf 25841543503907) (lf 53331750395977) (lf 139104396091627)) (node (node (lf 2214731785) (lf 1597494) (lf 2214731785) (lf 2214731785)) (lf 11879686289) (lf 9076798002144061571222) (lf 9445818464106941382832)) (node (node (lf 13745439023113) (lf 14362992726) (lf 13745439023113) (lf 13745439023113)) (lf 11732412989545260630046) (lf 53332690051153) (lf 1157564759124345056)) (node (lf 1318945) (lf 44535120437257) (lf 135805726941351) (lf 3227975))) (node (node (node (lf 73735) (lf 1597464) (lf 73735) (lf 73735)) (lf 1053944579064422562) (lf 132506252353681) (lf 9298240007368016167084)) (node (node (lf 1543675923) (lf 12482895930) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 6376087579) (lf 17114783975)) (node (node (lf 120407194837147) (lf 123159530176596) (lf 120407194837147) (lf 120407194837147)) (lf 2105505) (lf 9445746397715736690848) (lf 3244301)) (node (lf 15100813457) (lf 7969930299079227113608) (lf 62129454227529) (lf 3244381))) (node (node (node (lf 900799099506311300) (lf 10469531676) (lf 900799099506311300) (lf 900799099506311300)) (lf 1062946280693907596) (lf 14698602707) (lf 110621361574202983892762670)) (node (node (lf 1677893651) (lf 14227767363) (lf 1677893651) (lf 1677893651)) (lf 30239925518358) (lf 68725987057693) (lf 68727664902236)) (node (node (lf 6241361941) (lf 131956428636256) (lf 6241361941) (lf 6241361941)) (lf 46734143692805) (lf 1876069) (lf 3178785)) (node (lf 3020202019) (lf 1794255) (lf 7449976939) (lf 3211631))) (node (node (node (lf 647215) (lf 11543273516) (lf 647215) (lf 647215)) (lf 16040452263) (lf 118761551708308) (lf 62129856946257)) (node (node (lf 116558232961156) (lf 17046683715) (lf 116558232961156) (lf 116558232961156)) (lf 3959791645) (lf 105785658223678075989245982) (lf 140203773386943)) (node (node (lf 2080595991) (lf 16912449656) (lf 2080595991) (lf 2080595991)) (lf 125908377182341) (lf 1062977070778040484) (lf 3244349)) (node (lf 56628540137507) (lf 14027432133) (lf 68726792478821) (lf 12482723847))))))
set_option maxRecDepth 524288 in
private def p2428345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc3c500874b05ba0b6c37a809701de09bc55a8b3508e92d3e2f585ef169e1c0a14dc29b164d2d3e35a82f08f5f0c9c383475189f613e44eb474b8d8e0acc53a830f14020b7437a8ae7012e19540c280810e961d143c787e90f5e1d441ea844d09f211bc0728112969b11a4236429b864e0a6c3898a61027a0bd417986b5058a2bdc3814b4b8e26199c34c4b4985fa226a3afc75f010106be04081af0ebf1d043f5875e968f1b0c4e84b458c5a07cc2c34b43861220d443980ef156a11bc23a81dd0d4a0d5c36f85f70c0621bc2eb85869683194446543bf84320efa59fc715164d2cf618484a385fa217224ec49d0d66128a59dc6c3071e128a59cc30f05fa200441d88cd1136231c45c87ff117e28ac07782b305b60b744698ab508ea1b1c37a8025038a1b7c33f8655145206b455c4b3786421d363a680808e8f1f8c3a34b35838a009455c4b33918e234c27988c4966301a40b54b2f861e2b9c4198a0111a52cb6077883496570c3c1a14b2986122162593c32706852c962e686670d3d2c8e0cf83429643017405d4b1f813e26fa58ec44b08d92c6e1ab858688d31aa4234857095c707ec5714b198bee161a58bc1f3143516060f985510b012c560ee8b138baa161a588c5b70b86243a587c6c3071e15442d184a3161b19244e649ff855227fa585c61d1613154c2bf4b078836105434f4b058d4a11b2581c44b09212c06212868c95b3154456c4aff9002025257ec10309da127a57dc44b150d2be62a885530cf12bde2f8823c95eb07d42bf4af386ba170c4f84af183d608c412c4aef8462076a576c1dd03d607c4503801901ba2bae0a0816c95d31144277848c95cf1b1c37b4ae58fd61c8400247958fd21e52571c30f05b52b86133868695bf03bc07881ae95bb041c09447398fd21ce256dc6df059e29f256cc6bf0cce168a56bc6bf0ab21af256ac4a10946117c28b4ad38906121422c84b295a31ebc1ea4acf8bee1b9a566c2b305bd2b2e359847c95931164254847e958f109c1d34ac58d6e16b2561c0ef02592b061ae8470957f152c2a689a0957b135c2374abb8d4a11ba55cc10b020e26a254cc35d15312ade21283a8956b0b44356846e956713b42524ab1821a0b72557c2a3052602524cdc28b13360202556c1a90a5d2aae3a1808095530e1c553c5450b2d2a960cb8150954718ec5404aa18d5215ba54fc44b08dd2a762e3857e9537109429747a98f520f5254cc5450ad92a5e2908126952b0d742df8574952703c454749f193e215c2548c35d13ed2a3e26c8a8d86ba11d2545c1f30afd2a261ab8474950f03bc2384a85881205ca541c29d04c51eae3e0872d87aa1cb43d54a8180e2098a53fc3790b0529f6351856e94f708d41304a678aa2172c5334a79884a0e9a53bc5510d860e3c2e485a894eb010402182de8e9b1d1c3f1878a81eb001407a87210fd61d32539c1f703de0062538c37b08f929be22d848294db15441ba85c90b0529ae0fa837f0b0529a622d847c94cf07b42bf4a658c3a154c2be4a638bb21a82530c2af053602523d2c43d01291c8e39187a507a9297e35784670ad929762a2856e94b71fb43924a5988561a3252bc3950ba20e4252ac2f3098a1c22529c5eb0cee0a0413d82f094a3177c2f1856c949f065c2628516949b112c2474a4b874a028c1d04a498d5a11c2523c6a70ded0a6633582990d3d291618a82dc946708b45194a4385fa20ea520c3750af928fe3288684947b1c3c3714a3b871e129251cc7a707a928de09e819c946b226c17c887a946704f404a4a3184620bda517c45908fd28061918a00944713cc37b418f85e60bdc0c78a22945b1adc23f4a2b86520cac04a4a2989ae14ba513c30f05e5289616382c50031288e13c809494431b042504a1f8aa215f250ec6370afd286e2a88582943318a42bf4a17880a1ba250ac6670e05284e1c786c309412846334869a941f1ac42bf4a0d86122152505c3750b0528260f58291040e086a503c2b305a128162a285b30ae1280e184894894030c9404a49ff852e02524fec32705e527ee31886e293f3116c23f49f7889611c24fac62d054a10e438e86a093e71d3c3abc7ed0ead27c6354847093df0a74155889293db18dc37149eb853a27a60f985d70435279e26c84748edf1fb43b748e191c200624f2c813123602524f1c45d01b5278645d88010031277e155869e93bb065c0a749db862a1bda4ecc6530c96275e04083d50e8627563f687a688ef1adc23b858293a7116425049d18aa2172c2d240d38326034c08b49cf89e614aa4e6c4ed0de5272e22c849e939317dc37149c78c5a0a9c13180b30d41271622c849a9387112c272846e9383013c09549bf8102015c3a087eb0e6926f62cc86ab05bd26ee3d1873381021ccc3a549b985fa22f24dbc4df0a5526d60ea820c93670a941a149b1836e06fc04a49af86ae11c24d6c26304be074411f49ab88c61af24d4c00501021c943f687428e530014393c7290e4d269e22f84a4934b18a437149a386c6268600283d50e4e1fa43d4499f887e0ab434f4731800a1ccc39840b5816a086a4cec2a10d31266e3a087eb0ee92666176825e932f06f41a1499587ca00624c9c10d0921264610086530b31263e24786ad05b9263621084dd0a5d262e1ba847c9313261c4b385b712d1261e2de85b312e1261645685bd1161) (ReplayFast.packedGroup 6 0x1b5409f8b5908de11d45ab85f70c1217ec225844d06ae21bc3a583d50b0e0d0c3d385cb0e3e1fb4438851d0f8e194427e86f2827f0acc5c886c701de281c184886510be1fcc26b86dd10da1c9418d813f0b5e16dc2e185bd10e2218c437819d10d612ac3a7419d821a27dc0938129004a2c7a09fc31b0d8e0acc432885f0fe606745bf886f0c92193432886f1063e21c43d385cb0aa21fb43a18081027e218c510886b144b1b0c1c785a29443112c50dc10d091d22ee184885b106a04ec43980ef140e07744308465164e1c5443684d7157a2d0c23a84490d4a112c25a886306ae2d5c5c3886b084a21bc2fb86c10a4e161c2768b34827703bc50381dd05660c241dd8879172204ec5ac84750bee0d5c2b58b1310dd04ee36382b310ca217c3f984d710da1c7409d83428e9f29dc5b78b0e8e8f1d1c040474d800a296c3a743bb8e262c9a18fc4d1171909563a6831e82770c3c55882db15ce2dc437a40d181a22294159884501de236420582fd1182281c09d89230832105429e871512762e4438e892f03ba237423286d50e4a0c3c18d825500de28941dd823116e600621ddc8dd16d10956497880b08160f841eb824102de05cc13181410bee18f407f8029006e09545bf865112560ee62e58a1a84ab105c20a85af0b860f04482413b83ba105c46e841909ae2af423a84490d4a112c1ab8b87123e17dc2b5825b04c6249c118806f003205040b680cb094a1ac42c240d184aa2d2412a8a2107720bf415983430e2a29d45aa8b910e3a2e4c28e84650daa22e445f883b01de281c0ee83bb00e201a40378725063604ec324864d0ca2232c06888bb0c061b7446484750b962c6a45dc0ef140e077445f88b905662e443638a7516b2134427083d50f4e1fb43a18081027e22f42e888bb13ab15442bf40d18a3a0acc5c888b9117e20ec0778a070e4a0c6c03780690d8e29d423285f704ae2d6426884e107aa1e9c3f68743010204fc45e8233012a034445dc8c90b7a0672068c5d111762d9c28280d08467082c141419d94be1aa42b28a86827f170c21480530d1a0294561413b917e22e4363851d0482119437984ed02762dfc30485fb0dba11bc54f844d09fa0f544ea87c6827722ec2d785c30b6e16f445e88cb119203441f48b6704b604ec117823302da025400c80cb0339034641d813f02da03fc06884c8827f22ec0a1813f003202545048209009e29dc094810d11891c9607786c7056629d416d82dd0dea2b9c55881c5020e09bc328820516e21d9c23a87ed004a0f963928004877722fc120816f02e6098c12c80cd0bee17bc07f800b005208fc132808f04ee054410d83db0b5e18f45bf85cb16810ee623283b914560cac194806902de05cc066815101fe0f9c00581f116e90ee618786d5066e0f945c0807100d20acc16d8b5503f62b9c276853b0a7a11141dc83bb13d2086c0ee8b83140d0f96159846505b62d5436386f515ce13b429d853d087212c424382fd082619241598b9114ea147445c883b117a03bc5038b7108ea2d641ae85f716f90956510846516c20d0c38a871d07ca227c519825516f50f96159846516c2090436a8a7515da0d541a783d9002a0f9400688db107e240447a80ff01de2e440b9816d140e01a409e81dd012a0994116825b0bee18f45c28b7f0b5e160a5c2c6490ca20a0c10588f096ff1a1c3428b398152266a510c4650daa2e1459c834305fa22ec41d88c701de135c5b58abd08ea077422486a508960d5c5c388c50bee15ac540826304b62324034806f0276161c0b685d50b96175c07f871f096a0e4c0658a2096732e145bf833716712dfe2328a2b06560ca4034816f02e60bf406e80cd118e2dac0a880ff03ba0f9c0058b75847e096259cc30f16aa2dfc36386f50bee19245ba806905fa17dc41d88c701de135c5b58475167215ac5becb7d0d312dfe5c48b7e970b11945b08b9708ca227c41c88ab146603bc5c24b9788ca2bb400a800d11d220fc07f84d701de05cc0b68b5308de01a409e81dd012a08b4352825b0bee2e1a576caed14652e563638b8696c32d845004b8d89c20f5209dc13b171a02525c9c2fd11992e4618e82dd030a2b9a539c0dd140d04ee09f813b07d200645398b8f8466096a5c6c22f04560fa40a18018971705f42934b8989ae0bf45ac88d2970f135c36f4b8583ba2daa5c1c2fd11a6233446486030b7a2d642358574970305bc0b98b75032a0334198815104f20f6c1f383e304b229cc31e4b7f85fa231a5bec5d511912dd60b7825f032a09e41984b6b89ae2ad2519cb7516d628ca5b0c06916c22dee0b9816f006a050407f4721800a07a439087eb0ec52de62b786ab05a12dde2838439095614da519ca3302e605bc12c8145028217bc07f83e90052100405d4b7584b6098c118806f003228945b9c14105e52dc613781c509a2138427e87c90f8e1fa43f687690f4e0f5432b8204852b0a9c14a809496df040c0fd82de96db08c4178425580de09545b44b6b80de095c5b4ca2505e128ce0b78a3304b10a7e14f809496cf18e431283e88e4f04d400287270eb12d961ea865d0f4e1fb43ef4b6383ba281a5b0c16f16bf0bb412c4b5d89da126a57fc8c115fd2d6e11a82f08cc7198c3814b598d8e1b7a5abc6030dbd2d5617e88d296a703bc55a4b518c5a161a59ac5cb0726126a3a5c6c70566)) (q (ReplayFast.packedGroup 6 0x1ca43b88228980306ac2974b898d1a2e242158aaa97ff2f845ef464f87ca1ca4555864f0f512ff65e182bb11392fee265852a97f31c3c38d896497ef1034209868a97eb0fbc1f6847497e718dc4b44bf186a60d5435e4bef800a1e0a5f6cad10e461cc43c88beb858224041b54be9881a10442964be787ea11d25f2c70f12712f8e21084d50a4d2f8623783f308e12f7e39687c109d11eee5e687410e8e1eec3e584fd089627dc23783f309d12f761f2876697b71c6c38c895e97b305742374bd7979a13f25eac34b068e11c25e9c70f0e3225f25e8c89912de2f3e31b86e686331b4c3af8319024d2f3622684b908dd2f2e22684cb098313c42604bc98896113c3a6c74d02290c66369818506312f1e3a08aab0f220f94227846f08e20fcc1b5475f82f605f437b41b18ebe06c25e2c41308221bca5e1c34b069a1aba5e0c6d309ee0c625c4c68d0d0e10845c443178da60c5c5dfc6550de92ef632485a4977718143d44bb98d7612925dbc7a307192ed600580fe976719443794bb1819a03fa5d7c41d0a592eb62fc85470add2eae22684cb08dd2ea632685f90d0d0c6618c86f6974f0dc42e4857c974b188c37348e1801a23825aac00d16a900fe020803f02512e465c8870297470e1432485a29743229400b800d002a200a5cfc0e909b211ba5cec6d314452e6e3698b829733168c2d4827f0ced2e5e26584d515a12e463248686971b109c20f8b7e971319343de4b85870a0e825c1c6510de92e06397879f07152d6e0068b5a966b003459a4b7f89e213dc4eb4ac5958a12925bec44f020e03225bdc887112618bc5b2c00d16c92dd600a87e296e7113c2374b718c0e2a525b4c42113ad2d9e276838509391dce002877304492d9600a80170fad27ce062813513e6044a5b0c6b709352d6e00b801513c12d5600b80150fd1238600b88e096871f2c27e4b41897e1c9a59ac017002a204a4ddc40f13760e3258fc6bf0cda168a4d4c06904b10d161a287cf13512c6e1bf80390c7a098a589c2a50e3a0d0a587c2c716b6005257cc2c716e52bde22e847c95e7127424f86c307252bb616382c507c52afe15b82b90e512ae653d825f080e120a53dc4050905297e47282f29473016405d429385260a8c47c49e38d6a0bca4dac4f109e62b4439687450e6224062a486ae91fb0b1c4f148f99402025409e82f491eb0b1417b48f18d76120a476c2b305b923a615982da8b4f169c35885aa91cb052c1f148e1802a1fd246ec6bb058a236e1a7848291af08b411887d30129227e019807291032b9439487630f52183c0f4429b8e260a6a00cc8270031206e40d889e90c320bc440483f8fe220fa409c82b10c1200e3fe88028feb204c47047ed902e1fb23f5c8230fd51fa63fa87e88fc7207c3f147db90661f6a3ebc7f90fad1f5640487d4900f105c4da43e9901e0fa23e7c80d0f9d1e3e01e878e86a301341a84345900a0d123a5c04b0e950e5620b83948723105c1c84393882e0e4a3e9c80f0fa50e36207838c8717103c1c54389881e0e221c6c34907190e2e1a4838a87130d241c443e9900e0fa200bc01707d1003600683e8802b00541f4401991ea006244fc8e90031220647e8018907f20fc00c486191f20062401c89f00311fb647280188fd723c400c47e990c200623f1c8ed00311f6e48080188faf220400c47d591ae00623e9c8dd00311f3e46d80188f1f200c00c43e387c600621a8c35100310d161a2801886a70d4c00c43d987b200621a7c34f00310d561aa80188f0b1e3c3c247798f1e1de23b6c78f0ed91d963c787648ebb1e3c3ae47558f1e1d5239dc78f0e750f563e783d481031f3c04040058f9e00123ccc7cf0f311f363e787cc8f431f3c3d0472b8fc61caa3cbc7e30f2d115e3f484568f8b1fa43eb47698fd21da23cfc7e90f3d1eb63f687ac8f7b1fb451c43e58fda0f923dcc7ed0fb51ede3f687bc8f271fb43c9477d8fda1df23a0c7eb0e811ed63f587c48a9f1f542a747ad8fa6153a22bc7b508ad1d263dc84568e8b1edc22b43d58f5a0f52040c74901011d063a080808e5f1d1404040058e5e0012395c72b00090eee2e48b0e85370eec14d4a5d80822ae252dc0ef15e5295e2098b6494a70d3455f4a4f8836294a4dfc03f137d0eee15283ba8b03172c2c04a4588b61322519c62714f527d62d98a5c936b0d4452b48bb857629123d3c5d313e9080e0218202840b010c10244578696115a2a7c34d0a9d10be206842e86d70d1c1b5465d8826197232fc4130cbd13fe20884fe89fb104427e436d868e0db21b4c34706d1015e01f805680ab00fc02a438d808a0e321c5c04507150e260228388885b1034216411580820452089c04102251d3e20d8af887030d3c1c0405f808e017a222c4150889110e20a8442888f10542234441882a110208bc049022d046e024811a8e9709dc4da4675883619d2106c04b0419145e20c851687070d3c1c14677883619da2aec3550ab9146e20c851a8a2b106428a4519883214621cac35107290e461a883908cf3106c33c439386a20e4a08cc04902311d0e13d8af68277106452740d38092034a068c0d102762cf2392c6510a8a166218fc8cb0b7622f20cec7150a0e14ea09dc0d1027604fe184886682770344184885b11760acc18480d110f22e443638835027621cc0778a0703ba219442f87f30482) (ReplayFast.packedGroup 6 0x61c39749b18d7e28524d3c1e10e5120062e38a1e8c9f06e432747a78cc2155c2d2431f85422a020b0c16111a2233c18f88cb0b6e16cc46688c9085b1c644d2431f82c2234418f820b04121e9c464820f0aa216bc4678a190afe32242c186370c4618d46478a6d06ae0de443e88c313c20c14231885d0dca050c38d870f099219dc51288c50a3227dc04281b308591e9e46888cf0b7a23343d2c7190dc90c7e0b088d10dca16bc18f442d81ba316218fc71b0e1e1c6446388d3119a0c7c4628b33113620ec0868cf10d4a123a18fc8cf0b8616f4628416182c2233446785bd119216dc465831f060e21f40f98a6d11860a742a885af1852160c3128357085a082c104823f04b2233c4608801167a0344034864f83660252216c1f314da230c53b88c515f620ea0b0c31f0b5e233c32788c90b66232c0b082ab119e230440087a5085a231c3d38431087a26c446989a7118a1b0c1c78a250b4e1adc2ab820b16b60254287849b094a12a40c680d1118526c635f871314561c0a4d3c6c709e6269a3d3c2ab085a231c34f869b0e2617dc4698c4316b21b1c46187a7118a2ccc4d3c83b19e6226a3d3ca250952156466347a58556233c40086490cc219a433388d30d8e1bcc37a84ed061e1e943d3871d16661b0c1c7833f01a2230c25489c48f4f13b446988c110021a841a185f70c6626c45ac8b5b118e2ccc26b86c3071e117c24d84a911851e9627686670cd2198446088010d2210c421c843d06862d6c5998095031a1b0c1c789a68c9f0c7c2d7864f05560c1c43e862d03e61e945a8825b0be209ec33c823f0e26075435083b313d11e96155862d03e61a6c5a8825b07661d2c10d464f919e2304400855102c20a943d3862d118e29044618b3d01a2135c0cf81b3037214bc04a841d142110b638e84390d3d0c7e2d788cf117a0c7c2e085c3119223340ab8161860e21f20abc5510c5a2a2a09ccb2503361e9204cc0e9140e07841598c850b7a296c0ab8ae50e561cd43d8875b19fe11bc23a844d06c615ac04c81a9034e0684216864f0d090266096812700ae042c04c813902c133fe074815d09a604b460a805719fb0284051868c82af03a4227810716fa11bc0ab812699f700841b64ad98b8e2b6267cc5070e221c020cdc6670d7e1c040cd870299ef028c04f852c99eb176434f4cf3821a33c6247849318c61ab41c2864905be07ec2ca85a7119533be043805e99db0e1c2494ceb821a04ac0bd8ab099d3066408b4ce7854a18b42be857f0d4207dc1ff838099cb04341c384910d5a0b7a671c4d70a553386356849099bf16a466ec1fb11d1336e2a8855504193366359848099af02fc1f24cd581f20e0a669c2230bd133461ba8586998f137c42e8cc7090a11fc1bb845d13c1333e32a864d13ad333622580ef1579332e21285b9147d33260f8806f04c609642f7823e998f03dc07c89e0998b06a44db4cc388922af2660c359074132fe2dc8387074d32f62d88651154d1c962d88724955319445544cbb87162ba265cc6a30dbd32de1ab856c996b02f41f24c7d8c6a1b9a52dc5c306ba296c0f08a870d52113463e4cb38942126c0cc80cb022d32c621283a0995f18ec3734cad822e032c23f4cab8ca22e0c35185969953007c096473d8e821cf40314ca7884a14b264fc6cf193d3296225848c977717e45dd4ca388b211f2650c65117061be43678b7e993f1b444eb4c9d8d52165a64dc5570d79326636886f296d310ac5b44c97850a1a2a64ac38509252a3e3528c62820303a454740fd81fa00240804c9393222972648c1a9024d323e46086230c6a2d6a646c5510b51322e08184ed15e5322645e85c3063e23342a88a18990f1aec23f4c81890615ec3734a198baa286213bc277190132160f382d09907007c1684b6d858a2db2640c1d5047931fe36988d098fb30542b64c7b821a049a63cc3890f3e1ea263bc5f9134131d60c6811698e711f4638c47f006e0e0a637c6a70de931b62288453134131ae11d81da98d30af415f83e498cf0da43c9873698cb0dd42c186b70901318e27986f2974712345d186f298c315b4354846c98bf03bc2374c5d885606b45144c5b8bc61aba4ecc68d0d0e10ac21089d8973b0c545ce431386260c443974c5980ea05ca62bc90b071e253262ac44f08e1314e1c283a698a3232453b88bc989f13b4573490182f2061429542c185822402161c2c3189b113c3574c4b8a8e15b260bc2bb0216305a624c7a90a921ca2623c7f310be275a622c2a501a12efe3de8c07177e275a621c71d0e26231c5ca88d298830aec61e4c3f862a1bd261ec31505d5185e30b8c3b87aa1f7261cc6590de91eae32686f489cf1eac2734c3789c230d630486de9867029c3464c31881a10442934c2f86960d1c2364c2d94ea1fea615c40d08261a12614c5510b9215fa613c8850fee21fc4eb4c25924a23ac40e89d69847117c35e4c21835a307e029812c94771b0c51d4c1d8c96165a60dc2bb05b930662aa8584982f0c4c16e410581c204140934c158c0a17e42b58ad10e62113c0708470982724dc00b800d002a2182470c91b11c12dd66078b74982318c431d8c0c981f18a431a8c0d925e005c006801500312dd64b489270c5e005c0068b7497e718c45f94c0b912618a44474c0990e618a44374c07863a0c6c5554c05834a300e0c181268453))) (q (q (ReplayFast.packedGroup 6 0x248c0b784df16a937566ea88c09bb324ac6ebc5cf0c8d375617e89369ba71c6c0de853c9ba30c9c6e7c70f0e0d34562db8d151276194400588a50dca0cdc19f86e70bee1a1c5b6808907ae221c03a817301ba37361238a069a2b1c3c68a4dcb87b637260a28db29b8f10943424dc5928203bc4264dc389ae33ca6e0c44b132536fe35582da96bb32f45d9838516b92bf657e86f69b7b30bc07283e495df03bc4294a3184122bba13ac27516d90a7e12f82590bee07742b7427d92d625e4301897e84eb004413e82751462065414f4dbb8d8e288a518c23111e926a63128dba8ab70acc558427d846200440058a31058a07ac57889a900e2005c2ad88f504fa065404a4dbb8c72005a6dcc6030ae936de1b7847c9b6b0ddc07c84809b6705b40b880af00e936c618a82da946305145768a309b5f1adc22d85850afe175c1c04dad862e2f045c4899b035a02840964c8f81de321464782d09b5703845b9467f8cfe19542978527035a2dfa6d4c6d109e21bcc33f85269b4f2e9437386351741366e19382f09b070c8c17a499993320cd46c18a351b06226c6bc82fd1169360e3fe88a51332193c0d98a611b0621ec19f86e51b35367634f84010d3136362418ad30ba634fa6c1c22d05ea05140b28da704bd26666ce82a51af222d46c1899911661ff406888a71b5201c40378dab02da23746c64dab80de03dc0b3880304620bd26d4c17301f203dc57888029333360c6ce82a50ffa2294500806902de26640a28da78c6618845d04da584f209626c6c1451b1a2e826d1c30f15cd36862e08d9f86ba33c26cec87b0f4a366e18388b49b3305140b74d9789ae11d26cac2ab0685364e03782629b231bdc13886f29b1f0c8c11c82f09b1b2be4178823b1005362e10b86989b1308b412c4d87828a0bca6c2c5ef05e101960dc806502e5360e3d28b49116936062798c630a5614b432684cd16d135fe315861d18252bbe162855903d62bba5dec1fb177935f63198621182535ee0a281708beb08d431086610be9354e0a284c89a7f1adc2be49b5978626d258dc37d16352b1e0298ac698f30d2463c4bc986962f225bec0e116f9297e0078a5e98d7156c6354d2f809601342d34647882e106c2d3463f8c7e0f7432349b5882226d25f6c34717d92f1e5ea8bc6977f2f145df47bb88221eea5fbc6c31a5d27665fb89d894232fa45084b1b80662c6a667c3471a7d2e362088b8c9907104c6674b69881a2da23c7c0f319051d462088750868b1e3c1a24b7f88222dfa684c1f51aa531e62088c7882af171c0ab4a5b868e296a664c00b199104e6385813898db0d2c6364bc980822f22623c865188d2e3e2e58d08955316c4554431f8c660c7a5bec2bf16f9237616388dc953318945c745b58b6a2a6269bc5d71a6d347e3898d1e99f31b0467c4a9d8aa22a72635c2c518d52f2e3688bca974f15445d349bb808a26ea5bdcc1116f5200631488009823189c6084c0f8c46303a605cbf3181535e638c89fa963f155c58f4b65910e2d925adc8c116b52cd64998b34913f101c44f4807809a201a1cac04d07290e4e0268392971f07bc5c74d778d6200cc01885849aeb05cc0b6806f02821f6a6b1c93b001a358a6b9c44d089e1cc460ec7a315a20e2460e4d71856635be07782d09adb08d417b4d6b860e260a693cd27130535a60868c909acf10942dc83a09acb0d840f385709ac724ec00b80150fb535864a3845912a9357e2a285b50add357631386e89a430c8c17b81d10479297e0a582c7002600241f38a5f1a420bda6adc323047935662dc83871939355e05380a50d11327664e84909aab0c244bf4d538bae0de469b8d2b0b0d354607c88129a9f09ec12c4d4d8bee32da63cc4f309e231e26a5c5d70af932362e58c8c96af1b1c5ab49af8a861aa44d78582991f07846474391809a0e4268bc1e50c0e345a682c5b90ca234126a4c559041216926a3c45d09053516213852c9a8705040b84d41884e0ea269fc35b06c2268269ec6c70de534ee1bf8a6b01f234e635b84829a6f016c1bc83c09a6b0bf417c88969a670c244394d31861221c2697c38f144a2c3424d4d2d8ca2318a695c401088d34a618388909a4f0c1c44c4d25871e0f0a691c3151735348613c823c9a3f0ca433587029a3b180c68b4d1b980e2aac68cc4f70ded345e2a285b10add345620d84190e01344e2f586789a232a3c2474d0f8a8a16c42cc43b18b4a0ec42d64d0d81d601440964d0b81e2039c4234d098aa207d40f683510b512d564338b549a0f1a943794d05870e13cc2cb86a30de5340e49986230c6a2cd22d5c6c30ba20e3c2d5427d84f209f40ed4a3d8c6e28f2611c6c11845340620c841b0d821c02164c0170591118e23180cd099133fe00a800d01f50b2600a800d07d20b245f84cf395761b7a678c471198f1aa42b64c8f8ad63054226847099131aac2b74b338612234459988c7119e1ffc45c88bf1076039c0d4812711360acc3728a07020e0434642870f0e320784395872911a6233404c898d18b21ea42a38c4898b3133c628c4f10a5531263d487450d9e1aba621c4250a4d30a62a38c4894331afc50c4b3395f60c244684afb8e361b92572c15b02be14ba545c4cf09e2149a50ac35d13e104e60cd86bf142a2984194813894b72b943c88368943319cc1948702942309a4297852b0152) (ReplayFast.packedGroup 6 0x118422c814f1ba612d2049c1fb114a024c20c841b041a1d2c0eb870905e2376449d413f85fa3474166893b1182229409f82b31bca1ad46cd832715f2376c3d789231016102c42288ed05be09b41f088d701ba04a40938c05013e2cda1f0c0c30daa19ec407809101120f841eb863d060e221c14e8b6091af203c04880891a6e235c6ea4d37859a24ec36086b30f5e360448d8417082a34dc1bf84b309013476166893b1bca1afc49580c303ba37c468e89269bb7211417e82cd127637943608de91149340606f80eb0e611ebe166893b0e2a2114166893b0f5e230445282bb0832106c383830f1562340448f4d81859a24ec6c08845059a24ec360891f05fa23043d78715199a248a6c0c2fd1bc9265e20b841b132d0b361668d811235265e2a885cb0b450b361668417012210644cb8ddb120a37cc4958def123e1164656ccad0939376e20b84150bae376a4cbc2cd018619ec37586d5132e1c7c25384ad123e24146f78df312550b36061867b0dd61b544cb871f1266203c1f0841508320f5c31e830706120bf4443886711820a740de853901a2246c25384ad123e24146f7892b1462377403782cd1bf303dc5754df7853a03426fac603170d265e4cb8d8192661b1c06188d9101e202c42288a501de0c241838867110e30dc14e80d1033e06f4093892302162e1c62e8bab144f17ec5df499792661b1c06188d91016102c48d8997123e289c4938845114a360425384a91246241421285c31be624ac3288a3f17662e0c345860b0c1217ec27b84f10636266c3d48053035a1e541d48d0d06d9360645282b308b2105c20c849d0936040c06988bb05ba230459cc30f13c5289e45280c3126616f43018997123e1164363880b08160c1c17e88c1144e24ac328854517061a143438991063a2ce2513c4170122106436184a50206034c08b88ed01aa289a4cbc6c70186236440583070612221c433829d108a229408688ed061e0c7418d8343132e067c6c089229be715442e58a6b0c8e22940fd82090fa60c2417e88e910ce23041878af89be307cc6ea4def8186194449985b70d8e0e1c6ac859d17060b644524ded813e0ea26f5c387091937a6086891e9bcf00cc2414de587c20f7c1eb8b5b0832106c19387089a4334841794ac5882e106420d8ac49bc7106420d830f062a373c49d415b82be056c2954bd982b62f626afc6a5176524be22e8352842315240e740c388361054108892f01860aac34d4b6184c601bc46b48fd96c216b2061c5af126608444978415083617542e785d90556249c49589050d3a1c4c38e87191276248c49b854507be0f841eb8de31236030c1838d6505fa221c5ad8d5f06122d5447e82cd1b2707c46c948fd87ae0f7c1f0830916aa0bf45ad891b0a8a2364405840b017a050447e81031bca0b440f083e50e521cac6f384cd09b631242798cec9bcf1b1c405840b16b2183c2ff89b515ce3644295852702f6029c5554de5856622926afc3df07c20f5c47a82cd01ee0c245aa48f583e200bc13142cd901e024404487d311ae07ac12d40c381861b741678d5e81871b1c2a288d91016102c5ac860f0bfe0bf46b282cd059e1abc50280c3136a2b9c6c8852b0a4e05ec053839911ea301c2cd81ff07c9378e26b835d151a0b3c5024dd9918236c615d8db09baf122c2cd4b07866e0bca47ac80b08160952322c35d0ae90846499892f0c8a2c1c1ef8c111afa084431689271bae24ac2d98545054217dc1f0841507ae106c4fa81dd04b215b41ab8dd90d3e176448285b512360bf418482cb16b62d543d7806f127623d436386af1bbf112424148f581ee059c47a87d29bb307744978b0705420844349821b009e18b44938dd7125616cc2fb85450ada009445288d9081607841678dd904021c744918845025204b40d68a5c842324bc10881fb114a37662fb892f07be2c1c6088d7d0c5a249c389893b0d8e1b7c38e892309ae13341eb83e106122d5417e8b5b0d26191415988e905be0c3c18d82f50282377c2a386af018e378c6ec8749021a21126f1c417082a27d42b78573125617041ab8a31120a0f0402d87d29bbf0f5c1ef83e1125e2c1c6088d7d0c5a249c2fb830916aa0bf45ad864505ea050415986c70dbe136c26b84cd11b2202c2058ad11bb227d4168892b14ae02fc51886f30fa6006c4da4dd991b2202c0f081e70e62041c4224b07925e2c1c44387191bbd2c1e6ec892f0423084c1088b069bb3221c6ec8ddf860e24da6edc375077937664978dd712560f7c1f08ddb16e9191649783df07c219146088b7b16ea09dc6ec8ddb8bee24cc0f289f48c8b24dc3228dd5860e221a322c92f1baa24dc2fb83df07c20f5c118825304ae191458387130e3a24ec49186c7170e246c1848dde8c8b24dc4978dd50c8a17dc129862d0d2622942d789270a8a095c46c880b08161ebc49d86c70bb2241449982b30d5e27d42da856d1aca1b7c0f082cf06b6376c25d819f108a049c083810d08ae1cac62447af8832106c3d74de1857e041c16f4645925e24ac6f08645124d37861f0862d0b8e09dc3234645926e24ac4978dd50bee0f841eb855f0c8a08c412982570b9e106c20a869f0e2624ec36383df07c20f5c36f871d12462e1c26f891b1bbf2d5419f8ddd82de05cc0a080f90fa52b163618ac49bb70f7c1f0841508320f5c1a1853d05da)) (q (ReplayFast.packedGroup 6 0x34144354c7198e2328a553c5b3154d396e0e282049cb3194437c4e5781e6321262ac0e518a9395620984110df1394e0f8821a9ca307cc507429185223622727c4f318852bf657e88ec9917322c37b4bc391f61b1c5e1419585e2065417b4e4d96ca2e944474e4b858a1af2211cb690cba295c3f384230e6523f6509838f11f930ee1f88c3a86f30de42c34e258ca23892724cc83193e1bd2723c6f90dee1b446414b7381ca2dca0cac195029d26ae16389aa9c8b0b1c0a08d6d0029390e133826b18de0b6a47ec1030d860b8416e81fb0d4e291c37a84ed0c9223f261dcc3b0c313906020804305c138fe019838291af235c1c54e3d8d8e30dc64140db858e036a71dc363163a38e61fc85749c6f05140b64e19814a386271acb8d074138ce3b482049c6319240fd85a69c5f223c1ae88829c5b1abc37685989c57165437c4e2986ba281206dc46101b5389e0f887da9c4b16643518bb29abf357c2474e2386ea175c1e14e2195ea0e042be4e1f88921232682c87110e634144314e1d8306123a70dc3750ba60ef270cc0a90a592fee2788bfa84070f943b3820291b70d4c46d4e1786920d2c47184f30919385663185910d5d384e1c388629c23010402284929663003c0a08b310129024626c80909a8b2ccc46447c3835635121e9c7c30fce13ac1e9865c9c1f04dc06447a18f421daa706c4f319492e062078b80969b0d745a68a8c9c17364452b86f29c13116c6a9402b805600e41e04e0783c20f9206dc14101b5380e70187049bf7003400b8dfa87571c2c1d540b98c5202e2702c43d1649380e28980949c0314343844a1786fe07dc2c2499d8b9e2672400c8950c66188459a40b98aa2171c4008a250d2e1a6450b80b9088537fe0fa81ed102528760f98a1c9bfb18e43128b349bf7005441f4b61801a005400b87e295b302e434c43ab95b218a4400839107562d826f9c30f0c9213b43834df18a1a1c120cec4a7037a0672403c5ad100e16926f7c5c3074137a60f087309aa303dc6a84de58cda155c2d64de38c4e2cd26eec95705fa23126edc9491bb30bf44614dc78c92170c6e34dd58c7608f25b3c10316cd374e17e88ca9b9f0c144484db78c4616121d6c47f075a120a6d6c70b0dc936066c089690b8224426c0c5c30b7a243269bccf90b05349622c84a91b6d34761c683a09a2b0bec43b4d11801a005400b87ec9a1300540068017103533fe217852699f30dfc1bd83e9002a005c1a74ce9802a005c00687ea99ab1c3c3724cad901625fa60ec37b0c72161a600c66719f12d8633385cd0d2d2cbe1bb8484961f005c3ea4ad58e162692562c049009a1282557c183025529861ab83a89457199c2d24a0186fe1fa24ffcce9093526f629784b909fd17d622c85f4811302244ff49a9811226a213ac08904e9265e0448cfe85930224164464f8112193a09cc08902710036044800c802b022400a493b81122c3a49bc089155d0a4e044829291f3022447c40178112005a499c08914550a6e044829a92570224597429581120a52493c08915a9248e0448a60831f02240c7491f8112280204ac08901290dce02d83731a49246e3138d62920b0b1456b48d980e2096401a8172918303e41be8484914b0be4467488786ae1212433c1f1043600b40148484908b11f401b847e90170bf446747d38aa22e945cc47af84f619da323c0cf058a200a2fac4a91315106e22f8d528833067c09344179816225c316897a882b155c2fa440b86ea12121f0c94f0c6e222a1efc52b07de14b2166cc0b0dcd02260448932827f2b3c34240d58b720e1c0868c9c81870e1c6b3409988563002044c089027e24dc049c3370dc9024622580f108dd022609f893701121acc049893b108a035438d8091123e2294362810d05660b7c0fd86470b9617441664091908a022445280c3012624ec361892b0ca216dc243813f126e035438d89230d662364405840b0dce17dc3438a3f084210944828091123603bc5d58a07048e221c6d68bcf124e151404c8c1d07af1e141864091882e024420c84a91959035609f86e5126d024e09f89370832106c6e740898f5e2304048808901a6045c06a82f2811322943d78de5127604fc49b8093082e106c044892b132e2b1432385ad0ba21adc57d82cd920a247c42280c307ae248c259842509e614b451081a9123611fc23e8cd510cd022604987af1182379449d8b61114a211406185b70ca226f410081ff0112247c6ac82cd124613cc68842cd914a1ebc6f2893b027e24dc20584150832374c43388ed01ce0c745038129024e027c00f89be81132114452813f126e030c33d88d91016105c1ef80910112106424383e1093a129409782cd08c211641cb84ab029e246c68a8b7d0fa6006c6848731124e1e8c1c48cbc96c32114452813f126e030c33d88d91016105c1ef8091011210640868107123e0f8424e84a5158a0b34230892b072e12ac0a786511a2a1f4c00d8d09124e32f4687838903fe235e39887a28f5f024c452813f126e030c20c841b0576378c4228ab105ba247c0818ac512561c245cd893a812707ec45288450f5e2304049891f101f04345664093882e106420d809307c2034c16684a50ba21adc51247af827e24dc15d8de305b50f8620b809108320bcc35d82c7022e1292166c13f126e105c1ef8091082a1064069849d094a) (ReplayFast.packedGroup 6 0x3062371c7190dc5235e247848d0212235a670c5bb070e338264dc6bf193517862f086ae997332e42b74e698b7a03bc5a981e703c23a941b18b731cd10de62eb8378954b13145524f5996f61b8a773c14502e23b9c0378aec82270b7c16d818302250efe1df83bc98eb032c63a4d15967a34527abc3e9002e003400a834f06a611f2645c315191530fe3698c3e9eab03e41bf84849ea713b46764f5180a606b40954f4f91d2042c1904f4d81de2a327a5c0e71ad1125624a83909e93065c1794df3813e06c2670c10d19c232746f984929e8f1a9455e4d93848227bc6c94f4589e628827a1c6c90bfe1b7a7a0c2f10cea1c0a79fc43d0d3d3b3613a8836925f1544536898b14d607b44974dbf89e6124a66bc37f15a51cfe13a807100d201bc48f88db11ba361c49d473d8782107434543f78c963b32031ca0700460acc182806305120a1c1fb820511d20b7c66b8c0687ef1d9c3b583e5010202fc18e88ec80c7093c343868d07ee195404e80630e7a1cfc18e8769040a36fa79ec91f1b093cee327822d1b0534e669c85849e7316f46dc4c6f895a06f46374f3781d235a279ac23b05e13cce5e986e494571afc5154f3189261bc464e4f2f8c72189400a4d6d819a033c6b64f2d87b60f9c3204f2b84da2cda794c4a719453c9e2258f2509f21ea44d0879f021e0e2c2484f2588962934246810f11ad3c8e247848d02222e02790c6f30df209a464f4e8b8baa3a2a5a6c35d0b8227c407280f3040e2d3278fc7eb0b661f8a78ec18511d92abe0bd8aae91fb116425488fc9e370fcc2b64f198c561a8278bc10d12ad00ee037803b163608d412c4b098c4a2c2226fc4df15353c5630189409bc718ec6f14f138bb207cc1ba8b509e2313b42494ecf99f23b3a559cab3194d3c3e35984829acf0d241a388d51ace23ba4d3c1e7134d3c3644d88c51dae2ac2785c6270dcd353e00f8056840f1354265846b040d33266648d4f0e0536960e581c50add33260378da51991353e0378d4f19913c2619682f104f61c225bdcc1116f6187c4494ea581de3a92783c55b1169270e07489c29e0b10f45314e7189aa39c276bc2b3056a226a607c45f0a1a3b5a5bacc0f16ea187c4b44f038a221c125bbc71116ed3c062db85989dff103c2088ca4950b2a143734efd995e3ac233ac5f104f619d2758c3e91d613bee226846e9d6300547584ec9832e131428a4437880228e2153c437054e3b2277cc4111df1300e0bd8c029de33bc43574ef5923a3bd26fecdfd11293be62078ca512392c864918b2093bb13144ee4ef7802208dc04a4ef591c620544eb4ef38be209da778c1cb05bd06060768180844f13b45104211844e0842777c0a115853bb65e286c71269081e614857083b7081c0ed4eeb84de1bd2774c6dd08e93b9e0b8816d00d2063a3ddc6f50dee09bc3dd4381880e0e02772c2750fd53b4e1b88ed29dc7000c102464586ba170432282cf19e13b860078007107d3b7e16d82dd040207fc52e4d4b8bee352a6a3c3751056175c69d8edf03da35446a388da9dbf0dd423b8a0b090615546a84edd878e00a407d40c581be03140934edb8bde0bda76cc2bb15613b5e2528ed581a61322769c62b0b0d3b4671f84829d9f18ac2be4ecd8a96165a670c10d19c13b2e07c81729d9318cc3504ec781ee03e440d4c8b8da6322c45d4ec59c7e1212670cce115613b0e23f847d108a03dc1a74e3188a2123a637ce3f02e50b860868c6f1c620b82760ce3f0706101412e4ebf80720d3a75ec1df13413aee07b80f9107d011602280430b353ae645c86d317f93ade1a3834d11d616f42b84eb582821faa759c5f303b21572637cc6f15613ac6006801717e13abe10280dd1d5b0714503436582f21d7c35382dc83030d9423a417f830205fc52382dc88e70d8c3028472943b172c50e4d73889635ca6dec0f31b7919162e086448f6730c43d94e499caa392233fc64d0cfd2ffe3638bfe8847104c2114c3b881a30ea614c34d185135d613a8d7486e717441b94daf87b636ba5c0c04517012c5e2e58b169c031b047004de58d7e379220bc55f082d35f63188d7c9aff18a46bf4e3f880e38fa50ec55114393aae7268c7d111d3aa64378bcf10b13a9e2fb868698d331a416e49d58b9627525ffc6cf0da21a945ff4e9f84ea3a7a752cc8f19e11f363e682049d4718d45b24b0f802a00345874ea18c762e8274fc16d02e6050403780189d3b07241024e9b868e0d342b64e998fa213f2663c7170dc911ce663847287df0fbc5ef4e978b5a0e142484e958bee27d2749c349069a165a748c0cd05e507460e882f0977b36c45de86f49d1f178c52b4e8d804a11d21c0c03307013a2e31686a08f9b1f343b54bff97fe2aea10fc21f049d3a264f3812d00423a1267fc27b0cf11ece3998b7f0f6633fa743c26d0b313a1623a852f025a028c5fa839f085e015c39d87b29d071dfc18649a383c2268a740c367157d39fe67b812a9cfb2afc22b86ae9cf707ec73cc04f043539de39487bf09d139d6313823504b539ce32685e89ce30d8c23a4e6f81de2f52736c45f09da354a735c4d5084214ba734cbab1341399e1f2873700ad2f260f08bc895132a242c34e658da213c437b4e6386960d1c46f8a87107938e61f98e389cc307ac104821a9b6f154c6db4ded9bda14b272fc5c114a1397639887489a0b)))) (q (q (q (ReplayFast.packedGroup 6 0x1cfc1ba88f105fa232c69488231bf206e4327891f045a0bc239fc98712ea04144a180fd0a3a0c1c4488dd310461cfc6a1827519ae1faa4c3c0fd020a250c5e78891130e21c45d28c7d1eb633a46d981451ee9261e5e78dce8cff3d6c6e44105820a21c4411884f01de19fc465898712ea135c67983070bee224414e8f711bed261e33f88cb020a21c407e8ba518fa1b94674833f1c6d19fe17c82fd1c0e2242082cdcf0612381a07ec98701fa25cc0fb81051d6a26244c3894310462f3c4ba8df705fa28cc4654105930e03f40828977130e250c06e867f12a2112c55e8cd512e919fe0828977130e25cc4a18eb510460a7433f8a331bee2c9c38789748cff0a744bb86c101ba232c15a82fd05a225d40ee870f0dd23574664863b01fe33a42868462820b261c4a180dd03ee25c45d58eb5125223bc41081050cfe39ac5138c051c0e259c45782b3109e3df60968c8f0d1a1a147bdc0a119053de649488ef10422eb44f887a906ce2afc1684e07979e25d2602c9871d6a07dc4b88943020a19fc5138e6b180a03745d588ef104210ac28f8c83157611d45b98e070de93dde4d38bac9c0f25d44a180dd125223bc4108bcf12ce0d9c4578c97940e381c6034a27928607dc4b88e6b01ba2eac477882109ae33cc5148a27115d19fe6028105130e250c4b980dd03ee25c45d58eb511de208c410819f0a46213c0d6867f01a238f464b467f930e250c6028521109e2d4c0d48b731d6a0904477882112ea19fc1718bcf061a259c772c9a70efd19fe42781ad130e250c0fb897101ba301429084750a4604145d58eb5048224a4477882111960c5c4cd8b890d160fd433f4c05820a261c4a180dd03ee25c45d5892911de20845f18c051dca06b44274ee599061bcc7908abb0a4a1a2a602c1f712e2261c4a1810501ba2eac49488ef104214ac29684d7085625d45678f76820b261c4a1897301ba07dc4b88bab1d6a24a44778823104205d45e084f7126e232c5f18ee510e228cc42780d1034a30144ba81050dee291c5e786cf05a2259c7b2c9a70f513b9626c8f649d6b261c4a181f712e2037449488ef1042224475a8ee5060e25d43878977159e1e3c4274d6d840a23a23c7cbab0f1e35b47bb8f7b0caa320c5c484d51ef13dee34286870a3e3de61238ab49eef2f8c75e4d6d80f235b275ecc831e421a1a3c7cbab034a13dc6028e6b025a041437b8a470d9e0b443c78ebc9dcb22447728f7585f2232a772c97303ee26244c38eb511220c1c4ba8ba50dce18d46748a5f060a21c407f802f067e366275ac891060e3dea6b6c28917112d7e07e8a33019a04f40b380ff126e00d45af83429467058c79d4987909e261c465846501ba0bec17e887112ea03e407b8cd50fd625dc0fb8971062e1b4c0e182b505a223bc41088af062a36c445d89db173a1bd4102810709e219343b3876d0e920f9435781e70a9d261e4c3889114662c4618389749467213c4c3889101ba25cc37385f7162206a443880f901ee1fac16288af0566281c51981e505ba259c1878ba50c6a361c6744b11930e224442780dd12e61b9c2fb8127115e28ce0fb8971140e043412381e512a2259c2fa890f16222c024c3c9871ada3ad407d49879d6a21c423280dd003600d4017884f061225d45e786e50dce28cc2fb863b19d212dc4b381a903ee25c449488ef10421c3c4b98977130e049c5bc898d03c20a7412c821d05963da461489a10d9e3b927b4c107115d3b96357856d018e296c7398cce9adb3ad4438884f0352033416380dd03ee25c44778823104227f46b68977061225d437382f30c7622bc187891f19d2025c0938a45021613b41ef8e469d6b03e407b8ee49bf309d40b68ecb1d69367e48f8095027a0bca0fbcf751ef2208c7ba82ab1b3e232c0fb890f1ed20d0c14d8d13123d367e7ba8f7683ef3dd47bf8f7512e607dc2e0892911de2084171884f1efa21c46fc894301de0d745a68a8d1b3e315412689a709ae3a0a6fcc6e51bf234a44ba4f7d9eea0c247bdc6e512e93da64278f750a3a3dec7b48f7d1eff232c7bbc2fd05f23dda7bec8231eea0aac3728975060e22446fc8f71128617dc0778dc29ef7208c7ba864f1ef321c418483051eef25d44fd88909c071b044998e029bf30aac4118df91ee23cec3198621028a33a27bac71312ee1c644ba86c712e619ec41182fd06120c1c4658871112209d47ba87eb1b2607c403785f705222e1c3278ecb12853dd61838891061221c417e88cb1046050457c8f3b06460c946fb8b3101ee250a689c43d010e176434f8d131e0907de4b381f7085a25d20fbc82306120c1c17e88711122232c13a81f71ee701a4037891f15f21faa0fbc8230c5a0a947b8827504c607dc3f5814102d603dc4a180d112e53dc63278f3b045a059412f4f6f8e161b827b6c5d314813dae36584cd0dbd276e36989da944f1b1c2158a269ed3021c04781c09e1314547844c39887212b470d4aad8216049c601817d131d068608581a1024d1ed657d895c873f1364074812d024e279c5d58abb0a562ab41cf80a3021600841f6836b0f221ed43a0872309fe0c6c61c4f678d821c0a7b2c1a30a552ab626c8aac9ec70d5c2ba4f6192ea0c1c18482fd112221c446581bd1bf309d47658df90fd53b2e0378eca9ebf1c6c3744f5d9e7605ba7adcba506fe29bc00649a99352) (ReplayFast.packedGroup 6 0x43415982df03fe156c136804d008e264c247838709ea13bc40487871c46207c4bbc0eb190925d60088007001e206c77082c912ce1f6c3fe855b021a0acc16f826d061e020c046808b11222794402880d007a1afc4ba8667104e25dc352848f09da13d427787050e1e20bc17e86c9166e2da40d6852e92ef0044003800f10363b8416489670fb6121c041808d011622444f287fd0ab60c3c4ba8667104e1afc026804b1bca27e428a83e90e0a1c3c41786df0c06207c1bd848492eb1afc026804b145a16b24b3c7fd0ab6043415982df04da201401e84f31b7e0c744e78527091e06b4352845118c619242ca882308462e04697864d0732397c41385c7103d22460088ee105921b360778a9e85931ff40088ee1000e003c40d8891102e259c06e897505921acc23f86cc92eb205c4b9c55b0ff90b260088007001e206c77087fd1122205c4b380dd059227e4366c7f509ae288441784f30be31b9438787da85930044003800f10363b84448881712ce037404182c90be21b340b986e708120fa431380748d9b0044003800f01ce1fa22f8c011000e003c40d87fd1dc2224440b810d12ce0374045851505921b3418785f1105d1b3618787fd01160044003800f13c2054445d87db0e0a1c3c417830302da1fa2164c7fd00223b84448808b0a2a0c3c003800f1036205c4b380dd021a02340418805101a00f40cf81c1025600744b989e102a20aec45d82df0fb61c14387882f02e2135c26d84cd0d9a2794242847f080e112416486af0bba072c06f89a092e7022c28a830f102e0044003800f10361ff42f8882f19aa1b94419871909e636fc18e831b104e33dc6af8ca7170117c6046808b010601340258011000e003c26b89e5145a121423f86bb08920bc4247851f09e61f6c4938709104e19d432485f10b5233e42d7881f0c061a12493c7130e0922460268049093a13b40088007001e206c3fe808d0116020c4b887f509ae20bc4938ac50d821b94419813b0e32276c4138aff167222424b8c04d0092127427687fd011a022c04189d319461b0c3608357017e20cc09d89db15fe2ce45738891148e1bdc37c882f104e0b6c35186e70b1a17dc314856d103d259e3fe8011000e003c0868aad0252049c04f8521091e263c356845305be09b4503801f038a0d12493c08b009a01243598cd5124d2576510810d152d254608581a5024d250e66a882e925302fc2db8826921f16b441148ef934e207a465c45b07d122be04680110dce0bc46c38d851baa0fa2448c6c30d8202fc72c88328f0f1ff4402803d06421e243c387290eae037c0838e0e833b01340248ab1102e129c0ce849d189e20ca438cf0d1075016602c8e528f6b033455240fd8e061c1407e874305e20bd416389dc81fb004c16289dd05e502fe3da80fd128602fc7b0895c83ef02241a140fd8f6a25d44b980bf12ba208c1848871037a07dc44880fd067a03420fbc7b5162103f605f895d0f6a25d41848871037a0bf44658465104603f40fb484f81de0d747748da090432ad423a8efb16e6079c4d147b5817e1ed23f5c56508ce1aba239c607199107de0b98b5f1eb905f6550848e820b027c1d340fd84ea208c7b940bf92e602fc4278acf12e902fe2398943109e25d40be81f7020a26243f5896701fa23bc410890f0aea15bc1ab80230d521524241845912a233544bb84f3091e02fc07a810d115d243e167817c909f05f416781f7020a26244b8896702fa180c7b58929104236e465c856f0046136c61480df109d05f6239894303ee25c408289890fd621c44b380fd02fa180c4b38823060e0bf45bc8891119607746fc864f1e760594148417d92ea289c239894302fa07dc082898912ce03f4567890f06ae29bc47884830d6631dc4488cc983ca2de263bcf0b1df9243e0fb8971125223bc4108575189615b40f281e703c21a8c354890f084a0ea43468685014209ac5bf8ca70ebe266a487c8ef1042243c564895109e6235c427417d88e6250c0fb8971020a26243f5887112ce03f4494882310420fac21086050d1a1a14135817d09b638e41f9897503ca2244373862719d23b9c4fc88cb19aa25dc5e0899b014238641d484f3121e12a44a8417d820a259c0fb89710c0a2624210868d0d0a09ac1e68473128603f449488210a4e14bc0be80a50e661f9c32f84f312a226ec22c8a2f090612a41ab83a1121d11ce0fb8971020a26244b38cc918ee13542394c77820a259c0fb898912e22b6c4ba8a271992335c0f081e7175624a447788211a5233c462a8c769a531fac438897503ba04144b381e511220a7455181f7131203f44b8892911de208c410856b0aca1b9c3138ce91dce232c42786d3062e2f041618a11171206b47774cd783ee25c45d589f106c63de2664c0ef109d3016567856e95b7135c3018adb130d2af60f88290930f135c3018cf28fd707dc082898912ce0c244ba87eb1286261c513ccd512ed28463978f7713ad261e0fb8971125223bc410884f01e2136423786ad15762dcc0d48b531cd2269c5d4864d14221bd23f5c0fd020a259c0fb8989061225d44b889291042213c07381a9024e26345678b790dca1b9c0f281e70e1e22444bb86270c763da462c8ce918521cfe65b8a6e834710945458e4f09e6137429687c30346320c790868a820b261c4ba8d31130e25d4082894301fa)) (q (ReplayFast.packedGroup 6 0xb9e3fe80111dc2281c083801d102e203401e8007001e0c3c16c82e7068a1cbc18d87db076a209c3898d94876b012c2de85b7103e29dc41143458b5e07740258047100a00f44d3881f043629dc155892885cf0c3c3fe8011140e007440b8007001e206c0258805101a00f418f883305ce0c6c411872f14ee23ba18fc31f0096011c0088007001e1c4c3878827105e261c183881f13d61f5a18fc3431ece0a14155829d0c92209c3fc824d0d0d0b9e1cb81dd0ffa2014406803d10660c6c399872f0f46269c1c4881f0b36175c4d7413b8ffa00447708061023a281c0ee8121000e003c40d81a90fd2067c00e8817019202340458083009a012422c84a9101204ec25286c30d8202fc41985bb05ce0c3c18a848915fd0b9e0d687fd100a20344748edf004a0ea41d285231c5504ee00e8817019212a440487fd00223b84030811d140e07740908107000e003c40d81a90fd206940d6819f0096011c24b813b05ce086c14282ab053a209c3fc84250b860c46126868c85cf1ff447481c5100a203401e85af05ce207c6428edf0e62208c3d185cf071a29e441342e78b5e1ff4026804b100a203464680bf1dbe00941d485d5084a209a09dc0c9003a205c24b84a9101211643fe80111dc2281c0ee8107000e003c40d808d0116020c18782d9027609a418d831104e21f6c57f8cd50a1a20bc18387d705ce366c35c831f103e01340258047100a00f414e8c8d0686096c10d80bf0e2617dc2d788271ed6276218fc7fd140e0774026804b008e157c14e834304361bf438985ad0bb50b9e3fe8a0703ba08d41f4807102de0bbc35e82e7103e170414e831f15023a9c41342e78a86154460e80bf0b5e166209dc30f03ba1ff4046808b01062014406803d000e1cbc1da89a71066224409d8517103e0c5423d83db15fe05bc17982f500ea1ae412b858480c3001c007801110363b840d487e9034a06b40cf801d102e1ff4064808d0116020c0268805101a00f402482dd05be0c3c13687470e8202043c087630ed60b9c40484b508b20d140918051140e07740e28e5b076a20cc45d8aff09121294276813b0a2e0bd41f384b702de08f40308241061a07a469e865713ae107c26d835b0c1e0ff2244c011000e003c35a88af05e2361c41783070fae0a7411a834307d20c7c38f43b5901a00f41da43458022001c007881b1dc21ff416e82df05ce007413680c9096a205c22c81a90fd206940d6819f009a203401e80490252037407580df068a07fc41186c3094a22441dac6eb19aa25c459b42e78022001c007881b1dc206b40d2826d003a205c064839709521fd4406803d0e821cd43a387610ffa2b7c0948d4f140d00763fe80111dc20324003800f1036203401e8487021a12cc17387db003a03745568127035a3354159855b105e0b7c17e8f2a803b0044003800f0ffa206c77080c9090e12cc17384af021a007424783b5025606b427a87fd021a25cc244878b05bd122615987fc876b00443fe8ee1076a156a218c38b0f4208121dac011000e003c40d87fd1dc204340648487096612bc00e848f09de13b44c982e70fb611941cb830f076a208c1c586bf0f3a1e7c38487930c92199c4138397009a012c402880d0ba232342d4881f0a8616f45dd89750ada1a141f68368876b0044003800f10361ff4770810d0192121c25984af003a123c27a84ed13260b9c3ed83b50862207c4ba8acd0a8a0c3c1cb87fd101a09b41698595137e1abc0d680a1014614bc34588270bb212241ab856d0bee1b5c7b7882e8913013402383c11e1e1c1434887088863004477087fd021a032424384b3095e001c007881b003a264c1da848f09ea0e5c0268047101a0dd4244826d0b2a25d42eb89bf0782028439e88271b1a120c30e84311195122656687fc876b1ff42c78acc803b1ff40088007001e206c17387db021a11243568ab105be1e1c27a84890f1606b4093812b003a0284051852f076a02fc0ff89cf1e3e289e1ba8482939f1aa4224880d007a3274241835706ea207c528856d07f231b21dac0c9009a012c35f83b5191a1924333881f104e268e2de868a8f172034136803d0e8e1e2c0088007001e1f6c1908cd512e30bf441747878ffa1ab4558810d05be09b422884530d5211240088007001e206c17387db072e124c3c381ff12ce25c41a2897501d604a24bac7fd003a007c5034971900a00f46018aaf003a399a4b3c1ad1cfd1e1e1368397019201340258805101a208c1c586bf0f461e7c3b683b50cce209c1028c8d038a207c2de8bbb0add0ed669783b509050b9e3fe810d09e636fc24786ad0d4a0b7c63185950c92208c2e88d2e819303243c342c985fa2782064c0dd05921ff40088ee1000e003c406803d01fe0acc50389670dd625c440b810d155a156c16f8129024e09b40e2809f003e2cdc1a282e708a603224b8c6c112e9259e16480111dc2001c007881b1066259c4b888168f0f0b240088ee1000e003c40d804d00921e1c40b849d09da14ac0cf81a90fd225d4360889092eb013400880070092003c4e984a10fea112462f4891827605b23c3c083011a022c44889e500223b843fe810d0592001c007881b0566156c16f826d12ce1f6c4ba80bf03fe3d2c66a882f05fa1e1c22989a3030e069429549a3900a203401e8b37064206b43c481270256007439447878ffa) (ReplayFast.packedGroup 6 0x2fa40bc5891e81203651580be901316246b34807968e02fa402cbbd017d0b8617080be8ffb352405f47f99d2e02fa3f8ca1d017d0ee61dc80be8fa7398405f47a78b1234123d0c9d1017d02e605c80be8f1f381405f478b933a02fa1d5c3ab017d1e1e60080be8ec72c5c05f4761900e02fa1b9c373017d1d2e59d80be8e7b241405f46d78fa602fa20ac415017d1b1651d80be8d8728c405f46bf97ee02fa2d5c5ab017d0ec61d880be8d23323405f4679971e02fa339ca19017d055e0ab80be8cdf337c05f466d944a02fa334c9b1017d199e5cc80be8cc3287c05f462f8f4e02fa2f8ca9d017d066e0cd80be827304e405f45db974602fa2e8cc57017d173e5d380be8b9b2d2c05f45cb963e02fa119c233017d16062c080be8b932c9405f43bb877602fa2e3cad7017d16b653380be8b5329b405f45a794ee02fa2d2ca13017d082e10580be8b43168405f4209841202fa1c7c38f017d168e33480be8b3f19cc05f459b8cda02fa2c7c661017d157633780be8ab3156405f45578d7e02fa2a8c6c3017d13be2e780be895f172c05f44898ba202fa222c5c9017d101e2e680be87d316243a5420d8b1208321dac5ad017d0e562d380be8727169405f43458b5202fa0fcc5a3017d06762c489888277199c05f40c98b3e02fa046c5890ab9022e2ab80be8107154405f404d8b120e52025c5890cf1011e2c485da807b16241c9401d8b8e02fa008c5890d89003e1938f66800f20ac00e8011000e003c01e87e906122bec417403d8ffa0acc00e80c90106023404581f913ca2bec41780111dc206740de800f000e0c1c3eb830f05ce1c54419831b063a054c28e833d0096129c40b810d007a0374023823505e223c463781f30c4a096a01ec80d007a049c6f98128809700740648083011a022c0fc89e515f620bc3fe81bd001e004400383070fae0acc770819d061e0b9c38a88330d8e2c4c413813b140e07741a283b5046a19dc025816f04c605141f48401080a14e4794851a80970134025816700e2278c1f48e091b0e13b435c8bb3121d0ed612c816705e90d160de804708fe08d435d82f085cf0a741a141f983f21194007800701fd07e600e81bd01921ff40088007001e1fc40778a0703ba07e438d82e7105d0c7e2688efa83f31ff43f880ef140e077400e81bd01920b8c0088007001e07e4173c30702da05cc3eb812f028a01c45be83e9046a0b9c14e825a85cf1774402880d007a17dc3128cf3103e13842688f6483f306f40a987fd0106001c41786e902da05cc204812f00ea2df418f413b80220374003800f02761fa477081bd02da05140b987fd010612145178407102e0fa403a855b046a0c3c64382f08277039c3f840c98022001c00789e1003a0bf4064871b105d03260088007001e278417e86e5105d0186201844480930cdc178404782e605b4038814507d100763fe82b3003a205c3fe80111dc20324003800f1036018409d87f5096a0e5c0778ac3024e281c083801f05ce12bc02384d703f1011e27680ef0ffa01340238805101a01242978c5f08ea107405184490d520d5c51d83c1017e16bc76f86f105b216620fcc82f0ffa0e5c56180ef140e049c08384af003e042c5d5804b008e2014406803d0022001c00784d50a3e07e43eb8d79104e0ed47be89eb103d07e637581dd011a2014406803d049a077c4d08489068a1774413867703f112be00f87fd100a00f4671852b13b633dc26c831f0ff2077c733431f905e201401e8241179e0c34772881e85cf03bc0088007001e1f6c17384ed19c6250a173c8170022001c00787db0d82013402482e7094a330c41742e78022001c00785f083f3012c28f8a3f0b56208a09dc01d102e0324254880908b201843fe8011000e003c40d813b0dce17dc25788270c62187c31786290ff20fa440f838303ca29cc537413b82760184003800f0022206c41783090fd2007440b80c90952202422c808d0116020c17e830715fe1f5c0fc85f71ed60a7417384af104e18cc1f48e0909da14ac1ef86db063d12be0268049194e13b425286c30d8202fc665883285cf202440b84590022001c007881b009a012431082350c4a209c12c8ec1194e13b42528ad30d6a059c76d41f98022001c007881b003a205c06484a91012022c041808d15fe0b9c26d84cd0db60c7c14e81f8863f022c041808d15fe12a440487fd009a012c402880d007a382427684970a1a24ac29688331b0e109c5738d3d1b221ae418e864913ae16b432b80be85cf14ac54d84ed104e382415281f99502096c11a83e88277007440b80c909521ff422c81dd140e037409d882f001e004400381dd0ffa0c1c3eb8a0701ba007440b80c909522b4c0fc81f31c7d07e63fe80111dc2077450380dd000e003c07387e902e20c1c3eb801d102e03242548ad303e60d5c0458083011a1ff40ee82fd15fe003c0088007060e1f5c50380dd1012116440f83830b82281479c89ef0ae2208c55c85430d860bbc35e413b8022001c5698c81070632bc0fc406180223b84030811d000e003c40d81a5035a067c00e88170ffa03240258047100a203401e8a0703ba04ec3fa84b505ce0d142448827095e086c199829d063e1fe4419824d0f1d12be3fe8805101a17442eb80bf103e395c76f44898096011c2ec82ab04350d1602580470b5e0ed410d82ab104d))) (q (q (ReplayFast.packedGroup 6 0x25c1e08d2b088e100c54143ef81de258450381dd12c6239c49085c30c8a256c3f883b9111a0d5c1828247125e2a1c23a868d0c9a11341f7433d927e212c0778961140e07741598bdb17f220644738921067a086c51284af0912256c4858c8f1b4128962d7893f109603bc50382b31032239c4908651125e22345128c8f179e256a512c88d0ca216bc159881911ce2484343868501522f3c4ad85451cae26444f5cedf063a266a497c24d048e1a1a494c10d1175243e182886c904f0c9c07e45c784160252129cc5501e630a20edc2751426006407b8e9e832b0b1411b81da80730b1419e833705e202ec77b402d805a2334046803912f6209c4bd85c70076006422e8253032a190c17b82f3045a0c9419a830910e603dc598419588ba29ec07b8d328027004c11882750329209e184830710e609d4449408d919a00b401c85c70076293c4be8929125e157c35b854312f21b944a1803b0bee27ac00c808d017a094c17b82f311620c3c487895310a2209c47489111b0215b46ad892d104a304412b84b7148a27fc276887301ce1bdc50381c50d9e333a129c01911ca033412949eb83b20122497c96917e62dd42aa8a5f003124a6016897d119a00e42e3803b125e302c5f98b7514be00644a1851d12520c144398d871c120c9428c492991620acc49688f30c7e24a40f1830510e6361c187891f012e3b7c4284929940e0374494497589e614742ad810d06360c74249848f12ce2e042248397096611f2497c851007624b44798975048224bc187891f012e22c4159855b12ee254c76f863e92eb25e44a188510abe17dc449864103ca10144fa863f12a613cc4588971940e043406e8ddf091d24be01d82f311262dec5b688e4921f209447984f311da04444748a230df207ec35186a50da21b3c137848d070a16541ca842314ae16bc78d85268b8f00ec4be85f707ce17b44588d8513d60c3c04b85c716ea2dec4a1897903ca27d431f895309e623a451186f90d461a94137856f0b823c8a31fc4590aa21af22e3c97b00763b6c2f783e70b8e050469945c792f600ec00c8975032900ee16282c7003100e6497803b07ce00e45bd85c70c7e243a4a1cbdb0dc918fe07c81f68b8f0f9c01c8b7b16ea17dc1ab837703ca24442ba85c112f100e62e3837f007200cc31f829d04b1171e4bd89710b8e07de478806513d500ee497897d0076250c0fb897b12e303e469941f783ee23c41784943923e14cc43980f900c900ee37283370dca2f6c17882f50d76211401d887312e2250c42881a918b125c617886bb05ea120c53d837f007200cc6068641029224dc12c492f92fa24bc4b883db08122dec48786e501f20cfc0b949718bde303422d897110e603e46f38d7a92e317bc606845b108a12dc45886e517b625e400d85f7125a209447989431eb6120c4b4835706ee24446c0856d0d46152442880e70352049c096810700a6325c52e8eeb11d1250e45889790daa006c2fb892d104a23cc06e885103520c1420b8c0b140e35a4448812d03c2254c08384a9122236040298c9714ba23a413786f50d461b3c667856c925f171c07c85ef03ee25ec03288f1123e361c606840902e6193c116894283ef0dfc202863c805b2334193892f03ee1c3c38a897b005a25c417986bb058a0b1c00c8d330bde03e453d8c0d0c86095c6bd4007800e311250fc007146528760038d9e9433001c7014a13800e3dc24ffc0071eb902fe00380be93d7001c79e49e5800e3b9a4eac0071e7527460038c8a939f001c75f49b7800e37da4d8c0071d8526760038b2091b7001c46d464f800e193a09cc007027126660038bf091cb001c4724995800e2bb249bc007126d237600388dc869f001c1a74355800e0d521f1c00707c5264e003899486a7001c1a94293800e0a4a1ecc00707b123e600388f89313001c57940d1800e0342499c00712650a6e003829a852b001c14a4923800e248a0c7c007031d247e003891e812b001c04a49718bde25ec19382ef0b8e2be46c3813d181a10144b8801912eb09d44a14971800e0c9c6c380f900ca025424186b308b23c222e3c8730a670c244bd402d8e1e25ec1938d9b05ea1ad435d82c5058e006401687090bd634cc01dc1450a6500b66cd82c7058a006419382f5032e277407c88f1000e03e41bf8039005a18fc49b803a8113001c04441f7925e0c9c5a781f71b360bd435a86bb058a0b1c382801913ba1314299c0f904a729ec60641f7864e07dc38387050cea155a0fbc007064e24bc4b88b4f098a065c606840504a62bdc24289dd02c607da129c007064e25c40cb82530a6607da129c327125e25c426284ed05de257c76486c108b2003c40b827b04a6171c3a14253800e3044129897b0686067c32789b710e525c6003832713c60bcc38182c50dca1d0c4bd82571eba34ca497c007128a0c9c2fb892f10e62be466a897b12e22db400c806f1eba04f449b897312be135c5c386a518be21424b9c1bd167d25c64bd8943860e224a497c30919aa25ea494c3db00163724487c30510e52416104839491fb3c544a2474d80821d32477c85b133222c2465c4f70ebe14aa457c4a9093522460738c908fdb04343f644a193fe1282419c66b06521c1a2c4c5891a2520be2c48cfe9057162475946758b1219d205fc92f017d209e47e80be9047275405f481f9936) (ReplayFast.packedGroup 6 0x22fa4a6c603117f3d7c49a478783e6208a3b2c0b900c60e5c0f4892d09de1d9449c813b0e22267c3c38391072a082c0cd80948ecb24b405c8063198e3bb205cc93101721d9449682ab0f7f3bb472a8be90e320c3c59147658f3617dc3738eec817324c4207840d0eca0d5c05c8def125902e649c89310a3a07a43df85c1124a02e449a815712c91efe3b28357081e10341d047659272147449881e90eca249425787630cc222142fb879b125a02e418389348f37170c61547659262104c20685c10eca24b434285f70c061b9c49a476597d2067c208840d0a4e24e40ae886519aa2582385c5c106ba0e82370c4d7186107a60f489308c53043424941e987921044207840d129a1aac35485450a9a24944b18939117e018c31489030b7637ac48e83a1074e00840f4893515aa24b4370836d0f2a1efc1e783c9082210342938be902ba13aa0f4c02106ae0f24208840d0a4e135c48c836d08b21e6c241876501ba0b4418381e88c5322fc0318411081a18a448c870b126a135c293470b8c522464370892d12c624e4385895a8dc322fc0318963082610342db8c310d0a135c2fb893517ca1b82314c94d0a8a24942a18413081a0dd4314892d0b6e352c34246299eda18a4316893512cb0c1c44248bf92c624e438a894d0a8a22fc44283070dca24d245fc925053a28f449a830905fa21944b988be92c725343518bc492b725342a289a5124925364ad89250b6625324adc95b125a16dc4a6495b929a16ec481895b085a3bb24adc93912c6256c48c8b771df1258e49c87131086018c208840d0a5a067c0d489a510ca258649a829b12bf0bf445f495b987217d4026494d881e104c2cb491b8dce32bc48d493f883e136c2974805862a2012490cc031a31231e7b286168ea31bd4379831b0ea10a4e1498258911b06cc32789371b111e3e7828e950f1d21b668f8a18903715441c78cb280c7206c436830900c5206e49088c7103624fc4b0481b911a09d432789d50282059455e881a927f018c4468275053a034449f8ec715d63b2c40d494383e618b42ea825b04f61a62490c2fd00c5098611a862504c1239e3898d1f11ce03f2487c6490769242e2eb8a7e8d7f122435f488d911a0c1c03148e78c9e0a6a455c23b1325212e6118cf8903315541aa480d803a020c406447786ea319423b84828f9b020c35e4251852624dc128813d13fd02e638580b8845304ec380421389de0e520f5c4a90b49018e4b1821303d6018c3738961111a250c33d845b07ce0f6c3208229060a0be4372886d118e2fe43878e0911560acc33f80dd1d8e0b442aa82c51c9624bc6c38651064a154428c467f87b619fa30fc9331e060252114c5af0b6e170c041890b14160dd40f6881914dd018e0f5888d0426258c45589610dca2fe45ed80631a120fac114895b06f61f3431a861f10333b1c487461f89062b4c2eb8d3e8453212c2328961103207942de88210c0e281c1ab802301ba037c569856f072e152452d406391560acc425881911ce24842ee894d0c3e257c4ad81e50b7a208430382f912ee0b442e8856f01be1524114806292bf188c2578660929b345c4a6461f8c3e257c1ab8821129b2e944ad482183ca16f430385748c3f13bc38c82ab0c3e163c34c47cd8c6a07b460c41eb92c6258442586e517f207ac43688ab1096039c6bc895f04822064473892105661f342db8651140e2f3c373895b0bee079c2e886870d0a02a44f547cd8566212c073881911ce24843f8895b0b7a281c0f381e10dce17dc2e883ab034233f452e872f1c660b7a2e8c31b0caa2b8447443ab825a04a40d38a5c83d725844b182131af2257c0f58f0b053a20644738aa31a122f3c373895b0bee16f42e881e703c20eac2b6835714de3b1c13a88c7062e22ac69186448757258c1098f0b1af20a740f58aa31a122f3c4ad89610dce17dc4af85bd0ba207840f3881911ce15141d588c7062e22ac322cdb1117608140838bdc8ba315bc2e8857483d7258410989631af2257c40c88e703ba07cc0f881eb12b6206c2de80bd08ba19144368cd51d8e25942418357140a15c41d586ab0a92231c4bb831707ca1d9c1028db11155191607382d10d5630122e8c3570d5629bc06e82d08757258c37386c3195e189c76389e51a1102e609d80b90755111e48f82f287df16bc2d985cc8427084c3728962867b0ad407980f101ca1dcc5a082ea842722ac4b0884b127e03bc4b18bdb17f20acc50381dd0426013c0948ac30216043408384470c8a0c5418d82d907de16dc512833c87df03bc2238a07103224841f786f317ae1f2c3a38d57034e09343e643ef81de281c4b1881911ce2484324864d07de22343e687f102ba20844ad43ef929a15440778a0703ca09344ad83ef095e020c2e881f88f9b258c40c88e7111a0c343f8877f134e256a322cb830dea1bdc16d865517ae07143e6444791ce24843528bd917fd0cf632887250b3226bc4ad421392c2212c159896317b62fe419e81fb05b60b7c6d8830f02060434463894d042616dc32883e91c4a167417884ed070a1ad45dc421390960acc4b0893f03f60b7c086810705b603bc503896317b62fe440c88e71242084c22383ef191e09344ad87f11119111e4a6855101de281c0ee82b317b61c64387881911ce248448585d10dae256c2de8e571d4a079464b8357111a)) (q (ReplayFast.packedGroup 6 0xf6c1f3863c955f12ac29b4295852a1a72555c1b7037e0252551cba518fa2382550c5d90d312a7621f806291570c3c18a88c31b0e2be417888ab11c12a0e0de8342950318cc31088e0933f17644cf4a7f8d82141c3824a7980ba086a53bcf490e1129863f0865c94a71b1c5c14a35898a145a4c5c439080e12ac4b149618e3a06fc0db8960930b2c2c69b48af88b6262a157c1bf055e0d0a114c5570451221e5d28c7d00290fee1828241146a087c42d86e501f22e9463e8ba1028a191c583421f8482294c33d8985115a0fec10f8b788f7f154422c88ae87f70794456421f81ba1fec44e8cd5116e087c0f281df115a340463e8ba50f461b9c5d085f714de27e41ab8375114212cc2e184251996121c68e421f81ce216c06e8241043e345c4568c7d174a2e8433f8a34843f335445b80dd048219ec10f848709e60fec45087bf115a26145298a77110e15d21fdc0dd072e170c2128ca70966048c5308484843f039c66a88b708ca1b5406f80eb01ba1fec44e88a908b22b2424188a106ae170c21283a107520e3402981230f3a2a6c65387b707ca12e427b84eb13760fec1fc8287043d29de33d8985115a090452987fb113a121c2598397060e22d40f280eb0ade33543548549116e13cc46b4a6d86d2299e3ca870a8f7f020c2d48375088a173c3df8ba114de03740ee824105a228d418282b11a42051442d4a5d98ce015a52bc6271d41294e43d8607115929461c38425197e1244249805108a613d451dc7290dc128ce32481f8918f027c0d8407b80f6231a1d5c07b0755094e03d8252834701ec0d14a3180f6325a1cfc07b073d284603d8a10945f01ec7934a2580f62eea4a6c07b1299286603d8bde840f01ec10349a180f626824ebc07b1dbd26fe03d8bfe933b01ec64f499b80f630a212ac07b04a906be03d81ae92e701ec6b9497180f6323a4afc07b133524e603d8c48926b01ec667493180f62e5a496c07b1a35249603d8ca0923b01ec636491980f62cda481c07b1925228e03d8c14910301ec5c4431380f60c4a0d8c07b0361219603d8bc6909701ec603484380f6275a3dec07b17d9185e03d861689cf01ec27343d580f60f52391c07b0e451cb603d872c8f5301ec3de479b80f62b42399c07b0e651d1e03d87468e8301ec555408180f60202397c07b0e811c2e03d87a88dc301ec397465380f622022e5c07b14a5172603d8a5c898f01ec4df44c395de251a209c4330a81104638d86e8881f10943288ccb04921a2a206c8c3114e348c4a243d185f222f21e7c4c30d790f2626386bc877b194c143868a86e713fc0f4c07b0f921f1c3cf87bd07120fda09cc1b7012901ee0f4807a817310ec0df806280f724c403d8925082201ec492893101722464207840d02721c2c48141398272104c21c413982720dcc4818a2f0dc20aac2e4437380f6249449880b912e6246203fc38f09560ef203ec439077901ee4ce844507a20f3c1e4807f00fa01ec4218ef50aa20e3c2d38209082612ac51889390b96141c24d845f08c20d4c1b9879a908702e477f89188dc304e42098715145d104e09c893501721b8448c40b9817224c2208c413125902e642180b9124a104c4968a311272212c09c893508223314432829b12bd02e605c890303d216a40ee8375082217d448e884312e2228a425ca19146224e43888a24903f116440f80831095104e09c89350826103430185bd0d0928c609c8eec943304e405c81e91432240c496843905561724517ceed127128ae22c8c70944b24b450cc3d1079e0f2403f807d00f602e40f48931120612b450c8c2b0b7a02fc6124a198172240c0f48139126a0f441e783c900fe01f403d85f70c0630942228083148122be1c788ae93d714ec05b8536933f10e4350499d8172240a4b9c40f081a1c2a4b2c55904121d924b1c5370a8206440df8961812a248c2d1869e92b730ac75e439f83520e7a4a6c17b035d24ae05c8b4c86cb05ec1b248e7926624aa33fcbcf0cfd080e0218202917f0f6c7674885864e239a05fc4af017d20ce042899c8f9f1c4c419471f85c6345229fc5d51689147628e871e896b147425a41c18a3a0702259c51d0965110e28e84428883147422045178a3a145a28ac51d0a29146628e851880c714fc03145398a72018a29ec53d00c514ee29d80628a6f14dc03145418a82018a0dfc1bf00c506d60da8062836f06dc03145018a02018a253c4a700c512ae25580628a6314c40314435886a018a21fc43f00c510ee21d8062887310e403145098a12018a29ac53500c5142e28580628a0b141403145038a06018a283c50700c510ce21980628e231c4403141bb8376018a38ec71d00c51c5e38b80628e1b1c3403147158e2a018a0dec1bd00c51c6e38d8062895b12b4031429b853606f4389864f1066347c35a81b9088e19ac0078ec88f7f188c52041398172240c0f481390b9e2e943cd87bf123216a41ba81dd14de037450388a28f7f07a405c890302722e9404184890822103c652891d0aa20e3c372870f0e32199a2e7c6350b9d1e6e00b8015001a1f3a09cc931124a104c2068139050a0aac4d1892c82732bec03180b9120607a43cd892d02721efc49c479b92622494209840d0b7a04fa3b2c551071e0d1205cc0b90bee24c43cd8764817324c43b285c30172018c0f48c2b129a24943c388850c16) (q (ReplayFast.packedGroup 6 0x121c1e9842f00560e5c259848506ae093c27985c3084a37b40d1402b874610bc1e984f31a7a1b1c159884100560d7c0d586af109a1124513402b89e60f4c217884100aa0acc00d8bc3185a0e8c69e830902b60c5441d8835012e0b541878af9091200aa16ac3851c3e0eb2015c649072a00ac296819f02da04f42e3402b883a0c1c41b8275107e00ac765806f1119056e18d831d09e60b540d78ae907be056a217c3d309e60e8c69e8055090e04341cc848f072e1124259847e87a70e8c18484f31a7a0acc616801b1786015418a80dd140e0c1c20f810d07a60714566441f907620d47668eba87a713cc247845312ce0e64094884b00a20f921d1c2b3185a006c02a831b063a13cc2438855021a28844b38acd091e124c4a4808108921a943b58c63073216541cb84b31d5e11fa1cec79f0e150e66279810d12ce124c16ac4f305aa0c6c18e8b8106be162c2ca8734859b329458e83990a4d0a3651084d710a9093e279805505aa38442438e170dda0c6c0e684cd09b611fc2248deb1d1e1aba0e6c05506360c742798b590a560f3429385df035e107c0868e31108506ae279805505aa0d7c2d9873505b21654249415b89e61cbc3998c8310861ec43d18657085e0e2c2968dbf021a06ba088c6c700aa0c6c18e84f30896135c16a8e0d1c2a32941e68b80821f020c2578a6b120a0f8a00dc98f00360272067c16d005e05ba00dc01b131e044402a831b063a2a3c577842b159e1a3200dc98f003613cc2438e17022238440ee80cf10a2170c2de8841109a1fc42d48837108e078c0ef8f24819f16440f28d79106d026e0678e908037263c088805506360c7418a830f09e6121c70b8e110036318c35186a50da21b3c246810f15de026c1e6815b07161e743d483df07e60fe426e8d570ae606ac41d415b879a026c36a87c30b82170c41d81ab0e461f6430a815a83570fe40adc2cd049e087437382f5181205145ba410f970226741ce8af2803713cc02a82d51c22121c70b85af131e044418d831d0c921bb458582df02b607342e1801b17022ba457d401b80aa0c540b084f300aa0c7418d811105aa1bb42d7864916160b7c0ad81cd0d0214b40d5809b012e19f434185bd021e121c187801b043a0bc435c86b50d760b1416381f90bb60e441a8844b140e03741d6894101eb07d4485401b89e6015408885af16160b5470884871c2e263c187824f1d522be414686b90d6a0b140fc85db06a21aa4225801b039e03d4503428d85e2361c50e822d1d5507362798e11090e385c36a828d0cba1f843ef87e70f3e1f143dc87b70e66026c1e683d30b8a17041d1848b0d5e1eb40e682cd049e0fe430a43a3879a33dc6528ae907460fcc27545c5879a17141c58ca5091a2ba427586a907f20fcc2b943d38fce1ccc3f0879f0846109c65d43cd95fe14aa0adc05509e638444c7831b063a0f342958527014e056c0d743cd80aa0c7418d84f31c22193437682d50bc61abc22585e70222177c1e6831507a6056c58843d38daa0c6c18e809b0e66056c1e9428d95de1cbc3ba828c82b7056c5034b118daa0f4c3c2873315de093c1864b0b83f60b6464a8394960f020c2bf4a8f89e638442438e1703462e047918ae9151e2bee3268c8316d22bce1ef852709ba06ba0d1c4f31c22121c70b81a3035e329a523c5df0cb913ae293852d035613aa4c7c4f3021a124c1c2805505aa0b7c0fd8111091e1a946318649072a16bc18d831d1c22259c04087e50ed62e0422886a9090e385c10281c50f82329c5798123140d1f062d7865d0bbe15bc25784ef12d1044602a84f30222043416a848f09260b7c352859518c50b5635682d5091d1cd639a82de86bf13cc354835f09191cd66eb8e2c8b231c644d2884c86bf1a8c2c88c6282230154279809d1abe16dc16c8e24813b1e9442840558ab613cc2438e411c2e263c51186f9148e044435286d10d9e192416d848d03f609bc1c28595072a108c2d78527013a1cbc0408f23133a1cd43b583f3075201540008204813b13cc51186d11c82121c70b86f90d9e263c0888a4705b609bc352848d0b2a108c293852d03f619241c283950b5e043c6dd8afb19ee06ac1d483f30e5a1c2c3e084eb08d60d7c75687288137026c04e852c95ff029c2934afb80ee13cc2438e1714461be457786a50da21b3c24684230716149c3ce879f0f521f841fc868d0cb92bce2128c4319060fcc1d44aef89e63862463c127118e04a2576c6c715ce1bd416e864d030a1cb45a14aeb8e5a1f2a50fc09f12310a4e36a82fd0612349c469829310f127fe316878a93ab0b1c22381470129098611a86250aa6098412d85850546227a46cc91f06850a4e13a88d907ba0f9c11a8e450fb601bc0f8829291b309444ea8a1f11b2358c0a289ff00d201bc570c995088d236613a807102de050409e87db006a23640148263045a100405d809493ab09d46ba89d502ca0504713888c95bf020c1c942498d1609243424ad78bae282a56ac089055204f422343c78bb210e41e347598da60aec3b98729187a1d6425f82fb02692b4e2dd83870b2d2b460dd8094958b15f41ff8696817312ac05c4589923e0bc209cc1b3064a0d0a05cc4390a0e02e43e7813900c50ab615685888533176414c4a63812e275a180c30111850a861508a62844b08943b887691d392af6283849a956b) (ReplayFast.packedGroup 6 0x21f443d831507de222c369887f05ba36c437a86f702060f3c13784ed099212940978385187a292c1d281c900a217221f7cab110f5075e22d837f06ae20dc0eb80dd08f60fbc38886bd132a1e363f0887c8e23116c43d8837072e020c2aa803d0fae32cc231888b09da043467643ef90f6225443f87f70aae1b042dd888b021a0e1c67281ff04022ab424881291496114c0288a3a83af0dfc4fc81d70e22155c38a83ee8e2321ec41b89f9094e222c22d850309921e34472887d05761c423c6c8370aaa1af4158871190f62ac418787150e09075e22d837f06ae22541cb84b30a1a1b042648c0f070a00f440f80d70fae075c40688930db7170c65846cb85661aba350c5f70af215dc51986848cd3155c0fc465f8ada312c2a2865e83ab225c43d88950612194c69a885903aa2262329c6d506121f1442c461f8e2219a21f7c87b112a129c4458ce1106d0eee1368204849f168c1414119823203bc41b42278d921b2c385411987de370c36a8d35061221f442c81bd044e226438a832706862be453f80890232142c51b4227906e0fbc113889310f633cc36d84e1063e0c2443f87f70736300c18d88c7049e040c44583bb09ca38f467e85cd1585139634388330d090eee44a85c30b6e16f4441888f09560eea1cdc2b30ab62bb21ccc7eb19e1089e113889907de0e6c38e82ab0daa0d0c1878ae71a6a13b443e83990a790e6e0de885909ca2d62113c87b0c3e222c225822715561f3c41b84ed1435089e30f888b0e22119443d8837044e0e6a30fc6c10daa22143e1461792462caa2e6c0a518650afe15f8c4c87df20dc2e6831f07dd17362ee85fb0d92177c4cb889306ae173444c8d9711261c4c4fb861f1115173643d8c3f0de611c423a8d9710fa13b422484e50e3a21640de8d530a7a10cc5b243ef931e22542fb887f07de224c30b89ef0b9a242c50445cd931e21fc1f7861710f6365c2b58a0687df225443d83ef0d8e21fc4c7872d0f961ea43fb86030b9a294c5d9831b063a212c3298c5d09f9194e01589c3021a2ab446343ef912a22641f7889310f6180c2e685b710fe263c1ea878d0fee281c17e86dd1b5611bc23a86a9004a264432981ff1e9e2b322e6c87b111e17dc2578a070dba077454443ef931e21fc38585f70cf60aac30b83ef09de17321f7c89505560fbc38986a10bb2282642788828d43151444a82ab0f3e1a6435086490b2e213c43d8883071210e44cfc95d153d1f7e37986f5063a13f230fc6c10a0e1f7c3e7843f0866187c5b249978bfe223c2fd88930bee21ec58a8a06931f13845f34967837a2ca2156c2ad11252596277869e92171c744cf474b88b212a43a5488d94a619445d9818710e31a1c3428269106702a44af47e199aa34d23efc7130f9e2aac29e47c585361f0e69a887c8f83129c65147b98f4a224a3d8c1f50fad0f4e1e984848f5b12244b247a78aaa2b5a3bdc4f10da22fec6c883cd119606ba3bacb730bba21fc3fb80ef16a62eac23a81dd06ae36dc4478e71134e1c2a3a5c38f0b4a1bb44e2473586ae2c62376c1990a2d1a3e3118ea288af031c08684568d0738644af4681895200f221ec43d106519f62eb84ad183a2c24457899718c919962eb8cd08c2b17744d04193832613222f1c30712fd0f261e484c88bb70d5c50245c5919a0bec4394591860e24522c6c7a710f1162e38e89788917122c46d451b8d7a1c2422d851489d70bf446444b1894e11643608abc88ef175c23b448b83ea0dfc69c43f187ea0fc41d0445188ba0d4a217ca851d610f5e21d809487a711741bb8352879f07ec2d786490b1a154456f43ad8eca1d2c0fd83a382062b321cdc53d0a7610e42584399887e247a166c4ad051b10e42a041d985fa21520eac02b037a0b543758487005604e4187848710e104e638e81bd05560b5409c891f087e14f428d83e7028a05b40b780f701f201a405683e3132a348417b81d903aa0f3c10d801109dd036601587f3106a043445d885d11da2b34187831d063607ec1278869118e03741cc812b009e0a3438e82ab05aa0abc0db80950dca21dc1838859045a0bd4141866501b21a3c10b825a81b308b410d8a0903e21fa447280d915722d52146c835021a0e64095802b11da0c743f9831b118e037c075828d01ba093c4348acd03f60c3c45d885d10be121c3758873059a0e8c26386e107360e5c394886f0722070c0ff84af0d220e5435a8a4f05e21e1c3a143a38142028c029868b10c61924378865109122c2a1cdc6e10e5e1ca43bd81cb0ade180c303830c873300ac41a810d11da0c743f9831b118e03741278869159a07ec18788bb10be067c09181b1014a029c16a8873059a1a3434586490de219442ef848f1616114424484af10c621bc1d4835b0c06181c1afc3d70f350b5638e8d94859b16f42db85c310de218c1ba84ad0b52120466c845d0cf10a3641a810d0fe623b418e831b00560b3c463424f821a112c54380ef1606281c0948127004a0e6c04f84c6839b13e424741ab8d9e316a0d1c71b0dc9056e0a482f4822321cc4498251119900ae1598c2d00362f0c02a831b063a13cc1d18d3d061219240158111108e04344b38399159a123c2498081039a07ec3548451070a16543b587e509b60e541028c83038a1f02088c3a3003613cc14682cd022100ae1d1830909e634f402a831b063a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154444c88970d8e224c43d83ad0a861adc041849b111e14d43018cb700fd0eb63368b0d0759239e1c78893112e22542de888f0106169c336820b1de634d4184887d10b223e421d805d0789230608c88968a3f320c4ad851f0d0906260d2831d031122be2af8e2f13cd20ce0d48a9a903f224c38c8f588e97116440d89f90e9514562628197832e14521ebcaab0a76150428583d6901b19ec4f78aa08e9715443a5407d8b5e22542db85bb009a224c4418375095a01f23fcc8950b5e16f42d985c11126220c38e843912c20b323f5c4590aa22bf23f3c459094e11fa3f0c4ad115d1f162db89d88f8707ec13b88e90f630c3c17a45e58bca316a3d7cb7307ca36f47468a0684230acc56688e903061d04370876f07ca269c1084189821605fc27b81888f1b21ec25388370ab6222a3acc1191111018e21c80628e7b12b405f470d83da1ec228dc30f0ab510d60cb8a34853706a442c81a5035a22542e087f710fa089c44c829b1126180c2128b01074b1a14135895e857b0acc43d40518b8200ac5bf831b09e21bd4385826f0cb61e7c6f082db071a0af4394893500a20e92113c7f710fe225443d811911121c3415989770b8200ac36384351e861b7c46586030c1e224c4da83cd0a4e14ac6c88ae71a7a1ccc3a0851b0fce0f941138a4703fe2b3221ac4cd0dba10d2386c2b30006037c6f0810712a20bf409388ed1ea209b4399808112321dac36382050a8a1abc22a868f09b6148442186571a791a3e7a186df0c1e1e6a28dc2b312ee014c0918a30886b1b1c5ac84db13361abc2b78de90e91089e43d82b3112a25dc2e0846510fe1fdc0838435023a146c394872b0b92089c32988991b2213c42cac99b1271146e43d82b30fee07842a4856f0ca617fc36c86dd113226d4295443590f6041c159897710fe1fdc503812d0ca607844d38523113217241138d908807014c2e442859cb608663b486e080730f3c44b887b112a20dc087888f0a36224c30185c108ca21fc3fb830910b200e4445810d0ab62b34187826d00d6226438a8a8319c20a142ab8b9080d70434184860316b20c7446382cf175a15bc71c84e70d52073201cc3cf112e0c2442c81bd10f62254087888f0a36224c30182fd10fa0acc2e08465072e21fc22c84a70f8a2d941f588c1086a1c5444c86c716b2100c29c84ed0a122b9c5d986f3061e1544324864d09ce12ec3578543007205b40b782f501ee01ac77b87d6807305043eb87fd042e08640ca809500d600e2201c4030a6a1f0c0b74435837a14ec2a084ed083a10d434688e7050a2a0a28dc3cf072e225c38e851b03aa222a28dc7c5094e2d9421989670a810f3e087888f079e21f437286e70e32224c32084050a361c343e088990b2a222a28dc405106e21ec44a85f70b820e5c3fb84250d0a1a34324826b0a36116453d80dd12a230844af451b906e21ec44a888b096600ac2ad8acb08fa226418786b70d7629dc28d459590f6225426fc02b0e350f3e08783ce87df09bc2e08e5f171a0ea41d080530b2a26ea1e7c88f112a20dc43d82bb0b820e5c43f87f719aa226418a8db1117630fc4ed8ab104de222c22c89d1094e075c06e811f09060d5c1d48e5f1719075e6d8826f1176041c15d8977182e281c0e287590cae1912087c87b106e043c0eb887d05760f3c44c831507de222c22c848301ba34d461f842d140e224c0ee865107710f3e3c681d783ae22641e788590612335444b43cf83ae226408783cf08b21b0424180f901ee1f5c24bc5551c950f3e0eb8899021e21ec44a8837072e222c1e7847d090612cc07c80f70fae1cf438a8ce0879f1124359887b111604341cb8391159a12440fd83870d21075e087887b106e0f3c42c81d70f82222c086849711e2120c2248491070e1acc22486b710f6222c08686eb0ab62b3418781fb05e21fe409c87ae892f21ec08687f701ba2ab4093812900a6156c18d81b083af21ec44a810f079e2164015888b08b2328c24180dd01f203dc3eb81d70aaa0b1460c85830bee125c5b2862b1126332c257449788b2382424b86bc879f20dc073887b112a21fc3fb8309112e10b437386e5112617dc347871b0b8612dc21281a912a21a14346812d131a3dea157c0830b06161400e864283af2d8c43d410f90f6225441b839706fe33e40eb8899079e1ad408784df11261f842a8801d11160e44170802b061e0c5443e871d14be0bcc17882af0fae052477b47e1912e1ad40088d3510fa20dc44c83970f8a1f840d488591c1213b46d18d868fc321ec44c86c7096e24fc18488591c1213b45738d910de614b418e8657084e309a3e2c45b0fc115de2808ed51311137e43d883719f2075c44c810f112e1b1c1e7845b06fe0dec1cb867b0c8615dc0088651176630fc276887d0992354c06988591312129c0d484de8aef21ec2a8888b021a22ec43e85ad0f89043e1e786b503ae22641cb857710fa10b43738a5f112617dc52787eb0aa20e4408747eb88b60e5c0088ccb0fc3129c2808a450f87034c4c44577906e21ec15d83150da60fbc4458551170610b444943cf83ae226422d837f06ae20dc1e787c3112e1af42bb86e68f8720dc1ab837f08b6075c44c83cf0f8621f435e85550f8b297c3eb47c390f620dc363839705760c5445d89db07de040c276888b094a00f4388c083095e20121e7c2b1132a) (ReplayFast.packedGroup 6 0x17dc38c808d044e0b140ea896b1a060cdc6c34227919e07562e1842501ba1a346e681cb87f620e206dc0dd01b60be40f288cf0b822de42fb86070dd21c6446640db81ba0b8c3d286e7011a17dc2df8cc880d707942ba40498da6201201cc039034601244418895106e00e443d87f700d6222466a83cf11320f741f381891c9a207c37380db0b8210942fb831b0d0a1a34378868280d700e43dc887b056601244418895106e00e443f87f700d63aac049c971021d01ae41b887b01de072c4ae888b012600e422f806b11321c3c3608df080d7012441b887b01de072c4ae888b08ca12d403589d10475072e0248883106e109423284b501de00e45468a9f18be149c445844909da262476a8eaa82332eac4d0410f81de3682049c0930071036e01c80491106225443d87f719aa0f3c44c83dd07ce00ac726881f0dce222c2e084250bee17ac2f68189057a1a143468ccb05b609bc2a881fb076a0e14563895e807321ec3fb8897023220dc1598d3510fa00e406d855f021e0c3c193891f156223a416e8899012e041c08586c715ce1bd4278826f0e661d2435781ab0b26072c2a7410f821e036e44b80390092220c41b888f01b6089c44986531131043e01c88971a6a21f4035804911060464444810f03aa03e41bf8f55090604e622c84b281b701244418039084a22542e1889710f634d415988370fee223c4bb860305362c047b5868505d209ac4a8812d00cb014c4af403980d6225c08c8889037a34d443e803911261c7432982d5113204e4187891f15ce129c27689ea807301ac0248883112e04644448d3510fa00e403281d5061e0c9c06d889883ab01ac57c80bf0fad036e363887b0566046444488370f1a2e0c55887eb111501960de80f902da05cc032813d006602544788d8e817f0b1479a406b80d6222442c88370092220c08c889701e202fc45784d91066224c60586e2817f04640d1889680d7216418488970092220c43d82b303461ee42128ae505a220dc024888310f60c2444b81a30f7221fc3fb81a9106601ac448898d1a1a133c4478107079e078430a407d8f9206a4159898d1066329c267859509fd01ae0248883174a043a024c0db112e22540358049111621ec01582ad11121fdc69a82b303aa224c41b855b021a2b34136807d017e223c4bb86031ed6102e17483ad92a2049c50f812885d30b3c06f8cb90ade136c4cd40bf912a0124445887b00d600ac44c80db112e0c2442c8d3510fa0c9c57c82ad11121c342eb87a71a761f5a03ec8950092222c43d806b0056226406d88970612216469a887d064e2be4156888903aa224c2db85bd111e1c342d4406b855a222402484ad00d61fe4447807d017d01ae43d80db112e0ba444c82ad111212b4024888b10fe1fdc18481d5112620dc2ad810d063a0c6c03588c7111e037420542e9855a222425680db112e0bf443e8715064e0f5c047830910b2022454142ad9182036e024888b10f622540d1802b19aa2262024c0490952222408c8897106e12ac243887b10fe1fdc06d885905f621f40bb88990d821c3c41341778352136407782b3073e2d4c0c4897703c2279c5d58dab1d0a14bc45187290ad210ac2e886e081b7012425488890232225c43d8895106e12ac43f87f702a6036c38787191132224c0bb888f04760c546918551071e020c222866e8477046444b87f710fe225443d815302ee223c63e80ef175621f4186878504761e6c4988be30eea13b420d8b6484771774367864d16ca39b4379417781de2eac0c482b3055a05dc2de89711ce20c6c18684e50f02193439640db809212a406d888882ef0c5415640c593421e6c5be875d05d203140bb813681b7046411d404981b6222446080490dc90ab607782b305ba25dc1688e711756041c0f089a713421dfc367830d0dee075c37a40db80921b941d68d3510fa036c69a887d112e0c3c193891f11321b1c43d80490fd6294c15643ad90b20124184823b8dca225a024c04911321c3c11d40498092224c38c823b912e0464444830910b20bf443e833701b7116406d8d871b6a34945b28af905e208ec3eb40db858a0b1c6da87d680ff0c8c1794049809221f406d804910fa1b4c24e887b0aa2201445d86b70759012624e86eb00fe14d4024838f0aa2118452f85a50dda126a024c38f0aa2128435b86bb0eca19b477980488a6b21ec44a8535093316dc24c4535912a16dc32886eb00fe19ec28e887b0fee0c7418d8acf09c9127603f8487072e21ec43f87f70b5e175c244888f0ca215144c88499197a0c741c484e50f3e17e43028a2518f21b445d944998ca22e0c3538cab05ba2d9c37c40db9a4621ea03fc71b0e2a1c7444b8899112601fc06d8488875b040c2d240db8ca216bc43d87f70bae223c3018a53063a0c6c272407f912a1c744498715113201fc32885b701b614d43ac83850a86165a06dc07f0e36225c38e88930e2a226406d83ad093a1ad443d8a53061e0c5443e80d305e5036e35a88950b6e194443d87f7070a1264529830f062a0c7418d887d09ca32f417985f7111e283c38680cd01b62ca23acc07f0e36225c38e88930e2a226429a8385112a21ec2db86510fee294c18e831b09ca32f42fb888f14821d6229ac07f0e36225c1d689c50eb10eb638e88930e2a226438d88970d8e13b45d9407f8e361c5438e88e7071e)) (q (ReplayFast.packedGroup 6 0x182c34344f58b862c02082c4f51c39029e05381048a6b13346d48f6a8a371b1c32a86f504d21a2a25ec4db186911b621287a910861e741c68a4b074e0284010809f088a28a41fd43ff8abe129c22c8b5d17662b2c27687e7145626241ff8c750a7103b66d58651055a0fdc2cb8cab0b3a1a8c354854d04da232c237846d16d203b434283f5134112ee22c81eb1036034c64382f2893b36441e6874089372d4401c4479864e1c0a239c387158e339408681ff04022942222c60316010a961528038854f0a9c01c442f879a36443d9441b8ca21392112c22510e90fbe2a2835d06c625ca112c71f10de0894175ccd510f10896112885b01b221ac18a82bb173630fc324883505b607ec2d5886301b60bac43440db88b2036a175c85f0fe6024a112c85b062a036436982bb07de348c45d88e913b62f0418b8c3f05f213c432689f305d6072411243ef81b221ac18a86d30576217c3f98b83031222ec16d89db187e041c0fd86490c9a16ac43183ef06ba0d841ad89b4881b0bec6a243fb868e299c1b643d1894e27121e7c6010c261ea21dfc5e50f51089e113852e86df12f425d8526855b13c464c4227897214b210fc4cb08d9074e236844f089a26820dac2711d0d036e25389d0817f135c5b581dd19e61cd46cb40b1836a2b4203acad90885004605f80db00ea00e40088cd5122e068c0588ba518fa074c1138cf90cfe0f420e9c8d501ba03e407b88410faa070c00b82f9117a0b140a28e091b0e228422384ed061e281c04b88e911da1be40f181cb84de1722058c90d19aa245c3728719122202c4303836f06ae120c450845900562422058c60701ba074a008c6e50346004405f80db00721c6405881cb0dce087c1564383851229621b7c5bd00d5087e10f883883ef00b437341cb8e321b9c15683750396089a0cec1ed0f4d02c638c80db19aa004405f803901620dd411386e701ba03e407b82f9005a281c0ee85a90b6e24bc32887a70fb502c605f871901b63354008803906de02c44b4895303ca12a465185db0e9502c601c80db017e3354008836f07061c640ce894f03ca16f43038d17140e122406e82f900d602c41ab86e7090623c432086b308ba293c0fb87fd133106762548ac90e9603740ce8651076324bc50343839e6625644b78d1709522b2422c881a86df1c6466a8039090e00ac799896f03ca16f430382f9140e02c406e86e700d619041ab85ef11e20bc428d829b90ae01560158848802302fc06d8d25034633541b780390dca1c641c183b105f21b9c63e802d0022072c1878d1712de01544a740119a4a0dbc0d186e5076203dc07c83d919aa1c6406e82f905360b141df8010853731f414d401180220be405886bd05e231f441543bf9a4a0dbc37283b1009a11e43738401077d0ec61ee83db090623c4359833f085d0e0e01c86e50e32068c66a836f1a4a0f741ed85cf0706121424188f10d6e1acc22e842f0dce06cc19c840902e2054452782f104ee0ec21c1c71901ba335417c86e70bee00b40e9884d12de253c4ba821e8537232446685bd08e5074e2de8cc8817f036c03a803912260a6c0d18cd513020c444aa80bf06ea16a463e8ba5044e2cd46a881d311662e7446781451a410c46254874a817f00e44b581e510a6068c66a87a5130225541c188cf017e1b9c1ee836f06220f3c1788a4f04ee0fec06e8a0711650fee1b7848514f61adc35983b0879f0b146a888f086230c3c2ad88b2817f1b9c32085ef1166146c17880bf06221aec6a8837709050e0e5ce88b286230bc405f8d5111b90a6e37389130f4a25e468b896b06ea340c6a38a6881b7036c3d2894481ff00bc07f40db80ea00e437280db1282345c4838489128e1c3c4a5871b0b7a181c46f81e500d615bc2a186ab0a920b4445380230036174449e866d0eca19240fd88470d0a1a1c56680a90b91036e4a3870f12961c6c33d89070bae0a6c06d893d0aa20e3c36b429b8e1e252c32889470b6e31f438d867b120e204446f80db114e103414d8201057a32ac2cb830f0a862be407a87f5058a22aa15ec65107121e8c3cf82bd147e1a1c05484210e660c7449242bd8bfa183463c8c990e150a6e3288e2511d216642ce84f109ee0c6c2a58b6918f208ee306868481b700ac4534075807201d445389471022237c0a986e50e1e1c6438d894b128a006c2e18425127a02344a0823b01b6103c124864f095e020c2a8864904160e4a11dc2cf0273373418840db82a6237c408808d1282281c17c80dd118638dc551408d8b8610940f2860716f22eb4035856f14fa1744346835b06c21524144892d16fe0f9437b8ca701be253203ac1a3011a01d437340b1919e2314469802b113501d61cb86e50272036c7ad8db3174a089c67c814311b6372c2bd85790e3200e411d817300ea02c405685f719aa086c104829b055b0be4016429b884a16e417c8a3f11a508ee19f86e4844f3d6c5d28a6f0906221c00b83528273101409c8a7a81b70e5c37287191e5a190406d81d5890604e609c848481b717ac2f783970dca335471f838302e605c400481b30c9e0ce41a0843502a2363c35a86bb190e034c25984a5007a08ca046c0f701f2037466a81a3072e00e404683530fb6204c1aa89b109660be44f087a50dce00642fb84250b86332c346863f1b9a191a046c1a30072036c17c86e70dca) (ReplayFast.packedGroup 6 0xcfc25d869f00b207ec10685a1159a032425283fc897716bc27782e913ea15144eb812703c206d42e44149861219ec477830910ea0c1c15283430e260a4c2fb88350e3a105c1e58b55000e21a422d86950d262cf425b860d10de1fcc159802b12ee21ac25d84a910c617041748b7903ba052417a82f30992095c4ca850f0c29052622d87350292052c4728615005e379a30ac2910c2912ee51584bb0b6615142b68357090a2bdc76e48839b22095219ec1ef067921fe0c284fe90fb0a4c3d2898290f710cc78c402f805e03ea433c4a71455216615988ee8e9f1d3c34d48378526260a2dcc22f012915c60ee826288df0c2447740e3889e038c23743ef86ce0fba103c1ad1095074e5d6857513e215c430282070a92074a1e9c3d308fd163e202847c807316e401c425184a200e22bdc58f007109062bd80388023090400847c384821f0a157c241055d19f633e8038905727fc01c482794ae00e214ac29500712096540803884c3098401c42a1854200e240fca17007120164fd80388ff309044424013802600e23fbc91b00711fc64a180388f0f1e1c01c47638ec600e22c0c5810071016602c80388fa71f4c01c46c38d8600e220ac4150071001e00380388f171e2c01c42e785ce00e23edcecb007103f612080fc8fb3279401c47d79e5e00e23ddce8b00710a4614880388f73378c01c47b3961200e229fc53f00711eae78980388f4f0904779479f8fe200e23cdccaf00711e3e73a80388f1b391401c4775983a00e20abc157007109d613a80388ebb23d401c475990ce00e23a5cd7d00711d0e54c8038853f0a7c01c473596da00e2391c24114bd1c3651e80388df3339c01c4277848209da376c9b30071190e49d80388c8324dc01c463b9af200e231ccb1b0071034606880388c6f2bc401c463384821d0a318c9e9007101a6034803880cf019c01c422f845e00e212bc257007108ae1158038846b08d401c46278482190a312c6270071188631280388b8b0904320406f80de00e2118c23100710a7614e8038847b090411e454b935a00e212ec25d0071097e12f803880e301c401c406d80da00e2299c6390071137e31d803884b7096c01c426384c600e220bc62100710f2e3198038854718c401c41f78c6e00e20f8c1f1007103861518038819f038456e401990a200644398533019e33544be41db861e298c48f40cf819e0b8c00c887312f223cc41288b1034605dc0fb894482ef00ac0bb41d786ce2682067c0190b8900b60778b6b09ae2b0c00f8e848033033c4bd8019119a2144016894501de22c4479882505f200e40ed897d187e276c0eb8bcf12d1076e067897b0e1e076c067cb9300332144016894501de25e400c83070dc600e40de8f4704a100664bd81db066e2be419f8851005a251407788b105660b4400c803903ca25a45d28c7d181a05146c380cf1329006613a84171d3e304400c802f1b31076e372897a818b03bc35286cf08e22f8401280c4807726fc3dd402d87960b8c01686e712f6137c01d8ad50a960b8c01681da89bf364c2a5441784ea364c00c43cb88ca22c4428897911e6209446683cb00223ccc36983150dca137c19f89530dee30fc373845904821b54605841703ae03740b98ac91da10f2e1e588cc8dc70c1c36bc9b700710f2e17e897a84df27b401c422d845a00e212cc26f04e223a20aac1871e3904ce12c80388183113427886d107961bcc32a8bcb119612745d5821f18860f3429586e10f261d5c011815501821ca45f581328c371c8c3ec861a8d4f24bc27246178d9e1eaa284c71d09da142430b86f6877f043417f852f044e1f243e384db09ae115c1df46a390ee3dac26d8c468d071094113467f88b2129c3608507093d0ff641a810d10d50f864ab83e108210cf64d4803885ff26f429642c185e60bc433a819794aa065c384429b8a8a194465e8991055a0e2415e87a30f3e1de451286850d0e10ac145409d83461bac41c829b0fde20f436982bb062a027423286e508b21c6442885bd058221042128b8313b60c5c37a8e6509da193447688e9020612941c283a106b60d843d489b50ece3b8a160c1a30dd620e414d8459062a1b4c2548afc813b027401c81a31af2214441c83150da61bd4326864917820c5c4ed8b83108e1bac14d87ef107a23b4474810303f60bfc35b8449076a0b041c7833d1582210217fc9db09da0c543698b8315fa1b1425a409d9072068c3f7883d05fe211c04e83150c0e16f433f84d506c610841fe824b0ae90bfe120846500220bfa33fc6070b7a0c5c5e08e651c920a2444046539b621bd40fd890e810f021c04781c08c9f17643c781dd14f10bfe17f88348c8f0aec357462d856616f472b8bad1c7627d42b78549145d18ae21c840712c1007600e862b1589185651c80948c1b18b401c45fd932a1af22f7c9c700710bae120846500220c1442d886b00360baa2f2c6b50d6218fc4aa426b84d61a322edc6030b7a109427a826b84d61a122dcc5d51ca1056e192815a84a32e1c12885f7142603420cdc13b033608a449184ed175e1a7a2cbc3a719f60e8226fc4df17a5163e0de814502de033c0348ae0872b18bc2c7855107220e522c9cbcf007107be0f780388af70cec12f4579802e003400a83508ad325644b785a7122d15662ac83548a9f0c1c0f9c1f30071152e18380388a87))) (q (q (ReplayFast.packedGroup 6 0x1e54686836d156d071e14e82630a7e175444f85ef0afe02cc389874e81970c1c14e854f167a096c131800f10d21e1c0708261006a1d743f48451058e033406589fd105e071c439853f0baa227c059869a838f21e4363803d0cf6294c5d9858d061e13b44f184a481c308c4162858901c2096a01ac30703e6003c43483070cca003c43480350aaa07bc56b4035801e21a41ba81cb090617d4299862116aa183417e885d006a1fa447289950136118c4fe83250a3100d600788690bea21ac1ba848310e600d42d481c710f20c9c07a86b10d720b020e5c00f10d21adc22d845d067a1fa440f85330c422d520e3c6c71a59052e39987d0828f0b1c17882f3045a052c0a380950c86190403682628337164c43b418b8c1a17c20c0c0ad10b5045e1b4865e822b11640f540fd864e1c545558705022e2c9a00dc3270e2a03f2007c8350316006c43b8875022a060443c86c7186e003c42f87f301de0bf418f885d10b60e6c50383070dc60c3c18d831d03ba0a740cf8aab025a082c116804f0506096c10d86490bee16bc272418b803621dc0c088790d8e04546fa886f001e12bc59680be8303006c43b8115001e20d4077818109ae365c4c38cf3060e0d5c43785f70b01060641a801b10ee0bf442e8327001e155c38a870514fe13b44358a2110b5052636485fb170d045e2858640822b20d443a801b10ee21cc1558115060e00b6016819f01a1045643a801b10ee21cc155800f060e2cf43718335155603b62d1822d0465032611680948037006c42d40ad90ea155c2a8887901b221aa04fc551013e07d40f687e9058e11843e6409f895e020c2a8887310ea0ee441183570c46199c1c2838f0db6218a00dc01b015a0acc17186d510be1fcc41a80ef05a2027c4398719085a0aac1a1886f033e0794093830d020e3b9204fc01b056621d441a80ef05a20b8c36a885f0fe6032443781e51cae024c186877f0e72269c08380cf024e027c02b40c983ba003c42f87f3095e1e7c4d783b903c6077c126824306ae315423a84710e621a94372870f0e3621e47398930815b0acc00d86d5001e217c3f9830f064e247c4748879012e0aa40fd8b2d05a2077441a803b10e610b4277886f0436079405682a304c500ee476810b11d2071430b803b1cca03145df86f509aa06040e5401b803621cc42e82f90c75006e42e801b10b621e4007887501b221ac2a886d30e22089200dcdad10e6089417c870c801f003c43b830710ea003c43b885f0fe61b5c0cf883501921b1c00d8aab09ae00b42958a9b170e16dc73580ed0bf631e200dc0c910ea003c43b86d7106a03bc0cf8127053a006c42e87f304ca0c8c116885b140e042c0ee825b0bee002443985b70835032643a800f10ee1b5c41a80ef033e049c00d885d10be21e419380c90e2a29fc1fe885a819303bc18f84d7005a33342958a9b0b6e39ac0f4887e80371c7c007c00f10ba0be4007885d00361c34216887910e6348c42d400f90ea006c21688730b6e216c2af885f0fe6003c387871b10f2194415680c901b23aa437385f70ba228fc15e842b084232ac1fb831d188d032600d842d10e6031e5678cca801f216c1598875003610b443985b704de20d4007892f1add006e437801b10e61c6441a88591ade079440240878c320f543ee401b90de021c387887910ea16cc38d872503f619ec42f87f310b6006c14d839706ba38a42da8425008e077430383a9053a39e2043c86f044a031c0f28086818f21d405bc9c913e9021e42e885b10ea20d40078d0f03fe16cc2a2899110be1fcc0438879016e0acc4b888ed063a1a9a05bc7f3021627242724087853a217442d88350daa217c3f98b27033e03bc0f38127061a041c5f7400f8c92194443c800f1ba221ac1fe84ed149901ee16582cf061220d436387f305fa0c1c0168127025a007c03d8863127e014c05b8087099a314205bc6c7005613cc4418dba810f1fcc42f80870d5e02dc08388ee816f071c4cd8720810f031c3a487450eaa1de439887330e5a04541478221038a0c6c32c827280f70b3c1848873106a04b400f802d10d2049c16583070d8e1fcc42f87ab10de01640f086df1ed623bc26d80d9020e269c395859480b30c2430785ff0db21b7430187f310be0bf418388cb004e0ae406f82d10ac6159c2b586af08a61154063868f0f52049c094873b0f3a12740d6852300ae311c1d0838d0cb606d437a40279196009c73284f1055a09c424e83cd01020f9412a87e5042207fc32e40278e162afc46587a9093a01ec5a989b480132cf41838309082e0f2c5aa8735001223944ca82f280130024184867b11de052459e83070c1a21bc43a883503e20164555822d05220bc40178033004e1ad435d84831a3e21a443e884f01b2218c43584ab078d01660a48087060e105c18483cb16aa19ec43a88350292067c016886908b61834437885912ee23bc25b85f70fe6217c06480b70322070404b84bb00b102de183841706120f2c2648b5480b32cf406489e3060e105c18483cb16aa19ec41a8149033e00b4434845b001223bc39a82a5010a02dc02c8117067e07ec106869f159a066c32485a107fa0a4c25286c713990326183841706120f2c5aa867b10ea20d40a4819f005a21a422d860d10de21644bb88ef167a1cd425b85f70fe6217c152818b01a613140e08097016e) (ReplayFast.packedGroup 6 0xc1c01740ad90b60024439803510de21d4007886910be1fcc0568d17060e21dc1758cd5062221e40468862815b00244398035044a217416282c70fd20bbc0078869005f0a740f88133005e00cc478401b90b600244398035044a2174437801b015a345c178822d01f6065c43b86e50dce1c3c2fb811710f1065e43a800910e600d443785bd015a15144c882b3044a1fcc3018f6b022e21e4360886b07fa102c558411790ea0024439803510de16f442f87f301b2332c14d40fb801221cc01a822510ba0a7443a886f0b7a15144c887f303462aac43b81ef0c0621e4529865100f70c74272401b81a6216c03d801b060e03860d18876803700244398035044a21744378875001e21a414e801b10f203644358459094e127c4e984c513ba0e1432180cd197a068c2d2848510ee0d5c71f84050ae23ce200dc0090e2a205c00d407b90b60024439803510ea21bc2de87f300f621e466a88770c060c1c7b580c301c20ba44a840e1801221cc01a822510ba366c11a822d10ea21bc66a88770c063dac2de885f0fe6139432481970e12295428989dd16aa025405e83eb012e2842061c2590d0e099c13488e88103257c397808109ca1a343c887e50842045a05cc5bd0bb6257c222407b81a6216c0048873006a21d443785bd001e21a442f87f30dd603640c4843510d61164252849f070a12a44318425011a2b1c03685f70c061b9c43b406d8ba2018e4af868c80b31c7455586ec8013216c06180b9054a018c43c806d0d8e21d433d803510de003c434885f0fe60364159886b08b206ac41a89770312038425488630b82002402c86df1ed60ba450381dd03c201ec13181ad0a4238fc573848310961d7465a80fa81c321d40d5806310f201b441a8189006a21bc1598977001e21a406c886b08b21b1c36a885f0fe6038402c81ad0dbe3dac290884508fe364407d86e10d4602f42a38e7c81c321d40d5806310f201b40c4800f10d2036443584590cf601ec07041ab801e21a443a806310f203644358459018602e4152806d038e217425382d515560024116825b03ba0386539847e818721d4031887900da071c42e800f10d2247c070885b09da036443580c30e3a129c0df8a9c8187071c42e891f012e216c031887900da03840aa87f30d8e0c3c37a82590dc21ccc476867b10b21b5401a886f001e217c732868f0dba20d43518457035502e6183806d8f4a21da031c0b905c6216c01a886f10ea030c09d85b30c9201b443585450b3207ec5538e130cd6018c38986eb10be1fcc159820103fe0aac41a83fd156225dc327809502ea246419081ad0f12049c06f8728817302e442e40c380c601b438980b910ba0c9c23c87070d6a145417940b981720b8c59e40b999aa21da036c0b905561b0438980c30cc6249c286886d16aa071c42e87f907960a9c036821704c5030e187832710ba306c42d40b98d82003c43484590e26040c05c80c30e0e127c25286810275030e38986c1020602e433182ab0a1a2d54061813b09de3672061c03510de151443a85b30e26144c42f8835018619243358599012a025c42d82d705b225dc4eb41c785f218ec17e887681871b0466a8479039502e615586c10e26003c434830f064e24cc42e809710b60aec16d81fb0172143437f81c7042200f44e980c31069084615584ef1b3a18bc5aa41c78bb23cfa061c87505b607ec01a886f001e21a442f84a9092a218c2e082130a8a35944eb40b98d82116424f84a5095200f41144063801e21a442d8063061e0c9c42e82bb05ba040c33f83fc80c7216c007886900c613b4283886b07fa124c05c8e130c3d02e638984ad08720a641eb40638e2600d44378875001e21a43e787071556192409d8aa7017221ac70984ad00c502e625880b90079027e1ab8b850d4100d6061803510ee003c434855f10ea33540d186e7085a21e42fb8c0910b6036443585f510c6332c04f40c390ba0be4061419b884a0922061c19b006b00d418380c310e61c74152860d03e61fc40e341ef8e2a2c9a061c6d50186072e38f885c81870c1c0618035039617dc36c81ef03e60a7412d822d15562c9c1738879061e294a0f7c0c3060e00d438a887914a62ecc18784ed10b6003c434887501b221ac0f98459094e19f401e898907a2034c4f141cb90ea030c2db8307006a1fcc0e5871503dd072e43a80c30b6e0c1c3f981cb03df21e4363888c839721d40618307006a0c9c53f886b10b6072c4318ce11069072e42d800f10d20dd425681cb09020374173883507fa1062070c30f064e2b9c43c40c389460c1c007886901861aec22d845d0396004c50040c3818621e40418181006a21d40078869092e1af4163885b0fd203641bf80cb8f8221aa061c181006a2cf400dc715003619cc07e4035801e21a42af8307006a218c2a78b3d04c2032c306853316aa116c06181ef03021d8c041837f0bf9030e01a886310ea0c1c065860d10e6170c2fb84250d0a192427a854f001e2cf4130853316aa3dac2af87f3064e38044358391018612bc041866881871094342826b0c96030c65f802119fa0fec4af84db171624fa065c307167a0a742a7803510c6003c434855f01c21e1c12d822d0196071c0f78327028e122a0f7c873084a21d42dd800f10be1fcc43c86c7147e14d45d986510a3612f42fd868b16fe20d438581ad0142)) (q (ReplayFast.packedGroup 6 0x23c11e815a892b045424a87be8a131194008450787ce0514391844705ee06e411e8bb502d9101e2038f3e84a7094c2b643a188b2129c1d6827307422622281c06902dd12ee52482d0896713b408186c4894701a40b941b1840206c2145c603097a3dac17e85b1060e1a1421585b10d0e15140618d0f051607fc3bb876f19a61ea2247c10d09e6128c24786491a0d12c622c858f1455128e08684f30ab62c2c566445388b204543df881b033227e4229449d89e604346af44958332114a245c14107b112062e488ed18060df202ec05d087601a405d4479861e2ac2236c07104c5118e0a28170837706ec29e4295924633d20e0c417052905ae1eb8420817f039c05f415382a60702039c15300e5053e0a9814e829b054c0a6400982d600220b7c16f001105c60b8800882db05b400441bb837600220d9c1b3001101a6034800880df01bc00440f981f200220b1c163001105a60b48008837306e400440f781ee0022038c071001105160a2800882cf059c004413d827a00220b2c1650011050e0a1800882830504004445d8dd61472198c6eb0661114e375851680971bac02544458dd619da040c709010110d63808080885b1c1404044218e06020220dc70701011066285808088171c5404043fd8b3602021fdc51101010fde3388080865b0cb4040432f865e0202195c32b01010ca6194808087e7143404043eb8a2602021eec59f01010c9e193808087af19ac040413b827602021eac6fd01010f363898080878f1c3c04043b38aae02021d6c6c101010e8625489ca8737384446b437d807e231a1bcc31b1c850dde7208c68842316dc108436d8b862ada1b2c34714d90076041801c843f113410f402180422972088c2a502210cf636386f482ff0c740bf4013858a004a190c2ab12150c7e15287ba8487157c12143118ba63b4a01cc60d00710bb60fa837880c302cc03042eb8d6614c463942d98d161a1c212860b122902c6058800885af0be446842cb8a060202160c0091076107c3ec42bd8e1e348c040404387ba22fa020c04100862b343fd42a797560b444f88e810e150a8e17681aa810b15347804067810a190403381f104c50a6610c8204852718ec4a4428f8ab6229a13ac7e1095a0dd421c85d31c3629942bc88bf0d6e29c2139c507010109c6212868504d620740c4864d00da018c67e81ad1a822a6c68683f307f5018e06c806284a31b1c18482508183132c06042698d8e1c7421f81bf0a1214f2128c251001101d603a869682e705cc00442678e3a262a01ac71d006909861d9869a84872dd46bf897a8467255c01588b4845306d448a42258d661adc3698652837b0c2417e8307001222f40de857b04ea1f6c3c687d4844308b455582e6842f03743f342118b7a170c4b6873d122907be2808aae831b24f408688a68237063463a87e7023507ae3fe89050aa20e420e5c35d06c60d9c3de41c78a8e18042b741b58e2e1b920d5c64103e204ca0cbc1f1052104d615d84fd0f8e1d5c3d481350bce30f20c0cd9114c104e60aa8365194d045e0da818709c903f60048451136102060408980817f068406183ab19fa131a040c837010202e65fc86e4810321f44be80810b7a16dc2e1896f122e02e44a585a903e600446b540b990ae21f44be80810b86245c2de896f0b6e020c2d788b7056603bc16880bf03ba260c2c1879f0b9e0d5c41182f9060a27dc31188d3001215a46b181450f85020642b88b710fa25f4159883101720b444a88293130602040f281df002204e412681e308561094061886480fb0acc16881a9025a007c44881071e9625440f080fb134e0f9439587c900fa1cdc17f842b00ad020645b885710fa25f405c8293130623fc418808117a203ee4a882b305a225dc049897103c2030c06c85c901c3131c09440d9835a33f45614081916e0acc42b887d12fa02e4149898312a220c42c986e712de17dc4bb80c30102032e0d68cfd02590206040895f160102e6167885701de252c06e8293130600442c9896f0dce1fdc2fb8f6314dd02b613a800880230c140088008811b03c45d54035895a18ac146401b837a0022007c85512ae3b644684009906a00d4437800912ee0acc42d4009801221cc01a822510ba21d4007886910be006c1878327017221e442d80d90566076c435818108b2129c57e86c701c1006e046801b015902e643a800910e6023401a822510ba21bc2de800f10d2217c3f9830f064e247c43c885b012e03640c486171cca0acc0ed88e911da21ac081810708b207ac431842500da181442181fd134102360048873006a21bc43a800f10d2217c3f98d17060e21dc42d8cd5034621e4175808d0622218a056c00910e600d4112885d10ea003c434829d05ea278c11682350462216c05682c70fd202e40d180fd0c7221e406c80ca817300244398035044a217417a8231015a0b1c3f4885b046a08b443a800910e61aec1598035044a003c43487f3108a02e443583fd096603645588acd06ee09b447880dd075902e635d800f10d221140048873053a12a443180b916aa1104264850f09da02546538067033e28e205cc875001221cc01a886f001e21a43f9879b06fa21dc47880dd12a2308405c40ad801221cc01a822505e62172017c64d08d9006e0048873006a089442e800f10d2006c16382c505de1fa405681a310ee) (ReplayFast.packedGroup 6 0x1a4044850302e603340a883e7156a152a275c327001a13ac181c303166513ae28581bf064e0c1c211c0690a061ed40b940c98816032421686b50b41053e205822105e20bd4163814e88130c9c40543a182060e844a4440780360d0a08dc4a704e60e8408d853a880b102c19382e687eb1924040432f82762592170c32f05c202521e0c1e51ae10d062de801886670b2c216421385662ac42c7810d061e07ec20d8f5304250af609d878a82bf0d74548815f163909c60d1885484a732246b7418f810a0252014c35d0b82094c6d0400d801a25b4184802882d70cb40b54163879a101c1d14029801a25b4183802880c70aac27780628193006c19382d480c7102c2c64029801a25b4275806300520ce41a081b90366032404a4029805202b40c74063801a25b42758063037206cc04a8641123e032611682f5028205940cb86370fc5018e006896d00c613aa042c735045a0b8417a82c702ca058c47889cf026500a6006896d09d600a4006896d12d6250426b884d1b8a2d4c67981dd0bee1b5c14e81b90366032412d40298052102c38e82711282021446488ad062a0af2042c08504e2250400d8735031f063c07b80f90fc502161388941001a25b400d808509d50af64268969001a25b43638d230ab6253c25387ea810b021448f4271803609c44b5418f82da05cc0a0859a8053063c0144271801a1b5c4b6418f8036018e4b580631282021448f82e6810b01a42818173028a050407c80130fc5018e006896d05ce0ccc06840299192003417e896c803f10b41a184190c8100360068305001a1b944b5871912d21c6c1e388eb103a21340d480e7112204b408188ad005605dc5038107129e250400f8721038a00a408a8651010900a637283c70e362134006896b115a1b9c2fb81a918b21c644b4890d1b0209c2006c8ad001a0be446486e7001a1b944b5871b078e213400880ef140e062412688eb0e3225a45d5881d048e1f142d284890056253c1c787ad00c61714204840508020f040278ac3033e05cc0b780290b31018e2f685eb0cd9003637283c712d61c6c015894f0e3225a4475881d109a0624031894108b2003446486d3062a0af445d8c3f13b60c5c73286170aa21fac081842309da12a4252890d1b020e145638e351c920fd4036400d8dce1e6c3128b61028a172c0dc818f001a2652031c6e50e360f1c426871912d21b54475881d01de281c03188c9062a36c445d803b038a041c0d68ca90e41018e372896b0e360f1c42680ef140e07740c4802b129e1c644b486d505c60c343bf8739053a1e3c2368b6108be051426486e709da17dc2e58063033e0e5c0968cf71a9d11b626f846c8b970514281816f123e16fe12b82f48b6b0e3c2a88489068a07e410585eb088916be077899e80c720744868d81084a030c03145a592d224346c08b008357002c11f81aa8b470c9c21044f18d8e1334278842e8b43106c178842d0cea0eca28ac41b08420eb428a459f80e205ca1bec37d0ebe049a2cdc06f0fc5150e2db86510a8516660a087e28b2b111c09e80948b1f043416f458d82761a7c21f83a28af306e404a432f865e15e2170c32d05c115e609e82f2885f232c21743a38766142c1d14571883202222b4c273085914666c0801912d616fc489438987122a9a006c79b01f201bc37381710c4a051400644cf827610821eac08307662c1c31383fd03f214641c843a382760f34210438b88b226221b5c8b5122a000447d882d10aa20cc0d480e71122254426e84cf1a1a04b418281070b96014c4c8890312be210c0ff80850bbe2762170c22d05e10b4e4b6836b010624542eb876512ae21541d18949089622d40868acd14422c0c1c2838b068a1e8c1d9876d05c20c6c377820505a63bc21d1c0830bae0dd40ce8a6b0ec6218429888b515620c3c18282f90af623421b5c91503f622d41b58957101e21521b5c8b512da175c47d882d10aa0dac25484ab129215a41ea436b916a020c104821103f60daa000c5bd0b6e170c4b68083122a15c442a800103f6082445a880f12ae12ac108836b87461692108c46101ea0d4a000c5b70b7a25b404185af0b8624543b289570ae2215445a800104222522000c10d0106112c0778be113ee37041c2838b068a1e741d9879305c20dac18d8acd000210c22b8c5c3122a16f44b685b7010616bc2b8876512ae215445a8f4b005604341d98691070a2c0c2488949089216a41ba848301ee19e22b8c8550b6e170c48a85bd12da16bc2b883d590aa22d4104820b03f6020c56688e90206043418789570cda0f5407a886087ab22d40fd84610d8a15e42bd88d11b620fac1ea809503720b9a2bdc2c702820bca2bcc2f90f4e23440a082f48ae316dc45a85bd12da23ec4168569129216a418281f28ad33cdc1cf4563861e3c1a2abc06900de247c39a8861058e05042234531856622d228ec0e701ba0acc2a28397090e14c442580530a9e06b42138d41044e14722a7c4a700363b140b94531890e0acc2a28d6513ae014c10b8e651a8214761ad89388963129c258451b90c205040b6451984e60eb421a43d184e60eb41e8451790aa25fc4b6891501d23682289c00d0af2005c00a8355076914461d984208a1b129c2a884a08a170cac19480948333176421c871d13bd064e0cc819288a712a4229415b84ee18cc1c9408f87ce)))) (q (q (q (ReplayFast.packedGroup 6 0x38605b829d015a0b1c409806f03e204cc177816e819b0bf400a407d816e005400c82a50146202a003c0150612005405b800710a6003403e8847053a021417e883b064e02b405180190c0602bc2cf80cd058e0c0c41f81dd00de00241778132819b0bcc1788145046a37ea057c327036606e40c740a3864e0f340b582e70d6a06e4170408585fa107a03ec0b7001a16cc2e0814f02c62102003c00d002a02dc05c8853000e0bf456d829d0dae20ec00c81b902d61ad41704007802a02dc00685b3029e0e8c0034077991215bc616899a802b10ec00a8511001a23ec41680b7017201dc0738085081a077419380a3079a25ec03e88b48147039c14e88fb105a0d0c45a807d1ad200644ab83ad085a06441f981530e9602bc1314085940e22d203bc43b10a9005621d88b5001a028c21d85110172215404283cd029e25ec05b88fb105a0acc4bb8077002a109409080df019a07841f2876701c22b341dd88ec81c3042c07040cd905a23ec212812101be0acc4bb8bad023e2b344768f5103f609b418780cd1536329c1138e3902aa210a066c0dd105a069409180cd0e660e9c1858bb6823f1094085810d023e04741b6822705fe0d6c5754121856625dc503895101c22b344768f5104da0a12070c1e1021a041c4d383e50f921e7417f838d02420e9a00ac915091213ac56688ed03f609b41c98015024e06b40704015853a037406f80cd0256013c10d87d3067e07c4430859f02da050c00a40cd91f620b40cf81ad034a167c0b9816d0e82304c037814307ca070c4304077814610ec006851110aa02e404282b312ee0f340a7897b016e0a7447d882d08ca15144c88077072e11cc023895708b203340ee81e1059e15c40d682bb8b9204a473d8acc819b0eb41cb803d084a15144c882b312ee28145038bad01be033456681ff126a1ca415d8226819b040c08e8ab280ef15144c882b312ee03340f0816901be269c18982bb0af1015e03b8056857706b40d282bb06ed0c4e08e857882d315c40d685c901c10336159897713ea28141fe8605061a0da43cc8782810b02dc051843b053a144405c800d010a05a44bd814f062606cc0dc8335019a0252189c855116a0acc4bb88fb05ce0c3c28588ed012e01a415e8a0703ba078413185c90bee030a15ec0dd02e505a61d9829d062604ec19782bd02d60e5c20083a30886108c21a4085853a22d4159885511f620b423285b312ee14a4173819f036606e404a8265010a23440b4897b0af228145038bad07fa0b9406f8683126915e6159897703c20b3c2b8c127020e172439480cb0856089c51243fd856625dc4fa8a05140e0b94302822f81be296a0b4c29d0a8a16cc42a88b5056623ec4bb852905ce06e40d9809502d20f5c20d83fd122a00f4109895707e608bc3a58d8a87fb20342fb873f0e9505a607c80f702d22184115829e87270ecc04583fd07250c2e1d9808b07fa0ed404083851e21028e185843b1292215405c800d116a23ec41684d90566395c36681a901e2279c6b7835d03c21ebc09681a1011a028a2b4c63b00310c2e05b80b9001a144421d882d11f6252418583cd12f6215407d88b48a970ad455f8e82861721544a488fb105a22d407d801906160c4c15e85f7021d0c2e45a82b31292215407788fb1ade079c29482e7033e06cc0dc8127012a04341eb830b12ad14a61878a630a1508be3a5826304b601a4038850b18260b9c11781b30129058e09d82a502c5145602080fa8a231444372897e8a230f1c4bf44eb8206043408a8956899f06cc2bc40b7860a02da189c13b0626245220cc30710a902de21d800d03ca133c05b80b9046e053c00c83070c0e20b447d88550a622de44bb856f070622d406f8549018600142e4876b040a2b3211bc307046e0b5a1d1c1b907450c4e155816285770aec18989d6816f02e400684cf016e10621bbc91906ee1d0220ccd1708320be4468830512f608de15583cd064e05ac1a186b513c606e417885150b2a08dc319441983ca106208cc4d901d2038c08c40b7899e00340f283c7016d133e21d85e282d70f34193816b068610b40c8857888770f1c37244219166130c50344198c2227d2051c7370f8e015c27f80a30a510cb60ff81ce81c32544070423d82821af417982f7065a17cc11e4407804215b21d2c3b308be0fcc1c784a480530d7410f8c6109aa00a203ec5bd01ce01f2048c4d9012222444f38b531b5624041b381e10e9903ee07785bd01f50e861b381e714090b962a282b303c207fc0e782e505b50d061b18c60866701bc40941af85d22de20bdc3a50d1905e615980c3035e05ec0bc82dc86530ecc267430b875a1082181c57506ae23c2066c3dd0a21032620580c90ae2101a05cc0b9019906ee2818bb102e505464aa86cd128d053e1a0800c819b033445a815103760c1406688b502a206ec0a7840c84e70eb42b441bb881606dc0dd80890832032416b41bb8816101a0dbc29d080d0546193840d0a160c3c06682b310aa102c0a8843f1562255c13981ba82a30cd4285830f019a0acc42a800d12fe23ec416840b00322ac44ab82730a7a10ec48a82dd01260e82066c0cd001a054418181510616053e205822105ce0bc40db86b50666053a0a8c40b080e0c1c14e40cd819a0c9c181800c819b0c1c20583270656142c19484eb037e033421f853c819b) (ReplayFast.packedGroup 6 0x5dc6b78e7117560784062816a8227001431d88548203251c03bc0770986040403b89470986365a080c00d000e1b1c5b5856b170d01de0038005053a003447b8829128e22cc4bf885302261e9400c8077020203bc08c84cb09aa05d4467812303ba00340028a95061a17e43c2893082eb2f0461f89db1906148460f41199e9a003203bc913000e1e9400c894710a622cc41488f7001a03bc1598f4512aa01dc0c88e571ae2078473881750c9a04620bac007055a00340f082b309b2395c0778005173e39c40718abb11461aa408c89a70dea17a43b8831b044501de4598853128e001c7a2895502ea01dc46741759166214c4a380071e8a06444aa40778f5a1e94002829d000e048c0f8820f102601dc2bd411392fe044c00c885302ea251a0e6c09502f308b417a4175801a16c4459882911ee001414e80ef140e07740f08105119e048c26c8b9f07de11d2091c46d0f1e2cd408fc6e70dca0cfc2e541138e32001440241059a46001a002c3070009036e468831501b6003a045c7410dc20f943b482051bc101de24487650b56022c1408444808b36c418b8298800b0014006804503ca2dc40ba8077001a0114003821303ca2dc41cb867b029e181c50382b301ba29d418288210ade2eb400886a90a9225242a7827112ae037c08681cd126901de006804503ca2dc40ba80450cf6084c0a7800d03ca181c003856f0d5620841ad842504d60e0c5d68e9b13ea00ac5038a75060a04e45bf89bb194e0e9c091817880471224255838f0f5a1afc1e1846100b60d4a002c077000a05d403b800d03ca0114109867b029e181c1298270800b00340f280450426281c06e882106ae00140088915129212b42424005801a011433d8213029e079430380070ade152450388210046030c74d82b314ea345c07780e50c5a0014395876b0ea60814089407780ee228403b8045000e084c006860703ca27d408f810502f7229c22988a8820b003410980450c0e001c0f289f50cf6053c2798a7d0de61954511856f07061aa42468105170105d600888b4823f003410980450c0e079433d814f1d362eb43fd811f107101de0ba891500ee00420bac07702ea001c109802b008a003430381e513ea0be4008895702f623420bac011129101de00680450c0e084c33d814f000e3a6c0ba81e50566281c0208e5701ca030403b4225852e082c11c855d0505084e18382128433068c4bf421384261194008897e8173255405c8ac8842700340f2842083fb19243788cdd0b55073e38e801b0599071e0838e5c83871b4c32341c181d206a426c8e8883230e3c0c7c31513b622ec11284b2826f1cb44d0875b026e2df2022c305008902ae0d68053084e02aa0c0cde1020e08147a8821880a3001c0068e0b134201440838f5082eb1354309834082d70afc1f289a10f3a195c1c44045860e011208fc0ef1ce205d2035c495016e1efa022c019008a01ac0da8271116a00340da85310036079408f8949006a0b541878a07156203742a78956823f0f04006406b808a047c4778007003200340f282b300561e9441688fb10aa255c15584ef03120f0417c8a0712ee252446880df02f624542e081c700d617dc309824503021b44156816b0c921abc34d841d06dd060600686130566079400383cf0e1626844cd879d1cfa073c1c681fd158e2672035c00d0b82079453e856f00d60d6c0b5417b88b215441c784a9092a1c8c25040458032047c006804504e223bc38e801b036a23ec0f282b31ade2524166891505f22814468836103b60b52022c11f008a23ba0bac0ef054d0116003800d0b6615140f282b3005627d45038a050c26008c1a38041048a0114008885512ae252406f832d14b60f9439587290a390116159800d03ca35bc00681e5000e16cc50283470742151402289f50c02184c1598a0701ca11ac122877b065a26820b5c007001a151c2a4899b136a1ca40c082ac82a70c6c263413d8f4a25e208fc5e3019b1e9400c40b9928e25546b084a9103502de262816c81470eb41f9842c80cf06940d6852502f50056096812700a6043408387470e89001e00a83090172005400680b7000e019c0518041019a06cc0dc8335012a03840ee811f052208b4090c16505e9033600680b9002a001c03380b70146010407081dd0cf61b5414e811f015a03340348263026608d431e840102de28e424540e18c063dac2de8b7901d606ba066c0b7001a02e400a811f015a0a743018f6b0b7a3a6c56d82fd0cf61b5417082b1058e25dc0d781dd03c2033404a822d0522096c038806f132618f2066c0ad02ea04f40668803114e01bc07040cd8186033208fc6031ed616f474d82fd11363b5c0618977035e078406682cf12a1033627280cd035a10ac67e83bf025503362e48376814700641e6804105fa03340cf81b303720cd404a83d7083613b4296841d037206cc04a83d7054a0f3434e83cb03820cd420d88ef01462d6c1d1829507e6013445e82131189033615283cd06860c3c193850b1172226c76b809700d225dc21e89d7117a0cbc2e0841d057a048203ec0f91025019e05b80150daa01f433d8409019a233c0568067036606e419f833b012a0b8411686b5058e0bd42d1816507ee0904099863d03e20f62070c0f90011019e05b80ad053a038417982e105e205040a28069046a204c59a843700cd)) (q (ReplayFast.packedGroup 6 0x16f401280051d7203a4369831702161c6c37481b70bee0c3c5c186170dee0494630836306ce024c077825318be0c645e4837c81271b4c6d88e410c8a07240494125804a003425c8a1906c603bc678410b800e003418b8eb9105a22d40778ed71a46281c64281e10c8903a600685bd000e009400288d10e361ba407781b70bee137c312830d061e33c45ad87810c2e0d8c25b872c8127276c04984bf1881024e4948c171176276c61f810702690096012800f0346280a012c309004900fe0038b57001900961388005012600fc0128019036a1c7421c82a10e9607bc3668956817f00346d585bd01522d4a01fc093004a006438e800508720a842fb81b511f620b4138800d116a0acc01f85b30c56099c173847912ad00fe15984e309a603a4003800d04a6079c0f08cf102b2119c2b28b7d0d5e1b3c4d04025834609c400680e9007e2f542de8093072e042c1298cf1004a078405f88b4812709c4074800d024a024c5468046824b09c40748007001a001426984e30126006402381b5054a1c742e0835d105a23ec28b8a1505f6057c23885f703ba079c0f0825b16661a9422788b513421ca411081a11cbe1f241878bd70df5024e13880e9001a2f540888ac10d5a00fc049411183462452054c00d03c2001c4d383e513422894326861717521a14054884a821718142fc89710d5a0adc15c8c5f150e134c0eb407b800a001c00685450ca226442724061923e1bb2026c2e3123e04441a1404784522442007c047095a001400782190612006c4058035815a01f4092400f80c200d40078005053a011c256846505fa0c2441d87ff1136016402684890c9201ec08583d280f7122448287d30ffa0ebc5654061800a0b8c01a800f008e12b423283090036010402c84890d86049420f810b0c920184026c00d000e180c2de8005018601ec026412582e612140b6806f02820d3a085c0f701f20d541a78351159607e2026c2b3001a180c2de80071d360c245ac82dd15ce185c2ad8107021612e427e84e70f92269c71c400f806a011c0268007095a068c45a88d1062a348c36987eb001d01361388035001a16f40038047095a0e5c2328005034620b447d88b5056625dc02685450ca21c944c881db03fe045c18e84e50bee181409281dd140a08bc503412583460a74256825b046204940a38b2f10c104963ae809b10c1045e2ad849912ad0136003800d008e068c47d882d000a0a7424484eb0d8623b418e831b009a006c03c8132809b2b340fd82b312ee039c50381dd03c2086c045804f034e0492023c04d043201340028271022e011c00d81a3026602b403c41338aae05ca03cc0f701f22182023c0e7000e003401a85bd000a010414e81a311f6245445a82b3140e06844bb81e1008e04cc0b580790caa0de4061831b134618142ad8e47083a255c27684a70a7105ae0d083ab00a6022a099c19f155604b409382650805011e47d8007001a16f433d80470e4a07ec2a280e7122a22d46b2820103fe281c1d581dd1cf1045e00381a301b622d2026c04d000a0c2417e801b119e034e056807d02da05cc0a0833280fb03dc03e404d806a0c24002801b009a010402c86c301a605cc0b6806f0282236a069c00d05fa001c36383090b7a180c00280dd083e03dc07c806106a20d4c061850d0fda0df2030c0f701f2200a02cc00d000e16f430186c7000a15143288a53022e2eca026c0070d8e00d4006830905fa180c2de86d5000a20ec3ff804d094e377476b889b1562030c086831d06fa139416786f102f9013601a80070d8e003430185bd05fa22f4026883b0ffe0c2400d8e9b0daa19ec0028ed7113625dc06180591c7e01840378485159614e406e80f709da0df45bc855913c21bcc08581e10412192404583b500a610a4629405982e605bc06e80f701a60df4552810d07163772026c0070d8e1b540068aa907fe377201ac03500321c74026800506120bf40db801b1076107c251891e809b11bc003871d000a0c240db801b05fa0c3c573855b09da14ec29e84a7087e247c4624035803206d4002871d054a001c42a88b5056600d4026813312ae2ac42c78929061e07ec46880590442093a099c4ef094e219c38e843312c5013600681b512fe215445a8007122a0acc47d8545009a255c086838715a62ac43788492809b1164253803d0e3a013400d854f082614ec2a082eb19650136159800d12ee1c7400282a501ce103450381db03ba0884258825a806b001438e82a5000e10e40e784ad0bb20c840cc874b0796105c01a85410a6e012c0df850104fe09ec0268759078a01cc10a81328247001c00682b312ee15142d98123099a136c36e89f505d215b40f0836514b6195c0838a971a79048e15980070d8e00342a286af16b23d0c30784f1085e1c2c63c8457154e1bc416e41138052040400c8005054a00b4003800505fa094441d40298032001414980290032044c0e088ee8233001400386cf0da60d7a014c005000e27bc0808019001a0acc0208e5702320d74549892b043e31540ee81e1005217dc731825b0e5208743bf8113031203141868727188100a600685c100510466159800d000e395c020802b000a398c08c87a50226255c48a80ef02ee06241c78a071ce22eac0c781e1061a04dc062877f0a8e0afc4d34119856600340038e57008200ac2a2811301de) (ReplayFast.packedGroup 6 0x2d647a1860f004e13c406f81070f52049c10388ec805f0034003800f056625dc0c4802b0d8e16f43018535097a00bc07082cf002f078405e40158046252440880910026229c00b8059128a00342d98545000a0a740078007031200ac49e86c705660bf44bb81230d5e230c1cb844903b600f425a8015007603746598a0713c607740b38145104a098a00ac00f001a008c002819f036606e404680950bee09947b582e90029005e01180130122229c04c8945000a0a744a482fd11860144026801680a30014011800d001e229c408800705fa230c36182b312ee0624015893d0d8e037416881e1013a133426d86dd00a217042b089070d5e039418d808b035a049c083845701db1cac49c40e5800e0cf40fe8ae680a3037401188a70566001c007802b127a1544408800d017a0e5c02884b50a8e1abc2248cb315fa0e1418d8ac7011502f60078007017a038e083812711da04a40d68152817b008c006899b14b615b204ec0070d8e008c408800f001a00145ac8f430bee183c013875d017a1fd204cc0231292003c003802b102200342de86030a6a0acc01780c312ee038417481e102d102464bf88b3000a018404880990032202c056807d021606cc0dc808d012a247c400822d028a0bd204cc0070ca2003400786c70515024600280610122006440582a50d8601f4026810a8123024403040938d86024a048c80b000a19ec361807d012206cc0dc808d066a025455a8225045a2cd417a80710282024e0cb88da81230014085408d836606e4320891f012a08b4090825e8077008c00280ad021d004e01d80050046001c009884710721e6c31d86e710a218946fd8d230581004e01d800d0a8a001404687ef10aa214c2d9829d00b20bf4428883b083e004c01281b30372025448f822d05ea059414f4013853a0f9c20b82350026096c12f81f100d220fc1638588807700140078007001a00ec429808d10721e6c373802b0c4a21246fd8551013a0b02046c023108d01ae0078425001a0e9c1b6838d06b60e72030c023128d00ee3f78853000a008c423885510720214003800f00562124002829d0046211c006803b1082170417e883b005e214420a8025009b06cc0dc8095123e03b2012c59f004a05b2017c0070d8e003c0068603084a14d406184bd027200bc342403b801e001c03584a9091206cc0dc8a2d0b8e1d92012c1451bf5005e0028023082a05cc0b6810f00e2051400b4023801e1194011802900760094006800f00c2013428a87fa80c339bc01d404d80760094006800f01de03ec0488005001a00ec007802501f60a7400385bd01de39c403080c10046013406c825319e207742b2807711361b4c18b8bc10586284203bc46d0f1e047c5d04061801e0094006803b0046145445a403b804a00342de803b001e001c26c80f11576232c738808d013230bc07180411906284437a831b107100ee003804100761b4c5fe806100ee001c020803b0da62ff403082b505a101860078025001a16f400380c10da6039407982cf175a11a40e581d28077010401d806100ef20e400681e7001e00942de8bab1ce22f5401180a9023231542b282be80c3003400780250b7a2eac7388bd5004600145d6835e8077010416780f301ca003c0128007001a16f475b80c1175a008c00281d306c60d7a012c00f08ca01da011c0070d8e1194007800d1bea044a007c023001e00944a34023804a22cc01d86d5004a001c049871d04fa1b1c36f8005004a0184003801b024a042c01d84e109a204d41cb80930566162c47b86c7001a008c2a286510d5e16c422581e90fbd008e09a8397000a00940308007024a02b4159885300761b1c006802312aa112c0868ab109221abc566831b0a9210c2011c4ab071e154465986b70d7611840118037133104d60128007001e018404981250566214c171803b0daa1c7413e858b105223dc00689130a320d745ab84d109c2108472b800d03c2001c62589a1026e05fc5be4125804a202c01d410b82e605b40378141028a004c4094093801e0094030801b000a06dc04988cf017f247c19280690a060a8c0dd409385fa00ea030c30900770864012c00f004a001405f803b00c2053a01dc03b001e211c0d180bf000a229c0498949004a006c46f8811001a01844a280590d86043c06e810a821f05cc0b6806f02821fd2085c2b312ee281c0f080e880c30a7400d871d00c210fc0348a39037503a6061848119fa173409640bf801e00ec0d18dda8127001c01d800f03462524012801b11fa0b5418782fd051e230c49e8269123d0136006800512e21ab454383670a9500ee01d80250036001436b403b804a006c002800d0076006438e827101de03a404980bf021e01340238069087903a607781b50d9a2a344ab804709560a3205fc005004a1c74152827101de006c1a18007001a024c087804708720664190853d05021d2c2828330812706d447d882d0bee0fe419089150b820d7450a847103c2079c226844f1ced00ee012800504e2024c0858125001a001c2de8c2f000a0a74012801b01d231841b18367017e1c6c46c81b7012e0c3c02080ef00762d4a05fcc2f105a02fc2268c5e821709c400685bd004a003c00281251cc603a40854125803622d420885cb104d042e0128007001a03bc12982b3137e0e62074c041056625c2049c007001a))) (q (q (ReplayFast.packedGroup 6 0x2f624d800281732bd400140a994d6000a04ec6310005026630e80028127188400140918c46000a045c5830005021e0f6800280fb07d4001407b8a66000a03bc635000501b61bd800280d70dfc00140658afa000a030c57f000501662c2800280a3161c001404d8aaa000a022c553000500fe306800280771754001402f86e2000a014c3750005009e2eb80028047012446840178596116c1e440138006020c2c1837b07a9003e19380c8801b055c00140078bea000a002c55f0007004c00781010046004c429800d002e004c001813d0b62001c4aa8027000a244a003c007093a003a013c4a908b2004c006813d0b6215143738d4d08f9000e0098d550005005e00b8023802622ca00bc01310a6004c0078003002e3d2c4aa40178026003c003801712fe1e9422989130a320016009813d10521b9c2fb800f084a000c07381a9000e001409681a100a601b2009c013107a004c003800f113a00ac471802311be0d1c1a4800d0006001415988911786040c31d88f3029e32f408a8cb111a9008618489148027000c0118013108e342c453800f000606a40038c5911220c240118811001a0acc5038107190a009c01440178612000a009c00f000e003401080170dca1c64428814f107200ac3f78013018e0a6a009c00f000e008400b86e50e3221440a78839005621243f7800308a62104212813915162b3c0078425000e00ac0028685002601b2010c017000a000c007863b029e06a4073812d008200340118019131a00bc567802101961514203402f801e000c0d48007131a31642128ca700a613dc641813e8043003c00181a9000a18ec00c898d029e039c0968041001a008c56780cb16f200fc01081e103ce312c0324017800628340078007001a000c00281a90612039c41688b505660b440938c5912ee0a740838017004f16f44c680a8802f000c073800f0352001c0938107001a0acc4bb8309105a0b440f0872b07ca008c62c8f4b1cba1ca40ee812d12f6009c2a285b30d5e24e43678016804f013c41684ef09d6086c48a81fb00a6212c4744017802e13742b683ed0a5d005e00780030352001c62c8005010e30ec1fc852e802719340094003800623dc001834d068e001400680170c76053c567856c802f000c47d8003000e1b1c44e834d06961b2a009ccfd00d5000e01388b30006009c0308005005e005c0828829000a000c0138061005e001c0098017001e2e74026862509be008c2f280b91226003c00383150da6001460b8db111760c5c4ed8c3f0c2e07ec08384ed0c92144c522812f188207243b9804501d63082017c8cf0dca1b9c05687b900fa172c0a283390b7e05c2013c013001e001c00680030046005c2de802f1022229c0c482b312ee009c03d80c3007636c46d28644809b1b9c001402f800e0034009800f0006005c2de8005005e0104013803b0da60ad418b8bc112ee1394328864d009a07843228051035a1d044af83e5110204c422a84c080a3003c54d8064809b003400382b512ee01040028b790ade15d406e854906ae191453788270dcd00ee0018017004e0034009800f0b7a010436a8005007601440ee81e103ce06b40d2804d018601ec045402f800e0034009800f0006005c2de8005004e010403380510da60ad418b8bc112ee1394328864d00b2078401f8065084a329c113868d09e600ba032c00f000e008c450817b09e60f7c48e839a80b30034003800f0b7a25dc0118b791c7215bc2ba80df136a15246538a5a80a3001c0068013001e000c00b85bd00821b54002803b03ba01340c4807b007d013614e8077113500fe00681e703c2001c00785bd000a062406185710116139406f842b07ca14b43b386f11ad900ee006800519122de42b78977061a037c2a48bee805f01940354027959e000a00bc0050ad1005603482628007004c0068091002a000c45a8007001e0acc4bb802b105a005c2a285b3005e009c468402f801a1514011800f000e0c5445d81c305ca39940e34027800a0a7400685570c6e0a7c03c822d099e04ca00bc013001a024400a8003116a001c00782b312ee00ac4ab8459105a008c2a8801711a21b4c18a8c3f1b6222ec4ed81911cca0964081810709da245432284a50b8215240e283850ade39f41f88026802f001400b40278bbe1c2a00bc5570d8601e40998171036606e40a080930129000e00386c70026003c0068041000623bc2de8603007e14d425e80e1059e2484065851e8007001c00786c7001a008c0158189056625dc00185450b66016409186af002e133426d86dd13ea0ba40f08e5d020e37840938f510402148442186570de5005e15980070d8e003400785450d5e008c091897703122d647a180270c1e041c6f084551ea208044214003801e00bc0018017099a136c36e800d0b82001c00782b312ee062401586c7004600ec0f082cf0ac21abc0718e5c80770034003800f056625dc0158023140e037c4cd8e7d0ae624e43cb8368802f003400382b312ee2d64013856701be281a001c02f001a001c00782b312ee06240158023002e000c01384cd09b61b740d7899b03c2269c0764027801a001c00782fd0d8e00145ac8f430c1e009a001c00f000e000c0838181063623b200bc2b3000e00340078977031200ec26684db0dba0ba400b81ae80770034003800f056625dc17e86c7000a) (ReplayFast.packedGroup 6 0xe44032800d03f217dc6e3801880ab0a74009893d10220ecc0418163108e0064558818d05be07ec136809d02521d840278385075e1924675812b0c5206040d685230bee257c3444033860e00cc00c82b30766004c0bf85f700f6024c47083f300aa241c2e1842505fa1a144618649064e020202ac12316de0e92019c3b3002604ec1e6800d0b460c02015c2c702ad008e01180a9032e024403b801300ea00ac41c8ba101de0c1417c889b028a01fc158899505a2077401981208057008c0548197012201dc0098075005602e402a8d11060a03bc50382f903ba23140a2807f02422654019c037006605c205cc0230f4a02a408c802b032e024403b85f7002601d409e80190082398c18280b90b86109409c80c101860e0c34289bb1982320a05cc0131cc6020c2a8804910822c3c45e80ef096e117c0a28a0702ce13240ef80c502b613b43d886f68153008c03a813d025a04bc04180b9069e04c40ee8357015220e407784ba815302a46b880548153020c2a884610092055c1638d71107500c60f08b86804702a408280a9004600c42fb8013060e252442a88b501e6070c07781190b2200042128a07048e1a32018c01301520c1c4a48855116a03bc0188a068153008c009817f0bee01ec0498043172a2382032c013035e0a7405481808047004c1f383db0106019405e81050c4e154433d84ef060e252442a88b50a6203bc0e082d103ba008c1f383db0026020c03f8145132a057c07a80d6817b019400980bd0bee015406d8125023608ca092c1450b96041e0dc81b3123e073205ec065007e17dc009845f017a046425a810702371b1c5c38dda8233020c2da40bd88be154404186bd132a004c041816b01ea0d5c1c08037017a118a032c17f00ca0412083c8b513a2234203fc507028a01fa082c3070465035e1ab8381006e02f40b840658aa2020c22f86bd07b6004c09e8131025a0194083807d069e19b44ca80d70c92132427686f31a7a31fa06dc30911223c5c45a40bd9a160c244f38948816f143c0c9849e816702f4054c38104c5027e1058132808701ec0498c12803f102c193801e80630774098401780d603e40ea40138062005c0098510802f010c00b40758022064200ec3c702f5005e0188013003a005c17c8305001e234200bc1af002d007600980310766020c0318915013e00740008425027a02a403a808708a2218417c830511a20b1c11e4075827a020c059401d8766020c4bd83cd027613bc00e8075086a07e40e183f30721027e1d980b712f6000404f40b7879a04ec0a94063872e001202ac055107100c601880438a120642009c6d5060e004a01dc03b0031004e0d78043016e00c42058125027a018c0094043816e00c400bc0db08160ecc041813d0152010c22d80170596265421684c90656035c0a640db881604941d9808302360e4409e80a902d6050c1a28209069d027e212817f013e05aa05bc0b700620c1c18482fd01b604941d98083027a02a40bf816b02860d3c0568161117a109404f40db8316006205bc307035d010e0458113020900c608c81d3116a010c182897f10aa02dc0ee8a0701ba0be446880db0036085c0b9816d12ae00c40a0856311ba074443040db92fe25ec000802b12ae001c48a8425049219241078134816f25ec09280b70036036c0928083027a02a4098808b00da189c2f581eb00f2146a05bc9150002020c015842512ae154409e80b38262027c045404383a6046405984ef0106010c45a80b7038a0be4468820f0152021c1ca88610e46304a05bc1dd09de020c4bf802b12ae11642a880070092281c46880dd0c7e059c16389cf03a902ce0e9897f02320c142778083011601ac0a788b503ae006c38e82f911a226540a2816f016e111c059847b12c502de22d8145016e13220ebc06b08b6020c01582f912ae23442a885fc83a70c1c08c416f828a05ba08cc00d03a606bc42a81d703ca0bec4688083027a02a40bf886102320b1c4d588e50c7e278c2b1895683af04940eb41e5824a020c09e80a9028621820f0c5f702fd075e005813d053a044c0eb41d3835e00340e98083027a02a414e816b0226075c1a783090285075e09e81eb0fa633bc222414381ee05ac09e8113020a0a7404180a9028605b40d981b900be0254105821a83a700a40b5400399b6000a0e7c8190005072e1088002800b001416941c98622000a021c0430005071e5388002838b09d400141c38486000a04fc09f0005062e0c58002837f21ec00141af83e6000a0cec00507c1065e0fb800283231e7c001418f9bfa000a0c4c0050b2d06062c08002807300e4001417f8f0e000a00ec01d000505f63ba800282f709bc0014177800a186a0bac593000505ae3b1800282d337fc0014167892e000a0afc2af000505660ce800282af1f3400141539056000a0a7c985000504fe23b800281eb03d4001413d895e000a09ac807000504ce3d080028263208c00140838106000a097c661000504b62d6800282531a440014127800a0e7a092c5a90005048e2d3800282430ee4001411f85da000a08cc7d70005045618f800282271ecc001410f8a7e000a083ce210005041667c80028207369c00141019b5e000a07dcd77000503ce6bf800281db1d0c00140e5941e000a071ca0b00050386681800281bf1be400140cb934a000a064cba50005)) (q (ReplayFast.packedGroup 6 0xa600085b70761009e0ba8006801b00643d28006801300440ba40078052001c004800d05f6215407383050047102c468832704e6255c42a8405116a067c63d400d80522154011897b00020024014897f0b6e0bec32883050002009c468800901ce20b4006829d035e019445a81a1005a17dc08f825b005e01ca016c0c309c9008e0048007060a008a003c007005221544ab80091e9622d2003c0290012215447d882d090e22d40038127129100a61848008803f026c0414009801225fc183807f1015002600f800910aa006c014802d12f600c44a488b5000216dc07788fb056635bc0ef81e3017203a2018c06302b201e2016c00108721c74190819901e6026429e82cb00960a0416a40298002006c0118031116a25ec691807511a1002600f830700361b5c00080410036008c00c85b700621b1c3288a530de6061c00485f710e100260d7802700a200a40048dd8804700fc190401f804601240118cad0046007c01381af001a00b442a80330226304a019c001096e03bc46888b511f620b40d7829d004e00cc01c80190b6e348c4a880550002096c0728263045619d403480950a160fec04040398002002c0d7810f007e00e41ab825b04c604044fb83e9045601a44ab809d012a0edc05b4033800212dc1f380ef11a222d447d882d035e009c01980190b6e348c4a8804500ab17dc06189d901b2257a022c00107ce096c02880e5047e19d41ab8279010227dc1f98956806700040d78027021e00fc12d83e9047e027413d8260805b000414e839709ae30bc17e86d700aa010444d883b033e099466680ef005a14ac0b08cf31756263c0a48c5d02aa2dfc1b940238046178c011801f0066077418388551ae222d2019c00100b6009c1cb8307105a23ec42a88b501de00cc6098a0717560724123824d003216dc4a889d88067177402280ef05c6281c5d581df03c6015c019847480af135449889a1026e1cec02b80ce80b71c8c02d808700fa0f8a02dc001028a1c8c1f380270116023c1f1808900b6086c10682771b05022e0a283e7004e01340ca82c50b2a0aa453c827705ed020e0a2816f01fe05b203fc027053a06bc00680ad02262cd40a2807f064605e203fc001004e083453c821b13aa016c4094023804601d62ab80658002009c14e81af0c6e0a44106821b14f2016c4ea88608047007c14e81af001a000401380230d621ae4032814500e9007e00f8ddb12920c1c004407585ee111c017c3e914f1002600680090d621ae40178064801b06bc013807b001900be0a2812505e6023405f4009835e009c089808b00c200bc00440658d720114758401f82b2007c03c806382b200a4031401f860e007a031c13f090601f4228401f82b2009c01481af01c605f408980510d621ae4758813f024a03e403c80f7059100162ab8262800300040d1801f000a25fc0028307031e05fa00fc00512fe018c00f880a80c700142f1401f861204940bf40058002068c00240138e3605ea002c013000a00041848305013e0ecc17d801f11a101760bb86cf0bc1014e01f80b280270014000805d116a0c14009894900c6245447d882d00ea00642e180650bee010c06184b710aa170c07881a109ca193403f847515760d645df8053034e2b0a03fc4e302ba210c0298ac280eb04f400980830e3a037a02ec3090009007e555801e806f01ec0498009824a2382002c0010012003c002803700930c1c16b40378002003c205809f0162004c17380650656142c0498069035606ea004c009027a000401b8271116a234418a80830ab6255c2a88048806f006c18380130dae376a004c001000a00240098307129223ec13888b5122a00ae077801b140e26fc12681e303be00ac16a80190b8603a2015c30f123e23b437a809704b21722004c01b00260a74032807b012604940048042800b0004015809f01620e5c00283070063102c14e81b700ba142a015c0130002006c0158031114e1b8c45a4031827a00c41cb86e3000900c600980831186211c18a855b127a15441c7866e805700041cb802b072e01d2015c01b002605fc14e807b01260014092800981a22382000c0090876000401588a5006100ae000802b0062002418280130dce0384391807f028a05a44ca8121006e0e040b8402b8062000445280010056214c00089550912123c459402b810603d42a887ad039600ac409403183220026000897f00620c1c18480130002251c26b83b30026020c429815105fa233c193817f0d86063c051814502d626ac17a881304ae00dc19f800880670d5c0454031800225fc183800112fe1b1c0098031128d008e045806106ae17dc26b8b05170d0006011843b0001003601780508003004c011809f0002229c45a830700a900060118033001a04f41d9808301520c1c0028397072207e4324813b003200040cd40a9813e01544ab85af10a9027e1d983dd013d00360068041056602a400c8307000a000421280bd0566030c1c186850c9204d40fd82db05be060c17c8918817b215405cc2b3049a35ba054c13b079a04d4571832880eb0c1c002400d808201d4032800d0bee0064048800510aa000421280ef01b2030c346895112bd024626b86d719e6067c0778a9b108101d609e8083072e19b41ee800500ab0c2426786d68067004c4a482b3004600cc183813d0766004c0418055120e) (q (ReplayFast.packedGroup 6 0x6c0038005081600f420282e70dae3b5c1878a4305fa226c4618ab107a22312002c0050006004400580010ca209c400981a31169004e0008007021a3564088400b860e002a008c00b000a00640008003036a001c1838271008e22d408685bb070e0acc7988ab08017000400380050016000c0098651002209c448a8d59021a22d2008c0050016000c1848001000e1b1c5d984fb09f219442db833d1d2600840208011107222841c38d5915a61674084854d05fa09b41018255014e3432008c0010036194414e80410dae1b1c0d785b7000e00b42fb85fb0c12098c3a8870b00e21e540de838708520622002c0050006004440a8017004a068c4ab4017800219440ce86c714a61bcc0c3830900020674529830f102a16dc32888a91a4600b446285f7006100460028003002e0c140d18029000216dc3288e93060e21544a480ef137e009c00886f3170612e40c384fd09d21edc3e340298002068c32884a708b211fc06e8307005222d200bc001002e000c00980050b6e1944003802b1a163a4c184882d122a21544a488b505660684016802f00661a943688be100b900ce00086510de62e0c5eb831b029500be0d38c1e8057000414e81af002e000c00980050b6e1944003803d094e1164184882d10aa039c17d88d1116a045c18d81a1061e139439a85f704c6051c43080fb0941005e00180050002004c3288007053a005c01088fb10aa252407789bf0de62e0c5e6818709fa1f1c45a877d1a460c32010c001053a006c36380d117060c3c6ec80370061005e2538459038e211407e80ed0aee3d5a002c00b000600640da8005060e255a002c00b060a002c001801900361c7401d8005036a001c2c881b51cc60c1c42a894905f2234401588ee8017000400b8003003200842dd8001054a00fc38e803b021e04540d78699037e0d5c20e843f0752013c10d83e904fe083412e800b00e500860da800700410096000860b0d8e150c5c18bb316b20a1c144818709721ccc74c4005894e1164422853b01fa14040268087029d000e002843b000625fc18480030bc6000c6568003000a0c9c0188009824a063a001c0050876000c0028007001200942c8841900820c1c45a82f911a20c9c00080070b6e2024183847312ae0eb421283bd05c600bc653822709da055427f80810f9619243a3828905b100be00082b3034a06b448c88ed13ae04740f18a06804b0a740d7802f006621540128263007201a42854025853a001c2fb809301220bf4423883b015e0214012403983b200c441d40338002109414e81af0b6e010433d80070072142c04b81b900d2098c2fb807b0d1a09ac019844112be02ec0d28185138100e60008425053a06bc00385b71012010433d8039116a11cc4ab83ad008a17dc021868507e60fd2022c001075a098c12d806900e219d404083f307d616e46094039808200e45a4803100f6024c0928ba080730004212829d035e001c2db88090cf60bf42398039118a0eb402285f70d0a00cc32484ed0101011600083ad04c6096c03480710cea02041f983eb0b722d6a01cc001084a16dc01885f709ea030c3428649006613b40aa808112be1ad404b82e08067000421285b7194e019c29340318e6a0a740d78263028e01bc0e7834f00b100be003891505fa22f4193829d000e00bc03d8093024a2c3a017c735035e098c0a3806f0fa9000e00c8003000a0f1c065400380060c1400c8003000a08da001c045000e001400b8a0300320f34152803f007606bc08a817d0d32018422183d7000602d200bc019007600bc00b40058002001401880071226031c0194005800a00cc0038039000219442db840f108222840778028807305d40184033819a00c6019897f000a00c45ca85f7060e19ec22e830905fa233c00ac08d05ce0a740d78015123d00ce0008005000e00c432885b70072010401984250d16012402588b504a22d22025c13906f2257a024c0a5014228a456188548063001423280071cc6011418383050b2222d442a897b10b200ec15580ef006101162328017800e006415580168067001c48a8251137100260228000800b00240028949060e00044a4800706121b1c6ec829d0066005c33d8b8308ba2caa00bc1af003200ec0294005802e00146aa8001000e0116184836a800b00144bf8307101600cc0694005800219ec22e800700720a740d78045122a22d46658d230bee001446840458002194415685b71d2601045298d3d061e13dc173819f099e099427285fb16d21b742974039800216dc183840f122900ce0d784cf020e05941484017803200ec00b8001000e0c14184803f021e06bc47d8915116a2154030806b056606a417d81cf1a1a23440ed8146802f006401d802f083223bc00388591786006401d802f05560c1c48a82f911a2005c018c001140e07740f181df0496091c05589d706360aea00bc001000e005c06e80eb03aa23740ed806d05e20bcc1f48141028a2184609808718d500be00082ab000e00fc08781af04c601ac12d806907d2017c10d402797ea08ea006c3050039001e003800d0875004600085b7005d003600680110062001c01386e701c2016c4524011802200c6003830502e900460008007004e004441c8d231076016c37380c900ee37ea008c001004e001c328801101de0be4014889b00b6040a017c92f16a5) (ReplayFast.packedGroup 3 0x140008003000e00344bf40078612000e00280030002068c0078cac8003001400182190002001418482fd060e233c00480148003000c0008309003500060008007000a244c001858b0ca222cc429800b01aa2552005c00500060c2400582fd119e0c1c19b81af053a0014056810b003e063c3ae8263102601c4321400b8612129c40583070069001600883050022000c0058271000a007407382fb00450046001800b000a068c00788d105f2000c0028007001609c40d1882d11f6245445a800f1dae234460b8011081606da008c001061e142c29482db012e06c4686400b86120c1c005400f8006003a005c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2428345 : (runProg 6 (evenMask 217) (s2428345,get4 s2428345 0) p2428345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h44 h58 h59 h64 h84 h92 h96 h110 h122 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2428345 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3908,(R u1 Z6 1),(R u1 Z6 1)⟩,Z935,(R u101 Z1934 101),Z2760⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4004,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1175 71),(R Z2167 u122 122),Z2865⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4102,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u30 Z1509 30),Z2409,(R Z3258 u125 125)⟩,⟨⟨(R u7 Z720 7),(R Z4166 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1760,Z2590,Z3602⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3929,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1036,Z2025,Z2783⟩,⟨⟨(R u7 Z340 7),(R Z4038 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1221 84),Z2220,Z2911⟩,⟨⟨Z551,Z4118,Z551,Z551⟩,(R Z1577 u32 32),Z2439,Z3317⟩,⟨Z759,(R (R Z1839 u44 44) u164 164),Z2639,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3948 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1076,Z2058,Z2802⟩,⟨⟨(R u1 Z392 1),Z4055,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1253 57),(R Z2299 u173 173),(R u121 Z3037 121)⟩,⟨⟨Z631,Z4134,Z631,Z631⟩,(R u96 Z1652 96),(R Z2487 u110 110),Z3382⟩,⟨(R Z806 u76 76),Z1867,Z2661,Z3746⟩⟩,⟨⟨⟨Z247,Z3967,Z247,Z247⟩,(R Z1127 u94 94),(R u121 Z2106 121),Z2833⟩,⟨⟨Z444,Z4086,Z444,Z444⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2346,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R Z674 u142 142),(R Z4150 u124 124),(R Z674 u142 142),(R Z674 u142 142)⟩,Z1728,Z2545,Z3472⟩,⟨(R u26 Z873 26),(R u101 Z1896 101),(R u37 Z2706 37),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3916,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z947 84),(R u101 Z1941 101),Z2767⟩,⟨⟨(R u71 Z322 71),Z4008,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1198,Z2181,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z497,Z4106,Z497,Z497⟩,(R u30 (R u26 Z1519 26) 30),Z2415,(R Z3263 u125 125)⟩,⟨(R Z728 u143 143),Z1787,Z2594,Z3609⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3933 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1049 u5 5),Z2030,Z2790⟩,⟨⟨(R u7 Z344 7),(R Z4042 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u96 (R u84 Z1225 84) 96),Z2251,(R u57 Z2926 57)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4122,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u96 Z1588 96),(R (R Z2457 u44 44) u176 176),Z3322⟩,⟨Z771,(R (R Z1844 u44 44) u164 164),Z2644,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3952 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u30 Z1091 30),Z2064,Z2806⟩,⟨⟨(R Z410 u137 137),Z4059,(R Z410 u137 137),(R Z410 u137 137)⟩,(R (R Z1282 u90 90) u91 91),(R (R Z2325 u110 110) u125 125),(R u57 Z3110 57)⟩,⟨⟨Z641,Z4138,Z641,Z641⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2497 57),Z3388⟩,⟨(R u1 Z823 1),(R u37 Z1873 37),Z2676,Z3753⟩⟩,⟨⟨⟨Z287,Z3971,Z287,Z287⟩,(R u7 Z1137 7),Z2126,Z2839⟩,⟨⟨Z453,Z4090,Z453,Z453⟩,(R u30 Z1457 30),Z2353,(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨⟨Z689,Z4154,Z689,Z689⟩,Z1734,Z2557,Z3501⟩,⟨(R Z887 u20 20),(R u101 (R Z1904 u69 69) 101),(R Z2722 u181 181),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3921,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 (R u84 Z1001 84) 92),(R u37 (R u7 Z1973 7) 37),Z2771⟩,⟨⟨(R u71 Z331 71),Z4012,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1209 84),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2893⟩,⟨⟨Z512,Z4110,Z512,Z512⟩,Z1564,Z2424,Z3298⟩,⟨(R u71 Z740 71),Z1813,Z2606,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3937,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1054,Z2049,Z2794⟩,⟨⟨(R u71 Z363 71),(R Z4046 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1235,(R (R Z2273 u76 76) u124 124),(R u121 Z2936 121)⟩,⟨⟨Z618,(R Z4126 u124 124),Z618,Z618⟩,(R Z1605 u91 91),Z2466,Z3327⟩,⟨(R Z782 u32 32),Z1852,Z2648,Z3689⟩⟩,⟨⟨⟨Z156,(R Z3956 u76 76),Z156,Z156⟩,Z1105,(R u57 Z2076 57),Z2811⟩,⟨⟨(R u65 Z422 65),Z4063,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2335,(R u57 Z3117 57)⟩,⟨⟨(R Z651 u69 69),Z4142,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2516 121),Z3425⟩,⟨(R u65 Z843 65),(R u37 Z1880 37),(R u84 Z2683 84),Z3757⟩⟩,⟨⟨⟨Z293,Z3975,Z293,Z293⟩,(R u7 Z1149 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2847⟩,⟨⟨(R u26 Z459 26),Z4094,(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R Z1495 u94 94) u125 125),Z2385,Z3231⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4158,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1750,(R (R Z2565 u58 58) u178 178),Z3521⟩,⟨(R u84 Z902 84),(R u37 Z1908 37),(R u101 Z2742 101),(R Z3896 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3925,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 (R u84 Z1016 84) 92),(R u101 (R u71 Z1999 71) 101),Z2777⟩,⟨⟨(R u7 Z335 7),Z4016,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1215 84),Z2216,Z2907⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4114,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,Z1569,Z2433,(R u96 Z3305 96)⟩,⟨(R u71 Z749 71),Z1819,(R (R Z2616 u59 59) u179 179),Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3943 u76 76) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1064,Z2054,Z2798⟩,⟨⟨(R u71 Z370 71),Z4051,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 (R u26 Z1245 26) 57),(R u37 Z2278 37),(R u121 Z2943 121)⟩,⟨⟨(R Z625 u5 5),Z4130,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u96 Z1642 96),(R Z2483 u110 110),Z3353⟩,⟨(R u96 Z798 96),Z1861,Z2653,Z3706⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3961,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1123 u94 94),(R u121 Z2093 121),Z2821⟩,⟨⟨(R u65 Z431 65),Z4082,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1358,Z2342,(R u30 Z3167 30)⟩,⟨⟨(R u30 Z662 30),Z4146,(R u30 Z662 30),(R u30 Z662 30)⟩,Z1723,(R u121 Z2529 121),Z3445⟩,⟨(R u65 Z856 65),(R u101 Z1890 101),(R u84 Z2692 84),Z3810⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3979,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1169 71),Z2147,Z2858⟩,⟨⟨Z484,(R Z4098 u124 124),Z484,Z484⟩,(R u30 (R u26 Z1505 26) 30),Z2394,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R u7 Z710 7),(R Z4162 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1754,Z2579,Z3551⟩,⟨(R Z915 u90 90),(R u37 Z1913 37),Z2754,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3912,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z938 u20 20),(R u101 Z1935 101),Z2764⟩,⟨⟨(R u71 Z319 71),Z4005,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1177,(R (R Z2168 u110 110) u122 122),Z2866⟩,⟨⟨Z493,Z4103,Z493,Z493⟩,(R u30 Z1510 30),Z2411,(R Z3259 u125 125)⟩,⟨⟨(R u7 Z722 7),Z4167,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1761,(R Z2591 u122 122),Z3603⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3930,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1044 u5 5),Z2026,Z2784⟩,⟨⟨(R u7 Z341 7),(R Z4039 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u96 Z1222 96),Z2221,(R u57 Z2923 57)⟩,⟨⟨Z557,Z4119,Z557,Z557⟩,(R u96 Z1581 96),Z2444,Z3318⟩,⟨Z762,(R (R Z1840 u44 44) u164 164),Z2641,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3949 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u30 Z1081 30),Z2059,Z2803⟩,⟨⟨(R u1 Z396 1),Z4056,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u57 Z1254 57),(R u101 Z2313 101),(R u121 Z3039 121)⟩,⟨⟨Z632,Z4135,Z632,Z632⟩,(R u96 (R Z1656 u94 94) 96),Z2488,Z3384⟩,⟨Z811,Z1868,Z2664,Z3749⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3968,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1128 u94 94),(R u121 Z2109 121),Z2834⟩,⟨⟨Z447,Z4087,Z447,Z447⟩,Z1447,Z2347,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z679,Z4151,Z679,Z679⟩,Z1729,Z2548,Z3488⟩,⟨(R u26 Z881 26),(R u101 Z1898 101),(R u37 Z2712 37),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3918,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z950 84),Z1958,Z2768⟩,⟨⟨(R u71 Z327 71),Z4009,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1203 u20 20) u32 32),Z2185,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z499,Z4107,Z499,Z499⟩,(R u30 Z1520 30),Z2418,Z3292⟩,⟨(R u71 Z733 71),Z1788,Z2600,Z3610⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3934 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1050,Z2031,Z2791⟩,⟨⟨(R Z360 u136 136),(R Z4043 u91 91),(R Z360 u136 136),(R Z360 u136 136)⟩,(R u96 (R u84 Z1226 84) 96),Z2254,(R u57 Z2927 57)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4123,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u96 Z1589 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3323⟩,⟨Z773,Z1845,Z2645,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3953 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u30 Z1093 30),(R u57 Z2067 57),Z2807⟩,⟨⟨(R u65 Z415 65),Z4060,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u30 (R u26 Z1293 26) 30),Z2330,(R u57 Z3111 57)⟩,⟨⟨Z644,Z4139,Z644,Z644⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2499 57),Z3390⟩,⟨(R u1 Z827 1),(R u37 Z1875 37),(R u84 Z2677 84),Z3754⟩⟩,⟨⟨⟨Z288,Z3972,Z288,Z288⟩,(R u7 Z1139 7),Z2135,Z2841⟩,⟨⟨(R u26 Z454 26),Z4091,(R u26 Z454 26),(R u26 Z454 26)⟩,(R Z1473 u157 157),Z2354,Z3211⟩,⟨⟨(R Z699 u94 94),(R Z4155 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1735,Z2560,Z3505⟩,⟨(R u84 Z891 84),Z1905,(R u101 Z2729 101),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3922,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 (R u84 Z1005 84) 92),(R u37 (R u7 Z1974 7) 37),Z2772⟩,⟨⟨(R u71 Z332 71),Z4013,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u96 Z1210 96),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2896⟩,⟨⟨Z515,(R Z4111 u124 124),Z515,Z515⟩,Z1565,Z2427,(R u96 Z3299 96)⟩,⟨(R u71 Z742 71),Z1814,Z2607,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3938,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1056,Z2051,Z2795⟩,⟨⟨(R u71 Z364 71),(R (R Z4047 u91 91) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 (R u26 Z1239 26) 57),(R (R Z2274 u76 76) u124 124),(R u121 Z2937 121)⟩,⟨⟨(R Z620 u5 5),(R Z4127 u124 124),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u96 (R u92 Z1637 92) 96),Z2468,Z3328⟩,⟨(R u96 Z787 96),Z1857,Z2649,Z3696⟩⟩,⟨⟨⟨Z159,(R (R Z3957 u76 76) u124 124),Z159,Z159⟩,Z1106,(R u57 Z2080 57),Z2813⟩,⟨⟨(R u65 Z424 65),Z4064,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1352,Z2336,(R u57 Z3118 57)⟩,⟨⟨Z652,Z4143,Z652,Z652⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2519 121),Z3427⟩,⟨(R u65 Z845 65),(R u37 Z1885 37),Z2685,Z3767⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3976,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1151 u151 151),(R (R Z2142 u58 58) u170 170),Z2850⟩,⟨⟨(R u26 Z460 26),Z4095,(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R Z1496 u94 94) u125 125),Z2388,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4159 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1751,(R (R Z2566 u58 58) u178 178),Z3524⟩,⟨(R u84 Z903 84),(R u37 Z1910 37),(R u101 Z2745 101),Z3897⟩⟩⟩,⟨⟨⟨⟨Z35,Z3926,Z35,Z35⟩,(R u84 Z1019 84),(R u101 (R u71 Z2000 71) 101),Z2778⟩,⟨⟨(R u7 Z336 7),(R Z4034 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u96 Z1217 96),Z2217,Z2908⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4115,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,Z1571,Z2434,(R u96 Z3306 96)⟩,⟨(R u71 Z751 71),Z1822,(R (R Z2618 u59 59) u179 179),Z3641⟩⟩,⟨⟨⟨Z87,(R Z3944 u76 76),Z87,Z87⟩,Z1067,Z2055,Z2799⟩,⟨⟨Z386,Z4052,Z386,Z386⟩,(R u57 Z1248 57),(R u37 Z2281 37),(R u121 Z2944 121)⟩,⟨⟨Z626,Z4131,Z626,Z626⟩,(R u96 (R u92 Z1649 92) 96),(R Z2484 u110 110),Z3359⟩,⟨Z799,Z1862,Z2655,Z3742⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z3963 u91 91),(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1124 u94 94),(R u121 Z2096 121),Z2824⟩,⟨⟨Z436,Z4083,Z436,Z436⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2343,(R u30 Z3168 30)⟩,⟨⟨(R u30 Z664 30),Z4147,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1724,(R u121 Z2532 121),Z3446⟩,⟨Z859,(R u101 Z1891 101),(R Z2694 u124 124),Z3811⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4000 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1171 71),Z2158,Z2859⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4099,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u30 (R u26 Z1506 26) 30),Z2401,(R (R Z3237 u59 59) u191 191)⟩,⟨⟨(R u7 Z713 7),Z4163,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1755,Z2586,Z3598⟩,⟨Z917,(R u37 Z1914 37),Z2755,(R Z3905 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3913,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z940 u20 20),(R u101 Z1937 101),Z2765⟩,⟨⟨(R u71 Z320 71),Z4006,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1182,(R (R Z2169 u110 110) u122 122),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z494,Z4104,Z494,Z494⟩,(R u30 (R u26 Z1517 26) 30),Z2412,(R Z3260 u125 125)⟩,⟨(R u7 Z723 7),Z1765,(R Z2592 u122 122),Z3604⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3931,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1046 u5 5),Z2028,Z2786⟩,⟨⟨(R u7 Z342 7),(R Z4040 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u96 Z1223 96),Z2222,(R u57 Z2924 57)⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4120,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,(R u96 Z1582 96),Z2450,Z3319⟩,⟨Z765,(R (R Z1842 u44 44) u164 164),Z2642,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3950 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u30 Z1085 30),Z2060,Z2804⟩,⟨⟨(R u1 Z398 1),Z4057,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1279 121),(R u101 Z2317 101),(R (R Z3050 u91 91) u124 124)⟩,⟨⟨Z635,Z4136,Z635,Z635⟩,Z1659,(R u57 Z2490 57),Z3385⟩,⟨(R u1 Z814 1),Z1869,(R Z2670 u20 20),Z3750⟩⟩,⟨⟨⟨Z284,Z3969,Z284,Z284⟩,Z1129,Z2117,Z2836⟩,⟨⟨(R u26 Z450 26),Z4088,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u30 Z1449 30),Z2348,(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125)⟩,⟨⟨Z680,Z4152,Z680,Z680⟩,Z1730,Z2551,Z3496⟩,⟨(R u26 Z882 26),(R u101 Z1899 101),(R u37 Z2714 37),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3919,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z969 u91 91),(R u37 (R u7 Z1962 7) 37),Z2769⟩,⟨⟨(R u71 Z328 71),Z4010,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1207 u20 20) u32 32),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z503,Z4108,Z503,Z503⟩,(R (R u30 Z1524 30) u32 32),Z2420,Z3293⟩,⟨(R u71 Z736 71),Z1791,Z2601,Z3611⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3935,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1051,Z2033,Z2792⟩,⟨⟨(R u71 Z361 71),(R Z4044 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1227 84),Z2260,(R u57 Z2928 57)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4124,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1594,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3324⟩,⟨Z776,Z1846,Z2646,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3954 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u30 Z1094 30),(R u57 Z2070 57),Z2808⟩,⟨⟨(R u65 Z418 65),Z4061,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u30 (R u26 Z1294 26) 30),Z2332,(R u57 Z3112 57)⟩,⟨⟨(R Z646 u69 69),Z4140,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2503 57),Z3412⟩,⟨(R u1 Z830 1),(R u37 Z1876 37),Z2679,Z3755⟩⟩,⟨⟨⟨Z289,Z3973,Z289,Z289⟩,(R u7 Z1146 7),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2843⟩,⟨⟨Z455,Z4092,Z455,Z455⟩,Z1487,Z2382,Z3226⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4156,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1737,(R (R Z2562 u58 58) u178 178),Z3506⟩,⟨(R u84 Z894 84),(R u37 Z1906 37),(R u101 Z2732 101),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 (R u84 Z1010 84) 92),(R u101 (R u71 Z1988 71) 101),Z2774⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4014 u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1212,Z2201,Z2899⟩,⟨⟨Z519,Z4112,Z519,Z519⟩,Z1566,Z2430,(R u96 Z3300 96)⟩,⟨(R u71 Z745 71),Z1817,Z2613,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3939 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1058,Z2052,Z2796⟩,⟨⟨(R u71 Z367 71),(R Z4048 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 (R u26 Z1242 26) 57),(R (R Z2275 u76 76) u124 124),(R u121 Z2938 121)⟩,⟨⟨(R Z621 u5 5),Z4128,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u96 (R u92 Z1638 92) 96),Z2469,Z3351⟩,⟨Z788,Z1858,Z2650,Z3701⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3958 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1108,(R u57 Z2083 57),Z2815⟩,⟨⟨(R u65 Z427 65),Z4079,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1353,Z2340,Z3158⟩,⟨⟨Z653,(R Z4144 u124 124),Z653,Z653⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2523 121),Z3430⟩,⟨(R u65 Z849 65),(R u37 (R Z1888 u5 5) 37),(R u84 Z2686 84),Z3774⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3977 u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1163 71),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2855⟩,⟨⟨Z462,Z4096,Z462,Z462⟩,(R (R Z1497 u94 94) u125 125),Z2389,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨Z705,Z4160,Z705,Z705⟩,Z1752,(R (R Z2567 u58 58) u178 178),Z3545⟩,⟨(R u84 Z906 84),(R u37 Z1911 37),(R Z2748 u125 125),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3927,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1023,Z2011,Z2780⟩,⟨⟨(R u7 Z338 7),(R Z4036 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u96 (R u84 Z1219 84) 96),Z2218,Z2909⟩,⟨⟨Z547,Z4116,Z547,Z547⟩,Z1572,Z2435,(R u96 Z3310 96)⟩,⟨Z754,Z1824,(R (R Z2619 u59 59) u179 179),Z3644⟩⟩,⟨⟨⟨Z88,(R Z3946 u76 76),Z88,Z88⟩,(R Z1072 u69 69),Z2056,Z2800⟩,⟨⟨Z387,Z4053,Z387,Z387⟩,(R u57 Z1250 57),(R u37 Z2287 37),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z628,Z4132,Z628,Z628⟩,(R u96 (R u92 Z1650 92) 96),(R Z2485 u110 110),Z3372⟩,⟨(R u96 Z800 96),Z1865,Z2658,Z3743⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3964,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1125,(R u121 Z2100 121),Z2829⟩,⟨⟨Z440,Z4084,Z440,Z440⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2344,(R u30 Z3178 30)⟩,⟨⟨(R u30 Z668 30),Z4148,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1726,Z2537,Z3449⟩,⟨Z864,(R u101 Z1892 101),Z2700,Z3816⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4001,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1172 71),(R (R Z2164 u110 110) u122 122),Z2860⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4100,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u30 (R u26 Z1507 26) 30),Z2404,Z3245⟩,⟨⟨(R u7 Z714 7),Z4164,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1756,(R Z2588 u122 122),Z3599⟩,⟨Z928,(R Z1931 u166 166),Z2757,(R Z3906 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3914,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z944 84),(R u101 Z1938 101),Z2766⟩,⟨⟨(R u71 Z321 71),Z4007,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1186,Z2170,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z496,Z4105,Z496,Z496⟩,(R u30 (R u26 Z1518 26) 30),Z2414,(R Z3261 u125 125)⟩,⟨(R u7 Z725 7),Z1773,(R Z2593 u122 122),Z3608⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3932,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1047 u5 5),Z2029,Z2788⟩,⟨⟨(R u7 Z343 7),(R Z4041 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1224,Z2250,(R u57 Z2925 57)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4121,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u96 Z1583 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3321⟩,⟨Z769,(R (R Z1843 u44 44) u164 164),Z2643,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3951 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u30 Z1087 30),Z2061,Z2805⟩,⟨⟨(R u1 Z402 1),Z4058,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u121 Z1280 121),(R u101 Z2320 101),(R u57 Z3106 57)⟩,⟨⟨Z637,(R Z4137 u124 124),Z637,Z637⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2493 57),Z3386⟩,⟨(R u1 Z821 1),Z1870,Z2674,Z3752⟩⟩,⟨⟨⟨Z285,Z3970,Z285,Z285⟩,(R u7 Z1135 7),Z2122,Z2837⟩,⟨⟨(R u26 Z452 26),Z4089,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u30 Z1450 30),Z2351,(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125)⟩,⟨⟨Z683,Z4153,Z683,Z683⟩,Z1732,Z2554,Z3500⟩,⟨(R u26 Z884 26),(R u101 Z1901 101),(R u37 Z2716 37),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3920,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 (R u84 Z998 84) 92),(R u37 (R u7 Z1971 7) 37),Z2770⟩,⟨⟨(R u71 Z330 71),Z4011,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1208 u20 20) u32 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2886⟩,⟨⟨Z509,Z4109,Z509,Z509⟩,Z1553,Z2421,(R u96 Z3294 96)⟩,⟨(R u71 Z739 71),Z1799,Z2604,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3936,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1053,Z2034,Z2793⟩,⟨⟨(R u71 Z362 71),(R Z4045 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u96 Z1228 96),(R (R Z2272 u76 76) u124 124),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z599,Z4125,Z599,Z599⟩,Z1595,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3325⟩,⟨(R Z779 u32 32),Z1848,Z2647,Z3670⟩⟩,⟨⟨⟨Z141,(R Z3955 u76 76),Z141,Z141⟩,(R Z1099 u150 150),(R u57 Z2074 57),Z2810⟩,⟨⟨(R u65 Z421 65),(R Z4062 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u30 (R u26 Z1305 26) 30),Z2333,(R u57 Z3116 57)⟩,⟨⟨(R Z647 u69 69),Z4141,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u101 (R u65 Z1692 65) 101),Z2511,Z3424⟩,⟨(R Z833 u145 145),(R u37 Z1879 37),(R u84 Z2680 84),Z3756⟩⟩,⟨⟨⟨Z290,Z3974,Z290,Z290⟩,(R u7 Z1148 7),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2845⟩,⟨⟨(R u26 Z456 26),Z4093,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1490,Z2383,Z3227⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4157,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1749,(R (R Z2563 u58 58) u178 178),Z3519⟩,⟨Z897,(R u37 Z1907 37),(R u101 Z2736 101),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3924,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u92 (R u84 Z1011 84) 92),(R u101 (R u71 Z1997 71) 101),Z2776⟩,⟨⟨Z334,Z4015,Z334,Z334⟩,(R u96 (R u84 Z1213 84) 96),Z2202,Z2906⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4113,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,Z1568,Z2432,Z3304⟩,⟨(R u71 Z746 71),Z1818,(R (R Z2615 u59 59) u179 179),Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3941 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1060,Z2053,Z2797⟩,⟨⟨(R u71 Z369 71),(R Z4049 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 (R u26 Z1244 26) 57),Z2276,(R u121 Z2942 121)⟩,⟨⟨(R Z623 u5 5),Z4129,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u96 (R u92 Z1639 92) 96),(R Z2482 u110 110),Z3352⟩,⟨(R u96 Z794 96),Z1859,Z2652,Z3703⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3959 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1112,Z2086,Z2817⟩,⟨⟨(R u65 Z430 65),Z4080,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1355,Z2341,Z3166⟩,⟨⟨Z656,Z4145,Z656,Z656⟩,Z1712,(R u121 Z2525 121),Z3443⟩,⟨(R u65 Z851 65),(R u101 Z1889 101),(R u84 Z2689 84),Z3795⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3978,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1167 71),Z2145,Z2856⟩,⟨⟨Z473,(R Z4097 u124 124),Z473,Z473⟩,(R (R Z1498 u94 94) u125 125),Z2392,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨(R u7 Z707 7),Z4161,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1753,Z2573,Z3546⟩,⟨Z909,(R u37 Z1912 37),Z2753,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3928,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1024,Z2022,Z2781⟩,⟨⟨(R u7 Z339 7),(R Z4037 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1220 84),Z2219,Z2910⟩,⟨⟨Z548,Z4117,Z548,Z548⟩,(R Z1574 u32 32),Z2437,(R Z3311 u124 124)⟩,⟨Z758,Z1831,Z2638,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3947 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1075 u69 69),Z2057,Z2801⟩,⟨⟨(R u1 Z389 1),Z4054,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1251 57),(R u37 Z2291 37),(R u121 Z3036 121)⟩,⟨⟨Z629,Z4133,Z629,Z629⟩,(R u96 (R u92 Z1651 92) 96),Z2486,Z3375⟩,⟨(R u96 Z804 96),Z1866,Z2659,Z3745⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3966,(R Z189 u76 76),(R Z189 u76 76)⟩,(R Z1126 u94 94),(R u121 Z2102 121),Z2832⟩,⟨⟨(R u26 Z443 26),Z4085,(R u26 Z443 26),(R u26 Z443 26)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2345,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u30 Z671 30),Z4149,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1727,Z2541,Z3469⟩,⟨(R u26 Z869 26),(R u101 Z1895 101),(R u37 Z2703 37),Z3820⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4003,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1174 71),(R (R Z2166 u110 110) u122 122),Z2862⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4101,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u30 Z1508 30),Z2408,Z3257⟩,⟨⟨(R u7 Z716 7),(R Z4165 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1758,(R Z2589 u122 122),Z3601⟩,⟨Z932,(R u101 Z1932 101),Z2758,Z3907⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2428345 ok2428345)
