import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2480439 : Store4 := (node (node (node (node (node (lf 286725) (lf 96218878664867) (lf 9076798002144061472918) (lf 3178789)) (node (lf 927837191354318982) (lf 3557179428) (lf 15369789603) (lf 1966087)) (node (lf 13745371906056) (lf 140200551866551) (lf 139104127639725) (lf 138550679928886)) (node (lf 123708011454617) (lf 1925325) (lf 8255135803) (lf 16912449615))) (node (node (lf 4630683653) (lf 3288719399) (lf 68725987057755) (lf 3342663)) (node (lf 1204243) (lf 105015642742935) (lf 9003074085041038983332) (lf 123155503644696)) (node (lf 3959676955) (lf 581699) (lf 132507192058031) (lf 13087801408)) (node (lf 29140078338083) (lf 15906480325) (lf 69826438225983) (lf 16107995236))) (node (node (lf 1122439) (lf 35737416605713) (lf 53332690034775) (lf 3285391)) (node (lf 29138736029701) (lf 12550840493) (lf 1908841) (lf 125355869110316)) (node (lf 4228128799) (lf 125907840344261) (lf 2023669) (lf 14362894422)) (node (lf 15369412773) (lf 12396644407632502292496) (lf 16980517057) (lf 15369412773))) (node (node (lf 3020038157) (lf 3557187603) (lf 53332622934096) (lf 12885426183)) (node (lf 84022336846697872777953286) (lf 35738356211743) (lf 7315742763) (lf 126455917625396)) (node (lf 35736342749209) (lf 44535120437257) (lf 16443547829) (lf 123158724870216)) (node (lf 8486322024707295297670) (lf 6174687252) (lf 3178761) (lf 8486322024707295297670)))) (node (node (node (lf 1335429) (lf 1053944579064430763) (lf 119311441666201) (lf 3309863)) (node (lf 3288473609) (lf 3557064724) (lf 486445941139456068) (lf 17046683655)) (node (lf 119307280507029) (lf 1581121) (lf 139104396091565) (lf 13087752250)) (node (lf 1335331) (lf 1925315) (lf 17114816699) (lf 123159664394326))) (node (node (lf 13221568645) (lf 7449468967) (lf 8389369947) (lf 3260747)) (node (lf 5570207763) (lf 1107989974220161174) (lf 495453140528414790) (lf 138548666662936)) (node (lf 119857371898002) (lf 1630403) (lf 9372026984762365821102) (lf 117660629778496)) (node (lf 55528894341157) (lf 647239) (lf 69826371108926) (lf 138553901154406))) (node (node (lf 1122313) (lf 16174686383) (lf 53332690001951) (lf 3187075)) (node (lf 434197) (lf 16980123829) (lf 7047258185) (lf 139649520484396)) (node (lf 6375596055) (lf 1026930679425286276) (lf 2007219) (lf 15302418532)) (node (lf 8412526040113556504708) (lf 132505178546321) (lf 139654890127552) (lf 8412526040113556504708))) (node (node (lf 95117487743109) (lf 3959840803) (lf 15101321433) (lf 13422362631)) (node (lf 118207768879251) (lf 69823216705591) (lf 16040943787) (lf 102266795671606)) (node (lf 6509830169) (lf 468418346611163144) (lf 16577781975) (lf 138551887888456)) (node (lf 15637815463) (lf 1761367) (lf 3178765) (lf 15637815463)))) (node (node (node (lf 1335443) (lf 59926403964965) (lf 6376104027) (lf 3309873)) (node (lf 5436219409) (lf 34088551858214) (lf 125909316706469) (lf 102264782405656)) (node (lf 119307817394325) (lf 35738289045536) (lf 139104127393965) (lf 117660227125306)) (node (lf 3422871587) (lf 6241787981) (lf 8389607532) (lf 138552827412566))) (node (node (lf 13221666949) (lf 12819243183) (lf 68725987057741) (lf 3162463)) (node (lf 7748434236364146507923) (lf 1531963) (lf 495452590436827174) (lf 102266124582956)) (node (lf 6241394709) (lf 5167980613) (lf 8892402629997261095088) (lf 16107700288)) (node (lf 11611185315) (lf 1695943) (lf 9408965512754617893054) (lf 139654889193596))) (node (node (lf 10268778629) (lf 12953460881) (lf 105784551419033653416149022) (lf 11543085063)) (node (lf 83572884127876) (lf 138551351525548) (lf 16175145191) (lf 12080144436)) (node (lf 12819112095) (lf 98531217785703672605851654) (lf 2056403) (lf 1966275)) (node (lf 11745419427) (lf 679955) (lf 3187075) (lf 11745419427))) (node (node (lf 385031) (lf 12148170915) (lf 6913040483) (lf 14362001415)) (node (lf 100615985488019) (lf 96111964126363120197550110) (lf 68726792478765) (lf 109963377180726)) (node (lf 35736342700049) (lf 8560226109437932765320) (lf 2056315) (lf 15033172047)) (node (lf 127555161342116) (lf 51682885550102) (lf 3260687) (lf 127555161342116)))) (node (node (node (lf 1089541) (lf 15906250925) (lf 4501428942933745877018) (lf 3178821)) (node (lf 11879587985) (lf 279253416822489110) (lf 9003074085041039229092) (lf 109961363914776)) (node (lf 972861642219094152) (lf 12953575601) (lf 69826438291503) (lf 16107651130)) (node (lf 12013838499) (lf 7315497029) (lf 2072813) (lf 16107962464))) (node (node (lf 73735) (lf 16040583343) (lf 761933) (lf 3195235)) (node (lf 172051) (lf 9224227823600260169882) (lf 8781695141208057757862) (lf 109962706092076)) (node (lf 50579682525196) (lf 55530236715013) (lf 811091) (lf 13423370312)) (node (lf 12148121765) (lf 53331750395977) (lf 17114734817) (lf 12148121765))) (node (node (lf 110511187435657) (lf 1466419) (lf 140202699612375) (lf 12214255623)) (node (lf 30238650343447) (lf 35738356244527) (lf 15638241481) (lf 13893009460)) (node (lf 12819095703) (lf 8486430125394151096454) (lf 1728691) (lf 17047249022)) (node (lf 15503581351) (lf 14430134419) (lf 3285391) (lf 15503581351))) (node (node (lf 1433745) (lf 12282388627) (lf 6913024035) (lf 15301640199)) (node (lf 1253401) (lf 106115691372703) (lf 68726792233005) (lf 123157516910646)) (node (lf 106113677910169) (lf 876635) (lf 8389615675) (lf 15435874383)) (node (lf 127555161325704) (lf 9076798002144061571270) (lf 3227927) (lf 127555161325704))))) (node (node (node (node (lf 9518817198302440767492) (lf 102815948431523) (lf 9076798001593970114710) (lf 3211559)) (node (lf 1187857) (lf 3557179412) (lf 15772475619) (lf 1966215)) (node (lf 17593863946248) (lf 140200551833775) (lf 139104396091621) (lf 139650191573046)) (node (lf 1008911880453079192) (lf 1794255) (lf 17114833147) (lf 16913129596))) (node (node (lf 4630814725) (lf 4228259887) (lf 6510321755) (lf 3162443)) (node (lf 1543675923) (lf 135801968320663) (lf 1892455) (lf 125354526933016)) (node (lf 3959644179) (lf 680003) (lf 140203907735727) (lf 109964048269376)) (node (lf 55528357404707) (lf 13758931085) (lf 69827176546398) (lf 138553766936676))) (node (node (lf 1237127) (lf 1369121227842879504) (lf 69825498701915) (lf 3309935)) (node (lf 3556974613) (lf 16980074677) (lf 7047274597) (lf 126455380754476)) (node (lf 6375612447) (lf 125907571875973) (lf 2056437) (lf 15033172035)) (node (lf 15369281669) (lf 12396644407632502259728) (lf 16980385985) (lf 15369281669))) (node (node (lf 3020005381) (lf 3959873587) (lf 53332622934048) (lf 12886007872)) (node (lf 84023517438318590189256710) (lf 69823350956087) (lf 7449960547) (lf 16107601972)) (node (lf 53328528793625) (lf 57729796874249) (lf 17114783975) (lf 125357748158536)) (node (lf 11879637157) (lf 5503483924) (lf 3211529) (lf 11879637157)))) (node (node (node (lf 1597573) (lf 1053944579064422562) (lf 123709622395033) (lf 3326247)) (node (lf 5435957257) (lf 12148056213) (lf 486445941139456036) (lf 17046757502)) (node (lf 88520954929289) (lf 35738356162593) (lf 132507057627309) (lf 109963645616186)) (node (lf 2617548835) (lf 1925339) (lf 16846119099) (lf 125358687682646))) (node (node (lf 10000375941) (lf 7449600047) (lf 6510321741) (lf 3342667)) (node (lf 5570256915) (lf 1107986125593821334) (lf 495453140528414758) (lf 139648178307096)) (node (lf 119859250970779) (lf 1728707) (lf 16175177905) (lf 123158187999296)) (node (lf 55528357404677) (lf 778319) (lf 17114718399) (lf 139653412798566))) (node (node (lf 9739988966106397196292) (lf 12953460909) (lf 69825498701855) (lf 3219847)) (node (lf 3556941829) (lf 16980123821) (lf 132506789404901) (lf 100067638165556)) (node (lf 6375858207) (lf 1026932878448541828) (lf 2023651) (lf 15435874371)) (node (lf 1368103) (lf 1728595) (lf 139654889996480) (lf 1368103))) (node (node (lf 112711552868493) (lf 3959840787) (lf 15101321425) (lf 13422878792)) (node (lf 100615985504407) (lf 69823216705583) (lf 1941613) (lf 105565330604086)) (node (lf 4362346513) (lf 468418346611146760) (lf 16577781943) (lf 139651399532616)) (node (lf 15637733513) (lf 51682885648454) (lf 3162383) (lf 15637733513)))) (node (node (node (lf 1597587) (lf 26941055082509) (lf 6241869907) (lf 3211583)) (node (lf 10805715085) (lf 34088551858198) (lf 130307497435301) (lf 105563317338136)) (node (lf 119307280490633) (lf 35738289045536) (lf 1957999) (lf 123157785346106)) (node (lf 6644097059) (lf 7315529805) (lf 8389607516) (lf 139652339056726))) (node (node (lf 13221798021) (lf 11745452199) (lf 6510321741) (lf 3277151)) (node (lf 1220629) (lf 549473243359494186) (lf 128108608413863) (lf 105564659515436)) (node (lf 17593931038732) (lf 55530505183301) (lf 1007715) (lf 138551351017536)) (node (lf 12148056227) (lf 1827023) (lf 17114833137) (lf 12148056227))) (node (node (lf 110511187370117) (lf 16174817457) (lf 105785658223678075989245982) (lf 11543830572)) (node (lf 98966046916740) (lf 138550948823212) (lf 15638257865) (lf 13087703092)) (node (lf 14966595743) (lf 98531217821735768159698950) (lf 2056371) (lf 16912449603)) (node (lf 12282290339) (lf 6107619411) (lf 3195139) (lf 12282290339))) (node (node (lf 9961593105864873607174) (lf 12148170899) (lf 7181475939) (lf 14362402902)) (node (lf 118209782145171) (lf 96114251522628260181950494) (lf 68726792429645) (lf 12214460470)) (node (lf 53328528744465) (lf 8560262138234951729288) (lf 8523849851) (lf 15034081376)) (node (lf 1044931881714614408) (lf 135804653068487) (lf 3293455) (lf 1044931881714614408)))) (node (node (node (lf 2483101701) (lf 8707655931444491223180) (lf 14967070875) (lf 3227973)) (node (lf 14027071633) (lf 105015642841255) (lf 8707908163813707907236) (lf 10201194520)) (node (lf 972865490711134344) (lf 1581233) (lf 13503516619794991923246) (lf 138550948364346)) (node (lf 11476983971) (lf 7315628109) (lf 2089087) (lf 138553498501216))) (node (node (lf 188423) (lf 8781505959783715651750) (lf 1024093) (lf 3178861)) (node (lf 3556941843) (lf 12953542837) (lf 9076843046387410583718) (lf 13892943916)) (node (lf 1302559) (lf 6778626117) (lf 811059) (lf 1695811)) (node (lf 11611185285) (lf 53331750395921) (lf 17114734785) (lf 11611185285))) (node (node (lf 13490069641) (lf 3691421747) (lf 8265145767599913156766) (lf 12214919222)) (node (lf 47832447000599) (lf 35738356244511) (lf 16175145161) (lf 117659824472116)) (node (lf 14966841503) (lf 8486466157489704943750) (lf 9224480056518695862450) (lf 13422420040)) (node (lf 15503646887) (lf 5570600981) (lf 3293443) (lf 15503646887))) (node (node (lf 1302663) (lf 12550824099) (lf 106993846205060452603936802) (lf 15301927012)) (node (lf 18143619768341) (lf 140200686117047) (lf 13429720636300764741676) (lf 125356540198966)) (node (lf 123705863954585) (lf 12175328519692063703106) (lf 8523833451) (lf 15436734566)) (node (lf 32438747504683) (lf 8191327264458147414166) (lf 3277079) (lf 32438747504683))))) (node (node (node (node (lf 1106053) (lf 102816082649251) (lf 123709622509769) (lf 3227943)) (node (lf 3288473613) (lf 29140413874196) (lf 15504007331) (lf 16912449543)) (node (lf 17593863929864) (lf 140200551833759) (lf 132507057823949) (lf 105565599039546)) (node (lf 1008911880453079184) (lf 1925327) (lf 16980598971) (lf 17046683727))) (node (node (lf 10000343173) (lf 7449485359) (lf 8389369947) (lf 3195211)) (node (lf 1812111379) (lf 855784546461073558) (lf 61029808365607) (lf 126454038577176)) (node (lf 6107389979) (lf 811075) (lf 140203773452463) (lf 12885549120)) (node (lf 55528894275619) (lf 1695823) (lf 69827176546366) (lf 139653278580836))) (node (node (lf 1368199) (lf 11879702701) (lf 53332690034719) (lf 3342703)) (node (lf 3556941829) (lf 16980074669) (lf 57731273498697) (lf 16107536428)) (node (lf 4228112411) (lf 1026932878649893058) (lf 2007267) (lf 15033983072)) (node (lf 125906229502117) (lf 132506252353737) (lf 16175079617) (lf 125906229502117))) (node (node (lf 5167751181) (lf 3691405347) (lf 53332622835744) (lf 1597447)) (node (lf 84023517546408279781031942) (lf 69823350956079) (lf 8255299691) (lf 138550545711156)) (node (lf 53330676293663) (lf 468418346611163204) (lf 17114783959) (lf 126457259802696)) (node (lf 11208532105) (lf 50583038361620) (lf 3227913) (lf 11208532105)))) (node (node (node (lf 1204359) (lf 1417261) (lf 123159866687688) (lf 3178801)) (node (lf 3288604689) (lf 1098977826827436180) (lf 468429893160960036) (lf 94568200896536)) (node (lf 119307280507017) (lf 4362584112) (lf 139104127590605) (lf 12482895930)) (node (lf 2885984291) (lf 1053962173398220994) (lf 2072701) (lf 126458199326806))) (node (node (lf 13221601413) (lf 11879702699) (lf 8389402717) (lf 3178833)) (node (lf 10134659219) (lf 1107989974220062870) (lf 468430992672604198) (lf 98967589650476)) (node (lf 2214813717) (lf 1859779) (lf 16175145169) (lf 125357211287616)) (node (lf 55528894275589) (lf 909391) (lf 17114587327) (lf 16913399932))) (node (node (lf 9740205138888510980100) (lf 11879686289) (lf 69825364451415) (lf 10200743943)) (node (lf 99516071190675) (lf 16980025517) (lf 128108608659657) (lf 102266661453876)) (node (lf 10805829787) (lf 1630279) (lf 2023635) (lf 15436636262)) (node (lf 10846928735012479320070) (lf 712787) (lf 138554573062336) (lf 10846928735012479320070))) (node (node (lf 112159850864772) (lf 12282405043) (lf 8302034753247350751392) (lf 1695751)) (node (lf 118208171548823) (lf 69823216705567) (lf 68726792478821) (lf 12214362166)) (node (lf 6509830161) (lf 119311039013061) (lf 16577650871) (lf 14362001487)) (node (lf 11879620745) (lf 51682885648406) (lf 3211535) (lf 11879620745)))) (node (node (node (lf 1597603) (lf 59926672416805) (lf 8255152219) (lf 3277119)) (node (lf 10805715081) (lf 30239925518358) (lf 134705543946405) (lf 10201096216)) (node (lf 720660063086346376) (lf 4362469408) (lf 69826438324327) (lf 125356808634426)) (node (lf 11208532131) (lf 5436448781) (lf 8389492828) (lf 125359358771296))) (node (node (lf 7231862348606289805445) (lf 12819226795) (lf 8389402717) (lf 3318163)) (node (lf 29138736029715) (lf 549473243359494170) (lf 135805189808295) (lf 11543273516)) (node (lf 50579682574356) (lf 6778593349) (lf 1007699) (lf 139650862661696)) (node (lf 15369281699) (lf 1958095) (lf 17114833121) (lf 15369281699))) (node (node (lf 13490004101) (lf 16174686353) (lf 140202833862871) (lf 12080021511)) (node (lf 1237015) (lf 1564735) (lf 132506789388489) (lf 109963242962996)) (node (lf 12819095707) (lf 127008023060679) (lf 1859795) (lf 16913031292)) (node (lf 15503515811) (lf 5839151123) (lf 3227907) (lf 15503515811))) (node (node (lf 1187975) (lf 12550856883) (lf 6778806307) (lf 15033171975)) (node (lf 118209782210711) (lf 106115691405495) (lf 68726792429613) (lf 13893025846)) (node (lf 53330676293657) (lf 8560262142083443769480) (lf 8389615723) (lf 15301640271)) (node (lf 127554490237064) (lf 122609976533143) (lf 3326223) (lf 127554490237064)))) (node (node (node (lf 4630585349) (lf 1433647) (lf 1810525) (lf 3342661)) (node (lf 14027202705) (lf 105015642841239) (lf 9003056068993060733092) (lf 13892780056)) (node (lf 972865490711117960) (lf 1597507) (lf 13503584176538449985582) (lf 139650460008506)) (node (lf 8338730055520019054755) (lf 3984911095072614285324) (lf 69827243663455) (lf 139653010145376))) (node (node (lf 319495) (lf 1450033) (lf 8389369933) (lf 3211631)) (node (lf 3556974613) (lf 12953542829) (lf 9076870068535266164902) (lf 117659287601196)) (node (lf 2214846491) (lf 6778560517) (lf 679987) (lf 1597519)) (node (lf 15369347237) (lf 53331750363153) (lf 17114603713) (lf 15369347237))) (node (node (lf 13490135177) (lf 3959857203) (lf 9371954918371161129118) (lf 12482723847)) (node (lf 47832446984211) (lf 69823350956091) (lf 1080992019110461640) (lf 123157382692916)) (node (lf 1318945) (lf 1646665) (lf 16980549861) (lf 13893173320)) (node (lf 127005875298467) (lf 6241689621) (lf 3326211) (lf 127005875298467))) (node (node (lf 1433735) (lf 1482805) (lf 15504023779) (lf 15435874311)) (node (lf 18143619751945) (lf 105015911309487) (lf 132507057873125) (lf 126456051843126)) (node (lf 106113677861009) (lf 1695949) (lf 8523833435) (lf 1966159)) (node (lf 32438613270563) (lf 9076798002144061571222) (lf 3244315) (lf 32438613270563))))) (node (node (node (node (lf 1204357) (lf 1053937981860438178) (lf 123709622509721) (lf 3260711)) (node (lf 2214731785) (lf 29140413874196) (lf 1876069) (lf 16912539772)) (node (lf 84122774184073) (lf 9371810785588751483038) (lf 132507057823917) (lf 12482797626)) (node (lf 1008911880453030032) (lf 1794243) (lf 17114816731) (lf 17047347326))) (node (node (lf 11074084997) (lf 4228243495) (lf 761947) (lf 3244363)) (node (lf 3422724115) (lf 1107989974220161190) (lf 61029808136231) (lf 16107372568)) (node (lf 10404369013426501148690) (lf 1614019) (lf 8855513644349823500462) (lf 13893107776)) (node (lf 29140078338053) (lf 663631) (lf 69827176415294) (lf 16108011622))) (node (node (lf 1630343) (lf 12953460911) (lf 69825498701911) (lf 3252619)) (node (lf 172037) (lf 12953493677) (lf 7047274569) (lf 138550008840236)) (node (lf 4228112407) (lf 918844288368394372) (lf 2007251) (lf 15301640259)) (node (lf 125906229436549) (lf 123709085524113) (lf 139654890127584) (lf 125906229436549))) (node (node (lf 9887797121270329483268) (lf 3691405331) (lf 53332488618016) (lf 1105987)) (node (lf 100615582834835) (lf 69823350956063) (lf 7449960491) (lf 139650057355316)) (node (lf 4362346521) (lf 468414498119122952) (lf 17114783927) (lf 16107765832)) (node (lf 15637733541) (lf 6174572564) (lf 3326217) (lf 15637733541)))) (node (node (node (lf 1335431) (lf 59926672416811) (lf 123159866572952) (lf 3244337)) (node (lf 5436088337) (lf 1499191) (lf 486445941139210276) (lf 98966247473176)) (node (lf 88520954912905) (lf 4362584096) (lf 139104127590573) (lf 13893058618)) (node (lf 2886000675) (lf 5436448837) (lf 68727664902236) (lf 16107880534))) (node (node (lf 11074183301) (lf 11879702695) (lf 794717) (lf 3342673)) (node (lf 14161191059) (lf 9076653868811560468630) (lf 495453140528185382) (lf 100067101294636)) (node (lf 2214764557) (lf 1613893) (lf 16175145137) (lf 126456722931776)) (node (lf 10773348923200854310916) (lf 1712335) (lf 140204578693311) (lf 17047617662))) (node (node (lf 9731907717) (lf 16174686381) (lf 69825364418591) (lf 10201653272)) (node (lf 99516071190661) (lf 105565599989932) (lf 15638257893) (lf 105565196386356)) (node (lf 10805829783) (lf 56630687899719) (lf 2023603) (lf 1966147)) (node (lf 10847144907794593103878) (lf 745555) (lf 3162371) (lf 10847144907794593103878))) (node (node (lf 253959) (lf 12550840499) (lf 1859683) (lf 1105999)) (node (lf 118209782161559) (lf 69823216672815) (lf 59930565189677) (lf 13087719478)) (node (lf 6510092321) (lf 7969930299079227113608) (lf 1144050110474928310) (lf 14362992726)) (node (lf 96768164659336) (lf 47834259308566) (lf 3244303) (lf 96768164659336)))) (node (node (node (lf 873787397950718084) (lf 11879686315) (lf 6107586587) (lf 3350935)) (node (lf 11879456905) (lf 34088551759894) (lf 9003074085041039229124) (lf 13087473688)) (node (lf 972865490711134356) (lf 1581247) (lf 69826438324271) (lf 126456320278586)) (node (lf 11476967587) (lf 6241755205) (lf 2072827) (lf 126458870415456))) (node (node (lf 1105927) (lf 12819226791) (lf 8389369933) (lf 3342687)) (node (lf 3556941843) (lf 12819325099) (lf 9076870068535266394278) (lf 13087637548)) (node (lf 50579682574348) (lf 4899512325) (lf 1007667) (lf 13422362691)) (node (lf 125906229436579) (lf 1712209) (lf 17114833089) (lf 125906229436579))) (node (node (lf 10268844169) (lf 8855301943827497320592) (lf 123710025162911) (lf 12080701492)) (node (lf 30238247673875) (lf 35738356244535) (lf 16175145189) (lf 12080242740)) (node (lf 14966579355) (lf 7896134315035445444742) (lf 1859763) (lf 17046683715)) (node (lf 12282355879) (lf 14698602707) (lf 3252619) (lf 12282355879))) (node (node (lf 1302673) (lf 12282388643) (lf 7181492323) (lf 15033491552)) (node (lf 7895918115861830975622) (lf 106115691372719) (lf 59930162339885) (lf 117659958689846)) (node (lf 53330676293649) (lf 8560262142083443753096) (lf 8389615707) (lf 15302516836)) (node (lf 127555161342088) (lf 135804116066455) (lf 3211543) (lf 127555161342088)))) (node (node (node (lf 2483200005) (lf 3288719403) (lf 6510321755) (lf 3227975)) (node (lf 7674638256168252833928) (lf 100617327796375) (lf 9003074083391570215076) (lf 117657945423896)) (node (lf 1269787) (lf 565315) (lf 140203907735783) (lf 12885450816)) (node (lf 1351717) (lf 14027432133) (lf 69827243663423) (lf 126459138850916))) (node (node (lf 581639) (lf 35737416622125) (lf 1826911) (lf 3244399)) (node (lf 204821) (lf 16980123835) (lf 9076870067985174806694) (lf 123156845821996)) (node (lf 2214846487) (lf 97926681079912863791333380) (lf 67076786634802) (lf 14362001475)) (node (lf 12148056197) (lf 12396576851988690042896) (lf 16980517089) (lf 12148056197))) (node (node (lf 7379382255801213173892) (lf 3557187619) (lf 1843297) (lf 12483354682)) (node (lf 47832447049751) (lf 35738356211759) (lf 7449976939) (lf 125356405981236)) (node (lf 4362346527) (lf 44535120453701) (lf 16980549813) (lf 117661166649416)) (node (lf 127005875364007) (lf 6174687300) (lf 3350935) (lf 127005875364007))) (node (node (lf 1433759) (lf 29140480991253) (lf 15772459235) (lf 15436144742)) (node (lf 17593863946260) (lf 105015911309471) (lf 132507057873069) (lf 16107618358)) (node (lf 123705863905425) (lf 1794253) (lf 8523833403) (lf 1966287)) (node (lf 58827831877675) (lf 9076770979996205891734) (lf 3277083) (lf 58827831877675))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ece3d084c30f4d 0x1ed6211844108c5 0x1ede1f6853d0525 0x1ee606f844905c2) (w 0x5a3ddc0db07dd 0x76c0fb43898712 0x6fc00b47bd89a2 0x10d423047bf8366)) (q (w 0x17ac324860c8f83 0x234306c0730486 0x1f162bc85908f87 0x177600185df0bb9) (w 0x189a3e3c23d0619 0xc1bd85d50c8e 0x1f2e0b7830e8f93 0xc0416747cd85aa))) (q (q (w 0x96c14147cf85f6 0x1f4e12e82808fa3 0x9743eac0c90505 0xc043ecc70b0faf) (w 0x1f7612d87d48fb7 0x17523edc7db0de2 0x1bc22eac0030bae 0x97412d870b0602)) (q (w 0x174c32585ec8baf 0x4843efc00300e6 0x4e409a80630246 0x1f8e16b87ca8fc3) (w 0xa323f2c167061d 0x5d418747e78382 0x1fae12e82828fd3 0x1fb612a805703ed)))) (q (q (q (w 0x71628381c50931 0x7c23f7c0c30505 0x93c0f847f184a6 0x1fd60cd81e08fe7) (w 0xa023fbc1a90501 0x10d423147f9833e 0x1cc2ef85f48ff7 0x17822fac6210bbf)) (q (w 0x1cc02685eb0c92 0x1ff60b383148c43 0xf343ffc43b07c1 0x200e0bf80809003) (w 0x14a2402c43b0b25 0x12ec25e84830472 0x120e13681db054e 0x201e1398271002d))) (q (q (w 0x202623e84cf096d 0x118a405c4d70ecd 0xc32406c42f02de 0x192c312480f85c6) (w 0x2046039837b0bda 0x181a409c1570251 0x7040fa46078c82 0x202c3b1481589b2)) (q (w 0x1c2432f80169017 0x1ce433587be8e13 0x11c4261848c8f7f 0x20661e28374902f) (w 0xf9a40dc1b90d81 0x94c362481d885e 0x93c398481f8d66 0xa3240fc81f0496))))) (q (q (q (q (w 0x6e40f74821900e 0x33408c424b8496 0x20961e683e29047 0xdd41b9839f0695) (w 0x7dc0ca81c8904f 0x91c04041c983f2 0x91c0eb81f69053 0x20b617b82a49057)) (q (w 0x8c4417c1510101 0x74c13b82a49063 0x20d62a782ac9067 0x75c416c82d05ee) (w 0x20e612d8290906f 0xdca41dc8250f11 0x5c41ec3270652 0x21060e981ee907f))) (q (q (w 0x210e0e982770555 0x164a422c8170e59 0x15e42c948478a6a 0x212e27a85909093) (w 0x162415c484d8ae6 0x102c204883a8573 0x213e0ed81f49077 0x21462b383050551)) (q (w 0x214e0dc824f03f1 0x7d242ac5030931 0x6f40fc4857836a 0x9240fb4859849e) (w 0x21760eb808090b7 0x7e242fc2f50551 0xa920cac1f7032a 0xaa2430c1d705fa)))) (q (q (q (w 0x111c2d348638602 0x219e12e828690cb 0xdea434c5670551 0x120424c486b8c4a) (w 0x21be2b682a890db 0x168a438c5370b25 0xba414948738a2a 0x21de29b85a690eb)) (q (w 0xf8a43cc57f0565 0xd9243dc2830a7a 0xfb243ec3670116 0x106c22e487f879a) (w 0x138c244415782ae 0x1dc0c344df89be 0x15cc2c841838306 0xd6c2698356830f))) (q (q (w 0x220e32585d29103 0xdea442c4710915 0x12da2e8c5d10c46 0x202443c51f03b6) (w 0x57418748898492 0x223607580809117 0x223e0a980990101 0x1852448c1c303e9)) (q (w 0xbcc30ac5f10c82 0x30c144489380e6 0x122c2998590912b 0xec01e8294912f) (w 0xd5426684ba9133 0xaaa266c47d0ad2 0x5ec401489b81de 0xe8401483469007)))))) (q (q (q (q (q (w 0x70c0fa8499093a 0x227e06a80fe913b 0x82a450c3430939 0x18a2105c2330336) (w 0x1eba2ecc37b0bb2 0xa9a314c79d0b7e 0x42c0f748a383a6 0x22960ae83148217)) (q (w 0xf8a453c0ef0551 0xcbc1f348a98186 0x22b616a82a69157 0x2092457c33507cd) (w 0x10bc45748b1866a 0x3fa45ac0c91167 0x3bc1ff48b782ea 0x22ee23884889173))) (q (q (w 0x1eba45ec3cd07bd 0x189c1bd48bf89a2 0x230607982aa8c4f 0x1262461c4d70f5d) (w 0x17043d744cb8996 0x231e1e683e0918b 0xc52464c4db0f5d 0x9743f748cb82de)) (q (w 0x233e0d487d2919b 0x119a2f6c5ed00e5 0xd3c25648d182d2 0x235606d829291a7) (w 0x22ea46bc53d07c1 0x35c3ef48bb866a 0x96c14040d781b2 0x236e29a83e091b3)))) (q (q (q (w 0x1f2246ec42d07c1 0x41223bc47708f2 0x2fc08248df8186 0x2386024815d0d56) (w 0xaa40f285410519 0xb5c18748e3854a 0x239e2bc884a91cb 0xaac1548237105d)) (q (w 0x20be02e88e0846f 0x2382315c62b06f5 0x10d42c948e982f6 0x2382476c57911d7) (w 0x23a40c188e182f2 0x235e46b82828307 0x157c41048ef8192 0x10bc47786e69043))) (q (q (w 0x1a2c3ac882111e3 0x96c15287029043 0x1c0a479c28104b2 0xb0c152871d11ca) (w 0x79447986e7100e 0x1a2c3ac8821033e 0x2042403c7b10e6a 0x15dc2ba83b9077a)) (q (w 0xc3c2c984670446 0x1444038435062a 0x238439a8183021e 0x1d5c3c288e90f3a) (w 0x53c09d815d0d12 0x43e417876b02a2 0xffc20083d708b9 0x60e32385e48277))))) (q (q (q (q (w 0x186a2f2c05d03ed 0x173c001461b8c8e 0x15cc2d348078c92 0xf4c22083ea9043) (w 0x238615081f6905f 0x954474c05b03ed 0x76429084b691e7 0xa0a290c5410a8a)) (q (w 0x30c46b48f590e2 0x23de32f808091af 0x224247cc5730b25 0x135424b489180aa) (w 0x23f627a87a091f7 0x126a47fc3cd07dd 0xf7a24dc4a10a8a 0x24062c984a18a6a))) (q (q (w 0x3244634903865e 0x241e3a8838c920b 0x24261e6834f07dd 0x202485c0ef0235) (w 0x20a2486c303060a 0xbdc040482984a2 0xbc06942f785f2 0x24460eb82a6921f)) (q (w 0xaa415380eb10b9 0x244e424871c90bb 0x123248ac0c907c1 0xd2a1edc53907b6) (w 0x111c388434b864e 0x17c248bc7130e3a 0x185403945f18c82 0x190606a81168c2b)))) (q (q (q (w 0xfee1fd854d0801 0x1b12200c0ed08ae 0xf6c1ef491989ae 0x113c22688109237) (w 0x247e02b8114923b 0x1c12490c5070935 0x1c3c47b49239092 0x249607783fa91ef)) (q (w 0x34a493c0190ba9 0x159c157492981ce 0x24ae02180450d16 0x24b62b680f50551) (w 0x146c312864b0c79 0x10ec477462586f6 0x192431d84fa925f 0x18021bdc37b0c46))) (q (q (w 0xc0d785cf0c92 0x173e07982a889f7 0x122a311c5730b1d 0x12040ce463b8a76) (w 0x20c604c88309263 0x16c2499c42d0b1d 0x13c0f74935887e 0x174e2e98002926f)) (q (w 0x24e62a58541093d 0x16c2178c61505e1 0x17da30ac5670b12 0x1ca441c0031106) (w 0x236c2c945f18be2 0x24f623884aa9277 0xd620abc3b302ad 0xca41ab43598652))))))) (q (q (q (q (q (q (w 0xd6e194835a86af 0x14a222dc3b308b5 0xc9c1a44529876a 0xd1619383448693) (w 0x78222ec3b308b9 0xed429341e1808a 0x1fd611987f48a4f 0x17a07bc04301ed)) (q (w 0xc9c1a3405f8082 0x223e1d9888e868f 0x148230ac3010c29 0x15840e2452189a2) (w 0x38e01d80e2838b 0xf0a072c03b01c9 0xe9c1e043c3874e 0xd4601f83508783))) (q (q (w 0x12a1a9c03f06a5 0xe4026404b8072 0x11461d58450809b 0x146a229c3ab08a5) (w 0xc7c19f451b875a 0xefe1d383be867f 0x11ea28ec3ad0a39 0xf40e7447b864a)) (q (w 0x38601d80e0839f 0x20520e6c03d0399 0x135c42c481580ba 0x21d6131887490b3) (w 0x2202430c27510c1 0x130c44248818652 0x23ce26d88f2910b 0x209a310c0390c41)))) (q (q (q (w 0xc9423b4827907a 0x18961d6862488ef 0x35a41ec00b1139 0x176c00140d78076) (w 0x176e2f780728007 0x1ca2f5c5eb00e5 0x18e423d40738be6 0x17be324863088f7)) (q (w 0x174a2f5c6490bd5 0x192c43545d38c96 0x11ee325847a8be7 0x17e230fc6470c3d) (w 0x191c30245f98c8e 0xe31a80028c0b 0x179a039c63500e5 0x185c30545e78c2e))) (q (q (w 0xcb619680168c17 0x5a193c327002d 0xc7400b432b8656 0xca61948016863b) (w 0x5a1c3c387002d 0x1cf400b46178cca 0x18d639c80168c63 0x5a31cc6b7002d)) (q (w 0x1d2400b46478eb2 0x192e3a680168c93 0x5a332c741002d 0x1c8400b46b78da6) (w 0x1bbe37780168da7 0x5a34bc697002d 0x1d1400b47218eaa 0x5e3a880168e73))))) (q (q (q (q (w 0xe32009c0130719 0x541c6400b8016 0xd461908350802b 0xd421a9c32106a5) (w 0xea41a943518752 0xd661d8835886a7 0xd6a1abc3b106ad 0x1143fa435b8762)) (q (w 0xc76333831c871b 0x185a194c0470651 0x19bc3184617806e 0x1cf61d888808c63) (w 0x18e231ac66b0c69 0x1a2c32346398ca6 0x192633d86488c8f 0x1992325c67f0c95))) (q (q (w 0x195c35b46658ce6 0x1ade33186d28cff 0x1a5a369c65b0ddd 0x1a1c39046978c9e) (w 0x1c8633b87388ddf 0x120a00bc683002d 0x13cc0d744838ad6 0x201c2ea86010c4e)) (q (w 0xb6016806c8e73 0x1b625c854b0979 0x189a25cc25b0525 0x1644214843d0aea) (w 0x11d429f44bd8b2a 0x1d16027809e8e83 0x1d2612f82610ba9 0xae613a83010571)))) (q (q (q (w 0xfec1fe856906b1 0xc7431887de8e9b 0x2342ef8636863b 0x164c0a1841108a2) (w 0x15cc410830f061a 0x1dc433a87de8c63 0xe841a347518e86 0xd4a3aac49d0932)) (q (w 0x1f7a1a9c3a90bea 0x10fc23145f583f6 0x5400987088eb3 0x21ae13886ee8feb) (w 0x2206221844b1021 0x12b23fac00b0fe9 0x187c1a8489d88e2 0xee4440493f8bb6))) (q (q (w 0x71c4504881877a 0x250e2bf88649283 0x2fc4a2c42f07c1 0x56405680f6928f) (w 0x2192056c2a70556 0x18b207bc57f05ba 0x176a4a4c3bf0ba2 0x1f924a5c2e505ce)) (q (w 0x124082494d85ba 0x23ee1a088fa929f 0xf82176c2ed0b4d 0x1bba4a8c3cf083e) (w 0xb742d349538902 0x255e28984b692ab 0x25662bf844b05d9 0x256e1d683ab0b45)))))) (q (q (q (q (q (w 0x50e0a081430b4d 0xbb62bf814905d9 0x1062072c88301c9 0x10661e7841f0886) (w 0x1cc2441c5b71189 0x231644187350b66 0x25763b885bf0ef9 0x257e191831f07c5)) (q (w 0x170e2e185c10f31 0x25861f0839707c5 0x258e1d383ab08c9 0x18641348741067d) (w 0x1d0631585d10bba 0x2596195832d0ab5 0x259e1c8838f07cd 0x25a62da85b30f31))) (q (q (w 0xe408146298c52 0x5b423340398076 0x25b60a380fe92d7 0xaa24b7c1750629) (w 0x140c36f497181aa 0x1dfc48349738dc6 0x169a284c5090a22 0x4c3774511887e)) (q (w 0x2e3c180150016 0x127a009c5610f45 0x120419649078902 0x5c60b885da92eb) (w 0x20424bbc3d70ab5 0x25e63ba87470cf2 0xf7a4bdc8990cb1 0x1b4a4bec323063e)))) (q (q (q (w 0xeac230497f84e6 0xbec4344981874e 0x145e28b85a490d3 0x260e31384750ba9) (w 0x12224c2c5390959 0x4f415a498788e6 0x26262bc8804827b 0x9ae13583d10a7d)) (q (w 0x4f616d813d061d 0x23e24c5c3d107c5 0x49420c498d8876 0x263e271853e8833) (w 0xf7a0e2c4810389 0x20424c8c4890a72 0x264e1f389510662 0x174a4cac2e30b4d))) (q (q (w 0xc9a132c26504ce 0xaaa133c27704f2 0x77c446499784da 0x223617b82a70552) (w 0xdda4ccc5370b49 0x9d442f499b878a 0x2676197836e90bf 0x267e12d82e30525)) (q (w 0x81a444c2551111 0xc3a0cdc2330336 0x2686170823382ca 0x12ea42ac4d710a9) (w 0x6fc1c449a388fa 0x26960b480fe8713 0x12a24d3c44708c1 0x96c3f749a9869e))))) (q (q (q (q (w 0x235429e83ec9357 0x14e425448d581b6 0x26be2be8810935b 0x26ba4d8c3cd07d5) (w 0x56c49649af8af6 0xfec1ff813b0ab2 0x126428683468277 0xaa2286c481093a)) (q (w 0x22e41fd85590b5a 0x28c07045ad81de 0x26d60e584ae9367 0x7d23fdc1690ff5) (w 0x7d24dbc0290066 0x23724dcc025005e 0x72c25849bb879a 0x26fe2768626937b))) (q (q (w 0xa0a4e0c63b0501 0x176c2e98749016a 0x14cc24449c38bda 0x11242208810938b) (w 0x11260ae81148883 0x20424e3c1770629 0xc544d082df02ee 0x15dc2c949c9861a)) (q (w 0x27224e6c4211397 0x9cc38449cf9396 0xe7c1a349d184e2 0x274e2188810868f) (w 0x211e216884711b9 0x27562ba84f10b21 0x7da4ebc18b0501 0x16c1b849d9847a)))) (q (q (q (w 0x22c043846493b7 0x108421889c893bb 0x15d427c89ce8843 0x275421085930b2a) (w 0x273e2ae84968843 0x17524efc0c91161 0x2dc14149e1834a 0x279629d87d493c7)) (q (w 0x21ea4f3c05d03f1 0x27ae06489e9866a 0x27b60ed856b054d 0x27be12c825b0dd2) (w 0x12aa4f8c9eb0e15 0x278a4f9c2250442 0x27cc2ed85d50e92 0x27d6187815f02d6))) (q (q (w 0x176a4fbc0b70ba9 0x32414449f98c0a 0x2440a585da93f7 0x27f6111846708c6) (w 0x76c0fb88310239 0x197c12d89ef0dd2 0x53c08c465f8e1e 0x3ac08d414f823a)) (q (w 0x27fe044889293df 0x8f438c84db03f1 0xc32500c16b062a 0x10bc47749f593ea) (w 0xaac4dc89289407 0x197c37481db0ad6 0x102c141825904b6 0x32413e8a030e26)))))))) (q (q (q (q (q (q (q (w 0x197e4f8805d09a6 0x76c2b5889f055d 0x96c18786e905aa 0x1a440b3828304b2) (w 0x1c7232fc0c90cbe 0x174500894b0b6a 0x132494c65d0e1a 0x59c08283150112)) (q (w 0x10ec38d89290d22 0x27d42e985e311de 0x6940d682610e92 0x1c341448283033e) (w 0xd744f2865d0e0e 0x1c4c26180c913e2 0x178e32f87171406 0x27ea32fc56b1119))) (q (q (w 0x1c1416586b10352 0x10f44df45e38bc6 0x1754446c5910852 0x31429b825f10e2) (w 0x24a61448281016e 0x14dc43887491119 0x10a621489ca911b 0x13cc27689bf8c4e)) (q (w 0xa0c05b85d5097a 0x24a40d281ad111a 0x1c1c38685e30e36 0x10ec48044bd8cba) (w 0x23d2446c3350bc7 0x1ce24e5c435017a 0x23d40d281ad016e 0x20407582ac8e73)))) (q (q (q (w 0xab6128824705ee 0x118a47ac4731305 0x12224c1c4230886 0x27c61f189e58a72) (w 0x27d62ba84ed0b21 0x25de2c3856512ed 0xb42152c8350549 0xca425d48358602)) (q (w 0x280623e81c3036a 0x23aa460c2791181 0x25c0fa4a058ae6 0x9dc194409783e2) (w 0x12ce2598358940f 0x282608b80250235 0x77613b81dd0555 0xacc0c6821f0fbd))) (q (q (w 0x7e20c6c1770616 0xc7c1f2430b80b6 0x3c415443e58646 0x98c174829881e3) (w 0xbdc07880808533 0x112c2d340f184f2 0x188619e86208897 0x191a505c3a10695)) (q (w 0x118a506c1b3037e 0x70c0fc4a0f885e 0x1692509c0551423 0x175250ac2e50a32) (w 0x76c1554a178342 0x1541a183709433 0x26164c283ee80ab 0x7e2451c2771145))))) (q (q (q (q (w 0x9340278a1b8376 0x7c401381f6943b 0x75c18182a6943f 0x10c02282aa9443) (w 0x6cc0df832a9447 0xaac0ac82a6944b 0x131423888d282b3 0x289e1de846491a7)) (q (w 0x28a61de817708cd 0x28ae1ec80f30805 0xfe244ec4c51139 0xbf415343f98ab2) (w 0x7d2516c27503ae 0x202517c09700be 0x20aa496c2f7125a 0xd5a02fc07900be))) (q (q (w 0x9c0f84357808e 0x20ac0eb824700be 0x156414f840280bf 0x20ae26789a2848f) (w 0x224224bc4d9092d 0x6ec49b489189b2 0xbd413a82a6926f 0x28c6128830a9347)) (q (w 0x28ce0ed856b1055 0x122a4d6c9ad07dd 0x123251ac471098a 0x14c251bc339035a) (w 0x36c4d24a39849e 0x43e08781849477 0x33c51ec1bf0519 0x7e411781e0947f)))) (q (q (q (w 0x15042a587549483 0x291605981189487 0x11c426283350919 0x2926205899a948f) (w 0xd6a1acc04706b1 0x11c39e435b808e 0xb61d1802c8e7b 0x12ca1d1c26f13a1)) (q (w 0x1c3c3fa44b3808a 0x140628085088feb 0x2302284c56d1455 0xfc1a948c18ada) (w 0x23ee28288fa86a7 0x132a42ac55d10a9 0x15b445c44cb88fa 0x27462b38a209173))) (q (q (w 0x152509c4d91425 0x131445d405589b2 0x91e2a782469177 0x106249bc24d126d) (w 0x133c50044198b02 0x43e04a810e8b03 0x8da41ec8911079 0x2428642379446)) (q (w 0x3c600680f08a1b 0x247218ec6170639 0xeac22048918756 0x22061d588808883) (w 0x264a48ec96313f9 0xc7c3a043e587ca 0xec41da806c8e83 0x14362ae850c8763)))))) (q (q (q (q (q (w 0x2a3ffc0bf0ffd 0x255a27fc50b09fe 0x13f4005450b8396 0x8d418345058a0a) (w 0x8d60ac82a7033a 0x1b4a27ec4fd0931 0x1cc3214957837e 0x169c11585a29327)) (q (w 0x25fe138897e93fb 0xa12500c1a90511 0xcd44f842858352 0x28ae0d387489443) (w 0x1d22525c3cb07c1 0xba41484a4d818a 0x294622685a6949f 0x294e0ac8a2d0101))) (q (q (w 0x293a52ac1870f0d 0x13441d84a4f84c6 0x13440ed83b094af 0x13ac2dd8a548763) (w 0x16e4210877294b3 0x1e1c39d866d074a 0x26844e94a5b901e 0x1e1c2bb85b90ee6)) (q (w 0x61c2ca859113aa 0xe9452d823f0482 0x17b24e9c73b0cda 0x296e2f9823f0482) (w 0x1fc626b81c10fe1 0x1fd430a89d30de9 0x61c2c887870af2 0xe141d9837d076a)))) (q (q (q (w 0x296439384eb0706 0x1dfc2cc86bb0f06 0x296616b830c93a7 0x204252ec4eb030d) (w 0x28c14a4a5f8482 0x6b430a85dd0dea 0xa0c3fa862b034a 0x15e42bb84310502)) (q (w 0x16442ca89f50a6e 0xdf41da85b90ee6 0xe941c183850766 0x13ac52a873b0cda) (w 0x1ddc1c1850109fe 0x72c3bf89d30a0e 0xb043e2870e8863 0x10c436c84eb0e1f))) (q (q (w 0x274c1c1850109fe 0x18543c344318efe 0xed42bc85730fea 0xe0c1c283b306fa) (w 0x189a52ac4eb0b22 0x12242ca839713ee 0x6b42bb85750fa2 0x1b644428591034a)) (q (w 0x1cec33683a50e1e 0x295437a84c308e2 0x13ac2188a570ef6 0x1ddc1c1850109fe) (w 0x10c63bf89d30a0e 0x1e1c3b98a050f05 0x1c9c2dd85c50b82 0x135c3bb44ff8efe))))) (q (q (q (q (w 0x10b419a89008a03 0x274e0bb85de8e1f 0x136c3bb888d0eb9 0x14024fbc77f09ae) (w 0x271a280c8d90352 0x169c4a589c78482 0x1e1c3a486270886 0x13dc27786150042)) (q (w 0x14ec31d87f5091a 0xa0414487d30a6e 0x1bd426b87770352 0xecc1be83b50a02) (w 0x19b41d28383070a 0x863b984c10e76 0x1e1c16e82c30fe9 0xe141be830f0b66))) (q (q (w 0x1b640b7877f0706 0x1e0c3bf86bb0042 0x863b984ff13ee 0x632221c2cd0f05) (w 0x7c186830f014a 0x1fac16e857f056a 0x29612e89590fa6 0x63639d866d074a)) (q (w 0x1fd2280c0911021 0x110c36c818d058a 0xe141be85b30f0e 0x1dfc3c187730706) (w 0xdf617187ca831b 0x27dc27f818d0041 0x842df877e8043 0x229a010c9f70f06)))) (q (q (q (w 0x8f4465418d8ada 0x16fc3b987270707 0xebc1da85310b82 0xe1601084310efe) (w 0xb42221c0e70555 0x172c30a831b049e 0x13fe1d983b50636 0x10c41d783b51471)) (q (w 0x10822e5c77f0042 0x8f439d866d074a 0x1c9a210c6bb0ee6 0x172c210863b84a6) (w 0x8429884ff0dea 0xed41d784310efe 0xa32210c3850f06 0x57423644ff84da))) (q (q (w 0xecc47c8315083a 0x1e1c393823d075e 0x131c1b443b38f06 0x23c1d8877b069e) (w 0xb9437a8811010e 0x50c186880f13aa 0x23e418a8437084a 0x15cc39d866d074a)) (q (w 0x14c411e824f0d76 0xed41d784310efe 0x101c205876f0eba 0x16e439387870766) (w 0x8429884210b8a 0xed41d784310efe 0x1c9a043c3850f06 0x14c411e85c50ffa))))))) (q (q (q (q (q (q (w 0xebc218877f0042 0x23e043869d076a 0x1dcc31d823d12dd 0x1dfc0108531011e) (w 0x1a741da83af0862 0x70442a4021810e 0x23e06a83f0810f 0xa221c2c4471019)) (q (w 0x111c43f43a5949a 0xec621e8594875f 0xfaa1d9c18b0fbd 0x35415243b5869e) (w 0x9d445344218396 0xcbc1b844318ada 0x18ee13a82aa8b97 0xb74187466d81aa))) (q (q (w 0x118c1c884648d3b 0x1aee06a885e8723 0x11f42c0883d145d 0x8404046d9899e) (w 0x120e01084828103 0x8da37ac0211005 0x8442e42378042 0x1cee010890c8e4f)) (q (w 0xbda3aec0211061 0x8400a42f78042 0x1dbe0108888802b 0x4ea32fc0210cbd) (w 0x84496413b8042 0x3c601080f08ee7 0x20a2156c0210559 0x8452947778042)))) (q (q (q (w 0x1dee3dd84528043 0x1dfe0e582d50549 0x3fa3c1c2231385 0x11415247878166) (w 0x16e43d647bb8086 0x9d443147df8b6a 0x1ff613c8a068feb 0x20aa401c1d70101)) (q (w 0xaba407c1db0ffa 0x1ff2157c30104ea 0x155c0ed84bb143e 0x134428f806c9053) (w 0x12fc39e84b69063 0x1d7401781ee896f 0x12fe0288a090232 0x45239ec4cf1079))) (q (q (w 0xaac41489b90eba 0x217602881db054a 0x61202cc0590101 0x74c42b486380f2) (w 0x288c39d872690af 0x143e287849e9113 0x1ef2292c525096d 0x16bc1fe48a78ede)) (q (w 0x15462a985510552 0x2022d7c2d5061d 0x16c2486c17d02f2 0x7da22cc58708b2) (w 0xab2496c1db055a 0x3ac42849b983b6 0x281e0ed82a493ef 0x217441587fd0555))))) (q (q (q (q (w 0x77c4164a2f83b6 0x1cf440741df921a 0x1cf62a4855703b6 0x2172407c8a70e61) (w 0x1adc398800509a2 0xd9c43e804a905b 0x9c01983709473 0x12140d98234949b)) (q (w 0x1422529c1db04da 0xf6407980b102ae 0x29561c2878a82af 0xaac0ac810d114d) (w 0x15ac26884bb0aae 0x134c2064a5783b6 0x246c4574a61909e 0x15ac0ee48af866a))) (q (q (w 0x246e16e87ca83bb 0x3821d2c3a50501 0x23fc3384a6384c2 0x24fa532c03b007e) (w 0x111c4d8493f8752 0x8ce17382329363 0x176a4f1c26113c5 0x289a533c15f02d6)) (q (w 0x14400b4a2782da 0x20a408a84d114d3 0xa0c11e815d0166 0xb5412c830d061e) (w 0x230450382ab03ba 0x29ae0ed856b01de 0xa0418682591159 0x213c0fb819f047a)))) (q (q (q (w 0x76c2b5805d09a6 0xa9c2ab84b694db 0x21942d182d50a26 0x29be22381db0ad6) (w 0x1b8a538ca570f5d 0x19fc002885d09a2 0x15ac07788c103ba 0x12f438a4a7383b6)) (q (w 0xb54153827514eb 0x20ac0b7869d061e 0x76c5358a6d06ae 0x1a2c5384a778ad6) (w 0x29ac536835714ee 0x29c645386e294d7 0x18ec5118159021a 0x29de0ed856b04ea))) (q (q (w 0x1b3453980f70db5 0x29ae53586e714ee 0x29ce1ab8a570f31 0x3bc31d87d70e25) (w 0x1b7433b8a6d14e6 0x29ae0ed856b14d6 0x3bc46081dd1059 0x203a416c1db0ad6)) (q (w 0x18ec5118159021a 0x29ac0ed856b04ea 0x1c142bf8a6e901f 0x1cd44168729101e) (w 0x1c12407ca6b0e56 0x14d42bf83ed0cda 0x111c0ed856b14de 0x10bc482466d8e52)))))) (q (q (q (q (q (w 0x33406786b6905b 0x29ae11c84b6920b 0x6fc1838a73865a 0x157c14682c30366) (w 0x9b40ac82a71446 0x76c4cb80e701de 0x28f41964a778ad6 0x29822a2c545090a)) (q (w 0x76c4cb810d01de 0x6cc1c44a618ad6 0x12dc11c852914c2 0x42408688a70a8a) (w 0xa9c0ac80ef01ce 0x9b451181db132e 0x19fa1c4c56b101e 0x10402c45299406))) (q (q (w 0x151650186da80b3 0x203e01d803f07e1 0x5941dc8519135d 0x118c23085a70b52) (w 0x111c1f545199452 0xc8e19083230e7e 0x1c824d8c34f1361 0x1462530c1c7036e)) (q (w 0x14430b870905ba 0x118c4c0815d022a 0x15fc4aa461792fa 0x1c2a4c0c71712ab) (w 0x185e4c0861712aa 0x4524c0ca030dc1 0x14a4028888b9116 0xb541c4835902ae)))) (q (q (q (w 0x15b415482ab03a6 0x185a53cc40d01de 0x9d4201843f085e 0x29e42ac827904ee) (w 0x1034077856d06b2 0x144420146178712 0x2514288c3cb0a6a 0xaa416a8a7986b2)) (q (w 0x2cc20680ef0ada 0x1b3253dc3890c2e 0x9d453c82dd1406 0xe2430b80b314f6) (w 0x185e20680ef0ada 0x136c2d3857f0e31 0x1eec40182a494f3 0x29e4223878e9007))) (q (q (w 0x23cc3714a7989b6 0x1126059844894f7 0x29f62a28447141d 0x185e30b840902de) (w 0x1b920abc27902ad 0x2a065018a7f940a 0x260c2d185150c55 0x258c33889af0bbe)) (q (w 0x21cc4084a838722 0x8cc1728091135e 0xc5418784650722 0x21ce223816f1306) (w 0x8cc18782e51505 0x260e3af816f144e 0xc5423283910a01 0x28540b782e70a2a))))) (q (q (q (q (w 0xf4c1d485a70b46 0x203c1f683f10a6a 0x90a1c8c3231306 0xa0430880c5142e) (w 0xb944a580730506 0x8cc1878a270a7a 0x5bc4f1831507da 0x1d2c3bc87650f1a)) (q (w 0xe461c886e10cfa 0x12ac3328479124d 0x67c0f781cb03a6 0xf4e39f8671074a) (w 0x175223cca050f21 0x10bc48a4501834e 0xd642b685110c23 0xf923a5c3890812))) (q (q (w 0x145421780c9144e 0x15fc4ac82eb0b46 0x1d2c16a84310e0a 0x198439284090e46) (w 0x1ca2175c3890e5e 0x1dfc25645a3905a 0xfac29a85390b4e 0x1b3c17585a28e97)) (q (w 0x21fc39442eb8c2e 0xbac06a80ef0eff 0xf2c30842eb8c2e 0x3bc20483590806) (w 0x10fc22387290ada 0xe2430b86cf05d6 0x1466217851885d7 0x20843a986850ed2)))) (q (q (q (w 0x1462308c5a9075a 0xb0c385865d0e0e 0x16a42bf83ad0c22 0xb0c38b45198b4e) (w 0x169c2b9857f0f52 0xa3228cc2d50a32 0x28941958611819e 0x10fc20185090a8e)) (q (w 0x288c15483590a32 0xe242b684091086 0x72c469451984da 0x245616187a88c2f) (w 0x249e17585190819 0xb0c50bc8f90f21 0x7045054a25885e 0x7e42988371037e))) (q (q (w 0x1e3c289823d076e 0x15fc2d2831108ce 0x29e40b7842f05ba 0x111c512891705ba) (w 0xe2428c835b101a 0x1466175892700ba 0x245e0d981bf0cc9 0xa34217855f142d)) (q (w 0x9b41d78927922e 0x35407780e70212 0xa32084c2eb0a32 0x1cb428cc1c10ac2) (w 0xf841ef80b3066a 0x1c8c16a842f0a22 0x15b420482a906b2 0x283a505c38904da))))))))) (q (q (q (q (q (q (q (q (w 0x174223811502ba 0x25160598944942f 0x1ca420683cd142e 0xbae08482eb1416) (w 0x3bc39484470efd 0x42608482eb01aa 0x1a7438985af0861 0x1c84028811502ba)) (q (w 0xbae2b6884302ae 0x57c4f9825f0ea1 0xc3c186828308ee 0x258419b89e3084e) (w 0x20c28883e107c6 0x10c417f808105aa 0x2cc3f5871310c2 0xd643b084c705d6))) (q (q (w 0x1dc43cb856d0812 0x732175c6770cea 0x12b4288c5d30c06 0x14dc29d825f142a) (w 0x278c1448281018a 0x16844da82a48b5f 0x62c3a8469d85aa 0x8c23b84ad13e6)) (q (w 0x1241b48367071e 0xc340ae816b022a 0x113c2d7869d061e 0xd3c4f1874b089a) (w 0x1dc41478761098e 0x62e3c486750e86 0x72c26085150955 0x67c15281f90c4e)))) (q (q (q (w 0x8f4011853b0e92 0xa244b0842705aa 0xc3c18a883b0506 0xf340ae80c911de) (w 0x1dc40c5805d022a 0x62e3c486750e86 0xcfc0e684c30955 0x189c30e86030a2a)) (q (w 0x28542ea85dd0ba6 0x14dc29d825f0046 0x278c21382830512 0x20ec1e683e112c2) (w 0x62c059840d06ba 0x1e5c14782eb0f12 0x62e33a87430ee2 0x72c3b787f903dd))) (q (q (w 0x14f429c84ad0f32 0x1d84263834f07de 0xbae3c486dd0cee 0x49c18a80850265) (w 0x17543a885fd14ce 0x14dc12f8023142a 0x1fac14182891076 0x113422780c913c6)) (q (w 0x4343c482eb10fe 0x62c06a80ef01d6 0x1dc41c487970dba 0x42439586750e86) (w 0x1e6c4468794810b 0x6fc146855f0ac2 0x55e13681570e42 0x3340c5c0cf0e41))))) (q (q (q (q (w 0x10342b6884302ae 0x1e620abc3590ec2 0x6fc39042eb89b6 0xbac0fc43698366) (w 0xa342a082a90eba 0x1d022d7c26d0cee 0x1c4c2bf82dd14a2 0x13bc19e879b0586)) (q (w 0x221440b884d0732 0xda435f87950142 0x16bc0cf81b90382 0x19d43b88797022a) (w 0x1e241e6805d06ba 0x1cac04281570812 0x7d22d7c1090712 0xda439081d305d6))) (q (q (w 0x1742d780cd019e 0x214084838902ae 0x136c3b781f882af 0x4341b4840d0f32) (w 0x55c07780e701d6 0x2160848677010a 0x4260a88863060d 0x43636d89b10da9)) (q (w 0x18420abc8f10f39 0x100c3238a0d0a8e 0x9b4406843f0a12 0x1024421835902ae) (w 0x55e3ce856d01de 0x2022d7c76f0f5d 0x6c40f78245049a 0x1876501879c848b)))) (q (q (q (w 0x28c1f7469d810a 0x240c1b8474187aa 0x42416187b11192 0xd6c11b82a90136) (w 0x9b4206805d085e 0x1cd40ab869d0dce 0x1d46042879d0712 0x1ed41ca84ef1291)) (q (w 0x20c09b888508ce 0x2c408f814d030a 0x70450686c90f4a 0x1534146819f0372) (w 0x57421787510a82 0x1e4c3c28757022a 0x9b4206805d06ba 0x1eac39a81570f3a))) (q (q (w 0x21434e86e70712 0x23242d781f8823f 0x47c07380eb141a 0x55c206805d0d16) (w 0x1a7437383890e6a 0x1e741e68945010a 0xe2439a81570f26 0x157424e4085810a)) (q (w 0x15643fe88b8823f 0x45c04a823682af 0x2562b680ef0232 0x4641ac80530ff9) (w 0x15b4077813b012a 0x2cc21788c680a7 0x16be16086c68713 0x33434ec0cf0651)))))) (q (q (q (q (q (w 0x25409d81dd0ea3 0x776136856b01de 0xdd209dc0ef0275 0xb14356477f8792) (w 0x23e047874a8ffb 0x111c3a5c4c7069e 0x1e7c431c7631077 0x18ec18348f18f16)) (q (w 0x11403d807d0f76 0x1f3415449458086 0x1f36223839101aa 0x4364c08a030219) (w 0x15c07383d31295 0x168439382a90106 0xc3c4c1827505aa 0x278c11e80a50e22))) (q (q (w 0x1cfc26388cb02de 0x1d7c3c6876d0ce2 0x9d43e643d38db6 0xd6409d810c8f9b) (w 0x2bc2ad410d810a 0x7e41bb80d30922 0x8dc3ae809b1426 0x46c13a85850862)) (q (w 0x2be26c805d01de 0x75c1fe888f1425 0xaa4152855902ae 0x34e02e80ef0236) (w 0x251406980af0211 0x2be02e80ef0236 0x2bc069ca030dbd 0x8da2c2c08500a6)))) (q (q (q (w 0x99c073811b0136 0xdd41b98343107e 0xdd602e84d910ae 0x19e43a388730f15) (w 0xd6c1ba879f0eea 0x2514042810d0b0a 0xd3c223808e821b 0x1b5436d85858986)) (q (w 0xb7425e49838dc2 0x260c1e987cd0f96 0x251404283590276 0x42415243d3821a) (w 0x12b231dc63b0213 0x26043e6c4710986 0x43409d834d1307 0x17408d863b0396))) (q (q (w 0xf4e077808507a6 0x203c19183a910e5 0x111c4c084c3011e 0x136c3bf480f8a8a) (w 0x4341e9880e8eff 0xf4e26d878e821b 0x21ca4d8c0b3118d 0xec191816f12c6)) (q (w 0x151422389810722 0x46c0ae8a7c8723 0x215c1a1852901ce 0xe4402e84d906e6) (w 0x15b41ad808514aa 0x15b44074391821a 0x260a086c391021a 0x4ec155834d0396))))) (q (q (q (q (w 0x214069880f01de 0x4342ae85410a92 0x210c25f8328821b 0x3bc09d88c1140e) (w 0x45a1c8c1db0ad6 0xfb405980d50c76 0x29bc29b85350506 0x15ac4a2839103b6)) (q (w 0x22b2294c447010a 0x294388830f04ea 0x5bc39f86710eda 0x2960ed856b0db6) (w 0x15ac0ed815914e1 0x2042428a6a8a8b 0x151402880570cfe 0xaac0ac82a701ce))) (q (q (w 0x1b322a2c1db0ad6 0x14a42a2827512aa 0x25141c880a5088e 0x213a052c0850ad6) (w 0x76c2b584cf0b02 0xfb429a8a6e8a53 0x2940864545888e 0x4363e6872c814b)) (q (w 0x72c09d834d015e 0x21402e811b0c76 0x283a057c56d01de 0x2bc2a383fd087e) (w 0xd6402e811b02ba 0x15b407780530276 0x1b3c2d1872f010a 0x2bc1c8866c815f)))) (q (q (q (w 0x2a0404280a50cc6 0x130c12081ae814b 0xc5418784ab1296 0x18245338515039a) (w 0xc3a486010c56 0xf8c01188070bba 0x14ec29e825f142a 0xa2421c84270a6e)) (q (w 0x278c06488ef0506 0x19d43a18771051e 0x29436e87970e56 0x6be4c6879a815f) (w 0xd5c41589df0f29 0x15ac3958a6d0ec2 0x19dc1c8878903b6 0x21405286dd015e))) (q (q (w 0x2be431878a814b 0x11e4059855f0519 0xcd4246819f1166 0xe141c8c26d0ebe) (w 0x135c26080af08e2 0x209406a8a44815f 0x1d94223833510fe 0x135c057879f0f1a)) (q (w 0x3ac11b89ee815f 0x4621f1c76f04aa 0x18d223cc0cd01ce 0x245c32586490b0a) (w 0x7e40ca81bf0382 0x11e413680af07c6 0x8d415b819c815f 0x8d60e988a30902))))))) (q (q (q (q (q (q (w 0x158414680cf002e 0xe4215bc26d0382 0xe463c684c308e2 0xe443d385850ecd) (w 0x11e405782b70f42 0xd6409d8945014a 0x210c0c540af810a 0xd3c47f80d50232)) (q (w 0x2bc3cb87610f12 0x21405284790276 0x135c52140af86b2 0xe44146878b019e) (w 0x150423c826d122e 0x33c3aa418b8ada 0xade0e084d7051a 0x1d9a0c5c3850315))) (q (q (w 0x62c3c787a71076 0x42408d418b8ada 0xfbc3cd80d50586 0x33c390898d03a6) (w 0xda41e6834f051a 0x62c3cb87610f12 0x9b405785410ada 0x2be04280a508f2)) (q (w 0x14c09d88430d39 0xf4c413405381de 0x11e41368927019e 0x6fc0fc410986b6) (w 0x9b426d83e3104e 0xb0c3d6418b86ea 0x42407b8a050e32 0xdd40c5879901ef)))) (q (q (q (w 0x11e44a2805306b6 0x4260578085014a 0x215c1a18045064d 0x11e41b98827102a) (w 0x136426d80f686d3 0xd6c1368a3f06d2 0x28fc1b484db0f32 0x4242a0856d06b6)) (q (w 0x214052826d015e 0x3de05988b2815f 0x1e2c0f7875d023a 0x14a42a2875f122e) (w 0x265c06a82a708f2 0x9b42b581db03ba 0x76c0ac88a70f32 0xca2084c26d0ad6))) (q (q (w 0x120c42781b3037e 0x564453810909a6 0x2bc2b581db128a 0x294136808508f2) (w 0xcb40f58754815f 0xa340838235132e 0x10413681c10ac2 0x249a084c05d00a2)) (q (w 0x9b43328843020e 0xd9a11ac38500a2 0x1e54261834f066a 0xca63cb87610f12) (w 0x1240528109046a 0x2bc02e83590276 0x8dc08b4109810a 0x21408480cd01ce))))) (q (q (q (q (w 0x2bc02b80a504da 0x1e641c2878e8213 0x152c02e826d056e 0xa3211ac56d0a82) (w 0xe143af891701ee 0x8d419488f104da 0x15b42a0805d0092 0x45c0a681848093)) (q (w 0x12406680e70162 0x9b404281090a9a 0x1260578057014a 0x39c0408a5314e5) (w 0x1c9c4cb81590042 0x1242b581dd03b6 0x2bc020805100ae 0x126052826d010a))) (q (q (w 0x1d2c391818b0e61 0x14c1ad8729088e 0x124397872b0cc6 0x2be04280a508f2) (w 0x6cc07bc3890519 0x15b451f87290d6e 0x21423c80af0a82 0x12439580a504da)) (q (w 0x1ca42b6813a815f 0x17439183591076 0x1cac042872f015e 0x77433640af8092) (w 0x1cac0528085015e 0x39c32340498092 0xff40598a4a814b 0x2be2b680ef012a)))) (q (q (q (w 0x1872084c19f0fa5 0x294c052413b8092 0x15ac0ed8021132e 0x15b402940a58f56) (w 0x2234464876a80a7 0x2643d887a503f2 0xa340c2855f0ac2 0x2834136811d029e)) (q (w 0x4ec373808508f2 0x2cc1f0414d8092 0x14c3c983cd029a 0x21423c879d085e) (w 0x14e024813b0dce 0x283402988bf109d 0x21409d86e708f2 0x2cc32040538092))) (q (q (w 0xf341a783e111fe 0x118c21f80af0f26 0x174087876b014a 0x10bc029805100ae) (w 0x4ec373826d02de 0x1cd43ce868b010a 0x291c3d240498092 0xb8c16e86e880a7)) (q (w 0x1b0419a86b8810b 0x22f41cd848e814b 0xf414b40af8676 0x5944e9410f8076) (w 0x5362a783f88277 0xa420c5c2410625 0x77611082251332 0x8d61e683d101c5)))))) (q (q (q (q (q (w 0x189432283bb0bbd 0x17e407142978a36 0x1d240d082808627 0x174c4e385ec8653) (w 0xe260d9895686cf 0x7e42ab81130519 0x8f437f84d710aa 0x5bc18881c10abe)) (q (w 0x119c11f88808227 0xcd42d2831109be 0x1bc408986fb0992 0x169c22386f70812) (w 0xb0c04286e90afe 0x280c365816f085e 0x12437586ed0cb2 0x280c16686ca8227))) (q (q (w 0x44e02481130d5e 0x3a408c805d0e99 0x12ca1c8c0cd07b2 0x7e40f7814d09b6) (w 0x1f820a6c051147e 0x1b4c14681890166 0x90437f814d12fe 0x1bb432c823d047e)) (q (w 0xe24217816f0de6 0x157c188865b0722 0x169c22386f7087e 0x2140b786e90afe) (w 0xb34357414d8586 0x44c50186cb029a 0x16a2089c0490dd6 0x262a0a6c3ad0756)))) (q (q (q (w 0xdf408943898176 0xf4e42a87308737 0x7042af828d0aae 0x1adc24083d287c7) (w 0x7041f180cd019e 0xf7c10889e487a7 0xcd426488af10f2 0xba413183d30e5a)) (q (w 0x1c8c161842f0e0a 0x35422442118812 0xf3443f83e108c6 0x1034394805d088e) (w 0xb3410886b287a7 0xe6c367842f07a6 0x119a108ca030226 0x132445743d38122))) (q (q (w 0x5b409683e487c7 0x4b6217888108ce 0x7d43b7828b029d 0x17439884db03ee) (w 0x1c940e5812d0e46 0x169c33186610e3e 0x17c41dd896a825b 0x38c2fb85fb0be6)) (q (w 0x1c9407c812d0532 0x15fc21786610e3e 0x7fc091895905d2 0x106415a887903f6) (w 0x38e13182e90afe 0x4b619d84f70739 0x1c1416680e30d65 0x1c1417489430586))))) (q (q (q (q (w 0xe6c50186cf0586 0x1bba071c2110226 0x4640d981bf01d2 0x28141be87008227) (w 0x5b4502873282db 0x19a071c0e30092 0x4dc06283950426 0x17fc2f48127026a)) (q (w 0x2441d285f10bd6 0xe42033c467123a 0x6fc3774137801a 0x47e267811e82db) (w 0xad453381230625 0x16941768229061e 0x15fc1318a4f10ea 0xb8c33a877101f2))) (q (q (w 0x1f1c0fc41fb8df2 0x9cc066828c8423 0x38c3ee86f88533 0x7c05742ed8092) (w 0x17cc2e9847b12c2 0x73c03686030982 0x12940c984e30f2e 0x144c11483570a7e)) (q (w 0xf3406e81cb089a 0x21d44ca85a507d2 0x1d0c3b881fb149e 0x98c2bf82e30cea) (w 0x2be37c82c30e26 0x293c18681cb13b1 0x1c4c05782eb00ba 0xb8c17686dd0586)))) (q (q (q (w 0x38c39580490df2 0xeca057c0e3035e 0xc3c41c808d0442 0x6841b340dd861a) (w 0x64e3e5879c81c7 0x236407182c50d91 0x1a2414189e3018a 0x1e7412d87850eae)) (q (w 0xb5c38e82df05c2 0x1cd402487030326 0x33c32340e3815e 0x1f8c38e4193819a) (w 0x1cd43ce82c30343 0x38c37380490e06 0x28c06e40e3815e 0xc52051c01f0972))) (q (q (w 0x19e0b789e300ce 0x26844ea8a5f1391 0x15dc16f806681bb 0x236442485930146) (w 0x1d5c34482831342 0x10d43ce825b0f0a 0x1c0c3ce80e30f62 0x19e05787350092)) (q (w 0x13e44e4823f01b9 0x15dc38e82c10d92 0x164c2ca85790aea 0x1e743c287570d12) (w 0x19c37380490e06 0x2bc39a80e30f62 0x1e7407187b1086a 0x296c4e44049815e)))))))) (q (q (q (q (q (q (q (w 0x2244a540679342 0x59c1878315020a 0x14f445480230e92 0x19d406182830512) (w 0x280c35087710e86 0xf3429f40af8092 0x38e50286a881bb 0x22520fdc33b07cd)) (q (w 0x297a175c7ef1456 0x179c31742ed93aa 0x259c1b083bf009a 0xf9c23381050116) (w 0x12446b8692809b 0xc4e057872b085e 0xd9e02487cb0d41 0xd9c16e82c30d21))) (q (q (w 0xd9e18980490d1e 0x2074082801d0099 0x5d405f804d885e 0xdf61b383130dba) (w 0x3fa0f9c94f03e5 0x1c441c8c56d12e2 0xb74042826d070a 0x2fc0ba87cb05aa)) (q (w 0x1dbc0f743958586 0xe541b3439b82b2 0x6cc00b439586fa 0x253438943b3837e) (w 0xe541be83670586 0xdf6276858e86cf 0x22da1cac7e901c5 0x15b415480d5017e)))) (q (q (q (w 0xe143c843bb84da 0x38c50287010776 0x29fc1ca82d505c6 0xc24024831306ce) (w 0x6dc43640e38b36 0x293c28585a4836f 0xe16112860c86cf 0xb7438982c3035d)) (q (w 0xe5611f82ec835f 0x12435081af0fc9 0x166c18483130dba 0x6fc31c40e381c6) (w 0x16ba0d7c1b90366 0xb3435843138586 0x49a1ddc3130e36 0x266a1f2c41707a2))) (q (q (w 0x4721fcc0250062 0x1eec393805702fe 0x79437a8114882f 0x112607382a510c2) (w 0x41c0f7876f0b91 0x1bbc0e9883301d6 0x11ee3dd80cf019a 0x102c3d488d30ed1)) (q (w 0x105c3d181cb03b6 0xa342a08561054e 0xb0c218879108f6 0x1124377441784da) (w 0x1eec16181b3037e 0x168425744498516 0x11ee3a584c7069e 0x131c1a785a11359))))) (q (q (q (q (w 0xf341da44838e96 0x12ce26d8818895f 0x21f225cc35b0f1e 0x17ec2f985f10662) (w 0x299c18844e38bee 0x68c10a8a150baa 0x1af42bf826b0356 0x11c419a88171176)) (q (w 0x1e2c39f82cd0e22 0x29940a687910586 0x5ac0c586c08623 0x25843d18979059a) (w 0x142e1e680b31162 0x192405084e301c1 0x67c0d98a470e8e 0x142c14640e1898e))) (q (q (w 0x3861a78a3f01c2 0x157c4cb86170f45 0x145407044e38a82 0xfbc0a685a5142a) (w 0x113c226834f079a 0x142e2ce84a881c3 0x35427180e10a66 0xf343a5834f07de)) (q (w 0x9b41478a650622 0x33419540e1898e 0x22e44a28843019e 0x101c2b680ef012a) (w 0x12cc3d6431184da 0xd6c3b4840b00ba 0x5ac0c5432b8946 0x10e419d83de8317)))) (q (q (q (w 0x169c28a818b1122 0x1ae41e685a5142a 0x1cdc33487630ebe 0x12e625184b889c7) (w 0x2cc4b0818b1021 0x1d3c1d986c5051a 0x169c28a844d089e 0x29940a685a5142a)) (q (w 0x11e425984b9079a 0xb34271840b00ba 0x38c1ad832b0abe 0x1d42226c4a304da) (w 0x3bc04a83111086 0xc4613684070ada 0x1c4225cc1b30ddd 0x13641b444e38586))) (q (q (w 0x1e9a2a2c40b00ba 0xd6c205805d0966 0x166c07183110eca 0x113c531454d8612) (w 0xa3c047853f11fe 0x142c0474585879a 0x181c0e6408f8a66 0x227450a825f0bf6)) (q (w 0xf34147853f0b0a 0x472285c471069e 0x3b408d458580ae 0x8bc3b786f50b1f) (w 0x17420581f503f2 0x29044db422f89b6 0x168e1ad84b28b3b 0x12cc08c80ef06b5)))))) (q (q (q (q (q (w 0x295a2d7c40b00ba 0x2022e4c40706ae 0xc2e26d876f0616 0x1dbc18581d703e1) (w 0x4fc05145e789b6 0x4fe01187488147 0x17a618f83250911 0xacc2fdc18f039d)) (q (w 0x5860b081708c03 0x1f0a0b8c56d1135 0xc3c227822505da 0x15cc41085a5061a) (w 0xbb647c8425086e 0xbb418682250c61 0x15cc2d280e308be 0x1c6421886fe844b))) (q (q (w 0xbb616a82dd05c6 0x1086241842108f5 0xc3c3e880a311b1 0x26343d640a3933e) (w 0x59c05f80fe884b 0x14d44b089ae889f 0xe9409f82828907 0x10c07a80808c0f)) (q (w 0x187613082828c2f 0x7ba318c2c30ff9 0x9b44bf463b80ae 0x141628185048c83) (w 0xaba32cc5670fe9 0x159422c42af8ace 0x6de2b081b688b3 0x247a200c4070801)))) (q (q (q (w 0x153c39e466982fa 0x16e02d877e8cdb 0x47a338c03f127d 0x159c2a8411f88fa) (w 0x19de2a788288aa3 0x91234ec56b1371 0x15b42d64245801e 0x8651180208b5b)) (q (w 0x2172376c4cf145d 0x1425f46f1800a 0x1cde2b58a52897f 0x1722192c32511e9) (w 0x288c1cd45c98816 0xa5e1d682968737 0x2222303c31f0c0d 0x9d4010473d8ace))) (q (q (w 0x1bb62b586ec8043 0x24b2378c56b0de1 0x1741b4473f8ad6 0x1d2616186ca86d3) (w 0x98c2bf8601149d 0x15742af86de8c03 0x101620283588e97 0x49a3a6c56b1431)) (q (w 0x1840998139084e 0x59c17585fd1296 0x49e17389e3017e 0xbae3c880ef0d51) (w 0x180428d860b0c89 0x21e42d2822909ce 0x14fa273c263149e 0x26343544235846a))))) (q (q (q (q (w 0xfc01e84ac8bfb 0x105e22484168c03 0xc2418880e10899 0x12e2224c0e30b36) (w 0xb5420b444d837e 0x166c18488050892 0x254c15b441781c6 0xd6c1468545019a)) (q (w 0x263418881c1147e 0x166c18484170ac2 0x128c212826d01c6 0x3340e286ee882f) (w 0x70451f828d05a2 0xb74224856109ae 0xc2420b88050e36 0xda20e2c42504da))) (q (q (w 0x16bc20584db07f2 0x131c1a7808e86d3 0xd6c3c883690ed2 0x128c2cd85730622) (w 0x131c261876286d3 0x17f41b481c487f3 0x71621280e30612 0x71e06781c70519)) (q (w 0x23e1a7808f0a15 0xd3c25785a10951 0x16844de82a486d3 0xd3c47f84af01aa) (w 0x27b42d1441785aa 0x12e6205805d0862 0x46a285c033064d 0x1bd4040805711c2)))) (q (q (q (w 0xbf617f82fd0ede 0x151626d876f0329 0xf0223fc47f09f9 0x18aa1e0c5eb0c5a) (w 0x183227ec4f909e2 0x111c46a45a3942a 0x1916136818c8b5f 0x213437ac9ed0f51)) (q (w 0x1d4616a826d038a 0xb8c3a8884d0e01 0xc4e4c683128ea3 0x71418989ed0e2d) (w 0x1d4413682dd05aa 0x1dfe16086ae8627 0xb8c3a88313010a 0x9b40e286f48627))) (q (q (w 0x1bd617182d50e02 0x130c26489ed0ec9 0x9fc246475184ea 0x22c406583250a7e) (w 0x1ea213fc3cd066a 0x10c44f68791011e 0x9d44c687690dca 0x200a047c2d50ea2)) (q (w 0x1c441a680ef0802 0x204413f808310fa 0x10a42c8843709da 0xcd42b988f90712) (w 0x1c2c38d86cd0992 0x23c38687070cba 0xb9c16e82d50bfa 0x1c02047c31305ca))))))) (q (q (q (q (q (q (w 0xb8c047827f931a 0xc4e4c687a2811f 0x27b42a6408f811e 0x100616a826d038a) (w 0x1dfa2a6c05d10a5 0xb8c2008085109a 0x1bd404785fd06ba 0x100613a84b8810b)) (q (w 0x12f436646f585aa 0x109416e86f50eff 0x23c2fe82e304fe 0x10042124085810a) (w 0x21435186fb0e2a 0xb8c16e82d5011e 0x263438d408581c6 0x16fc353408f85ba))) (q (q (w 0x1bd6042827f81c6 0xb0c3e1c5bf0e31 0x1d9c4f586e28f9b 0x1b8423883688fc3) (w 0xb5421889ed0db6 0xb543a886d504ea 0x6a416286b886d3 0xda406489e90512)) (q (w 0x1f3425c86e286d3 0x1d4613a82d505ba 0x6a4162c2c50d89 0x1d4406484b90512) (w 0x1f341b4827505aa 0x38c16e80850dea 0x1e2c20b879e86d3 0xa0c29d843113da)))) (q (q (q (w 0x105e13a82d50192 0x1b7c20b84b90ec5 0x1f3413a83690f42 0xb5416e80850dea) (w 0x1dfc38a436981c6 0xb7407187cd06d2 0x16fc37f4369810a 0xb8c0718369082f)) (q (w 0x1434b4085810a 0x2141124369801a 0x1aa434d86950c9a 0x172417e89ec8deb) (w 0x263434387a909a2 0x172613a8425038a 0x17243a8c98d0dc9 0x12e426d82fc8f9b))) (q (q (w 0x26343b486870816 0x9d43e680c913d2 0x148451f42fd884a 0x3ac07383070dde) (w 0x1ea43a689ed0e6e 0xc2413681c5131a 0x7163a884250b36 0xbf40e287d70979)) (q (w 0x71637a80e30626 0xbf645d8215148d 0x1b12189c27f0389 0x4c409644b9859a) (w 0xf0c24189af025e 0x18b43a780e10892 0x3860af86810bd6 0x33408383b303dd))))) (q (q (q (q (w 0x1e9c0ed8a770e9a 0xc4411e823f01c2 0x12e40c5830d061e 0x117c2cd830904da) (w 0x168c3d340e18b1a 0x57c53681a90a6e 0x1f84144828302d6 0x534064830d061e)) (q (w 0x53407086e30d02 0x21407181c50626 0x22c409888bc81c3 0x31c4b3412d866a) (w 0x60c1b28a390782 0xbf411f8a6706a6 0x57c0b583350992 0x38c2df80e0825f))) (q (q (w 0x16fc3d040e1838a 0x38607181c501c2 0x193434a869b0449 0x1c020c1c27f0d52) (w 0x384071898d082e 0x4dc0ca816c838b 0x102c26d805d045e 0x1a1c17e87690656)) (q (w 0x99429f416d847a 0x137c228833d079a 0x5b428d837908e6 0x1d4c22f85a7087e) (w 0xcec27b848882db 0x1692112c533135e 0x18cc321822502da 0x57c2f880730bda)))) (q (q (q (w 0xc3418786e5047e 0x534087818b0146 0x18320b6c98d0ea6 0xc3c0b5815f03ba) (w 0x5b40a6810f061a 0x22f40988824829b 0x29241aa832f0f22 0x1da4205805d0966)) (q (w 0x1324187898d0f52 0x10940a684c10986 0x714042818301c6 0x5b61618718829b) (w 0x17408d80d510ea 0xbf40ae87670816 0x28c371830d061e 0x7763be86810e9e))) (q (q (w 0xc34187812d025d 0xeca096c77d0d02 0x5740fc811d019a 0x102c186830f047a) (w 0x1b8a097c05d09a6 0x1d9c09782258fba 0x117c0ee87a7025a 0x5340e2818301c6)) (q (w 0xb34112412d810a 0x5340e2812d0d8a 0x4be2bf84e6825b 0x5340c1c5bf01c5) (w 0x129411a412d825a 0x17e443a8a4f0b4a 0xc3c11f815f14ce 0x536131857f061a)))))) (q (q (q (q (w 0x19e41618715025e 0x1bec4c687a30eea 0x4be096808501c2 0x21409780a30dbd) (w 0x1bec3ba87470cf2 0x1b7a042c12d01c2 0x26343d182cd0fba 0x38437d80850d82)) (q (w 0x136c2a64085825a 0x4b619485d481c3 0x1ea2097c27f0bf9 0x27b43c887690842) (w 0x1c6c13a84310802 0xb8c4c682d50e02 0x38c097842505ba 0x324303887a838b))) (q (q (w 0x7742e486e483bb 0xc34187823f14ce 0x1e040e2812f01c6 0x7e2112c98d0d0a) (w 0xc34372823d0382 0x1d4c3c081c50146 0x135c02e898d0d0a 0x1c040978425010a)) (q (w 0x25d2117c98d044a 0xa3415b8a3f019a 0x1b942b081c104de 0x894380822f0146) (w 0x714212812f010a 0x1a1c34287530f02 0xc2410682d1131a 0xcbc064887a8147)))) (q (q (w 0x89626b81bd1242 0x89611282c10dc9 0x15fc2d281430709 0xc3c04682250e36) (w 0x1e0434286c7061a 0x2140e280a3131a 0xcbc41240a3884a 0x1b8c1ad80c906e6)) (w 0x1e3c13a82c313da 0xb5417182ed0dfe 0x14380ba 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(5,1135035763589218428),(9,1135041808419487844),(10,128657491853475),(11,131952268165252),(16,1107988324952621200),(22,13221625997),(28,2147688455),(36,139653010686105),(37,1188963496839159812),(38,53328461635604),(41,9371972879435638054948),(42,1031438677367636101),(44,905319193217540233),(45,1085486270942593169),(47,8560190076241860485272),(51,17614238560734473457059873699915997190),(54,1071984270166769830),(57,14942214005766452543494),(64,95668115996806),(66,125352848924696),(67,1139543212245663925),(71,1135009369202106431),(74,7969961814379671527572),(75,127554490237073),(81,138546988458008),(82,1026930677746540588),(86,74356833937019841417511061),(87,9371954901322622836789),(105,125356405981281),(107,1582191373794443236556237485244420),(110,67076786675762),(112,1085478023263002777),(113,15033425985),(114,1744450650320982405170890815881220),(120,9076667379610173989008),(123,9002826357370356768855),(132,11073445941),(133,6494001601654664929431),(134,8412580045369557647398),(135,4161200135),(137,5111702075203633499932525832765564),(143,1139537714687279268),(147,21103076624462356867430930184193384454),(150,119988322805685195720671236),(151,83571407069208),(155,8191327264456200888467),(157,123616244075262640916799494),(158,549474892626935839),(159,119988433544700833395154950),(161,42041703719472308520593658033023230015),(166,21103583714413009065151672014774403078),(167,972864940955304072),(171,7969961814379738636420),(172,1107986125593821343),(176,119686534126683053747281926),(182,139104328523834),(184,968374537145335961),(193,139104395190337),(195,8523849836),(197,35738289020945),(198,968378385771675801),(201,9371761230047717007486),(202,127555161317512),(205,128654404575399),(208,9371783728250885775415),(215,99516876472364),(219,1062977070777671843),(227,9003042531802677977221),(228,70126110063690805182267524),(230,1324087980348203042),(231,1324114368627269666),(238,26642653190),(239,69822587350204539489927302),(240,1035927981531652258),(249,70124191539250138139795476),(253,55531511848980),(261,128655344099495),(264,1044925282630770750),(281,69825498456095),(283,9076622340864248823952),(290,779214005940240520),(291,8191322751510859112615),(293,869294245496012936),(306,14499438109751106387972),(307,887309743919513732),(309,67076786446355),(322,454892702778368020),(331,18445188629502782599727253331441336326),(332,1098977825887821971),(338,104465886920854),(342,74356059173768195860537478),(343,1148520721598955670),(348,1148520721598988442),(354,139104328572972),(373,9297983254902872915992),(376,1582186424452580546205703156662278),(379,869299743725060230),(382,463926291855712301),(389,8892235962721624113286),(392,76775091548741607175397529),(398,3286111874179291240596150509764612),(401,117656267792451),(402,250093812170447533423001124868),(403,887298196832829572),(406,1022406185653944452),(415,11953940561512800755716),(418,125358017413317),(419,114912388489348),(420,125357748953220),(421,125358017388676),(424,179227241021511),(427,14362935495),(428,15436677319),(429,15436792007),(435,4990047236500343923828955613192247),(436,89070643503128),(442,609135718301478805002182140038),(445,269902968788186869195566759980),(446,563017030812082268),(449,11879063617),(451,986377388634980484),(452,4563836947),(454,126456052408487),(456,64986773391290918261432340),(458,20771013044145257318815120054573842438),(461,74357830061199821733396616),(465,99517815881786),(466,1787965339506868230),(471,69825498636310),(472,8389492813),(473,131953543389330),(474,463922444504809545),(477,99514124288044),(479,1513254010118275088),(489,436899744678412305),(493,468429892154064917),(497,55531511816228),(498,1270060728543592475),(508,125357748199527),(509,999917878962077846),(514,1035951623917723847),(524,69825498669115),(532,1024091),(536,968378386040152217),(544,2150175607069896720337866078683142),(545,9076622340864584392851),(549,572024229395415071),(550,1135006622973837436),(551,4362280982),(553,12913288357382577635358),(556,1148548761561784510),(557,1008928926708973726),(558,1144037465621479582),(571,255045572327589054522597621764),(572,7969817698090406273160),(573,55313042184282602243350566),(575,9003096604688644874404),(587,9003074083391570256068),(589,1062977070777794724),(592,8255144004),(599,56631157776457),(603,9076870067985174937766),(607,7969853718641088053381),(613,9003096605238333579428),(614,1040457422434017446),(623,499958389490360388),(625,1139528365616316474),(637,247607956756579826726766428164),(638,123315045777652445849600045),(639,1098978926540390548),(640,982944340424173133790978392070),(642,1085497817693896828),(644,999917328065290387),(645,887299847174111366),(646,9335097462318087569571),(647,76473561133181838197891236),(648,163424407381511107640194809860),(651,572024230066503727),(652,125906229543060),(653,1648378493627318318),(654,1648386740300103726),(658,77078097838972648086167718),(659,1080995317913796782),(660,1040457420286083208),(674,8892235956673907327110),(680,9408969999860027023510),(704,9076838541684244783250),(706,972865490711117969),(711,7969961801734012739720),(718,574473698731881199075310239877),(726,9408812373322172391577),(727,4685909891718998056985),(737,16980123744),(741,8560226109437932273733),(743,9076766462650871070867),(744,14352044320389790793794),(745,14499438098204019703812),(746,14647012050793696116740),(747,9408740302525538148403),(748,14794766178158820032578),(749,14610172612439680614406),(750,15089733908562725355524),(751,15089787958356128956422),(753,1024068),(754,1044945626281066649),(755,8892235967669426438278),(756,59380608049219),(757,14351918195407746891782),(758,14462598659850004201478),(759,3187039),(760,14794640053176776130566),(761,14499618272979467206722),(762,106179065807071620372715647736749119029252),(765,1324114368627302439),(768,57181517660167),(770,3252519),(773,3350823),(774,23575861470594266571079686),(776,9002826357370357227653),(778,1148548761762881719),(779,968374536876777616),(781,3252549),(782,3556933651),(783,3252551),(784,250087464645771221077774696457),(785,69827377856604),(786,33551602663466231138893870),(787,14610298737421724516418),(788,16979574880),(789,15053020595190753755202),(792,139100770697260),(794,900808995714924616),(796,774708206148550700),(797,792724804889419921),(800,99517815881782),(802,968378385771700377),(803,1144003375592931454),(804,1026909785281298532),(805,1035916984536039526),(812,140200283398294),(815,69822587350213885338714246),(818,963859390498111574),(820,869278850789572753),(822,127008962437299),(824,3763460089245669244944),(827,1044962119425351856),(831,810737003167514676),(843,729666712316706840),(846,8523265057399088816262),(859,864780198695960640),(861,1107991623756079127),(873,819744202422255670),(876,609140252326830783960810979474),(886,8523427186984063516806),(887,1134996176338190460),(888,8560329682330737361029),(900,837758600931737658),(903,68726255525961),(912,1008895386771816544),(915,74355948493304302486552710),(924,1393944955634461170844327495498267018135904262),(925,1148522920622030982),(926,1148518522240049296),(927,70126220802705889611022470),(928,47833453600787),(930,7674638256168252833925),(932,1139513522276188212),(933,139104663404596),(934,127005875388566),(936,138550545735732),(938,73753035317191153793925252),(940,122602056810528),(942,105015240040582),(951,132503030710406),(953,64986884071755370049175686),(955,106114751643782),(957,7099155350883293563325179190558745),(959,102266661806138),(961,106179065888221067641339624942728562917380),(963,81915763957782),(985,131956832239721),(986,53332421566496),(987,423386197889835030),(988,436896996973273119),(989,12752183431),(990,1085494516071661704),(991,900819442350571592),(992,68725987065936),(993,139103321931834),(994,8389492795),(995,11878801470),(996,2150158270771006118228631549427716),(997,6510092350),(999,1148522920622325932),(1000,3691421716),(1001,3959857188),(1002,434226),(1003,483381),(1004,109963645616181),(1005,1148527868960636981),(1006,450613),(1007,17114603644),(1009,53330676506679),(1010,4362584089),(1011,1099004215307944084),(1013,3959857172),(1014,1085495064686436497),(1015,3557179417),(1016,1085493417231163558),(1017,1085495065156305060),(1019,55528894382125),(1020,11073396786),(1021,68725987065881),(1023,8389279769),(1024,8389320724),(1025,855784545118765200),(1026,1024122),(1028,1108016365720871078),(1029,128106527227976),(1030,6510329921),(1032,2150158270771006118235229424582662),(1033,122610177499282),(1034,1031434827734499481),(1035,56631627382820),(1037,1026920231916568620),(1038,6510116884),(1039,11878793260),(1041,7969808675497787416712),(1042,5839028244),(1043,70126110225834137407783044),(1046,6510272565),(1047,53332421566534),(1048,1148550411634393254),(1049,104465886896278),(1050,9408974490263904247980),(1051,106115154436246),(1053,6752080344761731047497),(1054,9003056068993060487301),(1055,574469467638996418572978274436),(1056,824255499839234184),(1057,135252212474006),(1058,8412580045369423429668),(1059,8389402644),(1060,8389361723),(1061,68727664844845),(1062,69827377799213),(1064,1148518522240098454),(1066,1139543212245663908),(1067,1044961019913592968),(1068,132506520494216),(1069,1085495065290522760),(1071,1107991623756079254),(1072,102816619552918),(1074,572024229395619902),(1075,32439150084116),(1076,1148524020133937302),(1077,9297974263098257735804),(1079,968378385771675798),(1080,8389361715),(1083,69825297104947),(1084,571991241496346666),(1085,4563836948),(1086,468414498119122961),(1087,6308945942),(1089,16980123774),(1090,59380540940324),(1091,77078097884011944036024503),(1093,5645379307872216162366),(1094,8389435465),(1095,1004400035360940166),(1096,2576128491667288936085706539925510),(1097,2555776747748960717202868393869318),(1098,3557064729),(1099,563009334029361188),(1100,3691397127),(1102,463926291855884326),(1103,83015275585556),(1104,73753035317191153861034117),(1105,135252682399907),(1106,10805059632),(1107,8892371075657844719750),(1109,13221199892),(1113,55531847360532),(1114,55531847360565),(1115,436884899660742676),(1116,7969961829224420925593),(1117,59380540940361),(1118,6174728260),(1120,118209782268051),(1121,139653614968958),(1122,16979574848),(1123,6174728212),(1124,139653614739582),(1125,6510092336),(1126,3959857177),(1127,55529297059885),(1128,53332488618009),(1129,463926292795432998),(1132,3691421732),(1133,8255143956),(1134,68725986967572),(1135,29139205824520),(1137,57430728755275262650908809),(1138,35738087776288),(1139,68726255214637),(1140,1044945626281066641),(1141,8389607521),(1142,8389402683),(1143,753717),(1145,132504641388689),(1147,837765198806908986),(1148,8523849820),(1149,9003096601389707141321),(1150,1080989263283986477),(1151,5839044630),(1152,8389361732),(1153,13221470300),(1154,7084364964907732607040),(1155,9003074083389556687011),(1156,56630687899670),(1157,7969961814378463568008),(1158,869290396399902854),(1159,98967120683154),(1160,1107989974220161199),(1161,1144016568390230108),(1162,1035930730780131430),(1163,963869837133758550),(1164,128108473974828),(1165,69825498456123),(1168,8892375604548789969060),(1169,864793391425880128),(1170,8191327264457341984921),(1172,37782658456577109414674438),(1173,855784546460819582),(1175,1024053),(1176,8449410519962276364451),(1177,68727664902241),(1178,9408965512754617630815),(1179,95118897062021),(1180,1112518865702125732),(1181,8389361684),(1182,495453140528439334),(1184,73753035317191153861173381),(1185,572010484828979259),(1187,6510231577),(1188,262470492148165809933201719312),(1189,119688341966159519812812806),(1190,69823350923289),(1192,6510305300),(1197,8523825231),(1198,16979329103),(1199,548884),(1200,5503557652),(1201,6510207008),(1202,619044377583409274917980520580),(1204,17114832992),(1206,283744370790965268),(1207,53330676416537),(1208,1107989974220161047),(1209,1139541009933041716),(1211,9408938480160462266546),(1213,12214222855),(1214,753731),(1216,126455917625441),(1218,3837386685926659637270),(1219,486447590608248900),(1220,1024059),(1222,1040509),(1223,549500184615862322),(1224,486445941139406916),(1225,13540261456164526620678),(1230,7969930299079226622021),(1232,53330676473887),(1233,1107991623756079270),(1234,53327991848980),(1235,572010485164728400),(1236,4058752127208774099017),(1237,3691421721),(1238,4058752127208035762198),(1239,2576170576490284032236265043787782),(1240,9999974487),(1241,10256632915856673923093),(1245,68725987008532),(1247,14610384314610737578050),(1248,486445941139087396),(1249,12961311729172318836749695477174288388),(1250,554002134774620228),(1252,17614238560734473457059873699916021766),(1253,68725986730009),(1254,8389402715),(1255,9335115478367811158212),(1256,140200014921903),(1258,8389484589),(1259,29140413898787),(1261,8560226109437932765329),(1262,53332622319625),(1263,55531176271925),(1264,982954919004746136508650536964),(1265,434195),(1267,1044945626281050265),(1268,55530236583956),(1270,127006345191602),(1271,7969817686545936883848),(1272,486445941139210260),(1274,8389484645),(1275,1148518522240098457),(1276,10883930309550351187974),(1277,434212),(1278,69827176415279),(1279,20936923117559486195339417478492135430),(1280,55528894341140),(1281,794677),(1282,8523849825),(1283,127006345191574),(1284,972865490711134341),(1286,1144013822228578430),(1288,1044961019443609733),(1289,125907571703941),(1290,572024229798092847),(1293,1044931882184147077),(1294,127554959843461),(1295,127555161342085),(1296,486445941139251220),(1297,135252212596871),(1300,436899746289295377),(1302,135252481073327),(1304,1044945627421900945),(1305,127008962560183),(1306,486445391383437348),(1307,3837377684774920298501),(1309,436896996301938708),(1310,1098977826827305093),(1311,1098977826827346053),(1313,9113736533433572950148),(1315,56631627423780),(1317,14160723988),(1318,8560226109437932511365),(1319,69822948237350),(1324,35738087776304),(1326,15905841277),(1328,8449617691592382103648),(1331,14610172622886114959366),(1332,1080952981279621257),(1338,125356808290357),(1341,905322492289228852),(1343,1135006070667485236),(1344,138550545735777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480439,get4 s2480439 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480439 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57c11f81dd0bb5 0x1a04187830d02d6 0x1b8c16281c58efa 0x136420581430586) (w 0x38c04280a30b7e 0x7041084143825e 0x17426c81c50dc6 0x1f5c37141c585ba)) (q (w 0x1c640e286c5059a 0x21407185bf0286 0x28a0a1c0a3025e 0x73425541838306) (w 0x18242638a150a2a 0x97c08f80030f4e 0xcbc19b85370a76 0x10e4213819f0c4e))) (q (q (w 0x27ec0ee887b0506 0x32447789e30fba 0xe3be86810e9e 0x47e2868a6903f1) (w 0xf3444880b312c1 0xc44136878f051a 0x1e9c0a685150dfe 0x8fc14c811f099e)) (q (w 0x169c2d2818b047a 0x1c6416e857f061a 0x70416682c30d8a 0x1df43b380030dc6) (w 0x50c0c1874f0d02 0x4bc071859b0612 0xe04280a30aba 0x1b5a051c1d10339)))) (q (q (q (w 0x90c306860f03ba 0x41417382e50112 0x2fc18783150072 0x49c371411f82ce) (w 0x59c01c830f0efa 0x1882093c0bf12be 0x49a0a1c08905fa 0xac4071811f0b7e)) (q (w 0x25343e1411f8586 0x21e208fc11f01c6 0x4d2093c26903fa 0x4d621c896107ca) (w 0x11ec00e8143067d 0x1ea43c881cb104a 0x18344f6886f054a 0x17c430d85ff026a))) (q (q (w 0xb9404487011296 0x35416a82e305ce 0xc5401c81050f02 0x2fc4c6844f061e) (w 0x123209ac11f02ce 0x15cc3c04143864a 0x9bc09a414d92b6 0x4fc44a41358562)) (q (w 0xc5404488de827f 0x8c09f89c302c2 0x22543f7887b04be 0x1a1437287530186) (w 0x4d44c6811f029a 0x23c3f282e705ca 0x2402047c7e5023e 0x1ffa08fc4370676))))) (q (q (q (q (w 0x165209ac8050a6a 0x13a40cd413f89f2 0x4fe21b813e82c3 0x258a0c1c41b1025) (w 0x21ba0c5c77102ea 0x5044b6419b81e6 0x1e4427186da8283 0x746161879a838b)) (q (w 0x103c1ac889f07fd 0x126424d85550682 0x70426b85050996 0x7761bf80f90ac2) (w 0x774108c2c30f45 0x7840f941dd8aca 0x8f4291851f0902 0x2c18a845912ee))) (q (q (w 0x135c23f813505aa 0x9bc2b081c10586 0x7440ba81dd0422 0xd8c510400b826a) (w 0x13bc2298465077e 0x204430686330c5a 0x254404485f10bd6 0x5d40478315020a)) (q (w 0x77421581fa83bb 0xb7c09a81d10016 0x16cc372400b85c2 0x2e09a800b03bb) (w 0x2a0f9c7490e01 0x2e09a81f312be 0x2c0f9c5b30e35 0xe2005c1350fbe)))) (q (q (q (w 0x2a0fdc67502ea 0x1f7c0fd818b017e 0x1b8a005c135038a 0x2c0b6c7ad02da) (w 0x9d41c8400b826a 0x4d40e8817505aa 0x62e05f813503ba 0x7ca0e8c43f1019)) (q (w 0x5b409a81c50316 0x2e09a87df0016 0x5b609a87df0f35 0x183426b82fd0f45) (w 0x179c18a81f90ed2 0x1dbc2268083009e 0x3cc30b87a90dde 0x27b445189d101ea))) (q (q (w 0x1e04343868510de 0xb543d6826d0aca 0x5d409a87010f22 0xb6416d82d702da) (w 0x20e09a86e50016 0xa3207ac5b30dfd 0x3cc4b281bf0f0e 0x159443788a301aa)) (q (w 0x23c495855f0b2e 0xb5416b80f504da 0xf3c1f040f382ce 0x5b62d986e281eb) (w 0x2e041800b01e6 0x20c00585b30f1d 0x1c0406d844e8017 0xb544b84083826a)))))) (q (q (q (q (q (w 0x20c2b3844f04da 0x20e00581350dca 0x20c1e6894712d1 0xb5c380400b8016) (w 0x36e06a886e8107 0x2a079c5131269 0x4d4380818b9356 0x77609a87de838b)) (q (w 0x88c0a089ff11bd 0x7ce141831504ba 0x23c0ee879b02ea 0x1e04342800b0186) (w 0x7160e2828f026a 0x16d400589ab0df1 0x23c0f941dd838a 0x19d400581f38186))) (q (q (w 0xa3c0e285b50ee2 0x258c0f941c583ba 0x7140c5800b0072 0x36c45b400b82ce) (w 0x2c047879305aa 0xb0c38e40db84da 0x4d43d8870305ae 0x1ec20c5c00b011e)) (q (w 0x23c09a81c58c52 0x36c0c541dd8016 0x7ca06dc0bf03ba 0x1a24141825b02ce) (w 0x30c047800b0f0a 0x2c04780db0dce 0x36c05f88c681b7 0x36c217862881b7)))) (q (q (q (w 0x2c04781350f62 0x23e0d488948017 0xc3a06dc301054d 0x10141fe400b8016) (w 0x2e0b3800a8317 0x151c2a0818b0805 0x1b6c2af879082cf 0x1d2c00986e48317)) (q (w 0x1e7c2b086e08027 0x1ea42af86e083bb 0x13c0dd803483e7 0x59e22a8166809f) (w 0x10ac20f83dd0285 0x7ee0d689e08287 0x20c2108c1b503e1 0x9e42e7422583b6))) (q (q (w 0x81e10382b8845f 0x8d616f823f0619 0x90e1d689930a39 0x9a61a784c70959) (w 0x9fe0bf890d0091 0xade0e084d703f1 0xc3410f820f0c19 0x15e42c882b3027a)) (q (w 0x87e248855a841f 0x1652162c8170e29 0x1ac438a82d989ea 0x28f216dc5930af2) (w 0x76429242e584da 0xbb627a889685cf 0x66a014c0290b39 0x18cc3bd419b84da))))) (q (q (q (q (w 0x20442f888930642 0x14d42ba814b0122 0x1fec23389630726 0x23b421485950b26) (w 0x23e44b782230072 0x221a111c175086a 0x91217ec56709a2 0x37c338424583a6)) (q (w 0x1cc2188c3ed07d6 0x2fc51d431389ae 0xa9c479873a8643 0x9b43f343258ace) (w 0x36a195c5610653 0x10ec49d40db8ace 0xd062ba837c866f 0x21e409081230be9))) (q (q (w 0xffa090c57f056a 0x27b21a9c3d901d2 0x26fa1b1c4d10cee 0x1ce21b2c9d5027e) (w 0x13d42c985750852 0x134c0fa437d8b2a 0x2d430e437f80ba 0x2344fc85fa870b)) (q (w 0xa44159813d0442 0xb5c1318a59061e 0x4f63bc867d0af2 0xace3d385b30f51) (w 0x9dc0e9863b0e79 0x28fc0d9864a8723 0xb0442487168727 0xb6436143c1885a)))) (q (q (q (w 0x95415b879f0782 0x117c2c6842d0b9a 0x1a94136873d00ae 0xace159872f0016) (w 0x1eaa111c2230f95 0x246c38b42b38566 0xb6639782b30586 0x1a9416c82230f51)) (q (w 0x117c159859b0092 0x2c00142b38e5e 0xf063d5872f05b3 0x15c14c82450c95) (w 0x1cf451f81b900ee 0x2c35283c104da 0xa321e1c2d10e5e 0x1e3446380b30726))) (q (q (w 0xc0432c864501ce 0xf04136843b0786 0x1cbc3d4800b0d4a 0xf0415987970b6a) (w 0xd6c02d87a68727 0xf0c44687648787 0x1a941e0826d0e7a 0xe4c0f981dd0016)) (q (w 0xf7a1e1c72f04fa 0x102c3b283350876 0x1e5c3c683cd0786 0x77400586a50566) (w 0x1cbc13e839303e6 0x7cc077816683e7 0xf0400586a50726 0x59e39782b30f2e))))))) (q (q (q (q (q (q (w 0x1c5a0f9c2c90f51 0x13d436142b38576 0xf060dc879f0727 0xacc4c481f302cd) (w 0x10bc468416782ce 0x1e5c2e287a683e7 0x114c17785168567 0x18642f785eb0ba2)) (q (w 0x36400e838f067e 0x118c0f983610116 0x3fc40e895111b6 0x7621780bf020a) (w 0x15e447585c50f2d 0xaec38b82c90f52 0x16fc3d4408b8f4e 0x59c37e8717027a))) (q (q (w 0x3663d3808b0e5e 0xb5c06c87cb0f2d 0x1cbc0b386fd0e2e 0x10b42ca408b8116) (w 0xb041c981dc81b3 0x22c137827d051a 0x4f40e083c0827b 0x10ec49d85950166)) (q (w 0x1e0a045c08b122a 0xc540a380890036 0x5d407f8105061e 0x226141825f0512) (w 0x22207fc08b1301 0x74c1084089817a 0x51e0288a10827b 0x189a0b3c4091215)))) (q (q (q (w 0x4b41b241dd83f6 0x21ec0118288825b 0x6f428740238196 0x59c41b890c83e7) (w 0xaca0fdc05d01de 0x1a94005872f01fe 0x3fc2da87968423 0x84407c80030f56)) (q (w 0x299c28083a48007 0x24bc37040ff93c6 0xc3d482118116 0x69421e87c88007) (w 0x236406280b706fa 0xace4fa84290fa2 0xa0c06580bb0259 0x32e4f1812c8177))) (q (q (w 0x1ea415f87d70e2d 0xc39786e10422 0x1eec32d40038116 0x1416c86b68117) (w 0xbd4345800f001a 0x1f447b82af0116 0x10c022807b00ea 0x1904511408b8cb6)) (q (w 0x22a096c65b000a 0x4b609686570fae 0xccc0c784e10f91 0x205c4698a35018a) (w 0x67c33d866b050e 0x7dc0f784d709b6 0x199c337803704a6 0x15b433986830082))))) (q (q (q (q (w 0x48c43c856b0006 0x15fc12e82b5024a 0xb5409685670d16 0x196c0218045054a) (w 0x213433d40378116 0xb2434386830fe2 0xdc32b824b0ca6 0x4b42b3868b0082)) (q (w 0x1eea01bc65b008a 0x159c03d8037060e 0x1f404582b1025a 0xb0c34340378cb6) (w 0x1c2447686868117 0x1400682bb0592 0x343908123801e 0x198a092c00f000a))) (q (q (w 0x48e39081750246 0x4b6002800d001e 0x30405a89d70639 0x195c0b181730202) (w 0xa4c14a8227025a 0x343908369006e 0x1f4205ac00f000a 0x4b432b80b501fa)) (q (w 0x2d60078369006e 0xda405a80fb0fa1 0x48a05ac037001e 0x3c1b48005001a) (w 0x1a1a05ac0b50cae 0xb5c47b82c30446 0x1f403d8075061e 0x2d41b48721006e)))) (q (q (q (w 0x3c00680050d6e 0x159420140b5824a 0x2d43f786568183 0x22a05ac00f06d2) (w 0x96c32b853711d6 0xdc05a826311ee 0x3c002800d0e42 0x1f603a807d00f6)) (q (w 0xf2c1e680c10ce5 0x452045c0470086 0x10fc04583e10166 0x1adc0248185101a) (w 0x1ec03a80410086 0x14390842f00fa 0x1d6092800f001a 0x1d403dc7dd0cad))) (q (q (w 0xf144ce4075806e 0x102c21d86831202 0x2c32780470082 0x7bc145811480fb) (w 0x2964187823d02ba 0x34161870905ae 0x10400780050086 0x19ea020c037008a)) (q (w 0x2cc45e83350a32 0x2624400843b0746 0x1a1c03e866b000a 0x1d4005864f0082) (w 0x1c244c486868083 0x11633182bb0592 0x3c002800d0082 0x1400680448083)))))) (q (q (q (q (q (w 0xb643454005801e 0x193c20383fb08aa 0x10433980050016 0x1ec03a80470086) (w 0x128c2b74005806e 0x3e3de8002801b 0x137201bc4a306b1 0x128c1ad40418946)) (q (w 0x11623e80028087 0x1eca023c51f0005 0x12ec00140758946 0x1b6036800280f7) (w 0x149a03ec4a303c1 0x128c1c6408b8946 0x3062b58002816b 0xa07dc4d30005))) (q (q (w 0x134400140fd899e 0x48e2b480028203 0xa092c5630005 0x76c001412d896a) (w 0x5ce242800282c7 0xa0c7c3550005 0x76400141d583aa 0x76e266800283b3)) (q (w 0xa0f0c65f0005 0x160400142118996 0x92e36c8002844f 0xa149c4b70005) (w 0x1cfc00142958dda 0xbbe3788002856b 0xa0efc1df0005 0x229c0014307940e)))) (q (q (q (w 0xcfe3368002863b 0xa1aac8090005 0x14a400143598d3a 0xd96519800286b7) (w 0xa1b4c9ed0005 0xd9c001437d8e9a 0x896112800286cf 0xa014c4a30051)) (q (w 0xd8c00142fd85fa 0xdfe1bf800286c7 0x276a001c2e70005 0x2592173c4db0792) (w 0x1436986410ace 0xe3e05e89a4871b 0x2822072c03b01c9 0x16521c9c15701de))) (q (q (w 0x143bb43a38876 0x2060028080874b 0x1c9a1e0c005111d 0x1439d43c3800a) (w 0xf76002875c8797 0x20fa17bc00505ed 0x141c343e5800a 0xcb6002832c870f)) (q (w 0x1dba193c005064d 0x140f043ed800a 0x99e002826683c3 0xab21fdc0050ee5) (w 0x1414a42ad800a 0xad600282b4852b 0xc720efc00503bd 0x14486431d800a))))) (q (q (q (q (w 0xd66002835887ff 0x179a1bac00506e9 0x141854401800a 0x101600285448617) (w 0xc92207c0050a15 0x1413f4325800a 0x1600281fa84ff 0x28e13d82050145)) (q (w 0x18a20fdc0eb0101 0xa92071c79b01c6 0xc641d2820581d6 0x38c2e1872a84f7) (w 0x15c17b40e38f36 0x236437c431986c6 0x107e1ff811a882f 0x482210c0570235))) (q (q (w 0x12040434121824e 0x71e13681c6824f 0x1c82212c18f06a5 0xcb221bc27104e6) (w 0x8ac28e432d8902 0x23cc17b83628457 0x32a1b1c16304a6 0x1dc43a186750046)) (q (w 0x130c44b40cb81c6 0x1afa21ec4f50352 0x1741ab40cb8196 0xad2224c225063a) (w 0x38a15ac0fb00ba 0x452226c79d131a 0x19a41ff82f711c6 0x38a227c26d106e)))) (q (q (q (w 0xaec3894451900a 0x1b7407184510af2 0x10ec07144518196 0x11ee26b879888b3) (w 0x116622c859501c5 0x22820bec17d0b09 0x14ac3cc447d89b2 0x14423d849903f2)) (q (w 0x7041468557086e 0x11ee06586dd0ac2 0x1e5422cc4f508b1 0x11ee35f80e308f6) (w 0x116607184590d7d 0x544bb88010f11 0x113426a88fb08fe 0x158407184370166))) (q (q (w 0x11643ca848114c2 0x11ec06780cd0e42 0x1d5200ac0cb0dba 0x29842b0801509ae) (w 0x1c8422c87950902 0x1b7423d80cf019a 0xa3200ac7990196 0x38a065c2710366)) (q (w 0x268a138c7131312 0x2c39544378182 0x5600a86a108a2 0x86a221c2790885) (w 0x136c4f3420b8416 0x11460738658889b 0x6c40dd8721082e 0x1241388015033e)))))))) (q (q (q (q (q (q (q (w 0x105e184800b0d42 0x1dc43a186750565 0x234c3c440e381c6 0x36c0c683690396) (w 0x38c37c82750602 0x9c420b844d0ec2 0x1a840248015049e 0x38e3ca83090016)) (q (w 0x38c0de84d70fe5 0xb410d42b3802a 0x14402b87210406 0x93c1388859002a) (w 0x2484283800b0d42 0x5407181bd09ae 0x11c1a385308407 0x135c0de8921049e))) (q (q (w 0x1e401643478a0e 0x114405a807d0436 0x80c0038011068e 0x1a84024824f04e2) (w 0x6f449083090016 0x54071850709ae 0x1a84127844d0566 0x5407181bd0016)) (q (w 0xb416086dc805b 0xb63cc8271002a 0x5401682bd0e55 0xc64007401584e2) (w 0x75c0858836805b 0x7741bd40b587fe 0x12409786aa81c7 0x2bc3ab80888217)))) (q (q (q (w 0x42c0ba803912c6 0x5042254039802a 0x27744fe82f08113 0x224072844710ca) (w 0x1f4429b825f0036 0x5a414181050512 0xe141c788cd017a 0x1c7c33087250037)) (q (w 0x5401c86930e6a 0xba41b340398092 0x118c04884408113 0xeb425440af88ce) (w 0x233438640e58752 0x17143924105857e 0x42e2dc878505b2 0x17920a0c2530bc9))) (q (q (w 0x135c0a087250706 0xe9c0b4846482eb 0x5d434d80150756 0x5d63c285b9002a) (w 0x1a6c082800b0e49 0x42c0a08048820b 0x5d42cd814d020a 0x12c426381cb0eb6)) (q (w 0x135c1d683a901ca 0x130c07240498efa 0x2152024c0490eea 0x1dd429d846f0ff2) (w 0x1df2024c04908e2 0x1243be40e58216 0x1243e087808093 0x39400a83ab074e))))) (q (q (q (q (w 0xeac1d387c08093 0x1184098828281cb 0x4164b183ab074e 0x89430a83f5055d) (w 0x1c34379876d02c6 0x14f412e825b07d6 0x12402383ab0752 0x1263be8785020a)) (q (w 0x256c2bf82bf0e19 0x1242cd8039029a 0x25740a6404988be 0x16e43c241058092) (w 0x12400a877d020a 0x48c0c7807a8093 0x16cc2df803880f7 0x4162de80148073))) (q (q (w 0x52085c5bf0029 0x11a400a41318b8a 0x6f62dc801482eb 0x520eec4550029) (w 0x115c00a420388d6 0x8961e280148437 0x52138c3c70029 0x101c00a42af8816)) (q (w 0x6060c080148567 0x520bdc17b0029 0x11b400a417f82fe 0xbc622f845a802b) (w 0x61218cc45f08b9 0x117c206418588be 0xd9e22f85c6868f 0x9fa01cc5c10071)))) (q (q (q (w 0x1024212427f80f2 0x50626d8140870b 0x7201ec03d0a21 0x16cc3be401d82d2) (w 0x75403d43a78f0a 0x774492407b82e6 0x1c3416e85a882e7 0xeb416482c30e4a)) (q (w 0xe9c02486d70756 0x1df20a6c14d0093 0x5360a68785037a 0x53402480e50f01) (w 0x3960e082988093 0xaec3d6842d05b5 0x5362dd82c70592 0xca405988470f59))) (q (q (w 0x16ec0a682c90ac2 0x262415d86e8829b 0xb76164870083bb 0x206a0a6c14d03ba) (w 0x2c35941dd8382 0x9c41b743a78d1a 0x2094217832f055e 0x170437143a9918e)) (q (w 0xd560b183548757 0xd940b188c106ad 0x35e02480d6875b 0x176a1e2c04908ed) (w 0x1242f543c78092 0x1ce024807287eb 0x177a203c0490bd9 0x124315440b8092)))))) (q (q (q (q (q (w 0x105e02485f2881b 0xdea212c0490bb1 0x124408437b8092 0x112e024894a8883) (w 0x24a222ac0491391 0x12409d44578092 0x116602489ae8277 0xe52033c04900cd)) (q (w 0x1243e443958092 0x117602484fc88b7 0x83a0a1c0490285 0x1244a4420f8092) (w 0x76024801c88bf 0x48207fc04901fd 0x12405d41218092 0x38e02480e28177))) (q (q (w 0x273a00dc0490035 0x106c18c40499156 0x11ae31f851a88d3 0x14c21aac0c106a9) (w 0x234107446d8b56 0x98c16b8a59061e 0x205441e8754811b 0x1140e0856101fa)) (q (w 0x11de13689f6841f 0xd6a23dc4c71351 0xf9a1adc29501ce 0x2ec07144838192) (w 0x21c42ba83990502 0x10a42c989010b2a 0x1ec421d80bb93c6 0x38e3ab86890072)))) (q (q (q (w 0x1b9a242c3ed0f5d 0x102407480e31046 0x3640bd40e980ba 0x6dc07684eb0236) (w 0x3a415b864707da 0x3a620484d500ba 0x2ea072c56101c9 0x1ec421687570d12)) (q (w 0x334073844e836f 0xbdc128863a8923 0x33c323883303a6 0x9462488a0d089e) (w 0x33c08388410c8d 0x239c38e444f941a 0x1b242b082bb0f4a 0xe9422782c709fe))) (q (q (w 0x1244506825101d6 0x75423e864684a3 0x94c39a444f808a 0x58c38187af14b2) (w 0x9bc38e8147047a 0x83c22787550c22 0x158407e804501ca 0xa432340fd8382)) (q (w 0x70428181270936 0xa40e386468053 0x3942b087af024e 0x1f2014c8c301fa) (w 0x51c0e381f50492 0x7042b0800900a2 0x3a445e87928013 0x12743aa832f0876))))) (q (q (q (q (w 0x158400486470902 0x230c07e80e50382 0xa63d780290f62 0x271203ec2c11225) (w 0x1f4364884b09ea 0x1e9426483350876 0x68c22d407d8052 0xf4406383db01d3)) (q (w 0x3f61ef83e7079e 0x49e12882c90f61 0x177421384390819 0x11d400f80b907be) (w 0x71e24789870a72 0x132419a84891442 0x3f4217810a8493 0x92427b84ef0f5e))) (q (q (w 0x1f43d882cd0d92 0x1a2403ec3350992 0x94601487a50eae 0x71621d842f0389) (w 0x3a627b84ef01d1 0x109e36480e10f5d 0xf441ed80c701d2 0x7141ef83e7079e)) (q (w 0xa43d287570d12 0x12240e389f0838b 0xa43d287570d12 0x716128876b038a) (w 0x9b40b181590639 0x7660ec885a838f 0x28341f680cd029d 0x130402e837f03ee)))) (q (q (q (w 0xa43d287af0986 0x47413f8080879f 0xf3c0ea8193029e 0x1e9426187af03b2) (w 0xf3e02e84c10052 0x1e4c1e6842f07bd 0x7141e782af0812 0x1cd20e2c2510ed6)) (q (w 0x68616482c30342 0x1e942ca84f5084d 0x8da1e7c42f0052 0x39c08a83db84fe) (w 0x1c0c13684ff141a 0xf3c3d8855f0342 0x1e4c21788c70166 0x1dac02e82af0812))) (q (q (w 0x23241bb43cf84a2 0x1cd40b78467076e 0x714197805d0592 0x9443b583cf085e) (w 0x59c07783da87cf 0x6241e8845a87b7 0x2cc0c980f507c2 0x1b2207ac7570d12)) (q (w 0x9fc27a8185058e 0x3d40a7811d0b2a 0x10bc1f387b10682 0x71419e833b00ba) (w 0x1dac1e780290f4a 0x8941bb40f584a2 0x3d43d7819389b6 0x1740e2832f079e))))))) (q (q (q (q (q (q (w 0x1cd207ac2510ed6 0x113411e8253062a 0x4dc08d8a0d02ba 0x136c41383f307ee) (w 0x15042a78a3f0052 0x4de3d780f500ba 0x85c11683a904ad 0x74c05981ef033a)) (q (w 0x136c5068647051a 0x34413812708f2 0x28fc2a580290086 0x17407a854f0a82) (w 0x121209bc1370f26 0xdfc0fb828b029e 0x4dc07d8827025a 0x15042a78a3f0052))) (q (q (w 0x362096c05d01ea 0x6843d8813789ea 0x4b415780290f4a 0x1c0c3d780e10d92) (w 0xdc20d0c0f50182 0x119c19783b71192 0x1cd4217816f07be 0x684021800d024e)) (q (w 0xabc2048793079a 0x3607a805d025a 0x52411484df0485 0x23fc46984a910fa) (w 0xd3c2388335095e 0x3403e876a81eb 0x1d5c34480290f4a 0xa646287b0801b)))) (q (q (q (w 0x4c203ec2c90e69 0x49e38e87af11da 0x15b417b891107f5 0xaec0938734825b) (w 0x2c39a807d0f62 0x1daa006c00d0d56 0x58c21b407d80ba 0xd4430f846a824f)) (q (w 0x16a429a857b07d6 0x18920d0c44710ca 0x6844ee836b072e 0x144c1a6806d0982) (w 0x129c14b84610396 0xa44114853507d6 0x15ec3db80df10ee 0x43c1f483230b52))) (q (q (w 0x68622388650afa 0xdac0258001039d 0x11642f08609072e 0x6841fa80730622) (w 0x1b414b84c108c2 0x72c114834d094e 0x15ec289829107d6 0x21dc06f85350afa)) (q (w 0xc8c3db88650b52 0x16bc22383e9021e 0xb0c16487048003 0x12c15f86ce8097) (w 0x1b402586cc80db 0x417482e3105a 0x37e0e1847c80db 0x1182087c06d14fd))))) (q (q (q (q (w 0xaec38d41a186be 0x417482e30e66 0x60878a0500da 0x72c527406d905a) (w 0x7163ee86fe821f 0x73e16c8a030c51 0x85e0e7892f0f59 0x20205dc42d0175)) (q (w 0x116a112c17f02f6 0x8e430b41a7834e 0xcfc1b4835700ae 0xd941ad8355052a) (w 0xe4c45a82b28473 0xcfc0ef86e30f42 0x58c0b880ef04da 0x9b44ef86e283bf))) (q (q (w 0xd5c1b287a10f1e 0x372128c76703be 0x144c12e829308de 0x15fc1d985a50dc6) (w 0x15c07387af03de 0x78415582d505f6 0x77c3c7825106d2 0x58c09383590e32)) (q (w 0xb415a87670182 0x9dc534402d86b2 0x23b437740dd84f2 0x1c2406e80390262) (w 0x9dc028867f04ea 0x5a06ec26d04f2 0x77e129827704f2 0x14157882d0f15)))) (q (q (q (w 0x207c14287a083c3 0x1b8c12982590612 0xc424e826d04a6 0x7a42a4855703be) (w 0x454059854f055a 0xe940bc80dd01d6 0x7a6018826683bf 0x9463c8882d0dc9)) (q (w 0x1412bc0b3108e 0x16ec08285b70082 0xabc0204285805a 0x6a436242938262) (w 0xb2c371828703c2 0x786016804106ce 0x1e8c37288b50ed1 0x211c0f084db0b82))) (q (q (w 0x9b414280b304b2 0x1eb20f0c02d0526 0x127c2cc80b3066e 0x4540f481e109ae) (w 0x7e405a829f0236 0x152406e81df03de 0x14e41f740b58aae 0x1da406ec34f04d2)) (q (w 0x191a0efc0d505d6 0x78633286351076 0x7a63d6898d0f5d 0xa5609882858b86) (w 0x6341a38297820a 0x1b8a14fc0b5062e 0xb243c782ab905a 0x53415542ad86ce)))))) (q (q (q (q (q (w 0xabc22682ad0f1e 0xc6c18b818d053e 0x170a14fc0b5051e 0x4c43d642ab9076) (w 0x1d9a15ac2ab1076 0xad615a87690b82 0x24e4197842f0905 0x17042e185990082)) (q (w 0xa3415a82eb0db6 0xa618480290a82 0x1f14208860b08b9 0x26142c983f1039a) (w 0x1c7410085790d92 0xd3c0c480a3033a 0x1e4c3ab876b0c8e 0x4c40f44189843a))) (q (q (w 0x163401681e99076 0x1ae4426880a843b 0x87431a819d0402 0x20407c80290312) (w 0x354073810701d6 0xbdc1e1854b054a 0x17402880570e7a 0x9ec0f884c103de)) (q (w 0xa3c01680b502e2 0x1e2c26b878e843b 0x67410086bd109a 0xa40c4821d0cca) (w 0x39c07581070102 0xf0c152854b01aa 0x14402b873d05ee 0x5c40f784c100ba)))) (q (q (q (w 0x3e4147827b03e2 0x45a014c0b5005a 0x5f61ff817d03f6 0xac3a2852d0f1d) (w 0xe94040866503f2 0x39c07580ef020e 0x75c0be83ff03a6 0x1e2a0c4c29f0052)) (q (w 0x152c2a0875513d2 0xbdc09683c30db6 0x46c504805703d6 0xffc05a835d0312) (w 0xa40eb817d0166 0x4b43af419d853e 0x9c20fdc05d00ae 0x806018836f055a))) (q (q (w 0x10c3af866500b6 0x27bc07380ef0102 0x2d401681fb0236 0x75c0be83ff03a6) (w 0x199202dc29f0052 0x28242488057025a 0x16c0c4819d0236 0xffc0e9829f016a)) (q (w 0x16e2cd802903ae 0x166c01682ab03d1 0x20b4098418980b6 0x18d424886d50ece) (w 0x46c504805d0312 0xa40eb83ff03a6 0x77a0c4c05b053e 0x107400a82711002))))) (q (q (q (q (w 0xebc463843f0b86 0x35405980f910fe 0x204016805b0396 0x5f40c480eb07fe) (w 0x5614f802903ae 0xf0c52180f50f49 0x282402b81eb05ee 0xec06a88690236)) (q (w 0x2d41ae84c701ba 0xa40eb83ff0396 0xee00a802d053e 0x16e434807d0235) (w 0xfa402182010c8d 0x5c067825680fb 0x113403e81050b6e 0x39c01683e903a6))) (q (q (w 0x41c07583a50102 0xffc00a803b00b6 0xa40eb817d016a 0x211c3b4405b853e) (w 0x16c3b581050b6e 0x75c0be80b30076 0xee00a829f0052 0x16e2dd85ad0f1d)) (q (w 0x1f607784210259 0x5401d805b0f25 0x75c1ff807d0086 0xb405a829f0052) (w 0x1ebc4a18718802b 0x174157811a8053 0x15c17b82a48077 0x45202dc01503ca)))) (q (q (q (w 0x107a03ec83707fe 0xbc31a40b5906e 0xb1443386de8313 0x1c620cec2bf102e) (w 0x540cf86e310ce 0x7a617c820483bf 0x1d8c3b5884d0569 0x20b43c841eb8d72)) (q (w 0x6dc100c42f11f2 0x1240e441b78b82 0x6dc1b382cb0b32 0x2cc0f38295085e) (w 0x1f40f1828b005e 0xaa42a5818d002a 0x6de1d586e48093 0x12414a86e7140a))) (q (q (w 0x12600a807d0516 0x9d433f88670e11 0x2cc0e9819f04f2 0x81600a828b005e) (w 0x1f410288690091 0xb9c1a34049862e 0x81c16942058262 0x22c2d881bb0306)) (q (w 0x22e1c58587070e 0xaf415c81610c29 0x6ec49786ee82c3 0xbc4094816105a6) (w 0x74c01685b70116 0xab413e801503ae 0x2040168043040a 0x540e9840f03ae))))))))) (q (q (q (q (q (q (q (q (w 0x22c08282848117 0x39c20782a3040a 0x10c075808103a6 0x124150802d01de) (w 0x18d2045c01503ae 0x5f4017866501ba 0x3540f381cb06e6 0x10c0e980e7081e)) (q (w 0x75c024802d01de 0x6fc3714129802a 0x4a4102808b002e 0x3bc20780810086) (w 0x74c02480e701d6 0x12600a802d03ae 0x1c244a18131002d 0xb5417d82f50c8e))) (q (q (w 0x5a045c665054a 0xd3c094c63509b6 0xb404580d511fe 0x1240f483a503ee) (w 0x220c3d6408b8cca 0x1e3c3d082ed075e 0xd1c26d81618d8a 0x6ec03e80d50526)) (q (w 0x67c04581c3005e 0x7dc260802d002a 0x22e02481e9074a 0x58615280d502c1) (w 0xbec17a80290f1d 0x104157816105aa 0x7dc260802d033e 0x6c402481e9074a)))) (q (q (q (w 0xa4a014c015036a 0x6d40148141068e 0xe940fb8015005a 0x4c2014c04903d2) (w 0x5f60248141068e 0x1f4059849103bd 0x22c07382a505ea 0xa60be80490052)) (q (w 0x1364045c9090c69 0x7a41d281f7005a 0xbc07380d50092 0x291c094417d802a) (w 0x67c332817d0c92 0x1240f483a503ee 0xbc05a80e7005a 0x540148181023a))) (q (q (w 0x4a40d9890e8253 0x60408e80b501ce 0x1daa094c0150052 0x20ec029417d875e) (w 0xcd40ce405382fa 0x1e2c3af80c90402 0x14e02986db0f26 0xa405a80d5033e)) (q (w 0x1042dd81b30252 0x7dc00a81b5005a 0x5f602481e9074a 0xbec3d783af0f1d) (w 0x354260819f02c2 0x6c40948029016a 0x5f426d8015036a 0x1240f483a503ee))))) (q (q (q (q (w 0xedc217846682c3 0xe940fb804106de 0xb4021804903d2 0x39c0b0840f0252) (w 0x4740ae8015016a 0x6fc02940418052 0x1040a085bb03c2 0x1240168015033e)) (q (w 0x4a405a80e701aa 0x1992020c02902c2 0x7040e1867f105a 0x2d407380150082) (w 0x1060b081290052 0x237432385b70ddd 0xbc33283cd075e 0x4a40b080410166))) (q (q (w 0xa405a80d501ce 0xe1c18c4029802a 0x100c01782b305f6 0x2d415288430ab2) (w 0x5c4460803700fa 0xa400280ef0ada 0x54016804903d2 0xb40458664800b)) (q (w 0x39c06a802700ba 0x54002805b01de 0x26b41a781ea804f 0x7ec523878a8053) (w 0x8ec289819f0052 0x7a404089d1032e 0x6640d881b503ca 0x7b402b82f7004e)))) (q (q (q (w 0x16c06a80ef002a 0xfe4016800500ba 0x1402e8027036a 0x822002c02d002a) (w 0xa942a082ff08fe 0xfb412780eb02b2 0x6d4498813d045a 0x20200ac27703a6)) (q (w 0xb64391402783ae 0x9e439e876b000a 0x15c02880150c6a 0xfb408481f88053) (w 0x1dac22888510e16 0x9e407386d505b2 0xa4002872301ca 0x1d9c26187630982))) (q (q (w 0x14ac24d402d898e 0x229408a40418062 0x8f41f680eb0082 0xb431a81c3028e) (w 0x1c8c3b180150052 0x130426384c30ece 0xe0c0a3402d800a 0x1439180150c6a)) (q (w 0x196416c876a802b 0x286a020c8cf0e16 0x6c40f8404980a2 0x12431a81d300a7) (w 0x3ac1c180410d72 0x1439180150ec6 0x1f6042876a80b7 0x18d413b808b8e7a)))))) (q (q (q (q (q (w 0x2040eb8a1f016b 0x3e400a805b07da 0x2d200ac0050e46 0x7dc50f805b8052) (w 0x3e41f6808103ae 0x16a05ac0050e46 0x3ac0bd811500a2 0x1c8c07c8015016a)) (q (w 0xe43b44015800a 0x1d8c35c843d00b7 0x65431a81c30376 0x2d602b825503f2) (w 0x10435c824f00a5 0x41c31a876303a6 0x2d400a80510052 0x622029c0050e46))) (q (q (w 0xa0a083c1f9032a 0xb643b5885104b2 0x14c08383ed01d6 0x1c8c05a80150166) (w 0x6cc0fa4015800a 0x1cf4006405383a6 0x6fc0fc8255010a 0x3e402986350012)) (q (w 0x2d613680050e46 0x2d402b80290115 0x3e400a86d504da 0x22a00ac0050e46) (w 0x1439180f900ae 0x23b4385408b84da 0x2d608a865902fe 0x1d7c43f80f30955)))) (q (q (q (w 0x2d406a80ef0542 0x1da40e5800d0e7a 0x150c2af839b010a 0xb407c828d0a82) (w 0x3ce13680050e46 0x340e985670735 0x3cc06780850c6a 0x11c4002872301f2)) (q (w 0x135c045826d1016 0xa02045c7bf002a 0x3ce2b382a70bae 0x1439180f90109) (w 0x3cc12c8280820f 0x67c0f381070ed6 0x22c36a801509ae 0x270427a805a81e7))) (q (q (w 0x1f6202dc02d0352 0x42607781078cb2 0x165c0de88eb0ed1 0x21fc21f85b10ae2) (w 0x159c08380d50542 0x72c23884ab0a26 0x7bc01681090ebe 0x14402d86b9049e)) (q (w 0x202c26b80f900fa 0x1c8c04586d5002a 0x1cf202dc0f3000a 0x22e13b839104aa) (w 0x3cc02d863500fa 0x1c8c07c801509ae 0x16e3b38015800a 0xb9203ec2770e79))))) (q (q (q (q (w 0xaa2079c0cf0ac2 0xb643b585670fb6 0x39436a80e704f2 0x1422083c0050e46) (w 0x5fc1a3842f0eb2 0x11e4066811502ba 0x39c01b80410daa 0x2143b5873d0ec6)) (q (w 0x14391810701f2 0xa2083c05b04f2 0x1043b187671016 0x1c8c02d810701ce) (w 0x3940424041800a 0x1cf43b580410daa 0x1c8c07c810700ae 0x10602d8279000a))) (q (q (w 0x1dac04080570169 0x2c404281d702aa 0x15042a384430552 0x6e416682990ed2) (w 0x1c8c07c80e5019a 0x2d60738279000a 0x2162083c4510fb1 0x121c3b3880b0052)) (q (w 0x3e4083876b010a 0x222a014c0050e46 0xa436a410785aa 0x16c02086b9016a) (w 0x2cc3f58a748053 0x159c08382a88083 0x13ea02dc0e704f2 0xa24141825f0046)))) (q (q (q (w 0x1fac243865d0e0e 0x114402d80b30082 0x10610680570142 0x8c4f4825f09f5) (w 0x45405989fb0506 0x104344875704fe 0x15c07380a1041a 0x10607187ae8047)) (q (w 0xc3c186823f01fd 0x97430087070d62 0x2cc141853b04be 0x1144154805b05aa) (w 0x15c01180410ace 0x39c13c8029005a 0x8c39e80408047 0xbfc040402384f2))) (q (q (w 0x16e114803c8083 0x14402b807d0cc9 0x23ac0e7879080fb 0x47401587448143) (w 0x2840bf81750406 0x85a050c315047a 0x16c4050816f037a 0x162418085670a26)) (q (w 0x228c0e586650956 0x1cf4388830101b6 0x96429b853b04ba 0xb43ea807d0ace) (w 0x5ca050c59b0046 0xdc0508a030566 0x2d602b80808143 0x1439482d90f25))))))) (q (q (q (q (q (q (w 0x14050872881ff 0x42636d810781fe 0x156509809d00a9 0x1b6c1ab810706c9) (w 0x8c36d409d81e6 0x27433280e50047 0x3fc2cd80050e52 0x1e3a04ec35706ca)) (q (w 0x74c0da807d0736 0x159c04e801104ee 0x1f4c36d409d81fe 0xc2c249846c8253) (w 0x39c03b82550552 0xdb4332873d13a2 0x136442b834304ce 0x1741ad804306ea))) (q (q (w 0x19920a0c0ff0ace 0x155c2a4827901be 0x1e3c0a082e70e7a 0x13641ad88570086) (w 0x27607f809d00ba 0x10c1b98a03055d 0x155c13682fd0db6 0x58a0a0c05d01fe)) (q (w 0x1cf419282e70086 0x5063c780ff0282 0x9b436d82590fed 0x5ce04e878b02c3) (w 0x1af4024824f0f1d 0x9e413b866502e6 0x1dc224878e8093 0x1b6a0b9c0ff0e7a)))) (q (q (q (w 0x5d605980cf1402 0xfb40fc89170211 0x42602b80770f1e 0x15c0ca82550f1d) (w 0x5fa0bdc0ff0e7a 0x11e40668115068e 0x15c33281c901ce 0x1cf403b878f07da)) (q (w 0x1c084417d81fe 0x1cf404e817b02fa 0x8a084c17301fe 0x28740fc86650372) (w 0x5cc0848245049a 0x12439e807700ae 0x166c00287290282 0x1a4027402381fe))) (q (q (w 0x13fc0ba838c8093 0x62c36d85830532 0x291c27a81a90f22 0x13e07f828f1176) (w 0x1a63af81d303ce 0x67c48b81290e21 0x110c13b808b01b6 0x13a084c0ff0ace)) (q (w 0x1a40848a47033e 0x1d7c080809d0f16 0x13e011878f09b6 0x122034c1b10115) (w 0x23b40bf4049819e 0x114406681150e22 0x15c024866501ce 0x9b4166873d0f22))))) (q (q (q (q (w 0x3fc03481070db6 0x40426d804f0d7a 0x1c42011c0230f1e 0xb3416087911312) (w 0x3c22680a10db6 0x3fc0028729049e 0x1af407f807d0f1e 0x82a007c023081e)) (q (w 0x1261c083a100d6 0x4a2027c0070695 0x13c024819f0372 0x110c39e8711049a) (w 0x1af4007827908a2 0x8c04e80ff0ace 0x78c236878e801f 0x159c07382a903ce))) (q (q (w 0x9e4027839f0742 0x13e011809d01fe 0xd24034c4010f1d 0x9e40738851009e) (w 0x8c04e80ff000e 0x13e2af8a3e800f 0x8c003840f00d1 0x1a607f873d00ee)) (q (w 0xac427185e30f21 0xb42035c023065e 0x41c36d806b009e 0x3c106800500d2) (w 0x8c003832702c6 0x3c04e878b02c2 0x7d429781ee800f 0x110c03e840f0f1e)))) (q (q (q (w 0x8c07f8567000e 0x67c48b8128800f 0x36c388878f0736 0x4413b81d300fa) (w 0x1e07f8567000e 0x106c23486590255 0xf64058850902aa 0x3e04a82b301de)) (q (w 0x13c396870f0e65 0x1c8c00786b701e6 0x2541598409006e 0x9b41be886f120a) (w 0x15b40778843000a 0x1acc02483448023 0xa1c0cf81a9006a 0x8e382825d0e5a))) (q (q (w 0x8e0118313028d 0xf7413f80930cb2 0x15b40b8818d046e 0x1b3c0648409022a) (w 0x3bc02881190022 0x24dc3e74035800a 0xa92024c27f0536 0x20404980490046)) (q (w 0xdc20181530782 0x32420481150ada 0x14408c80110d9e 0x3bc01a82750ab2) (w 0x4043984023800a 0x3bc011803585de 0xe240a14023800a 0x1cb419a83e3050e)))))) (q (q (q (q (q (w 0x7dc0cf81c30982 0x200c12c823103de 0x1e403f81d7046e 0xacc20487230046) (w 0x6402881150232 0x1b3c330856d01de 0x3a00cc0050022 0x2540b18409006e)) (q (w 0x1adc13c88c1045e 0x3bc42180050032 0x68440e400f8ada 0x165c2ad846f095a) (w 0x1ccc45a872d0aba 0x10fc217802d108e 0xdc45c84030566 0x9e405980ef0e46))) (q (q (w 0x58c0e5856d07b2 0x44367800f1182 0x87a00cc005000e 0x13640fc8377092a) (w 0x154404d834d021a 0xf6c11b83dd06a6 0x6402e81670812 0xf6411781cb02c6)) (q (w 0x15b407782791182 0x1cc200cc007000a 0x8e00283dd089a 0xff40a984010e61) (w 0x3bc011818d0ab2 0x1024002802f0ada 0x8e0288167001e 0xc1c2ac80371171)))) (q (q (q (w 0x292a016c0ef031a 0x5fc45c802f885e 0x75c0b18081006e 0x46c01684bf02a2) (w 0x8c00780510166 0x3bc42180190d6e 0xb600280070ada 0xacc00780b3005d)) (q (w 0x1cc412a809e805f 0x118439a83b70796 0x100c21f88db0b4e 0x1440598037005e) (w 0x10bc08880230056 0x6435b802d0566 0x3c2b680ef1086 0xae16a8005000e))) (q (q (w 0xb3a017c0050069 0x152445a872d03e6 0x63421887330aae 0xacc017802b108e) (w 0xc40118723005a 0x3c05980190d6e 0x210c00280110d9e 0x3e003856d01de)) (q (w 0xdc008c1d1048d 0x3bc18382a5031a 0x34a00cc00f000e 0x1914204815701be) (w 0x1c0c685490aae 0xd3400840198032 0x6423884c3095a 0xa940e5818d001e))))) (q (q (q (q (w 0x4600380ef060e 0x282410d817f1005 0x44159815707fa 0x15b4077818d0ab2) (w 0xa6c11b4011800e 0x3bc50484bf02fe 0x1c15980110ada 0x15c0bf811a8033)) (q (w 0x56c01b89248047 0x8c11b80810076 0x55c0b881d702c6 0x15b407782b30032) (w 0x3a003c011000e 0x1c00882d50f96 0x3e16c86e6800f 0x12fc1f48a7b068d))) (q (q (w 0x46003800f0796 0x210c00cc567001d 0x19fc00c84428047 0x1b8a008c0110046) (w 0xa41ef832f05ce 0xf2c1f4804304d2 0x58c0e58007079a 0x66008800f085e)) (q (w 0x1ed406380b90789 0x5bc21783cd07c2 0x1b544b984968047 0x4c19780230662) (w 0x1b9423886df08de 0x641ef865511da 0x196436683cd085e 0x440b18007001e)))) (q (q (q (w 0x45402e83468023 0x9fc08a4013822e 0xfa4009401980ae 0x130c49e4013800e) (w 0x4641a380df0dbe 0x16c433f851300a2 0x155c2a4855304f2 0x54c00785670e7a)) (q (w 0x72c41983e90026 0x200c0038307054a 0x231c00340238022 0x8c014c0b3085e) (w 0x144c0e885b08047 0x1b7c26184710956 0x9e433f83471426 0x2642b382a90aa6))) (q (q (w 0xa400980190232 0x72c419802300ae 0x4418383e9054a 0x5b43724011800e) (w 0xc238853f0af2 0x28b42ab82590d9a 0x1b7c373856713a2 0xf341f480f9010a)) (q (w 0xebc3734003800e 0x24241b240138ace 0x661f483570daa 0x70c02a802703e9) (w 0xd6c42b80430cfe 0xfa400c805d09b2 0x3ac07380d5000e 0x3ac00180808033)))))))) (q (q (q (q (q (q (w 0x3d2001c0110032 0x112400a8023898a 0xfa414e86e3064a 0x1b7c07580e70caa) (w 0x1b9c00880070032 0xb9c019830a802b 0x130c07a86d5004f 0x19541f484490086)) (q (w 0x21437386df01d6 0x3e400880070032 0x19fc371800300f2 0x35400980e71146) (w 0x52001c011000e 0x6404280030542 0x3a001c01101f2 0xe00186e3037a))) (q (q (w 0x205a008c84d0dc9 0x157c1944013865e 0x663f18718802b 0x2040e483c91499) (w 0xa626d83ed0616 0xbe417b83a511d1 0xb626c81f88057 0x18c03082630241)) (q (w 0xc6002868c805f 0x158427f80b3066d 0x1b12019c6c103ba 0x8c00383e90892) (w 0x1b1c00386510066 0x8e1d386c908ee 0x39c1a382250229 0xce0d7828b08f2)))) (q (q (q (w 0xa6431c808b0d89 0x157c02780570066 0x1b2401189d10e7a 0x1acc00383e905b2) (w 0x1ab435c83a704da 0xce20086c48047 0xe9c16c86c908ee 0xaa407381af0d66)) (q (w 0x9b416c86c90ace 0x20d401ac6b3074e 0xde35982d90d92 0x110c23b81af0065) (w 0xb643648567074e 0x9b402740338d66 0x10c00983708077 0x1b0404d816303ce))) (q (q (w 0x5408a819f0812 0x18e4066829908f2 0xcc15081d30076 0xf2c02c80370abe) (w 0x1b2423b80350606 0x1acc1d3802305b2 0x3ec03d40138d5a 0x8e31886b0802b)) (q (w 0xce009827d059d 0xb5402b87c703dd 0x3040b183690042 0xd601982750d66) (w 0xd3c23d874100b5 0x69401a847111a6 0xa0c140801f033e 0x4c003828f0d6a))))) (q (q (q (q (w 0x234c02d847a803f 0x15c18e86c4806b 0x3040b1802102b2 0x97c1308a37006a) (w 0xa3c35a801f0a76 0x1c264803304ea 0xa4362401f8026 0x9f439e89d100ee)) (q (w 0x121c01982750026 0x10c00f86b900ba 0x1b22014c00707d2 0x3e43598029010a) (w 0x1fb43624029890e 0x58c07d8021006b 0x7c35c80290182 0x70c31c401f8066))) (q (q (w 0x8402b809710ae 0x10415240218886 0x6d4051402990c2 0x3ac07380810c72) (w 0x150441e80350052 0x1b0401980210a96 0x7c3608919003e 0x4c26b82168043)) (q (w 0x4e00f86c10d66 0x51a014c2d90d65 0x114439e863904aa 0x4c36280290d92) (w 0x7c360802103a6 0x4e1d3803304ea 0x12a425682290399 0x58c07d802a803f)))) (q (q (q (w 0xb244c686c68043 0x53409840298026 0x1b1401486c9051e 0x30c01840298026) (w 0x24bc363402b8026 0xa0c12e86b1057e 0xa435680130056 0x1b1440f82b68027)) (q (w 0x18e405f868d00a2 0x158414680cb04e6 0xc2419b80b30382 0xa415d82da8053) (w 0x2bc22940298876 0x232c4d0816f05be 0x18cc16c87cb101a 0xabc0c9402b884a))) (q (q (w 0x121c052805d0056 0x15d41cc832f06f6 0x1b1421485951202 0x1acc1d3843b100a) (w 0x1abc35a86510052 0x32435640298026 0x1aca014c3370052 0x2c042402b8592)) (q (w 0x1f8c08586c48063 0xb2019c0130d5e 0xa4363402d80ba 0x1abc328808c8053) (w 0x8c01986c70026 0x8e00986af0fba 0xa2019c4e5131d 0x24422f40238046)))))) (q (q (q (q (w 0xa4011802a806b 0x8c3ee86ac8047 0x222009c0130d5e 0x436d40238afe) (w 0x1fac37140018d96 0xcd44be80fc8053 0xae27b84ef0992 0x122424682150629)) (q (w 0xde0b784710992 0x1cc1f781490769 0x7c01e860907aa 0xd3c25482290c02) (w 0x9941ea80328077 0x1ee403384070ba6 0x8a441786010076 0x101a01dc34f0952))) (q (q (w 0x7a020c16502ee 0x52c170846506be 0x13e20884648093 0x1472028ca29077a) (w 0x227202ac63f0896 0x104c1af853f0322 0x1242318465082a 0x1262648471088a)) (q (w 0x14fc44e8191003d 0x118c232841306be 0x90c2d0859f05c6 0x180402a86050092) (w 0x1324028837908e2 0x12601b830f003f 0x1460c882650399 0x12a2027c04f08cd)))) (q (q (w 0xc347405586be 0x11942d084528007 0x234c255835f0092 0x18dc0b78037113a) (w 0x232c120823f0816 0x12623884c90c02 0xcc05480ab0265 0x114c232835f0952)) (q (w 0x7342ea803b05c6 0x13bc44281a30426 0x102c31b83330882 0x101c0b7804900a2) (w 0x8fc12083c70c0a 0xdc18f83391196 0xee23884c90c02 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7896026217644439642164),(1,824257692217802776),(2,12953510041),(3,12282175574),(4,72846340952455439746900071),(5,532505),(6,17047134334),(7,139650056855604),(8,9297969730908307488813),(9,1409068),(10,118210990202982),(11,131952268165252),(12,1080966171660394551),(13,38386973738387539285450758),(14,30226724546061884549439494),(15,151102486772105966411797970459296969113632),(16,905329640792842342),(17,74357498213433237096063031),(19,72845197114707433351159941),(20,131953475411988),(21,4021845122213480865798),(22,1031434827398938777),(23,314456719542172238963349233670),(24,15301861441),(25,61030076661810),(26,32039854998554296940249137),(27,31133566534268891171397677),(28,16980516917),(29,2089338282383829568868632865644574),(30,19949268479188367631859716),(32,14462684238689358585862),(33,14362927207),(34,15369789542),(35,140203907735654),(37,139100368142394),(38,53328461635604),(39,53332421509152),(41,1044935731011936392),(42,33249297426094277016494149),(47,8560190076241860485272),(51,2150175605558333572413412574863366),(54,69825498636343),(58,131956697014375),(65,9297978736455878959163),(67,1139543212245663925),(71,55528894341145),(75,127554490237073),(86,74356833937019841417511061),(90,95668116070537),(93,563003284164878342),(96,16577388646),(107,163424709612943488351884935172),(108,8389492833),(110,463918595274227734),(112,1085478023263002777),(113,139654150996021),(114,125906229338259),(116,2211032737889233837254991509766148),(120,9076667379610173989008),(123,9002826357370356768855),(125,15638012006),(126,2150192940044019912525496378040326),(128,16175145062),(130,17114341472),(133,16980516960),(135,91817744228407),(137,5111702075203633499932525832765564),(143,8389435469),(145,16577650790),(146,17114783846),(147,106115422937190),(150,968380035039117456),(151,83571407069208),(152,16174817376),(154,1024025),(155,68726255525933),(157,15089873537195483340806),(158,1044961019913699491),(159,8389238829),(163,1044961019443748997),(167,972864940955304072),(177,12282290278),(194,864779649745551457),(195,8523849836),(199,118210990497894),(205,968378385771700371),(211,17614096549201299169272596107070947334),(219,106114952691764),(222,17114734688),(226,16107618357),(227,9076883552392757444710),(230,1324087980348203042),(234,11208515686),(236,1085495065290276966),(237,1031442525658071142),(263,1031423831611482214),(264,9003096605238198829158),(267,16106659893),(273,68725986828313),(275,9076829499850306502758),(277,1648386740300103743),(279,1108003718585311379),(281,69825498456095),(282,35737819275309),(284,1031434278112796774),(292,486444289992704006),(293,609140252252913184584141783142),(296,1135024765922148449),(309,67076786446355),(331,1581152),(347,1085493416425816200),(364,1040449),(365,1026922981165604956),(366,869294795788353590),(389,1085478022793167006),(400,53332152868889),(403,108312768168068),(404,1099004215442186388),(405,125906363785364),(406,125909316288644),(415,125906363768934),(426,130857253134438),(427,14362935495),(429,1031424930250555494),(433,1085478024068391014),(434,125907370434662),(435,139654890127457),(436,104465887019110),(446,100617260548198),(450,9076766468696171503718),(455,53329870921750),(458,2535524052635556007099489067450374),(465,1024108),(466,12953460894),(470,1031434278112747622),(472,8389492813),(473,131953543389330),(477,99514124288044),(479,1513254010118275088),(489,436899744678412305),(497,55531511816228),(498,70125667436400930001584260),(509,7932969247040450445456),(514,1085478022054920328),(515,1765436344710070278),(517,1841997538375368710),(518,1837526928123854914),(523,1769972933713297474),(524,69825498669115),(532,1024091),(544,262470491963644309505084358662),(545,1107986124788408467),(550,1085478022927384729),(554,2150175605558333572413412574887942),(555,4612140918277193105414),(557,262470491963644302907209203716),(558,15053106174029839482925),(589,1062977070777794724),(592,8255144004),(639,1098978926540390548),(642,1085497817693896828),(711,7969961801734012739720),(741,8560226109437932273733),(756,59380608049219),(768,57181517660167),(782,3556933651),(785,69827377856604),(788,16979574880),(804,1026909785281298532),(843,729666712316706840),(861,1107991623756079127),(887,1134996176338190460),(903,68726255525961),(926,1148518522240049296),(936,138550545735732),(938,73753035317191153793925252),(959,102266661806138),(997,6510092350),(1002,434226),(1006,450613),(1009,53330676506679),(1016,1085493417231163558),(1030,6510329921),(1038,6510116884),(1053,6752080344761731047497),(1058,8412580045369423429668),(1060,8389361723),(1062,69827377799213),(1071,1107991623756079254),(1077,9297974263098257735804),(1080,8389361715),(1084,571991241496346666),(1090,59380540940324),(1100,3691397127),(1102,463926291855884326),(1103,83015275585556),(1105,135252682399907),(1113,55531847360532),(1118,6174728260),(1123,6174728212),(1125,6510092336),(1126,3959857177),(1138,35738087776288),(1142,8389402683),(1143,753717),(1148,8523849820),(1150,1080989263283986477),(1151,5839044630),(1152,8389361732),(1153,13221470300),(1154,7084364964907732607040),(1155,9003074083389556687011),(1169,864793391425880128),(1175,1024053),(1177,68727664902241),(1178,9408965512754617630815),(1181,8389361684),(1184,73753035317191153861173381),(1213,12214222855),(1214,753731),(1219,486447590608248900),(1220,1024059),(1222,1040509),(1224,486445941139406916),(1232,53330676473887),(1235,572010485164728400),(1237,3691421721),(1240,9999974487),(1241,10256632915856673923093),(1245,68725987008532),(1253,68725986730009),(1254,8389402715),(1258,8389484589),(1274,8389484645),(1281,794677),(1282,8523849825),(1289,125907571703941),(1302,135252481073327),(1304,1044945627421900945),(1311,1098977826827346053),(1326,15905841277),(1344,138550545735777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480439 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x11c4027801f00a9 0xcc20b401f8992 0x4cc30180a70152 0x68c10981cd007a) (w 0x105c31e822a8067 0x12a4019888509de 0x514232835f113a 0xec11989a10296)) (q (w 0xccc18f8471003e 0x5bc26480370672 0x7e3e588cb047e 0xce27784f7082d) (w 0x1c6a01bc2c30dc5 0x4a01dc2bd0596 0xaf4009403d8596 0x146005868e8093))) (q (q (w 0x1561d681630495 0x16613182e910f1 0x10a422e83b10819 0xc3412089d50816) (w 0x18619f836880b7 0xa031c00b0d45 0x57c02d40698016 0x18202dc235061e)) (q (w 0x42c35340218042 0x1aac2d986a680c3 0xcbc40e406b825e 0x1ac2e0869280e7) (w 0xb34009406b8d4e 0x1ee097869280f3 0x4a03ec40b0c5d 0x1c375407f858e)))) (q (q (q (w 0x2164c487ac8103 0x1cc416c86290e32 0x22e4d880068113 0x5bc47286ff0652) (w 0x1b8c00586a7085e 0x1cc40448719042e 0x2c04586a6811b 0x26c2e5848c8117)) (q (w 0x79c021807508e2 0x110c3b3837d022a 0x67c1d983e301ce 0xfa402b808b09fe) (w 0x9b42b380070e7a 0x1a9c3d780190dfe 0x1b8c005842f05b2 0x1e843988089042e))) (q (q (w 0x23b43d64019811a 0x1b8c04480190abe 0x6638c8731042e 0x6438c82c90051) (w 0x1435380bf010a 0xa637f87190032 0x1b8a02bc2c90109 0x15c38c40758faa)) (q (w 0xa413180750032 0x85c01b40198e32 0xafc39840298032 0xde00c80298052) (w 0x1cc202bc2c10025 0x1d600c800b0576 0x13c41448429034d 0x61c130825f09f2))))) (q (q (q (q (w 0x41439840858506 0x2143d74089842e 0x1d3c05e89cb0112 0xdc3d686e30d02) (w 0x85c15e8730806f 0xdc00980190dc6 0x140e2403780ea 0xdc35382170e62)) (q (w 0x216160801880eb 0x5c483843b1205 0x3942b081c1147e 0x9bc042801311fa) (w 0x6427580750dc6 0x5e1d180370d4e 0x6400b80290f59 0x6610682d0802f))) (q (q (w 0x4a014c2190025 0x83416d403781c2 0x4e01d801280eb 0x1aa201dc0630e59) (w 0xe141f240638016 0x5607d805d002a 0x1ebc00680e30dcd 0x21601c8016801b)) (q (w 0xd5c1f4800700a9 0x48c00a405586ca 0x213439940158812 0x10bc01582488113) (w 0x10a409f83948057 0x16e02d82e1062a 0x22e23984ef0915 0x3a2046c0310e59)))) (q (q (q (w 0x130c42284890356 0x246330871f08e2 0x24e0fe81ff08b5 0x192204ac0630e65) (w 0x1b4380409981ce 0x1f41df409b8f22 0x27649786de80fb 0x5a04fc1bd0019)) (q (w 0x40400b40a18216 0xa4411080408147 0xc36540419132 0x1a001c00b0176) (w 0xfc326897b11fe 0x17dc02089b30006 0xc3c186841702ca 0x15d449d831f0732))) (q (q (w 0x273406c89010a6e 0xe216800b0b26 0x115409d83d30815 0x1a436589a105be) (w 0xe6420680030caa 0x25f44e680d91202 0xfe21685930aea 0x106216897d0175)) (q (w 0x1bc038889905e5 0x105c309803f0082 0x21c42ba83990006 0x164c4e680d91202) (w 0x10b44be88ed05b2 0xfe2d980168007 0xe00186e5001e 0xa007c03f0019)))))) (q (q (q (q (q (w 0x5e42c740039406 0x2dc22d403f874a 0xc0304041818a 0x24d400640698016) (w 0x1c6050873280df 0x8ba052c26d06d1 0x1402f40a78ada 0x2a608081d880bf)) (q (w 0x22016c1c10059 0x1dc013400989ae 0x6e005801a804f 0x3203bc5890019) (w 0x49400640ab8ace 0x2c62d9800c815f 0x3205bc5bb0019 0x11c00640b98602))) (q (q (w 0x2ee17d800c808f 0x3205ec3050019 0x16c400640c38606 0x3162cd8366801b) (w 0x261a021c4090085 0xce20384410066 0x10cc03283330739 0xcd44c8406589ee)) (q (w 0x31e3b487a30992 0x282065c00b025d 0x49c38040cd8f96 0x33e12e825b0e36) (w 0x23341c786bb0e35 0x1c6a069c0050d52 0x1f8c38040838106 0x1961dc806481b7)))) (q (q (q (w 0x5a06fc27310d5 0x250406f40e1813e 0xb206fc5610aae 0x1e43d140e384a6) (w 0x10ec424871481d3 0x3a6074805701df 0x1922061c0c3054d 0xaa2079c1bf0366)) (q (w 0x26207ac0ab0172 0x33416a82a91146 0x2ac136855f147e 0x266184803b011a) (w 0x26437d82d70199 0x26416187148133 0x1d8c18587a08133 0x3ac0e580f301ba))) (q (q (w 0xda415380d501ce 0x28b405c80f5000e 0xec137808d0156 0x4fc220403b8612) (w 0x15dc2ba816b02be 0x10ec2c9805b046a 0x1d1c33c803b0df6 0x1d404c87a301d2)) (q (w 0x3a404c87a30876 0x1cb415d80ee8077 0xb24396405b8076 0xee02d87a30076) (w 0x1b7a02dc10b0f41 0x16c217803b11de 0x1e8c01d809c80b7 0x184354403b80b6))))) (q (q (q (q (w 0x116c020861c80b7 0x6940d6842913ea 0x30a020c11f08ae 0x104367406183ae) (w 0x182020c6610e3e 0x1f7438040618156 0x1cca046c6e500eb 0x10d449140418082)) (q (w 0xec399804100ae 0x273401a404181c2 0x25f40b788cb08ce 0x13b4279870f085a) (w 0x104070803b01b2 0xeec00380da806b 0xdc3b48335117a 0xec001842f002e))) (q (q (w 0xd4354804101c2 0x2642003c0410016 0x280c36740358676 0x3840038079006f) (w 0x10403c80028083 0x382003c0e1000e 0x10c1b840418006 0x35c081404386ee)) (q (w 0x10a02bc1a306c2 0x26441978467076e 0xcbc02140998986 0x25f423380fd076e) (w 0x10bc23884c30c02 0x203403b806e813b 0x3643e582d50106 0x8fc120807c80df)))) (q (q (q (w 0x11c0e3806e80fb 0x5bc2178099015e 0x174007801709b6 0xc3c170807c80df) (w 0x71c3808467062a 0x13bc342809d015e 0x10bc03784f709ea 0x136c1ae816f00ba)) (q (w 0x1c020800f002e 0x252037c03b01c2 0x13d4031407d81b2 0x1c007806f00fa) (w 0x1da2031c0e10076 0x31a037c01f026e 0x10bc03180b101b2 0x2f405a407d81c2))) (q (q (w 0x9b40e3836900c2 0xedc0274061815e 0xc5411e853100ce 0x13bc34287530e02) (w 0x1f427584f709ea 0x1bc080804700c2 0x104003816f0162 0x18603180e10076)) (q (w 0x1be3b482230d31 0xcc045833900ad 0x118c232842300ce 0x1dc170800d087e) (w 0x1aa405280830e02 0x17a406c82d50d0a 0x8fc12080650f96 0x2bc264816f1196))))))) (q (q (q (q (q (q (w 0x52c220400d803e 0x1f2c1db8465009e 0x8f411f82410a62 0x13bc34287531196) (w 0x3427584f709ea 0x1bc00f8101008e 0xec00b8061001e 0x384020800702de)) (q (w 0x3b4202400d80c6 0x102408e811b120a 0x4dc399401f80ba 0x1c070803b001e) (w 0x1e00b80b7001a 0x5a006c0b7002d 0xd8c00b400f8b82 0x10605580d28067))) (q (q (w 0xd621584f70069 0x13e27a8187000d 0x1b3a02bca05000d 0x280c0038031036e) (w 0x186003803b109a 0x5c002810b00e9 0x18e003803100e2 0xec003884d00c2)) (q (w 0x16c047803a80cb 0x1c426806500c2 0x42c00840658076 0xec03080650dc6) (w 0xbc09c4011800e 0xba4394801f02ba 0x17402986eb00da 0x2414459872309b6)))) (q (q (q (w 0x1c7c217803b0166 0xbe00380310cc2 0x2a40a780270309 0x54204801f031e) (w 0x269c040401580ba 0x10c04983b700b2 0x9ac048832f067a 0x11c42618419006a)) (q (w 0x19840158723085e 0x15fc018803b0e3e 0x3040e3401f800e 0x54394806d0dd6) (w 0xbc26d805d003e 0x1c7c330802b0e46 0x12c00380310076 0x1ec00380310022))) (q (q (w 0x5a40264015800e 0x22400a801f817e 0x5600380310076 0x1134204828b0225) (w 0x1b43b4879100ba 0x1a143a987010056 0x94c003803b0592 0x9e00a8011000a)) (q (w 0x4401382c90d51 0x7c0038a05002a 0x4c40384011802e 0x5c00880070062) (w 0x4b2008c03b009e 0xf435440159462 0xe439940278022 0x1401e87008057))))) (q (q (q (q (w 0x1ea015c0110056 0xd6003802f803e 0xac01a801f004d 0x1f740038031002e) (w 0x1ccc03c86ce803f 0x4401e40278022 0xac03f86e48057 0xc400f8011004e)) (q (w 0x1a00fc057000e 0xc40388027931a 0xf43724007800e 0xae003801100c6) (w 0x4402489890efd 0xae01580070076 0xaa018c0a10dc9 0xae003801100fe))) (q (q (w 0x16c01888cd0025 0x9c00880070056 0x7c003801100fe 0x4644f885e800f) (w 0x152009c487000d 0x7e00380c10042 0x1a010c4d9000d 0x70400340278ac2)) (q (w 0xc628180068057 0x1a01ac4d7000d 0x1264003403b8936 0x10e24e8006807b) (w 0x1a024c087000d 0x89c003404b9426 0x13e2828006809b 0x1a029c7f1000d)))) (q (q (q (w 0xadc00340578eaa 0x186195800680b3 0x1a031c211000d 0x76c0034065827a) (w 0x4e009801c80cf 0x1a00ec045000d 0xeb4003404586ca 0x1be0a3800680db)) (q (w 0x1a03ac20f000d 0x394003407786b6 0x1ee1aa800680f3 0x1a004c009000d) (w 0x154003402d805a 0x1f611c800680ab 0x1a03fc0df000d 0x38c0034081865a))) (q (q (w 0x1560608054800f 0x18a01ac035002d 0x11c00b40638056 0x18c00b404780f6) (w 0x1ee5408063804e 0x20e2c5826f0ab5 0x1ec27585731265 0xf5c041871a810f)) (q (w 0x74080804f0046 0x1c0400b8123004e 0x8e540807b010e 0x10b431184eb00c5) (w 0x8e54080230136 0x8a027c2d90e65 0xc01b407b801e 0x12400b407b80f6)))))) (q (q (q (q (q (w 0x8c03d8049803a 0xc840094023801a 0x10b4250893280f7 0x10c01e832f09d6) (w 0x1b3c49787328107 0x2260118003010f 0xc042c0850d9d 0x252044c0230112)) (q (w 0xa2041c01d0106 0x1bc51f826f0032 0x1d403c81d5064e 0x74015804300c6) (w 0xac04180270146 0x22401380230146 0x6402480888033 0x7602886ce8033))) (q (q (w 0x1d44011c01901c1 0x1ccc06787d48053 0x8c01482d9131a 0x8c52e80628047) (w 0x8c14b804e8047 0x28400c80e10032 0x8e01980198032 0xfec036804d012d)) (q (w 0x7c02f83570a92 0x3040b180a3008a 0x1cca00fc0190046 0x8e065801f131a) (w 0x8e01180470031 0xa603e805d00ed 0x2b2011c0190046 0x58c02a806100ce)))) (q (q (q (w 0xce13680270182 0x7c01180690109 0xca00fc0190052 0x6600c801f0052) (w 0x195434780130d95 0x7e1f48a030da2 0x2fc47680110d99 0x462b6868f02d2)) (q (w 0x1a5c05388f90175 0x5c12980650096 0x10d401080111396 0x197403d4011803e) (w 0x7e47686e90e0e 0x7c011c9890d21 0x52014c0110576 0x5613680210056))) (q (q (w 0x1c02008c0110052 0x1a141f480138026 0x34a014c6a90ea6 0xa637280290ada) (w 0x1a141f480150025 0x4435480290ea6 0x4e275803a8023 0x272c05f88c70db5)) (q (w 0x3244dd4015886a 0x54347869f0053 0x6c02040158022 0x1d4c34289ab0e02) (w 0x5600a86a90dca 0x34407888f90155 0x14c12981d70096 0x10d400f8061002e))))) (q (q (q (q (w 0x840158a310576 0x6e00a82bb0046 0x84015807f01ed 0x443c88015004e) (w 0x281400640118036 0x17401f802c802b 0x14046401b8812 0x5600880150036)) (q (w 0x5400687dd0001 0x1b2c01486f68003 0x4400280150002 0x1600380168003) (w 0x942000c0110002 0x440028001002a 0x5c2e080170262 0x340078a808003))) (q (q (w 0x1c6a002c0170262 0xb2415d8053021e 0x1da2003c005002e 0x600280010592) (w 0x12003c98d000d 0x344c6800705ba 0xc5c0cd86ee800f 0x16403081d3004a)) (q (w 0xb24003805304a6 0x20ec3c8400f800a 0x1c1648001001e 0x312000c019000a) (w 0x1450280010592 0xbc000c297001a 0x144c68070800b 0xda002c0010196)))) (q (q (q (w 0x1cc01d40078002 0x2fc01a80070056 0x1a4c09a87330062 0x27a003c0010e62) (w 0x43988007000a 0x74497805a800b 0x4002800b0006 0xd41978012800f)) (q (w 0xac21d89010b2a 0x1ac04a4007800e 0x4002800b000e 0xc01c86ce800b) (w 0xb6407040078216 0x404340038006 0x1c00b40038006 0x12000c0010006))) (q (w 0x2400c400380f2 0xb40024007800a 0x20402b803d0a56 0xc0158035000e) (w 0xb8001004e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h14 h28 h42 h44 h56 h58 h59 h60 h64 h84 h92 h94 h106 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480439 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1050,Z2221,Z3488⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u121 Z2523 121),(R Z3931 u56 56)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1592,Z2788,Z4048⟩,⟨Z803,(R u101 Z1892 101),(R u57 Z3124 57),Z4128⟩⟩,⟨⟨(R u1 Z44 1),(R u7 Z1135 7),Z2332,Z3651⟩,⟨Z387,Z1384,Z2593,Z3953⟩,⟨(R u14 Z602 14),(R u37 (R u1 Z1672 1) 37),Z2839,Z4066⟩,⟨Z869,(R u101 Z1937 101),Z3231,(R Z4154 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1196,Z2383,Z3823⟩,⟨Z454,(R u94 Z1531 94),Z2647,Z4011⟩,⟨(R u7 Z713 7),Z1750,(R u121 Z2930 121),Z4088⟩,⟨(R u84 Z905 84),(R Z2035 u56 56),(R u128 Z3305 128),(R u84 Z905 84)⟩⟩,⟨⟨(R u14 Z261 14),(R u57 Z1245 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3909⟩,⟨Z514,Z1559,(R u37 Z2710 37),Z4029⟩,⟨Z764,Z1831,(R u121 Z2981 121),Z4107⟩,⟨Z969,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3351,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1073 u69 69),Z2258,Z3505⟩,⟨(R u7 Z340 7),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z2562 u58 58) u178 178),Z3937⟩,⟨Z576,Z1606,Z2794,Z4052⟩,⟨Z811,(R u101 Z1899 101),(R u121 Z3144 121),Z4140⟩⟩,⟨⟨(R u65 Z65 65),(R u7 Z1148 7),(R u14 Z2339 14),Z3666⟩,⟨(R u1 Z396 1),(R Z1390 u92 92),(R (R Z2615 u59 59) u179 179),Z3958⟩,⟨(R (R Z647 u69 69) u78 78),(R u101 (R u65 Z1698 65) 101),Z2856,Z4071⟩,⟨Z882,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4160⟩⟩,⟨⟨Z141,(R u84 Z1215 84),Z2389,Z3866⟩,⟨(R u42 (R u14 Z459 14) 42),(R u94 Z1539 94),(R u60 Z2661 60),Z4016⟩,⟨(R u7 Z723 7),(R Z1762 u106 106),(R u121 Z2934 121),Z4092⟩,⟨Z915,Z2056,(R u128 (R Z3312 u124 124) 128),Z915⟩⟩,⟨⟨Z285,(R u57 Z1253 57),(R u128 Z2467 128),Z3915⟩,⟨Z523,Z1566,(R u101 Z2742 101),Z4034⟩,⟨(R u14 Z771 14),(R (R Z1843 u44 44) u164 164),(R u121 Z3039 121),Z4112⟩,⟨(R u84 Z1003 84),Z2170,Z3372,(R u84 Z1003 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1083,(R u37 Z2278 37),Z3550⟩,⟨(R u7 Z344 7),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2577,Z3944⟩,⟨Z585,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2799,Z4057⟩,⟨(R u1 Z825 1),(R u37 Z1907 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4145⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1163 71),Z2343,Z3750⟩,⟨Z436,Z1447,(R (R Z2620 u59 59) u179 179),Z4001⟩,⟨(R u14 Z665 14),(R u42 Z1723 42),Z2908,(R Z4075 u56 56)⟩,⟨(R u84 Z891 84),(R u101 (R u71 Z1997 71) 101),Z3263,Z4167⟩⟩,⟨⟨(R u84 Z181 84),(R u84 Z1225 84),Z2404,Z3901⟩,⟨(R (R Z488 u78 78) u106 106),(R u94 (R Z1550 u78 78) 94),(R u84 Z2680 84),Z4020⟩,⟨(R u71 Z739 71),Z1788,(R u121 Z2940 121),(R Z4096 u56 56)⟩,⟨(R u84 Z944 84),(R u57 (R u42 Z2074 42) 57),Z3318,(R u84 Z944 84)⟩⟩,⟨⟨(R u7 Z312 7),(R u121 Z1270 121),(R u57 Z2490 57),Z3923⟩,⟨Z531,Z1574,Z2762,Z4038⟩,⟨Z775,Z1867,Z3105,Z4118⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3386,(R (R u84 Z1018 84) u92 92)⟩⟩⟩,⟨⟨⟨Z35,(R u94 Z1117 94),(R Z2299 u173 173),Z3632⟩,⟨(R u71 Z368 71),(R (R Z1367 u59 59) u155 155),Z2589,Z3948⟩,⟨(R Z596 u92 92),(R u128 Z1641 128),Z2824,(R Z4061 u56 56)⟩,⟨(R u65 Z845 65),(R u37 Z1911 37),(R u128 (R u94 Z3199 94) 128),(R Z4149 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1175 71),(R u42 (R u14 Z2347 14) 42),Z3767⟩,⟨(R u42 (R u14 Z447 14) 42),Z1499,Z2643,Z4005⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z1728,(R u57 Z2926 57),Z4080⟩,⟨(R u84 Z901 84),Z2022,(R u128 Z3298 128),(R u84 Z901 84)⟩⟩,⟨⟨Z185,Z1235,Z2420,Z3905⟩,⟨Z499,Z1555,(R u84 Z2689 84),Z4024⟩,⟨(R u71 Z748 71),Z1814,(R u121 Z2944 121),Z4102⟩,⟨(R u84 Z950 84),(R u121 Z2106 121),Z3324,(R u84 Z950 84)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1277 121),(R u57 Z2503 57),Z3927⟩,⟨Z546,Z1585,Z2773,Z4043⟩,⟨Z790,(R u37 Z1885 37),(R u57 Z3112 57),Z4122⟩,⟨(R (R u84 Z1022 84) u92 92),Z2217,Z3425,(R (R u84 Z1022 84) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1054,Z2222,Z3500⟩,⟨Z334,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u121 Z2525 121),(R Z3932 u56 56)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1597,Z2790,Z4049⟩,⟨(R Z807 u78 78),(R u101 Z1895 101),(R u121 Z3132 121),Z4129⟩⟩,⟨⟨(R u1 Z45 1),(R u7 Z1137 7),(R u14 Z2333 14),Z3661⟩,⟨(R u1 Z389 1),Z1387,Z2594,Z3954⟩,⟨(R u14 Z605 14),(R u37 (R u1 Z1677 1) 37),Z2841,Z4067⟩,⟨Z871,(R u101 Z1938 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4156⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1205 u20 20) u56 56),Z2385,Z3824⟩,⟨(R u42 Z456 42),(R u94 Z1533 94),(R u60 Z2649 60),Z4012⟩,⟨(R u7 Z714 7),Z1754,(R u121 Z2931 121),Z4089⟩,⟨(R u84 Z906 84),(R Z2036 u56 56),(R u128 Z3306 128),(R u84 Z906 84)⟩⟩,⟨⟨(R u14 Z264 14),(R u57 Z1248 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3910⟩,⟨Z515,Z1560,(R u37 Z2712 37),(R Z4030 u56 56)⟩,⟨Z765,Z1837,(R u121 Z3036 121),Z4108⟩,⟨(R u84 Z997 84),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3352,(R u84 Z997 84)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1075 u69 69),Z2267,Z3506⟩,⟨(R u7 Z341 7),(R u94 Z1331 94),(R (R Z2563 u58 58) u178 178),Z3938⟩,⟨Z577,Z1614,Z2795,Z4053⟩,⟨(R u1 Z814 1),(R u101 Z1901 101),(R u121 Z3150 121),Z4141⟩⟩,⟨⟨(R u65 Z66 65),(R u7 Z1149 7),(R u42 Z2340 42),Z3670⟩,⟨(R u1 Z405 1),(R Z1391 u92 92),(R (R Z2616 u59 59) u179 179),Z3959⟩,⟨(R (R Z649 u69 69) u78 78),(R u101 (R u65 Z1703 65) 101),(R u128 Z2900 128),Z4072⟩,⟨Z883,(R u37 (R u7 Z1973 7) 37),(R u128 Z3246 128),Z4161⟩⟩,⟨⟨(R Z162 u20 20),(R u84 Z1219 84),Z2392,Z3868⟩,⟨(R u42 Z460 42),(R u94 Z1541 94),Z2674,Z4017⟩,⟨(R u7 Z725 7),(R Z1763 u106 106),(R u121 Z2936 121),Z4093⟩,⟨Z917,Z2064,(R u128 (R Z3313 u124 124) 128),Z917⟩⟩,⟨⟨Z289,(R u57 Z1254 57),(R u128 Z2469 128),Z3916⟩,⟨Z525,Z1568,Z2753,Z4035⟩,⟨(R u14 Z772 14),(R (R Z1844 u44 44) u164 164),(R u121 Z3040 121),Z4113⟩,⟨(R u84 Z1006 84),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3382,(R u84 Z1006 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1088,(R u37 Z2281 37),Z3608⟩,⟨(R u71 Z362 71),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2586,Z3945⟩,⟨Z587,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2806,Z4058⟩,⟨(R u1 Z827 1),(R u37 Z1908 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4146⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1167 71),(R u14 Z2344 14),Z3754⟩,⟨Z440,(R (R Z1469 u30 30) u157 157),Z2630,Z4002⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1724,(R u57 Z2923 57),Z4077⟩,⟨(R u84 Z892 84),(R u101 (R u71 Z1999 71) 101),(R u128 Z3292 128),(R u84 Z892 84)⟩⟩,⟨⟨Z182,(R u84 Z1226 84),Z2408,Z3902⟩,⟨(R (R Z491 u78 78) u106 106),(R u94 (R Z1551 u78 78) 94),(R u84 Z2683 84),Z4021⟩,⟨(R u71 Z740 71),Z1791,(R u121 Z2941 121),Z4099⟩,⟨(R u84 Z945 84),(R u57 Z2076 57),Z3319,(R u84 Z945 84)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 Z1271 121),(R u57 Z2493 57),Z3924⟩,⟨Z535,Z1579,Z2770,Z4039⟩,⟨Z776,Z1868,(R u57 Z3106 57),Z4119⟩,⟨(R u84 Z1019 84),Z2213,Z3388,(R u84 Z1019 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1125,(R u101 Z2317 101),Z3635⟩,⟨(R u71 Z369 71),Z1378,Z2590,Z3949⟩,⟨(R Z597 u92 92),(R u128 (R u94 Z1647 94) 128),(R Z2829 u56 56),Z4063⟩,⟨(R u65 Z849 65),(R u37 Z1913 37),Z3211,Z4151⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1177,(R u42 (R u14 Z2348 14) 42),Z3810⟩,⟨(R u42 Z450 42),(R u94 Z1527 94),Z2644,Z4007⟩,⟨Z705,(R u42 Z1729 42),(R u57 Z2927 57),Z4082⟩,⟨(R u84 Z902 84),Z2026,(R u128 Z3299 128),(R u84 Z902 84)⟩⟩,⟨⟨(R u84 Z186 84),(R u57 Z1239 57),Z2430,Z3906⟩,⟨Z503,Z1556,(R u84 Z2692 84),Z4026⟩,⟨(R u71 Z751 71),Z1817,(R u121 Z2945 121),Z4103⟩,⟨(R u84 Z952 84),(R u42 Z2126 42),Z3325,(R u84 Z952 84)⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z1279 121),Z2511,Z3928⟩,⟨Z547,Z1586,(R Z2776 u56 56),Z4044⟩,⟨Z791,(R u37 (R Z1888 u5 5) 37),(R u57 Z3116 57),Z4123⟩,⟨Z1025,Z2218,Z3427,Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1060,Z2254,Z3501⟩,⟨(R u7 Z337 7),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2529 121),Z3935⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1598,Z2791,Z4050⟩,⟨(R Z808 u78 78),(R u101 Z1896 101),(R u121 Z3138 121),Z4130⟩⟩,⟨⟨(R u65 Z63 65),(R u7 Z1139 7),(R u42 Z2335 42),Z3663⟩,⟨(R u1 Z392 1),(R Z1388 u92 92),Z2607,Z3955⟩,⟨(R u14 Z609 14),(R u37 (R u1 Z1678 1) 37),Z2850,Z4068⟩,⟨Z873,Z1958,(R (R (R Z3233 u59 59) u64 64) u191 191),Z4157⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u84 Z1209 84),Z2386,Z3825⟩,⟨(R u14 Z457 14),(R u94 Z1535 94),Z2650,(R Z4013 u56 56)⟩,⟨(R u7 Z719 7),(R Z1759 u106 106),(R u121 Z2932 121),Z4090⟩,⟨Z908,Z2054,(R u128 Z3310 128),Z908⟩⟩,⟨⟨(R u14 Z267 14),(R u57 Z1250 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3912⟩,⟨Z519,Z1562,(R u37 Z2714 37),Z4032⟩,⟨Z768,(R (R Z1839 u44 44) u164 164),(R u121 Z3037 121),Z4109⟩,⟨(R u84 Z999 84),(R (R (R u42 Z2142 42) u58 58) u170 170),Z3353,(R u84 Z999 84)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1076,(R (R Z2270 u106 106) u124 124),Z3545⟩,⟨(R u7 Z342 7),(R Z1338 u92 92),(R (R Z2565 u58 58) u178 178),Z3941⟩,⟨Z581,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2796,Z4054⟩,⟨(R u1 Z817 1),(R u101 (R Z1904 u69 69) 101),Z3158,Z4142⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1158 71),(R u42 Z2341 42),Z3689⟩,⟨(R u65 Z415 65),(R Z1392 u92 92),(R (R Z2618 u59 59) u179 179),Z3999⟩,⟨(R u14 Z653 14),(R u101 (R u65 Z1704 65) 101),(R u128 Z2902 128),Z4073⟩,⟨Z884,(R u37 (R u7 Z1974 7) 37),(R u128 Z3247 128),(R Z4163 u56 56)⟩⟩,⟨⟨(R Z164 u20 20),(R u84 Z1220 84),Z2394,Z3895⟩,⟨Z469,(R u94 Z1544 94),Z2676,Z4018⟩,⟨(R u71 Z733 71),Z1765,(R u121 Z2937 121),Z4094⟩,⟨(R Z938 u20 20),(R u57 (R u42 Z2067 42) 57),(R u128 (R Z3316 u124 124) 128),(R Z938 u20 20)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u121 Z1265 121),Z2483,Z3918⟩,⟨Z526,Z1569,Z2758,Z4036⟩,⟨(R u14 Z773 14),Z1855,(R u121 Z3041 121),Z4116⟩,⟨(R u84 Z1008 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3384,(R u84 Z1008 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1089,(R u37 Z2284 37),Z3610⟩,⟨(R u71 Z365 71),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2587,Z3946⟩,⟨(R Z593 u92 92),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2817,Z4059⟩,⟨(R u65 Z840 65),(R u37 Z1909 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4147⟩⟩,⟨⟨Z87,(R u71 Z1169 71),(R u14 Z2345 14),Z3756⟩,⟨Z443,(R (R Z1470 u30 30) u157 157),Z2640,Z4003⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),(R u42 Z1726 42),(R u57 Z2924 57),Z4078⟩,⟨(R u84 Z894 84),(R u101 (R u71 Z2000 71) 101),(R u128 Z3293 128),(R u84 Z894 84)⟩⟩,⟨⟨(R u84 Z183 84),(R u84 Z1227 84),Z2414,Z3903⟩,⟨Z493,Z1553,Z2685,Z4022⟩,⟨(R u71 Z745 71),Z1799,(R u121 Z2942 121),Z4100⟩,⟨(R u84 Z947 84),(R u57 Z2080 57),Z3321,(R u84 Z947 84)⟩⟩,⟨⟨(R u71 Z319 71),(R u121 Z1274 121),(R u57 Z2497 57),Z3925⟩,⟨Z538,Z1580,Z2771,Z4040⟩,⟨Z777,Z1869,(R u57 Z3110 57),Z4120⟩,⟨(R (R u84 Z1020 84) u92 92),Z2214,Z3390,(R (R u84 Z1020 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1129,Z2329,Z3641⟩,⟨(R u71 Z370 71),Z1379,Z2591,Z3950⟩,⟨(R Z598 u92 92),Z1659,(R Z2830 u56 56),Z4064⟩,⟨Z859,(R Z1931 u166 166),Z3225,Z4152⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1182,(R u14 Z2349 14),Z3820⟩,⟨(R u14 Z452 14),(R u94 Z1528 94),Z2645,Z4009⟩,⟨(R u7 Z707 7),(R u42 Z1732 42),(R u57 Z2928 57),Z4083⟩,⟨(R u84 Z903 84),Z2029,(R u128 Z3300 128),(R u84 Z903 84)⟩⟩,⟨⟨(R u84 Z187 84),(R u57 Z1242 57),Z2432,Z3907⟩,⟨Z509,Z1557,(R Z2694 u124 124),Z4027⟩,⟨Z758,Z1818,(R u121 Z2977 121),Z4104⟩,⟨Z958,(R u42 Z2135 42),Z3327,Z958⟩⟩,⟨⟨(R u71 Z328 71),Z1288,(R u121 Z2516 121),Z3929⟩,⟨Z557,Z1590,Z2780,Z4045⟩,⟨Z801,(R u101 Z1889 101),(R u57 Z3117 57),(R Z4124 u56 56)⟩,⟨Z1028,Z2219,Z3445,Z1028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1072 u69 69),Z2256,Z3503⟩,⟨(R u7 Z339 7),(R (R (R Z1313 u30 30) u58 58) u154 154),Z2541,Z3936⟩,⟨Z574,Z1603,Z2792,Z4051⟩,⟨(R Z810 u78 78),(R u101 Z1898 101),(R u121 Z3143 121),Z4131⟩⟩,⟨⟨(R u65 Z64 65),(R u7 Z1146 7),(R u42 (R u14 Z2336 14) 42),Z3665⟩,⟨(R u1 Z395 1),(R Z1389 u92 92),Z2613,(R Z3956 u56 56)⟩,⟨(R Z625 u5 5),(R u101 (R u65 Z1692 65) 101),Z2855,Z4069⟩,⟨Z881,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4158 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u84 Z1213 84),Z2388,Z3854⟩,⟨(R u42 (R u14 Z458 14) 42),(R u94 Z1537 94),(R u60 Z2655 60),Z4015⟩,⟨(R u7 Z722 7),(R Z1760 u106 106),(R u121 Z2933 121),Z4091⟩,⟨Z910,Z2055,(R u128 (R Z3311 u124 124) 128),Z910⟩⟩,⟨⟨(R Z270 u5 5),(R u57 Z1251 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3913⟩,⟨Z522,Z1563,(R u37 Z2716 37),Z4033⟩,⟨(R u14 Z770 14),(R (R Z1842 u44 44) u164 164),(R u121 Z3038 121),(R Z4110 u56 56)⟩,⟨(R u84 Z1000 84),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3359,(R u84 Z1000 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1080,(R (R Z2275 u106 106) u124 124),Z3547⟩,⟨(R u7 Z343 7),Z1341,(R (R Z2567 u58 58) u178 178),Z3942⟩,⟨Z583,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2797,Z4055⟩,⟨(R u1 Z823 1),(R u37 Z1906 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4143 u56 56)⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1161 71),(R u42 (R u14 Z2342 14) 42),Z3696⟩,⟨(R u65 Z422 65),Z1393,(R (R Z2619 u59 59) u179 179),Z4000⟩,⟨(R u14 Z663 14),Z1712,(R u128 Z2903 128),Z4074⟩,⟨(R Z887 u20 20),(R u101 (R u71 Z1988 71) 101),Z3253,(R Z4164 u56 56)⟩⟩,⟨⟨(R u84 Z179 84),(R u84 Z1221 84),Z2401,Z3896⟩,⟨Z480,(R u94 (R Z1547 u78 78) 94),(R u84 Z2677 84),Z4019⟩,⟨(R u71 Z736 71),Z1773,(R u121 Z2938 121),(R Z4095 u56 56)⟩,⟨(R Z940 u20 20),(R u57 (R u42 Z2070 42) 57),Z3317,(R Z940 u20 20)⟩⟩,⟨⟨(R u7 Z311 7),(R u121 Z1268 121),Z2488,Z3919⟩,⟨Z529,Z1571,Z2760,Z4037⟩,⟨(R u14 Z774 14),Z1866,(R Z3050 u124 124),Z4117⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3385,(R (R u84 Z1017 84) u92 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u94 Z1104 94),(R u37 Z2294 37),Z3613⟩,⟨(R u71 Z366 71),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2588,Z3947⟩,⟨(R Z595 u92 92),(R u128 (R u94 Z1636 94) 128),Z2821,Z4060⟩,⟨(R u65 Z843 65),(R u37 Z1910 37),(R u128 (R u94 Z3188 94) 128),Z4148⟩⟩,⟨⟨Z88,(R u71 Z1172 71),(R u42 Z2346 42),Z3757⟩,⟨(R u14 Z446 14),(R u94 Z1475 94),Z2642,Z4004⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),(R u42 Z1727 42),(R u57 Z2925 57),Z4079⟩,⟨Z899,Z2011,(R u128 Z3294 128),Z899⟩⟩,⟨⟨(R u84 Z184 84),Z1232,Z2415,Z3904⟩,⟨Z496,Z1554,(R u84 Z2686 84),Z4023⟩,⟨(R u71 Z746 71),Z1813,(R u121 Z2943 121),Z4101⟩,⟨(R u84 Z948 84),(R u121 Z2102 121),Z3322,(R u84 Z948 84)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1276 121),(R u57 Z2499 57),Z3926⟩,⟨Z541,Z1584,Z2772,Z4042⟩,⟨Z778,Z1870,(R u57 Z3111 57),Z4121⟩,⟨(R (R u84 Z1021 84) u92 92),Z2216,Z3424,(R (R u84 Z1021 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1132 7),(R u42 Z2330 42),Z3645⟩,⟨Z386,Z1381,Z2592,Z3952⟩,⟨Z599,(R u37 (R u1 Z1666 1) 37),Z2837,Z4065⟩,⟨Z864,(R u101 Z1932 101),Z3226,Z4153⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1184,Z2382,Z3821⟩,⟨(R u42 (R u14 Z453 14) 42),(R u94 Z1530 94),Z2646,Z4010⟩,⟨(R u7 Z710 7),Z1735,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4087⟩,⟨(R u84 Z904 84),(R Z2034 u56 56),(R u128 Z3304 128),(R u84 Z904 84)⟩⟩,⟨⟨Z189,(R u57 Z1244 57),Z2435,Z3908⟩,⟨Z512,Z1558,(R u37 Z2703 37),Z4028⟩,⟨(R u14 Z761 14),Z1819,(R u121 Z2979 121),Z4106⟩,⟨Z961,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3328,Z961⟩⟩,⟨⟨(R u71 Z330 71),Z1296,(R u121 Z2519 121),Z3930⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1591,Z2783,(R Z4046 u56 56)⟩,⟨Z802,(R u101 Z1891 101),(R u57 Z3118 57),(R Z4125 u56 56)⟩,⟨Z1032,Z2220,Z3446,Z1032⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
