import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 13422362631) (lf 548869) (lf 548869)) (lf 57727112241189) (lf 1941709) (lf 1007699)) (node (node (lf 918820095555379332) (lf 105565599039546) (lf 918820095555379332) (lf 918820095555379332)) (lf 3288719401) (lf 119311441764553) (lf 141304157438144)) (node (node (lf 1543675913) (lf 16912449615) (lf 1543675913) (lf 1543675913)) (lf 4094009373) (lf 6913040483) (lf 3244337)) (node (lf 87046201075363972919820304) (lf 55530236715013) (lf 136904835899593) (lf 3375457))) (node (node (node (lf 2483101701) (lf 2031751) (lf 2483101701) (lf 2483101701)) (lf 58826892337187) (lf 53331750363153) (lf 16577781975)) (node (node (lf 5435957257) (lf 12885549120) (lf 5435957257) (lf 5435957257)) (lf 106114751766673) (lf 2056411) (lf 3514795)) (node (node (lf 102815008792731) (lf 138553498501216) (lf 102815008792731) (lf 102815008792731)) (lf 1135012671898615964) (lf 59930430971941) (lf 3244349)) (node (lf 15235113123) (lf 7822338331541218279556) (lf 9224444023324234498218) (lf 3424615))) (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (lf 90673421238059478307602444) (lf 14698602707) (lf 1007675)) (node (node (lf 12013707411) (lf 1753283) (lf 12013707411) (lf 12013707411)) (lf 20804059158) (lf 16980287693) (lf 3375385)) (node (lf 6936696433977169445004) (lf 105565935485086) (lf 61029808365639) (lf 3260743)) (node (lf 6778298373) (lf 99135754527527676485877768) (lf 139104127639725) (lf 3359091))) (node (node (node (lf 79791760605864921497911300) (lf 16644374568) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243499) (lf 14564368533) (lf 17249050861)) (node (node (lf 1946329093) (lf 125357748158536) (lf 1946329093) (lf 1946329093)) (lf 9224218816401005428890) (lf 1843297) (lf 3178785)) (node (lf 8191210140627843104918) (lf 9445602264933595480224) (lf 7047274597) (lf 3342673)) (node (lf 3154452519) (lf 1925315) (lf 131407411994799) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 1695879) (lf 1106053) (lf 1106053)) (lf 10920940888539839889416) (lf 647239) (lf 2023651)) (node (node (lf 1433745) (lf 12482895930) (lf 1433745) (lf 1433745)) (lf 3288703017) (lf 136903762043081) (lf 3195139)) (node (node (lf 5972877321) (lf 125358553464916) (lf 5972877321) (lf 5972877321)) (lf 95509714830349899919622172) (lf 6913024035) (lf 3473717)) (node (lf 123705863938193) (lf 55531042021381) (lf 1049465172316979368) (lf 3490145))) (node (node (node (lf 4630814725) (lf 94568469331996) (lf 4630814725) (lf 4630814725)) (lf 10994736874783114616866) (lf 123709085556937) (lf 141303956185305)) (node (node (lf 82209907429036952849055752) (lf 123158187999296) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12550824083) (lf 15101288661) (lf 3211529)) (node (node (lf 120409073901723) (lf 16644882534) (lf 120409073901723) (lf 120409073901723)) (lf 4362592303) (lf 13134568226422340206628) (lf 3375425)) (node (lf 2751766563) (lf 12027628456416746422278) (lf 7315742765) (lf 3359083))) (node (node (node (lf 581639) (lf 102265856147496) (lf 581639) (lf 581639)) (lf 130304007577765) (lf 1744981) (lf 16980598971)) (node (node (lf 1220629) (lf 15302418532) (lf 1220629) (lf 1220629)) (lf 2031784) (lf 1135030266031145164) (lf 3490073)) (node (lf 6375612447) (lf 1441187619047702560) (lf 13208337187768711561254) (lf 3424585)) (node (lf 95119098552453) (lf 7969930299079227113608) (lf 139104127393965) (lf 3187075))) (node (node (node (lf 900799099506311300) (lf 11543273516) (lf 900799099506311300) (lf 900799099506311300)) (lf 12819243183) (lf 9076798002144061571270) (lf 8255299679)) (node (node (lf 117108525670547) (lf 14227767375) (lf 117108525670547) (lf 117108525670547)) (lf 35738222026797) (lf 12986944728738332016672) (lf 3375401)) (node (lf 4362346527) (lf 680003) (lf 7047274537) (lf 3375445)) (node (lf 6912598055) (lf 5436448837) (lf 7449976913) (lf 10469212167)))) (node (node (node (node (lf 1204359) (lf 1753223) (lf 1204359) (lf 1204359)) (lf 11879653543) (lf 1695943) (lf 2056403)) (node (node (lf 1695903) (lf 123157785346106) (lf 1695903) (lf 1695903)) (lf 3288670225) (lf 1008925627905638600) (lf 3285391)) (node (node (lf 1261056276323008520) (lf 15034138720) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 103916399599773) (lf 15369789603) (lf 3408183)) (node (lf 2617548835) (lf 125907840344261) (lf 109412288176133265261609002) (lf 3375461))) (node (node (node (lf 13221568645) (lf 13087506460) (lf 13221568645) (lf 13221568645)) (lf 102815948431523) (lf 1008921229322190992) (lf 1153058410315186392)) (node (node (lf 14027202705) (lf 138551351017536) (lf 14027202705) (lf 14027202705)) (lf 20670021668) (lf 14698586269) (lf 3211535)) (node (lf 10477894764999764770828) (lf 4228341791) (lf 130307766132901) (lf 3506497)) (node (lf 3020234789) (lf 8486430125394151096454) (lf 7315693613) (lf 3285391))) (node (node (node (lf 1630343) (lf 109962437656616) (lf 1630343) (lf 1630343)) (lf 8707709976289488486540) (lf 1531270608053633044) (lf 2072701)) (node (node (lf 46731190509587) (lf 2031811) (lf 46731190509587) (lf 46731190509587)) (lf 11585104751532957843482) (lf 1135030265628426396) (lf 3244315)) (node (lf 6375596055) (lf 12953575601) (lf 131407143526567) (lf 3162443)) (node (lf 774711505958748292) (lf 8560262142083443753096) (lf 1957999) (lf 3416479))) (node (node (node (lf 24740957888517) (lf 13892943916) (lf 24740957888517) (lf 24740957888517)) (lf 16040452267) (lf 9076798002144061472918) (lf 210014908956734)) (node (node (lf 1237015) (lf 15033172047) (lf 1237015) (lf 1237015)) (lf 8389107771) (lf 1585320401054597152) (lf 3506473)) (node (lf 4362346525) (lf 1728707) (lf 57731139051561) (lf 3490133)) (node (lf 127005338443943) (lf 7315496973) (lf 7449747505) (lf 11543085063)))) (node (node (node (node (lf 1597603) (lf 15301927012) (lf 1597603) (lf 1597603)) (lf 8560081976655523119240) (lf 53331750395977) (lf 1728691)) (node (node (lf 1140957193) (lf 138550948364346) (lf 1140957193) (lf 1140957193)) (lf 106114751783085) (lf 6376087579) (lf 3416479)) (node (node (lf 50029859659795) (lf 16913186940) (lf 50029859659795) (lf 50029859659795)) (lf 139101174472877) (lf 8634112179769926238370) (lf 3522871)) (node (lf 12013838499) (lf 125907571875973) (lf 15906726059) (lf 3506533))) (node (node (node (lf 11074183301) (lf 116558702215196) (lf 11074183301) (lf 11074183301)) (lf 1053937981860438178) (lf 12470404363979179180050) (lf 8389615707)) (node (node (lf 1812127763) (lf 1695939) (lf 1812127763) (lf 1812127763)) (lf 169328817504276) (lf 15101239453) (lf 3326223)) (node (lf 10805813403) (lf 516143) (lf 1062975421309026468) (lf 3195205)) (node (lf 6778331173) (lf 48933166948361) (lf 68726792429613) (lf 3457393))) (node (node (node (lf 2751602697) (lf 14362673192) (lf 2751602697) (lf 2751602697)) (lf 3288719399) (lf 14295916741) (lf 1711436586065690684)) (node (node (lf 5704491029) (lf 13893173320) (lf 5704491029) (lf 5704491029)) (lf 7010609527555859234970) (lf 12913153249393756454942) (lf 3490077)) (node (lf 12819095707) (lf 17248559293) (lf 9076843046387410583718) (lf 3293515)) (node (lf 1026915284316102788) (lf 1925325) (lf 7449927727) (lf 3539325))) (node (node (node (lf 9887797121270329483268) (lf 125355869110316) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8781505959783715651750) (lf 6510288981) (lf 141304224751809)) (node (node (lf 2080563219) (lf 15435874383) (lf 2080563219) (lf 2080563219)) (lf 4362575901) (lf 17248821465) (lf 3309867)) (node (lf 4362346513) (lf 55530505183301) (lf 128108608659625) (lf 3244383)) (node (lf 1035923583015338118) (lf 15906513101) (lf 1657385143260282928) (lf 12885426183))))) (node (node (node (node (node (lf 548883) (lf 13422878792) (lf 548883) (lf 548883)) (lf 57727112241161) (lf 1679501) (lf 811091)) (node (node (lf 9961593105864873607174) (lf 12482797626) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4362477615) (lf 136903762043093) (lf 141303889002688)) (node (node (lf 5972877333) (lf 16913129596) (lf 5972877333) (lf 5972877333)) (lf 8389107757) (lf 7181475939) (lf 3375413)) (node (lf 106113677910173) (lf 55531042086981) (lf 136904835899561) (lf 3408225))) (node (node (node (lf 4630585349) (lf 16912449543) (lf 4630585349) (lf 4630585349)) (lf 58827831877675) (lf 5436416017) (lf 17249018103)) (node (node (lf 3288604689) (lf 13893107776) (lf 3288604689) (lf 3288604689)) (lf 106114751733905) (lf 1794203) (lf 3547567)) (node (node (lf 102814874558611) (lf 126459138850916) (lf 102814874558611) (lf 102814874558611)) (lf 1564735) (lf 57731139018789) (lf 3277117)) (node (lf 8338730055520019054755) (lf 8412634141899923931268) (lf 1941613) (lf 3457383))) (node (node (node (lf 73735) (lf 16644276252) (lf 73735) (lf 73735)) (lf 97318390292645) (lf 14430134419) (lf 8255266875)) (node (node (lf 14161191059) (lf 15033172035) (lf 14161191059) (lf 14161191059)) (lf 170428463366166) (lf 14295867549) (lf 3408153)) (node (lf 1302559) (lf 1581121) (lf 61029808365607) (lf 3342663)) (node (lf 95119098552483) (lf 99135754527527676485861384) (lf 139104127590605) (lf 3391859))) (node (node (node (lf 110512261111941) (lf 138549740404776) (lf 110512261111941) (lf 110512261111941)) (lf 7449468971) (lf 14295802005) (lf 17249050813)) (node (node (lf 46731190509573) (lf 126457259802696) (lf 46731190509573) (lf 46731190509573)) (lf 9224227823600260169882) (lf 53332690018385) (lf 3211559)) (node (lf 1318945) (lf 1597507) (lf 57731273498697) (lf 3195219)) (node (lf 56628003282983) (lf 1925339) (lf 131407344877774) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 14227767303) (lf 1204357) (lf 1204357)) (lf 10920940892388331929608) (lf 778319) (lf 2023635)) (node (node (lf 1302663) (lf 13893058618) (lf 1302663) (lf 1302663)) (lf 4362477613) (lf 136904298930389) (lf 3227907)) (node (node (lf 1261056276323024916) (lf 126458065109076) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 106115557187757) (lf 106993846205060452603936802) (lf 3506485)) (node (lf 123708011454621) (lf 97926090784102505085681668) (lf 1117020816129196200) (lf 3514795))) (node (node (node (lf 78582687194285503361908741) (lf 102265050841116) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10994736881380318601250) (lf 123709085524113) (lf 17249018089)) (node (node (lf 11879456909) (lf 125357211287616) (lf 11879456909) (lf 11879456909)) (lf 102266595197074) (lf 16980386011) (lf 3178765)) (node (node (lf 120409073868947) (lf 138553901154406) (lf 120409073868947) (lf 120409073868947)) (lf 532543) (lf 13134550210374361710628) (lf 3408193)) (node (lf 55528088969251) (lf 12027736546106338197510) (lf 59930565189677) (lf 3391851))) (node (node (node (lf 1122439) (lf 105564391079976) (lf 1122439) (lf 1122439)) (lf 130303739076749) (lf 1531272257522516036) (lf 16846250171)) (node (node (lf 172051) (lf 15435874371) (lf 172051) (lf 172051)) (lf 1531963) (lf 1008926177527169180) (lf 3522841)) (node (lf 2080595991) (lf 11806208975238779502624) (lf 13208364209916567142438) (lf 3457353)) (node (lf 125905692598437) (lf 8560226109437932765320) (lf 1135037413930598604) (lf 3219847))) (node (node (node (lf 900812293645844612) (lf 13087637548) (lf 900812293645844612) (lf 900812293645844612)) (lf 16040468655) (lf 8191327264458147414166) (lf 7449862207)) (node (node (lf 117108525670533) (lf 14228774996) (lf 117108525670533) (lf 117108525670533)) (lf 35738222026781) (lf 1585320401457315872) (lf 3408169)) (node (lf 6509830175) (lf 811075) (lf 57731273269289) (lf 3391829)) (node (lf 88859811084653856798556166) (lf 7315529805) (lf 7449976881) (lf 10470088732)))) (node (node (node (node (lf 1335431) (lf 15033171975) (lf 1335431) (lf 1335431)) (lf 11342766217) (lf 1827023) (lf 2056371)) (node (node (lf 1695919) (lf 125356808634426) (lf 1695919) (lf 1695919)) (lf 4362477585) (lf 1117015867454554312) (lf 3293443)) (node (node (lf 32437673631771) (lf 15302574180) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021037) (lf 15772475619) (lf 3424567)) (node (lf 2885984291) (lf 112713432342661) (lf 16040960235) (lf 3391845))) (node (node (node (lf 10000375941) (lf 109961632350236) (lf 10000375941) (lf 10000375941)) (lf 129205167038635) (lf 1728595) (lf 2056315)) (node (node (lf 7674638256168252833928) (lf 13422362691) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 20670021652) (lf 16980336797) (lf 3244303)) (node (lf 10478020867438799962132) (lf 516155) (lf 1062977070778040516) (lf 3522881)) (node (lf 24741763391493) (lf 8486466157489704943750) (lf 8389501005) (lf 3375473))) (node (node (node (lf 1122313) (lf 11274936360) (lf 1122313) (lf 1122313)) (lf 8707709974640019669132) (lf 1531272257522401300) (lf 208915598884972)) (node (node (lf 5704425491) (lf 16912449603) (lf 5704425491) (lf 5704425491)) (lf 105015911276699) (lf 1826911) (lf 3277083)) (node (lf 6375858207) (lf 12953575585) (lf 9076870068535266394310) (lf 3195211)) (node (lf 1026915284316102818) (lf 12175328519692063703106) (lf 7449960551) (lf 3441021))) (node (node (node (lf 42333143932933) (lf 116559775957036) (lf 42333143932933) (lf 42333143932933)) (lf 12819226791) (lf 9076798001593970114710) (lf 210014103650366)) (node (node (lf 2080563219) (lf 15034081376) (lf 2080563219) (lf 2080563219)) (lf 33539064438813) (lf 15101321425) (lf 3522857)) (node (lf 6509830173) (lf 1859779) (lf 7047028777) (lf 3539285)) (node (lf 783718705347707014) (lf 12249124497688531337228) (lf 7047094321) (lf 11543830572)))) (node (node (node (node (lf 873787397950718084) (lf 15435874311) (lf 873787397950718084) (lf 873787397950718084)) (lf 32438747504683) (lf 5436448841) (lf 1126035161941164210)) (node (node (lf 5435957261) (lf 12885450816) (lf 5435957261) (lf 5435957261)) (lf 106114751783081) (lf 12765696389844703002650) (lf 3449251)) (node (node (lf 10404224882845128286226) (lf 125359358771296) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139101174472861) (lf 1876069) (lf 3359035)) (node (lf 15235063971) (lf 125908377247941) (lf 16846282987) (lf 3539301))) (node (node (node (lf 13221666949) (lf 14362574876) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 14430150867) (lf 8389615675)) (node (node (lf 10109185061857406386195) (lf 14227767363) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 4228177943) (lf 16980385997) (lf 3490065)) (node (lf 10537361557) (lf 516127) (lf 1062977070777794724) (lf 3227973)) (node (lf 55528088969221) (lf 99135754527527676485877828) (lf 59930162339885) (lf 3482023))) (node (node (node (lf 4899086345) (lf 123156577386536) (lf 4899086345) (lf 4899086345)) (lf 4228259887) (lf 14295916693) (lf 208915598770236)) (node (node (lf 172037) (lf 116561655005256) (lf 172037) (lf 172037)) (lf 9224227824150620029098) (lf 123710025195735) (lf 3359007)) (node (lf 14966579355) (lf 12953460897) (lf 9076870068535266164902) (lf 3342667)) (node (lf 1368103) (lf 1794255) (lf 909359) (lf 3359103))) (node (node (node (lf 95118293082253) (lf 126455380754476) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 5973385289) (lf 141304224555201)) (node (node (lf 86871553228934) (lf 15436734566) (lf 86871553228934) (lf 86871553228934)) (lf 8389140541) (lf 17248821457) (lf 3440941)) (node (lf 6509830161) (lf 42336097181701) (lf 136904835915977) (lf 3277151)) (node (lf 1384489) (lf 1679557) (lf 1657385142991847472) (lf 12886007872))))) (node (node (node (node (node (lf 548899) (lf 1695751) (lf 548899) (lf 548899)) (lf 10920688686960707141640) (lf 1695823) (lf 203417839222866)) (node (node (lf 1187975) (lf 13087752250) (lf 1187975) (lf 1187975)) (lf 35737416605737) (lf 123709622509769) (lf 3162371)) (node (node (lf 2214780937) (lf 14363033684) (lf 2214780937) (lf 2214780937)) (lf 8389107741) (lf 6778806307) (lf 3391797)) (node (lf 123708011454623) (lf 46734412128261) (lf 128108474212521) (lf 3440993))) (node (node (node (lf 2483200005) (lf 16912539772) (lf 2483200005) (lf 2483200005)) (lf 58827831894059) (lf 6510223377) (lf 16712130793)) (node (node (lf 5436088337) (lf 116561118134336) (lf 5436088337) (lf 5436088337)) (lf 864788446912512144) (lf 14967070931) (lf 3383707)) (node (node (lf 120409073885339) (lf 16644866148) (lf 120409073885339) (lf 120409073885339)) (lf 4362592315) (lf 59930162274341) (lf 3309885)) (node (lf 1351717) (lf 8412670172895966150788) (lf 7315742821) (lf 3506535))) (node (node (node (lf 188423) (lf 138548935098396) (lf 188423) (lf 188423)) (lf 130304007577771) (lf 14698569875) (lf 16980599019)) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (lf 16711688361) (lf 16980287645) (lf 3424537)) (node (lf 2214846487) (lf 35738356260897) (lf 13208364209916567371846) (lf 3375433)) (node (lf 125905424130211) (lf 128107668906183) (lf 139104127590573) (lf 3252619))) (node (node (node (lf 110512261177481) (lf 102266124582956) (lf 110512261177481) (lf 110512261177481)) (lf 7449468967) (lf 972894631594852500) (lf 16980484285)) (node (node (lf 5704491029) (lf 16644636744) (lf 5704491029) (lf 5704491029)) (lf 1548349) (lf 53332689952801) (lf 3227943)) (node (lf 2214846493) (lf 565315) (lf 57731273498665) (lf 3277139)) (node (lf 6912548903) (lf 1053962173398220994) (lf 131407344681134) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 14228185172) (lf 1335429) (lf 1335429)) (lf 10920940892388331913224) (lf 909391) (lf 2023603)) (node (node (lf 1433735) (lf 116560715481146) (lf 1433735) (lf 1433735)) (lf 3288702993) (lf 136903762026697) (lf 3252619)) (node (node (lf 1261056275651919880) (lf 16644735060) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 106115557187741) (lf 15504023779) (lf 3522869)) (node (lf 123708011454609) (lf 97926681079912863791333380) (lf 1925227) (lf 3539297))) (node (node (node (lf 10000343173) (lf 105563585773596) (lf 10000343173) (lf 10000343173)) (lf 102816082665643) (lf 1008921229322191048) (lf 17249018073)) (node (node (lf 11879456905) (lf 126456722931776) (lf 11879456905) (lf 11879456905)) (lf 4093943829) (lf 15101288605) (lf 3326221)) (node (node (lf 981871590655615122) (lf 16913465468) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362592303) (lf 13134568224772871192612) (lf 3440961)) (node (lf 3020202019) (lf 127008023060679) (lf 8389501029) (lf 3441003))) (node (node (node (lf 1237127) (lf 11274838056) (lf 1237127) (lf 1237127)) (lf 6936768500368374268044) (lf 1531272257522515988) (lf 16846119099)) (node (node (lf 5704425491) (lf 15436636262) (lf 5704425491) (lf 5704425491)) (lf 11585104751533025091626) (lf 1135030266031145116) (lf 3162395)) (node (lf 4228112411) (lf 1441187619047604256) (lf 131407277777095) (lf 3490121)) (node (lf 125905424130181) (lf 8560262138234951729288) (lf 1067481769849749676) (lf 3375485))) (node (node (node (lf 24740957921293) (lf 109962706092076) (lf 24740957921293) (lf 24740957921293)) (lf 11745452199) (lf 9076798002144061571222) (lf 210014909087838)) (node (node (lf 85771907383428) (lf 1753167) (lf 85771907383428) (lf 85771907383428)) (lf 4094124077) (lf 1585320401457250336) (lf 3424553)) (node (lf 53330676293663) (lf 1614019) (lf 7047258185) (lf 3424597)) (node (lf 96218610196643) (lf 5436448781) (lf 7449944145) (lf 11274616839)))) (node (node (node (node (lf 1335443) (lf 15033491552) (lf 1335443) (lf 1335443)) (lf 11342749833) (lf 1958095) (lf 1859795)) (node (node (lf 927837191354318982) (lf 126456320278586) (lf 927837191354318982) (lf 927837191354318982)) (lf 91880723694654925561987088) (lf 1794139) (lf 3326211)) (node (node (lf 32437539397651) (lf 15436791910) (lf 32437539397651) (lf 32437539397651)) (lf 139100906021021) (lf 15504007331) (lf 3473719)) (node (lf 2886000675) (lf 125908377215173) (lf 15906726115) (lf 3424613))) (node (node (node (lf 11074117765) (lf 10469629980) (lf 11074117765) (lf 11074117765)) (lf 102816082649251) (lf 6107603027) (lf 1024123)) (node (node (lf 1204243) (lf 13423370312) (lf 1204243) (lf 1204243)) (lf 20669825044) (lf 15101239501) (lf 3260687)) (node (lf 10478020867438799912972) (lf 4228341807) (lf 1062977070778040484) (lf 3547567)) (node (lf 55528357437477) (lf 1646665) (lf 8389500973) (lf 3408241))) (node (node (node (lf 2751537157) (lf 13892911144) (lf 2751537157) (lf 2751537157)) (lf 8707709976289488437388) (lf 14564368595) (lf 1711436586065690684)) (node (node (lf 1946329093) (lf 16913031292) (lf 1946329093) (lf 1946329093)) (lf 138001528610971) (lf 6510338139) (lf 3375389)) (node (lf 86441664369572614550798358) (lf 17248559295) (lf 9076870068535266394278) (lf 3244363)) (node (lf 1026913085091496068) (lf 1695949) (lf 909419) (lf 3473789))) (node (node (node (lf 42334217805837) (lf 14362705964) (lf 42334217805837) (lf 42334217805837)) (lf 16040452263) (lf 1777753) (lf 1720442135247568958)) (node (node (lf 188435) (lf 15301640271) (lf 188435) (lf 188435)) (lf 68723570860077) (lf 17248821471) (lf 3195179)) (node (lf 53328528777233) (lf 1613893) (lf 136904835916005) (lf 3359067)) (node (lf 1035920284480454790) (lf 14027432133) (lf 1657385143260479568) (lf 12482723847)))) (node (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (lf 58827026571307) (lf 6510223437) (lf 16712130791)) (node (node (lf 2214731785) (lf 13087801408) (lf 2214731785) (lf 2214731785)) (lf 106114751766697) (lf 1827035) (lf 3457285)) (node (node (lf 10404368998033204142098) (lf 126458870415456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100905906333) (lf 57731139264581) (lf 3440955)) (node (lf 11476983971) (lf 125907840311429) (lf 16040943787) (lf 3359079))) (node (node (node (lf 13221798021) (lf 123155772080156) (lf 13221798021) (lf 13221798021)) (lf 59927477755949) (lf 14698586323) (lf 1007723)) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (lf 20804255782) (lf 15101173917) (lf 3358995)) (node (lf 10537361549) (lf 106115691405487) (lf 1892455) (lf 3211591)) (node (lf 3020201989) (lf 99135754491495030974873608) (lf 139104127639781) (lf 3506545))) (node (node (node (lf 40134926016521) (lf 125355600674856) (lf 40134926016521) (lf 40134926016521)) (lf 7449485359) (lf 117112149942421) (lf 17249050875)) (node (node (lf 5704425477) (lf 14362935368) (lf 5704425477) (lf 5704425477)) (lf 9224227824150620029082) (lf 123710025162911) (lf 3440927)) (node (lf 14966579351) (lf 17248559281) (lf 9076870067985174806694) (lf 3539277)) (node (lf 2751782947) (lf 1925327) (lf 7449960551) (lf 3383707))) (node (node (node (lf 95118293049477) (lf 16644407340) (lf 95118293049477) (lf 95118293049477)) (lf 26941189365801) (lf 6510288969) (lf 141303956119745)) (node (node (lf 117657878806662) (lf 2031695) (lf 117657878806662) (lf 117657878806662)) (lf 35738221912093) (lf 9445746397715736690848) (lf 3457325)) (node (lf 6510092321) (lf 55531042054213) (lf 136904835915945) (lf 3318163)) (node (lf 26940786663461) (lf 15906480325) (lf 1657384043480219696) (lf 1105987))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1105999) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331929636) (lf 663631) (lf 2056439)) (node (node (lf 1302673) (lf 109963645616186) (lf 1302673) (lf 1302673)) (lf 26941055115281) (lf 136904298930391) (lf 3187075)) (node (node (lf 5972959255) (lf 123159530176596) (lf 5972959255) (lf 5972959255)) (lf 68723570745373) (lf 7181492323) (lf 3424565)) (node (lf 106113677893777) (lf 55530505150469) (lf 136904835670185) (lf 3473761))) (node (node (node (lf 4630683653) (lf 92369446043676) (lf 4630683653) (lf 4630683653)) (lf 10994520702001000833058) (lf 101553310987325458780586000) (lf 16712130777)) (node (node (lf 5436219409) (lf 14362869824) (lf 5436219409) (lf 5436219409)) (lf 12550824099) (lf 14967070875) (lf 3178761)) (node (node (lf 102815008776339) (lf 138553766936676) (lf 102815008776339) (lf 102815008776339)) (lf 4362592315) (lf 13134568226422340206660) (lf 3350935)) (node (lf 24741763391523) (lf 1630279) (lf 8389501035) (lf 3539303))) (node (node (node (lf 319495) (lf 94569274638376) (lf 319495) (lf 319495)) (lf 130303739125925) (lf 8043744303020015894674) (lf 16980599003)) (node (node (lf 12013723795) (lf 15301640259) (lf 12013723795) (lf 12013723795)) (lf 1573032) (lf 16980222109) (lf 3473689)) (node (lf 4228128799) (lf 1441187619047702576) (lf 13208364209916567371814) (lf 3408201)) (node (lf 125905692565667) (lf 8560262142083443769540) (lf 130307497500845) (lf 3449251))) (node (node (node (lf 756683911430455428) (lf 105564659515436) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702695) (lf 119311441748167) (lf 1153060609606910140)) (node (node (lf 5704425477) (lf 138551887888456) (lf 5704425477) (lf 5704425477)) (lf 4362575931) (lf 1585320401457315920) (lf 3260711)) (node (lf 35736342749213) (lf 581699) (lf 7047274569) (lf 3342675)) (node (lf 6912532515) (lf 1679437) (lf 131407076245678) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 1753095) (lf 1597573) (lf 1597573)) (lf 11342766245) (lf 1712335) (lf 2056419)) (node (node (lf 1433759) (lf 14362820666) (lf 1433759) (lf 1433759)) (lf 4362477609) (lf 136904298930377) (lf 3260675)) (node (node (lf 1261056276323024904) (lf 138552693194836) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 139101174472891) (lf 15772459235) (lf 3359031)) (node (lf 1335331) (lf 117111747322053) (lf 7449960491) (lf 3342691))) (node (node (node (lf 11074084997) (lf 10469531676) (lf 11074084997) (lf 11074084997)) (lf 129204361732267) (lf 941365585509941392) (lf 16712016089)) (node (node (lf 14026940553) (lf 16644571200) (lf 14026940553) (lf 14026940553)) (lf 169328817504276) (lf 16980336853) (lf 3162383)) (node (lf 1286173) (lf 4228341807) (lf 13134568226422339960868) (lf 3473729)) (node (lf 6778298403) (lf 7896134315035445444742) (lf 7315693645) (lf 3457387))) (node (node (node (lf 1368199) (lf 13087604776) (lf 1368199) (lf 1368199)) (lf 8707709976289488486564) (lf 12544182333624451366932) (lf 1135045110511911098)) (node (node (lf 1946329107) (lf 2031683) (lf 1946329107) (lf 1946329107)) (lf 11585104751533025091610) (lf 1135030266031079580) (lf 3195163)) (node (lf 4228112407) (lf 1441187618913386528) (lf 128108608413863) (lf 3539273)) (node (lf 125905692565637) (lf 8560262142083443769480) (lf 1135037413930401964) (lf 3391869))) (node (node (node (lf 42334217707533) (lf 11543371820) (lf 42334217707533) (lf 42334217707533)) (lf 12819226795) (lf 9076770979996205891734) (lf 210014909087806)) (node (node (lf 116558232961156) (lf 1753295) (lf 116558232961156) (lf 116558232961156)) (lf 4094124061) (lf 12986944728738332016672) (lf 3457321)) (node (lf 2214830097) (lf 1630403) (lf 7047258153) (lf 3473749)) (node (lf 127004935774371) (lf 5167947789) (lf 7449944113) (lf 11275395112)))) (node (node (node (node (lf 1597587) (lf 15301640199) (lf 1597587) (lf 1597587)) (lf 15637749925) (lf 1712209) (lf 1859763)) (node (node (lf 1187857) (lf 16644522042) (lf 1187857) (lf 1187857)) (lf 97318524526761) (lf 6376087635) (lf 3350935)) (node (node (lf 50031738724379) (lf 2031830) (lf 50031738724379) (lf 50031738724379)) (lf 106115557073053) (lf 15772442787) (lf 3506487)) (node (lf 11208532131) (lf 117111478853765) (lf 16846266603) (lf 3457381))) (node (node (node (lf 13221601413) (lf 13892812828) (lf 13221601413) (lf 13221601413)) (lf 129205167022243) (lf 5704933395) (lf 8389615723)) (node (node (lf 1543675923) (lf 1695811) (lf 1543675923) (lf 1543675923)) (lf 169328817504276) (lf 16980386005) (lf 3293455)) (node (lf 88521223397517) (lf 4228341791) (lf 1044961022799544484) (lf 3178821)) (node (lf 2751766533) (lf 40136939708425) (lf 7315497005) (lf 3441009))) (node (node (node (lf 4899020805) (lf 116559507521576) (lf 4899020805) (lf 4899020805)) (lf 1433647) (lf 119311307530437) (lf 208915598884924)) (node (node (lf 237589) (lf 13422420040) (lf 237589) (lf 237589)) (lf 138001260044443) (lf 6510338079) (lf 3391773)) (node (lf 10671579287) (lf 12953559201) (lf 8781695141208057757862) (lf 3260747)) (node (lf 1026915284114751620) (lf 1794253) (lf 909415) (lf 3506557))) (node (node (node (lf 9887797112474236461060) (lf 123156845821996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040583343) (lf 53332287332425) (lf 141304224751841)) (node (node (lf 253975) (lf 15302516836) (lf 253975) (lf 253975)) (lf 4362575917) (lf 141302345490641) (lf 3244331)) (node (lf 53330676293661) (lf 46734412161093) (lf 128108608659657) (lf 3211615)) (node (lf 1035923583082487942) (lf 1712333) (lf 1657385143260479536) (lf 12483354682)))) (node (node (node (node (lf 872488965) (lf 2031623) (lf 872488965) (lf 872488965)) (lf 32438613270563) (lf 6510223433) (lf 16712130775)) (node (node (lf 3288473609) (lf 109964048269376) (lf 3288473609) (lf 3288473609)) (lf 97318390276241) (lf 1794259) (lf 3482023)) (node (node (lf 10404369013426501148690) (lf 16644833376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 864795044787617948) (lf 59930430971973) (lf 3178813)) (node (lf 12013854883) (lf 125908377182341) (lf 15772442795) (lf 3408231))) (node (node (node (lf 7231862348606289805445) (lf 125354795368476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 90673421238059478307651620) (lf 14295916691) (lf 1007707)) (node (node (lf 10403094675) (lf 1753155) (lf 10403094675) (lf 10403094675)) (lf 20804255766) (lf 16980385949) (lf 3490067)) (node (lf 10805813389) (lf 106115691405471) (lf 61029942616103) (lf 3227975)) (node (lf 6778363941) (lf 99135754527523827993837576) (lf 130307900350637) (lf 3539313))) (node (node (node (lf 4899282953) (lf 126455112319016) (lf 4899282953) (lf 4899282953)) (lf 3154468903) (lf 14564368581) (lf 16980599021)) (node (node (lf 696341) (lf 123158724870216) (lf 696341) (lf 696341)) (lf 9224227824150619963546) (lf 1008928926708908190) (lf 3522847)) (node (lf 14966841503) (lf 17248559265) (lf 1908841) (lf 3178833)) (node (lf 56627600613411) (lf 1794243) (lf 7449927727) (lf 3408255))) (node (node (node (lf 112711552966797) (lf 138550008840236) (lf 112711552966797) (lf 112711552966797)) (lf 3288719405) (lf 123709622509781) (lf 141304157634784)) (node (node (lf 2214780949) (lf 2031823) (lf 2214780949) (lf 2214780949)) (lf 68723839311917) (lf 1859683) (lf 3178801)) (node (lf 53330676293649) (lf 46734143692805) (lf 128108608430249) (lf 3342687)) (node (lf 22542605918217) (lf 13758931085) (lf 1007715) (lf 1597575))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9256dc32306c12b6607882c095af0eb42344ad5856a1bbc1034ad38b4614ea568c6350e0d2a3e1868a8e959f127c24e8468959b0fec1fb83c6959706fc0d8885c85370a8c14d4ac987c61322563c41f0bf913462868552899b13441eb84cc958b1c1c1594ac381e211b2510c7f701291c1e3838a210cad2b0607884d308d92afe2ce8238957b073429a4abb838608c41264ab98462068a55bc6350ce11a163e48685000d1cee3e2873a956b09642fb4ab381ea0432558c6350ca528de30883710cce127c51b4aaf88de11c422084de955b121c2364aab85662aa64bb844c8eb71d6c1e94aa788f2037c5524a6f8a02159451e8a6f0a512a96088897905652a8e17382b2954310841e049e985e227a254fc78509e12a762b3837f153615242a281e70ba624f254dc5070a1224f254cc60108992a5e07b80f512952a560dc82b494db0bc4159476b8ed60efc3e8874693ab0df453646ef93aa1bba549c48908d92a464cf85fc951f0cfc09082d8951b160c29b4a8b85420a6404a46ff852a1bfc0414a8982e62a12543c7970a4d27860b984f08f2f27843cb46c58d8a1f1c3c28a8588fa29ca52dc47d14b52a0e2d686548d971f1c36246a38d461b2a358c6b101052a064bc811094ff14042a24a7d8e5a1c4c49a4a7b8af618c234fc69f0ddd29e6041875f0f921aba376c7c70dd929de06c8a5a94eb269c278494d929a1d22539c41f09e129c61758a708eab1d541e94a7182e20d224d2c9a514c529be3c986ea94db14042934a6b86fa15b42974a6988f205f40854a6781ca298a532c52b0c06113a531c47706fa114a52dc17314b529862478a5f8b0218c252ec47b14b7017c0884a598af214d252bc0df089d29562e185348eaf0e6c29c41b383660832348c3d30d221d5a529c07f04a91b263c586c89283143c4a04a51873214da527c94d0d891a6e38387090d361a7c3e98797147d2936176896e94970c4c1198252949315cc20f83c0948f143431083ad0aee1562522c61d0af62872521c55f0a4e14bc28081bf037221ec2be88469483011402382c0947f14a42ff8654947b15940f2820693570bdc4d54a3b83ca15ac10441d981be0ae20e9c1d3001a076251cc303056128de200859907c928d628683950aee14da519c1cd073e14da518c4db088211a2517c32b068d28b64b08a228fb71f6c3ee87029457253c3e647518a1e14ca343c6870ea20f4a514c2e70561289e2808528944b10942fe4a238c6a1952510c7c70fa5287e2c985e504ee09c416d4a1d875a27b430a855894370cac49a4a19813e02741a64a1782b6129c26f4a15877e02841dd4a1381be0aca508c6410599283e4a382b0941b1f4c3b6c7c70ed9282e19982be94130e542994a078bae17d23a9c3ad08e51b663a983d28d431a8436c4a0584620b824ebc33d13ad280e14b809494030bdc17388649367265c3e6479d93661e724ffc977089d27f617b82fb10fd27ee15482a7003527e64e4834e93ef175c2a349f58a1a14ca4f9c5c50a691b5e3e886d693e30d3c157c2af0e5527be4e983cd079e0e4421847418f621d024f6c3ad0c4211ba4f5c6350b7219524f4c63b0cad279e30e861f07650e3e1c783f493cb182429a49e38c0e0b724f0c7bb0fa9277e1ca853693bb070c14b81ed04310e3e1e783cd071e10c24edc36d06de0f324ecc9470a55275e19f809493ab1a7c38449d3881e10441e746fd8f761bf214dc29b012927462fe852f139f1ed43c9c7d10f250fd61e783cd07ea0e924e6c6350cdd1b3e3e586ce934b13c44d2876a9397171433349c9926e1caa37ac7cb0de91a663c986990f6a17f245ec8bd0035271e40688eb01291e563e38794910b22143fb801a8a87150c33746e78f621b9a4e2c61d0aea18c24e1c66d1383265c3c049bf81e226bc16049bd8b8626ee1fd85389373185c29b49b7929e1ba24dac15b025926ce3ee87b293630ccc33849af82161c3e38787dd0d8126b604183d30d621f2c3a946a58d4a1c3a22bc61508ae14da352c6a50e520d224d5c32b12a7254c1a349a98c5a11924d3c7310f131e2c3c447cf8f9e26963e88782934710ec23749a186560d224cfc95b0f6926764cb87b2933719bc4c0c9810fb51e863e387a08e331a8c38c49998b0614d24cbc7dd0fb526563d087c70fc1264e324861a932314342bc8554818b055c06280fa931f175c2fb470582e20d3a157c6990e0a0aba4c6c4d30cd9262e21d846c93131f84389c7c70e25261e21e861a930b07942a3498382fa0d324c0c7dd0e5125fe351870c92fb10ec234497b821a25e638287d10d8525de3b8870a8f831f0430249758106018435787c90d4d25ce03d82548d731d0c34bc0830d2e1ae24b8c07b012925be0d882b092db0c0c4b5c1bf056125a60ce81f892cf06e415849658cb2258e159896192761f4a3b8c6a10ee1257e1a4895d8e56256e3e887ce888b111430d49598a0206d40f285290a8e255e3c889558fba1e724a9c2bd12a31ca44a7c7dd0e1d25363e3872c9297001c04186890f961ac2346c0070d171a3434549498a52251e38489458f761e5a399c6a30e65250e3e8876a928312ac25d83e4927f0e0c49ec00707a61a2c3e2875492771a6c38349398c76195249bc7d10e091bfe35787c90dfd0f861f0801a926b079415e493383d217642a34931883a13c2497c28b068d) (ReplayFast.packedGroup 6 0x824524816b03c20baa5b8c48914bd2dbe2b8837d14c92c760078b1c96db11d423d86310af6221a587c00f161d2dae40482b485a3020c16f86f90da608a408e82d096d3135426b89ac96cf01640bd811096cb017c2b9820c96c704440858059152d2d8602a8208817710dc07a80ba850f0a1c036824096bf0dfc0154b2b801e2caa5aec43708992d6e244889e96b3006400b800f0f152d5e379874e96ab2cf40884b53967a29225a8c1e10bb62d3e15e89890cdd2d362438630969724dc3958a2e96931cac4d04b4786860b1a5a2c57b168712243184b419242121c48c4b3f89c21a0259ec6df0d8d2cee20e89ac9673134c1d3846a966f104c208846911dd2cd62c78b33800e1be41144b318c3a29ea597c489111d2cb60be8b209657005c00c875c96531e245904b27875a154c592c61508d12c8e15e82bf1182223a590c47914e52a7e0b98479153e29da58fc9b7040d2c661998b1914152c7600c801711092c6e02f8a488ecf006400b876696332c2415e4b1780be11f452447c380321f0a58ac4d513592c260f08b0896271dec26c4b11865e22f2587c019002e1e8a586c6790cee22a2585c21b12952c260ee8a96960f175c2d8895895db06d45134aad86fe114a54fc41f0d962a7a527c10d0d82253c50549fb851217f24f7c5fd13c71bb43db427d952e078413e820a92d307740d3820885d7102435c83aa85d30bac41482e91055235630e861f122923462ba850d119b14dc29a83fd07410bae17582fd10c9232610f8a10918b293c08848c181e2076c52248bd83c20af245cc853109a252a45ac31100f6093244ec23115f60062435c2a915da005a427c2a915be130c09180170c960b72418c2a1085602ca406c2bf0566202649b87108fff11ac236862107611fce287861a8fa30aa415383de8f8f19343e382dc85330c2c14c82a10fa11fae30689e28fbb16b442e47d193ae025409082d88f970a9c17047c9904e06e441f45578aae18242ad47c782560f7a3e2c8eb046208cc00787c3802e1eba393c22d04621c9c04a47bb806e02023dcc8a30466003c45182310466005c3c5438f93de0e3a3d8c31113f5006e40a801a8f5320943d447a390421e8a3c5c7fb0f151ebe40688bc8efb20443be4775903a1dd23b3c7eb0ecd1d9640c87648ec71fbc3b1475d8fe61d7239fc8030e7d0f9640483e486df01441b743638ffa0d8a3d6c277153910be208842e8f57013c4b443b388220eca1d7c411075d0ec620883b08e4f202439343ab88120eaa1d4c40907510eae1b383aa87530d9c1d443e58ffe0f9200cc01907c9003e00783e4802f005c1f2401b918a006a3d4c8d500351e8e468801a8f17227400d477d9182006a3bac8cd00351d9e418801a8ecb232400d4763909e006a3aec86b00351cfe45a801a8e4f22e400d43df87be006a1b7c36f00350d8e1b1801a86e30dc400d436d86da006a1b9c37300351a5639386948d5b1c9c35643d38efa0f4a041c77d0105001e3be80068d1f1ec434746e58f8a1b9239cc7c50e7d1aee3e586ba8db31f2c36c46898f961a2239ac7cb0e711a763e4869c8d9b1f2436641558e6a0552379c7350de51d263e387488c0b1f4430246bf8fa21afa357c78b0d5d02a63c580a88e9b1e2c3a646db8f761b6a015c7bb00551d663dd87b88e971eec3d146df8f761d2a36ec7dd0db9126e3ee849a8d671f7435940bb8fba02ea302c7c30c0916463d685908dbb1ea42c846db8f5e164235fc7ab0b21126e3ba849a88731d9c21c46bd8eca10e235dc76308710fce3ae83f287a71d641e941558dbe055235bc6dd02a91ace36d815481771af405d46af8d7e02ea054c6bb0151020e35b80828d3b1abc04146938d66020a015c69d0055001e34980068d1f1a3c00346958d2a001a54ec5930bc9276e1bb8a9c871f276c1c749fb87be27ea54bc045152d2a6e1b58a9a94ef11dc53b4a1f882a287a1fac9db07e925662b2895892eb010c4ba494186e6250250ec6211439292e30f8aac948b122452249e78b82292a0f5c04703d510e61b48438871b0d941c644d9881613621c5c365071501860218060875701241d543a980920ea2213c407084d10be1b789e687430db41d040678096019a034c04b00d1103e207842e8863103c218442d881e10b207dc04d01f525a6136896883ef013c0fb41f3809e07ca0fcc04f03f1137e20984de888f0dc422343a386da0e8a2f1c4150bc5179620a85e48bcf10542f3451986e614621d9c36f07650ebe1b783ae83eb013c0fa43b186de0ec207ec04d01f901ae025806a957f09c455f4a178826285a062c04d01892c162eb8b038a02151a580c621075a154a16fc2df01051a26344800695ff0794104471b8fba1c6a3e0c29f01291e3e3ee87c08a17001c28586950e4e1e3a57ec23105b52bee32582da8d170474003868b0da12be623686150aa92bde3368af589a611a2579c40108060942578c961057128864458a2095df0c44576c64b04660b6a575c89f075a22b20cfc19f0c352ba618282f110551b8604186af0f921b82573c1cb0a752b1618280e515892b960f284718bae152a235c46b0c1611c235ac6350cad184e31083ad08e10b7e3d886b485b30b7c30982d895c706e443c4ae1880213224fdc4a315be050403e89fa95bf128425182dc95bb18d4562470d8e6a1c3415943a586da)) (q (ReplayFast.packedGroup 6 0x218c2c3857d0b06239c49583b1124e11ec1be8919090e187c2eb8c6709a631a423780f1058a22c417c832b101931a6219844f058a1da44588997065619ca633c61f090e11a4235843301e2113c16287691162253c632c32b057d318649b8a12989b0794195834d0a8e1d2c3974c1b89d2209463089270aea160447383b118361b243b8805f08f6036408680f11232121c30f846f0866113260dcc61124e160447385751256157c38b86f100be24044698823189a0a4414081e5058228ec07b80f5036e306a630c0d90abe3184495857b11ce11ec1be8b2983722ca43018c6393fe0ad2630c0d90abe14040f28c5f93ee1e9c62ec97f1529316e54b82c098b325544fb4ba78bae151c3d3871905812e661d487390ea92ca60dc8ba68d73151c2a281e30d7126fe364878902162b0427544e9924213a449385810b06239c54f886289d3036449081730c5e11e42af8901104613a44318b9911ce15ec495850103ca31645c58433123226fc30f81e50a0211bc23683a709a6152459487a498b307943b4877312aa1a8c499854902162fbc07b86b98d720ea2274c479104a161c2be88e70762107c53187730eda1a8c3c2810b09d203c4269846b1231315e0f289350a9630963a5871481ab015406a81108b5716ac6124c55846e068a629c3950a6e314630a8464985b107c23d805f0b5a30b41be85ff0a4e2e6c1e14c4f9446267c2fb4c4d80be07941054c4b8d961e12624c96f0362311e384869f1475311632a899f0be9310e2d681b91883195461fc961056130f623b8453176a0ddc4d64c3b85e2284c61cc96113d130de30e85590aa630d613a81f2969b187c5a64c3386fa15c429386030895298633e8a609387270c27340a58ae614f45c485a30149309e23c8c270ca51dae23d836706d20d943b58a5698631b7c3b74705851e1c12617c479084a05ec27840a588f6017c20f86530fa61f543eb87490eb21e245908a490bfa02940b5828105d530b623c85ad0ade017c1be8c2c978b107c2b986530fa61f543eb87490eb21e2452485fd0bea139c14082910bae2f12616c41f1857194c1e187490fa530a623c844c86630ccc49a8989170d0cbe198832f0d25309e3e9876d08a525ce1508972984b140c5cb483180f620c2611c4d3156d30860a2810c95b709ec56d4bfb81ee2fea60fc7550a0a1a325e4c6d917d22f244d64c1d829203dc0854c1b8d6206a43444c19866619ba60bc16b01ee043a60ac5d50cdd304e2d98652814b0a4405285fc9823101c20584e6981f2974088845300aa0e323afc75f084d3036203840d0be92f962828be4981714342bb853498132e8c5ea89ac980f016c08847538c421d4a602c5d30a8906ce02a81b2834f069c0ee820698070af458482be980305e43494bff8a220dca5fec5110a712f865f0855497f70cc415f4bc1976e2f042d786d897f316bc2d285250eb61a545fbc437019a113a53cc5f70bfa099453c842697eb240c00c800f002e1ea25f9c17d06911f0e47587c297e319143238b5897df01640b7811097db0a24147886697d72fa454b86b109ae05ac35b4be986760ce43584be785ca0c640ec81b110c92f960d5852897c705d42784be183b606941034bdf82ee0d225eec2070042082a5edc5090a912f66203840d0bf51c961b883730c35001e003872497af101c20584ee8dc71a243714bd586d20d942274bd38c4215dc5bf4aa381be2a8a5e6c17b17991b863588b5d0d1105260a381490ce10606370818097a31034205866c979f0da41b5878e979b0164148842501510cde32084d7066d2f2e32083351793176c3374bc1976e14bc1c186d88dcf21545e043258ba2155208ec641064a0d24394894f0e36265c50582bd14220b3c5df86710cde03d407b8265032a126408e81eb0dce1b4a5e3c0df174b0b9c5d24bc589ae0baa5e1c5af0ea92f060078019002e1d8a5dfc327170d2dbe06f81b916dd2e3e0b9841f171d2ef62b98ac69777175c3364bb989de17c43394bb78b4a140c2944bb5886a11325d9c5fb09ca19ca5d8c5d50b4a17da19bc3370ce12ebe1c885770a652eb6294820709fe076c2aa499d933a17da5d5c2770bc92ea602981108f87003c3e14421884224225d3c52b0f361abe4bf82b481e706c40ec87090dfa1c2c1438241047e01d403880df043e086c11187550eb61a3434b8437022a03cc3574b5991462d625b7c47b16dd2e9655189370e560c9c1a44767801e1d9a571c1b115c52e8e022804302192e8639c83a9056a15145cfc74b0e112e7628085650a512e6606c8b9914ed2e6e3c9874697331b0c4a18a62972f06d42944b9582fa05c441e4b2d851e05f4596834c9727187c5a24b298f1213aa3dec41f0bf62ca43de4b91939e17da5c7cb7b0bf52e363c487bc971711e406c844c971314342ba8534970f19045ba4b2d8e621e245964b858aa615645c1c2750bc92e06103820d03b6014c2ac83cd09fe0dd42954b7f875a1434523855304ea17940f98593032e14d25bec2e7051e2df24e8c2890b62107c4e84b7d945224dc3958327068d26061a3898116e91086286857513e51066210841916d12dee3de8b798f1213c25bbc50d0dbe1d642fe85fb0b461744299855306ea0e9c1dd4b758bae19ba5b9c0df056a1c2434f805f1476037c15a870b0e121b243a6869f08f22d9c02f857314ba) (ReplayFast.packedGroup 6 0x313631f866c9677109459d4c1b84f617ea5cec6030a592de606b8a5a96df06e45ce4b43807a0e824fcc2e911222d0c443841f000e22040be847d16de27e44468a1316f21c2a4fcc00711023134145886513f2212417488911686221c23e888f02fa107c65587f7090631e4318831d0afa20ac1d880d7134603c460d4b6f800e220417282f9140220ac64e85c116dd3136003888105d222445a1888708fa05f420f832b14eb29d41a64b8d869a254415f4b4393f221242c38b4293f30ba4448800711020a3c5c682e513f22234626882b063a21945a5896e98ff107c2b985fa989b05dc072834f1867272415949f9971a0b940038881051e0ba44488c4d112630cc18e882b12ce05dc4fc4c3390ca16c46194c4d971a0b940038881051e0ba44488c4d063a20ac0bb834f0e521cac4a789370562328c50d8894989b2e3400384c5063d2e36003888105d222445c6888d18f232642d18c33112612bc63f4c3390ca0a3c2b781b5160e225453d8887083e17f43df86f3190529ee30e848d14f52e36003888105d2224465d8b8d110e321c4158177186617144498b430af622542808c4c98672e344438c33112616045a14c338a3630ca643cb8d110e32ec65b8893190e30cc5b7c88b0b922dba619cb8d110e30cc4494c878b8230ce4328b07190e22525c6ccbb0b46001c440828f05d2224420f8573171a11dc2fe882b0f6a32dc4a187931866224a65dc449000e220414782e911221fd444188890cce327430386330c8e20ac265832b02ee0f9c1a687290e62253c4cb8789143619bc3388895111e17542ed8b69168a1094443847709e1001e0038be699731e543db8a06993b222c33384b3098e32724d2c47d083e03640b989a4996f222c25984c718fe2c743228666800f001c38fc0d701be20ac262888c800f001c2af82e9112232cc44a81e50e3e221c2c088930a02317a38fc2e91122001c659889503ca157c33c83430ca21fd4441888900be11f465a80f5196e0ad415981b1035206dc17288650d0a31e438f888d153e0c2265bc47d03ca017c65a87030e161c244a786c90d3e24d45b38a3b041606a40db825b152d32ce2af8883111215d42bd8893110e2a540dc841f00be11f438587090d921d3434f810d16ce0f0c10483811611001e33c82e911221fd400388950c3a18c41628849111e12242418887111a2db44498ca316e5001e33c80071687223c56dc61f1685001e33c888f000e187c44684830c61001e44382c51092017c33c81e505d2224423e8cb3068619443fa888301be32d407a8cb70d9229dc088882b02c60c6c00387030e12253c34f893515b6082a003c0df14260ad40d881a9036e001c1844cb780be079444188890e2e1bc449a820b1476096c0d481b705222a5a65ac2c10e1e0432659ccb3112a0b142b48848996719e41628849190e15cc4434c878c3a321a651c1a503622e242e28864990f2d144474be7858a21225b7c4b316392bb60f28ad485d312dc44682e90cee0b144248be70e161c243b88945190e0b9418c886515da221c02f8b6f1892224c44a888f191315d45a64aed8cee2bb4449858119452bb617482c51092321c18c8677096e22345f38709128a328c43285b115d9321e33b82e9096e2234162884917ce1c244a28c891116199c64385a3112612ec2558b1d111e17045768b4c97cf037c5f38a95190e224a644c88b191132c61448b649957187c44742e98cee0ba46514b6d8ae218741be8b6c994f037c40647058dde2d92174c7050fee18bc31282e918fe15d42c083b11462223a576c8650abe290c1be88870b0e15ec4248aed11290ba625b888d11261c142d18881111612ec25f84ab163a170443282e9194e221c1be8cab0f36290a655c97f01be06fc15c4ca78b0e15ec6538848994b1bcc5b247058e0a12dc4464705994a224c44087051955329e58388948e0b19dc65382e50e0a22542be884903720a3c657cb4b05612db65b68b2981be2ca2382c2e50e0a21242c3888708f60df45098c610e161f7c2eb832b0ee232b6337860114ad1c162af850103720b9406f82b90e1224ec4a2872d0a5216c4432831d0e0a20aa655c677194532a63c78702994f222c6448666994b19dc65088490b06328e5a6888e94fb0a3c1958a7d145d32860fd82c6993f16042994c9d8c8a2c7264dc39f007214ea5c6c41f08ee05dc5c64c799932170463c4c998cce191463c4c978d46296a5d3c56903ca2e9a64ac6771699324e4998a9695ef10ec57b4c79911612bc63c4c9182e6042a647c3fb0a75323649a8951069931362b4828f0bae3132645c98916e9321e4458c871913191c32284bb1639321e33384ab18fd2e362788b8d0bf9321636f878699070a3c5b24c81838e073c1f04c7f911616f42e18b1c98fb14342ac4c7b81e2134c3ff4c7989822c7263bc2e305b60c340964c7588f2037c5554c7392ee0aca638c34b0bfa1d643974c6f869227245094c6d8c3e120c4be49f18d12231639e83a884db036c4f8834f004223120cec26d0339318e06d8c6302221b0c49b8943056a00a452b4c6b83820ad2631c0210046318a57ec2a715f931a6154812305b9319e0be80f50d121aa4633834d0e5a1cc43658789022213bc050841f00c1319e12c8293152d06760ce82389837187c241897d09a6042c62584ee89d3209406c84e91836))) (q (q (ReplayFast.packedGroup 6 0x1fdc449858114c20e5467a86350bae0e9c4a3854b0f4e1e7c4bf8605056a13fc0d28536931b223c30f83bf19de220400388990fea220c44480df0fee224c530889108f218d42eb8947089a1da43b9876d129e265c3c786a30fa62c8c60e866d0a0e2d9c60983391629251e2eb81e50866180c5d3854701e21e8423687e113191fde54a8947144d15064a7895505821524238c0f1074e11ba1dfc1e5110e15ac447805f0fea220c44483bf08e211d42418487111a224420f8b7301be06a40db8cb50a8230bc6498a9712aa0a043d98cc48a831e043c689550d462d9c649447183ca221c2b5888f00be14f43fb83b108e21ba43b4820b04120a4414085410c3e03c42378433035233ea2a0c3bf174d11c61df81e5110e15ac62c43bf877e0794443856b111e017c29e87f7076217fc2a0847115ee082c374894f132e280257bc53d0fee0ec444381e5111e17fc1df854108e233e44a185090c06187c148828119f60b0438987e119d62bdc4464ceb83ca0b0438987e10a1217fc02f87f51106222423d8cb519d62fa45ba4cfb8c3e220c44480f1152e268c446847b01ba0dfc2274cf983ca1c443ef8a01858203c44c6846a88e314240f2856b111e017c441888908ea120c243888d1122107c23887110dd61d1c3c182c1126a082c10483c3185e096c0148a9688e3180c4a180df18510efe0f288870ad611c4443856b00be07943d386f30412082c3d2874d0e32223c30f853d0fee0ec4160893501e20efc23a847b134622321dfc25b00be220c44483bf078200a40538a00964724d4591889499ef11e42754cf183ca33c45ba49c18ce227042754cf58906187c63689a319e7057424e84de99e326241614cef86863282676c10d19d7033406e868899d316b4673499d96ea175c4ce4a7d85f629f25a7c5590aa6076c2e88b4e99cf06e45374ce5932e2dd2671c60b08c9338631c865699bf0cac15e4cdd8b5a14ba66dc6350ca6267c5034a9185122a4266cc0d7097220aa540ca810571335e06582b2944f16b40dc8a2695232a4432d4cd58fa62ac2669c52719a317fc3294ccf81be258c06f865714262aa63008aa8999b0df45944ccb8f2a1f4c5114cc98ade06e41034cc58ad217642fd46378b4e18dc32a4cbb8bb617544d64cb7883e159c5034c678afa156a631c453186330c41e14995932a152a5c0c6530f9e139a53fc5610bae29fa582c5611609286e02f81e5147632d40db8a0183522a5a4afca230656257a4fcc5d7189d221617f83468e3f144429b85350b860e82174c41f09dd001e4fc800711020cac1748885111e224420f86230c5a1fd4441888902fa11f416381fb0e3e2c7c5008a1b111a2e044d780f108de11ac21984d318c613bc3c0878d129e25fc15e82b50322319a4d7c9af057d2e060038881065622141da82e911221fdc1d383b10a7a32fc449837d0ada2e0264cc46f08d205745d9c0bd01f52e0623e817d083e32ec1dd8cb70e921e142774b1f98662fca50dc2e9000e22044fc8885111e10ec38f889108fa05f419586230c5a13144df882b0e620be41a44885911e2c7c4fc800711020cac174889102fa286c44386230c5a222444288930ac2225459183ad0e221c5c4a78713199624dc36487890e521f84446834d197a037c23c8293177231ac08884d712e922164fc800711022c7c424832b05d222440be88870c562ecc44a888505160a4c14188650b8a072c29d8375072a223406f847917021dcc229488593f2175c003888106560ba4448817d0c4618b431587f5110622245c6834d01e203dc394872f129e265c3ac82bd16ea19cc0f4863d0c7e134c59d846d0bf2185422185a30a6a2af40e2888497672c7c4248887000e220465f8a4710ca076c14589aa963f286c44389f90c4618ac0fd85690ade22544498b7f111d286e00388810656001c44089f9110e223c66286230c5a18ac1748891051e07ec44387f5111233240b6817f199a286c3db87e1193222545bf889303722ecc2e8855703b62c7c15e4c998bae32645ba85ff0d7133361d383ad112a175c62b4cc9851e32341a688950e5a0eb450d4cc593f218b4003888105d222443fa8883111205f41958ccd111a11e406f8cc50e521cac396894f12aa265c49b86cb057a0afc66482b5022203c40c8802108d6134c6334cc5865605f41a68cbd05263312666c9f9000e220419582e9112205f4311862d0876332c66687e70e660d2417c84c5105533361d688950bae33243d387190ce62b0415f4ccb887611bc636815d095e137a664c3a7075a22542eb8cc796ea17fc2a24cc58fea220c4448b810f1a1f9c5dc84d709aa13c42f8c5f1167618f43374b81910622244bf86a30e320af415f8b23112a079c54b80db056a00840884a1b86560a3c37687130f2a0af450d81db112a1564286889303722e02661c1b1041933061d9848907612d0e28683d90b7a1aae5c4869d968614ca03bc69d0d5601da65fc5c5197d32ee0be841f052629d2651c63d194532de44488830fea32dc20f84d719761e1c2784cbf83962e2265ec32d05060d3265dc6df0eb20eec2fd828305d532de20f84d70bae176c2ea82eb16d20ddc2788c8507752f0e2d28bc29957175c5ba86730c7a2da2651c63f135932765b482eb06f20eea64cc5d70f4e1e8438c87e10ce6134c15f8c8781e211aa63cc5130c35) (ReplayFast.packedGroup 6 0x35b61a389c912cd35ae20086669ad30ccc15e4ac987b22b226b3c9370565281618881250c9a1f445024b4b81be31ac5a582b49acb037c2264b5d819a2d726b1c2910502274a2f4c5e90bb613c4273817b13a5358631f84d50cda17a42734d5f867a0b624e8c37d13a130fe61f8a229abb08dc3e549eb927627aa6adca2d057135660bd8059021d355e4a1895b17351f2e32587ca9aab08b41264d538c9a049416e4afb8b322bea6a8c1b703521a326a7c71912692ae6153851503862ae2387c10f0e1e0b0a6a6c43b12fa32640ae8d23001603ea6a5c61f0c6134ee18882dc973f15945cf4cfd8e321e6a5cfc50103ca2a545cf8548864b076c1924cbb8c2a14ca2f8c4070be129e60238a788d57187435549d1836a2742618c477186130b62b68c2c944f0d9c51340bb819a02ea137c01104dd315628b8c54987b104420a85568dc32f543704bc997a22f224edc47713b52f6667e8c3c94f32f6453c40f3860203ca3dec5730f792e3e23d8b8e93a315cc4e8437986ca0de2618c56d18611066205841896d3103465d4b3b880e2cea443c047110d274e2058b68871f274c1c74a27881634ea4eac569144d0e2e1b2838a8e3f003438f48b98fda22e244ec2a7113920c60c6883084df193413745638ac62752633c61d18cd31561538c54975f14345d74973862e25ca175c04905d52dc630f8b70965721c45954b1d91162c72587c8ff161d153e027854e983f192c60f4cc180a233023ddc3ff0f7510be028842e876701441d943b180a20ec2602c435086e1a543a1875b075230126a4c569051e081a5b5c0df16d60b0263bc6ef0561276e381870b12aa1d344ed8c769a8f1e3c3c84d458c1216044ef4d4384660b826a0c39508c934fe2e0866698ef107c2b383ba8d4b1a9415e47c7895212d400c44a588f20bec66742e3921a10ec48b415785c6055c63b415f82be129426f426f82560aa400a800b07c61f1c13782e09a7b171412a43c588e60f142364d3b89aa2e6269cc3951a6f16143a84d358af231f2699c6451a6316f43334c9d8ada107c23e86350b5a194c5c087d30faa1f5c26b87490eb21e242fa84f10baa176c0bd8c9c969706bc5a54cb98b6232e45c346ab8a1a154c5c283d90b261aaa1d7c051075d34be1ba85a3184d34b64ad86529a5718642344b87837e16c468249b9807626e24d9c9b3170d1b6e36d87e29a5314540f7855486f30de41c0893c9a4f18d4336495792ae15122e9c5d304461642618c37d083e30c45314c7182fa107c63847cf88fa107c3e74d2590760c5c43a4d2388ca0fec1d147cf82e613c43e7865a9a43072c4334a2b9456194a68fc5b51445267e1ba841700a60f2a2efc99f0ca50cb619685df0cdd212631a85ad109134761fe83a49a37229c14588749a33229414588729a2f22b4145887a9a2b22ac1458878999716b46658d0a9a270eb41e64d11914a19e44874d0f86662e1a4f5c7d313d53436586892084df09bc11c4d0b8b5a3412684cbe90d62341e26b86709a0b14042b085289a07171429d4d018b5a18d432985d70f9a255428085610a8d33fe4828479122133f61b4836508a133ee06d8057022133e63aa82250d25153e2a783b099d700c41d24ccd88f615c46664c6f85ce31ba66cc00b002a07523e0c2690f8120de18282f911611d9e41b876699ab0bec662c28f068d32ce47f85bd0b862c3a2adc6210afe0eb42ad4c9380be11f40884c1f8c9219345fa427384de09cc0d14c1d85e60b3a5e2c01917892f9e00b800f01d92f1600b800f07ca0aac39241ff83fe0b025cdca990ca52dfe0dc80cb05692db622786030a4d2d2e2928bf9086a113a5a4c4d509d51af63aa86bd0c7a1e3a5a2c41f09cd1a162818c1e87171a1439b838a965f097412c854695ef06bc0e08689019e0aca525c1af0d1928060dc852e911f061c4474897800e225a447c18301290d3e04f80a10bf902960be834e800f001c44c80a515ee220417d888f111a2d2c509488f911e001c44c80a515ee220417d889102fa0d3c4c6ca010e5521262b0899c814b029442480071132292c17d898c9497292c0528849000e226450987031276265c3e982c51102196c31a832b0bd619ba591c5ad14452c5623c8cce95ef02945f34a4b95ee2234448888f814a21240038899058a220417d832b111e10ec66c880d056603c43818a4b132e308a57bc0a510920b14440800711320bec0be8b49000e2264500c95b0d692636162888092f725ec54a488783c207744a541ff83fe04321dfc15d01f5029644783bf112a1874677888103f6001c44c80a5110e15ec5a283ad0cfa2dfc67a88930c6a22342d680df128f194c4b08a94814b223c1df8895000e226402f80a50abe18bc2ba862b11262db42d681b9111a10ec4a38ae90972224423e8cb3083e0324232837507862e6c29749478372001c44c87f58d36259a052c88f19de220405288910cfa2d32052c05f111e001c44c87f511062224270847d014a33d420f8635074e29243a28749132e1e145e284e709e216cc2d384d709aa05ec5e440a5911a11f402f83bf112a001c44c87f50ae6107c6168b73112606942868537014a0dd430087f79862295a1dfc3bf165e15a41df80071132223c4c6888d08761fdc0648465072a224c2d68a270f2a33523fbc98d111a223c30f83bf03ca33bc44080071132)) (q (ReplayFast.packedGroup 6 0x194415388af07f2093412981a31a3a076c1338cc9054a1bac05680b10f2629ac20084c9113e35f6247857b07a10fe655c83f89af32ae43d68311002600345028231049635cc0cd884b0f5a063c3ee8d7892a709340d1827b03b6254a6bcc2fb0c6a0cac4af8a230f9a1f644a789970e6625fc63282bd0cde05241a382b3056202dc1328293004a22e24cdc6351336335255ccab90462092c188801303360a641268635034a09442d186ae957308c41258311002600345028d7300d2066c3d682990c6a2bcc44e89d7012e303455c80df10ad303606f890895730c8c18880278ade09340d282510b46194c69687d30e221ed43ef8795181a33741b28027057a0afc05b867102a2221a547c0df0d5f194c35787d892f325e408543f983860b1a135c2fb116a0c8c57e863318850926118824b06220944009800d140a35e444e419b80d20c44009800d140a08c41258d73054e00541358d7b121e249c496824915760934431819703362a3c2d180fb01be333454a88e70e1225145b7892b148a24620cdc3110462004c0068a0504d635ec1258249157609340cd8197034a24b4034890f0b4635cc57980190b26037c1fc4a3f929e03c463243f990c6249c1fc8a950c3a1554384857b128a29ac4734249801a0c440098a050462092c6b9826b1af6168c1538299049228fc4318a0302420b842008c1e947f22c413d89270ade08c415381b906562ae41038a3f03b61e540d187b70a2a263c4954ab983721ba4375894f0f2614a427f81a3136f076c15e426b8622004c0068a050462092c6b9825304a206940e1827b05322ae44938863116209ac4db892a95eb25544cb8a7f17760e9c57a49b7865626da135c311049608c41298ab9125a004c0068a0500d209440cd8197054e005430e8d7d0af615542ac826b075a111c30d864b0bc935f655c8311049608c412981c310c6004c0068a051ae6249c034890f199a239a6a3c94f132e3194662cac10ce12ae618882310026092c12882990c920a9c16d82691aea0b824dbca3d136e24d251fc2070a52076c27f81a28ebf1a1c3af48b585f615bc662872b0f26256c51f424b80260034502831100fe092c44e47ad83de2ae2034c0690462004c0068a0506221eb444e82d900fe048445a88611407004c55d829f140525c6128824d0b46069429448b580d21f060fd82c88f5b092c1888013116a05643d687c115751eb603482c88e5f24942d6892c8c4f18d45ba899d0fbe0a3c3c98d0b115501a6313806900260a9c1188311091a25c430882db0c2a092c6be81970e5e0b840ac8d8104a2351c2bd87ad0aa9351e034848d0026003450282a7098a1cbc4b8861104620c4416d824b1ae635f42198d469a03079468043f991620a3c1fc4d47834a246431a8913122a342c2808d469b0b2a544914d8390ba212442f4d81891a09a404a80ad016211641e883c90af60eca6bec31100d212344b88615054e08c430882db049635f4009824d05320b1a6bec231054e070c55d8211034501a625c80689ae7071c2c4825298e333543948455932e18d45ba43f990c6249c537892a80d30c44009800d140a01a444e8afd0c1e1d5c397823105b204841fc84c5114e11546384757838e171c3ab4c7192220cac4c1872b12b6246448985ad0a6111563978069062208c416c8013001a281444e812107f2229c03f827b157611524eec28f10b51156147885887f32a2c57942d58c5a0d82035cb65083e27ba034c311049608c41fc82530336071c0348013116a0b5414c827b0e5e131431382a70c360c8c34084550c62157c48c89130b5a01aa298c2fb14450fe6009800d140a16242d18069116a05641348095053e08c414c827b06461cbc26288a707f214c2397c43b090625c21fcc9830e5e1d641fc841f0bfa35c42b6885c916b08c4009800d140a0c443e584c3003116262df8d728a63248448d885b11520bec6b643f991ce2774428406b9222246446e8c71114d01a61258627054e08c4188806900d609441268531032e066c2c488b507f12776470889f05f60a3c6b648b58c2218bc4b843f98c36287c2ae843b075d092e1188013001a281418882a700fe01ec00c89d70a2e1f2c3258159068209cc13b824b0b4101ae1188013001a281418882a703862aec45a807f0032145c3e5827307f101a61188013001a2814188806b03862aec45a807f00d200644ee87cb07f3056404a406b801a01ac118801306220b1c1a989d700f609441fc80b29af717242e0801898e30bec63843f987f210b2313c60b0c4e25c26b9c5c7003125c61188013001a281418882a712e2130c00c889d0a2e1f2c325832302b2186c6b98d79027a35ec12881a50b822aec09e8d7706ea187c30e8d7c9997212c42e886310be0bec6654a7d924629f44554d7984d235e26bec2510b4635f46bfcd7f0ade15a44914d7f90ba158442f4d7d90b235f431a86530f9a1f4c4a787950a5e24d44914d7d924e24ac2978cfd126935ee1188311054e004c139824d1af30a641a04d77827611926b9c3951af125c61188013001a281418882a71ae635dc0e3851104e635e41cd80190b7e1f2c129815912e135e628881c70a72130c2df80189aef08c4009800d140a0c4469184c302761f2c00c4d7582b20d026b9c013001a281418884c3113935c62b7857311c135be1cb80eb08c9) (ReplayFast.packedGroup 6 0x3ec47f48b58b66196a44ec5b50ca921c60f28b048fef322c49a47eb9aa21d523e5c5d70ad20a242da8c4e8f7b121c048c09108d1189e1be85ad0896099e506865281f7189c07d826711e6121c47742678672099c02f88d9091223ba133c475116e20142088405082623bc636848911d6236406f8b73199a06dc0d488f704e623ec2eb81e5196a2a5c148817b0f7903ee1338b3711de02462088091082603ea313c4110122104c477861f0c4e104420988ef18da23ac06f861f08ea122424388d911e6017c66688f704e623ec3e5810d01e211cc21987eb1a9e1f9a3f5c5d7083e15cc45b88050ce62dd431e844d0fee1dbc1bb87591ac631fa3e5c5d7083e15cc45b88050d821b1c4cb86df0eb219cc5ba83c318fe18f41bb8d6284e715d4139471f8d2a16bc3ad469988220244209862788d203ee235844301f513460d882b8888f0be45ef43f983620f6e1818c40850b0a1417b834684ef06e410442738822105430e84d084d714345a74257945e2574511424981ea0b02049c2490c4e024c12b82c51145095e16284bf1152009c4338257098e227212bc8ad0bae226c45087f9062a19241538517046e1f2c16d8121064609dc1a085a104ae09cc2d185bd034a22ac68285610bc21e4465c828d132e09aa133c61f11dd024e31382490126187c477809307b6099c1ee85c30b7a22721edc3150c920a9c3f582db024a08dc00c86231ad5099e13b80270126187c30483430c920c5415384c70966006411b87cb0b4204842d1834104e6069445a88d50686175c68285610f2a1edc68d85f68127192418a82a707b6131c1ee8093113a145c11b85a104ee0b6a049c3430122024c47d88f70682099c57e887087bb14441fc43db86860c5425f869907aa0f74048809307b61314330834112e21924153801515fa0b6c2e681a10b061c7c30d8b71088d25c60e281c30b9909de13b85e68d330a9c32483150686131c44e823705b61f2c09085170c360f8c01380150b4616f42628447068209cc0d288b50d32161c3308ada916b0d0c43c8d1505ee32ba34cc3430d3215842eb88b50516346443685630f2a1edc43b841f140d22d62b085f70f6a1e4c2f088730ac621b234cc87b1a2e242c48e88e3037e29ac2b6841f0d312276259801890932e1c0df8a0e8c4f0924481892b004e189c18688b110fe0a2c2eb85e1124e14440e285830a6a14dc1fe85cf18aa076c4d545e18b621782313c903004e21fc124892b0c4e144449382671091189e4818027054e189c49381c50b0614d429b83fd0b9e08dc57d87cb04e6048416283408c4f189c424c2c51161189e124892b1206009c133887e8bc32e1c2b08b9087f307144cc426b883a32aa133cb870f2a1edc2b085b10516263a124c5150f5a18740f7857d187a1554162824910fe22c414582f7054e32bc0d281a318aa08d42f242498c3a145415386490c360c5432482a7143e0922125c48f090e0eba124c515054e184424f84c7003208dc3e585a10bc20b6c0908340815b15ec5804027815a009a0fbc14f0215009e0138311002608c40fb829915e507de01383110462092c0fb81c30802094a0fbc01304920c44125800d140a08c46b9819b03ee0c4445a424983ee066c3288311002600345028231049635cc16c81211406212c1958267199609320fbc19b0622004c0068a050462092c6b981f70c4e34741478a7d065621220fbc311002600345028231049635cc0cd81f704a2168c124826b05f6248c0f28c771a9109260fd8d7f115622b4682850103ca31643c841f78622004c0068a050462092c6b9819b04f607dc4558ce9115907de0cd83110026092c0068a05046235cc19581fb1afe31c41fc85ad1245009e01382310622004c0068a0500321f2c0908248804f0c4412582310026003450280190f960484501889d0646066c6b981f7004e217442582991572093442f81a512e1009e188824b0462004c0068a0500321f2c0908a0303ee33946b98627004d33961888013001a2814118824b1ae635fc2b78ab91155189e18881a5049a0a640dc88aa804f07dc2d1831100260034502889d0646066c118824b1ae6009c05686271159009e009800d140a168c188824b04622274191819b00d235cc14c8ab9004e275a4b8cd0b0c6a33943c84027804e248c22ac9350c6a322a013c097004e34144b8852f11f2242c46585ff071234b43888c02804f1e6c4bf879108aa361431a802683ef004c0068a0500320c4412582310f960484501889d1ae6066c0fb80ad068622d632888b51997069466548b5864608c4126826784f6360a0fbc013001a281400c8311049608c43e581211406227428b82a704ce22d40fb4d1d8372248a1fcc34307f122d6188824b0462004c0068a0500321f2c0908a031ae6099c6bf819b0686168c44e8323034a0fe631388b5124507de0d1827303ed0a962b781bb07123372133cab90f5a1454125823106220a9c68e83f9049a068c13382a49a3b00341888013140a2ae404480870682100444e495392861e4c5b640ad957214540cd8311002600345028231049635cc1538d79015a06940dc88ab05f60cac4a940ad9af2066c05682fb056224ec396832b19a902c65168966815b0c44118824b015a09ec1fc824c815b0c44009800d140a08c41258d73157222ac6bc819b0b5a01a445287ad0a2a)))) (q (q (q (ReplayFast.packedGroup 6 0x2bde3588af70561057e324846f08d6186450b815f19b5377628785bd0a6927fe1a68ddd09e1039e073838913fe269a6f2c4330c0233120b6c4d702d9378e1a684f104ba17c26f0c0e70712269c6efc97708a5377612c85f082eb034c0ba417f82fe0d3405384f0934f039c635434b851629cc4d3834a9bb7103420586728bc3175c2f04dd983de15626aac2971aa905de0bb82fd0691375e3c9852a8f2f16b42b786530f2e2802679c61f08ca0e541d88c6d19e611ba662c94f132e331415f4dcd8fe60aa43c545178a2e373263dcc7b0ce137563e6865680d301a418886190c2210f421f837105b6130c119800e9ba7234c31a8bce825b0b6c09682e09a8f0cac6a34dd18a2a37326e7c5811411373615389929b7f36fc4f64a038c2e280a2a3c5d70a8d2be638887df057e0af433780f103b6174457c4dcb96d2328c33748c198ca230466f412d82b204b2222c2a9088937261d7800c9b7b0aa40918d43002d1b4625984c700fa073c4f3800e82eb10dc5554131874e321a04dc0e51b7a11343688693086e05d408f84f1013604c2581c1e51605371e0f28d689b8b096415e4dc385f203946e0cc3306912b0e3068ac29b2306ec6c84ac38c322b0c15f4dbf81e20afa695c60d1a55344e2578d129b7b039415a844d086e35426ddc0e5056536e6022804705850e8e01b83a29b6f154c2ab84ff03b6149c67e82bc801b18742ba800c9b6b17046cd4db38c6a304c5b44db18ab2154c0cb8c349b5f170400b800f0e7d23ce3b785ff11e500362868c370ab200340cb88d09b5b17146c14d91871214aa01fc07d028200fc2518d909a47348c01e84648a8f25544cb85470bfe2eea6d5c3950b0a0f326d4c00f074125262ff89489b4f1dc43f24da59ace1f7a6d1c4af17210a1617b81b1055e0a126d0cd21056517762088838865b19bc19685dd13a519a62ff86690a8d360e3248d82868b0d142754d9f80fa1eba6cec2fb10c5366e341866682db05b42754d998c92199a514c76d0f0a29ca4e4c9c914511aae2ba86aa9b2f25dc15c4c798c8a31e26cac87f062e21126c9c319139501d62db8075048136461fd84c89b1f0e7c6c6c1cf0a71362e68d88429b1307340e287a293e7072c4f94d878b8e16fc587432986520a0c1a34d85801e005c00c87649b070c4c3334bc7904e2f1c4234d818aea31f26bdc7f318ed35e62be858707612e960bb8ba48f8f12a43e34d73890a15fc1d68b250ab1353e2e08b0e9133226417882fb1101226644c88b09a43348417c82e71055226617388989a9b229417d890e9a932294173888c9a432204177882c967303c459c4d1b8966131c5874d178b7a14e268acc9908c9344e2608cae99d304946574413889210442094ce598ee14da66dc31505b91f1e25a847f0f8e003c00b836f12f9332e007801700321df2079c28901e532be00b800f0032006a645c00f03a131de1cf839b07ca005c00c836c98e3005c00c800f0ee931661cd85c70a75315625884c3161d313e34d82b09883006439f4c3d8ca20be420a4c29809a01442374be784260f3a5f1c927199a243a5efc907097e20e25e3c4b30b821b9a5e2c7b718fd2e6628681cb0a6d07ce0cb81f2814b0a2c052427388f609ca5c8c4c116b12dee21d8d4d08dd2d065658ae3108d2cde30a84590a712c6e2d185b51a422e221dfc2a9003502461df8468804f0244013429b81220a6a579c0911af5162604885888f8f02443e34ab9812235ca0cdc091033501a60488068955f02445f34a8b81222f12447c091111d003e048800e802f024400b484f8122213a435c09110d529f60488a8a8533024414c40198122006251bc091155d28be0488a36928302444a049d78122275a04ac091012925264a482b0916f22dc1d54a1f92560bec456439380c60e4c6894a0d93fa22c41818866873b171c0e7839d0a75281641b884505f620b2501c09115be005c00783e50e49273e6b58667097e12ac3b385c1105126ae1778896920713142088233105123fe269867291f7042c56082e891ef12bc2608b0e91e72514293426784ce30a2477c47908f6237a475cad1056123661788c42914711f41d58b1a911719143238b0e90ab25dc15a47bd999a238a38bc56f0a511c3e5a0892c8d3324a448b88e5148e249220ac3d51219104e4878845098612c45fa4411898a12bc260876684cb0c9c13243d5925a1314421427386fa295a132c2e70691024604888fe81f7158c4e785f4812302442d188ef0c3e215445186990912236423a848711e605f420f80fb0bae159c5bd85f4812323bc30f841108260994316809081f7107c208841311de31b4475847910aa228c0be861f01f6105447d827318ce15f447b81db0aa60df42b6832b0c2a11cc07882c30e1e1c5438b894f00b61b7c3c4872907760ba465e84d705d50996208841318da23ac42a88a307aa099447943d58c3e104420987bc84cb05f4132890307aa0cac06f8bc7163e222c1728c1f0ccd266633c830f0ccd263e31e863f173229fa497c2f7125d25c62128be292bb0c0415948b78d2a1d0a132c8ff04ca228c42ac2c501f5201620f856719b5099617d826481f703ec42a4405891a314a132c32b0c6a195c31a87cd0fb2253c4cb873312fe0af43378a2f05620acc1328293004a22dc402840506920afc15e80b7028a252e0c8894a81f7) (ReplayFast.packedGroup 6 0x114c5ba866f014a027c45685d10f02227c4a7837d057a22ac0ed8990823b0694328847901be1fe445081b9036222ac43385c5171222b42eb826508a604741ba82cb157a3484136c4c709662d62132c5d70ad21da43b9876f12aa265c351875916ea19cc5b385ff0cd2135c35c81fd18fd04760d8847901be1fe444d844d16ba10cc3008d51114e19bc39087e5023a0c220b6c001115d047630f86c902e6296c5ad89be8007000445280030e061c2c4cb87710f1222a406f88af014b11e45da87f9113622842268601114e19c4337861f09ae176c2ea809f1676227c278817b17b102863378dd90ce1027e22684330c02229c3388b750912134c56b88ac80a71e243b88479089a13ac21988a709a62a4a000c00100a6241c6a6890f065601be4c68bf280a70cac000805301be248431a82fb05661c0c49d89970e5a1f4c33783470bd614c2029c0a10002037c34084a508f205f404f88d3120228340378d9d135e014c3f3873312fe1a8c38c8bb90569014e252891901be05f423c89af01ee03d4480882311a6029415a816d124e31ac0d786890d1a1cf408e892b00a61ca4395894f1286230453188e680a705f465e80530d6104762b08b75023a18f431f83a90eaa331c20e81798f0213c20b6cb710b06239c08e892b17320dd40afca2908a504765ba860114521132052c4790e1624ec3b887890e5a05b2037c4a501be0a3c596898311ce1cac49b82b50372249c5b889188003000448380a100de047400380a5174a20e2052c907064e05f413289050e5a1bb4172812f063a21cc68c80a4823b0c5408e406f800201bc483811d865620e4054c4470e5624dc17c80d7056501be195806f025e0004483817d014202a40038d49023a241c0be82650e52265c5df890b16fa06940dc84208153000448280a1000201bc16384c7015209ec013864909661f146de8d9e82071e2453940a98c3e241c0be834d171a1ca439880f1129e25544cb87890152236c2c388c10912242c0af85d7074e19cc53f84d3121211b430a89f2815305f4542406f865601ba052c17903f60472037c00110e60bdc48380a50e5624dc394894f1a32028463282b302060bdc0528729129e3194080817d04da03dc07a89050d4a1cc43c4872b126e265c47488bb10160ac40d6868d0d1e29cc46d88c112162dd40f485ff0c7a18fc54b86bd167601bc054417985ee215c0d88285190632346b688db12162f4c6064001814200040bc877f06260c74448832712a11dfe43b877f000e0c5419589508eff2a8c193893b0da31cb449741798656000440988f1102a25443688891154631bc320870302f205a438d8997059e2f2c33884990d2e1dfc26c4951907a2e546e146d1825e254443b8c610da1254606f8c33125d205600080a105f20bdc1738877000e2544368c72b0e2220f426389dd02f212cc3248027102a230c4788caf1b7a1b441f0885b003a300a4eec34d13ba12cc368c649004e20546578dbd0da207241f049518142000417b887705f220f41738007098e037c49b82b5034a12cc368c649004e20546578dbd13ce01f41f046a98b8208cc12745f18da20f82000c32b000105fe56f84ca813f037c58f405382fa11e450c81110d961e140bf40058706114a000c17d08f2037c00087e70fbe1f94399897f0d461c644a18789197a0d34534811106d22f5c04f800300422ffc15e400381be0ad2000c47902fa0004149842514e900066ed80df08f205f400180010be1000e02289ae800305f423c80df06ce0004001800506ca2f544d780f70ed21dcc3b7894f0e6625fc35186df057a32f41a682b50222076c0fe8975117209ec0d280530432107c2af83ba8be305f423c85f102fa11e406f893712860ad44a889af01ea345c394872d0e62253c3658789057a04440c880210d121aa459080609a2f05f465e8ddb08f2037c0b6844d08a61e3430080290d4619bc33881110baa135c5ec897492a3376c14781b71306254460145f18e561e0c2f84bb9997a0d3408882bd013e345a2f8ccbd069a2d245dc84d70be213c26ecc4d716d1346e6b38782974b035c5d24cdf8e5624dc15849ff8a1e14d2196c9370569028648680a1123e1294496416d81be2ed40be8d6502da180419643458d121aa403040a1923e243406f80a10337359c395832b17e50286486891f02fa11e440f88cf05f20bdc421887d033624940508d1b0ed21dcc3b6894f132e1ccc3c28345065627fc66f4d1b838206bc48f847901be207c46788fd176a2d74229868d07061d542c68d1a81430be442182f710fa066c492891f121a037c42a80a0865b378c33740a188f2037c0be881f119e35942298a63056a10cc300891707062394381870b132e1b243c48a69022213c427580f10142134c3a9892906560cb268bc02117ff064454b49ff82da27fa3e2c4c709661f0c3e285c104a10da61b4836514ae22ea0cdc65105ce225c0cd864905ca1b4426384b31b7a1e8a1a2c63f09aa0d143384af78b0214ec29a839917fd2b4e1ba81a515a5252e01282bf016e028a069c0d318e62fda12cc57d0a2a3762051c34706920af405182591295150e195894f132e1e3c2a18cde86530d1c1a483290146059c57b4cc78bae25544cb8cc6957b143c68b49eb8a1e16f455e496d93d625b221cc6950871336e2e083130466279c127829f0101)) (q (ReplayFast.packedGroup 6 0x124617d829381be2b72125c0df04230bec31a8da516e9039e5a3814f0d4a208c469890106560a4c495861d0afa092c2ff86010c7a18fc07388e7091e2cc424882110a4a19ca108c14f09a624641d68b270c2635cc2a880f1041e08445c28ca70b261674172824f13f912462e88919075a2c9c2ad84f717cd039e06f847b06fa15b413980e70ed21dcc3b7894f12fe251415f82b50a4e03d40d7871e84972d1c2be861d029e092c473848f092214963f3871911822462248c66f0ce217442698b271231092e30e80df1202234c41183b508f60df42b686a70cde19c42e884d3049612442928af91231149649b894316951246270870e849718746db824b075e254c57c42938656037c48088d31046053c2eb856109220a4c33987e70fc61a9c4bf87190e960ad463582bf14fe06bc07a89f0852718fc31e86010a0215842eb853d01be2404469814f09c2134c38789190d7a0ed409887030ed21e443d982b50526149422842938a4e17dc2fa838305261d7a098c94f198e04c415f46bd91ce0ec4139846b147e1da2248c5010ac22404469882316ea1f9c3ef87e30d4e1c64302874b11ce0afc2198a7f091e03c448c83a709211a9e1be847b01be1f9c3ef897f12861e4c5a58b6c8d4b0bec2d68687944619a63ec85f192fe284a194c2fb0949059e07283290ee61f9c5ba86010c7a18fc159893b0e5a0d1c1a482930506059c4d6838308a10ca6399897f065112962eb85ad0c6a288c3e68997065619ba248c61f08dd111e2e18b2a87eb005c0078c4086cf21b45798dae85a30b444e2402185ce008433b82e505f20bdc4e7434d99123722192c16918010b4612586aa859718742ba850d17c22e2214ac05f04150a166de864b002d09964ad865684c30a3c4c04227874a0f22112c36706d615120ecc94f132e35a4192866e82db2634442414f8686112400040a58c7a305204fc037074101de6ed8dca80a7007c03b40218c92001a001c3f5074a019c05783c68003000445488a50006014c04f832308f222c466781a51132283450282e50c6a037c34088af0042212c05288ab0b5a309c453837d113e04762c38ada814b22943fd88a90b0602942d18b1b0a6a279430786150c2e18c416e8c691982285c0628af708e61242052c5830c6a11e46138d57114e0dd43da8b711732227c65b88ac8043069431a80df0ff2226c45081b9115600842d185a70b662e2445685d701421da43b789970eb22eec4538d6316e231fc44f40a188f2037c05040218c6a11e43fc889b184e194c6ab88a70fa61b0c3c187b516e21db45b38021113e2ed420f857306ee2da42fa409f9162069431a847901be22bc04f85a30b4e16cc05285ad109622ac2c18b1b0a7622b41ba8b751b4e114a052c8af034a11e406f87f9113622840dc88ab171222b413280a1976a2d743f5409f8c6a11e43298d570fa61e0c3ef876d014901864d688551769014e06f88a908f222c419687df0f0618d454787f9113622842d385b3185e358405086d917d1008626b814719ed000e0298003000205b403088a90646229423c80df0ff2226c45082cb013e20b40b9811d004222ac0d781c1037e053c49b8224829f2284361878302160444278814f03b1089623c80df12862ed4226845316ba2d2c300860307061a3437b87550baa1afc0bfc261044d00864258173034a0c8c23c80df004205fc6b3402191421b0c3c1810b022213c40a7802103b3109420f833912e905fe21085830c920b941808867050a17144f98afd07f62794501411d905a069445287fb115206e40d88a9f1156219c44f85c50626160457b853b05520e440bf409f8c920c8c328831518d2027c223884a813f1fec0dc81b11156219c13680270be1024e2e48b5880a700044548003114a11e406f832d115e1e7c3c1805303b21c2c3b8844d0866229c30f8ca110960d34191865106662204324831518d2024c04f878b044a22aa04fc315013d014e45488a5115e037c23c832d0f061b0c650884b023a20b40b9810b09e203c420f889f114e187c029870b056904761918061115e047445582e501be0cb43cf86510c9231a4049878b10aa089623c845314c60dd4453889f0b0e018c24483cd074e0eb453f88ac823b0b9404f888105da219c0e5842104d9027e2c186510c9231a4049878b13d609b2030c3331101000e00088a9114a05b400180df1ace1e0c3ef8c730149000e0b680010006229445484790ff2226c450811d00c2220432082ed05de027c3b4876d129e1c6c4cb8785066e2f2c33786710baa135459d8a0b057a03d4278819102f60b4204fc8670c82212c0d2847901be1fe444d88a1176a11342298b5d013e10cc30183750052229c3ef87e50fc6187c3ac8285115606bc5318bf90706148c34a868d113e1d6c38084890baa1afc5d889bf044a05ec14a42858b06340a030c8a9023a212c23c80df0ff2226c45082850ed21dcc3b689970d461e14252882d02e62d2408884f112620084212841f0142018431e86870d4d12961728651088f024c32481a5098e12cc1368421115606fc43389e71b7a01f43c544218b063772142c8a9023a212c23c80df176a11342298b5d0866229c30f809f0fca1e24142826d069b20b40b984f1137e107c5ad428580520dd40d287f9113622842c68abd115606bc49f409f914e187c23c844d0c02) (ReplayFast.packedGroup 6 0x253c38d89970f1235a416686710cde097c2c7841909e1220e32884148f8b028c054814f096e24323afc327037e2724497425781521c02081cdd104ad02a60518b470ebe02a425b848319ea0ec43bf861f08760cac08188970c820b9c1a48bf31a8e1ca21a4c4c50f89040e2628b950f8a040c23e84a51065040e21d84c50c92040c17c82f710661984481841114e6144c2d08c7906921e02081c4a5020620ca3e2c4a510790d264a789970ba223fc561410382060d22054c75f0656028c3e280a88f8f129441d40a9922202a4262883a8f8b1d7c25b80a28eff18742be86308ebf0cac05183430042000427084a517bd1d462cc82e08207040c39847219236333448346bf88be1d422cfc5bd0f85150e06b8a808a630084482425793260aa41b740a38146059e195892d05f6059c486898d17e60d2448f81710972210a108c64b0fe5028e12b80a3042214c42c183431232187c010890f09061d7a298c0a30422150c431892111ce0084195890f19ea0e9c3e242118146209412b8021121e122c5a385830656150c21d861f169a167c1d8850d146614c4108454381462462108c4b9112e21143f582108147095c0518543168e160c1a186bf0906187c3af46bf92220cac037c2fb00dd1aee3268c768a87028c12b848b168e150c19586bd0b06143430e86350e4114c61d7853105520a9c1b7454384ae028c5a385830762167c27084490c6a0cac35f894f132e0afc55b80f701ea24542a1849709b21aec3bb459f98da13d45a645318876186c32584f50f8d0b2e147885f0ae6238a147c5670ad22142130c61f134508463948a7081470d0c0008257004209842c1832b094a20e40518873039604c4485850d095a039a098c2fb0c6a2dd410887e70e661c6409842618042215c195802111b6008417d8635051e266c66a857304c21744395872d1216256c37685310b460b2a12bc28304ae33bc431859f06862464241861f0efd20561958cdf17e5167e12b828306560b0e16184a582e2035c17c8dc0858712e442242578506095c24186bc84af244c2cf88dd102a07040d7832b075e18d417d885911da22fc40785ad094a095c29889150d1a1f3407a82c2902b0bec2d6856d189d167e2cf8912855f05c406b82af06911fae4cb894f0c8231ec505477f8efe0c923e2c28f162e25344c1477f9af21d7e3408630864b120c30f8b7a85070d0c0008021101623a445d890f121235343af8857094a242c2be832b120a121c35282b30562032c06d81af0d1a095e2d6825712be0a0c19246a58c6a1c0c49b899718461a923afc0210b3e24223abc4d3190d1c861d78b4e8e3f1f9c38c82bc8e1f00f41b64701829e2432368cac10ce51afe31a82fb1ba91af630f863505f610ec6a38dd48b3f18d417d8c428a93130c258828482db01240238548829f167c0b6814f00421af22cfc0d905f230cc17c8171134114664418641179d06862cf81a10a311af625f88428d53003c00c8724828b051415f46a7929e22f2321c94f02960afa019c9e70066190a168c57905a1014e156894a8087010c02945d38b52174a352c62115f117a62ea85e881f7159c07d468586722d42321c3d919b5014e04c80528c7f0dac34245d38c86174a2cec561197115462b28b028a4b10045e343938afe0e4a27bc5751685124618986a8850b0c4414244278af22e621fec5110ead096630e8258874712dc68943478c92266217fc3ff07450b4628689f28517180c228424b8bee17ec1f5842682db00840b3c491125904c61a480ff057d041e3e687d9132e1ccc33785ef068d028e17f828b02d900860108b470146160c0a78449020e19dc64a8167076a0b4448a410780422d1c0518583029e0d0c248892b020e27f450281cb17322e241fe85bf095a2fd2083c491029e2d1c051802112560cac30e80df0b06138422484f70566239c35583af0e061c2c49d870f08f637943b8872d14ae24bc1ba8b9910fd00865a380a30b06053c0838c950042037c098832b056624ec3688874826325044f94107826215440518b470b06053c243861f01be0d0c1258211020e0b944fe8a051132072c25688250a4a171c2df8bf4820f0cac06f82b3194e1c0c385893b1bca150c3b8872d0692041c54c424b8496239a098c53d076a0ec45a380a30b06053c22485d70656154430f8487169a28c42ce813113f9167606f8ca7056603c4381846b132e23fa108c32b0421154612589188a4b14ec57b8391050904c60e580e70c2a13d423440e78a6a23342e385bf001d028e05180e70262248a073c0a3029e039c5a3857d0a4904c6051814f01ce2d1c09888e10b0e149664a89128263028c195814f01ce008423d80df1426244c381870b0c3e121c6f285430ee22a62051c0e7168e053c09880a302ce32542c3857d11c5059e0a7867711ba123c59889148147053c0108b470146187c2438c951af21492051c47b01be0df463086c317461c44395832b194e0acc06980f70e161c2447688bf0ee225142b68a650382028a098c14f01ce008406f8167090e32542af85d706560acc381899711fe04c20b3c14f0042053c25f880f11da22fc41d832b02cd1496630871101be0acc632870b01e21dc4237843304e50b0e4a78997058619bc0ed85d118cd092e195824a89ef037c15987031232253c460447188e229fa073c0e7124e))) (q (q (ReplayFast.packedGroup 6 0x3b406482e5034a0ae43848945038a1cac455433580721e2c07480c305ca03240d282b912761f4c19a88b10642072c59188aa866b22bc06480c305ca069415c897f00721e2c07483351059118e24188a6866b118c25b84e284c70cd416682630cdd075e1818d5a81871a2c44f80c303ae160445741d78186075c0cc85110d16227c50485a30d521a742de85c30e5a2d644578623130d1aa606481a511621aa46ad41d783ae219c0618039019206940e8878b01d220b418082b912fe22bc39887c483af030c0e582c6818700e43e380c303ad1f1e0d288ab058e1a2c44f80c90386219c45782b50e1225145c388ad04b21b5e1d688a681870b1c455868b113e00e40d286d703861e2c05e80c3115e12343e388ad13da229a3e3c0c905721c244a2897f1a161f1645884b70d951ca62a885eb14791a2e457868b0e5222c435487508ebf00e40d280e90f162d940e38bec8ea303240d28ad105711cc606481a5057224ec3e981cb1a3e219a394c68b007203240d2873103960714433878b017a030c074882d06020ae438587890e521cce25b88a88e63032442584b7115213143658c9710591cb63338d6b095e16f45ac468b858e22ac1da80390192069415a8709128a1cac41680ed0d16005436b81d68e5700e4074878b0386219c5c388ad04b20ebc241877f098a12e4340468b81920ad438587890ada04bc07680bd01861ca445484b70d151ca61da87fb02e611f417488a709a6120c3ff470189060eba36bc03903861e2c05f80c101d22814690864905c212bc26087b88da302fc06080b88d97131423184e310591af630f88a68d5300e45028a0d01d2071c3c5469d8c8a191c5c8468b91621a0e2d68c4e83ef0a240fb4671961a199a2c7c94f0a63079416044ed8cda19cc12d8ca289c7229c30f845b08c204bc3d3878d115205cc542889f0a62138c27684d318da11b41d383ad017a22b453f88ab0b02297c3408661193603b2271c89f114e1f9c3d388a91142226c20b84e3083a163c53d8b71115a22ac4c78bba8b1f1a0433084c1095e2d642c785870af6160442588ad10e222aa2c7c3c7074e0eb44568a7f1156143c50445318c3e116c23087a70f1a22a427884eb082e134c636846d074e0eb405e88ad14fe22ac2c083d1005a03b2252c05310fa19e4433415182a20afa20cc1b904190dee02b837b07850ffe2df89fe87e316b448443e583962af21e2c5c91a9d0d9e4bc82b2869727a44b08a6c869310042e7432b88fa23ea194c4c3096232ba193c1c114950c7e6688528862b194c2ff871685fb21b42e4836685f704d41f88658858711cc1e283b0855f246c46f8ccd10b50a0e0df8a6a814718ec051421f87f6170c4fa421587ca005c35441f78ade06d410341ed828e07da0cdcd8710f905f625389b482ef2e74228417197a218d4480416783da068a083c64b0ea102e63258d42813f0ffc04f40a98d3a14d2051cca914d901be013877480a7028c02980a90ca201bc224832b017224941ca8c3d11ee10541578abc8173014c054806f068602e426088f7096e222c0838db510f9041e0378053065602a425b891f089213145ca8651082a0bf40bb872b0dae041c06b8134820f014c051806f08920cac05484b7123e245c2408651082a05dc394894f020e24a447e88cf00da01c4098c2bd057e07a40f38a96820f245c1718dbe8173014c19580b9094a210a05cc0a900a60c5418e88970ebe21f2054c05302cd01be380805381462d1c2c38053091201bc21d8adb015212dc67a83ad017233cc26084af098a198469c8aae8173028c029848900de02a425b8cf5075a0e9c05c810705f204c4262883e8263187c21d813102d313144204131865629fc2eb87a70f421c643f086d118c9041e1958bf303361ca406b8955098a20fc53f8840817301bc18f80a980a6028c5a380a90686161c10f40a98146014c037848906561af4161406f968e014c0518587068601bc64a800080df2d1c029861f0146161c010890f0c6a0a0c19581310151014e298805306560c9a029cb4702fa028c2988a7b00de24440298395146a085427d8d7c80a7028c298848d02e2246419586350b5a0bec54180b912be1f343ec810702d2253c6e9873312fe313c6dc8053056505f6195817d0a620c9e26287c6863f12dc195834882fb05f4488806f865601bc48c417d814614c424683b3168e161c18f83951b560f1c0be848d0b0e13ec318431f8a622454051848d063e05c60b88926863f0ca448c42e7891a160412b42af834a0aba135c87b004e0a143ba4257872a0f341e380af00ce00bc0168c52843f1a0456d41938d6a035c578417d842a35120b8c6bd122502e631a8bd111ea1f7c4ad8a828153242c1d6826a814702a4467881f11ca028c44b83270c820b9c3e2891f02fa11f420c8bf2814702a41a180a304ae12dc05c887d11ee17043418d82817302a405180b904ae12dc324834302e212bc6598d9a82e302a417b80a304ae12dc48f8925037e205205cc0a911ca207c46780a306860b940b88897064e19043e2891f02fa11f45f987290e5a1c6c4cb86cb059e284419b866f0ce233ec2c7826309aa02e410f887d16660c740c982af1085087e11d821f063e04bc34540b9819602e40854171815223940518315108605c43e2891f08fa0b941958313069621f220cc7290e62) (ReplayFast.packedGroup 6 0x185c6a942cb929a0b9449582f1112a0c0c43d83051082263c0d984e1103a26644858929135e0b2c24d84c909461aa40a082f906aa0b7217cc6170fa200ec6c642cb92562534181887b060a210417888951332242c49482e510360fec34e885f0596238c17c860f0a7206945b942f9804e0d543158c69073a1dd2165c0270b020d541ce85330eea183c63441b392520b2c465881b05f221040d984c5098612c44958a1f18e20bc418182c5112a21ec42f899904d6168c2df801d124635fc31a86530f9a1f643e987d5129e25fc3ca875916fe2f94344899113bb109414885fc932323e4465881b116f2fa460143158fae1e6418a41b391f2232c40d890b08f2014c06f88ad058a217c0d9892b122a26445b888e300be2dcc0d481b713ba1f5c4f287730ede1a8c36f810d01ea22da4f2cbb508a62d745cd83770b4e24f24eec1b708f21d343b88b5d116d264606f8479124634744c1c5ad152a2aa454741b39216014c45682c510be037c23c82f910820b2c17288f9119612cc26389e512da31c443d8667036216f415a832d124635fc38587110d861bac6f081f70ee22d9c0d98b5d03da221a17cc2cb11f2206c182830105de0be406b8173125621ec44a88ad1b0636b416285a308021704491885f18e206e454a8495095e1c2c384890b0ee21e244a2847916ba24c46f0863f0e2d0b2e4c8892b162a242c49482cb1082035c0b9894d1ace0b14361885f1392324c49184e311c50b2e4c8892b12522c54485894d058a272449184e311c611f44c8892b162a242c494894d058a217c4e4892309c60b2c471841f134221ec4ee87d90d461f344a7805f076223e4465891511aa120c4d180f1130526460b48991125105a606b80df02d126464a682c510be264442084c50966131c18d890b12da31c4333847914262aac2d185bd0e12180c4918d1d128a1c5a4c8c94d058a217c0b9899111c62a146258b78932305cc4c889f1121611e448a8a131556187c3858433137d27c60b9894d058a217c47c88cb1036130425784e312da31c44918d1d1afe16344b387030e161c244a789970d421a7c37e813513d621ec14481a70b6207dc0368071047e25240f08b1904561bd468449eb863234fa0b4c1691215279626384b318e225b41728d3e93bb27a432d88950b4626624c7c027103a263a4e4c5ad1391276602982c51159273e1758b169393146c42f8d7f1a3a313a4dac693135a0c9c5db49b18c6a2b124d0c3030b6a2a42014c8e300a622b423c80c91196206c49d87490eda114c15a8b5d0052268445bc1a9116e2c5a4d7c63500a622b449185ad151e34744d0c2c510bd266e1828adc80df03ac074806e9333009c18b881d0a92130c258877518e201f436b499385e20ac20c9c305032526462448914931f01ec03e807f13ae1dd424d8c68931b223c354822d026e09424c1cc171ab2043416080db0196221a2a1c47d00be150a31cc6390ca51a9e19c86a6913b19044d842f585ea227208ac4bb095625b46988c708177045405d498181ee05940854979895631c20d9c2890366300a4b6c6470c8a31c24b4c8f91196206c33c848d1256327447149619256257e33c892892af1e544a0495392560c144a8c4b910811a0e1828682929b014c456449b8c9a192c638427d92d209f20a6c14d02a602ec24d893c880b1604202494b8b122ff24a0c5ad0ada149a49fc8b107f316d431a83f8925f05cc2a1490386460afa0c8c50d14b102de32082cf1422044c08a8b0a804b098c0128333141635a4508866f016e064459a40fd817a03f23fdc28915a9197604988668b7716ec12083ef0a5d078e2ec81e30a95017602e84218522082a081c1030b061082081c4210cba040c25b87c48cbb19742878da28cbb28242de8da2820727142868b0d0cee1974081866114111086650884a8207143430e889f08fa107c3fd8a3308420ebc21d892f0c36040c44083330fd61b0448187131586134c27344218a1a187469a8b85041e10823e2c3b10f8924be30f84e119ea0ec4650884b09061dfc340889f08fa10ec450889b0f021e344bf86a3098a20b40b980d7021633ec088805b125e0ce454b82b5035e06b44558cbf10cd24be078846d09a6265c4a78673057a176c5ff82b48fd70ccc3f54903890610ec30f8785098a20b40b980d7065523fe3208c1891f7171c2df8b589183219c5f688bd8362081a32ec65d0d0122166d6886688cf119c1d7410f80b605ec0874815860625b2049c5c10125037606e8aac852b15ac14a45658a0215944ab8b6e8fff28b415947c793b20ada35dc64b0d751f1667a88a68ebf2a1c329475185220a044d643078b6a0c1c32d47338c96186a1a6c67d138a122c1a647319aa621aa396c30f1b311cae0df82ed05611b5e119829904a11aa6188888f045a357a34ec58315cd1a2e33b8000846f08dc16d46638e8a2c5a12cc0df01ae22940e9c4c51059030e45781d31162030c172875083a7198c0e988ab04b2212c06182e50192069427182b9113e1c2c38486c90d3e1d7c4168a5b0e65198e06480c305ca069415c893b0fa6198c35a88b089c71234173842f14bd074e12c80c30072069428d81d319b20b9406480ed05720c7449d88b1066b1f4c5914259915e030c19a81c301920b940d282b90e12251443381c511562e1c45682590dae0cd400a80390186)) (q (ReplayFast.packedGroup 6 0x13e0f78556809b135c0a484ea80971234232404181ae3242014c4830021004e06b830505650046048846e801315b41be85ad08961804301875e80070be40018009002600443be882100a2013424182608007002400980110ec61664046808b010a271c020804b0e7e0e840a680130012004441086790f5218d4001801b083e11dc0458051009a30b43b280290efa175c30f89c3146e134c31484731976168c2ef8cb68097004c00480111042012c244877c80971664001808508622084028804b00120e3c2c082268083004c00880090efa0214046808b138e1d8c00188210b32014402580410eca0e94666873f0912013a020c0110012004c410808b0efa187c3b1800300a201345b8800d008218bc51b404180260024008877d10422dc439f805f0b320e84042808d0116271c06f8003003611e40d980410f5106ce0098009002220845b8873f03ee06940d941f794760cb437541b3802600240088003003616644108b7107421cfc30f8051009a14ec46685a30c2a11cc20f84d30c6a2e02020c013001200443be882116e21cfc001801b00822dcc0d281b1036614ea027c4310791000e41080130012004400184870ef9000e17c80130022002441081f70ec6000c39f849b009e1ef41a6404f8026004400488210ec6000c39f808d011602140288765199a271c192877c800720840fb867d0012004c00887630b32014429e8765009e15ec44a80028a7b00240098011104207dc33e8b710ef9013e3ba88710b461e7c3c98b6e805320640278028834314f40d0434d869a00a23e2c53d0f8906460c88028858714f4161421f843e00a23bfc77f005107660ec80288d4b1a9401449299a5200a2491cb3100510b461688028923b36c401449159b9200a2355c6ab00510036006802892172c6c0144427884e00a21c9c393005102b605680288c27184c01448f98a7a35fa3a9c75300511eb63d680288ab7156c01448d191a200a2479cb4f0051238e580802891972e1401448ad93ea00a227bc4f70051225653d802890f730dc014485f975e00a2420cc0b005120c65c48028904b2eb4014481d96ee00a240dcbd3005120465c98028900f28d40144803943a00a23feca4500511fbe52380288f5727b4014475d938a00a20f8c1f1005107be0f78028875b0eb401445158a2a00a22a6c54d005115d62ba80288c43188401445798af200a22bec57d005115fe2bf80288af715ec01445778aee00a230ec53d0f5507e629e81f88abb157401445578aae00a22aac555005115662ac80288aa7154c01445e38a7a178a2f3c53d0bcd144e28980288a1b143401443b38a7a0eca0fac53d03e90ec629e83b08b1714f42c5459988021662027c82100a2013c30e8d8088970df423b862711e6112a2ccc59905f21fba2ccc013001200440a683d910420234028804f0bca16643ae87fd103a18742ae8615100630a440848038c5e20823fec8210eea20642c088030c5e1ef641088110c3e079402887fd100e004c004804d0022268c23587af09a611ec06f85470dd20a5402e828114351d7604683d90bca16641eb882101160144027804d0aae00a43ae88030eea204440c861f0f7a18c433e8a368f7b2084408861f00be022c0288013001201340088475090e006c26f841f08e6185465d853506ea06941e18b5704d51d7604683d90bca0144027855700521d7440c877583ca2c143cf87930f4e1c64410808d011602146b48a21068e2754412475d80a220840258391079a1224408459980a2013c2af85690aae207217cc0130012004417c814c8937157c4108051009e15ac2b8881d1032187463e42f9858a208217ac361053a0b22165c2ef1b7509ae02f8afe841b036c63541f780260044004814c836717143ae414d80a61e2a014c0291251045631d82f480df0c0c68f40298052276442f4029829a01bc4958029123a207408a82e512a60c141788303143e242c420889510f6062c4c784bd095a31c413582330dae0a642df8361049a248c4eb802f10621ef208ac06f1256045456e416988f6333a0a6c029123a19f44a6411581be242c014891d01ae2542037c94d00de00a448e84b7121501be014891d11aa01bc25d896c80df0454014891d058a19dc247885f076a298431889231afe347425d806f13d625e2037c0df152a1c244a28bb70eb21a7c381894f005223e4465881b10f601bc2d881f705120e0c1c48b9717ca08342ff860300b2300c0a68a78822b00a448e867711c60b1442f8ccd1246045402f847b0762037c48a88d5090e0acc38586c9021a03c423784330ee211ec6b2411580522474172811480df21ec2d88a42805306cc014806f121625340b4847d1252238c48a86791256126c35a80c912c505a6037890b00520b2c0648169125624a435a87d70f120be448a849b891a138421d8cf312460b144e442f98762238c5a284d318da2452165c029036624a433c8add125501be01481b300a62c544b088ac805306cc4a6895f129a0b9440e892b060a0bc41818841112a21ec013898f05961004014890b0962152463885990b7e0a64491824d0e1e24a403781b312d2119421d891480530b2c20085a3129a0b9449582f1112a0c0c43d83051082263c0d984e1103a112406f8ae1159224a425185cb0d52050431a8653151e309c3e981a506ea00a42c083550a6e) (ReplayFast.packedGroup 6 0x40c45584af0982368c416817301ae00cc15a870b12fe1e243658a85113e229c21d861f08ca145c1cb8299055221ac05c82691ae900ce3dc8649034a06e44f3884b01561eec04080330016119430c812c805707b4683401b86660762001c70f005600e41788891060a20f401380030a92006c02988a9065208cc0a682e500fa09442ca8593003a1dd442d8149123606e42b785ad11e2230c40986350d0a194c48f87cd0fb21f4c4a7895512fe1bcc3ca887117ca08d42bd88df04cb06e45bf8b650d120a4445b423591aa00ac2d6877510b615bc5f288f11186155441281db0522316a0a4c0030e1e0ca42a482330b7e0e3c0a6824e80731dd442d802b016200e448d40b18b5a02c201cc0390291075636881d4829320f406b8add005500e6001814900722244387891f0aea0ca42a481d5871e0ffa0a4c91f02921dd442d8569005618d42eb81d50a9609943cf41d580060e9c67a891082931dd40f2885a807300ac31d8707007101462b9826a8073247c3ba885b0056264c0d280030c76310c48d803914da1c3c2ba83ff01ae0ca441e40398eea0cc442d4003923e223c448870f120e053c454830b005618d43288ac5107a000c315835506be0d7401c814900a2354c5704149911e2244387830b03aa00ac328807d049a08cc2008ae10b96354c4dc814883ab1c3c44788910056194412382d9024a2b8201cc907029e22a4001835d06be0d5448f862d0c5600ac31a8ac5107a223c448870f06161dd411a81d500fa00e40e7802f07c20fdc15741d58e1e009c3ba8051003607545778d5318d232bc125c60f048b0fec29942358e1e0c2c12a8a5300fa01443984003923e241c0a788a9005618d4562883d111e22443ba885b0e1e08d413d814d048a090c001870912761a7c3e98653122216b448d883116e2079414a88de800708d43878907029e22a4015891f0c6a2b1441e888f11220534121836d0242050c122835104f6000c06f877510b61a1447888c31026177c15a891b036e06a4418856903ca092c02c820b0dd2163c2a380f109a60582125c5d70ad2053c34b8181152e1d842c786c10f66297412542358006241c0a788a901be00ac31a8ac5107a223c448870f06161dd442d88f111860d8419180b7012e08d415a81a5036e25cc60185a3145508d6483814f1152223c44880b7012e0c8c48f877510b600ac47888c30e061c244a78997128a300c15287b11235000e387888f112200ac48f8635120e053c562883d004e22a406f877510b61a1418588f11186204c0b1835b07420f7c001822d024604dc2d1801b049a00740d281cf056a246c39082af0e161c242b782350d9225144088be519fe2d8a447c907187600aa43bc703129e35a2398c70f004e01f403d801b016e1cc21f0c70f02820f8467448218c3e0eb443d801500210a7e14f8297012920661be84510c0625023bac0530eea22a2012c2f10c7627a41a588eb0f9a253c38d899700491fae11985bf04a515762e8855c8fa3161452843f787f60fdc1e847bd81ca2aaa387c70f10ed1ec649a8575057a076c46a850d0aaa17444e6802a8e1f1c3c49d87d300de00aa387c91f00560c0c4b7870f10b51dd6162891e8ebf143430d472785e224e234dc69b056d1c9646a8515130e1342015c02b123d1b8e2de8d388daf0ce42ed8ab505791996088810d02de2a5a314cd69141607ac07a86e2892b0bbc15843bf816e0b721d1c2891179014615383be805724841d1890700560084586402b8746241c01083a31242241c01588a900a2237c48d881311e20b1442d81b9122207de40880f38ade08d2028c8a9076a0b14157402b9152241c01588970c920d1c1878dad1ad616f443b8caf096620f418080e5118623c46dd870b0e121b243b8869f12222dc416288df11de216c06e8bef0ae60142015c90711521b5c46f80f306320c6c3328877107a18a4286802a81e722a40fb84950c8e12cc33389cb01e620f20fbc1f70cce35ac2de8cae83ef22a436b80df11be183c322865f058a32bc42d83fb00be14cc29c8575034a07da079c8770b46204c46188f1058a03cc42d46d796e22442354c391193d00ae46f82ed11520b1442d81b101ca0adc38586c90e06253c38488c311e223bc02f862917de15d42998b1906ea01c401543a39242014c68683a30d521b5a387c053058a22a2354c053115219144f58877112a1c3c48d8b070d511c3e2de850f1b9d1b5e46f8053115219144f58877098a20f418080d70dae0b1442d805f0e1e246c2de875d0aea117c456470f837e0ae4384869f0ae20a2420c46d780a618a2354c2c510b518a606b88a9058a216c0d8808500be311a2efc8a9058a2a5442d4599950a321458b453d80b62a8211ac1e50a02037c5b582b5173e2b5407b87030e120ea44aa869f0e862cbc13b80590d2d059e153823502cd134600a8231004e04b224dc30501ae2b72225c43b0c42186a001c00313190f8600186d687bf000c35443c980061faa1d2c0030e1d01a600180688537000c14d43a18006223a1c7c00319010dce001872486e3000c3e8436d800629f217cc0030e4d0a66001836c84fb000c1b9426180060f7a113c00307c106ce0018370829b000c14c414980061ec205bc00313ad0256001809481230bcc05b408d8a1a15d429b408b87522f6a042c30109a1014602f827d0219))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b82349c00117d11a4600089ac8d1700045e04681800230221e9c00107a519fe00086908cfb000436c467b80021d6a33bc0010d2d0b7e00082de8cbf000435840838002020a2efc0011611176600087548b870004349456580022d8a28bc001163113ee0008a9a89e7000454b4217800225d202ac88b042e104426681a50c920e84263805501ae037c41c40558002225c48688cf108611e4177892f065a016402a87111631138606f890c8927002c00a81d0842f222c2668861042e192444b84cd039621f41768411029e0e8431986070c22183c29983910666243450984930e06331448b414f899a191c32285c3002e003c00c84110f86053c3c585c503a20b1465944cd8c8e191430784e109e613ec28b85c30b8a005c00c800f099a1b9c595829903620a2429b85810e7e14f606f8705056d145e20884f30c8e191430785390a6a16041fd8da889fb19e434544fb8822191c322860f137a1f0a27cc8091b8d13ce445860f0c8e32cc4dd44e18c8e183c27982c509c113d623d80e5083e346c4f044f380a6191c322860f115e2d642c18a5489c332cc4dd888a89bf107c2eb8cb7047a17ea266c6470c8a192430780170032003c58e829905da14e42e28b2a8823133420844dd80a62d62266c6450c8e31dc30784cd0cbe14ca076c12f01d91336322864718ee183c10b865f0a71104620886450c8e31dc26684e109ba076443086450c8e31dc324860f02e6137c29c81a51356150a26ec4e10c8a191c2c1857509ba130437344e18c92138400385830b0215d4198885089c3191447b44df8c8e32ca208c645082113760ec8649000e19143238c770c1e104423e805f05de2de449786c7034a1d6429c85a3196d136e32386450c92183c3e1888d10ae170c4868581098e236c41c805f05de0fec1d0853908fa069449744cf851206c43828084899b191c322860f0a6614dc2e185c50997006464544c980a6219a25fc5d904fe17ea25ec5770a1a282225dc57b10410c562d6831484c7190413141478c7623620a2c147028912e618287bc896f11f429e41e38ad2078a02ec57300b9043e23e810e850716c414144b589c219fa249c4e1092512b627084ce8957138426544a989c21322218c4e1086110b6270842c891f138426f448b89c21332001c4fd000506360c68002830b0614001448789b6000a242c4ad000511fe2558002885712a4001442988fe000a206c4850005102e27d8002881310ac001440789e6000a1f0c4dd00050f7e27a8002878312d400143bd897a000a1d0c4bb00050d362148002868312e400141898312000a195c4bf00050ca627c8002855f19f400142a5890e000a135c48b0005062e0c5800284d319dc00141d38cf6000a0b8c401191d05362de8a08807f170c42f40318c420eb42ac4001800223f2010c1cb032100060e9826910a600040a688d7004223a406f8ccd11ea14342ba834d000605c43a7897f0d460ad45098a5b192606940d882e5106a058c418853711a221bc01d80310b8a00fa0b8c00104d2053442988d7004223a466688f5069a000c2048b16804323b41348853029a235c02f8021000223542048407090610ec318875d0abe23d40dc8171162e0ef40018375097212dc2328835120203242d683050d3505c613488530042000447684830eba23d40dc88d50c62157c21d874f0e8e25fc3c98a950192035c232883506ea131466e8900829b0084000881111d9008613488530002102c206840904d6000c0a68901004223a469387e50e9a2c5c46b88ed075a33d2010c26b0042000a049c48f0005008623c826b000619446088781132e05c2000c0930002008415288530816103420481e51a4e15a44ca42a5858a23f2049c09304d723f433e81d28127008432888fd081a10240e988ed169a0b142af885303ca152c3d087e102e1008648080210126235c23e847b000612dc47441d380a62282049c8fd1202074c33b809315b623b2049c8fd0abe161c2c0885311ea14040dc80930f4e25fc25b82b501be23a20e9c02111fa240420684090006053423c88e911da047456d8b7110a6157c47a85010aca06e404985a30b621e9c437897f098a360c41a84951111008648081d311d2008442988fd04d3014c16288a0804323b447e8269004223f4204867916e223d406f8b9e84d31034204840711ae15ac02f83c10e8a25540f2854a804300844504235818e35ea0e9c90103a6076625b800283a730443c0895511fa2404270814d0816103420389c30bfe024c2af88ed15b60ec467a414d8cf200020a4c6ef074502ae180896a8127102420685448073225438086308067154c4658593115900060298ca1006622bc3408001109600e4231877e8073212c3e2811d114d00ce01c88af000200cc44b84c5105a118c06b82b30e061af43208333114e10ec6624033800213140198093000220b405584af0cb902ae45780ab000100ce0498001115e00cc43384c5105a02ae231800302e6035c01c88af0002040c45581bf0b620ae4453870b0e12187c3648789128a0cac6828aeb19e900ce0008313098a00ca049c001011310ec4534039800200e418081d280730004262886705ca00046908033095e024a019c649000213042578da30f7200cc2488251006a0204044808700720aa4153878a80730d0416d4033915e00040018d830c5a) (ReplayFast.packedGroup 6 0x14da2b5c47d00be15ac0f28935147632d414a825b035206dc312c05909e5133e06b84b910fa21a43f8855f0b0215d443681e500be11f45bc8cb50d821b1c07b80f5129e1a7c49a8a3b00b20a5412d8812888f015418d86670966111a25cc87d09920abc312888b111212e4267826b001a21f425c826b10e6132415786251116211c444886d199a21e225cc87d09920abc25c887f0c4a2224436888b108e1d7443c8ccd0d05189643e862510fa19c4450c61f10e919c6264887d097221fc15783430c620b1442381e5114221e42c0805510da0ec402f887503b221cc23d80df196a03c4235846f090e10cc223867105ca2aaa223c5bd088d228643e84c9058a211c28d88a910da0ec445048a990fa13241628847037212e443f87f1076a03cc341c1d910e512e643e84b90c4b0a9443a44b990fa13241628847117a12e44368581115215ea25cc87d117a18942af84c9058a211c1a187f1076a017c34185750762079443a88c110e6037c23d8cb501e203dc235846f09a610cc25c86350a8e1a1436086e9022201640c048c190fa13241628847117a157c312868310ea0ed42ba83b112fa268c21d8487193211940088c77018e0cc410888968d07211c43c8b41199a21cc43c83410d0620a245ec87d09920abc6a58874916f2dc443a48a99a0221e2450c875076a21e443e8325199a21ca448c2c5108d223e1358630911b0574567848e894b129443f488b90fa0b1426448898126248a036c07100da0242443c4291345221618c8d3c822b26cc08a486f8e161c243b8894516d9216e2d4869090a7045c0898690907b014c453409191920242367c6cf023d1e8621f81b283df14540f780308a7f076c2af85d10a7e18843d04835964a184e01886131043076c56c412982520b62409cd510b851f460e687d08f77143429a409d82160274086467f8cfe2c4a2dcc5b90f750a2e0db80db0569022e07b85c309e61ce4045412785520efc093809481c7038c1c4828b1b21200e1b0861913511f9623c80df151e215454c47c588f2037c0dc89828f7b0c0c58a41bb83762d823ddc1bf189d1ec62ba87a18a1a1552210c4f319da197a02cc059084108f62fd823d0be91dd62c289de8e83076c07888028e0f133c049800c830b11fc1d087c2800706141f080028d7f18841d68ace831b06140c680948d53014c45244f9854a18c226ec9051022236a26dc0650431133e04982a5075d1336325864d0f85129e253848e899705ac340445183620a241dc441181ae133a1dccb6516ae2c5a1dbc7410ef509b614886d880f31cec2ec401f803e0fb403c424b8126297a111c26b04d218c20a7c14f114a118c081418f8d1a170a0a7c18f114e112427e8b71113e187c0a785c510ce0c0406f84cf1096160c31884f50549063e0a785bd04da20b204ec09d0301053e02a814f1096063c45284fd0cce0b94111875d0ad2092c072882d063a219c4b781e50e121a7c460424b829e212c0c784fd04461d742b480550cce092c416831d10ce2fb40d88aec8497063c27e82230eba22940a7884b025e092c381870b0e12253c3b8869f076e1604312889f0762229c567841107422d642658451089a0dd41dc8abd034a28ea265c4330c0611bc0788ba68823229c23b844d08660f9e23781e515b10ede35e8630844701540c784fd0cce0b94452814f109618bc111826d105a03946b386c3114e12241528a77113d092e4168085110a3682122c5330a6a0dd40d28d9708a5088e27e83d90a1e02a45b888a6831f040c317818e829f160c0a78103031f1afc6d1414f8b06226c3fc8055114a13f406f866705ca284c3858771114e047430f889f0c6211ec152845302ea2ed41ba85330a7622b428781a50e0e09b41db892f1059015630786450c8e053c02a818f058a160c12284dc831f10440c784db0822053c322864704961f0a0c7c4cd031e071c1f3864900aa001c323864504461b9c42884c70742209c17784f487cf01540a784cd0c8e191430785810d5214cc00b83a48447053c208860f044614cc1fd80a88447015426681a50aea192400380df09f20ad20c7c6450c8e13342658493029e183c0c783a50a661aa402a8575082213f43248007099a06943038611098e088c06f82b50e161b24381894f0eea1ec2111c575076218bc0088858831f015432480070c8a191c26684cb0d520f9c0d28633031e1e8442387ed109a214426382ed104e039415b87030e16253c38d86c90ee211ec1998bfb01762ed4166821b04461d54340816f19f51e86266841100aa13f432480070c8a191c26586a9034a1e84263882905de039415b87030e16253c36487b1905203944368a5b1b8e1d7415289148f43133432286470996053c02a8649000e183c3ba857504891dd627c8a4c8d5301540a7860f0d51099602988ae800300041324665800219920fbc00103ed03ce00080f28ec300044da475b80022f0a3a8c0010ea113b600084ec812300040484755800224f2098c0010261018600080608143000405040438002010a398c001194518fe000863e8137000404d472180023012387c00116951bfe00086fe8e0f00044ed4705800233e21bcc00106f11c060008c9c8ddf000468446e1800232aa36cc001110d1ae600086b88d9700045fc432f80020cba0c0c00103011ac60008bea8d37000460146978002)) (q (ReplayFast.packedGroup 6 0x157c0ed804703f6155c2a885590c1e185c28985e504e20b6c003856f124e231c31a83db004923c60f281db0ade15cc4768053113e1fbc45348ef8ade23b602988aa91bf237c474c56f1249237e28d81e503b615cc34c43db8b6a0f6a46cc57311b5071e0e3808a802b15cc473400b8016005400b88d103a2171c1fd88ac86b715cc419435786ae0d6c12848d78032003c00b836e907b16d41818a2d1471208661c899284fb145413e47ab89120eb42bd87ab104215620ddc61f107906ae2b788bf03ca235c374870300b206ec46c84f3035608240808a9491b3235c37481e50502332246bc1e512aa2c12461c9e318fd211e0da85710512107c42341cb8396022a3a8c43d11f62cda2e9c5070ba514261998a1083bf14240ef44f98c3e13e2378c6410666371c4c486748bd311f458b85990e8e1d240b5895b0f0a1edc6098653168a169c2f484d50ea231fa105c6350ae6017c23e820b0dd61bc4376895b0f121edc60986530bd231fa460c375094900ce2868032917b23542ba8550916f05cc06c89e11896042a454c33b0db20b02313c47b06fa18d42d686270ca6180c4ab87d2914b07944a78955130a0b0428484f2914316b4563489184f60a241b0830b8616022a356c2bb00b206ec279467b8d5a19ea445c5a30b6221fe6c1808a80d301a46b7487d8c321844220844305b62bf41b98233073a003a438c79f10e121e618c808a8e4314041be83830e4110a621d842890eb1ce43ad4497892e139a439c4d5189910a621483c890db0a3451248678dca245a2cfc4c510d2022c433859f11b62434432c8111209167e452831b0b3e24244328b0710ad219e43388a490d3131448684c50116219442b88a50636202c45d83b50ca234442cf8909168235c41448b0716ca16c437589370f262dfc1068be50d121cf419583ab08a1219e33c890c90cb243416288a48b3f015426386670966167a423c5b113de2d92414c1e5074520763ac8cb68fe3112c48b401b8c82006a211c4230bf91d7e5da8754846f192c1538236825b192430c8441088628bc09645cd8c1e144c3338d6b0b9905560b5833b02a91d5e1d681f70c422b3a399c0d50ac91b9625781f78c4207da363c50d100e28240d285a3187d1a0e21d86211989055607b864309ae05520adc15b094d19c602d84f28c731b942e145eb8a220a9c30d40a78bee029c2fa44c98d261a6a25cc0550ebd07de21d848103ed029e05386fe83fb0e5421d846501920d2a0f7c57f03dd07de1d687ab02ba25f20a3c5130e65022e0fb887f0992022c24d88288117022c0fb887f097221f443487f10c6a18ac3168623058a211c342814710e611e406f87c510ea21e41bf895507ce0e9c20c881b10da107c5b98599035206dc0fe85df82f613ca20cc56915c90f9e4cb85510b1e1d5c5dd414790fa0b14423808b0c460d541ac862d0c5607dc43f841910ea177c1f3855110ca051c43c45df887607dc43f86350d0a12e443e8869074e0eb4436847d083e2c5c3a2874f0e8e33144bf86a312b60cec14586570ad606a41568b6709e607f4571456b962e1d3c4bf828b0de6017c2b983b9056a082414880cb0db115462868553119624742c988308833211c0fb887f0662340444b887910ea21f421d83e70762130c1ca8d6f1aee12c44278b2b1aba0dba1f3c43b109e00a21bfc7030ed21f3415a845315a62e6a0aec15d091d0de65b38c4b185d07f602f8573021a32d436381e503fa15d440e408b83ee21fc25c887d10d21fc4029886706f221b4162884710ea2dc44088879168215840f289d50b5a1f1453787910f3621cc140829112aa25fc1bf828b01150dfe029886710fa0b14423837910da07dc43f84e3112a21e40f289d519fa0b021bcc05310ce21f41bc889083bf077c4fb43798ae6017c25c841f08fa1064148837907ce21cc06f8c6303ee21fc25c805310ce1064148837907ce21cc58a82e501be09ec23e88690fe20dfc1bb855112860cb46ab85a70141154643487110d8629740b1836106461a6a1bcc57300be07ec25c841f08fa07dc43f88690fe221e45a083790d861bac3a3820907860e0460b86d90196177c4bd43798b5a15cc49b879312b62dfc5f28a01176e18e41bc43e790fa15cc02f84b9083e11f41f387150dbe15421f3c87d0ad622841da83b110fa21d4241843b07cd15ae43e875d090621d2223c039123910662b984b9083e07dc43f887d08322b1c2fd85a30b5a21e422388730ad61d3c3798b65034a175c418456b90fa15cc02f84b9083e11f42a8ca4907860e9c1ba84a510e9133e2ba88ac894b187c241843b1a29111e2b984b9083e07dc43f84190bf62b1c2d9847d10d21fc4223878d0bd1111e25c80df0ae6017c23e88690d461bcc5b3810d16ca082c0db85de883315cc02f84b9083e11f443e87bf0f6e1bcc3a4841916ca082c1e18879034a0dd40f2808c83ef132443e82c5099e20a422388751682211c43c81f710da33342a841f78ca2129443e87f1076a07dc2a8c4c510e5133e22388790ca2129443e84b901ae133c4238b41152a1c0c385870912aa1b2434f894516f221b443a88110aa228f42f58b6e899f0b1443e444790fa0b1443e8651094a111c41488b7108e133c06b887d097221a4436805f08fa2de436086c7129e1a7c36f856b11aa14342b9841f14920f0c1d38375123a) (ReplayFast.packedGroup 6 0x20e417383a70766106421d87a71a8225fc38c86f301920a2c15a853100b20fbe0d484f287cf24ac4138d01107e18d406f847910760dfc4aa83e7074e10621adc92b104e091c4228d01107e1604029882d055e13e441d424780a620b433c83b50bae24ac413833110560d1c2d1812b107e01244ac824682572dc441d400180a620b40008839025620cc1ad88450cf2204441d435b825620cc495882706b620ec3e283ad117a20fa1adc053105a0c5615788888257014c416892b104e20bc3f48ccd107e15d445e83a70256211431a85e9041b0abc48f412b8aea19e448f845101150006029882d1256209c224812b10660d6c106883f0f920004422867903b2211c123c7510bb90006495882700be20bc3f486350b5a34b438886eb041207742d686350f2e194c1c087d912fe0002106c83311aa014c416892b104e20bc2ba88bd04e20e9c01c847d162e19e43a2874f0e8e21144a786a702aa25fc351895b0c6a15ac145865703520ab40ff8b6709e504ae46a8053105a24ac44a857b06aa19e41ac8845041a20fc2a886c7100e12f45748303038e073c2df85c7048e0dbc3b3812b05b1083644a844900a620b433c88450b5a24ac41381b90ade18d434282af105e1fa418a87970ca61f343ec87d302aa25fc3ca828b16fe2f94106868907de2f3432f492b858a24aa3cec79d196d24ae029882c8c4b175c31a856903ca17dc4ce87b30f7e0ce44aa858f12fe1bcc0ef828b0c491b1623e86c50221228e2b68850841b1fa441781b90b5a15bc3cb83150ca61d343ec87d312fe1e545bf8d0b17ca0834344838b0e7a228a33dc1c70cf524861828b148be3037c18285f108a5247e46a82710aad150e0d881730602150a079c0d71acd012606f8b9f009206e4079444d9ad634cc23f8b5881a310dc068844c8a970e9c3d2854a9237227c33c88e68e430e243904911967e2b6a483cadb114d24062d68cd291fb2a146258c9291f70e9c3a28a4891e3120c25683fb08c91d4632288f08b13162429a431998da229a045c31901150d5e1ab808a8b9b1d44045423b84761732434c23b10d1167e11d859e90fb21f40454885910a022a47acd8f01151fae3f5808a83ab075404547258e4a022a268c4d101150a7e14f808a892708ec24940218042022a213c42701151eb63d6808a91e327ac04542f585ea022a1a4c23b0691237e69d808a8d3b1a7404546d18da2022a462c8fb0115223e6aa808a878b0f1404545498a92022a1f2c3e501150ffe1ff808a817302e404540e781ce022a168c2d101151246248808a850b0a14045487584762832435cc590115213e4f9808a804f009c045439d873a022a2c4c58901151ff657e808a87fb0ff404547f19572022a137c23b04dd067611d819c871f0e3c04547b984762fb2383c7b901151b66435808a86db0db404542f985f2022a35ccabb011517d611d8abe80f701ec045422f845e022a121c24301150a5e14b808a846708cc04545cf8476173a2e0c5c1011516fe2df808a848f091c045407d80fa022a118c23101150c7618e808a853b0a7404541d18476074211cc23b0471094e129808a84a30944045407f80fe022a2e3c5c7011517262e4808a849f093c045425584aa022a2e2c5c501150c4e189808a8393072404541c38386022a0e7c1cf01150a86150808a862f0c5c04543118622022a190c23b064103360668ab28be317c43b9431980aa364a116c22d011505460a98150849b09340454149863217d40a4808a8cf7252c04545718b4617142b885f68beb0b9418c896f011515c6144808a8abb21d41d5453f929e265c6b4866f03b6157224cc5b113f50fb61468240803f05cc36486a10f12044409a813309d613c404c801f07da126433d4385858a216215dc6070c1a182446a87f084bb17f412e85f4840715a42eb841f083a25544cb887303c619b42ff863d0a8a19f446241e38ad2175c20f8425083a135c35c850713a6289c0f14129867e04a2100c47f1b0901de6b88489122501a603488f111be080c10081e503c2076c02381fb070a19e41578707056a15bc381870b1276265c36487710fa615c423c8bd5021a305c5b380f1057603d436c87fd1ae2245429f80768ffb11e45ea8bb50ffa24646d980768ae3157c2b889088e0f01a40f2855f03b6037c383857191b214340188904870b01a40f288df0ae2037c1c2457191be0794427875d08ea076c46a87b10ba215c403482030402078402382b50e061c2c4cb86c90ee2043460b8b6706d20aec07a86d900ee0e1643288d880ef2ed4656838500ed213e2b8806911be080c10081e5056a1c2c36487710ade231c48484791226043460b8b67102203d436c80dd11c11c1e2b78c0c8ae307ec0f288df00d2155c2af857109f2244a2b8c8df0ae21c1c04982a511b91c1e46f81e511aa157c31845578e0e1d72138c2af111d01a603482710ae622ca138c06911e2237c2af81e511aa155c24186311ae20d541ac82710cf20804023857311ce18d40c983db06b6022c0128897004e213c1b781cf073e02322abc06911be079446a855f03b60ebc2ac850d1ae101a60f288df112a23c41aa835904e20eb433c8201123218d41ed808b03ca237c44a88f106aa0d6413883ad091a080402381930aae225c41d802700d2213c1b74557917e0092138c8df11e219e40f288d50402))) (q (q (ReplayFast.packedGroup 6 0x22c448584490f7602344688375013e00ec0af834f1189057e44f847b116217c406f87ff08f6037c1728899024a0004242816302bd04561998114869f22c42da88750d0d0c8606b834e825f04bc19044ab825e12aa245c12f09590506097848a810304bc04040018282000218ec31d000106260c4800086570cac00043bd877a0002242c4850001060e0c1800080f701ec000413f827e000203ec07d000104ee09d800081d703ac0004187830e0002262c4c500010c36186800086370c6c00040e981d2000203fc07f0001130e2618000898f131c0004125824a000209cc139000104f609e8000824304840004137826e0002091c123000119c6240898a8ccb273c0c042f385e61b1a048c2f3012102765d1809c8c87187c3d5406d85e601b2285c3391b8912ee24484ba8097235402540f3860a03ca100c1d30401113602a844c86d70dac285460b88f222da2f2c2a70e4900a630f802880eb0c0403a4049999a01222dcc56d114112662b784988b13071c2c444d1860616e2259c47913c1111e19d8642888b193422243eb854e134201cc42f00710536287814c81bb11ec06e425980a609621f4c50f0ecd0f5e46a87b0862321e46ca42bd80a63442142c87f07422a2a13ac1cb1519041649b895b0562196c0d2810483e708cc16c41d586ce19c4552413581b205cc09a415b86220002082c5a30f7501de1f483eb0a5d009e06b80df10d2000200ac0d70109002e474800b020a07ec47c8d71062a002c00a856f121204140fd88f911aa35c42af891300ee20441d6867906b20d544938c3b0f7a248444b8001004e056c43d80c50c1e185c46f410591de002e00a80530abe04140f9860b0d560ebc0ea800b00d30abc27c400b802a04140f988d901be182c286855f03f601a431a8c3b0f7a2484332889700020dd40138c270b4620c405483a507ae0f640054069802a04140f988d908f2037c305851b00a6157c13a85731002239c034821f09ee022c1fa81b1056a1c0c38584b3129e1b243b8878900020af45b389e102e61a4c20e8735181d09d62b9891a83e7111c082c55f0ad2041428683b50a36245c34c88e304ea07ca106cd6910120b2a102c30b05b507ce2f2859303f607cc3dd41d78b6a075a082c56903f6206c02988a70ad207ec40d8105002a2412082c0df0ad2146c00a855f03f601a440d880f041a11e4142891909fa022c14481b1056a2dac381870b0e12253c36487710f121a7c15e8b67040a1a4c08287351262303a142c1fb041a11e406f863507f22b14692800118760dfc44b894f004e0af4191866507220e6414c8c690c9a0a12332c50d099e14dc2d181a5151d0ba63678692802b15a400a403398aa000200ac2e90cca00542af856f124a0e5401983ad122d19962b482ba8a9321dc4b342e9802a07ec174842f11aa0b9c47c42e98abe0054246863100a607ec2b4856f05d209c433c85491226012c1fc89188a9312343ab404b872a0b9c2868807097a071c0e785c70b7e1e841b788d700960304250898685d312344558103097a2cfc21582e911890056029855f0c16111c46a801504e207562b9889e802b35c400a860b088e235428686350ca2014c2af81fb0ae62004459889f117a00e41d78359087619940128747112e152400088f1032607540d28ce48a93009c2a484c30e7e0fd43b3c5bf11e91d1e21d8025112e193430d8371073e073c29b44478ae6239200ac60b088e0052305c1fb051d111e029855f0a1a111c3dd85bd0ae6239448d88d50072232a223c50d00a6157c0fd857311ca246c46a84468bd312cc00044b18962000229fc60b0c2a190429f42cd81ae1252114c2cd059e08a408b85e8809f24a40278621075d1c4e06c8bb4830b07640c246c7859a307410d885286ef0ddc3aa466583620f6a32fccc310c5091e44f82471161195e14f81c9049915062a086e88c5f0724447462399ce218a2fec43b0902350228ec2691111113e301851d089d17a61e986f88bbb0e8423f8bf10cba199a174c053127e212a0a2c151028a0ba2100c751074208021d1c1e505ee0e8c375893712dd167e19986410d06229a0a9c153014d0d061a08a048ad70ccc3fb40af815e10c218bc31700010d3e4c086d70cca0d3c10b455182f60d3c08842f785ee0c042cf8000892b0d0400043e78c022592123c2890b6a2ef203ac289036201d20c5c18b000108d644b81b909290006000884284171b5c37f85fc82fb23d43d0414983ca0522096c5d70c6a07942c78531174e33c437487b30f9a1c4c283833b00ba31fc60987e11ac613b2095c94505050006495882700a620b400085d703ca04ac419883b0762017c30f824704160abc152823501be11ec65a80f108de11ac30c86110886134c0be86f11056154416e812d0646211449a863507cd15461728c4906150f9e38987e1177508d64958827107208d41adc331000d091e419892b104e20fc1928ccd1071082e49588270002014c4168331105604ac419847d1076187c02f83b103ca15a42eb882f0fd208d441c80df16e632d40db81b101e20c2c0ad862d0c5e022c422863504160dfc34282911149056e237846b0c321844220815b05ba0cfc24742358c3e120c21d84a512fa268c00886bb093a08d2095c92b104e00040f28569105e091c42286351a021a1441f858106b604ac316862307ce) (ReplayFast.packedGroup 6 0x212a0f8c0090d5203240ac88ab16b231dc0f88231113e088c462869d0782084e109884a844707c41188223113d08c60ac81631155088e05588b10b6a075c00486a90f9e0f020f8c00909861aa20ebc0ab10ea226441b82e502b222ac00486a9037612c40e184c316b1070e1f4864b07d61e846e641a38bae31120c4c43f0311068605588b10c6618ec2f58880811302242324189871e1732032c3cd078e019421841598ac202ac458815909a207ec2d685010ff218d40c481538bae1f343ea8955132e1d644998bbb02a62dd20c4c0ab156222c20acc0ab11623404425414f82b608c41f5812505c1040e00484630d5102be65287be8157002435484630156002435481031156075c0df81bb02b2229c0c4843b015e053c189888083131844324814f110105660dd80ab00121aa408188ab0346070c42540af837602ac00486a9020622ac453843b029e220405783b116f5053e2eb88ff0fce1f8c38c874b08e2282a057c1bb114e02ac00486a90206053c2eb8189015e185c0d082db05c2056406284a70ce1053e00481d90d5102ae00486a911aa07c411180090d5202ac4408293114e1e0437282be8157229c0a7870300121aa437280aa829f0024354894f052e0a7c055c89f083e053c455856d0c92002435484c5098212bc6d1825902e602ac28982b5150a1c1c32e81a50f0e168424887590ba2306a14fc0090d521c2c3c4829f057f227c54484c4853f253c00486a9052f368c28988a70876190a149c0090d52118c2cf42738d3e2514412426981ae084e0b988fc83e315f416341d780121aa445381d704b20ad20ebc5010ac21c0c3848955128a29fc29583a71181070e2c38d7916f6229a0d1c1b9031221c449b80d70569062600484c50d5102be00486a9091a02bc0b188ab0a0215842a283a7037618c459f81bb00121aa425788a7087631b40aec15d08dd02be05781631156229c56d879f0f262e1c3d3897f00121aa406b80f3116213046d18bf10cc20ad415981b905de212c440849104660a5c2f385a0815f058c45585010ac20024354848d034a030c057837503120e9c2a28dd70f3d062600486a9091a030c0578459114e187c636888d08dd02be232843b07660f341e38acd015d058e00486a9091a040c1ca858101a6058c6e789df0186119424f84010915058e00486a9091a040c0698609167e297a069c58100121aa41ca848d0856034c1e383b30bfa0f040618b590a1e14da069c0090d5210ac2c08395091a0d345ac850f13be030c671840b14bd028606f80a08173037c2738b810f0616cc2d380a192860284196405d883e11dc0f288050bae18d434285b30b4e270c4e98d6311860172056c47b00be308452e409d90ea1f2a049c123017100ee27e892280130b1c01d88ab0126227c1be856d01be11ec0af87f9114e112444d8009054a02742d688b109fa17743bf82e5063a140450980d30f8e1c2c19387710e261d6a04ec093113e1fe401d88ab114e0df42b680df08f6057c00481bb113621bc15a89a7035e02743c887990e9a1dc41398bf70866180434a86890e860a946628af50d260eac50a409d807622ac06f8093113e15b41be847b10de0ad40d789a70ff2229c0af8009054a06ec44d8b6d0ac61da43b9876f0efe253c35186df0eb2075c0b186d7142a13cc15f833b013900262248093113e00ec4558009116213f420f87f9037611ec06f856d06fa226c0568a631bc21da43b9876f129e25fc36f8945056a0eec0d781630b46222c333888117e20b2c2634163874e0df42b185270afa0eac27f873d0ab21a240ed824882bf16c40df886f056902b6172831d142625dc53340938b0e112404988b109fa241a049c093007622ac44d87f90b5a18d432987cd0fb21f4c3ea87d7129e265c4bf876d0f2a1d643c480df08f20ad40268bb5185e309c0028b5d0a46028e36b87608127024c2c3803b1156037c051816302be02b40918189038607243c5418982420a7c092812302b6068c0f883eb0f1601f431780950312102405941f1824a056c32582d716b201fc12641a380c60194109878b05f20fac153860f0345057e0af81d7889213f44d888b082c706fc15a8709128a2e1c28e81d71161028e06f80931102028c27f850111aa14744588a6d00361c0a051c88101be11240af84fd116222642d683e70145057e0dd8630815b229c0ad80930b0e00ec45584490c3e2b6c27e88b1015a1eb40af8619088611040d980b907262d620afc3ad04d102b62d686350a0202b457a80e78f9a194a056c6190866184416e860506461f7c5ba403b8b06058c073815f05ca07c441b887500760ffc0568391090a2d62056c53b090a231201dc15f01ce058c056858307620b940f888750076182430a88a7054a13e4134c3df08d107c6134844c82bf0a4c0a788b081cf053c4588b15029e22c40b1858305ca0c0c41b889907fe039c0908125053e23145ac807f04a9039e0a788b105ca2264453830303e2227c20f80ad076206ec23c80df02c6160c2eb8635138600ec269860f0c2a185c239837f05ba03c44a789028077112429b8535119a039c1ba809f0b4600ec0af41f1829e160c48888a682c7072c0a788b1034a037c0eb40ad829e22c406f834f0a1a058c2c187bb114e1fbc05681f11539058e0a788b101be058c1a7c1a503ae072a0b1c583029e)) (q (ReplayFast.packedGroup 6 0x1bac3c187df17ba35840d040b98c6a1a1423c805d083e23f405c817b0cca19ac3a48bc4819b0054493863510ba1a1440b891308f2231c3fb881111c2017c47e8b7302f606dc0d481bb09e6043204bc015124e18d442e8685102e244c23c88c7064602dc3fb8097102206ec47080ad80be02b45b980cd1025060607480eb0ec905f6492817d055e23b20bec17d1126125400a8927181a0d2a0bec92500a612540ad88ab03160b1442e8015124e18d4342818102fa0d841b6812105b208cc24283bd1b0905f600a89270c6a217419187f702f906064558c0d12120b1442e88c7102e23840d18323016e025c0dd80ad030229720ddc6c10d86253c49b828b0d35068e0ad818b06c20a841b6891300070a9400183bd081d005647680150cf224920a4c5950b26238a08ec2a7029d005600a80dd858a249200fc47901be1ecc3da899712860cb44398b5d08a603740d68376802b052400f8925023a005442e88f91ae205f64088912802b21741448acb02fa242426280150a861c24470869f105222520bec85d1226037c29e8ad511c20794408414990ba007c4928289159604740ec885d1212303429e88e1111223e4576401f90ba21e400f85c10b9236142578c0d1212191c08e8925040205f424f849d08f2359c361804116f203c447089131022187c1618ada823b249442e8913023a0bdc565828901be0cb43758b6511c2204447c8828823b249448982e5003e1d442e48d850c8e12bc220820102fa2424606849d02e611e430f885d153e2384408848911f207944df84690bae152a00fc925003e1914333831b0ea20f8c1ec81a30956070c444891300d204742af814910b9068e49283471126007c32286670636068c47088950662217408e8912834706ec3a8401f8346361400f84c11211070e47081bb88220b1442e401f83463614263872d11260bbc32083330386199c1d086110c0e06ec07288c71b76244c381870b198a265c23a80a5003d070e43c872d1126131c1d081bb85de06ea0d1c5e908fe068c1728879061e224c257890903770ccc46388171b761c0c385871b0d4201b409a41a38c8e199a0d0c6910eaa03d46ac419f877e048404a4189830e02520bec6671ad617042f48d8482c7056c09082dc82b324942b688e48277110c3e881b282530aa409182dc820b0c4403d807d016e1ff43d482a902460efa081cacd013902461998091070e0bca076c93b0561034e2428b0e81870bb444b40bf97520f2a055c19d0bea1552047c3e3011e08e4094409d878e33ac1e740898a2a067a01bc4d301e21d4a004c037013a002435480890186023445580ab116216b406480bf0ffd022601b81030012022435440bf806e040c00486a9011202ac44c883705ca002435480eb01d21e2c26184b1027635745ac40af92760cd201bc037015622c400486a9015e22ac2d683fb16b212c441b80bf0cb503060dc8a0f140102be01b80090d5231dc04e88d50a1a0e7c05588b1094212c44c383711102035c1a54037813a235405580090d520f8c01b839508b202bc172889910ea070a057c09d0aea02ac45881050182164c05740c18f061c4444f809d02061d742ba851311aa154c2aa83af03b60b04078846d09a60f7c20f847d09cd02fe05580ed116100de4558375017e027428988d5015622c400486a908b2186c06082e50682226443a85e5055208cc1d2878b072e00dc44f824d0ada09ec2dc87b50f26256c48040c180121aa404e851311aa0dd405f84590c3602ac45888ab0b5a040c06082a705521e2c1cb889f0ada034c425877f167e04be591849501db1f644bf801281a706e43fa40c1815622c445585ad013a144c440863b0cb21f3405588b10c76027446a80c0817f027428988d5015622c4319864b0b2e220444c80bf11562a0c3e680c18f2e212c2be801a817f02ac458809d015f20c40d288ea813b02ac458810300121aa40ac88ab03ae027405f80af0c2218cc6a086b507621f344cb8bbb09a60c6205fc09d02b222ac08180ab1162002435480bf08ca314421e8b590782130c20082310a66227c2af8583083e212c4d083fd02f902fe0ac88ab00121aa41ca8c770762127418c40af82b222ac00486a9015e03041ca83b1017e229a060c09d03ae05644558103015622c400486a908ca347c0c440bf82b222ac08180090d52187c05f40af82b222ac04e810300121aa435e80af080a0ec445380bf887611bc3f980c7005102be3ec897f03ae0694158409d80121aa404e843d020602bc1d881bb1932229a057c1591156002435481630961027600486a9018603240eb8159115607c428780bf01d203ac3c5809d015e0dd41ca845d113e06ec0d08567083e034c060884a81a7075c0ac88ab015622c41ee85a30345030623e805f07861c343a740af81562a3429b867b1096160412381b10f7202bc44f409d80121aa405f80eb01d21e2c0ac88ab03e2143c06180ab11620304546809d0cf5030600486a9017e03a422e81591156034c1d880090d5200a445340bf82b222ac0f8850f00121aa40618223073e056445580090d52030c05f83ff0b0608c444f83b1019203b410980bd00121aa445381bb110d02fe118889f02b222ac28780090d52030c05588b1025e03b420880c1017e212c2c18535020e0454440422382b222ac05588b10a722a34462809d813a) (ReplayFast.packedGroup 6 0x9cc384403b8122014c086809d058a218c42c848900750276021830103d5024614f809d103e233c02183b501221124067c301002a15bc14481b50b6225bc03880ed01821c2407080cf0df61a7c03a81a707150246021809d103e233c486808381ca01c600a85b1036a0c04144827f0df60904038823f050e01d438e856f12de2b544a480c10e061c240f081dd129e25142d5809104561bdc37c86f50d1a020c1e9869301f204640b281510d6d09fe49d82b6813b027449681d900860c0443381eb90920052089c0150a02175c320871b12aa265c0f582cf14fe19d421a811307520edc26c423b875a00dc05fc47902e6036436087690f020444229899f096502764968861002a010c18081bf121a039415b8709128a2e1c2bf8703129e014c08680bf03a6245c20683ad04fe225c187823b0c260e84203809c84ff08343a08a0a817f243405f815e80870a7c021827f0656014c08682c5062a005443182890b62188a13fc04303ff0cac49641d7960e00520a4c8e302922e0c018404383ae014c086801503fe09fc58388950cf20d6402189190582225a13fc1d700a604340ff8225876a005416b859d0bae14042b085e1170e109420e827f0f2225544cb816d14fe089443982c707510b5e44a82c50cf2218a0ffc3d503af075c16d81ff121e0af417b8015109221920ffc1d702bf037c23c8015037e16c415a815f0e061c2c3848365129e265c3648771128a1d6452082d682d711e45948389152a2b54381870b0e1207840ee894f0d921dc44a281ff02d6159216dc90d08f2138440f88cf002a06fc2d881db0e061c2c384894f132e1b243b889450eb20b5e5da85290aa21b5c34585ff0ddd075e029810d002a15bc05f81d705970b1442b41d781be014c00a8561017e075c2b7855f037e04342d882b50e061c2c384894f132e1b243b887890eb2290400283690596134c1c288d5075a122441a41d788ea11e401d890e817f00542b0856f0abe06fc1da85b1119e207c48684e103b6218423c87030e161c2449d8917129e265c36487710f1225143ac83ad000a113c296837507120b2c0eb82d70bf2105c27280be859711e416582db0bda109433686730c7a0ce419d806085b711e45da85f909de176c2ea817b09950b5e2e8866b136e156a0ebc4d708f209fc14685ef13a6075c39882210b210b2e14685f30bde13bc0b584ec858f1cf43a1867d0cee18f426b8bba83d719043c74037932e253c199889d141614fc01b409181220052087c24901ea07ac0878638858712c40fb42c1887618841d6848103ee09bc00842bf8cfa1a4a14fc81500290a5e09b82d8852716b42b781b90f6a0a164ad8793063d07fe5b38005176a1a0427981ff176d038e06c84790ade1dcc3cd80e316ba001431f87168217042c279842509e109de11c801484b3239c00a8a950e161d3448c8b17074e0c92080c56f037214040f28239048e14c408081ab04ee10ec2418540848f140438887150f261a7c3a587290e2d08e60f285010ade317a111c8630092088a118c433006d08be2f487c28447204448c421b862e1d446b585e900921f0a10bc4790ac2140415a870b0e121dc44a28005176a2edc5d085d8842701ac472418983060622021c56f051216c417681fb037e1cac07687030e121bec4a7869f128a090411f85bb0cbe086c5fd804284030cbc09841f381b203443af41f181ae25720edc4e10569075e10b842083870aa404941478b92051a0ddc4c10cce12bc0a341a3863a149433341a18e42114a0c0c861082223920bec29d02b505a60c5830d06c1056e0c5831706c1053e23f86e6828f1704373413f85fa0a1209ec053021b0024457405d802a35c44514015802a249c24d805c81bb0c140b4405d80ba043402980dd1155043600a892707f2217202ec05300b903360ad800105ba100c03e83710951017600a892700ba0434449405d819a05f400a84b500ba04fc0c0813c827f0174153814f0c9a192c2618d84827b22ac18b805d098603342588d850c9608cc1f5813f0db2081416c8619024204f41b6824d074a26a209fc8ab06aa03360a38893115603340c38183012a0db402e8317002a249c25884c3027e20846c281a5045e09320a3c8ab019a061c0c18095062e02dc09cc22d02720b62066c0cd11260054493810d918e205c01240cd924a22ac066833f02fa0174258848f064600544938635058a217408687f708b611845d988d508da244a086c8ab062e01742618015124e18d419180b70fee12c403d88d512263614000843b05a6051a066c05d11560c5c1b084b109860db46c28097824207ca02ec8ab124a025c40b8015124e24240be891308f2303431a88c7058a18ac316885d0d0a050c066833b0b86017439c88e10752043420c817d002a0eb435f8acd0951050e23c8378821b1e9c3cf897f12860cb414581a90d2d017631a868508f2017402f80ad05d62d4a066c6350d0a11e405c87f70d4a0a2c15a869b03521c444a18696817305ac26b89c0815b11e40564097802a249c48480971876224a04bc015124e05f448488ab062e025c0c38183016e0db404a822d05b204dc1ab824d0b4606943f2409782fa24244558479181a00544938635062e231c40b82c510ba244c342809706c222441b68143019a02e4470881111f218940f285a70b662b5405081a90d86)))) (q (q (q (ReplayFast.packedGroup 6 0xabc1628043199a0cac06c40438086218a024c1ff0017041400a803b00a6043400580c1199a07ec02482c9055e23540878649068e147423f85c1027d043e00a8ccd03f6036611188e68183014c086803b01820364162886308fe051a06cc03b125a11fc1e240c180a6043406082c5068e218a060c053021a24b40e9872c8017225c06c8641002a06e411a82ef0e061c2438d8bcf128a044400580c10a520e0c281810e822319045e7871b02250366320801501b20bbc50987030e161c244a7871b179e1dc44a2820d0a12290412f81950226044431481c1071205da089c0150b5e1694087c2ef0c8200ec199820d0a12097c0874111866600542b1811281a3034443140bf80fe02fa053c03b002a14042eb8933014d007600e813c821f065411440b18c2210f41f540a38852245a00ec495003a0c1400a80a30162007607d82af014600540dc801d1112091c298810100ef187c0d5401d892a035c0518d71002a2a54381870912fe253c38d89451482007444b851900e5007600a80d7014600ec54a87090d3e06e418581d9003a24b4473842b04d62d9448c827b078210ec19288d708ca348c11982ff049901ce00a81b9176e0bbc320803b0666282c6b48509162203d40ee8b33045216bc1c3807700e60fca00ec0d7014600540dc803b06160764469892d11ce0abc13b8a9511aa2464381870904e20c944a7869f0a9a153c5b2827b0522043c1b0842b07820c8c5fa869b02161b4400e836e821f06341a9809c8217192c1f540ed8522108a051c0ed03b2028c4314105802a0c14057801281f7076449640ed80a6028c08681d901a30b1449640bf983e041205cc0e901d61ea2051c0a3060a1252052c11d0d721934325807f161d028e0978014813b08b413c402b959e05742344005802a00c431a8005109a1fb442b85ad0ca611e406f87cd0fb21f543f28c2704ce265c3518759038206bc2918383086a10dc01585510eaa22e4052825b17610016029810d058a0012041c47d00b605ec5aa84b6809b16b431a803b0a02054c3294005806218d400a890d08f216b432987cd0fae265c3c4804d121a16b432987d70f1230bc23c87d30eda2d743ea87590f2a1f344a7881f119e13840028bb5014611e40418c2708a6148442a40838a46147c3f2403180a6043401d80150062218442687ed10c6215c33c8043134a216442888110bae0272021c7510346191c26386e68063014c08682c5006100de263822e8063014c467881f121a24b40218031002a037c20f856d06fa11e401d8a6318621da43b9876f0eda016c4a7899702aa1b7c3ac878504160eec6b0855c806323942bf890d08f2207c467801501be245c1d68031047602fc6f08037035e02e400280830baa07ca05cc1730ee61db43518785008204444b880f50689020e4cb8873002a06bc23c8de101be00ec5c5800501a22a64365860303e60c9c33786dd0dee05fa01bc17301be11e415a832d0e161b0c3c18771008213ac1188b8a8063014c08689170afe00dc0188896806f243440f8015119e245c1d6862101be11e43208333006e23cc36087030ed21ecc27f81db176a1c3c00a81af01be11e400286411bc202e45ae8453064e148c3aa85510baa029438286da806307bc01d8879053a192404181c9041e1e8c01881288087243440f88cf0086037c00a85d7083e03ec2d285af06fa1584280847908a630c43b4877300b625544cb8155126621cc3484043925a014c08680431219027606c81730ac211e410b8de1035e0272070c095019f08b416c40438bae00542b08479103e233c01d829d01be085c0d281c1035e010c44b808302e6027604e8b8b08a62ed436587210f4e255435187190f660c8204ec5610a021da43b9876d12aa1a8c3c289330215020e2488d8a8087175c00a85610a02190447f87df0fc6250c302874b034100c62bf80310ab6144c5d5403b853e0274021803b0106104424a4083819e00ee021803b17c602740218411065500ee04e80430076239c40088b311b6020c195409d802a010c2b78289036a16c4035809d019f1124021803b11ce200445980cf098902760218015036a038420f89d10932243c04e87b681c3010c00a856f0076057c46d4071843a08840c74043853e03b402181d9021d017602980f90219010e0218053021a03e40218053021a03b4224803b00ba0bdc07082c5109a1fb403840ed8086014c08680ed01f20054029810d0076010c0df809106560c0415882c50e1204ac42b40ed80a6043401d804300ba03b2087c053021a010c07cc2c510c503b6029810d00860b140af885681c3010c01d8053021a0246162885080bb0b1402e4043853e010c49681d9002a00ec0ac8091036a16c41448212813b0bdc0764091808624b40ec803b11ca010c496844902b2207c46782f700e3005420f859d037e16c423e82b101da2524381870b0e121e143db87e1129e1b244a2886d04ba051429785290dde0e04282810f0d11010e486803b11ca00540df82830f3625fc0ed403b802a205403881d700e200ec224809100860ed4029810d112a19e441188d3019d01c6048803b00a6043403882c503b2218a038c053021a00ec112809080770a7c01d8043013a22ec40580d700e1027602180910076005458385b1051215bc2bd88d5060206d4072827f0f6e17dc2e881b512de) (ReplayFast.packedGroup 6 0x71e0e3800483af133c00241d5884e00120e6c557000907266c48004838b21f400241c1910a00120dfc4b9000906ee25e8004837334cc00241b583fa00120d7c37f0009015602a800483571dd400241a7848a00120d1c3d7000906863f58004829b053400241958fa200120b8c171000900fe01f8004801b003400241938af200120c8c1910009063e2868004831b22b40024185843e00120bfc841000905f62bb800482ef201c002416d91a200120b5c8310009059648a800482bf15d4002408d811a00120aec85f00090566271800482a71aec002414787fe00120a2c211000902a60548004827f095c002413985ce0012097c8cd000904ae55e80048253115c0024119909e0012089cc77000904461ce8004821f34dc002410d93be0012082ccb30009040e27b800482032dc400240ed94660012073c5bf000903962de800481c714dc00240d9838a0012069c1cd000903061cc80048173002c1c640b18b8e0012057c39b0009029e1cf8004812b14cc00240918a6a0012039c5390009010e29d80048077144400240378a1e0012014c391000900761ca8004802b1614002400f8b020012005c51b000b00ec00e813d000a22ec467800b0cf2130425787510032003c04a400b8122001601b800b002a00a400280d7047200740148037121a002c00280150372064c15e826909b900a60218073005200dc0538014805304f401d80af0cf212bc3a884c10032003c46b80170f4200a43be40af827a00dc08280f880e70054021803700e6029e06b823880e7010c03985d7015e225c05380b911c902be01b80d705de369447f40a7876a002c01b8173002a00ec09e85610bae218414e881f00a602bc381870912aa265c3ac8a7f10e60ea439c875b014e135c19d80f7088e1aca057c03701ae00ec0584073806e017624d892c808704f401b8015015e010c02e80c10cf222546b880d3046a225c381870912fe0bbc2a4894f0e362514023807281a700ec09e84af006e002c1a3826905f9030601b800b01ae0964246875712310176057892d008600dc005826910ce2392021c05d112e010c199803705de190409e80d705660b14381885909061a0a021c00b027a02bc496801d006e017444b833305de19040b980d705660b8c48b82bb0e061c2c3728cc5129e1c6c4cb86c9008611d46b482630a1233ec0ca81d480bb02bc060805d027a00ec18586790c920b140dd40c1922e002c09e80af125a1b9402180b9801604f401d803701ae05cc430829d150a1e344bf80b1856a069424888f6815f041401bc13d003a00dc45d84c50121025600b8362812300544698dd30c6a16b4073404d91e6006c23e805f11f5010e42882c511c900de02184c5006d012603d82548087010c06880430686012400a85010ac201345208c2502d9013600a8561009901260248043015e00542d6800b0c6a194c3e6894f14821c041c2800b0586024203bc025112d010e0248015008624b404a8501020201dc5d34095925a002c46a80950c820ccc48c848308761a0c3a284b1005607dc1d38b1711cd025601d892d062e225c05880c10306061c05b8139012902c601d81fb0016032407580e90172096413e80b109762462060c03b017e0c5c26180010962104c60f81210246144c119810b06da09341d280c105a6112c48c40c190060812057c81f0016005448b82c30e022392030c3170306061c1b680b7012a08b414b82508087002c0218014809300740058015121e0014021c5ad0ade0a4c4ee86350d0a00542b781b90b5a012432982850196036c3e987110dd61e5434d88a917ca1ab201bc651003a00ec48682bd0ea200da018c07b016d007600a800b0892007401881b90ade02bc072847916520cb41b283890e221b0c5b3851700861124029810d00c219e400a800b08f2007401880af02e606e4072832d0f062d243618ba3112e222c62e80e2815f002c224801d006200542b78061037211e406f8ccd16520d941c18043015e0ad4381870b0e12253c4cb86c90ee225145208bcb066e2d9c5da8bb70d2102be029810d0cf200ec3a881fb002a225c3248347023a131c2f4821b05fa005c00788d70af609f443d4043802a002c23c8449003a00c42b78b2907120e0c1b280df0372208c0b58a9505020a4402140618016112400e8031002a15bc23c881f119e06e4270816b16522a54140829107060e24021c7030e161c244a786c9128a1a6c5db81ed00c1007600580150f8a1124002800b80760074029810d001624341578043121e1d440c24043801600744868053021a0b2c00e800b121a0fc431a8053021a22ec4058015037215bc68080490ca60a1406580db0fa61c443da879517ca1a2418a88db01da1322005c0530086002c08682af058a02bc00a81b901be0122057c03b0c6a00543ee87ed01be194c42c87d30eda1e5440c88511022140447c8152809318d400a85ad0d5d002e02186350ca2005439780df128e010c328803b00a6002c397881f0c6a00544308049122e194c05785010ac2054a057c40d003a15fc1d6840b0205002e3e0800a8093010c00a862711c9002e021865100a60434005803b062e218414e817d0092225c05b833f014a01ec05783bd0b9608cc32b81c30f4502be03d825104660ef4069404981be010c00a82f1015e29b2021c03b00a6043400580150092)) (q (ReplayFast.packedGroup 6 0x1340d38d6702ea168c38886c3148205cc020885903620a240428b6701aa1c2c38486a10ee21bf4099836908a62ed403a823f0296012a026c005002e19e4408800b1209005e00280170011012e05c807100f100f620882ca802f00f40058005002e057c162800d02ca0e9c034804b009a239c4318b17167a29da026c00502be002c1628165124201a2025c0170016236c42b81730b3100f6002801701ae063c18a803d0602012c026849b08f22aac48c84330975012e057803d800a0c5400b80d7031e024c01e849b08f2025448c8039088212ea01ec0170016035c4cd890e802f00140058009002e0abc16281cc804b002c46d845110ad005e0058005004a005c05787bd11ce01340068863074e114200bc025007a00140058009058a00341d380df002e208c469886311ce15cc58b80830e8a1d3c35386a30159005e002800901be18d41a58897002e073c0468d2f02d5005e18b8005002e02c41fd81d6807b002c012800500120b1400683a702be063c48788db10ae18d42b9841f08fa017c58b87450e9e05544bf828b007a073c066403d8016236c0028b170e9e1bcc02f85731176057c0b6804b034a1ebc10483b9016a09b2012c025015e013401e87bd123101360268004815f0014004800b121e0fe41654025800a00240af818f015e010c18b8025002e001c049803d01be0d2c48c4093858a001200bc00502be063c00b82a9054e0a641b780ec802f001446a818f01ca024c222801681cb00140af818f01ca192c32681dd11ae0a64076c21110f5039600288d5023a0dca012c18f000a057c02180af001622ec405890f01ca009400340e5800a2354005818f099a04743d782a90126111410a40e380aa03943334095831e05f40bf8095034a0dd46ef82b4808703040e780e2804330ec44b401b8182073c02140058036008413283a106560224005818f000a06040c980a901cb11fc08240058036008402a818f122e188401e81ef075a103400280110c35008616480e5125a18d4496800b121a00842da83030cd21952010c19b0041039649686350016243400d8ac5090903862da83030d0d031e1808dba8113074c04540738c22110c08e81b28097002c0c780c68037012c47280730016006c486881f014e022443081b116e5029e18084f48113064c6c580e501c1012e0c7817d0096225c1998641122e18841d688f28097012c01e89168097006c48b818f032a18840f7800500961e8a039c00b003607cc430808911ca01cc44b86410d0a243423b88cf103e138402f8b7311fa293c0db81a90bbd01ce00d808904ca245c43c81f70c4201cc0e381cf014e1e8a070c00b031e06341fd80a88113006c0fb8089122d0336071809106ea168c61540c7838e04ba018c3170c9a049406680310001006e00d82c8807f05c4254401b925a002c48687bd125a18d4005890d0042168c32987d30eda138423c845306ea075200cc03f02fa0c6c0dc85e911ae006400d40af81620572014c0290085029e221804b855206fa01ec04b007901ce02a86670016063c039809f06ba0702044c021007901ae0c38183016e0382025c18f02fa0522008c46f018e004201ec621031e05f41d6891d02fd00e605880e717e9006e0c78559186a154a005c13d0036015400588d502be063c16286790c6200e448e887b0ab204a4044401b8016057c46a818f009600f42d1806b0c6a0c0c32a83490f9a164c2a9801b0072029c44b401b91aa057c0c7801a80d7002416285a302be2354138818f10c606c4144806b11ce052448c406b8ae601aa053c15f0012063c1a4835906aa08dc57d82a9107a089c0d280a701c500f6025800b11aa057c0c781bb02d6075c01e804d03a224740cb8199075e068c22581530b361284327404d858a0022025c00b02be2354004818f015e02c407382c50096013407d81530c9a023446b891c809b225c3208009058a02bc0af88d504e2063c07688e710c60ccc02640ed912e168c07640fb81f60b1446a815f031e0c2c2f2887b06de111446b40fb814e073c04640ed91aa057c0c7872700361f32057c15f11aa0024138818f037605ac0f6802103ae06940e3891d074a1e841d38039075e18b4076844b02a602ba076c2a9015f225c41088e710c60f2433140538ca203b407d400b919e002c0ec800b00a6041c02a80af0892063c17b886711ca009c09d8193024606940e482b90e06245c15d844b00360aa444b413b8892060420a4123832212bc082410783ee06ec0f980af01f6218447280ed80be13140b980d70d8902be4678651001500260298008801704f4005892c814706c4658400b8276002c027c1a51079002e09d800b002624ec3e98306801704ec0bb88e5103e0c0c31a818f089216d41fc83db144621840d681bd0f9a1f643eb819301da06444bf878901c6335c05785cf0b1a164c005804f0f1e0a6410b80a3112e048c154830d020d085e23e841f092e10e2109c30d04dd04ee496813b03960b2209dc49b059207540c981470962044a002c13b0009084613a8004841f092c002404b80960012005c00b06d508362fe8004839f073c002420b87ca00120e5c1cb00090816371800483ff0e3c00241fd8ae200120fbc5c5000907ce16880048117022c002419b83360012010c021000907b647a800483d721ac00241e18fe200120eec5890009) (ReplayFast.packedGroup 6 0xdc054858b053a072c105809f0381006e002892d0002239400488050b46175c31a8567083e002c25a844909c224841a588970033018418b82c905ea0a740e58049016d005628586fe801b00142eb8873083e32dc2fd84bf0b6e16a414682bf0dc100260048001001a2394486805310c100360048001001a207c46788e5121a05cc171801505ee005e0028567083e175c0b980d708fa25741b38aa50e061c2c38480f700b6265c3c4875910e624c450384bf10b5005600088e5122e0a740e588f7150a12441058781112e117c1e4400d91060026164890d00ba001425a85d7000224b44728635083e159c00583170011002e2da830318890026467881f00ee072c14e800906c202dc019807b034100260e58189005204dc4474001800a002400086790202022c2eb800d10b206c414485690016035c57680048017001400480010cf215a404581b10016015418d866703fa1ed406f832c801b0b14004400b800a0024000867902020ecc011890480130014000800903a6038c187889706560224180800b121a233c40f80d705661c0c384893b129e1c6c4cb80bb0dfa174c6b48bfb0bae190419981e903ce19d403682cf022e13643bc87770ef61a3433e82df037a16dc1f6400b83b20002004c0050012207c467890d09c211e4005800f001a218419880150d821b5438187690f0226045da8a990d0a026a00ac0050ad205cc4aa82030d4e077c2788c4b0e65003e002817308f2175c18080c71ace05d455583670e161e0c3ef8601086a03dc350897111fe00645ba400d800a005400081f710f2003414e81cb0036005c0e0400b800a138400588610ad20cc40f28897005e06c43fd400b800a0004486800b001e041401a80c3112e284c3ed8d0e801f0054270890d1b1600dc087809106ea0694229897703b5002e00a80010232003430485e90015002648b8005001200742248001041a003c2af88f710c204ac19883a3112e21e436881fe801f13042578481029a235c09f40098002245c1028015003a120425784c111ae0192000c001001200b400782af00d20b140ac89190c6a2b14482402d805a24b200bc24f002e0202018c00503ca15a44aa858f0a8e2ce420c4009800205040028001005a05cc00488d31046123401183a7076610bc21d820d058a032443185d703ca10642b48c570f4e1e9419c833b0e321bcc4df85310492016408485c31aa20822016c49b0001008e16281388013245c004892c80330ba40994009800a00041da8009060a035c40f88cf121a05cc63a82b308f217c46b38aa70c0210dc21a870b12760d9c38880230d421f4c07b813505f604cc05c80990e6e1cec3668201023d0026000820d0192266a000c009001e00040348919000a0abc162815900320c0c2da87cb144619a442b4019801e01a415782c5041e181c3068859000a18d401087f7112e0c8c0b4816306d9000600480010032009600285d711a6208c162886303ca06c41448569040e1ba437586ed12aa151c49b87b703c608f44b74019800a00040048019076600943de8904804b003c00e848d0272130c0324019800a0c0c0808359058a0d5400c87cb0f7a215a00cc489041a06d409c84c3096203ac074889711ae08dc1b7400180120064000802d123100060028009003224640808489058a0d54000835b10c500660128005001200b40c48317058a2164010889700c200a411680e7024a04dc0f085e303ea0062016c35f0201009601880250646115400240258062008444b81fb007600060028009004a0c5c007800107662b342548adf0c2e010c1b840018012009418b800f0c3e071401f8001005a11b424e84a9091e0fdc088808700cd00b6007802c807f03140908125091e11b201dc0050c6a00240128317001e122416a803b0ad6001a01dc31706da048400082d901fa090c0b0849d007d00c60028009004a0b1442b80df0696225c23c8635062e003c42c81af0c3e0404244899706aa2eec0e284d308da0314000802d817a2ecc0778087018200b4088843107a1000618b8001006201fc2544025801e00742468025027200340324025800a003c1d9842f041a130c25880eb01d2002c0ee836e80430cc40024009801224b401083030b6a1254343890c8043125427087c1000a218401285d7112e23fc3ed8a6c801300ec0048021125900ee004802f0f7a24b201ac213006a03640698260806b0014092821307c600541868035011e098414d8063043207e40ce8d5e806b049432683e3002a0c3401d8167054e067c15184db033a0b82017c025059100a6186806a804b0c3400a829d039600340528147161e19340928025067a033a012c005002a07e426d8219024e018c3d14019830e060c0c480b706da0272004c0091219005e30e84da801b072c00a80b10051002600482c88017183c30b8037042900264968009006600dc02781aa801300540e5810d03d6051c304860f0c2e12c410a4005800a00240058005002e23540af818f058a19e431881cd0116061423a80190206003421683a708ce235c01281bf00820c0406b82b30e161dc42298375011a124c0cc836f055602ac01a802f061e128c16c80b706a60d440594041802e00140af81850016006408182c5001a17a446b4019800a23540af80170cf218c423a808b00160b140e6818f076a0064408830101ae))) (q (q (ReplayFast.packedGroup 5 0x1bcc16280a30dcd002e00285d70c6a002a00bc00f001a00240158017121e006454f80f88033001400480df0056234c411847d06860b14431805f066207945b98cb5036e06a407b80f50d121a3c369872302360c241598aa70e0624ec0bd86a70d61005e002847d0012159c20f85d70c6a00b4162801700be006400f876b100a270c2d38023008a011c65a4023800a175c6b180a10f6a31fa00fc005005a006431a847d0ace22ec405812d0d0a03d401186c10dd21c0c5b3805105160fba00cc00508fa159c20f85d701be22ec405812d0052141c2d3879d1309005e002863508fa107c2eb87ed109a215c06f88051386169c26b84d50cfa005c4e98bc90d2607a438f401782f6016c362400f801a002400088db01be20041a180170f7a003c473891b063601540dc8d6b0bd20fd200bc005000222cc40088db0012037c01588e70c6a0b1442881e502861a143fb833b0cee170c3a183a908321e9c3cf8719065a09246a8400d800a002400083b10032003400f88dd060222fc4078016801b001400080090762006400f88dd083e11f40068919005719e4045401f800a000400483b10032131448c8635003e159c45f880f08fa00ac16288590fee1a14096833b01ea00b401186c10dd22d9c4098050804700140f285d712aa008c2838984805b001431a8c130b6620743ea4023800a151c0118d63036e2b52015c005098a002448c802b101e159c31a85d701b6032c15682c510b2014437486eb12aa265c4ad898510e6304c27d402b800a11f440788bf0ace107c00486350bae31142d385b3058a216402f81e50d0a04b401482b3154a1c0c0bd89d30a8d00a607a80db01fe05e4011c0050bae25544cb81df10e61d5200fc00111b9006630f843b090600aa004c0050002239400483b10686006449680890656074c01380e3061e225c00283330c82159c2eb8301119e207c159880d0e061c2c49d891701e203dc07a871b132e1d342e98c1d119219d408b84d309b219fc2358779083611d41bd868c8033007c467800900361254270834b0052225c00c84850335007e48b8009119e006c00f84e10696225c0148355004500a6037830312c5008e002830d001200041d883bd090a0f7c1948b0f0db234ac235864b0466055a00fc8cf003b125400dc0050c6a004c18287031276253c4cb87d3177605446708637116a19fa00ac16f180d0036079878313c10026002800111ca002400d844909c2005405385670bae233c40f8d8b0b1a007c00684df1b490056002800111ca107c2b385d7103e11241a1801d02e62a7c30584b3171e1b143c0805b129e03dc00a401d800a07dc0008d8b098e) (ReplayFast.packedGroup 4 0x25fc5ba8323002600141578169022a001a000c009001600040068089055e004448784e909f22462008c00d0002002c00180dd1176006a000c0050012002c18b82c5001a02242eb800300020ec4008890f1232218c0f2847b01be187c152805f196a03c4235846f09a60f8424386f106da00e400380bf00e6073c12a4011800a005c00886350012002c157831700421fdc003832302b60ef4242836d012e332a00bc0110016062c002800b00120a9431a8003055e079401087f70062001c19186e911220a52008c00900160c5c162800d10ae037c1a58007077a121437380e70216070c119876303fe01f4129400d800a0024005826b092a0b1404485d700020ec4006891910c6187c636843b094a121c269801102261bc40a28006801b001406b85d7060a003445f801a801b18d463684d31b4a19b2001c0050002002c001800d11b60384473832b03e21c2434f800f051e20a4428400f858a0022006c0050012000422482c5051e21441fc83a311cd000e000800b0112239c00688db13620014000800b001202244738635055e0b1442883310fee001c191816906da0a8400188dc801b000404488e711660072005c017001e0034004800b014e00f2005c0050012107c2b3800b004a001400480550cf20c6c33381b91ad6168c2f48cb70f7e)) (q (ReplayFast.packedGroup 2 0x4419584110686009c00788570fda213423d80c70e061c2c384894f0e361b2400a8017000e0ccc098806d037a015c5af4017855e0e8418781b9029d004e0018001001600340ec801181a2028c0d886eb126e0ad406f82cd121d003600280010006159c004800b0c6a0c0c2da806f13f21f343ec827b132e) (ReplayFast.packedGroup 0 0x4f4002801300060024000800b001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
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
  intro h12 h26 h27 h43 h56 h58 h60 h63 h64 h92 h110 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3915,(R u1 Z7 1),(R u1 Z7 1)⟩,Z974,(R u110 (R u101 Z1939 101) 110),(R u57 Z2924 57)⟩,⟨⟨(R Z295 u69 69),Z4050,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u56 Z1189 56),Z2251,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u12 Z548 12),Z4128,(R u12 Z548 12),(R u12 Z548 12)⟩,(R u26 Z1517 26),(R u57 Z2490 57),Z3547⟩,⟨Z782,Z1728,Z2687,Z3758⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3934 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1030,Z2029,(R u121 Z3039 121)⟩,⟨⟨(R u7 Z341 7),Z4068,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1222,(R u110 (R u101 Z2310 101) 110),Z3337⟩,⟨⟨Z628,Z4151,Z628,Z628⟩,(R Z1552 u90 90),Z2554,Z3601⟩,⟨(R u65 Z856 65),Z1760,Z2748,Z3787⟩⟩,⟨⟨⟨Z88,Z3975,Z88,Z88⟩,Z1102,(R u121 Z2102 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u65 Z421 65),(R Z4088 u43 43),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),(R u110 Z2372 110),Z3432⟩,⟨Z699,(R (R Z1604 u91 91) u127 127),Z2606,Z3647⟩,⟨(R u26 Z884 26),Z1843,Z2788,Z3833⟩⟩,⟨⟨⟨Z164,(R Z3996 u60 60),Z164,Z164⟩,(R u7 Z1143 7),(R u110 Z2156 110),(R u110 Z3198 110)⟩,⟨⟨(R u26 Z457 26),Z4108,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1498,Z2435,Z3469⟩,⟨Z754,Z1656,(R u56 Z2648 56),Z3696⟩,⟨(R u27 Z922 27),(R u101 Z1899 101),Z2845,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3920,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z994 u28 28),(R u37 (R u7 Z1971 7) 37),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z321 71),Z4054,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u56 Z1195 56),Z2257,Z3319⟩,⟨⟨(R u12 Z555 12),Z4134,(R u12 Z555 12),(R u12 Z555 12)⟩,Z1524,(R u57 Z2503 57),Z3568⟩,⟨Z799,Z1732,(R Z2696 u120 120),Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3961,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1046 u5 5),Z2048,Z3095⟩,⟨⟨Z360,Z4072,Z360,Z360⟩,(R u121 Z1280 121),(R u110 Z2356 110),Z3352⟩,⟨⟨Z641,(R Z4159 u60 60),Z641,Z641⟩,(R u27 Z1558 27),(R Z2563 u58 58),Z3614⟩,⟨(R u26 Z866 26),(R Z1787 u43 43),(R u56 Z2757 56),Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3983,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1115,Z2117,(R u121 Z3138 121)⟩,⟨⟨Z440,Z4092,Z440,Z440⟩,(R u92 (R (R (R Z1444 u76 76) u90 90) u91 91) 92),(R u110 Z2376 110),Z3437⟩,⟨(R u7 Z714 7),(R (R Z1629 u28 28) u64 64),(R Z2618 u59 59),Z3654⟩,⟨Z902,Z1866,Z2799,Z3866⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4003,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u71 Z1163 71),Z2217,(R u63 Z3225 63)⟩,⟨⟨Z473,Z4114,Z473,Z473⟩,Z1502,(R Z2457 u46 46),Z3508⟩,⟨(R u12 Z764 12),(R u37 (R u1 Z1677 1) 37),(R u56 Z2654 56),Z3707⟩,⟨(R u27 Z935 27),(R u37 Z1906 37),(R u56 Z2862 56),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3924 u43 43),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1001 92),(R u101 (R u71 Z1997 71) 101),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z331 71),Z4058,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u56 Z1201 56),(R Z2271 u76 76),Z3324⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4140 u43 43),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,Z1534,(R u121 Z2523 121),Z3574⟩,⟨(R u1 Z814 1),Z1750,Z2722,Z3775⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3967,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1054,(R Z2061 u120 120),(R Z3099 u122 122)⟩,⟨⟨(R u71 Z370 71),Z4077,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),(R u110 Z2362 110),Z3384⟩,⟨(R Z674 u46 46),(R u27 Z1565 27),Z2580,Z3618⟩,⟨(R u26 Z875 26),Z1814,(R u56 Z2766 56),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3987,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1126,(R (R Z2142 u46 46) u58 58),Z3158⟩,⟨⟨Z447,(R Z4098 u60 60),Z447,Z447⟩,(R Z1473 u25 25),(R u110 Z2381 110),Z3445⟩,⟨(R u7 Z723 7),(R u92 Z1637 92),Z2633,Z3661⟩,⟨(R Z911 u90 90),Z1870,Z2806,Z3875⟩⟩,⟨⟨⟨Z264,Z4007,Z264,Z264⟩,(R u71 Z1171 71),Z2221,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z493,Z4118,Z493,Z493⟩,(R u26 Z1507 26),(R (R Z2461 u46 46) u64 64),Z3514⟩,⟨(R u12 Z770 12),(R u101 (R u65 Z1703 65) 101),Z2663,Z3713⟩,⟨Z950,(R u37 Z1915 37),(R u56 Z2869 56),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3928,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1019,Z2022,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z335 7),Z4063,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1210,(R u37 Z2291 37),Z3331⟩,⟨⟨Z612,(R Z4145 u43 43),Z612,Z612⟩,Z1541,Z2537,Z3579⟩,⟨(R u65 Z845 65),Z1754,(R u101 Z2736 101),Z3782⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3971,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1072 u69 69),(R Z2086 u43 43),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z398 1),Z4084,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R u26 Z1314 26) u28 28) u58 58),(R u110 Z2368 110),Z3390⟩,⟨(R u110 Z682 110),(R u63 (R u27 Z1571 27) 63),(R Z2592 u122 122),Z3633⟩,⟨(R u26 Z879 26),Z1833,Z2771,Z3829⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z3991 u43 43),(R u12 Z158 12),(R u12 Z158 12)⟩,(R u7 Z1135 7),(R u110 Z2148 110),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u12 Z453 12),Z4104,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1494,(R Z2404 u43 43),Z3456⟩,⟨(R u71 Z745 71),(R u92 Z1645 92),Z2644,Z3668⟩,⟨(R Z916 u90 90),(R u101 Z1892 101),(R u56 Z2813 56),Z3879⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4011,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1177,(R u12 Z2236 12),Z3303⟩,⟨⟨(R u27 Z505 27),Z4122,(R u27 Z505 27),(R u27 Z505 27)⟩,(R u26 Z1512 26),(R u110 Z2473 110),Z3524⟩,⟨(R u12 Z775 12),Z1724,Z2677,Z3753⟩,⟨(R Z969 u91 91),(R u101 Z1934 101),(R (R u56 Z2883 56) u64 64),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3916,(R u1 Z16 1),(R u1 Z16 1)⟩,Z980,(R u110 (R u101 Z1940 101) 110),(R u57 Z2926 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4051,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u56 Z1191 56),Z2252,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u12 Z550 12),Z4129,(R u12 Z550 12),(R u12 Z550 12)⟩,(R u26 Z1518 26),(R u57 Z2493 57),Z3563⟩,⟨Z787,Z1729,Z2688,Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3935,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1032,(R u56 Z2030 56),(R u92 Z3085 92)⟩,⟨⟨(R u7 Z342 7),Z4069,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1225,(R u110 (R u101 Z2311 101) 110),Z3339⟩,⟨⟨Z631,Z4153,Z631,Z631⟩,Z1553,Z2557,Z3602⟩,⟨Z859,Z1761,Z2753,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3977 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1103,(R u121 Z2106 121),(R u57 Z3123 57)⟩,⟨⟨(R u65 Z422 65),Z4089,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u110 Z2373 110),Z3433⟩,⟨Z705,Z1606,Z2607,Z3651⟩,⟨Z891,Z1844,Z2796,Z3835⟩⟩,⟨⟨⟨Z183,Z3997,Z183,Z183⟩,(R u7 Z1145 7),(R u110 Z2161 110),(R u110 Z3200 110)⟩,⟨⟨Z458,Z4109,Z458,Z458⟩,Z1499,Z2440,Z3500⟩,⟨Z758,Z1659,Z2650,Z3699⟩,⟨Z924,(R u101 Z1901 101),(R (R Z2853 u120 120) u127 127),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3921,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z995 u28 28),(R u37 (R u7 Z1973 7) 37),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z327 71),Z4055,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u56 Z1197 56),Z2261,Z3321⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4135,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,Z1528,Z2511,Z3569⟩,⟨Z800,Z1734,(R Z2698 u120 120),Z3763⟩⟩,⟨⟨⟨Z61,Z3964,Z61,Z61⟩,(R Z1049 u5 5),Z2055,(R u92 Z3096 92)⟩,⟨⟨(R u71 Z363 71),Z4073,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1282 u90 90) u91 91),(R u110 Z2358 110),Z3372⟩,⟨⟨Z644,Z4160,Z644,Z644⟩,(R u63 (R u27 Z1560 27) 63),(R Z2565 u58 58),Z3615⟩,⟨Z868,(R Z1791 u43 43),Z2760,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3984,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1121,(R (R Z2138 u46 46) u58 58),(R u121 Z3149 121)⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z4093,(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,Z1447,(R u110 Z2377 110),Z3439⟩,⟨(R u7 Z716 7),(R Z1630 u64 64),(R Z2619 u59 59),Z3656⟩,⟨Z903,Z1867,(R Z2800 u120 120),Z3868⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4004,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u71 Z1165 71),Z2218,(R u63 Z3231 63)⟩,⟨⟨Z484,Z4115,Z484,Z484⟩,Z1503,(R (R Z2458 u46 46) u64 64),Z3509⟩,⟨(R u12 Z765 12),(R u37 (R u1 Z1678 1) 37),Z2657,Z3708⟩,⟨Z940,(R u37 Z1908 37),(R u56 Z2863 56),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3925,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 Z1004 92),(R u101 (R u71 Z1999 71) 101),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z332 71),Z4059,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u56 Z1202 56),(R Z2275 u76 76),Z3325⟩,⟨⟨Z602,(R Z4141 u43 43),Z602,Z602⟩,Z1535,(R u121 Z2525 121),Z3575⟩,⟨(R u1 Z817 1),Z1751,(R u101 Z2729 101),Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3968,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1058,Z2064,Z3105⟩,⟨⟨Z386,Z4079,Z386,Z386⟩,(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),(R u110 Z2365 110),Z3385⟩,⟨(R Z675 u46 46),(R u63 (R u27 Z1566 27) 63),(R Z2588 u122 122),Z3619⟩,⟨Z876,Z1817,(R u56 Z2767 56),Z3826⟩⟩,⟨⟨⟨Z141,Z3988,Z141,Z141⟩,Z1127,(R (R Z2143 u46 46) u58 58),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u26 Z450 26),Z4099,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1485,Z2382,Z3446⟩,⟨(R u7 Z725 7),(R u92 Z1638 92),Z2641,Z3663⟩,⟨(R Z912 u90 90),(R u37 (R Z1888 u5 5) 37),(R u56 Z2807 56),Z3876⟩⟩,⟨⟨⟨Z265,Z4008,Z265,Z265⟩,(R u71 Z1172 71),Z2222,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z494 12),Z4119,(R u12 Z494 12),(R u12 Z494 12)⟩,Z1508,(R u110 Z2463 110),Z3515⟩,⟨(R u12 Z771 12),(R u101 (R u65 Z1704 65) 101),(R u56 Z2666 56),Z3715⟩,⟨(R Z964 u91 91),(R Z1931 u46 46),(R u56 Z2878 56),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3929,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1025,(R u56 Z2023 56),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u7 Z338 7),Z4065,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1213,(R Z2299 u46 46),Z3333⟩,⟨⟨(R Z620 u5 5),Z4147,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1542,Z2541,Z3589⟩,⟨(R u65 Z847 65),Z1755,(R u101 Z2740 101),Z3783⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3972 u43 43),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,(R u121 Z2093 121),(R u57 Z3112 57)⟩,⟨⟨(R Z410 u25 25),Z4085,(R Z410 u25 25),(R Z410 u25 25)⟩,(R u27 Z1358 27),(R u110 Z2369 110),Z3397⟩,⟨(R u110 Z685 110),(R u63 (R u27 Z1572 27) 63),(R Z2593 u122 122),Z3635⟩,⟨Z880,Z1839,Z2772,Z3830⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3992,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u7 Z1137 7),(R u110 Z2150 110),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z4105,(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,Z1495,Z2409,Z3460⟩,⟨(R u71 Z746 71),(R u92 Z1649 92),Z2645,Z3670⟩,⟨Z917,(R u101 Z1895 101),(R u63 (R u56 Z2815 56) 63),Z3880⟩⟩,⟨⟨⟨Z287,Z4012,Z287,Z287⟩,Z1182,(R u12 Z2238 12),Z3306⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4123,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,(R u26 Z1513 26),(R u110 Z2475 110),Z3530⟩,⟨(R u12 Z776 12),Z1725,Z2681,Z3754⟩,⟨Z970,(R u110 (R u101 Z1936 101) 110),(R (R u56 Z2884 56) u64 64),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3918,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z991 u28 28),Z1958,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z319 71),Z4052,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1193,Z2254,Z3317⟩,⟨⟨(R u12 Z551 12),(R Z4132 u43 43),(R u12 Z551 12),(R u12 Z551 12)⟩,(R u26 Z1519 26),(R u57 Z2497 57),Z3564⟩,⟨Z794,Z1730,Z2689,Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3936,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1038,(R u56 Z2031 56),(R u92 Z3087 92)⟩,⟨⟨(R u7 Z343 7),Z4070,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1233 u120 120),(R u101 Z2313 101),Z3341⟩,⟨⟨Z635,(R Z4155 u60 60),Z635,Z635⟩,(R u27 Z1554 27),Z2560,Z3603⟩,⟨Z864,Z1763,(R u56 Z2754 56),Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3978,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1106,(R u121 Z2109 121),(R u121 Z3136 121)⟩,⟨⟨(R u65 Z424 65),Z4090,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u92 Z1438 92),(R u110 Z2374 110),Z3434⟩,⟨(R u7 Z710 7),Z1609,(R Z2615 u59 59),Z3652⟩,⟨Z894,Z1852,Z2797,Z3854⟩⟩,⟨⟨⟨Z186,Z4001,Z186,Z186⟩,(R u7 Z1148 7),(R Z2167 u122 122),(R u110 Z3204 110)⟩,⟨⟨(R u26 Z459 26),(R Z4111 u60 60),(R u26 Z459 26),(R u26 Z459 26)⟩,Z1500,Z2444,Z3501⟩,⟨(R u12 Z759 12),(R u37 (R u1 Z1666 1) 37),Z2651,Z3703⟩,⟨(R u27 Z926 27),(R u101 (R Z1904 u69 69) 101),(R (R Z2856 u120 120) u127 127),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3922,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z996 u28 28),(R u37 (R u7 Z1974 7) 37),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z328 71),Z4056,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u56 Z1198 56),Z2263,Z3322⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4137 u60 60),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,Z1529,(R u121 Z2516 121),Z3570⟩,⟨Z804,Z1735,Z2700,Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3965,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1051,(R Z2058 u120 120),(R u92 Z3097 92)⟩,⟨⟨(R u71 Z366 71),Z4074,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u26 Z1305 26),(R u110 Z2359 110),Z3380⟩,⟨⟨(R Z647 u69 69),(R Z4165 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u63 Z1562 63),(R Z2566 u58 58),Z3616⟩,⟨(R u26 Z869 26),Z1799,(R u56 Z2764 56),Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3985,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1123,(R (R Z2140 u46 46) u58 58),(R u121 Z3150 121)⟩,⟨⟨(R u12 Z444 12),Z4094,(R u12 Z444 12),(R u12 Z444 12)⟩,(R Z1469 u25 25),(R u110 Z2378 110),Z3441⟩,⟨(R u7 Z719 7),(R (R Z1631 u28 28) u64 64),Z2626,Z3658⟩,⟨Z906,Z1868,(R Z2802 u120 120),Z3873⟩⟩,⟨⟨⟨Z261,Z4005,Z261,Z261⟩,(R u71 Z1167 71),Z2219,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4116 u43 43),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u26 Z1505 26),(R (R Z2459 u46 46) u64 64),Z3510⟩,⟨Z768,(R u101 (R u65 Z1692 65) 101),(R u56 Z2659 56),Z3710⟩,⟨Z944,(R u37 Z1909 37),(R u56 Z2865 56),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3926,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1010 92),(R u101 (R u71 Z2000 71) 101),(R u121 Z2942 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4060,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1203,Z2276,Z3327⟩,⟨⟨Z605,(R Z4142 u43 43),Z605,Z605⟩,Z1536,(R u121 Z2529 121),Z3577⟩,⟨(R u1 Z823 1),Z1752,(R u101 Z2732 101),Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3969,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1060,(R u57 Z2070 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z387,Z4080,Z387,Z387⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u110 Z2366 110),Z3386⟩,⟨(R Z678 u46 46),(R u63 Z1568 63),(R Z2589 u122 122),Z3620⟩,⟨Z877,Z1818,(R u56 Z2768 56),Z3827⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3989,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1128,(R u110 Z2144 110),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u12 Z451 12),Z4100,(R u12 Z451 12),(R u12 Z451 12)⟩,Z1489,(R u63 Z2385 63),Z3451⟩,⟨Z728,(R u92 Z1639 92),Z2642,Z3665⟩,⟨(R Z914 u90 90),(R u101 Z1889 101),(R u63 (R u56 Z2808 56) 63),Z3877⟩⟩,⟨⟨⟨Z267,(R Z4009 u43 43),Z267,Z267⟩,(R u71 Z1174 71),Z2223,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u27 (R u12 Z496 12) 27),Z4120,(R u27 (R u12 Z496 12) 27),(R u27 (R u12 Z496 12) 27)⟩,Z1509,(R u110 Z2464 110),Z3519⟩,⟨Z773,Z1712,Z2675,Z3733⟩,⟨(R Z967 u91 91),(R u101 Z1932 101),(R (R u56 Z2880 56) u64 64),Z3907⟩⟩⟩,⟨⟨⟨⟨Z35,Z3930,Z35,Z35⟩,Z1027,(R u56 Z2025 56),(R u121 Z3027 121)⟩,⟨⟨(R u7 Z339 7),Z4066,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1219,(R u110 (R u101 Z2304 101) 110),Z3334⟩,⟨⟨(R Z621 u5 5),Z4148,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1546,Z2544,Z3593⟩,⟨(R u65 Z849 65),Z1757,(R u101 Z2742 101),Z3784⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3973,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1091,(R u121 Z2096 121),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u65 Z415 65),Z4086,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R u110 Z2370 110),Z3401⟩,⟨(R u110 Z687 110),Z1581,Z2594,Z3644⟩,⟨(R u26 Z881 26),Z1841,Z2784,Z3831⟩⟩,⟨⟨⟨Z160,Z3993,Z160,Z160⟩,(R u7 Z1139 7),Z2152,(R u110 Z3187 110)⟩,⟨⟨(R u12 Z455 12),(R Z4106 u43 43),(R u12 Z455 12),(R u12 Z455 12)⟩,Z1496,Z2415,Z3463⟩,⟨(R u71 Z749 71),(R u92 Z1650 92),Z2646,Z3679⟩,⟨(R u27 Z919 27),(R u101 Z1896 101),(R u63 Z2817 63),Z3881⟩⟩,⟨⟨⟨Z290,(R Z4014 u60 60),Z290,Z290⟩,Z1183,(R u12 Z2241 12),Z3309⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4126 u60 60),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,Z1514,Z2486,Z3531⟩,⟨(R u12 Z777 12),Z1726,Z2682,Z3756⟩,⟨Z971,(R u101 Z1937 101),(R (R u56 Z2885 56) u64 64),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3919,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z992 u28 28),(R u37 (R u7 Z1962 7) 37),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z320 71),Z4053,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1194,Z2255,Z3318⟩,⟨⟨(R u12 Z553 12),Z4133,(R u12 Z553 12),(R u12 Z553 12)⟩,Z1520,(R u57 Z2499 57),Z3566⟩,⟨Z798,Z1731,Z2693,Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3960,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1044 u5 5),Z2033,(R u92 Z3088 92)⟩,⟨⟨(R u7 Z344 7),(R Z4071 u43 43),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1279 121),(R u101 Z2317 101),Z3351⟩,⟨⟨Z637,Z4156,Z637,Z637⟩,(R u63 Z1557 63),(R Z2562 u58 58),Z3613⟩,⟨Z865,Z1765,(R u56 Z2755 56),Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3980,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1109,Z2112,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z427 65),Z4091,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u92 (R (R (R Z1441 u76 76) u90 90) u91 91) 92),(R u110 Z2375 110),Z3436⟩,⟨(R u7 Z713 7),(R (R Z1628 u28 28) u64 64),(R Z2616 u59 59),Z3653⟩,⟨Z897,Z1865,Z2798,Z3861⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4002,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u71 Z1161 71),Z2198,(R Z3206 u122 122)⟩,⟨⟨(R u26 Z460 26),Z4112,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u26 Z1501 26),(R (R Z2456 u46 46) u64 64),Z3503⟩,⟨Z761,(R u37 (R u1 Z1672 1) 37),(R u56 Z2653 56),Z3706⟩,⟨(R u27 Z932 27),Z1905,(R (R Z2857 u120 120) u127 127),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3923 u43 43),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z998 92),(R u101 (R u71 Z1988 71) 101),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z330 71),(R Z4057 u43 43),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u56 Z1200 56),Z2266,Z3323⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4138,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,Z1530,(R u121 Z2519 121),Z3572⟩,⟨Z811,Z1749,(R u37 Z2716 37),Z3774⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3966,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1053,(R Z2060 u120 120),(R u92 Z3098 92)⟩,⟨⟨(R u71 Z367 71),(R Z4076 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R u26 (R Z1309 u25 25) 26) u28 28),(R u110 Z2361 110),Z3382⟩,⟨Z652,(R u27 Z1564 27),(R Z2567 u58 58),Z3617⟩,⟨(R u26 Z873 26),Z1813,(R u56 Z2765 56),Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3986,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1124,(R Z2141 u58 58),(R Z3155 u127 127)⟩,⟨⟨(R u26 Z446 26),(R Z4097 u60 60),(R u26 Z446 26),(R u26 Z446 26)⟩,(R Z1470 u25 25),(R u110 Z2379 110),Z3443⟩,⟨(R u7 Z722 7),(R (R Z1632 u28 28) u64 64),Z2630,Z3660⟩,⟨Z909,Z1869,(R Z2803 u120 120),Z3874⟩⟩,⟨⟨⟨Z263,Z4006,Z263,Z263⟩,(R u71 Z1169 71),Z2220,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4117 u43 43),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u26 Z1506 26),(R Z2460 u64 64),Z3512⟩,⟨(R u12 Z769 12),(R u101 (R u65 Z1698 65) 101),(R u56 Z2660 56),Z3712⟩,⟨Z947,(R u37 Z1912 37),(R u56 Z2866 56),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3927,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1011 92),Z2011,(R u121 Z2943 121)⟩,⟨⟨Z334,(R Z4062 u60 60),Z334,Z334⟩,Z1209,(R u37 Z2287 37),Z3328⟩,⟨⟨Z609,(R (R Z4144 u43 43) u60 60),Z609,Z609⟩,Z1540,(R u121 Z2532 121),Z3578⟩,⟨(R u65 Z840 65),Z1753,(R u101 Z2734 101),Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3970,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1067,(R u57 Z2074 57),(R u57 Z3110 57)⟩,⟨⟨(R u1 Z389 1),Z4082,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R u26 (R Z1313 u25 25) 26) u58 58),(R u110 Z2367 110),Z3388⟩,⟨Z680,(R u63 Z1569 63),(R Z2591 u122 122),Z3632⟩,⟨(R u26 Z878 26),Z1822,(R u56 Z2769 56),Z3828⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3990,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1129,Z2145,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4103,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,Z1493,(R u63 Z2392 63),Z3452⟩,⟨(R u71 Z742 71),(R u92 Z1644 92),Z2643,Z3666⟩,⟨(R Z915 u90 90),(R u101 Z1891 101),(R u63 (R u56 Z2811 56) 63),Z3878⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4010,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1175 71),Z2234,Z3302⟩,⟨⟨(R u27 (R u12 Z499 12) 27),Z4121,(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,(R u26 Z1511 26),Z2469,Z3521⟩,⟨Z774,Z1723,Z2676,Z3752⟩,⟨(R Z968 u91 91),(R u110 (R u101 Z1933 101) 110),(R (R u56 Z2881 56) u64 64),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3933 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1028,(R u56 Z2028 56),(R u121 Z3028 121)⟩,⟨⟨(R u7 Z340 7),Z4067,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1220,(R u110 (R u101 Z2307 101) 110),Z3335⟩,⟨⟨(R Z625 u5 5),(R Z4150 u60 60),(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1547 u90 90),Z2553,Z3598⟩,⟨(R u65 Z851 65),Z1758,(R u101 Z2745 101),Z3786⟩⟩,⟨⟨⟨Z87,Z3974,Z87,Z87⟩,Z1098,(R u121 Z2100 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u65 Z418 65),(R Z4087 u43 43),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R u110 Z2371 110),Z3408⟩,⟨(R u110 Z693 110),Z1582,Z2601,Z3645⟩,⟨(R u26 Z882 26),Z1842,Z2786,Z3832⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3994,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u7 Z1141 7),(R u110 Z2154 110),(R u110 Z3192 110)⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4107,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,Z1497,(R Z2432 u127 127),Z3467⟩,⟨(R u71 Z751 71),(R u92 Z1651 92),Z2647,Z3689⟩,⟨Z921,(R u101 Z1898 101),(R u63 Z2824 63),Z3882⟩⟩,⟨⟨⟨Z293,Z4015,Z293,Z293⟩,(R u56 Z1186 56),Z2250,(R (R Z3311 u120 120) u127 127)⟩,⟨⟨(R u12 Z547 12),(R Z4127 u60 60),(R u12 Z547 12),(R u12 Z547 12)⟩,Z1515,Z2488,Z3545⟩,⟨Z778,Z1727,Z2683,Z3757⟩,⟨Z973,(R u101 Z1938 101),(R u57 Z2923 57),Z3914⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
