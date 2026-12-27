import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98966515908636) (lf 155653) (lf 155653)) (lf 10994736874783114616866) (lf 1728595) (lf 974899)) (node (node (lf 139273) (lf 1491023) (lf 139273) (lf 139273)) (lf 169328347856916) (lf 6376104027) (lf 139105000063164)) (node (node (lf 87421711769747) (lf 138553498501216) (lf 87421711769747) (lf 87421711769747)) (lf 4228341791) (lf 6913024035) (lf 3522857)) (node (lf 123708011454621) (lf 44535120437257) (lf 136904835899561) (lf 3506533))) (node (node (node (lf 4630585349) (lf 102265856147496) (lf 4630585349) (lf 4630585349)) (lf 1062952877763674276) (lf 12544200349672429731860) (lf 1859763)) (node (node (lf 14161191059) (lf 109964048269376) (lf 14161191059) (lf 14161191059)) (lf 12282405033) (lf 68725718605853) (lf 141304157438144)) (node (lf 88521223397517) (lf 12953559201) (lf 130307497681061) (lf 3506497)) (node (lf 15235113123) (lf 8560262142083443753096) (lf 16040943787) (lf 3359091))) (node (node (node (lf 1630343) (lf 102266124582956) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 103367511432038939215151126) (lf 17249018089)) (node (node (lf 46732801187861) (lf 15435874371) (lf 46732801187861) (lf 46732801187861)) (lf 11585104749883086422042) (lf 53332690001951) (lf 3195149)) (node (lf 6375596055) (lf 55531042054213) (lf 108203214782563847118569510) (lf 3244363)) (node (lf 8412526040113757855906) (lf 7315628109) (lf 68726792233005) (lf 3441023))) (node (node (node (lf 24740957888517) (lf 13087703092) (lf 24740957888517) (lf 24740957888517)) (lf 1466419) (lf 53332287332425) (lf 16846250171)) (node (node (lf 118209782145171) (lf 2031695) (lf 118209782145171) (lf 118209782145171)) (lf 139100906021021) (lf 12986944728738332016672) (lf 3473689)) (node (lf 6509830175) (lf 125908377182341) (lf 57731273498697) (lf 3277149)) (node (lf 127005875298467) (lf 1827023) (lf 7449960551) (lf 1105987)))) (node (node (node (node (lf 9518817198302440767492) (lf 109961632350236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204227498147) (lf 6107619411) (lf 811091)) (node (node (lf 14026940557) (lf 15033876576) (lf 14026940557) (lf 14026940557)) (lf 99517816152213) (lf 6376087579) (lf 7986733119)) (node (node (lf 120407060603027) (lf 16644882534) (lf 120407060603027) (lf 120407060603027)) (lf 106115691405471) (lf 15369789603) (lf 3391797)) (node (lf 1008911880453079184) (lf 99135754527523827993837576) (lf 1049465172316979368) (lf 3424615))) (node (node (node (lf 10000375941) (lf 109962437656616) (lf 10000375941) (lf 10000375941)) (lf 1062952877763625100) (lf 119311307530437) (lf 974951)) (node (node (lf 14161240211) (lf 117660629778496) (lf 14161240211) (lf 14161240211)) (lf 16711606441) (lf 68725987057741) (lf 3227907)) (node (lf 846764701413228692) (lf 1597507) (lf 128108474179749) (lf 3227973)) (node (lf 99517413499043) (lf 1679555) (lf 1941613) (lf 3187075))) (node (node (node (lf 2751602697) (lf 109962706092076) (lf 2751602697) (lf 2751602697)) (lf 4362461229) (lf 8191327264458147414166) (lf 2056315)) (node (node (lf 117108525670547) (lf 16912449603) (lf 117108525670547) (lf 117108525670547)) (lf 9224227824150620029098) (lf 105784551419033653416149022) (lf 3260687)) (node (lf 12819112095) (lf 55531042021381) (lf 135805726957799) (lf 3490125)) (node (lf 1368103) (lf 15906513101) (lf 139104127590605) (lf 10470088732))) (node (node (node (lf 112711552966797) (lf 116560312827956) (lf 112711552966797) (lf 112711552966797)) (lf 12282405043) (lf 123709622509781) (lf 1711436586065690716)) (node (node (lf 2214780949) (lf 123159530176596) (lf 2214780949) (lf 2214780949)) (lf 139101174472861) (lf 141302345441489) (lf 3195163)) (node (lf 6509830173) (lf 8412670172895966150788) (lf 57731273269289) (lf 3375457)) (node (lf 8486322021408760414342) (lf 5436448841) (lf 131407344681134) (lf 14227767303)))) (node (node (node (node (lf 1597573) (lf 123155772080156) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 14295916691) (lf 2056439)) (node (node (lf 936836693155217544) (lf 16912924796) (lf 936836693155217544) (lf 936836693155217544)) (lf 846776247694688404) (lf 14698569883) (lf 1720442135784439870)) (node (lf 981871590655615122) (lf 105015911309471) (lf 8634112179769926238370) (lf 3522869)) (node (lf 11208532131) (lf 128107132035271) (lf 7315742763) (lf 3359083))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (lf 516143) (lf 118761551708308) (lf 16712130775)) (node (node (lf 5704425491) (lf 16644571200) (lf 5704425491) (lf 5704425491)) (lf 16711688361) (lf 68725718556701) (lf 3350935)) (node (lf 1302559) (lf 811075) (lf 8707908163813707907236) (lf 3342663)) (node (lf 125905692598437) (lf 1925327) (lf 68726792478765) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 117659287601196) (lf 92918464454789) (lf 92918464454789)) (lf 4362444841) (lf 9076798001593970114710) (lf 8389615675)) (node (node (lf 117110136348821) (lf 125357748158536) (lf 117110136348821) (lf 117110136348821)) (lf 9224227823600260169882) (lf 1008928926708908190) (lf 3227925)) (node (lf 14966579355) (lf 125907840344261) (lf 9076870068535266394310) (lf 3473749)) (node (lf 10847144907794593103878) (lf 15906480269) (lf 1067481769849749676) (lf 11543830572))) (node (node (node (lf 1302673) (lf 126455917625396) (lf 1302673) (lf 1302673)) (lf 12550856883) (lf 136904298930391) (lf 208915598770268)) (node (node (lf 1261056276323024916) (lf 123159664394326) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 139100905906333) (lf 1153045214564909216) (lf 3490077)) (node (lf 6509830161) (lf 98531217785703672605851654) (lf 7047028777) (lf 3490145)) (node (lf 11342766245) (lf 5436416017) (lf 909417) (lf 15301927012)))) (node (node (node (node (lf 1597587) (lf 138548935098396) (lf 1597587) (lf 1597587)) (lf 103915460010125) (lf 8043744303020015894674) (lf 2056419)) (node (node (lf 82814444134824463330082835) (lf 116560715481146) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819292311) (lf 68725987057755) (lf 141304224751809)) (node (lf 10477894764999764770828) (lf 175926223028256) (lf 1603340847951945826) (lf 3350935)) (node (lf 11476983971) (lf 7969930299079227113608) (lf 16846266603) (lf 3408241))) (node (node (node (lf 581639) (lf 16644374568) (lf 581639) (lf 581639)) (lf 7449600047) (lf 1761367) (lf 16577650871)) (node (node (lf 3556941829) (lf 14228676692) (lf 3556941829) (lf 3556941829)) (lf 136352328220840) (lf 1826911) (lf 3547567)) (node (lf 2080595991) (lf 1859779) (lf 1892455) (lf 3457353)) (node (lf 125906229502117) (lf 1053962173398220994) (lf 8389501005) (lf 3539325))) (node (node (node (lf 756683911430455428) (lf 16644407340) (lf 756683911430455428) (lf 756683911430455428)) (lf 4362412049) (lf 5973401685) (lf 8255266875)) (node (node (lf 1237015) (lf 14228774996) (lf 1237015) (lf 1237015)) (lf 103916399665325) (lf 53332690051153) (lf 3277079)) (node (lf 8191210140627843104918) (lf 125907571875973) (lf 9076870068535266164902) (lf 3408215)) (node (lf 127005338443943) (lf 778319) (lf 909419) (lf 1491079))) (node (node (node (lf 1695903) (lf 12886392896) (lf 1695903) (lf 1695903)) (lf 12550824083) (lf 136903762026697) (lf 141304224653501)) (node (node (lf 1269787) (lf 138552827412566) (lf 1269787) (lf 1269787)) (lf 4362592315) (lf 6913040483) (lf 3227943)) (node (lf 123705863954589) (lf 8486430125394151096454) (lf 136904835915977) (lf 3375461)) (node (lf 1400875) (lf 123709085524113) (lf 1657385143260479568) (lf 2031751))))) (node (node (node (node (node (lf 286725) (lf 12215091228) (lf 286725) (lf 286725)) (lf 96218878664867) (lf 5839167571) (lf 1007715)) (node (node (lf 5436088337) (lf 1695926) (lf 5436088337) (lf 5436088337)) (lf 169328347856916) (lf 6241869907) (lf 140754468831420)) (node (node (lf 102815008792731) (lf 126459138850916) (lf 102815008792731) (lf 102815008792731)) (lf 11732417495893935505438) (lf 106993846205060452603936802) (lf 3195179)) (node (lf 123708011454609) (lf 57729796874249) (lf 128108474212521) (lf 3539301))) (node (node (node (lf 10000343173) (lf 105564391079976) (lf 10000343173) (lf 10000343173)) (lf 1062944631225090188) (lf 12544182333624451366932) (lf 1728691)) (node (node (lf 10403111059) (lf 12885549120) (lf 10403111059) (lf 10403111059)) (lf 16711606453) (lf 53332555767885) (lf 141303889002688)) (node (lf 86322065875085) (lf 17248559293) (lf 125909316706469) (lf 3522881)) (node (lf 8338730055520019054755) (lf 876621) (lf 15772442795) (lf 3424627))) (node (node (node (lf 1122313) (lf 105564659515436) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 103367511405016791359471638) (lf 17249018073)) (node (node (lf 46732801122309) (lf 15436636262) (lf 46732801122309) (lf 46732801122309)) (lf 105015911211163) (lf 6510338079) (lf 3162383)) (node (lf 6375858207) (lf 46734143692805) (lf 108203214782563297027211302) (lf 3260747)) (node (lf 8412490009117514285188) (lf 6241755149) (lf 139104127639781) (lf 3473791))) (node (node (node (lf 9887797121270329483268) (lf 109963242962996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3959857203) (lf 6510288981) (lf 16846119099)) (node (node (lf 118209782210711) (lf 2031823) (lf 118209782210711) (lf 118209782210711)) (lf 139101174472885) (lf 12986944727638820388896) (lf 3490073)) (node (lf 53330676293663) (lf 7822338331541218279556) (lf 57731273498665) (lf 3211615)) (node (lf 127005875364007) (lf 1958095) (lf 7449960495) (lf 1597575)))) (node (node (node (node (lf 1106053) (lf 13892812828) (lf 1106053) (lf 1106053)) (lf 129205167038635) (lf 5839151123) (lf 811059)) (node (node (lf 10805715081) (lf 15302312036) (lf 10805715081) (lf 10805715081)) (lf 12685058213) (lf 14967070931) (lf 7449862207)) (node (node (lf 120409073885339) (lf 138553901154406) (lf 120409073885339) (lf 120409073885339)) (lf 106115691372719) (lf 15772475619) (lf 3424565)) (node (lf 1008911880453062800) (lf 99135754527527676485877768) (lf 1117020816129196200) (lf 3457383))) (node (node (node (lf 13221601413) (lf 11274936360) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 117112149942421) (lf 974935)) (node (node (lf 7748434236364146507923) (lf 123158187999296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953493673) (lf 53332555702301) (lf 3252619)) (node (lf 846764701413228684) (lf 565315) (lf 130307497435301) (lf 3342661)) (node (lf 125905692565667) (lf 1794253) (lf 7315742821) (lf 3219847))) (node (node (node (lf 4899086345) (lf 11543371820) (lf 4899086345) (lf 4899086345)) (lf 4362461225) (lf 9076798002144061571222) (lf 1024123)) (node (node (lf 117110136283283) (lf 116561655005256) (lf 117110136283283) (lf 117110136283283)) (lf 9224227824150620029082) (lf 123710025195735) (lf 3293455)) (node (lf 14966595743) (lf 97926090784102505085681668) (lf 128108608413863) (lf 3375445)) (node (lf 56627600613411) (lf 14027432077) (lf 139104127590573) (lf 11274616839))) (node (node (node (lf 918828891648401540) (lf 117659824472116) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550840499) (lf 119311441764553) (lf 208915598884972)) (node (node (lf 2214780937) (lf 125358553464916) (lf 2214780937) (lf 2214780937)) (lf 103915996946589) (lf 141302345441441) (lf 3326235)) (node (lf 35736342732817) (lf 1630279) (lf 7047258185) (lf 3408225)) (node (lf 1384489) (lf 6510223437) (lf 131407076245678) (lf 14228185172)))) (node (node (node (node (lf 1204359) (lf 125354795368476) (lf 1204359) (lf 1204359)) (lf 1053944579064422562) (lf 14698602707) (lf 2023651)) (node (node (lf 1204243) (lf 105565599039546) (lf 1204243) (lf 1204243)) (lf 12282388647) (lf 16846119067) (lf 1720442135247568958)) (node (lf 981886983952621714) (lf 864796144299262110) (lf 1876069) (lf 3359035)) (node (lf 11476967587) (lf 128107132035269) (lf 109412288176133265261609002) (lf 3539307))) (node (node (node (lf 73735) (lf 123156577386536) (lf 73735) (lf 73735)) (lf 909359) (lf 972894631594852500) (lf 16712130743)) (node (node (lf 46732801122323) (lf 138551351017536) (lf 46732801122323) (lf 46732801122323)) (lf 105565331554472) (lf 68725718491165) (lf 3449251)) (node (lf 2214846487) (lf 1614019) (lf 1044961022799544484) (lf 3375433)) (node (lf 125906229469349) (lf 1794243) (lf 8389501029) (lf 3441021))) (node (node (node (lf 110510650499205) (lf 123156845821996) (lf 110510650499205) (lf 110510650499205)) (lf 368681) (lf 1777753) (lf 1007723)) (node (node (lf 117110136283269) (lf 16644636744) (lf 117110136283269) (lf 117110136283269)) (lf 106115557187757) (lf 1008928926440472734) (lf 3162391)) (node (lf 12819095703) (lf 112713432342661) (lf 9076870068535266394278) (lf 3490133)) (node (lf 96218610196643) (lf 1062963875027648652) (lf 1135037413930401964) (lf 12080021511))) (node (node (node (lf 1433745) (lf 16644472884) (lf 1433745) (lf 1433745)) (lf 12282388643) (lf 136903762043081) (lf 141304224768237)) (node (node (lf 1261056275651919880) (lf 125358687682646) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 7084401006900703232156) (lf 1153045214564843680) (lf 3178785)) (node (lf 6510092321) (lf 98531217821735768159698950) (lf 136904835916005) (lf 3514795)) (node (lf 11342749833) (lf 6510223377) (lf 909393) (lf 15435874311)))) (node (node (node (node (lf 1597603) (lf 94569274638376) (lf 1597603) (lf 1597603)) (lf 130304812884133) (lf 1744981) (lf 2056403)) (node (node (lf 10134659219) (lf 16644522042) (lf 10134659219) (lf 10134659219)) (lf 12282290327) (lf 53332555816989) (lf 141304224555201)) (node (lf 10478164982626875818004) (lf 12953575585) (lf 1603338648727339076) (lf 3375425)) (node (lf 12013854883) (lf 8560226109437932765320) (lf 15906726059) (lf 3441009))) (node (node (node (lf 1122439) (lf 138549740404776) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 52232775721031) (lf 17249018103)) (node (node (lf 5704425477) (lf 14362894422) (lf 5704425477) (lf 5704425477)) (lf 1531963) (lf 53332690034775) (lf 3383707)) (node (lf 4228112411) (lf 1613893) (lf 108203214782563847118798918) (lf 3490121)) (node (lf 125905692565637) (lf 1679437) (lf 8389500973) (lf 3359103))) (node (node (node (lf 900799099506311300) (lf 12215287860) (lf 900799099506311300) (lf 900799099506311300)) (lf 532521) (lf 53332287348809) (lf 16980599019)) (node (node (lf 5838659603) (lf 15033172047) (lf 5838659603) (lf 5838659603)) (lf 139100906021045) (lf 53332690051105) (lf 3375385)) (node (lf 1318945) (lf 125908377247941) (lf 9076870067985174806694) (lf 3424599)) (node (lf 127005875314855) (lf 909391) (lf 909415) (lf 12483354682))) (node (node (node (lf 927837191354318982) (lf 1491011) (lf 927837191354318982) (lf 927837191354318982)) (lf 1482805) (lf 136904298930377) (lf 140754468946156)) (node (node (lf 50031738724379) (lf 125359358771296) (lf 50031738724379) (lf 50031738724379)) (lf 4362592303) (lf 7181475939) (lf 3309863)) (node (lf 123708011454623) (lf 8486466157489704943750) (lf 136904835915945) (lf 3391845)) (node (lf 32438747488291) (lf 1008921229322191048) (lf 1007735) (lf 16912449543))))) (node (node (node (node (node (lf 286739) (lf 105563585773596) (lf 286739) (lf 286739)) (lf 102816082665643) (lf 6107603027) (lf 1007699)) (node (node (lf 663569) (lf 14228570196) (lf 663569) (lf 663569)) (lf 169328347856916) (lf 6241869851) (lf 7986864223)) (node (node (lf 120407194837147) (lf 16644866148) (lf 120407194837147) (lf 120407194837147)) (lf 106115691405495) (lf 15504023779) (lf 3244331)) (node (lf 864779649745649808) (lf 99135754527527676485877828) (lf 136904835670185) (lf 3359079))) (node (node (node (lf 11074084997) (lf 11274838056) (lf 11074084997) (lf 11074084997)) (lf 1062952877763674252) (lf 12544200348022960848916) (lf 1126035161941164210)) (node (node (lf 12013723795) (lf 13893107776) (lf 12013723795) (lf 12013723795)) (lf 12953510057) (lf 68725987057749) (lf 3162371)) (node (lf 103914654638229) (lf 17248559265) (lf 130307766132933) (lf 3547567)) (node (lf 95119098552483) (lf 12175328519692063703106) (lf 16846250155) (lf 3252619))) (node (node (node (lf 2751537157) (lf 11543273516) (lf 2751537157) (lf 2751537157)) (lf 16040583343) (lf 103367511432038939215052822) (lf 16712016089)) (node (node (lf 83418980840616371454885892) (lf 2031683) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 138001260044443) (lf 6376087639) (lf 3211535)) (node (lf 10805829787) (lf 55530236715013) (lf 128108608643271) (lf 3293515)) (node (lf 8412526037914533249156) (lf 100344827939109294114897932) (lf 130307900350637) (lf 3506559))) (node (node (node (lf 95118293082253) (lf 12080242740) (lf 95118293082253) (lf 95118293082253)) (lf 3557187619) (lf 5973385289) (lf 1135045110511911098)) (node (node (lf 819742003734659206) (lf 16912449615) (lf 819742003734659206) (lf 819742003734659206)) (lf 106115557073053) (lf 141302345490649) (lf 3522841)) (node (lf 2214830097) (lf 8412634141899923931268) (lf 7047274569) (lf 3318163)) (node (lf 6715398561535624495238) (lf 1712209) (lf 131407411994799) (lf 13422878792)))) (node (node (node (node (lf 1204357) (lf 116558702215196) (lf 1204357) (lf 1204357)) (lf 129205167055019) (lf 14430150867) (lf 679987)) (node (node (lf 14026940553) (lf 15436529766) (lf 14026940553) (lf 14026940553)) (lf 12685058197) (lf 16846151899) (lf 1720442135784570974)) (node (node (lf 120409073901723) (lf 16913465468) (lf 120409073901723) (lf 120409073901723)) (lf 106115691372703) (lf 15504007331) (lf 3473717)) (node (lf 1335331) (lf 99135754527527676485861384) (lf 1117020815994978472) (lf 3506535))) (node (node (node (lf 11074183301) (lf 13892911144) (lf 11074183301) (lf 11074183301)) (lf 385067) (lf 119311307415701) (lf 7986798679)) (node (node (lf 1220629) (lf 125357211287616) (lf 1220629) (lf 1220629)) (lf 16711688373) (lf 68725987057693) (lf 3285391)) (node (lf 846763051944411276) (lf 581699) (lf 1062977070778040516) (lf 3211591)) (node (lf 125906229436579) (lf 1925325) (lf 8389501035) (lf 3375485))) (node (node (node (lf 4899282953) (lf 13892943916) (lf 4899282953) (lf 4899282953)) (lf 385065) (lf 9076770979996205891734) (lf 8389615723)) (node (node (lf 99516339626117) (lf 117661166649416) (lf 99516339626117) (lf 99516339626117)) (lf 9224227824150619963546) (lf 123710025195679) (lf 3326223)) (node (lf 10671579287) (lf 97926681079912863791333380) (lf 127008828350631) (lf 3391829)) (node (lf 56628003282983) (lf 15906480325) (lf 130307497500845) (lf 11275395112))) (node (node (node (lf 253959) (lf 123157382692916) (lf 253959) (lf 253959)) (lf 12148170915) (lf 136903762043093) (lf 208915598884956)) (node (node (lf 5972860937) (lf 16644735060) (lf 5972860937) (lf 5972860937)) (lf 139100905971885) (lf 1153045214564909264) (lf 3391773)) (node (lf 53330676293661) (lf 56630687899719) (lf 7047258153) (lf 3440993)) (node (lf 2751782921) (lf 6510223433) (lf 7449976913) (lf 14362402902)))) (node (node (node (node (lf 1335431) (lf 126454307012636) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 14430134419) (lf 2023635)) (node (node (lf 1543675923) (lf 13087752250) (lf 1543675923) (lf 1543675923)) (lf 12282388631) (lf 1126021967331868826) (lf 1720439936224313406)) (node (lf 1286173) (lf 864796144030826654) (lf 59930162520133) (lf 3244351)) (node (lf 12013838499) (lf 128107668971721) (lf 16040960235) (lf 3285391))) (node (node (node (lf 188423) (lf 125355600674856) (lf 188423) (lf 188423)) (lf 7449468971) (lf 117112082825364) (lf 16577781975)) (node (node (lf 3557007381) (lf 13423370312) (lf 3557007381) (lf 3557007381)) (lf 136351657132200) (lf 105180088500219139439820828) (lf 3482023)) (node (lf 4228128799) (lf 1630403) (lf 1062975421309026468) (lf 3408201)) (node (lf 125905424130181) (lf 1925315) (lf 7315693645) (lf 3473789))) (node (node (node (lf 110512261111941) (lf 125355869110316) (lf 110512261111941) (lf 110512261111941)) (lf 4362444817) (lf 53332287348821) (lf 1007707)) (node (node (lf 810733704834072708) (lf 138551887888456) (lf 810733704834072708) (lf 810733704834072708)) (lf 106115557187741) (lf 1004422578034032798) (lf 3211543)) (node (lf 14966579351) (lf 125908377215173) (lf 8781695141208057757862) (lf 3539285)) (node (lf 100616656707747) (lf 663631) (lf 1957999) (lf 12080701492))) (node (node (node (lf 1302663) (lf 138550545711156) (lf 1302663) (lf 1302663)) (lf 12282388627) (lf 123709622493385) (lf 141304224768189)) (node (node (lf 1261056276323024904) (lf 126458199326806) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 1564735) (lf 1153045214162190496) (lf 3326241)) (node (lf 87046201075363972919820304) (lf 127008023060679) (lf 128108608659657) (lf 3539297)) (node (lf 15637749925) (lf 123709085556937) (lf 7315726417) (lf 15436144742)))) (node (node (node (node (lf 873787397950718084) (lf 98967321215016) (lf 873787397950718084) (lf 873787397950718084)) (lf 130303739076749) (lf 51132995625029) (lf 2056371)) (node (node (lf 10403094675) (lf 12885450816) (lf 10403094675) (lf 10403094675)) (lf 9076653868811560468630) (lf 68725718605909) (lf 141303956119745)) (node (lf 10478164982626875768844) (lf 17248559295) (lf 1603340847951945796) (lf 3408193)) (node (lf 15235080355) (lf 8560262138234951729288) (lf 16040943843) (lf 3457393))) (node (node (node (lf 1237127) (lf 98967589650476) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 47834326425623) (lf 16712130777)) (node (node (lf 5704687637) (lf 15301640259) (lf 5704687637) (lf 5704687637)) (lf 11585104751532957909034) (lf 6510338139) (lf 3178761)) (node (lf 6375596059) (lf 46734412161093) (lf 108203214782563847118798886) (lf 3539273)) (node (lf 125906229436549) (lf 6241787981) (lf 68726792429645) (lf 3383707))) (node (node (node (lf 900812293645844612) (lf 105565196386356) (lf 900812293645844612) (lf 900812293645844612)) (lf 335889) (lf 6510288983) (lf 16980599003)) (node (node (lf 5838725143) (lf 15301640271) (lf 5838725143) (lf 5838725143)) (lf 103916399599773) (lf 12986944728738600517712) (lf 3408153)) (node (lf 35736342749213) (lf 117111747289221) (lf 1908841) (lf 3490135)) (node (lf 100617059360931) (lf 1712335) (lf 7449927727) (lf 12885426183))) (node (node (node (lf 1187857) (lf 1597622) (lf 1187857) (lf 1187857)) (lf 169328347856916) (lf 1117015867454570696) (lf 1153060609606910140)) (node (node (lf 10404368998033204142098) (lf 126458870415456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362592287) (lf 6778806307) (lf 3408169)) (node (lf 106113677893777) (lf 1646665) (lf 128108608430249) (lf 3424613)) (node (lf 58827831861283) (lf 941365585509941392) (lf 974947) (lf 92369446043676))))) (node (node (node (node (node (lf 548883) (lf 13087506460) (lf 548883) (lf 548883)) (lf 102815948431523) (lf 5704933395) (lf 1007667)) (node (node (lf 10805715085) (lf 14362787926) (lf 10805715085) (lf 10805715085)) (lf 20669964308) (lf 6376087635) (lf 7986864191)) (node (node (lf 102814874558611) (lf 138553766936676) (lf 102814874558611) (lf 102814874558611)) (lf 106115691405487) (lf 15772459235) (lf 3375413)) (node (lf 1008911880453079196) (lf 99135754491495030974873608) (lf 1117020816129425576) (lf 3408231))) (node (node (node (lf 13221568645) (lf 13087604776) (lf 13221568645) (lf 13221568645)) (lf 8707709974640019669132) (lf 12544200349672429617172) (lf 2023543)) (node (node (lf 14161207443) (lf 116561118134336) (lf 14161207443) (lf 14161207443)) (lf 16711688375) (lf 53332555767837) (lf 3195139)) (node (lf 103914386137229) (lf 1153027620231151776) (lf 130307766132901) (lf 3178821)) (node (lf 125905424130211) (lf 1695949) (lf 9224444023324234498218) (lf 3449251))) (node (node (node (lf 4899020805) (lf 13087637548) (lf 4899020805) (lf 4899020805)) (lf 1071961176664260774) (lf 9076798002144061571270) (lf 1153058410315186392)) (node (node (lf 99516339626131) (lf 2031811) (lf 99516339626131) (lf 99516339626131)) (lf 7010609527555859234970) (lf 6376054815) (lf 3244303)) (node (lf 10805829783) (lf 55531042086981) (lf 128108608643239) (lf 3342667)) (node (lf 8412526040113757855876) (lf 14027432133) (lf 139104127639725) (lf 3539327))) (node (node (node (lf 95118293049477) (lf 13893009460) (lf 95118293049477) (lf 95118293049477)) (lf 3557187603) (lf 6510288969) (lf 2072701)) (node (node (lf 963857191810515078) (lf 117661971955796) (lf 963857191810515078) (lf 963857191810515078)) (lf 139101174472877) (lf 141302345490641) (lf 3162395)) (node (lf 4362346525) (lf 8412670170696942895236) (lf 7047274537) (lf 3342687)) (node (lf 8486285992611741450374) (lf 53331750395977) (lf 131407344877774) (lf 1695879)))) (node (node (node (node (lf 1335429) (lf 117658213859356) (lf 1335429) (lf 1335429)) (lf 129205167022243) (lf 14698586323) (lf 13651140118577370775602)) (node (node (lf 14027071633) (lf 2031798) (lf 14027071633) (lf 14027071633)) (lf 12148056213) (lf 14967070875) (lf 1720442135784570942)) (node (lf 120409073868947) (lf 105015911309487) (lf 15772442787) (lf 3506485)) (node (lf 2886000675) (lf 119311039013063) (lf 1925227) (lf 3539303))) (node (node (node (lf 13221666949) (lf 116559507521576) (lf 13221666949) (lf 13221666949)) (lf 385063) (lf 118761551708356) (lf 16712130791)) (node (node (lf 3556941843) (lf 126456722931776) (lf 3556941843) (lf 3556941843)) (lf 16711590057) (lf 68725718556749) (lf 3326211)) (node (lf 846764701413179532) (lf 680003) (lf 1062977070778040484) (lf 3227975)) (node (lf 95119098552453) (lf 1794255) (lf 68726792478821) (lf 3391869))) (node (node (node (lf 79791760605864921497911300) (lf 116559775957036) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 532527) (lf 9076798002144061472918) (lf 8389615707)) (node (node (lf 117108525670533) (lf 123158724870216) (lf 117108525670533) (lf 117108525670533)) (lf 9224218816401005428890) (lf 123710025162911) (lf 3490067)) (node (lf 12819095707) (lf 117111747322053) (lf 131407143297191) (lf 3424597)) (node (lf 10846892702916925472774) (lf 13758931085) (lf 139104127393965) (lf 11543085063))) (node (node (node (lf 9961593105864873607174) (lf 125356405981236) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12148170899) (lf 123709622509769) (lf 1711436586065690716)) (node (node (lf 1261025489326342152) (lf 138552693194836) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 139100905971869) (lf 1013431976446263456) (lf 3440925)) (node (lf 4362346513) (lf 98530627489893313900199942) (lf 57731139051561) (lf 3473761)) (node (lf 1333122667058085896) (lf 53331750363153) (lf 909421) (lf 15301640199)))) (node (node (node (node (lf 1335443) (lf 16644276252) (lf 1335443) (lf 1335443)) (lf 130303739125901) (lf 14698569875) (lf 2023603)) (node (node (lf 1812127763) (lf 13893058618) (lf 1812127763) (lf 1812127763)) (lf 12819292327) (lf 53332555817045) (lf 141304224751841)) (node (lf 51129505521685) (lf 1581121) (lf 13134568226422340206660) (lf 3277119)) (node (lf 15235063971) (lf 8560262142083443769540) (lf 15906726115) (lf 3375473))) (node (node (node (lf 319495) (lf 126455112319016) (lf 319495) (lf 319495)) (lf 4228243495) (lf 118761551593620) (lf 16577781943)) (node (node (lf 5704491029) (lf 14227767363) (lf 5704491029) (lf 5704491029)) (lf 136352328237224) (lf 105181121517887267174711324) (lf 3514795)) (node (lf 6375612447) (lf 1728707) (lf 1062977070777794724) (lf 3424585)) (node (lf 99517413499013) (lf 1925339) (lf 7315693613) (lf 3506557))) (node (node (node (lf 110512261177481) (lf 126455380754476) (lf 110512261177481) (lf 110512261177481)) (lf 532525) (lf 48934106603593) (lf 1007675)) (node (node (lf 954862087049461892) (lf 14227767375) (lf 954862087049461892) (lf 954862087049461892)) (lf 139101174472891) (lf 1843297) (lf 3227927)) (node (lf 14966841503) (lf 117111478853765) (lf 9076843046387410583718) (lf 3359063)) (node (lf 127004935774371) (lf 647239) (lf 7449960551) (lf 1490951))) (node (node (node (lf 1433759) (lf 12483739706) (lf 1433759) (lf 1433759)) (lf 12550824099) (lf 136904298930389) (lf 139105067180221)) (node (node (lf 1261056276323008520) (lf 16644751446) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 35738356244511) (lf 1859683) (lf 3211559)) (node (lf 106113677910173) (lf 7896134315035445444742) (lf 128108608659625) (lf 3309923)) (node (lf 1044928033423917192) (lf 114912724066449) (lf 893009) (lf 2031623)))) (node (node (node (node (lf 1089541) (lf 12215189544) (lf 1089541) (lf 1089541)) (lf 846771849111306380) (lf 51132995510293) (lf 1859795)) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (lf 12953510069) (lf 51133398294557) (lf 141304157634784)) (node (lf 88521223397525) (lf 141300197744801) (lf 130307766132963) (lf 3440961)) (node (lf 12013887651) (lf 8560262142083443769480) (lf 16846282987) (lf 3482023))) (node (node (node (lf 1368199) (lf 12215222316) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 103367511432038939215151174) (lf 141303956185305)) (node (node (lf 29139004465157) (lf 15302418532) (lf 29139004465157) (lf 29139004465157)) (lf 11585104751532957909018) (lf 6510338135) (lf 3227913)) (node (lf 4228112407) (lf 55530505183301) (lf 108203214755541699262988326) (lf 3195211)) (node (lf 6641602578041397330052) (lf 6241755205) (lf 68726792429613) (lf 3408255))) (node (node (node (lf 1155085) (lf 12080144436) (lf 1155085) (lf 1155085)) (lf 532497) (lf 5973401673) (lf 16980598971)) (node (node (lf 10256777031044682629126) (lf 15435874383) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 139100906021037) (lf 12986944728738600517664) (lf 3424537)) (node (lf 4362346527) (lf 125907840311429) (lf 7047274597) (lf 3539287)) (node (lf 127005338427555) (lf 1695943) (lf 909359) (lf 12886007872))) (node (node (node (lf 2214731785) (lf 13423263816) (lf 2214731785) (lf 2214731785)) (lf 20669964338) (lf 1794139) (lf 140754468946108)) (node (node (lf 10404369013426501148690) (lf 16644833376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228341807) (lf 7181492323) (lf 3457321)) (node (lf 123705863938193) (lf 44535120453641) (lf 136904835899593) (lf 3457381)) (node (lf 10994520702001000833058) (lf 1008921229322190992) (lf 974931) (lf 94568469331996))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a964ed866c954709c4550c2dd15392a7e1388a9d8cc2082c1644a9b83361892263c4c7098a25a2385c06f0d861ea4379444f81821c2a224c4490c2a113a505c64b0cd91e5631a8375089d1b26505806e859b1e5436442c7859a1874163436986660da254cc375088d14c60d885050a612a5e2018420952b17543474a938baa251a548c30d061601ea547c27105aa0b2a546c40308852a2e282855093d318042ff8a7c8e170a0438589e90cd92a2606c84b908952a1e0d28207043d2a1610381a29507102425d843e8eb7192c34846a58f521a9400447298f4a1ca235fc7a50d7d1ace26f86b30eb52a06238844a94ff1e143d64a7d850229ee49e842094f31c8c18c4a77886a10dc206847c8e8f1d1c1d24a7585021c240774a7384d60b641484a7183920a72537c709050129b62d4868094d71034235843094d311d421b4a678eda138a337c6070c1619bc532c77f0a3126364c6851694c713fc280891a94c3129421047b18c0a10823a6c74d07121ec439a4a438682290a52fc2830c1a108252ec4b908a1276e4ed8420948f1604299499982d2138a3bfc9990efd28c62338a469317119c51846e393161b8a372c5b30cd51b7e3d386de8d731ae437246c58d8a01ba52dc9150e692966131827d84fa1c2407b4a5786da295627c853a94a7186c27a83c7085d29460a88112949f15e432346ff80d2089a35ac6b50dfd29360b480b7094e138c21085f70c121462525c3c90d05292605b8a30948f0fb42714a4586d6155a3a0c741074928e60b38318862701cc189497d92fa28e2521c4f90a2d29061a0856b0a3928fe231817301e128f628d8609084528e62308a3894770d044c04a398682109a518c169146128de23d8a358afe191a519c4651463013407b4a2f85ce1a643414a2d8aee14ba515c0bd084528a61a8852c944f17242974a2586b614d23a1c7610d5b0e943568742944701a41144a218c36287e1a7846b085d28763b986e29437186433d4a1986b214ca50bc66f0c0614624fec5050aee27f250ac57107da0e2a509c5050c6a0dd42ba8556831718bc2bc818a94231464301866a941f11dc21b4a0d817a0a1a3abc7bd0ead071e1388305059507060e0800f038d282e36487950e2d28261ad842e940f103c21a4a058a0a0d542ba8532836b06d41b085329407132c2098446940324c44f749ff881e10ba4fec1a70a5d1eee3dd87bd0e0d27ee2cf862493f30d3c21749f78bb612fc34949f584c609fa4f9c4f90a3127c63d586a693df192c33549ed84c627ae14289310cd527a63d387b293cf16542f48245047e0b220c5c3751342187c2ab4187830e01c40c549e582a2123c26849e3817a119434ac2810c1a108a349c6950bf61a4a4f0c6570579277e30086070d21277630186070a362486490827e93b71ecc3a7c7a70e9d2766200844a93af181c33649d58de201ec4e9c10306220b2a378c2050de127461aa852c939f176c2fc49cd8c321a024e5c37508a12256083889493931424297473f8e7e0e92378c30f05911ade35b86f0938f197c34f49c5834a068a35dc6bb0e260afa4e1c207059d27062068430937f180414149bd937a0462184c307061126be25f86908293051416582cf029226ba4dec9190ddd26ee1aa843693730fd427a49b785d219fa4dac553115d26ce49e8422936324f414249af847a01ea4d6c5db0a7926ae28d89a98efe1ad43868286934f141429649a58b9614ba376c7b10dd906164bb8286829713b427a814b0309268e1e6867a93430dd431a844c8b7f192c2df866a933f1944336499d8c5e18c41bd499b8c2614ba4ccc79f0f69265e1aa853283a706940e981f6932b1c441414993803a264619983350739263e14189210a350c26184807a931b1dfc3cf875093171dcc3db4989834e14ca4c3c7990ef71ec43bd4985881e10c24c1c39f073a0f1c1b446b38d661db24c0c403084525fe3d586e892fb138c4aec95d0e9925ee2e5867c92f309f44bbc9150e3925d63d58702899b133424a49738c3e14ca45cc8b90039225620880aa8efb1e9c3be47db912a1f6c00e497190ba21d434c887292df18bc2b986468da71ea4369496d8d1a25ae4a9876892d301bc1d286c50f561cfa4b3c61f085214ca4b2c4770861258e32f867e92c31c843b8c7730ee1257e26f87af8f5e25763d8876a92b71034226495992521e623cbc9530f2d25064a087ba8f131e9c3c449578b0214ba4aac77912a71ef43dd49518f121e9c3e0494f8cbe18924a6c5050aee154a4a5c14d014603924a4c4bf09bd251e25c868c928b1f043d3875a9287103c31249418f7a1c6a388c6b90e2124fe20684468e131c243d886dc927b1d4c387493b896219b23d0c7a10c1d1af6037804f0d861ea435e493981a20a42366c7310d6301bc35886cc926f019403d4935895a137a499c33b084524c648c87b28ea71adc3a9492f84c60a020c9c229044a064c109492d82e624b2495c92b063124b618c866d12571c74494c7b10f5d249e20b8624924b1de43c2c7bd0f09070e006801703851aae004806f0d4e1eac36246a980121aac35449238a322486386891f8f3e1dfa391c6b90e4524763d8874c923700241d286a90f4a1d0248cc6b30e15245e328866a922b1ec4384417982fe05e403d43b5876a0072489c3eb0956138a488c49b0976137a487c355085d) (q (ReplayFast.packedGroup 6 0x196c32e88c30a5a14bc018835103561e8a55cc8a50b961a0430c865b0cba14b4297803103561e4400c806915712c7e39787e306de0a0c29d86cf0e192c7617d82fd0d5d2c6e27c85630a312c663bd873493db096c4f68b19054e217258cc25b054627b24c8c5db06da18b4201873d0ebe1e3c1c58389087e110c29d83e90686131406d899093db27b442d4b178b92170c4334ad58cae0be44d7486790ce2b5258ac17302ce2042589c8830036004400c8792959318c45644b118eae1b6a071c0e307c2111a587c463016e129c2104b0d8cae26ba585c5050ae614ba584c65715e12c1e30c861b0aae0a6c2264b058ae6141423983751426154401f829b03c607844d085e9082a0ed42ca8b0386b214b2580c2a310d92bfe4d7888695fb15442ab8afb848617a257cc3750a0a284c2a882430bd207942ca81910a5d25163468945087d2bde38689f495eb1c7448a89f495e70cec1b58384935f18ac4d74af18c52176c3474aef8d5e1cbc1b84aed839207ba575c47314692ba62b7834114792b9e50a87370f812b962bc855295c7197433f49d580222752547c8e3151d2b862d48682953b238c42c82e7151f2a745474adf897a130c4b44add809205c407b4adb91b20b9c526ca9d14991cfe008873e95b3101c2104ad78506296c1c64ad580360064008878a95a711cc4504ad1803600640088790959f19fc32e86830b9e171c4528a9d00361e8a066c4a309c5031e06680c70039225e23886468fb7225c3ed4acd8e3a245413f4acb817a0a02564c579158f11cc32347db953a1f6a562c3eb12d12a7633f86830cb619742e78010917f18bc527473f8032006c39f43e382d2129c23188bf07c52a3e33f86830cb619742e789d495030dd41cc47db8cfe1a0c32d865d0b9e006c00c87da94cf013450a4765803600643b249d981b212e44ec4a63809a119c50a4a4d8cfe1a0c32d865d0b9e1e7600d879c93db0ab443c49d58036006400e499d8d321a5c45548c78686109a461c0b70d321a5c45088ab094e05a44c588bf87da1b7c53348bb87ae1b341b948b98ae61414299852f079a016245ac2dd00ca087a44fc61b086121f612785ad12d121861038aad0035211e13c8a9d0031209e1fc8090900f198c24a47f18cc6043c26584948fdb1124225863506f11fae28386248fcf09e413b83b28fcb042c331899c8fc7099413386a88fc31f4411287d5879e10d23e8c3cd086913360818311058d01460288090821b103c331810d09991f2627d87a08f7b16cc41a47ab861201ec08182c68f5309dc16745598c4610d22aac5550c2615623d3c10f07651e7600c879c8f4b0ccc21a47a380321e423cfc2dd13a901e632889ec80eb01d403c401d8ff200723c9c7d90f251e463ef87908f171f543c5479d8fd622e23bbc7ed0eed1dce3fa87728ecb1f243b2475d8fe21d723a4c7cd0e911cfe3e8873e8e331f9438c45038cba140a1dcc7e707710cd6020833486531f8419443df848a29221b1c3df06c50dee1ef837a86ef0f7c1bb437987be0de21b9c3d706e50dc61eb837086df0f5c1b74373865a0dca1b8c32d06e10dbe196836e87731f8c1dc401b80360ee2008c0110771006600c83b8803b231c00e479390fa00723c8c89f00391e2e430801c8eef22ec00e4773918600723b2c80700391d7645f801c8e93209c00e473f908e007238cc8b500390ece1d9801c866b0cd400e43298652007219bc33700390ea61d4801c86670ccc00e433986720072004c71900111bd638c86f48dd71c6437543a58eca0e92037c76500dd1be63d286f88daf1e9436b46d18f4a1b42397c7a50e5d1c963d5873e8d4f1eac35346c18f561b02361c7a90d851b9e3d486e68e031c94380460f8f4e183a39bc7a70e6d0f163b983c481331dcc04c47458ee61d7239dc7730e751ce63cf879c8d9f1e7c3c546cb8f3e1ce22c9c7bd0b25183e3d1860e8b271e442c946c78f26164a264c77709910f163a483c4874b1d141d240998d9e0262037c6cb00dd1b0e361806e8d5f1b1c03740098d5e0022524c5950bd1279e2318a4c93ab09c44ea49918662298a1f1c461149105261f189e680f301e40a449839322260a35ec0330d7926761828a8e8a6315dc29846f18c622a02281c40f0929062e239818a89a309c437841d1806e07420e7c037039d13261988502869b0cac1a643fd87b213221a5c32b0695013e019804e86e700e41b9437180720dc21b7c03906dd037e01a80de86c70cd44ce405986660d8a01dc03b00b1016e01d805a87bb0f741fe43ff87ba0ffa1fdc3dd07f5039e01e80e681cb00f407241e7807e079a0f2c03f03c90f861f084d088330cdc20c436586660d921b3c33306cd179e1f185e68bd30f8c2f445eb87c617aa288c3390a2113561f084d489a70f84269437b866a0dea1bbc33506ed07a601f81e886f30cd41bc405d807601724f2c3e113c9252e01e894a9587176c27c853c95831ec43364abf8c6a0dd42a842cd859a01ba4f8c00913e21b52227c4b1089d2af6347824d0d1a050c12e86c98d920c0a0ecc1d9048d1a9e35380089577082411047138f7a1c4a55cc12b013a04ba55bc50903452ad630582829567198c16547a18f7a1e82558c0fd05812abe10382c8955b19841644aab8412068a381c4b9088d1ba63d586e90e0603f40028200955319b4553c931050d) (ReplayFast.packedGroup 6 0x4cc0a084de9277194449d4b95826603ca160c2c102760af25c9c74109fa1aa2558c60d080e2ac23a1c6370a1a07842a944b58e8612d25c8c4af171f16e43344b8d946603dc213804506992e2e27e8518909714142ba852e908b25dc5b389688f9f212c3e7884512d12e2612b881a939718d44e54b878bae14ea5c2c75708852e0e0b786ae9703142419c4b7f8a1214d25aacb3d16aa16d439248d982e60c623cec8d90f392df632d865d0f450596024816501ed2b3e567884296f7094c12d884296f31f8c3a04b7782da0c625bac49709bd2dce01a803301e90ade1488269056d2dc63b884e096df0cdc19c862496db0f541ec84e096d70fac25184dc96d310841df842296c32d841fe4b67865e0cac2114af98c6a15d457c42f782be0bdc18c4b658b961a025b1c657026e2cd40784b61880a12042104b5f817a24ba4f8c403080e27c406f4b358cae050459a46c38d861b1439386a7080e108421183bf069904de09a81370d211c2e385817496bb0f6c1ec868c96b70cbc19887a096b3195c2618b3496af195c17f85df0d1d2d5659e851d068e1c924e6c9cd0a6927a6597883b13d220e255cc82d157127a64f4881e96a717542a94b518f861b3c29d49e9904227a45a7c2a310392d262298423084e100c4188471094e20ca5a3c4c311752d162da874093d327a44174ab98022006c00c874893d302f41538823168e24bc38382630c6620943e5882b169220a45a28833157213c425c8465017a24bc38787530e0e254c38982630cae0be458f86910d260afc0af816f049e17fc4f485d9090a1b14211833d0e492ae63e6864508e220c41bb840312a6195c17c8b4d0c561e84347883709ee2ae25a4c0bd054e208c5a3892f0e0e254c3198b490c8e15e441b8b4d85f22c225a5c6570f412d2605e892f0e0e254c239847b10622b544194b478d2e230c4194b2f823a2cbc4864b45817a230a597c3e3165b096c45943e3854e224208ec3e311362cb408e8b2e96871ce43864b3389722a762ed86290d19047608e8a2384a62a7208ec25b116204744f3c2e7166104764768873017a096c458869b11fe118c13188e31666196c32e867313aa279c141870f0d6e1d4c3b8825310b2288c40b8169094e0472511ca2300d206ec0d5812f0256027400e4b41813a035a4f3c3bb08c621cc05e88e10fee2314482856d05061c3c3868a1d0ea61dc448f8add147a2ce459e833b0e8e094c12689e710b22b7c358881700d205841e983e509c12cfe27085f30d252cf62d584fb0a312cee06c80f09673101424b8420966f0c7414e4b3391da118c32b887304c602f447087f7118a1a042d48b33120a15b414187070e1e1c344a98a1d0ea6247c56e8a3d0a320d1c2fe860909f6108424b8747049a2b7c3588b3586021a42599c5cb1663094c42c4b2f84b622c2596c88f04b60a7c4584b2986a215d4296411d823a109c271805f06760f941e94a4d8c5623da44cc65b0b861a021f1c3e3110a0a8c5948899054e229a44cc89910d2098c5668a4d16570944427479d80221e72526c8d9149a0bc44068a3985f228e2594c69913db096c45343e387c627b2593c2a710ed1a5628d87830f021c443a9869495a30a9c44543e384b60f8c5684ae9854e2232568c25315a12b9e48a828695a3210c153883e937322844c8c2a710fd1e8e4528ad087c71e8c05e8ae70aba0f8c59582f105ce229444988ad100a098c565870f0e1a1d4c3b8891f13ce22ac4c885a90cf6196c32e8b27114211ec4dc8ad09323157428c8a4109f222842bc88ae87c7157405e857f0ae6172c341867b145e0bc430d86110fba228c3ef8893100a2284457837904c6013423283e3159622ac3878711143a264407988a901b211c42264ae7817a2ca459582f105ce21e444988ad100a18cc13186471596114c387870d0ea6247c57488a108f611cc4558ae711512cae3418acf0cfe171c2e7865d054e2c4a594c0bd0b961a0c33d8a2f05e218643088893100a14b432382630676114c565870f0ea6109c51584a7080622ac23888a8964f11945744b25941a1c245194b23817a2c7e49789150e3a2c3617c831895cf100c587476580221d924bbc035006603ca461c2f9125e05cc4bb83188f471a6405e825b133a21e43ee889d1146224c231865704c6094c126825d10861e8c2ae88c3115a0a0c383870f0e1a254c3a9891f147a0d041a388a10af222bc27c85db0c522c92461c63f0c66267423186990fbe1a5c2bf85730b96230c45088af06f2201402685db0c520bc4340861b0cba038c45484bf06da2b9c34640e381c611323d1c69904a6210c12e824d04c618cc32b899d08c6228c44e87dd017a1e8c456856d05061c1c387870d0eae254c3a98771123e279c51e880506760d241a082f1163e22a4201862b097e2c3422087a10602036c27e86aa963f1a64450826305061c1c4a986330cae228c44e87dd0d2e10e42398b23115e2bc458f83010d5d2c8e1ba839d160e0e5c04686810b9e0ffa58fc4f913b3176c3148b1e8f47267434c87a316462014201816913b222a2592c5190d1a16ac56f4b23933a1a643d18805159624f45874b2186d62ae62ea85508f470bc43d149d9933a118c34c80bd0f460bc456588050e1e230c2538a1d0ea61dc423980f1161e276426f47a38b9626742318699114a2ae434088050c32))) (q (ReplayFast.packedGroup 6 0x19c265ac1b5019e187c21a4cb38822026c21a4cb18b420b42560c5a90a592a4e2318263152505362dd89ee8147028c0a64a93817a129456046f986ea2afc54984468b5f1efc5dc41cf89f218a43c2864b12d21abc2d785e10b261be42a1818f039d32be1e483fe8f8305b425387c0995b17b45dc4cab8cbe09ac16d82ca86d30f341b44ca99152095c4284ca7914e095c4274ca5915e095c42b4855915a095c42a4ca38b6630f464d4ca184e609d43c84ac195820a1264fc8a70d3223ba64ec431085e032c1994c9b8b66325a64cc4c30d21325e27c855f0a311f063e084de958718a45614c95865e0cac2124c938c7212fc47b4c9182e631fa0a6c14d01cd323e05c804701ed3236234843095831c3c48c87530f662b02645c4b1174d3226139833497372e6c474883311f630fe232856f187d321e0068017038927ee256895e901727ec2f4476590161d92642c6430d052516138862f0a0a15cc2ab8afd0aa2078433085950b421894585852d05a202a401883368f130db4315845b097e1e2430186091289320e20684691789320647185c30b92275263fc04d08ce03da120c23d0482068a63ec417013a125263dc0190022035263cc2eb127131161338c4498ef126c25e84de98eb0fb426e4b9389f62e4a628c4a118a12ad62178431067602b455a851a8d4b1a94393834a935710c421780ad067626aa118c23109c6137c04281430d5d31ce37c86ae98e308cc117853c98df05f4637489b964e226a637c17700f531b61f686bc98d7103423684308c9b19342d8866a98d312942318a7a98cf01cc02d4c658bc225a2631c94111b121f612f85b910f91b8639c86e098c31a7423b864698bf05540724c5d8d3a225a62dcc1b05013166206846d0c62315e600843098ab1efc3bd851681df02b40774c5392a62bc2628c64f0cd9313e336866b078212643a049598c9619a44ac89ce982f176c60b44bb898212ec4b44c4d816a059c5734c4b850e09fc624c0b90fc5311e36286af0d4e1f8c622c0af050127ce2d989f29887129453dc0bd14f631063dc87b30e221d3c52f4a7b817a275c3368acb0c0a29ea61fc3410d2930f63be8bbb8f6627ba4eec51d13ba2eea61dc71d187324545064c3793de30d63dc8c338e2228325efc409098a18ac2ed8bde98630bec17e8968985f0cec21a4c2b8b5a30aa616c24f10fa25a4615c64d0cd530a62ef85d912d1309e1aa8c25850e02b421b4a61880602f4530495f92be19b2611c9530eb53086388827e983f0fb42b289ce926b05a449a4ae781ee2b9c36e4c1d881a306e0568430983316bc4f747c18f821daa60bcaf112a2150253fc5b314ae29fc4f74c158aca0db41c54c138cd21ebc26e4a558abe18a42ed8a549587157c5614a578c56176c52b4c1189ae1a82607c319181b096458e4c0b8c961b92604c0d10861301e2568a0a980b09cc31b81e10539300e1f684e098031134223815517ff026c0724a9592a62a524bcc97911b117ce2f98ac50ca61a3a4b0c96109c125764ae84de97fb14141d685c300b32c2c02c852c97f700bc1d5836497f31da44a985f10d252fd62e58bf497e3194c5f84bf7880610fa5fac1b116152d162d58b4497e710342174bf18caa25a245dc73d015a26521c2c4bf15be22ec19f838497df19543464ac587e62b12592c0bd16492fb605a898a94df1c44143405980620162527ca6f01e121063178479149d1f6e3ed88408f832474210478d816a0a1a384c2870e12262a3c4c53b0f1a1e243a287c1087e18145dc4beb8efa1e6c4e74be988ce0fb44bec0b702d2129c4be4ac78c622b1a5f2c7450e1d2c9e5938be48d2b02f434a4be78f421c1a5f2cbe510420aa443b4be584b6224a5f1c15b13d12f862bf852c97bf0db44a24bdd8d2e225a5edc16901e11dbe34b867e8d971b2c3b743b5835606ec1da4bd98a0a155a5ebc6230861276e32d86248c1f183c3d9416382c60c6249dc0b70962276c49d4bd58c6211b449f4bd38e5a0dba108c23b04212f4605c827d004226ca557c277155d2f3e13c8107059508460cc8210979b0aa444849e3922a24744f14bcb8bb614ea34ac6950c1618244d9c9b305052f261518890978f0dbc39787408d9b14f429d81cd0d992a2650e877101e22a2426f46cd8d9a0dba5e2c42f08622f0e0178364978309cc13a83328d57037406d86aa97470d54299861f08652c661f68465009a16cc5d183410c06145c58c838c977f192c2ed86290d1a1e5e3cb85f8977b1b7c3b64bbb923e1ed43354bb98c5612fc3464bb78cd625642fc4bb58b662ece3358bb1926209fa590c62b0eae254c21f8b210d192ebe230842716720cf44b44bad96be24c44cf4bab8c5e155c2a881e58486079244bc631112d1bae15e82bf0b2203f4375874697531a7451b496d92da1372074c459094a19a43d687b30f6e1d5c3a7877101d12606070841513411d3622c898084df1194196832f0656217c3a68a2a84db09bc136801c974f116454b4ba586ea15442ab80e304860edc2f44ba388c616cc2b6804d06822e8a074c4a5080618ac25f8a61088203a426f4b4787da15c433487b30f6a1edc39b87390ee228542fc84dd049a09742ed8b46974712941f68669071a1cdc3d94ba190c615e44384b9f88c62982496c4a512592e7620b826f0c492e6e467837511e12e662038422972f) (q (ReplayFast.packedGroup 6 0x1c4413f866f111516be12d881c80bb06ac2e68a2480b709dc68e8d231a5e016c16e8aaf040e0b1c051861b0246005400789c310c2040c69a8d2500d219243f08a87044a087c08f805d1a360f240c8809100f6091c2ea8d031a16096c4158825103a20c441a87cb189216ba692c8a91a4a301443c4d358fc2047c699c643064d34c632589ae9a5f103423681229a5734342b588349a37171468d405b848218f413b820705ba016c0e98225043e149c0c881970b12347c30d86450245347e31281490ab610341bb4241840e005400789c305ba09dc034806500360c2428787a90cc2053c3cf83150482091410e85a683a7081c00a800f13860b7413b81a5150e22d4034801b0a1e1ea41208d2a80b7081c00a800f13860b7468f81a5150e22d4034805b0036074c3d48d2b829e01ea68fcd230c7a081c00a82dd1a3e1334182830f00f622d40c881ab032e1a84323846d06ee155c68a8d2b1a5b23e44798ca311e934ae12d8d249a5318b4693c4bf1845349645588a1198e22ba68fc00f00ba09dc68e8207002a0b74159831b061201941128d1f0121348e00a800f13860b7432f86811a43173c2e3801a9a3f0f241fd463d8c2a18f40914d1d835231e268dc5cd0035345641988291062331c41b4123840e005400789c305ba09dc49b89f90036143c3d486610c4a243c09182250b8e2a1c09182250b5210bc19d862f0c66345268cc95315ff2bfc4444d119a26344268acd131a29345e41a883b194620da68ac891111630f428e4123824610c2689cd130ada159c4814d13906a157c41b4d11906620c441a88370a3a25544fb4d0f840e0b7410f4937840e005400789c305ba09dc6878d1103561424120842f06b6006c2e287a9044e053c49b4d11885e081c16e800f06ca0f341e782249a1f081c00a800f13860b744308069085e0f341124d0d8ada15c44684d0b84b620ea3d5c90111f6338443641df832206640ef88b50f5534261ab80cf0865341e15482a71a0622aa682c74f1775340e12d88329a0304a4096808700d533fe48a892913ae0a0212cc319050e09fc12c8b1d017f02fc3f14709816a1c2267ec2f10b96197434049c385ba042c33187e7138533ee23c890e95b302f421040b181622b6267cc25d049a2b7a2f6c655097a1a342f684dc99ef1a9c37b81d099eb02b46354bb1976227ba537ca6f0f8d33ce085812a99e328041434cef8d2208e4346420d860e083416446bb81f21aea676c2631762267a675c91d14bd1ea633087a899d3198c08582ca955b166c5564cd190b6073e156888e810b0be443b865f112219843318b130c3602142528885069e073c217408585f221dc32f8891010a12fc67481730c92257a0e7c479111d021617c88770cbe0c5c26b8887010a222c350884d111d0216443888f08e60be443b865f112219843318b1319a233a40b983bb11021f5c43d82fd05f61924308861b0cda257c3d687b7097212f4344868b0f0a1dc422384e306d60dd444684f90a76158c04281ce99a312946684ce985f221dc3308663162611742338463110e21fc668ca2111091b6616686d901bd308e46c8c230e3532ee3dc8c198e22312a2dec64b183227bc33685bd093225a2624c91512520a1c13f8c4919753306300827e950b09dc28681a51509315e2068c56992b022c0fb4c8d894e0304201845514f92f1e08588068be7187c29643d587aa17ca02cc62f00b12ac62028ab0963315ac58c49f1865a2f1a197c32f13e130b62068c8c957b2d7455e4b6784be30b2361cb670d852ebe64a8bae8df318d437c4ba58c722e92582c637160908c65b6823095631814558434586560d12614c3db18512b161ea8ac489770f6425d46ab806a1aaa263c3d9098d2b7e1ec8ade978f0f645e34bdf8c3e33424bec46512f927ce2b389f28d4b0cac3524b298caa2f7a4f8c03513e1038e31c80e2960f18e458347ab85aa1eaa430c27710c1295e2af8a5694c3118c5304abb8b8a2aea521c56114851fc62828b2880eb10543f8407180e201d2649c63319252bae31c8cc0909b18c4575473f909a1cfa4eac8e313a90d8e020836286f701041bd437980820de255dc1ab1575209e0328826970f101420380090e621d1c1b78b8699cf184c2bf899699cb082c1674c6798ce07da671c5c70cf932c64988670949f117c527415390c6331c43540e5888e112430f86230c361054072894b157e2bf40a98cb099c316cc4ee4cdf885e13bc1e383dc99bb23b420688f699b7032440b4cd984ea007266bc1db0c6e1cda66ac5930ef1304e067801c8f2f1e5c3494bc7897e12f45e34bd9819e03243c547378aee2f621c2c56b07da119c32585b30cd2304c3d987b50f6e130c39b87390ee217e427185d90bbe05c41c24af386fa11b42068bfb15e610ba5fdc63308da103463580e317f610ba499c4f70c1224cc2994beb95b6213a111c5b717d6332a109c21304450166282855115fa0eb42ca805886ef01041bb4cd38ee2300a668c42f086200bc04d8338999f1dc40ad84bf180533361748682999716dc64b4cc98b66222c2d485bb161606c441f4cc78aca176c3c44cc58a1a075c2a94cc3882210d2660c41501c2114265fc3ef09c132f616e8107025932ee60c8c4e868b0cfc1a2891a9973192c3464925924a14ea65bc4190c4932d61b08cb48f5f05a425684e30f5e) (ReplayFast.packedGroup 6 0x5400789c3044e179c20f8122899b09fc14380c30fc5048e3338d1704b6048a20fc305040e0b741208015043e06a40c8805b001e005c1238c6f0f550f7e1ef82dd04822a1c40f43df85ba081c12083df0352087a1efc8e905ba0054120800f1386081c113805b10b607ac689888b0b660f7a074c2dd040e090411282dd0482081c00a800f13862a1c43082f511d2089c20f84cd106a208c07484fb106d1336266866f8352090468744cd883e0b7400a800f1386218417a88e9040e090411384cd10ba0c1c091c123115d133600a800f138616a416e8241040e218417a88e9044e03a418284cc89f7326c3258c530ef1133644584cd192e2232266c7791a4a223220fc015001e270c16e8241040e2a1c11388e904b6107c183881d0352343a20fc6671a2d0c1e0e982dd002a003c4e182070482089c44582dd040e005400789c30482089c02d88e903a60c1c38185a90ada0f7e33789dd070a0a1c20f8884870b1c3448c891f0f662842183c79703a6207a0efc375196d074e13b82070a1a07840d181a905ba03a43cb88e900b6005400789c30482089c0e9815b060e0ae410382dd044a16a43cb838513da1e5c16e820704ee14340f081a3035208942d481df070a18dc1ef8b2511a10e1641a882f105230f4520430785ba081c13b850d03c2068c0d487970482089431b84cd01d229fc15c41df840e0b7411282770a1a07840d181a90c6e1e5c43783df1039074e16e800f040e09dc28681e1034606a4120882681d3081c12082dd001e016c10f81a901d21f8208fc62f15c903a616e8015001e270c10387970482087c0d4822700b608941b485a903be09dc28688e9057606340ad818118de05f4657803b04560c1c1238aaf10c20b1c2ea86110c920eec08f80a3053a03a208fc43903a623ec4368833023e23fa0e9c2250b52074c4178a811039074e11285a9042a0e1443788691632218c0e98872870b2a044758a8111ae1fa445b856d070a126437080b9015e002435487470e0a2cf427d81ff19a91b8646583ed18fe1b842fc438591ae1fa445b8539070a232e47681d311952a0605e84a508c6310433440e991122214074888687bf081c16e84cd054e29fc540825b07be229a540c25b10b929fe00b85790aa6155c2ca83750bd209140738c04944b18ac43549c78f66182c3be851892ab2a5438348e9802a003c4e187031a4224341f18015001e270c3818d2105ba09045438b2d1075209e02d87e1802e1eae06b812e8e070b741038241044918f63c2895314aa2a741b5870287bf30fc45043918cbe1a020e9c4731501047e4748b9b0aae30fc2bc88ce80b7074c3cb811f0c7a016c12d83911161047e02d82dd155e005400789c3040e186c163886103a61e5c13b8d1d0fc2047c1ef82b88483005400789c305ba01a412088608f2f075c542463d80b620e20e9c05b002a003c4e182dd03a62184034863d150e20e21efc05b04ee34741ef82b48c7b0b740e98aaf0c32005400789c310c2017430d8d2300b609dc68e890510e6242448685630c7a10d419d8ce08c7b016c16e82771a3a07ac10382c7023e0c6c15c83df840e0b741638015001e270c4308069155e184430d805b04ee0c9c112821f138e0f340c8842f053a11a4051431b83d60ad20e9c2411a46074c16e8015001e270c103822700b60c6a1c9c9050b66243218dc31b07230c14447431b85ea243468b89090247192c57887bf04b61dec64d88ac80b709dc68e8207002a003c4e182dd0c7a348c697805b08f2048c30f861b05920b3c17a8241029e089c5438a7f032208942d483df1a260e4408f84370676209c323831b0726135469684ed0f56344451289551a521e5a4aac90313ba21c2413c63d00b6005413b8d1d1a46081c16e84790246186c164861f04822a1c53f8191044a0f7c1c8831f0d4205e418782b287bf15e41ef85528723005400789c304ee348c697805b08f2048c30d820705ba0b24167814f0482089c5438391177e0bd426a84ef104e20cc4188835107620dc69889551935209e02d8479002a003c4e182771a4634bc091861b040e0b7416482cf029e09041138a87044a0e445df84d509de16a417a8827060a347c47c88f50c9631245784d1f944a192c6248d3115e223f2624c7bf0ef6223464d888a904f209c6964bbf811a3122413c2f5104e28964808907121627dc4aa8b1a904f096c3cbc8ab115a22bc5128d3087230b7402d8479024609dc103861b0592090449b80151a5e08942d48a7f032218f430f8a87001e270c11382f51a46347c1f283c9003616541c8839d0ab6157462488271a760c146968bbf04b622ac3cb88ae9a770bd469d890111f2242c3cbc4bf0bb61e5a69dc8871112192c4d787c30e72273c4464bbf906620c441d8837097e2efa624c2f506121e7c6248d3984b6207a1c8c3910aa60dea68fc3a1073215e41bd4a7f85ba016c23c812304ee081c30d82c90482087a49bc42b025d016e10382dd04ee016c23b89370c360b241208a8705ba005400789c3040e09dc02d8477126e186c1648241044e187c6978d230c7a347c53f42278356346c1134d1f840e09dc112821f0322347a53fc2f50b12344c6308c4904b620a44188835107629fc41b4d3794b60a1a69ac71b1a4b254c3258af0989322cc4568823115e192c5788a2592aa27ca337c6710f72)))) (q (q (ReplayFast.packedGroup 6 0xfc63888c5a80b318a426783f115d20fc4267805907f70a9c442405987e2133c2ff86010c4e02f41fd85050ae6225c2318059116e2bf42a885950a5a0cec4d948b78c560dd4452405987f6133c2b9889708c622dc1f8805906d6299c4c848b7817a180446a4897899e0fec2b983f10c4e225c02c837718ba133c1f882a71111225e5d4888287f702f41f884cf0c56189c1fd8897116e232c46b88f31116062c47d48d78bfa18042b685b312460a0a465c90111f2062c448489787e2133c44b8c3f1321225e1f88ad1099d0fee05e86010506135c05e83f1099e18ac2ff870f0e1a1d4c48f8b9f161e0fec68688970d32232c61f8ad0919717f446888090a320ba457048979196241a1fdc8b707c50fc6267825b0c5618a42ff85fd0c02189c45788791152229c05e83f1115a30fc2b6828311421c3c386857908e60dd40c58753123e2c1c4558b9f161e167428c88b3100a210c2d483fa87e3229c05e87dd114617ec30086270ae6235c455889703162674450805911660134232857106d6113c4df870f143a1cec51980f3071604cc1f8824d0e15238e2098bc691af15cc45380bd0c02118c58288a100b201341b58a1511ab265439e454b8676152a465c5ff0c0202f461f828311aa233c3878753173d22de34c8ac9114b0a9c44344cf899e2cc237ac297064d133e12d88b111da133c48682e7151e1bd44828b650cbe0c9459746f591da1bd447f84630bfe180405e82830e1e1d4c587881716d21c3448f8a1d099e243431588f70c52242412d88b111c217f461f856d11a6146459e85a9114a03c406c86810c36197432f89cb07c205dc59748a588c62ce456e8161049a211237ac4cf121a096c458869b144516762fe85b709cf15b428c44cf8c022b2c48c87b30cce27bc1c984e70c022b2c48c87b313de16a4447862b11ee18a44848513099e234c42489810aea078400e85bb06b221640dd8536899f18a448485050c022b2c48c87b3141612744f783c10b5217ec22785ff017a1c3c3a98b9f0e762874315825b009a119451980f3145604cc19d84ce89cf096c2ff80bd0c022b2c3878753173e23fc2fd844f12321ecc505849d13de0f042d4873b143a18ac47b86291212114c2378a2b11a60cec1a0804d1466241407981330a0a133e29688c511c2157461587470e4a1bd4396817506e6020c1c544238c02316a1cfc5ff0c0202f456584650e1e24643a987b3084627bc19d8ac0852724642d48bba831715e444b84711302062c2bc82928317083c2388375140615e42aa818b0aae167401e850d067200441a9c35307ea0e5a149c20f06ea2c1c4c0803f03c20a4c0f1829b16de1e5426784e700f6014c1cf48839a0e2222430c57300b1152e51585458eaa1c445654367985a320c01783cd1346294c06a81250d050c4e20a80e1089a260400987ed04ea003434b84cf112e25bc2a5854506ce0d9414e8625185a0f1c32f80c90626052a42acc2d005e26041ba834f003a280c4ea82730a1a276a429c90911ee223c66e88ed11a626841ba87ab007a24fc071848d0c4a10bc218802f1781212648488f711a6284c482482d88f226ea413c90911ee223c66e88ed11a611ac3f0c7ab17490ef626f83bd09c11eae286861f08d626843d4c03d17bd1c161a08a2a8e07290c4c385f88dc30024398467187da1594252895887930db421f420f91060f24107882c8cdf16e433843c98792238a27dc5b9096619c205fc0bf050d10a663981d0883f181454e43fb85e21a021efc1ad037a104419b43c99106096c15388a4876306e453943af835e00a411443a78e2227d21b4c639127d090612a8968841f0aa4471419d92422c6a035c06b02930aa4158887880d72f340a4806b05c2197c31d867e811f0da41cb8983011a32ba035c65f05c201ac340408b8a120902035c65f05c21dbc03583af07620e9c1548b1280e3069c0d285d080d709dc32f82e1062e06741ef820f05921ea4081850f0c4a0edc07482af001e005c2d485c3011610641b4806b05520c540398caf1116107c2c2847300e101ae18b800f00d5022e18b819d07be170c10782e10f52040c13b865f0592143c31283b701d2003c33f808b00d701ac03982a90629022e206837b011632bc1fd8057011e161423c89370739022e206837b01d20c5c007808b06ca24dc2148585073e015c0c4419d81d20b8432f82af04ee0eac33f86970d0216a42e483d1079a0f240458625033a065c0d082cf020613ec321842e89f70c5c27d841f10a913ee00780170b0a035c0978c950311107e18b8ca50abe095c653884914861df43cd885307da273a045c317055e0aa4320864300e210341bd8397111a095c6548853198e2122038c277001e005c06b8419025e04b4038818913ca252c045844907420de21efc0e905c2197c1578277001e005c00d810b059e34040d0894301ad09060d389568293143431781d70af6154c15488910c5e143413b865f0c4a0b8432f827702920902183c47b08e20dda120c61b0d01074e2bc8abe81d303a418381d30cde216a091c13f01e103a616e8015040e090407483df02460bd45578649075a179c20f8a8711d2199c02d800f1386089c10f81910352345c12384fb025e05e4103821f035208942d4825b114e217454088aa89f7003c00b80d682470b74120820707be2a1c07483ad11d2) (q (ReplayFast.packedGroup 6 0x1512047c2e106ea03944f2854b011e01541ce802f005604b22a5c50511322bf20c5c0590c52062c3f045458e0a0d044c6418b8c4e18ac02c87ab0a96062c18982a9105e151402c8313055220bc05e86270c561eac2a5818b1052232c41d88a5106a0e7e282839e8a8b20a423285ff0c021a5c4b788350a8a1c123cac2a710451a1623185ff15b21d3c3b687550d7202f402c860102e6093c51f8bd101ee138c5cb825f18d9152e02c82a910660c4c4178463017a17fc300854b0f5e22944d887048a9701641548833062620bc23180bd0c4e18ac3d58647054e208c3508173163e2084138865f0d0a1bc428286250826152a378c82907da197c23185ff0bfa20d46958705068225f43a887fd123e0b8453685168a9720bc2ff860117fa2ae42e4854b0be51a1613883750d0a187c28589a1088e0a6c14c89e50aaa0b4411f85e88d0b0dd413881d315fa155c2d0829b052e0b444f28794862718a431580590f561034300862718d610bc05688530626223440f857b0c8e1a1434b8891199222da342c059103e18a444682b110f231ac01780ad081a189c44486a102e62c7c44d865f0de21894282868511151bc604f82770f250c4e31480590fc22154313862900b218ac3d58c6b10a60df4056827b0de2144c18988cb8c0223542bd88ca86270a9c206831291ab1804313864705521a5c465c83b0b6622de50082808de32154153862b00b21eac635840d085e00bc05686010c4e229432382a90d2e20d4411883b06b6141445b8281008224645e0871f0f6618944f785a90b762c2c40d81ab066a038406486f10ffa132c51c8ab90cc2208242ac62900b21f84314862b00b21eac635862710a62154342c56b0d0922ee16f839090ab016442a88a58af615cc41a48558c5601643d58c6b081a10bc01780ad0c4e191c15482a70d4220d441188330a0a05cc45b8b1f008220845e0894e90a71034429888d10fe0dd460048538fc21ebc154838710511f8615488368f5f15ec2bc88288f5720c42cec2a9110d0d9e2468624852b1c3c05a88f280b30a541b389050bf618045da86270c5218ac02c83670dea23dc3d5846911fe0fb422981eb052a0df42c6804d121a24142b6841b19ba242412d88b10bfa18043d7851b0b3a146419d88590b5210d41738681015a186432d828315fa1c3c1b5873b14cd1ebe1be86010f061e04388873b05060e34056833b14ed1eae315805906ce0a54482856d08363374267c5fd0c0210bc26784308deb243420d8cdd111e23dc48488d308d6214c42a842e8d0b11b420685fd0c0231ac21784cf815a0cec4c743878f560dd445b43678d0a016414a8367099e0e1c44544cf80b20a541b3862b04b60a9c26746858c56096c02c829506ce2294267c8a9115a0e1e67a88d686cf096c02c8295099e189c13d862b0c52108c0f5838706fa0d9c69585fd0d0a103423682a71356222a1b3c879115222cc455840d08da0c4e34b842f06260d9a267c6270c56096c02c862908460e1c026829508ce0fb426781eb06fa34ac30086850d0f11b46358bf3015a0cec56b46858c562292267c6270c5607ac12d80590c52108c1c383ed08ce135c1be82951a5621e4454860115e622ec635438793720e1c42084d70d2e232a211c88d054e22ba1c3c9b90af221041c3869907c50e1e43c88a91142103423687e0852b0a5402c862b0836337446a88f7099e23fc234842312321ecc38686b50e1e1cec5f9835b06c20cec41388d3009a18a44848505111e17ec31385710cd616ec42c86850a521a1c1b585f7070d1a1e234895b140600f407089d5178200740f08aaa8d0b15c4282862703de17dc0e48a45070d133e14a80590c5623dc20d8cdd104e234c02688d50c52242428287f7118a238430084670dea15741f6825310b21a142d487af086a14d405681ab0376133c66d801c8d0b0fb4233804d0c5617ec5a38bb713de12a424c86850d0e17642ef87ad0f6e09744b489530ee2058459f482788d6243a37ac8d509ae199c314829512121414447825b1162016420d862b0bf61a7c413804d08ce15c41f6825310b223ac2d48bb713de1bd434287b702b6334a475c6010a5a1ebe19d838d14b609fa37ac5fb0c4e1ebc5db88170baa0b9437a855291ab0a5448682950c5623dc314890904b622c402c88eb11fe11a434d8bf306b62354292867b1247196c32e89d491d718a414a89090a0a18ac02c841b19ba096c45888eb0aea234c598860105ce172c5b288990cba27541ad805d086a2734056802d003a0a0c064870f102e23ce50e898a91d718a414a890904b622c402c88d596620b9c2e58b651132269c32e835b13a9133e300816904f90a5602c825b0c5618a431384cf115e21e445485050ae611b445b8375099e096c450804d0c5222bc02c862b115215cc206850510f2189c2b888d511d61bc414d82950aa618942cf85e900e6103437880d908da18046358cdf015a056c53a48eb88da14142b988b7008210342658c6b085e02b4017835b17821e8c31286610b3e224c2a9892f11d3072438686b503dd235612d84cf1142189c02c8629115e21e431588a90a0a15cc23688b706d622ac2338a670e7a1c4466048b792b60a6c2ab44cf854e133a44bc03f0aad133e31386290c560164300888d110e15cc206846d18c2222462c836b06ea21fc2338a670e7a) (ReplayFast.packedGroup 6 0x1c8c3f988c111be05ae05f824b02d6303a59fc4ad19fd2cee1de891112d12cc64978892965b227c3404b19954e301a12cc16d180e1ee43918258960f13e42b1851a84b31c4412c419984e206620c2c18506312bce25e8b748f4b0cdc3d2495f8962257a33ec65f0cf92bbe44d8ad5128325045864ae9963e226a572c91519d5079e38d871d12a624544ef827e833306640f34445806a00e42224ae185c22a4632f8a9095b31c14340423b8b962dfa0ccc29d03320b220f3c29d059208ec0f349fb897e05b44fd4a97894e030454b4ad78a0a22b20b5c15d02d61aba566c2df16c9058e17e8162958312fc5fb4a9587ae2bba05fc0bf04fd2a46351867e950f1dfc28e4a858c9627ea3e0c4030f8129fe1318ad518421f1a53ac067025d257e060864b089e183455243a7874e1ee2496c63703c60c3c14e468993ea226a2fdc1730bf6118c252892d0d12257a1cfc275082a03841cf80aa943f143450f4a7380b216ba536c0cb01a62dba512c0591449299e08380aa8f8303043e0497b85ce25ea214c03708510c4e1dc8312948b0d84521c1bb0a6926960d889a4948317342e289d49457004400c801b0eb919f616f867c944714d42e685c513fe275250fc1e10aad2846314888c940318ac44349ed8af616141bc49dd8e2627824edc2f911352736314862b11e91e7e206879e938b16a45d849c38192304a4dfc5c713a926ce2e789d4932b170c29a498f979e1e4a3bbc5a90b7614bc0d88858828f17243bb4087825204b40a380870311263617082ca930f103450f498384ea32224bec46912ae2fca3bbc0110032006c3bb4961802206fa4abc36106b624de1dc88f38032006c19948eb8a12189246bc357066523561c2827e919709cc66c48c386b610d242ac357019e10da020c03d00821132429c5c71571211e3b58c02904f05cc4b08318904310dc3f0c5250cf51ebe62f84468be70d542f98cfa8f3f0bc434085fd085e173c1b247958b4a068a107c40d104d03a610780e88e0b083c69046f5841e346a113c20f044d016e107805a8d0b083c63d4601841e31ba008c20f0021006610780188b23083c423401b841e006a267c20f15211216107879e8613083c184407b841e01ea0bcc20f02f10e7e4f2844a86bf17341af435d819e0d7421b435f83760d7c29b4313841e2a7c423801116dd08b605e8a3e804f06bc0fb8027011f008c21b4059811e189c02c88390c52242431588f7111e133c1a988d3062624342ff8601045a1194565870f0ea61c144828577073d08b60478313121a016441c888f054a22c431588f7099e1fdc46288e10bf618044768cdd08d2306c140870712321a14389871f0f66226c58682f7141627bc17c816f07820af415f8591090a08b44b44685911e09c448686291212189c48c87b313de10bc2be8392899f023c189890d11fe223c31588f70c52242402c88390c02189c15288b118d205cc47684cf0d0a226c5668b0c8d0b023c189890d00b220e444782a5116218ac6348cdd11da18a448488f70fee231447086010c4e09c43ca80ad086210d423588d30afa241413f81730e1e24643b8871f0f66236417d82fd0d1232fc2de457d8a0a0d6c31286610cc62752267c8ff08a6119c469857d070d0c4e267808f0c4e016441c8629121218ac47b888f06260d4c46984650bfe17ec30082a511621a1444d8b5f05f21c1c38787130ea60afc515870501f20cec4828577134e320426584130cba1252342c08f00b220e444784cf0c4e18a4484862b11ee0c4c1a988d308ca17fc30082710cbe2b2c387875314561c1419d89050aee14144d38625082632021a9c1db0afa11bc4c083751406155c285850d13aa0d4c00e4313899e023c47f8463017a223c02c88390626226c1388794899f023c02c8839111e0a9445888ed0c56337447b868508d217f460e8c2d0c4e18a433386f51212076c2fd8601099e226c17c892f163e1c1c0b38713102e0af412b80c903f2216400e82730a1a2712267c4690c4e09c432f86250a0a24142b584ce8d0b023c47f888f00b220e415288b102e61a1444d87ab95ea2c32342c08f0d0a23b23cac08f00b220e444782a5116205cc314890903b61804313897905020bd4387829d143a2cea342c08f00b220e444782a511fe189c314862b0cce1bd43518685016a205c378c2e112c51a1604780591072223c15288b102e6119c300897905021a24669870e8bfb10bc017843086270a9446188b081cb10bc21889a31785023e189808f0bfa2242047c313011e18ac443846d110a02f4238888908a617fc2fd80e48bfb0c4c047862b110e11b44428059103e0ac443c8471111205cc591889b0cbe190c2a5c257107e151616f867e8627023c02c862b062611c4154883086270aa4189808f08a6016431585ff0bf620c4419883b08da20bc05e80e486270aa402c883300b2023c315883108e611b4417879500b220ac0b986851646095c253882110361bc43fe818b8cbe0b845b2408f80b218ac31486010626062c4468887103e22142bd808f17ba224456589190f6633244f7408f8626062c44280bd0bfe17ec4448463011e2244072c4a51549023e189818b110a22242318629111a016440f857b0c56221c44085ff0bfa189c158887902e61a1459184a71136200c32f82e10d0216a4047887f04ae20fc5fa888b0ad6))) (q (q (ReplayFast.packedGroup 6 0x115c1e44a89893a19b20b7c16f0d8927260d689c8810f041c0438cbd015601a430d841717bd1f6e3b88b6c818f031c40b46d9854220e201ac0350db104fe18b841b027e1f6a52fc6c311eb216c15485ae8fbf1054070844a8fb70014439818f0f9f096c41c4751853a18dc31c88f48e5708fc0c9433d8546207a09fc6c3027d013e195802104b630a419e804e8daf0a8c69c46c3854617b61578d38894719fc32f87da873f2a3c42c42cd84ae21620c7c2a1111d04fe002818f103a04fc11bc2a910b5063e0f580050b5d04fe0028872800f18e41cf4005800e22ac4538463000a310c459413b846e14f204cc5cf0f45001600388b109c6001c45388ab141a1c3448f870f0ee21d4c50e818f094e201424b84a3059a199c23180bd0fba22744518add0132224c597826305fe0c040ad86b10d8a1abc592827d01e21cac36b8045000a15b45aa4099817a22ac2318a1d15ba1d4c3ee889d11460b841c885ed0b5222b42b684e70d2a2cf45c5860b0c120d2412688450e821aa409d813f013117b644c82f50cbe0e442e487a302160b2c1388878831f001c16688a71162138c05e88ab141a1c3c3a98ba71152118c2108609080202c421387070e262b943df876b0dba1e1c45882f50fba228c13d8add0bda1f3c45688050ea2224c5ab830110f21ac436286af0e621cac4bf86d71562037c079804d008a22841a686c306de2c145b5818f173222ba3a8c2e10fbd17b605e846315ca1b7456e87bf0ed61f7444e88a30ada30fc34a88a106920d1c1268a5f0eaa1d44388891f05062cf430587e309ce17b43a04a5f9162118c05e87dd113a228c59c8a5f08422e9c387870d080222a448f863108e62d5454481610d8926562e486808fbf197c5e781eb084e0cec3ef86810b921e8c08582cb04e20aca3efc7df132a0ed45bd42cd800e0b3445347cf8c6228740b4898b15a62a22166c8b109c622ac05e88b1141a1c3c3b8870712a61d4c16684a7100a128c2318b390e1a247c50e87dd113a2b743e786030cae224c17083910b52139c45685cb16f5138e3f48822859b118c59c87dd113a228c2108ba70c0a22a4348868f0c62130c2ef85d9059a2b1445084e302e22eba51fc8b10fd30aa443c47cf8d1e1fa434842cd88422e9c200860511521a44578847309722a64457403d807a0662120c64d0481058e6258c0c800f001c166400588c61b0c00280df097e1d341de834c800f058c00380cc8f83245467f8281093a2de2003c163000e31a4390c89104b60aa441d42cd82c6096c25b882e800f0b340038163096f0aa444242cd800e08b612d882e834b1c843b8871b12a60ef416684de800f001c0b180cd819a22220c5c5c704160882066c2a91a05001e0b180bd08c605cc5918b2718de0bf400382df05c230e436e876b045a28fc07b8b6d01022c7436b80cd10061ffc1288c6c800f31bc17e816302e6118c05e800718721b743b5825f045a28fc5b6825b163a1b5c0668c6d100503363e084a7096d001e63782fb05fa0bd40b1817316462c9c32f8463017a2f3c61c87590dba1dac3cc825f04ae08b451f80f715e62db412d8b1d01b21b5c00380cd01d20c4c3c9881f003e062c03381a50d7a222c11483ed180615ac2d4868b0bf1001e19680071582037a066c463107e18cc138829d05920aa4108881b0b1e01243e78ac501990c4e32f823101d218cc1388aa3131a042c1894c6f82e630ec18c4c6d85521ff25e1c83f0552206a3f4c4c318511d86572876a8cab141c29742318b9e1a020b1c8ed02c623fc634890c82c723fc4768163094e08c22f1c71b12a6277a118c8ff02e62c8c44d8ae1102d058e47f88ed08c602f40b987f715ca1c7436e876b02c6236451f84df046212fc36b84b781be101e1338406859b195425b87610d5a194c348868f0986178c16646558caa12f4348422d806a08b43f44b818afe14dc297835917010f7e30d86630cc22f0a1edc355140a0f7c21940b3816626c41ed4c538af614346294c61951a1cb41b8415d82ba316a4cac50713292026404880e98bf223462ec887198e21fa62dc0bf0d5d2e663458542880f02cc20343db81662e621ecc3db07b21a4a3e0c4bf08aa1f02629c1d70aad06960d781a50f25312613c8624988312fc22d8c7480b7016c16e86230c36103c208833705920d741058010987b0b7c32f8623081e1044088820b0d02173c3b24111859204441674c1d879a1742609cd190e35303e286892a97fb13e42b189aa925709dc4a7416d82da12b44954bf78ae6141431781e515fa170c5854bf586b214da5cdc5db1735053e34986910caa30a2088c14f0221249e13c892697bf09e40838ce500312f460838128880f101c53e4bc7867613dc29649fb8c9627ea495c92b14152f0e4ab8434805700ac1b248b98c5e15cc45c46e18dc20dc25dfc64b172230a2533c27914cd2eee2b488d283cb155c2a8819103c922e62828bab0aae003c0c888b89763172c33e4ba98692146a5d2c2f910ed2e7e0de81ad0039299e20a8a6697371e144a9853d0c062a7220fc41f08812dd61aa8583073923762a288589043227c4104813881e2f1212cc90711ba1fbc45e82591025079e0f38318901320546638808968f04fc22047f3892210620b5c7230e2205aa125c90b04961fca46fc2f50ab623062ea86928fe71ee4603424b8e22) (ReplayFast.packedGroup 6 0x26f24edc46d01d218cc206804113791ace54184990d651b2e27086cb071526f6218842f0bfa032419949b3855220a24d1c1670ff925163188c56916b119c22f88f082df0a8c43540ef8c9605bc505833b0f7210cc35c80ee912f1204204843e90a7016462587e317cd204e2fd88888eff0084434876785462212375c5cf0b8e204c4ea46e98cbe2b32360c5db0aca14ea2bec57d06f11afe01883328cdb1a2c29d4637911a18bc2b9850515fa15440f2862d8b2a2c2a2bbc697146e185467d449f8c36198433183af92ae10ba1c9c66300350d4e34b8985141e227c4d188530cf50d0e2068c2d0c622f744f68c00852717cc1498c26868316a42f943158c9615b45da85b30c1629944f74291912e251211ec2ed03520a420edc36d0aca29d20d7c6330aed062e1e086ea82df158c27c851b0efe19b209fc039006e14fa010cb1300b20c1c09f802111361fdc4708b5f1646195c12b82630e0e059c0af871312a6278415f8b570d1e1a44244816f0bb21ba209fc02113b5018e31b81db053900862f6802100b221cc42d82a9004201642f685ae804300842f6839308360c5c09f8307102e0d0416682e10cbe03a403181af031600720d7c7f904f2041c5e782cf047a082c0bc831502560c4c0ab806918fa27520c5c2e10ff206bc033818b043e08a410285cf02f218b44ea406385c21fe432f848500c605fc032812b025e041c16180d7005a22d2031c2e104e233a432f8bcf00c504e6170827119d2197c5e7825710b2018e07486e7153e00744d983ae809f04e404b8034804329cc2f6804f1876059c18c8a730bda008402c804f846e21ca010c24f060e1fdc470825f163a17b443988c50726197c447827105ea095c42c82df059603e4298878f0e5e04fc539804f18721b74010404f85be197c232845911a60dbc47b8353121229545b289048043097c58e80b702ce14c43e3875505fa1ac43b386c50d821afc12b813f09ae0d0c07b80f100422d8401a868d080e02cc24f804e804302dc201874d16d22a54010806313792de616f8b6c94e717b43e78a73060d2db612d8b8896d7168c0d085108fe702a43f94b3b8022006c5b7439387260164589c5ed11ea21ca2f6cac50bda223a562c2a304b61b62533c0e114cd17fe20185fe8483092412043878c6e0e1a54bc455152d286e22a8a1a847706ac11d45ff8bfe2e1a560cb6d16752a5619580be8dcf0b74373438788d60e1a53ac629182d287e3148b9a86630cc45c943538c6e0d4a111c55f04450c4e16e8bd084cf0b8418940b384ce02ca50dc62b1581274e17882308c5b0b84679418b85be062a1e4c62d0791269601c8a94931b09c44e9445785ba115a4a6c65f131917ce2bf85f280bb142402e47df8c721f7a496c62f18a52126138892c8eef18dc50f46e386fa34aa015c3cf005515de31b89088ac3096c41285318e2202fa1a1c60506850e4e18381ff83fe24321a1cb6917e107fe183888f060e1fdc47085770ac223140ff8909017a095c42c864b0682076c31b8c3513de16a42d983930a62253419d85d50d1e1efc48e8343109115de2b08341060e04fc26b88c50fee23843718909186a27bc1c985770a0a1dda424c74d109121861328b6a8f772bc427c8c548dcf03a43fc82c9179e081400e817914e917c63d689530be21a3a2b0c341060e063c439437f80ce00721a0c7cf060f0dfc4308341027e106c3738697055215841be830711191b9e4308bcd0f760dfc43086e7111a332461b437f827e21841a0858106fe1a5c37982a90e07095c41f46f38b96286c4d2437f90c20aa43dd813f09ae224444087d710f61bca1a0c3410dce222a1a0c7bb162621841a0837f0552158609f869710fe11ec5bc437f827e21841548ac517ba15ec446434196261eec1a0813f10c21b9c34b887f0b0a11ec32386110a962c9c5af870712a62d321a0c13f16261eec373834113c61efc36e87870d2e2d3459386f1017a11942b088030bb6095c52a8167107e03dc33e837f0b521c0a5c1c2af046d2de645f888c958b0d0405e8887158a1d3251dc0bd158a28ea3ddc6e710c20abc42d46f38dc607fe32581ff15e21eec5af46e78552218207ec0fd0dce1bca589cb1310c22de4154888a83ff02f432585db15e21f1c3df8723125233fc0ff831896f321845e6886105522de20b7c15f02dd2de62d989ef0f721c44506885a96d7097c623415d8e461c4418c825f049e0572589c2af10c3096c09f88610dae207434b866708362c145938be316452c162a28b8892a32bc44a88a568a8b197c2a24af38cce27a23b2c65b0cba1d92569c5cf16252b2e4b18ba494e31cec1c44307860e25ba2a1ca710a852b16619875495631bf40f74aa982be2e0a430cd0b0c96096c3e5882510560cf440e80bd10c22aa4257849d186a30ac4f7874118961c1c4a985ef0d1d218605e882b104a1f2c32582fd155212bc24e8c3516cd1f06151888a860f0c1c43041ff97221274127815f03fd1b8e2ed864b05f20bec17e825f0d621d9c371887d03fe27bc25787ad14f6254c22c83fd153907fe43e825f0d8a25d412b8b670e4a1eb43dc84ff0b261c440ff826515951b8e05e849d1551115e5ef866100310d0e2328a7b095e02f44f1834308ad131e37180f088af24a461587c0836f0fa426341a9836e06a400e432d865a0cc429d43c98806)) (q (ReplayFast.packedGroup 6 0x1bfc37382c5025910261b6845f05ea059c05a840901ee09f436d86dd0c1618343ab8785125219b421f844313de157434580d90b52266c2a14409816a059c1b680470096293c132850105021c1c3c286c086ff0db422f82fb0a62102c1bf871115521ae4298845f191e10221bfc75f0f72282c44b837e88130bec35c80f504aa2c7420486aa881714c41b6845f05f6011c0258b1d08121aac58886a90e0e102c5c244098fc6192c280827f10a6246420487b306fd14c622f8c4d009614c22e0c2a109090dfe4f78a0b0c9a0f0425a431381d20b74097831306fd16c62e085b10e8d15f601088ec87270e4c1288858876319843f5403f88d210345f9857d007d0e4e1d882d901a6032c54f801d00ba0e4c557462d893a1014552416f8c722a140b784b901b21144031837886bb1acc074806906ba18b22dfc03d0da2223a124c5bf0f7209244d9872302be0c62368c03d120a121401e82a110e624344e388d28d670b741388aa319d22752316c01d019232f22b4c2fb05fa26ca263c45f147512163e7803d807a2f3424241f18b0218bc282873715fa15440f8862c890b00f4685403f893e25f201ec721172200f401f848511360be415482af1112236442d8881031512162c082a9090a11b4206863118b20de428281b5093e2e64312448585521b2c44483770b0221fc44389fb100632d4663888d0a0a25520b7c0b5098e301a01fc03d17221c8401f816f11360be424286b3081a222446c871f0dbe207c43f8c1b1921121618b848505221b441bc418b975e098c02c864b0e362d6c0c542918c661034020895b17aa038c070848d17e617f41998bc111d505be18b816f052210343188c5906f215cc28282b304d61894330866312ae10cc1478532852305bc18b86d105222224500856885231b2c50087db05fa0bec40f887f10f61f5c4438889111a01340b9829082df0c5c0b786d10f1318cc206804104e20de4635895b01c6026c3318bf30bfa1894284833282df0c5c0b786d18d4225ba365c8b5119e22d422e88cc807f00f45c8872108da00fc44d84850d67280417c88890ad3308c25f8886890b0be412d8485169d00fe01f8d3887df198c31243e78cc6255a148c4bf06da15a435986cb0f120f9c1f78c64807f11b401f829104b612164198a7510610a4623681d786ee0bd4148816f84b63452062c4ff0a7502560268c4c807f18cc236837703ae15cc28287770aa2175401f8b0105462894242403f84e211b4229841b0c9605bc5808173007e0a8c3e9886510c62074435804d097e2ee43e387c50d721dc464880f509c202b404a80d907de2c7436880c5003e22543c5416f960205bc32584bf177225ac49a41d788da27340eb82a316021216693886a83af114c23689cd0fb62c040b982a30fa6217c431881d10d621c40268569097e0db43c486b30d9617841f38acc807f0a8c400403d97221c8423b8a5f007a1604154887d0c5e14140da848511362ebc01f840d0082200c4de808b03ae33140d3859518ce17a201fc5810a0a06d4317847705520ddc401892d0e6e1e4c01f8411137912162c08505036a11dc31782a912aa0ddc2428b9984f209dc19a49558c5e24b457e87930cc22e6243ecb9108ee00f41548a5f06f2280c43e453185f60bf458e85310f7227bc3268c510b8225a243ec955111a192c57887c70f7e1c8c494831913de21fc440887b0fae221c0af887d08be2ca24aac87f110221ec3eb87d9111a221c12b883f14ca25544014a0388ee25124aac2fd04be2e6c58e403d94be09ec5c88721062e00f444d82b3175e280c2b982f900b211dc325825704b61f3440d87fd17a20ddc2068c6b137a02b43a18955125d2f46282857308ee18cc3bb8afd137a171420883b516152ebe0b380b5163d280e23b8a028317098c17c80590c961c6c38e871312a6245449482bf0eb624bc4f7899f027a1224057818a94072f4413182f9169a2ebc3e3840d07e100f652f827b17221c8418b803d05651fd6532883e807b11dc3198271007a15cc282848506ee155c14b8290890b103424f8624852314142b98633052100f61bc82710c6611dc01e82571406127c4be8baf0fea215c07482dd090a26f4032817f082204bc0678336975f192c12d8af110561f2c412882910621f1c3df845f0e4624a4594831913de057c43e4a0397a2192c12d8af10ffa1f1c0b38a78807b18cc23b8baf093e00f45b6497d881a280c3f5897c807b0bd453282dd00792f7e2b2856710512ebe1bc8baf17a3096c41b4baf85fa192c12d882b0f96209441487fd016a097c58e8b9b10622f5425c8a9d0f7e24a467f8c5109662d9a5cdc45f165221f44f785310f712e662088c48972701640024b918efe2e1e02c8307096e2da25b9c059060e12da554cc4b1551058e388816296d301645b0c30704592d765008b23860e221246dc869144a0c1a390c8db0e41299617a82f914ca226a589c0af00692c4617e82fb188d26ce2df82550f72306435748db84b6236c44582a91069236e52f89b3138e21fa3edc64b16ba236c3e281730fb52b361f78c309367096c52f89c7136519b602c80f704fa1b6c30687570f0a19b421f4a4f85f61aac58e87e3149d271e2d9856b13de271c46a4a95910e222453ac0591a4d29ce62586ae94cb016c4f04a0f96e62c44222418582ce02d40c249e181d2) (ReplayFast.packedGroup 6 0x25410980e5024a18c4236840d008207541548c5906f227b40ed8505036a07c444d865710b6016444488d90e36254c34786910baa12e466287ed066a026c63541f1981e0dfa0edc03d012a084c09281d508da0aa462c837913da0394318840d008200fc0ed889b0cae216c02c888911b21c6c4a9868f03ae175466289bc83b70a8442d81d7830a200a0eac46d05520d0a092c213012a00fc12a812507020aa40eb4125812a09542c080e506ee084c01f803d062e1a5c23b81f10de60aa432383830c2a1dbc33d8965085e172429581d511360bcc09284f507ba02340fb81c90cae21fc44381db1119075615481d484ab025401f825506790e0644d82a90cae222460988d886a7216c44388890812200a19ec6cb055221fc154859d111205cc25f8c030ed21dac5fc89530ef62bfc3498381111509561098095007e00f434b847705520d4c12a833d11350d4e317857b0c8d0cf632b887f110e222c4a8888c84ab0aa411bc6970cbe152a109c095046e03961578095807e00f418b80950c62039412d8829058a20bc236840d042620cc0b9846707da1b5c40e82b300b20954148889b06f2195c58688270ae6141438d84b912a6112c347829b16a50b16183833d00b22072109c46d0d2e2f745f983830fc1039604a803d007e096c07283170dae207402c800508da20cc0b98631030a1ff44e082a1015a2ba2072c3170d2e11c419e881d00b20c1c072882e829721a402c848481cb0b142068c2d190603942fe842f075a294c1e6802b078e1a0c09280d502960bcc00b8c8700e6084a04ac03f007a025412d88310c560c1c41783530d2e11dc1c1867b0b962e221a9c8311052117c1a943838c36196c32e83ae86a720cc0b9881f0c6620c441984bf10520ddc68a8c030ae614142a8876912a6230204ac03f007a0e0c44d835301291216002886886a70d4c365825b106220cc1f684bf104d0d4e36b8a25060e195c34b825b103a20bc23b87ab02b613c425c86910f8e1c4412b892f103602b41a9444382e62b5453c87c6881702d45734409897e02d45bb85e312f10e0e16286cb012a1b8c12d8835106220cc25f817318061da43b589530ef626bc34983818c0617bc28c42c58d2e012e12d8b04807f00f417c889b007e012c2c082af058a18c411b840d04aa31641bc8505181e06d41bfc94f04f20cd2162ca25060e12dc15481d503af22241bb858118be14140da895483ab1a5c5d88702809700f417c889b007e0c5c0eb81d500960acc12ac40d08da18c432f8271129e14141bc897d0f11012e025805904a9075e01e82f911360c5c36b82b305ea00fc36b8a250096197c319827102de075c120c69708ee19ec32385c90b86147c41089430d09012e1838317105e21a4002869717622caa01fc65f007e0abc1208631046e11b420682c50552222c42d88890542200c43f81730fae21ec17d856b08ce02d4573828700961c3c3868771123e300c4898b3d15bd08de5b98236848300fc12082a910fd090617a803f055e08dc32f82fb05fa199c12082e1179e1dbc0b786cb110221ec3eb8887111201ac0b984bf0f26300c00f87750e22218413f4241807e09041bf4047897e02d45738287008e1c3c3868a1d0ee2247c07883bd18ee138406d833107060e0428d437f8cbe19fc15482df0e05090601f82af046e0bec17e869706fe2c5436582a9110221ec3eb8887111212fc120437f8552200a01fc03f03aa0bd4133825706fd0a8620680410cbe1e7c150437f84b6197c236840d058a18c421c881f103609c45fd82df155e253c1bc854d0a721ea43a842c58d2e0392150c2e1137a1a045f9892b0a1e3072133cb6904ab008443441d585ea0a8c65581d50fb2252c34b864313ca00843f6840d1109075615182db159500fe17d82fd05f20bd436b8257007e025612d8828807f28942d7803f012a05bc69c409583aa119c0b98095097e283c12d882b104a1ff4120cc030eea1c440ffc25f18b502564188095101d07560ea845f048202540ff416f8c66099c0b742419066206c34b854483ff197c3ff8811187a1a5c23b80e483ab214447882df0d2e128a01fca25060e239c22f803e82df09c432f82e1129a1a0416480a3155a084414e403f860e0c5c4178869009a3134002880d0d2e1bc201ec03d111e00f448685bf0ff22384242816f03fe10e42e0887304ae21640d8802111da33741208817007e226c0c5826311b223fc23489bd086207541398509015a068c14081f913ba1c1a01fc03d0b7e095c42c802111da090440b81ff0c7209c4074803f1386299c00e836114ed090601e890d0b8221cc2df81ff0c7205bc5d7816d113623fc138803e83ff00f447b88d30b7e12141bb8cd712120db422f8a4d02de243432588e10fee231469a831902be2bc43df87c512521d144f78a0b0782225c5b3416f890a16fc01e890d11a623843fb88c505ea0be444d827103fe10e431c802111da337401f88ff02e6119c150887302de205c120885901d21acc4e188c28483119c17d82fd058a09543dc89ef14160f0424c824084ab05cc35c80f701ea095458942c585f60bf40258b1d0d6232ec4f78a0b093216c20ffc03d0b7e12141bb8cd71212234c47b8a4d05f2226c13882f5121a23843fb88c503fe23b42e08873198e23fc1bf88590362102440b82dd01d21acc4e185cd00d2))))) (q (q (q (ReplayFast.packedGroup 6 0x11e025815712021b5c43a8317007a09540c3890708f2289400088910c66011c41d88f914fe226c44884bf02e6079c17a87fb11922394485856309f205ac40c80ff135505ae17d82fd097e11740b98c4d02d601240f687750f1e14f42f08ac082af0c5c01e86d7009609540ab818788f215fc04683630d4228d20abc6d7062e0acc36b804b04aa00f418b804702ad016e02d89bc82af18cc36b803d0096095423c800104b620ac3e588250f9a20cc418881d106a05cc086845d097e29d444d8a8505ea15a43fe881b13c203fe30d841103322634073404b9a1600f4025847b0dae03fc14985ae81ff192c01e804b08f61b5c51288f504b620ac3e588250f7a20d44f781250f5a1ee43fe89530e461c4407f868f02330c642ef8aa881ff1f3441287cb105615a4532881a811f15fc046c35501030e741cb808d011e00ea030c25b1a2d012e36b8a2516c1011e3508840800300f418b804700960004318847300c2161415482af158e008433a8679029617cc6358bf3081a3164056835706ea22240b9885b15d20b8406a801704f2027404d8625089614441db85a307c2055c1684061862e0184159803d009600040308317008e00840a5828b16f2226c17c88d90e361c744a98915169a27d41be887117420e1a030c03d0002012c16d889b05f2195c03082a311b21c6c4a9808118b20dd4508868f0bb62232040c317008e012c177818705b62bca030c317008e012c177818705b600043338833051a31ac59740018096011c01e837d054207ac16c8a0105da216c4448173110e043422e84bf1136283c44082df05c220fc1a9880305fa0bec05a8c4d050e020438786bd0d8a1adc3b8800100c225fc48880ff02310bb615782a085b30aa415042c58cf217ca150c28b0096096c418810d04ae226c16f881a8517011c6814255862e289400288da846f0b14417422d8af20e1a109c1d70ff907de5fe881483af301c05a8aa6831f094441f4127910a204c183407590d221b443a85fb060d012e023803d062e0084350804b0afe213403a82a91402049c242847910820d54323837b073a07cc6734127855e01d601e804b0afe011c18b86a100ea09ec02c800508f2191c31982b280eb00f402383170d42012c2bf877f08f2191c3198ce70516216a025c047062e1a8401e804b0b0a01d456382a91122063c5d28a9480eb2e0c025c127008e0c5c350803d0096210403a80e58546025644588911946223203ac87510de328c438404b804208b2023c03d012a1a5c0258577008e28da025c03d08f6025434b88bf01ca012c2c282a90c8e1854308842f0cf60cec2d4823711362e9432b888b111a157c3dd404b812a1a5c03a804b11362db4178825b13461eaa04ac03d01ca075c04a82a90b0a095c41f81b1132e07c630f8cfa83af02541548891012a0aa403a818f11362e94445813984c6192c02c85b30271063e0c78257107e0b740eb418f911622043eb887b024a15a440182dd107d025668580e5007a063c2bf81db0f5a254c12d809505f207c444d40958c96095c578881b012a20da0f8c03d00ea03940c781db0f72096c388825710360b743c687fc83b70d044f7418f80ea049e68580590c96049c44d82f904c6096c41a87bd02731b942f888d4824f096c41587cb104a20d409287fd05ba2e22092c64b0dca1ee43888185049e0bf40ff40e5970e01d647a8075055e0bb45b640758efe01d447a409586aa281410d89a680eb00f403a828b0afe11ec1468ba280eb095c03a889b17920abc04a825b0ffa0bac40d40958cae28e438e89290dca1f0203ac2d904ae096c5e1405180421d9a023c6270c662c8a01ec03f024a21cc03a889b05f200f447f8af511b100f601e809500a2011c01f846904ae2164072838316c9039601f809500a2011c61680ad081a11a4217812510e601d444d82630cae0be40158baf05022c7c40b870702b61aec0954075807e049401e804700a2025403a8317152101d632f840d08d230b4340842f0bfa0f346418c81099601d447180d480a300fc092887303b604e2023c03f007a23dc0238051113617b4439810d11fe0394010825711da2ebc42c88170b962a3c67e889916ca27544ab838300d213a41e9410d85f2110a072c03f0bda21cc028810d1135018e4ab83d3024e10d2028c03f007a011c37482cc808f00fc47b805111fe05cc577803f11ee014447f84bf02e6049443981e7007a00fc46988f7120a0494439805111fe05cc023865f01ca0bd444782710596028c0318cc71211011e22f88e10fee0b84023881680a300fc482812510e6293447b88d311c21fdc462805111362bd412f82f7049e1ac42b5865705f227d4383870d12a6247c3478691167a17bc2628747067e147209cc89b007e043601e8baf102e017e17882cc80a300fc447803f11a6241401e88f701ca0494439818f11da076c32f86810cfe1fe447087f7118a09c409c825710b21bac2e385cf09a213ac27484e513aa140c086810f01f2042c03d881702ce02d40ae83190f1e1c7452b86ed121206bc08c879716de017c028413984e200fc4698905007a23dc072812510e6076c32f88e10fee231417a82fd05f60b2c05180631212295c3c7813904be1c4462d881683b700f401f82df0599063e01f84c711a50496072803f031d039601f87ce812b15f401fc03d007e) (q (ReplayFast.packedGroup 6 0x11d430f890e812b0004003803d00c20d5423a88e10fee231404087b90e22058c41c85830f1a205c534890f010b270c30f8988810300040a6890c808f0d542c181b30a662e8c3098619008d0186000888f0002241448685ed10e6095c42c803d000e11d40308185102e01d409c889a80eb1fe41ae80e9061e270c0bc831280c30004482890d0bda21cc12b8859007a001c23a82f505f2226c1ae8001118a1fdc4708125102d016e34786930c4e18a43158a4d0972242466e8a988097000412886d8808327245cf8bf50039009e00082f505f21acc44d40078afa000601e80271722083c01e8007004e18c423982af17220aa402581d518b20dac1ba885b0cce1034020800111021f5c43d888b111a22240b9825714aa20fc3c787230e222c34127889b0cbe01840ae880300d6016a030c87b0fae220417a82fd155e07fc02dc9bd1005012e0138b91081a00f4239804b06aa10cc056800705520abc448885b154e076a025c03d000e009c2398b910552012c62c83751422103431882af1122216c44087d710f6222c444805b184609240c288d90972200c0c5844b130e342444d894b100e020202dc03d000e009c2398b91055221ec3eb8881055e216c206800105ea2e940428569107e2abc0eb88031a12263a025c03d000e009c5c882a914060dd404a4027807a01d4013800100c2199c00382af00962804183888710b622043eb887b1112117425f805b01ca05cc18c882707e6069202dc04b007a01d4013800100c2222443d87d71102001c23c82af10b6221c33382f5174a021402d8803179e01ac42a879280b70bec17e84bf08ba05cc12f8c5b024e1c3c2ec87711581009e0258891000e009c01e807508f20abc025885b199227bc3dc871100b6309c445405b800e009c01e807508f20abc025885b199227bc3dc87110e4621ec3eb8881024a200c02d831904be057c1278a7280b721ec3eb88810fb215a43fa4027807a001c2c2800106f601d423c80e300c2009c1aa8b75072e015c65785f2804f03340258887097e1174445888d10f61f5c44086c310b61f640b9803d000201d407180610cce11e45008307000e161412b825f107e016c1a989f701ca06943e18b0d0d9e226c561865f00d607244e989bd004e103c040405b80961b0c42d888d04ae20fc2ed888708ba097c43d87d711021f640b9803d00ea11e400082f5174a0214557812700b6200a093c2fb05fa12fc62d87070e1e254c3b88bb90ca62b02066c03d000201d40718061019903be1f28b7081c700f403a847906f6001c0718b7506aa16140f9897319f5038e025888d00962244651888a80eb2d74025c2a9000f001c69c40478a1229b2003c04b01c600f4023863108f201d4000822d04b620cc41b81730546083c206803d01de001c44d89411611001e206804104e2253c0038987072226f42cb80e90ba1001e138865f000e144400b800f034203544c28110800f09c41db85a302220b3c04e800681ff10340cb86250cb61974510801a81df0bd417c889b0cbe09c44a78b6b0591038e18b86d70566038c36b825b00ea20cc41884bf02e6079c40e40e5816a05744bc87c713bd038e36b825b103a01d44198831097e11740b98047007a038c29c88250f9620ac512800106fa0bd417c82fd05f6226c32f827102de0b243fe81f904be2c744d285610ebe1dd4541843f077a138456086050c1230a42fb86c681c701d402386330002038c12d8833106220dc63189f681c70bd417c889b0cbe09c416580a30331023e23c808e80eb011c000803d0096018623d876f0c36196c32e80518bfa10bc1a789368097096c11b4047809600f4023805110ea016418388ef062e0acc116890b081a20ec2398bfd041e241a028cbc9009700f402383170096014403082b3045a0c5c028803d008e012c03082b3081a11cc0008075130e342410780e310561f2c4128833103a20d402c80e511b20924611818b103612e444d80e90fbe1d22072c8250f9620ac17a82f90ad2226c40d8271153e33a455c40e3807a11cc206864b01c6039446c871b0e3a254c48a877b12520f646358bf3015a0cec07787ef117a21bc4818c4b00b2313c2f0868e81df0a1c583887081cb21b447e8bfd11f5038e206803d08e634244c386310082000417a82f9113609c467480e3145619845e786250a1e2dba071c27119d2103412880e50ac613e44d589db107901d6028804b01c601d441982131039038e0258051007a011c107806080eb012c58a831700a200f402380610566103423980ff00ea07dc400407580c2103401e84730c620004071816d05ea0be444d827100ea0dac07740ff91f6096443740ef81c6301c25687ad0f0a03bc125887081df18a42b184f90a7e07240f6829d01b203ba071c86d17fa23f203ac271081a2f5407189e51565018618b814b060e016403a4051809600f4023831700c20142072c85701d2115c3b94081907e03a422b879280c31a844264051807a011c02582a300a231641ba840d0c6200040408061103d0206023805101a231aa030c80300c205b44444061807a0bd45d2888904d6063c0428aaf0c4a0b24105851080a3012c1518126809700f4023804b041e01842398631081a01042bc837513420204501877701c2235a025c267007a011c028804b06ea0a8c501404b807a011c028820f01c9) (ReplayFast.packedGroup 6 0x76c459414d88f2023c1b18a34828b28fc147802d0a2601bc0e08c8710ba02b406a828705e2246445987b3181503fe17f82bd046a1a3a037c06f114203fc0a2857f1161051607f8145032a142403788a113a216a40a6815f0b86172433f87a3116218ec4a1414d851e21740568cf11165051607f806f114200b43c880a119f622c207fca3f115a0a3c42e802d015a07040e28c87050e03543838953104615b403788a1051e0ae40b1814f01d2224c0ca8197032205c407f8641133a22a432b84bf17722a742ea89b480df22c4037814511660534411817302ce20120b9c02d01921e440d58b7a82cf02b4147885d050e24643d9870f143a31440b3898b1155059e147885d015a0a1c48c87b318561c1c4a98059005a1f74451889d08ee27bc3258a0b0b760f0442181ab0f22028404f842f0a46058c312825d049a17bc24f89690d1e0c04449414d815a0a3c42e828712321ecc0d8814d108505163f4806f02be059a037c37d051e00b445687e90382071464381450b12190429c80d5031a0854411856b10ba02b43ee88a301d2224c026826305061c1c38687130d6a247c0f78b3d04ba09340e886f70df625d4037820102e222cc32882c082e319fc341865d0e090516411856b10ba0df402c80ad0fba227406a80e90566224c13182830e0e1c344a9891f167a053c32b81450b5216d42f786830d1a33e44ce414596361474457833b028a1dda0a7c14f116505be66388a882db11b41bb416b813a027c01e4167851e22c4016816311322d9434081bf0b9214840ca89430f45058e319887882bf186432d865d12ae1e8c2e483830a5a1a0c31f88b082af0a143be860b09cd053e2d9838482970eac1db85d0828b0ddc075c46d17e5001622e84bf09ae18ac21c87750ebe1cf4450837718820fb46638c03115e05a40b081710c5e20140a7844101d6052c43c81570552208c151857110ba0e34002833b0289053e31787c70f061cf43ee889d0c0a1824241868d0baa30a41df83c1029e0e3428b804d115a2294545414f8aba15ac56b8550829712fc3ba845d1142300c0b48805198e22bc317817102c231041f6843906ee135c31587c70e7a1f7444e80d901d621e40af82f5029e052c1df8505071a15ac456415f85520a8c602882310ba15c4002838d067610d40aec0cf01921e420abccc7115e18bc25f862b0f8e187c30d86430c8a154457e85d50b2a32e433d88b282971f1c39e8693029e17541df85510aba0e320a2c62b0f8e1d7c21784370c3e100420880cf08821e4406c887903c2237c60241398c9a313a09ac00710b21a644214127837a06b419b4125825e05140894123940a06b40de83348233171432a410d8b9e26fa07cc99f126224ba072c40114b9038e334860309cd033605b8c8a812b098c43b40278ca2009a042c3b90109021e2028420810b006459d4081894e046a03ac13502450186520885880bf1684108405b895e19ba023c64f151100f63308ce4804f098c5f3892e803f03a441f40078002223c000800711fe05cc00f8047102e0c5c56288730f562b8444d4007803e001c0008047102e1fe401e8475004e016c439805900be1a0412b885914ca01d44e985c71136275432b8263130a02b449787070e26254c15f869101f212e4281405f803e000402f405b807a000400f800708ea011c40b826901a23024208823d0599011e0008167008e2b1443980b5163e226c00f865f00020c5c351825711b9012e22e8948808f00f4000801f000e009c23a8167022a2b1443980b504ae2c7c42c889b04e20b7c45d85c70b9e275420789850bfa035404e82cb05ea0612013c4750c3627e4491401f8002223c000890d003e016c47f8007007a009c439804b14ea011a025c02700960004003803d003e0d5417a82f91136018440b835d10b2094441c8583121e021421b40618002009c439805b121a075c47f404b800221cc486801f00b623fc0b980070c9623843fb88c5007a114c23588f7097e29d40408817009620e40b187750f721f1c2708cad13dd012e1aa87f90b0632d402581a71386330c3d2404b86aa259c4cb84350a12270a013c007007a007c000890d00b623fc01388d90e36254c6988047841e23da013c001007a1fe40038269003e012c023883905ea0be41c9889a803f000402d88ff02e6001c20d890d11c224142f6887300b2095c4478859003e009c53a831902da308c47b8cdd0316205c25c8c931136112c14c835c804f007c000890d0bda21cc12b8859000e016c47f888f05ea0be40eb889b06ba205a00fc001118a1fdc470890d0bda21cc12b8859000e016c47f888f007a0c5c229846b11ee29d44fd810d05fa0bec40b889b01d20b74013827113860184034801d025a04bc00f8103031201f42de8b1d0f721f8c610408188ba27ea025c001111e001c000845300b623fc486803d08d623dc4fd881701a209a4025885905d631e40d480618002016c47f890d13f6205c18b810d010e226a02dc00100b621cc071888e80b700f4000800700c203341aa84750ff2025402d8859144606ec0d5801d030a10444de881680b70254000803d000e243423a841b0c9623843fb88c501021eb43dc89530e461c4408c805a812b00f4000800700c203341aa8475012a096c42c88390362288a071c00100c200f400384750ff209a402387ce819b))) (q (q (ReplayFast.packedGroup 6 0x158623b83828ab7197432d879d105e17244768253145e213a249c65d0cb6186429685330b92172c00d89608917199c18b89710d050a8e15188b086cf122c1b344918922124c312455782c61892157c2af1161155600388428aa70b3413489d081c716cc07143d787ae00d207fc65701fd04f632b813c8aa319445da402780b2009a2a7c47500a105e62b3817889af135c34f447d89ae11f2288c4d70d450ffe26b83fe87c3135c1f044d389ae134a277c4ef0a2113ce279851089e313c428844ed89da144227ac4f50a21060e0c1851082f705ec28844cb89961442234c4690a2111be237851087f30fe428843f587ea14420bfc17f0a21153634e851088e311c4288447788ee14420c0c1810a21152e34b85108a931a6c288447588ea14422a3c5c313a107e60d881f88a8b16a448b447b88f614422a1c8e1000e228c153888082db0dfc0b686468a83098413186250cc6226a29fc2a1070e16541c2453d8f3617e20b7c16f114114e612984e282cf197432d895702cd0ed6321867a80eb01d464c40f781ee03cc0998034801f005c00780d482d705ac1da45318baa2af21dac3b50231149622f8c148a4702f4201874d178e07c2290c36b14e1147e17582f71801068e0f081a28a3703042588a7c8a33142419c43db85b60bbc4a180e88247048c06583da8a2f11ac17e4511910623fa286c2ef035e09cc312450b86120b2a282c35117c1044601680d481d3005c10380e90221062e25f818a89d706bc14e4127881a0bac312400b8016049a0f3c00b03cd13a600586be89cb002c4de43db80160f6a267c00b1701131e00587a4898b002c64e44b780161802250c00b17810ed600583b4890b002c5b7448380161e9a221c00b0fcd0cce00583328673002c19c43b380160eca220c00b13250cde00583368753002c1d4442380161fb220fc00b099d0c26005830880f7002c03d440b84d20bb4299401f90ee007c4014137898604dc26f4409816a2f6a11ac46d0f5e113209cc64b027107e60fc8234828b051411a4123824608d2202ccc504690f9e45f823487b70f6c11a43dd8a7220220ccc539033107960f2823487b322e411a43cb909208d21dec7770469074e0e98234823f047c11a43b98a72344a1d7c9cb04690e4e37c823487232afc11a438795fa08d21c2c9a704690e06602823486ff210411a437b964208d21bccbab04690dd64c0823486bb1fc411a4353909608d21a1cb0b04690d063a18234867f2be411a433d959208d20ecc1d904690c664fe82348627281411a4307942608d217ec9a104690bee4b7823483c7078c11a42f98a9e08d20f0c1e104690bde1ba823485e7179411a42ef8a1a08d2176c57304690bae31a823485b718bc11a42d98af608d216bc57904690b362ba8234858b156c11a42c18aaa08d215cc55304690aa62ab82348543154411a42998a72179a149c54904690a4629c85ea851b153411a428b8a8e08d2135c50b046909a6282823484cf14e41bd41e98a7207a212fc5390b0d096e29c837884b314e42c54087893a021a00ac3cb07b9004e05c828280170054005801304b21f6415387f884b3001c3c8425788ca29ea03fc07f0715095618282710591038e3db878101c509463a987b0849f0b9c671424b894a267a124c2e716c90906327862c847b197c16b86990cfd08de49e892e8273312c09c42359212001c211422d8c9e12643344213894e2662025c74f0095084644c8361140e0042100c6f516fd036e220843f01b61b820ffc169081507e62828a2c83ef036c63041f3891e29420f8c05904c62d2a0f6c09504fd079e1ab834f11e5026604c884283bf0ee400d801100320ccc19b842e83b7186c32e865b086a1f44008836483a318ac3ab8953083d065e13f828704c602d444982e1100905e62ee81cd0a81001600281790d2e0e0c33d85c90b8614944ff87a282f300142b985810afe07440bc400583b61fa44118197000a05e20cbc697032d076e0f883550313265c037843682f305e44118bf703120dda0bcc8a1115622bc1bc8cc702f10016450804d115615c431981d10a0a06244548377000a155c3808aec83a322ac45088af06f2331c14888a8831311b4206863110f2062445685050522074431285fd1305062643c88a1009a22ac233846d081a144c5fd836b142a1cf439a87110ef606242b88ab483ab17342e287a283a322ac30881d112de28d445783791142331c454829118b107461c186a0838b30bc28d40998b8e02620e0c0bb118d06a602c84f90ac6249458d404b8eda012a0d2c18510b9065e0b18646831f061420d84d71726217204ec09d0595062e0b48a8483130a8c42e41878cc20f9a0c2c2a310f105e662c88a882e70974126896882e31984312413d86020afc09e8690818b175c06241678c32186c5be85c9086a01bc29a415f8d2e2e4a0a2c0170a1a077a037c8b100de22cc325828f10ba05144568a3f1046016405687dd1146227414387071232254c3d9817313de282c615825d049a20142dc85ef094225a40a7c68f02861a32037c06f028a22b451f8823051e217401680ad029a0a1c450870f02c628740b9880501aa262c04f88ab048211dc1c1406f828a22b451f8823051e217405682870e1e287403788a102e620144c5899d02ce22ca037c0ad00de0a3c42e828712321ecc0a288ad058a) (ReplayFast.packedGroup 6 0x60c03d43d7800e229a1dac3fb11d90e2e2388646869711ec23883768433123c1f041b3881e243a0adcd010faa04b20a4c0011132265400c413386961ca406a40b38b8e2b4a049c47b1469020623b854b0c8d018e354808080432174007c00f0b962dec271400f8002003c0af867a801f00041da8004800312d40008149096a00040078185001e0ab425a400f801e0084417800f0cce12d40008c9f114e2b6c129884e804312d4000802100c6003c30c81b3035614142ad882310ba22840af80930a5a0cec341819702b6278c387824d0dba02ca049c063037612d400081ab0f22024c28288a10ae2003c0af865f0cb6197409a802105da14a4341821905e20f4c40283e501822cc4387870d009a11945928a1d0e761ad407981ef045e0974099852507ae0e2a2adc1b3096a00845174505896a0084031865d0cb618642bf85050a5a0064274454f81c22bac055815107c106ce25a81b30a87000442e82a710b506ce25a80010366208c293c2a7103d06ce5bd8021001e12d40af865f0cce06cc3414505896a008430c8504896b013c249c007116104e62a181388853150c214448b8a862d120b9c54302e5109e2a1891a806b150c01a43dd8a862fc2198c54306610e962a186c88707150c2ff43458a860d12192c5430d990c862a1870a85c7150c4b442a38a8612d214ac54316a90a3e2a1884483ff150c1d241f58a861ab20dac5430e4904762a186b081ef150c36240d58a861d02040c5430d5d013e0fa81b5023a003c010865f01ee08ec06a804f016a02f4406404f8c52150c44d88ed102e098c23184a713ea05a40ff8c8d15ca1c3c02486dd0f7e1adc078808116ae013a142c0bd11d908ee038887283eb01c4439802112460d740da80f7023a003c32f889b11da234c13180bd01aa205c14a828481ab035466641b5801e197c08e81eb0cce06ce19089e8835b003400b81be823b047441c40f78a921a0a038c29f111d008632d865d00c6172400c80110036003c3ce80210f2201c458b82ad173d01c6031865d0cb6172400c80110036003c3ce80210f22172c13d81bf05623202031c65d0cb601c403185c90b962ae4129873e80c7003c03181ad02be03dc341415f8d32057a07bc071000e003c07b855b114d03de0d686190cee14bc2bf80071372018c0d686190cee14d419d867500e2197c44d8263000e197432d80f71572208c1e382e90ffa059c0d9832109e906ce06089b1169103de03181ad0c3219dc29785350cea197c44d80070cba196c07b815b82b620141788b7a82b70ba417382530ffd03de32280c104c60a043878a1d01ee0b9c1538253107d03de06087a3078e2fb4519815b09e902ce3a9854301821194026874d02ca02cc07b41ad9246186432e8c810a6a0d440388839000e22c40078063035a15244f38682835b234c19d8007116223b432f889b04c611840d68ccd102e030425389b1084d06b641c80d58cbe0352038c071056204720b3c46501820fb425381478ec2084a08ec2a5111d01c6003865d0cb6186408e4063800e197432d861900c601c4155811d91621e8c2c08a2680e32174158887280c7018c42d800f0cba197c03882e3055a320441c868301ab0c9408e4071800e21e2031c00700c60a7c1514063800e21741538872807f0c94097400f8cba196c30c895700e200fc29a85c9000e1e8c0078b17055a320201fc65b0cba255c30d81f5028e10d401f8063019706b406583a880c701c44398007001e22c201fc38301aa149c031837d00e2196c32e8957007e0bb431f856101d6059c341800f05c6054a0a3c65b0cba255c0fa80d50a4e01c400c801b000e1e44007886705c61a0c34c892281ab01c432d865d12ae186c30c853309260a3c21a406380e2196c32e89570c32018c2968533092617240fa81ad00320e0c38c84791245018e32d865d12ae186c30c81470a6a07d403181b30e3210d406580d48367051c03186190cb619744ab8535035a035643183dd000e2282031c65b0cba255c30c853503ea01c430d857f0a9e06d400b81ad00360e0c21a839501aa018c0d941f58c3600b421a41b58cba186c32d854f0afe18644ab853500e2248c1d48383086a0e5406583d3037e08640d9c6830a22003c24541478cba196c2e480190036004438c857f190104d600387a280e3196c32e89570c36186409a852d0a6606d42e481b3003210d458b800700e201ba08ac11501a904d632d865d12ae186c30c81f50a6a172400c801b002210d4003879105562c5c038c0d5022a01c2007c0710cb619744ab827b09260f740a3800e80e3196c32e89570c3209ec0388493028e15cc2b482e90cb619744ab861b086a09ec0388493028e149c3418839138608ec12981348ad3196c32e895704f601c42b4849280e3196c32e89570c3201c43b285c90a5a15a60a3881680e3196c32e89570c32186c21a85690a5a14cc2e480710562270a2b4c65b0cba255c30d84350c32051c2b48573990214d22b4c1a71385003e08a827b001e1c2441c400f8cb619744ab861b0c32152421a8685001e172429a8683005a0b9c0df414787ba0df432d865d12ae16041768561028e331c075883087bb0f742bf899087bb234c32d865d12ae186c21a80ad0c920b342a7820f11ee176c5378bb8828f158434c865b0cba255c38480eb07ba0ba466381470d05)) (q (ReplayFast.packedGroup 6 0x29142aa416b82d615521edc3db0aa903a60748554835b08540d641f983f215522c8caa10aa9093e127855483ab07542aa458995b21552242c4850aa904360868554823304642aa403d807a155202fc21500bd15de45d855488af115c2aa435f86be15522b7c6f50aa914fe55d85548a532abc2aa405d80ba1552113c2270aa9144610a8b7a8a0b16442aa4501953e155227dca2f0aa91346268855480cb01942aa4217842e1552101c2030aa9082e1058554841308242aa44f3842a174a10ec21d0aa913062e2855480cf019c2aa4207840e1552178c2f10aa906fe10a81be8327064c2aa4225844a1552034c0690aa912f62e68554896f173c2aa422184421552114c2290aa9126e2e585548437086c2aa42df85be15520ddc1bb0aa90b96172855485bb0b742aa44858a1e2aaa240c00112f508161028554856f129c25f82b6843f087c2aa42018402155222dc5cb08b511f649484fa88b7094c2aa445185ee0e1a124c2490aa906e60dc8554837b06f41668a18882711d4487440589020a8a1eecb650aa90f6631c814a82370cec4ff40fb85c6126c07d811b0dde24641434233846617e2041c5670bb60fb41f983eb0eae1e144a9813b064a287c349868d039a180c302865307ba14ec0da808317a50c962b385db07da0fcc1f584bf09860c9427f8adf13e205e21e8c4e90ab210d430d8504879f0f6417d43cd8a9a16221dac00711590d962dd8bb280830eac02083650a6506ae0d58554871727d4498891686cb06e42e943378036004400c833480832e7402042e785de0ce2169c6310aed0b264488007054e22ca15bc95d152d09ce1318c8c836306c42aa423983c601ea041c4c1168d01fe041807e8447150c439421189522e3a0e5c50103950836318838a83b7290c2aa41c384d214fa0d3c3870b2a0a820d2c4a50cd10676169855482bb16a42db867d0aa9054e311861b082610541648aaf090a082c1af801082a30b9c2aa41358cf6196c32e8134829711a449f413b897a2fba089c2390275034630d865b0cba079c21a4095834e14a201fc15d0226034401f85550a720ba434c823d05620a9c4db85a30d06025430d865b0cba16a40a5815100a311e4028415190520674468414b8d3226dc32e865b05d21a0c1bf81db019e032438c822300360ddc1e680ea8227044c0d28149854e0ab442d4113847622c2014c02901ad03461da88a680d70a9c476403f807e23b401f83fb114d00fe2aa803f05d214e4458403f86fa0f44035803f02261a642d18683136e076c32d80d117b217441e680eb06ee054c111411380d600fc2aa887304a60aaa01fc06b07a20df40e181db02261a0430d8001086a00ac01f411386fa076c34c814b0226084468088990292255c08484c7130a103c339847d111e18e413941498422226450384350292006c19b414b879a05443e8411386fa076c0a586990aaa174408981d9886a05462df8436822716542cd837d03b619cc34c802b06ca04bc096800d02ee12dc18f81510226083412a86170c462f5c4a5847d08a2096c0ec82af84a620e20edc5a30d06076c4db41c380d60f441be815d047a1a6459385a30d0626dc2d4865b0cba070c00d83cd01d60ddc1118af7045f1ce460f42238d3226dc30d86830cb6197400d83cd085e184430c8645070d070e2d482630192033c05683a90eba119c13f82b10e1e1c3455c8a1d0d6a247c58d804d0ade31fc56e81ef17160584117842882bb15540adc253024b0a94447406b87a21554092885d02b622c40ae81c3115a15ac33383ed0b6e094c111882305b60b640358405112617544fa8b430bf1070e2d188b10c8600120adc3d103860abc218815b16fa0f3434186430a210abe19d837d0c3610342078681055e22a42d488ad0056116c2b5851d025e333c3c042af932a22643d1412581a204940e1c435086e186c0adc67f0c8622c2092c0d106fa0abc09289390c3a2f5c33f8643056d049601881250d020f342958364824b00c430d865f16fa000432e815b079e070c09243d187a213cc2cb867e89e7000427985978a9622c2279c5af08ee22c21e8c5490302165c4b1861b0cb619741e8801b0032077c008847700390f463418a4b0fa20f4427980c903e604aa2dfc40d08f9147e206851f14d50f8617583e08b7b09a44e289d0843310342348430836711d40d9415182a208622d8c50904ee1892211c94b084516be33f86830c36196c60e842e8b47000433f43e1881a11ac1f044b58b1a12d22cec917157909ce13988ea8b2f152433f44fb89f6165a1a2c5b30689165e62880bf185603522b4c569086d14a6284852882e306bc0b843e185ee0bf41f0893e82e309ac0b845558aaa20fa1f0c15507c10d16622856d0ef608b4273851d17161a9430580128397072c4d6422d8b6615c448a877b125231145c5851d167a08b41a2458b85da0e122c4c4770c8d155642c82a70aa9161e2018455097e0dea1f3c47b07cd0aae15588388b0b11a44ad457d899612520c5c45d031515ee28787950c4915e613585a6854b20e400382a5116115de00388a88aeb12fc50f402f805e12822b9c411066d15a62088357066d027604f809c8ac309a4297425188c6129405e85b301c60944540455b85da09a415c45298b06265a1ecc34b08f60f62282c309059112d61bb82a083071cac112417b82f6) (ReplayFast.packedGroup 6 0x327a00ac089002904e648a8202825f30ac30389d70cd616e415140c7818e267a08fc61f085614d2088c2dd0b89039e26d84048197082c2bc40378c1e19aa019c033006e07ba063c91707820a8a050cce90b89023609785c48017002c039c073001615b4568800b000e15b4456404f8a9a0832005c00b0c0210b4005c0cb0016223a006c5bb19e1002e2b38007019622c4005855d001a013c08f81af0ac20e1404684e9077a0d0405085e9076e167c0a2404f819600342ae856704d2013c1a0801d06b2029c299404f8aba159c13481af034e032c006811f000e22c417c85950bd208fc027853301420074053c25303750286185807701cd013e1ac84a10a562adc00e400d814e0dac13a8017019615742b3811f11ee29340d7800b11da001c4588269001a105c24883ef0c4a226c027890d0222028405684030fee231422c893b0b8a031c0c082230a82009c49785eb099a1c3c1728753025624cc10e8522814309d405580d908b22a343af829f0e220562006c0cb002e00342ae8567000e22c413481eb01420d441ae81390a650286065855d0ace047c47b800b000e22c400c80a10cc2166444d8385067606944768285046e1d32050c55d0ace09a400c817b0196001c45881eb014232040d6856082f706bc0f182f3057102862b380cb0016243400388b101420d4c14f85a9044627bc1428aa68143032c2b382690aba047c050413980c20a7c0df40a1800e22c40d788f7001623b4486811102f609d431287f3014207ac22c8138814f09d4065855d0ace047c47b8a4d035e002c00388b104d207ac15082a90baa078c1c383b70b2a16842cf85610c4a1fcc0d6890d0c96029c25c84d50d1a0c343e382d10e220a7c44d815993ea088a053c007116206bc00588ed121a04440bd82750c4a029c0dc83f9083e056403d41ad853e06b412441b9835e09d431280a1001623b400388b103d62434088817b09de114c09cc139034b0a7c111413984f606b44af85c505ca04a208fc1af04d20bdc1c883bd023e007446584150c4a167c175411f85ee0d640e140cb8ace15740f582db01960bdc239833f03860ef41ba84948197001c06587dd113a002c45385670aba07ac454845902720f9c459818510ba0acc2f280bd12be171408f8893125e133438789190ea61ecc2a28522823f09a413881a5061e0a5c08f85e908320eb41db8456834b0b74674859103aa0d743d141398196001c454800b114e159c16d8269022222cc091c00f0902150a065c0cb00160fea088c4a50c96157422a84bf0b0e1da43d684dd0bea0692065c1490ace172405e82a703d618dc19f836b110e286c5f28286811b188458188ca804b118c204400b8ace001c1dc88b10c0615740f5800b08ea032c01283f507f227542b6826b120a154c046812300c2151c2d48223121a173c32581110cd6226c3dc8309155a1c4416a85d1050d032e0d980738ada2412012c0cb0c06002c23a83b90aba07ac2b6890506aa0c4c2a9808d024601841d081ad004a007401d834100e62922065c3b9111d010611181d70b8a223c3f2803f8716226a005c3b9007e243428f86030aba15b448283550626154c0e185a906d60bdc52688f70016186c2cc80410756198c279889b086a06e405684508083117425f85a90fee231403089d50fa202b401680cb0446174c2e0843e80170ee4301856d120a157428f835503860bdc47b8553007e24340208061062609a432587f7118a0444312840108220dec00587070f5a04e4111411184d2098408881bd04d904461b28222808309a41aa890d076e103c0208625044609842de403f8a3e0ee4301841b000e15b4482835504d20c4c2a980010936320401f840f140e189404f82890221147e1dc85670bf50ee630181eb0a3e0d8c16d808f0771147e2ae860308f2191c00381eb0ace15b430b83cd054e0ab434c82230a3e222c13485530c3a16a41f1864b0bd627bc30687ad110e0dee25f845d06f5147e23c851e8c3b0c4c0d581bb0ae633ea30bc479115a00142a98c11036618162f281d48ae315c44504603885a18060038571137117fe2608596885b15c4469436781c210342488367015610b43ef45fb835e223a228c07904450bae1758450892b0d6419943ef84e20fba211c4cb084612522fbc1e3057109fe49489d704fd076e1ac81da8be702b410c40e7802e039c1c045f1816e02d443445ed83d604922f5c64b06c9179e1aa81b304010f9e2a583e68bcb001c2f1c2531045133638387ad0999178600388a1198e0b4a272c5c50ae613922eec2e50b890f7600083dc8ba7183430289ea8ba302d42e245cf84c619441b24203925213320eec1dd04062ada23ec91508f917360c085c58b8a205a110c19d040e08822b7c61b0add145e2068516899b011c02d8c2b099a03522e5c6590f910c8612683208b8b001c2e288048b9315341f345c78c96251a20cc3b7083205c2100c1ab0401171615388028b8731a444845278562149a2e0c75f0eb21c4449481388b7f06142a1450f816a2cfa104c50f0412169a025c04b174d02ee1a480bb147916be50d88a88b4715fc50c459b94622ef463f456f881e16222b4c5690861093e32d824e830b001c15681848aab15bc2974481800e061210ac4810aa900fe10a803e82a7054c2aa40b381661552118c2310aa9060e0c185548b2f)))) (q (q (ReplayFast.packedGroup 6 0x1e8454e8301090e05ca01bc0b50f7e01643ee8b1b0f061c444fa82830c0e2af2017c00907ae11e4218842f005e0d3c5be8624804300241eb847906aa15fc0c4800907ae11e4002800f0c26304451a400f8afe00241eb835508f2003c1cb820f04cd003e00483d7036615fc1aa847907ea1e8c2838188801322743ee818510ba01643f488230126159c00784f70c26187c01088a1006e22cc0c7847b0bb6192c004895f08fa1e1c3df853b153a0dac25c843b088e22a2004c7e91046024c01088a1006e22cc0c7800f001222b4129864b0bb611ec2bf85090ace00f413380c306720d640dd8397099e0f9406dc5a9176d030e01e88a9030a1fa441180371166063c00782530c42186427b840310ba0acc05e80271126044408384d105960c4403d817f00ff0194095403d8042228401b88b3031e003c309864b0126176c23d861f09ee1fa44118567030a217402c803d056603843ef844d09720dac5a8868c807b061442e87e91046094c05e802111420024456800f0a120ce41ac818f030a217401b88b30afe141c30f84f706be06ec3d184cf034216a408582b71125008601b88b3030a217463480930fd2208c44e87dd0079003e00488ad030a00840c2885d116622743ee813901861fa4411800f11420134232818510ba02f436e80f301b228cc3df87350eb21e1c459809304b6159c02c889d0fba036c454836d0a4a0f24062817900fe06da06dc4710892176c2e340c39166003c450818510ba12942308a7a817702a436d8953029d02a6232804d172a28ca01ec46512be02f432585db00b2133409c89530dba1a343478a3302860974190400f8fd2208c129800e806f002409188ac801f0024456818510ba003c00488ad01b600dc6508878806f21e400488ad116618cc05d8491007a061442e88930afe0df43f488230126159c44e87dd006e02a419d85330a5a086c2d4821d00f202b4060812c806f19441318059074616b427f8c2b0bae01e401b87ad01861e142c981fd047d02ee01e88b311260024456857f03aa0574296858f067602a60c2885d13ea19440c2885d04c6024c02c889d0e0e1c3c48c871312a61d4c3d9805b008e092c0da87630bb604f434680bd0e9a0ff201ec009115a15fc049803d04f2058c0dc81d502ba198410586250b4e02a41688245052100f60c2885d007a030400488ad01b615fc05d87910cc6110c0d585330a5e0cec2d4849b116612c40b1862508023414212403d801222b406d857f022200f405d86630216110c16782070f2100f60888009115a15fc13c8107007a05740b181b882bb075451487a281b706ec2d140bb83aa070c0ed87908087010c312409381761c3435a8009115a0bb40c2885d05b6003c45982690fd2208c63480db01260bec45085710696013457682a881b7227400488ad030a217400788b3017624643d98c2b00b6011c06a872f017a1fa4159870f0ea61cec411864313de00342d4858b06860cec0d584e90e9a22a41b98375114215c40268465071102ee0c28a0d10b9010e3f982ca80131fa4411818510ba15b420d889d0fba02f461f88a1001216cc2da88b302be0574021889304c60a0c38380bb07ce13e45d4878503e2072c11f40bb8fd2208c0c2885d017a00242d988b30836057c0ae889304c60a0c38787530e0e1d5c02185b7187e15b444e87dd08c62ce434a80bb0916145439780db13b209cc14b8ace81b7106c0c2885d02be228419e83710b5d00260c2885d0fd2208c61f88a1017a15b402c841b113a1f7400488b302be010c58d84e70a3a2cf45c583e7067a182c3048349068e118c45482830e0e1c3c3868757143a1d4c39c80db15ba2e9c25d84d90465010e05e89a880131fa4411818510ba02f444e87dd05aa0d241a3800911520a1c22c8c3f017a15b402c87070e1e1c343ab8753123e021c58d84e7052a07dc198400985aa0cec0c287e9056618cc42e8823187e2284128847b017a15b40048b1b09ce0b5c17b84f70c160e741548283008623a2004c43905aa0d240c287e90566208c42e8251187e228405e8059113a1f743bc87830f0a254c3888c45050624bc303826500121cc41b7829b14aa187c29881d285ab06143f488230ada217405e89a90a390a6e4a9863308f60b54320863d157a0bdc17e85d505360b0216ac63308f618f419e42b78ba6009a0d0c5330a6e18642be81d4833f061442e819f02be2b3a0cfc18510ba2b3c321819f0546227c04c8680833f2b3c06780c900de1e44114821f0342067c2b786730aad0a8e0af8643130904ae09585c4825b04b42e241298252171214bc2f10b8905fe0bf85c482ef05dc2e2406580ca1712033c0670b89033e06785c482fb05f42e2428985c21712136c2d50b89092617485c4819303242e2406980d21712085c10b0b89041608285c48207040c2e2410182021712090c1210b89042608485c4820f041c2e240db888a036a11fc609070508de1288344810718a404142358c520c92110c27506cd065e00381968427115415b420d84ee0f6a101c6310469078e131855083bb06ac1104133865604ca0e5c6290395070e0d585548383118c10941bd97d60f5a0dcc663124d032e33080ca835b06ac0ee40e984ee03a20b8c27102e105b61b1816c834f11940e041818ae613120bdc5070bfd05660008248828b0b6c2ad4089800e) (q (ReplayFast.packedGroup 6 0x241eb8037000a22cc1aa8098806f00dc19d88a1115a15ac00280a51165026e490851c806f00dc00782db000a22cc0c2885d002e00241eb826906c2255c2078541130a029c05685a9116d00de00483d7006e026c1b08355001e0bb413582db00120f5c053859505420ae41bb812718d6027c0cd8790814f003c17682db002e00241eb834300de10c4635857306ee0c641de81e4814b302c00288b30b662a1a04dc00511660266456818510ba01d618a84e2806f0014459818510ba005c00483d70c36192433085991126098c01b88ad0dca0fc43dc4037801e005c00483d7068601bc44f400f802e00241eb800f006e227c03a4037801e005c00483d7086e003c01b88ad002e00241eb898512ad01d603a8037115a061442e8005116600241eb889d0fba1fa441180a506aa228412d8099115221e4319809a814b003c00b8009086e0f5a04dc45f06da01342b3858f00b20cec1b084a101161fac399873d0e6a10042b987570e221ae423e843f031a09fc62280e7112e323c2134099801e00dc456801700120f5c318840d089a10cc3f580a506c23284101408b86da117c1c4400f8fd2208c007847f015a01d400288b3030a217444e87dd050e1c1c48c895301031ecc615803d8c962a74578814302e5008639e87350e2224a423e812f0501003e00483d700de02b401b88ad030a21740408507004203240678791001e00f419d8355085622842f080990aca0fb4045809b1045022e01b88ad000a22cc04585a9014d026e233804d1a6e0e32007c00907ae008406780c90f2200dc45680810a0e01bc007803d948e178c100400f806e22b400788a10aca00241eb8021019e03243c880810b1e01bc0568075030a217400288b3113a10ac43c8633194215ec1d881c9112624bc3838a1f080a03e2010c037115a0204283800907ae01bc061833b06c210ac01b88ad00120f5c03785390232160441180211142159412d80ad030a217408a803d009a027c04d811106da117c43c83890c661cf41d887111661044600483d711520b4c2c240c3806e22b429a8a470c09020600483d700de00dc45680170f46255c04081d5023e282201ec005116612b401e8822810300241eb806f0101008601b80211159020601b88ad002e00241eb82531046282430f8a4680eb1fa40888005116616e4411856700ea0f0c4ac4075822201d400288b30b72020441185670a7204440618005116616e41dd8037115a005c00483d7096610dc218889f130a2f5c1b085730f4607540178209112617543288bb681030f143db8080822300dc45683e907d6003c45040c3815a1fa441180051166061442e80590fba02043d687b912a61c44140892f0c0e176c55e40a78bb62eda04cc0051166192432885b1112502062dc89ee80eb0efc00288b30b7232c419d818510ba005c0048c2507ad015e1ce839700ae0ffa01bc7e9000a22cc2d9818510ba01643ee882316361de43be89530f66192c2ed859c805f044410380e902160b3a00bc4e30b7e00241eb84791142013400288b3002e22b42d98037005e11dc1f6846d06ee1f7411686fd0f3207bc2fc81c90baa191416040178fd2208c0408075002e1e42040c00907ae11b423c8377005e0bb41de887880eb00bc00483d706c2029c2054017805e0bb416d800907ae11b423c837704d20a841548243002e10441bc8275101500de00483d708f215c4271402f80120f5c03a8476800b00241eb802f006e001403ac47908da05ba002c02f030a2174004800507ad00de00483d7030a21740178477000b001401b88ac805f00241eb82db00ea020427182db030a217403a8123115a00241eb81eb0ada030c45082b3029e224c32b8099032e1c1c017861f080210341bd88a8805f00241eb847905b6061442e8123115a00bc27b89aa8133053c09188ad030a030c12982db03d60acc00483d7114211e42b6815d0e1a247c04c815f0d0102662d48099023614720afc6190c3600ba0aec1850d1221720a7c18510ba030c12982db03d60acc00483d7114211e41bf865f05be08342bb8099081e0a8c1f785fd067202741ba8c7d0622134a061c37d030a217409188ad113a1f7428880c3026a067c00483d7159e190c033806900562df45e289ff0b1215ca09ac4670ada02d40b48bed0b361b7436f84ab0ef61db459e8cf9180501d6091818510ba00241eb82d905ae208c450851100ea026425b840f178a11dc3218acf01871c2414b407580120f5c0c2885d024622b42ae805900ea11dc2a5867b026a2b3c30d8649032e10bc383870d06760f1c4a9891f09da147425c80938bde1a3203ac2d711420b64411800907ae01340c2885d024622b42ae83ed08ce15dc44982630d0e22a403a80ad016a0a5c6428b2c80eb195c1318467009a016414187070e1e1c344a98a1d0e761ad403a8b5701e62b7453181ef087a10a427e81f0807b05a42cd403789c613e40498037122a1dec34484e719960b7c2d4803c8127157c27c809316361df43cd87830e221de44a9878500120f5c02c889d0fba030c01e8253159e0264321854b130a176c4e780ad046a0a0c303868c81870a244fa8892807b13e42af8009007a0f5a049c00907ae16a42db8297007b1a04341861b0c8626aa01bc5db006e16d42d585a904a61efc2bb805909f222743ee88930d12098c32b8b090e0e) (ReplayFast.packedGroup 6 0x544019401f800a075c0c040198246063c25b84fa800b048c00288c5054e21ea009c019065100160c785dd0302030c00f803900a60a7c002822304c6016415387f7054a15b4020806d192e1de43c1824d04ba1e144a9871103962d640098c4500c501b606184f90ada098c2d486810c3601cc3e387bf0e221dec036828280e7030c2d585b50cae060467c8a9c8083063c00f8039054e014c14f82a5018615b42ee839f0446001413180410b520434339840f0a1a05fc503833b0135010601c81af031e007c15382a503d6014c2ee86810c32186c32d865d124601a4020815501a2079c0bf842f07a607841ca838f055101060c7801f00720a9c2ee80530d02248c03482a503d6001415d818102220102036c0ad038901062c686810cb618640d781830bee01d201cc01f031e1774019c88f0d3202ca002c5dd062e226c251865f000a15dc017810d02fe040c085831f01ce04b200fc01f00660a9c48640338186022401986290c96007c18b829f044616cc4f981e3007100ce02080890302192c061801f062e0a7c111805919da16cc2b680e302ae19a40b18771015e02e43d986fd0f7e1df40198abd1716177c3538cf7009607bc07681368083007c0c080c300e60a7c036846708ba16cc153818111a601041f088f680e7005c035406d80e606042548089003e030c14f822300da1f1c3df87110e0200cc11b406d818616cc00f829f04460164039818100da176459e8cb90efa136429e406d803e030c14f8223011206040f185b300b212a424c864b062e07d438b809f014e1d6c677830300da058405b82a711a502de0618181045a211a053c1810952007c04482a703021fdc67c409f91360c140c7829f044601640c0864b0bba0c5c153804109ae0f8447b81d3097e34c467783030262029a039c073011305bc00fc01f0a4e223a00fc89119a2022400f809e805717740bb817d061201ec10281890449007e0c785dd0186078c44d801f039e00ac0bb817d00f60c2410282c70242041c1e8821e8057063c0ea8129011a11e408380670056131c0748434813f09ec18d4089802e2212029c667002e063c47680890379012e12e80f6802f060409f8017030a150c02984a70182118c0b48ae500961b743b587bf15ba10245cb809f00b22d5c2038034813f001c00b80c30302118c09f856d030a150c34a805302d2129c0608ae50ed631dc19586dd15ba25dc2048b9703821efc02c824d074a0f52029c007023e005c1538181027e030c2b68017030a150c02c8463017a1a54195834700a6027c13182830e0e1c3c3868953143a1d4c48f87d716ae2d6456e8b39167a0b8a04fc007023e1a640c7889b0cbe057a029c15d1121005e4478007023e06940c080c3002e2fa4469813f0ada05a405b84a7009623dc447863908c61fdc4628ae50f0e1b743b58025038231dc26f80d9028212e411a83af05ee10040298b0f052a1d5436a8711188a037a029c4630f061e0435c87530ee203c421084df01b2039200bc1810836057409f818f000e047c486888f053e118c1118285018630fc46980171136098c141870f143a2b7402c870712a62d8c3a9856d0d2a014c1a3841d092e2cbc0bb817d00f608ac2e5828e80a7060420d815d027e030c2b6888f08c62434003811f031e01641428c3f0d2a2b9446983470dba1efc56e80171136098c5b18b5705061c3c3868753123e2ce459e828e802f054432f81a9005e071c1388305002e041c04f8501003a01940be805313a905760c080c3027e05740c282510a850576091888f034a31a40c041558b1a12d41bb81fc80ff17342ee81550612019403f815d011a0b0c016821e82af192c06185b30cd21ee43d9871102ad076e046812900d2019c083810b13aa076c00e41a98cbe13420c0c1a90245034e0c080d30ad1080e0b28b6305c507f657d82a881d3186c20780e880a315cc02841f7830a223a0d4c1f7032e088a01cc5db0ef206a44a98039157907de061813f062a063c0fb82a703e107de48681510a920e7a0f8c89102a2223c448854d016713ec57180b283b71984074410189d6040411c41d5913e00bc04684370252019c083833282ff03240bf41d3840a0f2c18780a3058d073e06480cf0f2506361028246827f001c08f818d000e047c1588124827701ec10282c6823b030c27c85db192e1de43be878512a61e6c52a832d027e31c409d89cf06de0fac1f9811c834726142fe81148343001c153811e833f0ac440f419b819e032446582e703460072088c46b06ea04420cbc29f039d063e129815b000e063a0c9c2b1105d063e293811e831b05bc40f411d8e5a1cc40da811d0ca6130c54e418982420b1a0bfc0cf003905be15382a482c724a43bd8a1682bf177433f409182ee02420aec07f168202320aac5cd0bba0c9a0a7c3e3121904be034812a8247001c08fc0091161046e25882568233019404640c381860ed2088c40d14d60f84067865d0a1a0eca017c277005d040e085807f02560c24073c217058d030e5688904814f01ec0be8326814b01a4046409f8a16040c03d409182fa01ea029c05307ee024203ac6810cb6064a037c35700220e6c0118a06806f0bbc54d40178216071a007c0a30a0605542694005847a0012004c00907ae003c01b80051166061442e8017086e01bc2058075115902660678572806f))) (q (q (ReplayFast.packedGroup 6 0x43403788cb00b6067401f405b9136088c44782a500160a1449789190f661c1c4a9871304c6016447688c50fee04f4023805b00ef30ac0b9406f8136057404f40638446017e005804598d223b2021c88f035e04341f7817100c203a44ea403f860a04340d786250202002c12a8043072203dc02f812c802302e4008402d845200b408380d6806f09c4182826d014100c62a48154803f04342378392803b092433f401b808a018a00cc10b0206005e0be8177061204ea009c2970265002e09180130002002c16d80ef021a0ac415386990c8e05b40f283790552032c01b40138016001c153800b01de0b6c0c28543021a004c00b85a90592192c33580190f72165438882a113ea05b444d8185000e150c00c8323063a2ab413085ea803306142a180ef05b6001c158810d09e601cc07580ed03ca00341bb80ad021d005e009800b030a0b6c077810d023e03d409f8031002e06fc0f28191032a05b41bb81170c86103409380e30b3e19942f4848d130a01dc5ff844a802f0ac40034013801603bc16d8007021a004c03a80a70562006400b80e30cc603b419b81e48033061400988910a86226c2d489170f721c440f64017802e0ac416d80ef021a06741068379066a06e419b401780de0574076401381de0b6c0c28007079a150c08680f502a2054c09f814103ca13a42b9816d0c8622440eb80c90861002e462800b024a124c12981348017056c447816f121a06bc0868017121a05bc249888f007e04943258059035e106c086811f02a2234c465804d0032114c22f88f719ba17cc09380130282007400587df113612e449780790e0e254c0494013892604943fb8059021a01ac009889b04c624bc38389190e26254c3d9889f16ae04f448b8c2b009616e40da847f18a2030c2d2819a8033223c092811f11a601340868151119624340b78493007e1fdc02c81af003e05042b9801d0016226c4fa87070e1e24644a98a1d0f66006c0bf801880171894092800b0fee0c140718435196605fc14e847d03922ac200fc88f024a047c469804d021a0544465890d02de124c01f800b0fee0164009889b003e02d423e892f0dba1efc48c87b30035007e086806b0676054400c80ad019224bc00f85210e1d00fe0d7810d0306005e2d48061002e00fa0c1c1250016124c0d7810d023e054446988cb08ce01341f68183028215cc31281d702fe10d4073833b11360e3452d89f48307047c46983ed024a002c086806b06760e3439e87110d12004e086806b00e601b40a888cb035e005c00989d4801309d420680090a9d060603780cf03b1007e0d7810d00d60ccc0af81e1003d00261d980c904420762003c007001105ee136810b025505be2df823b0245001628c800482d72824002416382f600120b0c5e70009057e0d6800482bb06ec0024159836200120abc45b0009055610a800480c30184002415383f200120a8c597000905361138004828b070c00241418356001209fc58b000904de2098004826b0564002413387ba0012098c3cf000904b60a98004812b0254002411f8aa60012000c001000904760d98004822f0514002411182d60012087c82d00090436134800482030b3400240fb9376001207bc307000903d61a1800481e3080400240ef85da0012076c40b000903a61ae800481cf0f7c00240e5829a0012071c1870009023e047800481b3127c00240d196ea0012065c9670009030e4ab80048183083c00240b986be001205bc53f0009017602e8004801f003c5c640b3909a0012057c00f0991029e2608004813f14cc002409b86b20012044c00f069901d625e800480e70d6c002406f86c20012036c52f000901ae29a800480c714dc00240538a120012024c507000901161a8800480830d5400240398b060012019c57f0009007e24285e90589006e5ab8a0b122e314425985ad040606d408b804b166a03d200cc2190bba1734094808d0146019c032841f0702131c13a8100802f103c1f74013800a09a42cb81dd0196061c2b982930c49003e2898005831e048c00288c5001e1a640a8801915c6093c00d80110025003e00288c5030a150c00f88c8800b048c00b803300d600cc09182a7006600e4091829f044600140c080c30fee04d4469800f006600e40f5818f02460104486815104be06043fb8005018605a402288f704ce117425f8049060a197c0e385010a5208c44ea8681021e0ecc2d4806f00a62c6a022c37d0302030c01c856302460a7c11180590872103431c846b023a16a4022889b0d12195c31e8706808300cc091829f003e088a007c12300660a9c3fb80330186063c091829f044600e4002818103ae24340a8813511a6010447b845d097e012432f80450cfe003c0864049806600e4061856d0302048c14f8223000a02d40b480590d12226c383870f0e1a098c52c871312a61dc448f804901fe2d644898b3d01f501160c78576801f0604002818f02460a7c1118039018601042b68151016a05a400b847f0cba003c34085a900c61a2444d870f0e1a098c52c8771123e026c0228913167a04ca031c18f0246054432e86810b52103c28683b7075606040d780c3007209c41f781c7166e13dc241828d0516139c037805381de1e02020c123053e00140c0840d0a2e0f8423580e1034500e60b78122806707dc1118033003e2242019c123031e) (ReplayFast.packedGroup 6 0x96c62c8c5c80131a640aa40058006192c10885b9045e1ed2000c001111e0a94002890d04a600c2002c0030446223c152800711a623143fb800104a6001447682850236119400f889b125e03e409c8241123212bc3df8080800b000c2ed864b000e234c152804d1776016446287f704b6001423e87870e6a1efc34684b907b223dc1b680110a49001600185cd0836001c15281eb04b2234c0268bbb118a1fdc2ee800911ee117c594800b015a03240bf80cf000a050404f833b0042022a005c00b0836231404681db02520194033889b1196004c4ea858f074e031a009c109020a0ecc0af807a801317740038008802309740628179036d002e05c805d014a03241d440098006096c234840d02d617f427280b703be132c0a583690c22108a000c009000e234c111800b0002059c009400b8012001c4698461121a129453d82228013002409281eb055e04d2004c8ed0006001c2f6825917be223c111890d11a6049400880030bb6192c00388d307da003c66388f701b6002c00440118a1e1b745f6400982fe0022005c053028201b2004c0030c72103412d818103b2131c03984a100120384575800b091e02aa007c5bb176d001e00780070d3205541298527001f003c003815b0061003e0388011001e005c47b8223006a23b200bc0070002004e1248013111d003e0088439111e088c15288ed050a005c00c8003094e05a423188c50fee020c1f586db0e961da4007802501621c9c5cb86d301bd00662538463028d005e00380010492004e3408157054900460018007062e223c06087f7118a23dc11182a5097e11740088169016a004c27080830e0e1e32009c0030ace117425f85db0ed21dd44a9857503a21ae44fb8bb9039a03740b286570749004615282530025001e0038011002e00cc2a6804f05620a9c07282ad0a862244442895f08b2221a00bc90d00e2000c00b8007062e18a432580190fee231411188ed0be2282c3d687b90f0a254c3888af1153a04940a18567007e113c05f860b0e2a044c1814019802e001c25888ec802f004400c8475002e034c129816080330aac00bc0030182099c0088125000e11d408e8041026e03ec208811500460e641fa81df04a6058a008c01707c6004200bc0110292001c0088019054e005a00cc00300b212b400c836b04ce29ac29380ad141633fc3dc87870e220a04305856717950066158808e802324340088007031623da008c90d00e2004402282228023001c53580ad1632088a003c00700220a9c44882a705620064129881e8033153415382b101ca0ab42a1881f0fae21ec44280bd007e01fc44d4011800e0ab4008401798d22212008c00707c6000c00880070a86005c13380190006192c2ed85bb0cd61eb44a98bb918d2239a00cc033008211e404780d100ae025402a83ab075a014200bc2b1002e094c2a18c69105d005e02080ea8023001c1538891000e150c00882a70006001c04880190bba0ac4021889b0056005c10280a7021604840a6829903d2006a008c007054e001c00c854300220bd4014831d016500a6001864b15e2221444387bf123a2982008c0070a86006401c8043113607ac023800700321774019803b022200a400880d70a0a041c09740298052198c04e403b823204a404681070216019c002814500761102023c0070bba34ca021ca93110900e600382a7033e001a00cc033008211e401c808f0032015a01cc003008203ac1334007832e001c486815b044623143fb803911da0a14092831b003e226c01fc92f12321ecc1318059175a133424e84af0e26254c09e8076803f0c1400f4039808211d40b08437013210ba003c197000e243463482228053042c136817b005204a200bc26d002d006e0be809106120632003c00711d900660ac803900ea006a003c0710bda00fc4868223054a001c1298018800f001c0bf8a6b0082010c2e7889a800f05fc020800680870c1421a80e70c2a000c13681c70146066201fc5ed0569006602980410bba0504078806b081e16a400c8435113602b403c400b8c3218840248084800f10d430a84350ab2187c30d840f0ae605440b180750109000e001800b000d007600086990039002e001800b0d32055401bc2530a4d00d60b48212805b094c0c9400b80160684001400b8016048c15680028017000c0058007005a15341588130805b000c2a185c300162212001c49300e2056c249813502b6000c249400d8ca2098c02c84cd0e26254c4fa813d057e1a3c3ad891909121ecc5df4003911e0a9400188d3009a002c476846504460a1418b800d121a192c01682f5060a107c44d807d04c62d7c13e87070e1e1c4c50e8753057a0afc05480f3010e025c01b84b10a3603340d3803503f60cba01bc0fd02e900b600188d3001623b42328223121a257c486800b11da000c46984650446223c1528285001a016446287f7003e226c1318b5f0e0e1c3c48c871312a628743a987b30152021c5d680ff122e12bc2d681b50095007e2e685dd006e140403089d500d204ac01681da801b088c02f890c8007243401f8223001a186c021889b0446002c142892f12321ecc38787530e0e254c328826300c604041be805911da23144f785ad0b72007c02380d503fe23dc39484030e9a1e840448003015d00fe486803f044600360058285001900fe44784930202)) (q (ReplayFast.packedGroup 3 0x21ec44284cd12a62ccc278400b8002153403f40098a4e0002003c003000200142a6847700120ac415380110a86001c12d81f1000611dc2b28059103e01344a287d710f6221c23e836d08be1e1c39a87bf018a2ca460a83e90079002600385cd0bba13c427a8015011a04ac06480cf03e6139406c802e800b0014008800b0002150c004816700590026001800107da159400483e3003a0002004c0030bb6192c00740058002004400582a7000a00040048890800b000c23380010a8615941f685db00b2192c00282b1103e0134442826f094a19c44b685ad0fae33e2008c001054e001c43f400b80020a9c0018001000e) (ReplayFast.packedGroup 2 0x48c0cb8003006e0002001c001000a00c41f180010a86001c001801102360fea001c0050062053c00180010a86001415380070bb6004402c864b0012003c3eb887b110a221c0058465017a02ec201825d16522c9c013800d175a13fc17f84af05c5003e001864b0002150c002854d054e173400384710fae))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  intro h12 h18 h24 h27 h30 h56 h58 h60 h63 h64 h92 h110 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u88 := (R u24 Z1182 24)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3962,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1046 u5 5),Z2064,(R u57 Z2922 57)⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R Z4039 u27 27),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u37 Z2278 37),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z626,Z4151,Z626,Z626⟩,(R u63 Z1569 63),(R u57 Z2503 57),Z3515⟩,⟨Z800,Z1831,Z2688,Z3782⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3983,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1124 u88 88),(R Z2140 u58 58),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z422 65),Z4067,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u92 Z1422 92),Z2339,(R (R Z3314 u120 120) u127 127)⟩,⟨Z680,(R u92 Z1644 92),Z2574,Z3618⟩,⟨(R u65 Z856 65),Z1870,(R u101 Z2742 101),Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4001,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1172 71),Z2193,(R u92 Z3096 92)⟩,⟨⟨Z459,Z4093,Z459,Z459⟩,(R Z1472 u30 30),Z2389,Z3373⟩,⟨(R u7 Z723 7),Z1726,Z2619,Z3665⟩,⟨Z912,(R u37 Z1913 37),Z2773,Z3883⟩⟩,⟨⟨⟨Z264,Z4021,Z264,Z264⟩,Z1235,Z2234,(R u121 Z3149 121)⟩,⟨⟨Z535,(R Z4126 u60 60),Z535,Z535⟩,Z1536,(R Z2460 u64 64),Z3436⟩,⟨(R u12 Z765 12),Z1758,Z2650,Z3746⟩,⟨Z958,(R u101 (R u71 Z1999 71) 101),(R u63 Z2817 63),Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3968,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1056,(R u57 Z2076 57),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z364 71),(R Z4043 u27 27),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1322,(R u37 Z2291 37),(R u63 Z3230 63)⟩,⟨⟨Z632,(R Z4159 u60 60),Z632,Z632⟩,Z1582,(R u121 Z2523 121),Z3564⟩,⟨(R Z809 u76 76),Z1842,(R Z2696 u120 120),Z3787⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3987,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1128 u88 88),Z2145,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u65 Z431 65),Z4071,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u92 Z1429 92),Z2343,Z3321⟩,⟨(R Z701 u110 110),Z1659,Z2583,Z3635⟩,⟨Z895,(R u101 Z1890 101),Z2753,Z3866⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4005,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u24 Z1184 24),Z2218,Z3105⟩,⟨⟨Z473,Z4099,Z473,Z473⟩,Z1495,Z2404,Z3386⟩,⟨(R u71 Z739 71),Z1732,Z2625,Z3677⟩,⟨Z917,(R u101 Z1934 101),Z2796,Z3898⟩⟩,⟨⟨⟨Z293,Z4025,Z293,Z293⟩,(R u121 Z1265 121),Z2250,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u12 Z547 12),Z4133,(R u12 Z547 12),(R u12 Z547 12)⟩,Z1542,Z2478,Z3443⟩,⟨(R u12 Z771 12),Z1763,Z2657,Z3758⟩,⟨Z967,(R u56 Z2023 56),(R (R Z2856 u120 120) u127 127),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3973,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1072 u69 69),(R u121 Z2100 121),(R u121 Z2935 121)⟩,⟨⟨(R Z386 u88 88),(R Z4048 u27 27),(R Z386 u88 88),(R Z386 u88 88)⟩,(R Z1339 u122 122),(R u101 Z2320 101),(R (R u63 Z3234 63) u64 64)⟩,⟨(R Z647 u69 69),Z1591,Z2537,Z3570⟩,⟨(R u65 Z840 65),Z1850,(R u37 Z2710 37),Z3801⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u24 (R u7 Z1137 7) 24),(R (R Z2166 u110 110) u122 122),(R u121 Z3028 121)⟩,⟨⟨(R u12 Z444 12),(R Z4076 u60 60),(R u12 Z444 12),(R u12 Z444 12)⟩,(R u92 Z1438 92),Z2348,Z3328⟩,⟨Z705,(R u37 (R u1 Z1678 1) 37),Z2590,Z3651⟩,⟨Z903,(R u101 Z1896 101),Z2762,Z3875⟩⟩,⟨⟨⟨Z179,Z4009,Z179,Z179⟩,(R u24 Z1193 24),Z2222,(R u57 Z3112 57)⟩,⟨⟨Z485,Z4108,Z485,Z485⟩,Z1499,(R Z2432 u127 127),Z3415⟩,⟨(R u71 Z746 71),Z1750,Z2641,Z3712⟩,⟨(R Z943 u27 27),(R u101 Z1941 101),(R Z2802 u120 120),Z3902⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4029,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1274 121),Z2255,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4140,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,Z1546,(R Z2484 u110 110),Z3456⟩,⟨(R u12 Z776 12),Z1788,(R u56 Z2666 56),Z3762⟩,⟨(R u92 Z998 92),(R u56 Z2030 56),(R u56 (R u24 Z2866 24) 56),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3978,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1119,Z2112,(R u121 Z2939 121)⟩,⟨⟨Z410,Z4056,Z410,Z410⟩,(R u92 Z1373 92),Z2332,Z3303⟩,⟨(R Z673 u30 30),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2563 u18 18) u58 58),Z3613⟩,⟨(R u65 Z849 65),Z1866,(R u101 Z2734 101),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3996 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1149 7),Z2170,(R u121 Z3041 121)⟩,⟨⟨(R u12 Z454 12),Z4086,(R u12 Z454 12),(R u12 Z454 12)⟩,(R u92 (R Z1446 u76 76) 92),Z2382,Z3339⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1704 65) 101),Z2594,Z3656⟩,⟨Z908,(R u101 (R Z1904 u69 69) 101),(R u56 Z2767 56),Z3879⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4014 u60 60),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u24 Z1199 24),(R u12 Z2227 12),(R u57 Z3123 57)⟩,⟨⟨Z493,Z4115,Z493,Z493⟩,Z1531,Z2437,Z3427⟩,⟨Z754,Z1754,Z2645,Z3718⟩,⟨Z950,(R u37 (R u7 Z1973 7) 37),(R u63 (R u56 Z2808 56) 63),(R Z3906 u27 27)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4035 u27 27),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1280 121),Z2263,Z3199⟩,⟨⟨Z599,Z4145,Z599,Z599⟩,(R u63 Z1557 63),(R u57 Z2490 57),Z3501⟩,⟨Z788,Z1814,Z2681,Z3775⟩,⟨Z1023,Z2055,(R (R u56 Z2880 56) u64 64),(R Z3934 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3963 u27 27),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1050,(R u57 Z2067 57),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z343 7),(R Z4040 u27 27),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1312 u18 18) u28 28) u58 58),(R u37 Z2281 37),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z628,Z4153,Z628,Z628⟩,(R Z1574 u27 27),Z2511,Z3519⟩,⟨Z804,Z1837,Z2689,Z3783⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3984,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1125 u88 88),(R Z2141 u58 58),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z424 65),Z4068,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u92 Z1424 92),Z2340,(R (R Z3315 u120 120) u127 127)⟩,⟨Z683,(R u92 Z1645 92),Z2577,Z3619⟩,⟨Z859,(R u37 Z1876 37),(R u101 Z2745 101),Z3837⟩⟩,⟨⟨⟨Z141,Z4002,Z141,Z141⟩,(R u71 Z1174 71),Z2194,(R u92 Z3097 92)⟩,⟨⟨Z460,Z4094,Z460,Z460⟩,Z1487,(R u63 Z2392 63),Z3382⟩,⟨(R u7 Z725 7),Z1727,Z2620,Z3666⟩,⟨Z913,(R u37 Z1914 37),Z2784,Z3884⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4022,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1242 57),(R u12 Z2236 12),(R u121 Z3150 121)⟩,⟨⟨Z538,(R Z4127 u60 60),Z538,Z538⟩,Z1539,(R Z2461 u64 64),Z3437⟩,⟨Z768,Z1760,Z2651,Z3752⟩,⟨Z961,(R u101 (R u71 Z2000 71) 101),(R u63 Z2821 63),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3970,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1058,(R u57 Z2080 57),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z365 71),(R Z4044 u27 27),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 Z1325 92),(R u101 Z2313 101),(R u63 Z3231 63)⟩,⟨⟨Z635,Z4160,Z635,Z635⟩,Z1584,(R u121 Z2525 121),Z3566⟩,⟨(R Z810 u76 76),Z1843,(R Z2698 u120 120),Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3988,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,Z2152,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z436,Z4072,Z436,Z436⟩,(R u92 Z1431 92),Z2344,Z3322⟩,⟨(R Z702 u110 110),(R u37 (R u1 Z1666 1) 37),Z2586,Z3641⟩,⟨Z897,(R u101 Z1891 101),(R u56 Z2754 56),Z3868⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4006,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u24 Z1187 24),Z2219,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z476,Z4105,Z476,Z476⟩,Z1496,Z2409,Z3388⟩,⟨(R u71 Z740 71),Z1734,Z2630,Z3707⟩,⟨Z921,(R u101 Z1935 101),Z2797,Z3899⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4026,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1268 121),Z2251,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u12 Z551 12),Z4134,(R u12 Z551 12),(R u12 Z551 12)⟩,Z1543,Z2480,Z3449⟩,⟨Z772,Z1765,(R u56 Z2659 56),Z3759⟩,⟨Z970,(R u56 Z2025 56),(R (R Z2857 u120 120) u127 127),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1075 u69 69),(R u121 Z2102 121),(R u121 Z2936 121)⟩,⟨⟨Z387,Z4050,Z387,Z387⟩,(R u92 Z1369 92),(R u101 Z2322 101),(R (R u63 Z3235 63) u64 64)⟩,⟨(R Z651 u69 69),(R Z1603 u127 127),Z2541,Z3589⟩,⟨(R u65 Z843 65),Z1856,Z2722,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3992,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u24 (R u7 Z1139 7) 24),(R Z2167 u122 122),(R u121 Z3029 121)⟩,⟨⟨Z450,Z4077,Z450,Z450⟩,(R u92 (R Z1441 u76 76) 92),Z2349,Z3333⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1692 65) 101),(R Z2591 u122 122),Z3652⟩,⟨Z905,(R u101 Z1898 101),(R u56 Z2764 56),Z3876⟩⟩,⟨⟨⟨Z180,Z4010,Z180,Z180⟩,(R u56 (R u24 Z1195 24) 56),Z2223,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z486,(R Z4111 u60 60),Z486,Z486⟩,Z1528,(R Z2433 u127 127),Z3422⟩,⟨(R u71 Z748 71),Z1751,Z2642,Z3713⟩,⟨Z944,(R Z1957 u110 110),(R Z2803 u120 120),Z3903⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4031 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1276 121),Z2257,Z3186⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4141,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,Z1547,(R Z2485 u110 110),Z3469⟩,⟨(R u12 Z777 12),Z1791,Z2675,Z3763⟩,⟨(R u92 Z1010 92),(R u56 Z2031 56),(R u56 (R u24 Z2869 24) 56),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3980,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1120,Z2117,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z415 65),(R Z4062 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u92 Z1375 92),Z2333,Z3306⟩,⟨(R Z675 u30 30),(R u92 Z1638 92),(R (R Z2565 u18 18) u58 58),Z3614⟩,⟨(R u65 Z851 65),Z1867,(R u101 Z2736 101),Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3997,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1167 71),Z2175,(R u92 Z3085 92)⟩,⟨⟨(R u12 Z455 12),Z4088,(R u12 Z455 12),(R u12 Z455 12)⟩,Z1447,Z2383,Z3341⟩,⟨(R u7 Z719 7),Z1712,Z2615,Z3658⟩,⟨Z909,Z1905,(R u56 Z2768 56),Z3880⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4017 u27 27),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u56 (R u24 Z1200 24) 56),Z2228,(R u121 Z3136 121)⟩,⟨⟨(R u12 Z497 12),Z4118,(R u12 Z497 12),(R u12 Z497 12)⟩,Z1533,Z2439,Z3432⟩,⟨Z758,Z1755,Z2646,Z3719⟩,⟨Z952,(R u37 (R u7 Z1974 7) 37),(R u63 (R u56 Z2811 56) 63),Z3908⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4036 u27 27),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1288,Z2266,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z609,Z4147,Z609,Z609⟩,(R u63 Z1562 63),(R u57 Z2493 57),Z3505⟩,⟨Z794,Z1817,Z2682,Z3776⟩,⟨Z1034,(R Z2058 u120 120),(R u57 Z2919 57),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3965,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1051,(R u57 Z2070 57),(R u57 Z2924 57)⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R Z4041 u27 27),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,(R (R (R Z1313 u18 18) u30 30) u58 58),(R u37 Z2285 37),(R u63 Z3228 63)⟩,⟨⟨Z629,(R Z4155 u60 60),Z629,Z629⟩,Z1580,(R u121 Z2516 121),Z3521⟩,⟨(R Z805 u76 76),Z1839,Z2693,Z3784⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3985,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1126 u88 88),(R Z2142 u58 58),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z427 65),Z4069,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u92 Z1425 92),Z2341,Z3317⟩,⟨Z690,(R u92 Z1651 92),Z2579,Z3620⟩,⟨Z891,(R u37 (R Z1888 u5 5) 37),(R u101 Z2746 101),Z3854⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4003,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u71 Z1175 71),Z2195,(R u92 Z3098 92)⟩,⟨⟨Z465,(R Z4097 u60 60),Z465,Z465⟩,Z1493,(R u63 Z2394 63),Z3384⟩,⟨(R u71 Z733 71),Z1728,Z2623,Z3668⟩,⟨Z914,Z1931,Z2786,Z3885⟩⟩,⟨⟨⟨Z287,Z4023,Z287,Z287⟩,(R u57 Z1244 57),(R u12 Z2238 12),(R Z3155 u127 127)⟩,⟨⟨(R Z540 u76 76),Z4128,(R Z540 u76 76),(R Z540 u76 76)⟩,Z1540,Z2467,Z3439⟩,⟨(R u12 Z769 12),Z1761,(R u56 Z2653 56),Z3756⟩,⟨Z964,Z2011,Z2845,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3971,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1064,(R u121 Z2093 121),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z367 71),(R Z4045 u27 27),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u92 Z1326 92),(R u101 Z2316 101),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z641,(R Z4165 u60 60),Z641,Z641⟩,Z1585,(R u121 Z2529 121),Z3568⟩,⟨Z811,Z1844,(R Z2699 u120 120),Z3791⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3989,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u24 (R u7 Z1132 7) 24),Z2158,(R u57 Z3013 57)⟩,⟨⟨Z440,Z4073,Z440,Z440⟩,(R u92 Z1433 92),Z2345,Z3324⟩,⟨(R Z703 u110 110),(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z3644⟩,⟨Z899,(R u101 Z1892 101),(R u56 Z2755 56),Z3873⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4007,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u56 (R u24 Z1189 24) 56),Z2220,(R u57 Z3110 57)⟩,⟨⟨Z483,Z4106,Z483,Z483⟩,Z1497,Z2412,Z3390⟩,⟨(R u71 Z742 71),Z1735,Z2636,Z3708⟩,⟨Z924,(R u101 Z1937 101),Z2798,Z3900⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4027,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u121 Z1270 121),Z2252,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u12 Z561 12),(R Z4137 u60 60),(R u12 Z561 12),(R u12 Z561 12)⟩,Z1544,(R Z2482 u110 110),Z3452⟩,⟨Z774,Z1773,(R u56 Z2660 56),Z3760⟩,⟨(R u24 Z976 24),(R u56 Z2028 56),(R u56 Z2862 56),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3975,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R u121 Z2106 121),(R u121 Z2937 121)⟩,⟨⟨(R u1 Z389 1),Z4052,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u92 Z1370 92),(R Z2325 u110 110),(R (R u63 Z3236 63) u64 64)⟩,⟨Z652,(R Z1604 u127 127),Z2547,Z3609⟩,⟨(R u65 Z845 65),Z1861,(R u101 Z2729 101),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3993,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1145 7),(R (R Z2168 u110 110) u122 122),(R u121 Z3039 121)⟩,⟨⟨(R u12 Z452 12),Z4080,(R u12 Z452 12),(R u12 Z452 12)⟩,(R u92 (R Z1444 u76 76) 92),Z2351,Z3335⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1698 65) 101),(R Z2592 u122 122),Z3653⟩,⟨Z906,(R u101 Z1899 101),(R u56 Z2765 56),Z3877⟩⟩,⟨⟨⟨Z183,Z4011,Z183,Z183⟩,(R u24 Z1196 24),Z2224,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z487 u76 76),Z4112,(R Z487 u76 76),(R Z487 u76 76)⟩,Z1529,(R Z2434 u127 127),Z3424⟩,⟨(R u71 Z749 71),Z1752,Z2643,Z3715⟩,⟨Z945,(R u37 (R u7 Z1962 7) 37),Z2806,Z3904⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4032,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1277 121),Z2260,Z3188⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4142,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,Z1553,(R Z2487 u110 110),Z3475⟩,⟨Z782,Z1799,Z2676,Z3764⟩,⟨(R u92 Z1011 92),Z2048,(R u56 Z2871 56),Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3981,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1121,Z2122,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z418 65),Z4065,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1393,Z2335,Z3309⟩,⟨(R Z678 u30 30),(R u92 Z1639 92),(R (R Z2567 u18 18) u58 58),Z3615⟩,⟨(R u65 Z853 65),Z1868,(R u101 Z2738 101),Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3999,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1169 71),Z2185,(R u92 Z3088 92)⟩,⟨⟨(R u12 Z456 12),Z4091,(R u12 Z456 12),(R u12 Z456 12)⟩,(R Z1469 u30 30),(R u63 Z2385 63),Z3351⟩,⟨(R u7 Z720 7),Z1723,Z2616,Z3660⟩,⟨Z910,(R u37 Z1907 37),Z2770,Z3881⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4019,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u56 (R u24 Z1201 24) 56),(R u12 Z2230 12),(R u121 Z3137 121)⟩,⟨⟨(R u12 Z500 12),Z4120,(R u12 Z500 12),(R u12 Z500 12)⟩,Z1534,(R Z2456 u64 64),Z3433⟩,⟨Z761,Z1756,Z2647,Z3722⟩,⟨Z954,(R u101 (R u71 Z1988 71) 101),(R u56 Z2813 56),Z3909⟩⟩,⟨⟨⟨Z334,(R Z4037 u27 27),Z334,Z334⟩,(R (R (R Z1309 u18 18) u28 28) u30 30),(R Z2274 u76 76),(R Z3206 u122 122)⟩,⟨⟨(R Z621 u5 5),Z4148,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u63 Z1563 63),(R u57 Z2497 57),Z3509⟩,⟨Z798,Z1818,Z2683,Z3778⟩,⟨Z1041,(R Z2060 u120 120),(R u57 Z2920 57),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3967,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1054,(R u57 Z2074 57),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z362 71),(R Z4042 u27 27),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),(R u37 Z2287 37),(R u63 Z3229 63)⟩,⟨⟨Z631,Z4156,Z631,Z631⟩,Z1581,(R u121 Z2519 121),Z3563⟩,⟨(R Z807 u76 76),Z1841,(R Z2695 u120 120),Z3786⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3986,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1127,(R Z2143 u58 58),Z2999⟩,⟨⟨(R u65 Z428 65),Z4070,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u92 Z1427 92),Z2342,Z3319⟩,⟨Z695,(R Z1656 u88 88),Z2580,Z3632⟩,⟨Z894,(R u101 Z1889 101),Z2748,Z3861⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4004,(R u12 Z156 12),(R u12 Z156 12)⟩,(R Z1177 u88 88),Z2217,(R Z3099 u122 122)⟩,⟨⟨Z472,(R Z4098 u60 60),Z472,Z472⟩,Z1494,(R u63 Z2401 63),Z3385⟩,⟨(R u71 Z736 71),Z1729,Z2624,Z3670⟩,⟨Z916,(R u101 Z1932 101),Z2788,Z3886⟩⟩,⟨⟨⟨Z290,Z4024,Z290,Z290⟩,(R u57 Z1245 57),(R u12 Z2241 12),Z3158⟩,⟨⟨(R Z541 u76 76),Z4132,(R Z541 u76 76),(R Z541 u76 76)⟩,Z1541,Z2469,Z3441⟩,⟨(R u12 Z770 12),Z1762,(R u56 Z2654 56),Z3757⟩,⟨Z966,Z2022,(R (R Z2853 u120 120) u127 127),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3972,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1067,(R u121 Z2096 121),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z369 71),(R (R Z4047 u27 27) u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u92 Z1328 92),(R u101 Z2317 101),(R (R u63 Z3233 63) u64 64)⟩,⟨Z644,Z1590,(R u121 Z2532 121),Z3569⟩,⟨(R u1 Z823 1),Z1849,Z2700,Z3792⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u24 (R u7 Z1135 7) 24),(R (R Z2164 u110 110) u122 122),(R u121 Z3027 121)⟩,⟨⟨(R u12 Z443 12),Z4074,(R u12 Z443 12),(R u12 Z443 12)⟩,(R u92 Z1435 92),Z2346,Z3327⟩,⟨(R Z704 u110 110),(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z3645⟩,⟨Z902,(R u101 Z1895 101),Z2758,Z3874⟩⟩,⟨⟨⟨Z164,Z4008,Z164,Z164⟩,(R u56 (R u24 Z1191 24) 56),Z2221,(R u57 Z3111 57)⟩,⟨⟨Z484,Z4107,Z484,Z484⟩,Z1498,Z2415,Z3408⟩,⟨(R u71 Z745 71),Z1749,Z2639,Z3710⟩,⟨(R Z938 u27 27),(R u101 Z1938 101),Z2799,Z3901⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4028,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1271 121),Z2254,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R (R u12 Z567 12) u28 28),Z4138,(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,Z1545,(R Z2483 u110 110),Z3454⟩,⟨(R u12 Z775 12),Z1787,Z2663,Z3761⟩,⟨(R (R Z994 u18 18) u28 28),Z2029,(R u56 (R u24 Z2863 24) 56),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3977 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1112,(R u121 Z2109 121),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z398 1),Z4055,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 Z1372 92),Z2330,Z3302⟩,⟨Z665,Z1606,(R Z2562 u58 58),Z3610⟩,⟨(R u65 Z847 65),Z1865,(R u101 Z2732 101),Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3994,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1146 7),(R (R Z2169 u110 110) u122 122),(R u121 Z3040 121)⟩,⟨⟨(R u12 Z453 12),Z4085,(R u12 Z453 12),(R u12 Z453 12)⟩,(R u92 (R Z1445 u76 76) 92),Z2354,Z3337⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1703 65) 101),(R Z2593 u122 122),Z3654⟩,⟨Z907,(R u101 Z1901 101),(R u56 Z2766 56),Z3878⟩⟩,⟨⟨⟨Z186,Z4012,Z186,Z186⟩,(R u56 (R u24 Z1197 24) 56),Z2225,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z490 u76 76),Z4114,(R Z490 u76 76),(R Z490 u76 76)⟩,Z1530,Z2435,Z3425⟩,⟨(R u71 Z751 71),Z1753,Z2644,Z3716⟩,⟨Z947,(R u37 (R u7 Z1971 7) 37),(R u56 Z2807 56),(R Z3905 u27 27)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4034 u27 27),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1279 121),Z2261,Z3193⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4144 u60 60),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,Z1556,Z2488,Z3500⟩,⟨Z787,Z1813,Z2677,Z3773⟩,⟨(R Z1019 u88 88),Z2050,(R u56 (R u24 Z2875 24) 56),(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3982 u27 27),Z35,Z35⟩,(R Z1123 u88 88),Z2135,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z421 65),Z4066,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u92 Z1421 92),Z2336,(R (R Z3311 u120 120) u127 127)⟩,⟨Z679,Z1642,Z2568,Z3616⟩,⟨(R u65 Z854 65),Z1869,(R u101 Z2740 101),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4000 u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1171 71),Z2191,Z3095⟩,⟨⟨Z457,Z4092,Z457,Z457⟩,(R Z1470 u30 30),(R u63 Z2388 63),Z3353⟩,⟨(R u7 Z722 7),Z1724,Z2618,Z3663⟩,⟨Z911,(R u37 Z1910 37),Z2771,Z3882⟩⟩,⟨⟨⟨Z247,Z4020,Z247,Z247⟩,(R u56 (R u24 Z1202 24) 56),(R u12 Z2232 12),(R u121 Z3138 121)⟩,⟨⟨(R Z519 u27 27),Z4122,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1535,(R Z2458 u64 64),Z3434⟩,⟨(R u12 Z764 12),Z1757,(R u56 Z2648 56),Z3724⟩,⟨Z956,(R u101 (R u71 Z1997 71) 101),(R u63 (R u56 Z2815 56) 63),Z3910⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4038 u27 27),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),Z2276,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R Z625 u5 5),(R Z4150 u60 60),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u63 Z1568 63),(R u57 Z2499 57),Z3512⟩,⟨Z799,Z1825,Z2687,Z3780⟩,⟨(R Z1044 u5 5),(R Z2061 u120 120),(R u57 Z2921 57),Z3961⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
