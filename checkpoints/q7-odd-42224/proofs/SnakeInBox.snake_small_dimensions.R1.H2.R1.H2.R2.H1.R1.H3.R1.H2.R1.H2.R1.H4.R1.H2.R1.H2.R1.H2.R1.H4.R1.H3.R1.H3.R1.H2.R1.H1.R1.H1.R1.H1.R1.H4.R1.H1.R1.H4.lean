import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2403052 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 549473243359494170) (lf 68726792478821) (lf 125356808634426)) (node (lf 12282159251) (lf 6778626117) (lf 1859795) (lf 12282159251)) (node (lf 123705863905425) (lf 1777753) (lf 3260687) (lf 123705863905425)) (node (lf 11879702695) (lf 436900846807679008) (lf 10201096216) (lf 11879702695))) (node (node (lf 1677860873) (lf 138550948757660) (lf 132507057823949) (lf 14227767363)) (node (lf 32437539397651) (lf 1794255) (lf 966744) (lf 32437539397651)) (node (lf 11544101026) (lf 6376104027) (lf 3162443) (lf 11544101026)) (node (lf 35737416572945) (lf 15772442787) (lf 123155772080156) (lf 35737416572945))) (node (node (lf 927837191354318982) (lf 106115691405487) (lf 140203907735727) (lf 15033172047)) (node (lf 6375596059) (lf 1712335) (lf 17114816699) (lf 6375596059)) (node (lf 127005875364007) (lf 68725987057693) (lf 3219847) (lf 127005875364007)) (node (lf 132503030800529) (lf 1071984270166999238) (lf 126455112319016) (lf 132503030800529))) (node (node (lf 12013756563) (lf 1581121) (lf 1085498367650955440) (lf 139652204838996)) (node (lf 35736342732817) (lf 1794259) (lf 140204578693311) (lf 35736342732817)) (node (lf 58827831877675) (lf 8265136760400524181660) (lf 15033491552) (lf 58827831877675)) (node (lf 105015777091763) (lf 7584161833) (lf 12214362166) (lf 105015777091763)))) (node (node (node (lf 1597587) (lf 9224227823600260169882) (lf 68727060930637) (lf 139650460008506)) (node (lf 48930482233367) (lf 125908377247941) (lf 16980549861) (lf 48930482233367)) (node (lf 1335331) (lf 729173) (lf 3227927) (lf 1335331)) (node (lf 16040452267) (lf 1013431976714764496) (lf 123155503644696) (lf 16040452267))) (node (node (lf 83572548509830) (lf 35738356244527) (lf 132507057627309) (lf 15301640259)) (node (lf 120409073901723) (lf 1925339) (lf 8523849851) (lf 120409073901723)) (node (lf 30239321546787) (lf 14832853203) (lf 3342667) (lf 30239321546787)) (node (lf 106114751783085) (lf 59380608049250) (lf 139648446742556) (lf 106114751783085))) (node (node (lf 14026940553) (lf 106115691372703) (lf 9372026984762365821102) (lf 15436734566)) (node (lf 10805829783) (lf 7584096337) (lf 8389607532) (lf 10805829783)) (node (lf 26391030841352) (lf 123709890978005) (lf 11274616839) (lf 26391030841352)) (node (lf 483379) (lf 1071983720075411622) (lf 100067101294636) (lf 483379))) (node (node (lf 14295474329) (lf 35738289045536) (lf 974931) (lf 138553498501216)) (node (lf 87046201075363972919787536) (lf 50583441154130) (lf 140204511576254) (lf 87046201075363972919787536)) (node (lf 1053937981860438178) (lf 12913153249393756454942) (lf 15436144742) (lf 1053937981860438178)) (node (lf 7010591510958326464662) (lf 132506789404841) (lf 116560447045686) (lf 7010591510958326464662)))) (node (node (node (lf 188423) (lf 12550774941) (lf 68726792233005) (lf 116561118134336)) (node (lf 10805780631) (lf 5973254153) (lf 974951) (lf 10805780631)) (node (lf 1466531) (lf 6510288921) (lf 3178785) (lf 1466531)) (node (lf 35737416622125) (lf 1013430876934635680) (lf 138548666662936) (lf 35737416622125))) (node (node (lf 112161730035853) (lf 35738356211743) (lf 9298226494919463764140) (lf 16107044931)) (node (lf 50579682598938) (lf 14027432133) (lf 8523833403) (lf 50579682598938)) (node (lf 88859811120685952352403462) (lf 9224371956933029675162) (lf 3318163) (lf 88859811120685952352403462)) (node (lf 132504104607919) (lf 15906676963) (lf 105564391079976) (lf 132504104607919))) (node (node (lf 7674638256168252833928) (lf 140200551866551) (lf 62129722695729) (lf 16913129596)) (node (lf 12819095707) (lf 132506252353681) (lf 16980599021) (lf 12819095707)) (node (lf 11879653543) (lf 123709890928845) (lf 12214919222) (lf 11879653543)) (node (lf 12282388643) (lf 860263) (lf 123156845821996) (lf 12282388643))) (node (node (lf 1237015) (lf 869299194036617376) (lf 811091) (lf 138553766936676)) (node (lf 123705863954585) (lf 14564368581) (lf 3195139) (lf 123705863954585)) (node (lf 3288719399) (lf 17114603743) (lf 17046683655) (lf 3288719399)) (node (lf 855785096552431766) (lf 7449976939) (lf 131953610063926) (lf 855785096552431766)))) (node (node (node (lf 1368199) (lf 16980123821) (lf 139104396091627) (lf 131954281152576)) (node (lf 14563942553) (lf 1695949) (lf 7986798647) (lf 14563942553)) (node (lf 11611218083) (lf 14564368537) (lf 3326247) (lf 11611218083)) (node (lf 26941055115281) (lf 15772459235) (lf 105563585773596) (lf 26941055115281))) (node (node (lf 1433745) (lf 69823216705583) (lf 132507192090855) (lf 17046683715)) (node (lf 1810589) (lf 15906480325) (lf 16980599003) (lf 1810589)) (node (lf 100617059377319) (lf 51133398294557) (lf 3285391) (lf 100617059377319)) (node (lf 132504104607917) (lf 61029942616103) (lf 13892911144) (lf 132504104607917))) (node (node (lf 1466515) (lf 140200551833759) (lf 1085498367919587536) (lf 125358553464916)) (node (lf 35736342749213) (lf 12470404363979179180050) (lf 2089087) (lf 35736342749213)) (node (lf 8560118009301034123400) (lf 139103322218653) (lf 1695879) (lf 8560118009301034123400)) (node (lf 837769598262853778) (lf 860261) (lf 138550008840236) (lf 837769598262853778))) (node (node (lf 10268893331) (lf 1630403) (lf 2007219) (lf 139653412798566)) (node (lf 106113677893777) (lf 122060287918230) (lf 3350935) (lf 106113677893777)) (node (lf 7449468971) (lf 17114587295) (lf 94568200896536) (lf 7449468971)) (node (lf 101717107875993) (lf 16040943787) (lf 13087752250) (lf 101717107875993))))) (node (node (node (node (lf 1204359) (lf 549471593488007194) (lf 68726792478765) (lf 126456320278586)) (node (lf 12282224791) (lf 6778691653) (lf 1859763) (lf 12282224791)) (node (lf 123708011454617) (lf 6510288981) (lf 3293455) (lf 123708011454617)) (node (lf 12819243183) (lf 436899747296051232) (lf 13087473688) (lf 12819243183))) (node (node (lf 2751602697) (lf 138551351410844) (lf 132507057823917) (lf 14228676692)) (node (lf 50031738724379) (lf 1925327) (lf 7919698008) (lf 50031738724379)) (node (lf 15302230178) (lf 6376087579) (lf 3195211) (lf 15302230178)) (node (lf 62126769446953) (lf 1876069) (lf 125354795368476) (lf 62126769446953))) (node (node (lf 1187857) (lf 106115691405471) (lf 140203773485287) (lf 15301640271)) (node (lf 4228112407) (lf 1695943) (lf 16846250171) (lf 4228112407)) (node (lf 6715398561535624495238) (lf 68725718556749) (lf 10200743943) (lf 6715398561535624495238)) (node (lf 132504104607889) (lf 1071984270166999206) (lf 131952670539816) (lf 132504104607889))) (node (node (lf 10537345171) (lf 35738356162593) (lf 1085497268139327664) (lf 125359358771296)) (node (lf 53330676293661) (lf 1728659) (lf 140203773386943) (lf 53330676293661)) (node (lf 58827831894059) (lf 1826911) (lf 15301640199) (lf 58827831894059)) (node (lf 105015642841255) (lf 860201) (lf 13087719478) (lf 105015642841255)))) (node (node (node (lf 1597603) (lf 12953542829) (lf 68727060930605) (lf 13087801408)) (node (lf 48380659310614) (lf 116561924366530) (lf 16980549845) (lf 48380659310614)) (node (lf 2886000675) (lf 5973385241) (lf 3293463) (lf 2886000675)) (node (lf 12819226791) (lf 1013431976714764448) (lf 125354526933016) (lf 12819226791))) (node (node (lf 92368641532038) (lf 35738356244511) (lf 139104127590605) (lf 15302418532)) (node (lf 837756402579759250) (lf 1053962173398220994) (lf 8389615723) (lf 837756402579759250)) (node (lf 30239724216359) (lf 14832853147) (lf 3227987) (lf 30239724216359)) (node (lf 132503030849709) (lf 57181383442500) (lf 94569274638376) (lf 132503030849709))) (node (node (lf 11879587985) (lf 140200686117047) (lf 9372022478413690945710) (lf 16107044943)) (node (lf 12819112095) (lf 132506252353741) (lf 8389607516) (lf 12819112095)) (node (lf 57177826205734) (lf 139103322218715) (lf 11275395112) (lf 57177826205734)) (node (lf 3959873587) (lf 1908841) (lf 13087637548) (lf 3959873587))) (node (node (lf 10470228114) (lf 4362469408) (lf 974899) (lf 139653010145376)) (node (lf 106113677910173) (lf 48384216547396) (lf 140203706269886) (lf 106113677910173)) (node (lf 1417261) (lf 15101321435) (lf 16107044871) (lf 1417261)) (node (lf 855785096552530086) (lf 132506789388457) (lf 123157516910646) (lf 855785096552530086)))) (node (node (node (lf 319495) (lf 16980074669) (lf 110016824881924623630630988) (lf 123158187999296)) (node (lf 10268893321) (lf 7046995977) (lf 974903) (lf 10268893321)) (node (lf 1859747) (lf 6510288921) (lf 3277089) (lf 1859747)) (node (lf 35737416622121) (lf 1859683) (lf 139648178307096) (lf 35737416622121))) (node (node (lf 9961593105864873607174) (lf 69823350956087) (lf 1957999) (lf 16107724912)) (node (lf 50579682598924) (lf 14832771277) (lf 8255135803) (lf 50579682598924)) (node (lf 96218610196643) (lf 1810525) (lf 3178861) (lf 96218610196643)) (node (lf 106114751766697) (lf 9003074085041039229124) (lf 11274838056) (lf 106114751766697))) (node (node (lf 1204243) (lf 140200551866543) (lf 508967238281003088) (lf 17046683727)) (node (lf 14966579351) (lf 1080987069898670284) (lf 16980599005) (lf 14966579351)) (node (lf 11342766217) (lf 139103322218709) (lf 12483354682) (lf 11342766217)) (node (lf 12282388627) (lf 7047274537) (lf 125355869110316) (lf 12282388627))) (node (node (lf 10256524826167014998022) (lf 680003) (lf 549504032302579762) (lf 139653278580836)) (node (lf 123708011454623) (lf 14832804037) (lf 3227907) (lf 123708011454623)) (node (lf 4228259887) (lf 15101321375) (lf 17046757502) (lf 4228259887)) (node (lf 855784546461073558) (lf 7315742763) (lf 138550679928886) (lf 855784546461073558)))) (node (node (node (lf 1630343) (lf 16980123805) (lf 132507057873069) (lf 138551351017536)) (node (lf 14563877001) (lf 1679555) (lf 7986815065) (lf 14563877001)) (node (lf 15369314467) (lf 15101272217) (lf 3178801) (lf 15369314467)) (node (lf 62125695672361) (lf 15369789603) (lf 13087506460) (lf 62125695672361))) (node (node (lf 1302663) (lf 69823216705567) (lf 140203907735787) (lf 17047249022)) (node (lf 2214846487) (lf 14832738445) (lf 16980598971) (lf 2214846487)) (node (lf 127005338443943) (lf 68725718605853) (lf 3342703) (lf 127005338443943)) (node (lf 132503030833297) (lf 131407277777095) (lf 116559507521576) (lf 132503030833297))) (node (node (lf 1728659) (lf 7084410014100092207262) (lf 1085498367919587504) (lf 126458065109076)) (node (lf 35736342749209) (lf 1745107) (lf 572024230805094494) (lf 35736342749209)) (node (lf 1400875) (lf 139103053717709) (lf 14227767303) (lf 1400875)) (node (lf 1499191) (lf 7047258153) (lf 139649520484396) (lf 1499191))) (node (node (lf 100615985504407) (lf 1728707) (lf 2056419) (lf 138554572243056)) (node (lf 123705863938193) (lf 118761350283414) (lf 3162383) (lf 123705863938193)) (node (lf 4228243495) (lf 9371954918371161129118) (lf 100065759117336) (lf 4228243495)) (node (lf 106115288604825) (lf 9224444023324234498218) (lf 13893058618) (lf 106115288604825))))) (node (node (node (node (lf 1335431) (lf 12819325099) (lf 68727060930661) (lf 131953878499386)) (node (lf 6715326495144419672198) (lf 6778560517) (lf 1728691) (lf 6715326495144419672198)) (node (lf 123708011454609) (lf 6510288981) (lf 3326223) (lf 123708011454609)) (node (lf 11745452199) (lf 123710025212113) (lf 10201194520) (lf 11745452199))) (node (node (lf 2751668233) (lf 1564735) (lf 139104396091597) (lf 15033172035)) (node (lf 10404368998033204142098) (lf 1794243) (lf 852056) (lf 10404368998033204142098)) (node (lf 15302230184) (lf 4501428942933745877018) (lf 3244363) (lf 15302230184)) (node (lf 62126769446929) (lf 59930430971973) (lf 126454307012636) (lf 62126769446929))) (node (node (lf 2214731785) (lf 140200686117051) (lf 140203773452463) (lf 15302516836)) (node (lf 6375596055) (lf 1827023) (lf 16846119099) (lf 6375596055)) (node (lf 1384489) (lf 68725718556701) (lf 10201653272) (lf 1384489)) (node (lf 8855234388183685070992) (lf 1044962122311188646) (lf 138549740404776) (lf 8855234388183685070992))) (node (node (lf 14295441555) (lf 4362584112) (lf 1007735) (lf 126458870415456)) (node (lf 53330676293657) (lf 1744981) (lf 140204511707358) (lf 53330676293657)) (node (lf 129205167038635) (lf 69825498701915) (lf 15301927012) (lf 129205167038635)) (node (lf 105015642841239) (lf 132506789404901) (lf 12214460470) (lf 105015642841239)))) (node (node (node (lf 106663500726406) (lf 12953542813) (lf 68726792429645) (lf 12885549120)) (node (lf 48380189523976) (lf 125358017388738) (lf 16443547861) (lf 48380189523976)) (node (lf 1368227) (lf 5973385241) (lf 3195163) (lf 1368227)) (node (lf 16040583343) (lf 1013431976714698912) (lf 126454038577176) (lf 16040583343))) (node (node (lf 24740957921293) (lf 69823350956091) (lf 139104127590573) (lf 15435874371)) (node (lf 981871590655615122) (lf 1679437) (lf 8389615707) (lf 981871590655615122)) (node (lf 56628540153895) (lf 14967070931) (lf 3211615) (lf 56628540153895)) (node (lf 106114751783081) (lf 59380608049220) (lf 100066832859176) (lf 106114751783081))) (node (node (lf 14027071633) (lf 140200686117039) (lf 1974385) (lf 16107823216)) (node (lf 14966595743) (lf 123709085556881) (lf 68727664902236) (lf 14966595743)) (node (lf 57177356419080) (lf 123709890977949) (lf 11543830572) (lf 57177356419080)) (node (lf 3959840803) (lf 7047274597) (lf 13892943916) (lf 3959840803))) (node (node (lf 14228357266) (lf 12953575601) (lf 1007715) (lf 126459138850916)) (node (lf 123705863954589) (lf 50583441154116) (lf 1148555359906676926) (lf 123705863954589)) (node (lf 59376849494028) (lf 140202833862875) (lf 16107233392) (lf 59376849494028)) (node (lf 855785096552530070) (lf 131957033582820) (lf 125356540198966) (lf 855785096552530070)))) (node (node (node (lf 1122439) (lf 16980074653) (lf 110016382146554406048989228) (lf 125357211287616)) (node (lf 14563877015) (lf 7047094281) (lf 8523800679) (lf 14563877015)) (node (lf 11476983971) (lf 729113) (lf 3227943) (lf 11476983971)) (node (lf 62126769446959) (lf 6913040483) (lf 92369446043676) (lf 62126769446959))) (node (node (lf 1187975) (lf 34638576148527) (lf 69826572574823) (lf 16912449603)) (node (lf 10805813403) (lf 15906513101) (lf 17114833147) (lf 10805813403)) (node (lf 100616656707747) (lf 68725987057755) (lf 3309933) (lf 100616656707747)) (node (lf 132503030833321) (lf 1892455) (lf 13087604776) (lf 132503030833321))) (node (node (lf 1812127763) (lf 140200551866527) (lf 132507192107241) (lf 17047347326)) (node (lf 14966841503) (lf 1008921229322190992) (lf 16980484317) (lf 14966841503)) (node (lf 15637749927) (lf 123709890928797) (lf 12886007872) (lf 15637749927)) (node (lf 12550824099) (lf 7584161893) (lf 126455380754476) (lf 12550824099))) (node (node (lf 10256632915856606773254) (lf 811075) (lf 2056437) (lf 131956831289446)) (node (lf 106113677893785) (lf 9003002018649834406084) (lf 3252619) (lf 106113677893785)) (node (lf 7449485359) (lf 140202833862815) (lf 85772107743256) (lf 7449485359)) (node (lf 106115288719529) (lf 7449960491) (lf 139650191573046) (lf 106115288719529)))) (node (node (node (lf 1122313) (lf 16979959965) (lf 139104127639781) (lf 139650862661696)) (node (lf 7969822190145161576584) (lf 1794253) (lf 7919698008) (lf 7969822190145161576584)) (node (lf 15369347235) (lf 123709622493337) (lf 3277119) (lf 15369347235)) (node (lf 35737416605713) (lf 15772475619) (lf 13892812828) (lf 35737416605713))) (node (node (lf 1433735) (lf 96114251522628260181950494) (lf 140203907735783) (lf 14227767375)) (node (lf 4228128799) (lf 778319) (lf 17114816747) (lf 4228128799)) (node (lf 127005875314855) (lf 68725987057749) (lf 3252619) (lf 127005875314855)) (node (lf 106114751733905) (lf 131407277777063) (lf 123156577386536) (lf 106114751733905))) (node (node (lf 10403111059) (lf 9371810785588751483038) (lf 8892402629997261095088) (lf 131955623329876)) (node (lf 35736342732825) (lf 14698586323) (lf 572024230805094462) (lf 35736342732825)) (node (lf 32438747504683) (lf 139103053717661) (lf 14228185172) (lf 32438747504683)) (node (lf 531458844581576742) (lf 7047258153) (lf 102266795671606) (lf 531458844581576742))) (node (node (lf 10671562903) (lf 1859779) (lf 2056403) (lf 139654083887216)) (node (lf 123708011454621) (lf 122060287819926) (lf 3211535) (lf 123708011454621)) (node (lf 7449468967) (lf 1843297) (lf 102264782405656) (lf 7449468967)) (node (lf 105565532782744) (lf 1941613) (lf 116560715481146) (lf 105565532782744))))) (node (node (node (node (lf 1335443) (lf 12819325083) (lf 62129722662957) (lf 138550948364346)) (node (lf 1253401) (lf 46734412128261) (lf 1126034062429536434) (lf 1253401)) (node (lf 7084274890716363292816) (lf 53332287332377) (lf 3211543) (lf 7084274890716363292816)) (node (lf 12819226795) (lf 123709890961617) (lf 116558433779736) (lf 12819226795))) (node (node (lf 92919001391241) (lf 35738356244535) (lf 139104396091565) (lf 15033983072)) (node (lf 120407060603027) (lf 1925315) (lf 2056315) (lf 120407060603027)) (node (lf 1368103) (lf 14967087323) (lf 3293515) (lf 1368103)) (node (lf 91882494582086001678942224) (lf 486445941139456068) (lf 131951865233436) (lf 91882494582086001678942224))) (node (node (lf 3288604689) (lf 106115691372719) (lf 8855513644349823500462) (lf 15435874383)) (node (lf 6375858207) (lf 1958095) (lf 2072701) (lf 6375858207)) (node (lf 57727649128487) (lf 68725718491165) (lf 10470088732) (lf 57727649128487)) (node (lf 450611) (lf 1071984270166769830) (lf 139649252048936) (lf 450611))) (node (node (lf 14295474323) (lf 4362584096) (lf 974947) (lf 131956428636256)) (node (lf 87046200935750735069642768) (lf 51133264076869) (lf 140204511707326) (lf 87046200935750735069642768)) (node (lf 837765199746654370) (lf 69825498701855) (lf 15435874311) (lf 837765199746654370)) (node (lf 105015642742935) (lf 128108608659625) (lf 13893025846) (lf 105015642742935)))) (node (node (node (lf 73735) (lf 16980123835) (lf 68726792429613) (lf 13893107776)) (node (lf 48380659310600) (lf 1035941177349128326) (lf 1040503) (lf 48380659310600)) (node (lf 1400995) (lf 794713) (lf 3326235) (lf 1400995)) (node (lf 1450033) (lf 1013431976446263456) (lf 131951596797976) (lf 1450033))) (node (node (lf 24740957888517) (lf 35738356211759) (lf 9298240007368015970476) (lf 15436636262)) (node (lf 1286173) (lf 7315628109) (lf 8389615675) (lf 1286173)) (node (lf 88859811084653856798556166) (lf 16846151899) (lf 3293535) (lf 88859811084653856798556166)) (node (lf 132503030849705) (lf 130307497681093) (lf 102265856147496) (lf 132503030849705))) (node (node (lf 14027202705) (lf 140200686117023) (lf 62129856913457) (lf 16912449615)) (node (lf 10671579287) (lf 132505178579089) (lf 8389492828) (lf 10671579287)) (node (lf 57177826205704) (lf 139103053766869) (lf 12214255623) (lf 57177826205704)) (node (lf 12550856883) (lf 7584161895) (lf 116559775957036) (lf 12550856883))) (node (node (lf 14228357272) (lf 12953526449) (lf 1007699) (lf 131956697071716)) (node (lf 106113677910169) (lf 14832804051) (lf 3187075) (lf 106113677910169)) (node (lf 1450157) (lf 123710025195679) (lf 16912539772) (lf 1450157)) (node (lf 828762948696850582) (lf 128108541542568) (lf 126456051843126) (lf 828762948696850582)))) (node (node (node (lf 1237127) (lf 12953428125) (lf 132507057873125) (lf 126456722931776)) (node (lf 12416458905) (lf 12175328519692063703106) (lf 8523800631) (lf 12416458905)) (node (lf 12013887651) (lf 15101272277) (lf 3309863) (lf 12013887651)) (node (lf 35737416605737) (lf 15504023779) (lf 100066027552796) (lf 35737416605737))) (node (node (lf 1302673) (lf 69823216705591) (lf 110620845065368920025317422) (lf 16913031292)) (node (lf 1319069) (lf 14832738501) (lf 16980599019) (lf 1319069)) (node (lf 127004935774371) (lf 68725718605909) (lf 3211631) (lf 127004935774371)) (node (lf 106114751766673) (lf 61029942616163) (lf 11274936360) (lf 106114751766673))) (node (node (lf 1237139) (lf 140200551833775) (lf 132507192107217) (lf 123159530176596)) (node (lf 1318945) (lf 6107603027) (lf 1139548161054703836) (lf 1318945)) (node (lf 15637881001) (lf 139103322218701) (lf 1597575) (lf 15637881001)) (node (lf 12550824083) (lf 62129454227497) (lf 131952938975276) (lf 12550824083))) (node (node (lf 100615582834835) (lf 1614019) (lf 2007267) (lf 138553901154406)) (node (lf 123705863938201) (lf 122060287918278) (lf 3318163) (lf 123705863938201)) (node (lf 3154468903) (lf 17114587355) (lf 92369177608216) (lf 3154468903)) (node (lf 106115288719513) (lf 16846282987) (lf 105565599039546) (lf 106115288719513)))) (node (node (node (lf 1140924421) (lf 105565599924380) (lf 139104396091621) (lf 1695939)) (node (lf 32437673631771) (lf 1925325) (lf 966760) (lf 32437673631771)) (node (lf 15369347241) (lf 123159866671256) (lf 3350935) (lf 15369347241)) (node (lf 62126769446957) (lf 15504007331) (lf 116558702215196) (lf 62126769446957))) (node (node (lf 1433759) (lf 106115691405495) (lf 132507192058031) (lf 14228774996)) (node (lf 2080595991) (lf 909391) (lf 17114816731) (lf 2080595991)) (node (lf 127005875298467) (lf 53332555767837) (lf 3187075) (lf 127005875298467)) (node (lf 132504104607913) (lf 131407143297191) (lf 125355600674856) (lf 132504104607913))) (node (node (lf 12013723795) (lf 9371806279240076607646) (lf 1085498367919390896) (lf 138552693194836)) (node (lf 53328528777241) (lf 14295916691) (lf 572024230804963390) (lf 53328528777241)) (node (lf 32438613270563) (lf 139103053652125) (lf 15033171975) (lf 32438613270563)) (node (lf 531458844581576726) (lf 925801) (lf 105565330604086) (lf 531458844581576726))) (node (node (lf 12282175639) (lf 1613893) (lf 2056371) (lf 139654889193596)) (node (lf 106113677861009) (lf 122059885166742) (lf 3244303) (lf 106113677861009)) (node (lf 7449600047) (lf 53332555800609) (lf 105563317338136) (lf 7449600047)) (node (lf 549473243359494186) (lf 68727060930667) (lf 123157785346106) (lf 549473243359494186))))))
set_option maxRecDepth 524288 in
private def p2403052 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bae11281f28d3701c41b182fe835306dc0d4804089e310142644097896a195425b863b074e198434d84750dd619ac04b8673062e13c204bc4b5074e19843a186550c7611f404b8475096e1a6c17a827f0b260c543a387368e8712d4375866b074e0c5c330473d8562118a375c4b50dd619cc1ec84b5012e164c18984a48dd712d404b85930626195431d83a70cc21bac23d847508560a2434e83b2812f12d432a84b70c760e9c330869b0dd6025c33982890e85025e25a863b0caa1bac1d38661012e187425b869b0e7a19ac18787470e911d0e23e84750e851d2623e84750946119c1d5827f0e870c6417a473d82061cf204bc4b504c21d0c04b86728e8712d431d83a70cc215cc25d806900ca1ae410f4097896a1d1c04b85c70caa12dc31d83a70cc21a6c23e84750dea127c180872188ce17d617a827f0755025e25a84b70976182431d86550dd61c841d386610d361d1c04b41338602129204bc6550ae618ec03284a5001a0c3c335873d012e1a7c13381330be91c863a384b50c76195437583a70cc212dc34d80d70e42164c39e866b061e11d423e831905ea1d0c27886728e8709fc39b4721896a0e9c330863b0caa1bac25b869b01ae1c843a14747896a0e9c330863b0caa1bac1ec8747051219ca3a3c4b50c761954375847b08ea0f2c1ef83d90cfa19cc21283b28e43037c07287210b511d161ea84a48e8719ac18b873b88fa11d439d4741861e1bda39fc0690cc11cf623e8475063a1cee1c882b105e917d623f8225044e07ac2fa4739827a07aa39bc4a30e6b119c1d54733810207ba398c4930be9149629282968e5f0a0c175472d867e0ba2395c07f05f51ca6093814a8e4f101c1d44471832e09aa181c283075611c417542ed867e0c0c14182ec8e4b124433c43a786120e9c2504721843618721d3c30908ce11a41d3869d879612921d3c309096a18ec32a86eb08f611d41d383d90ce610ac34e43a7861212d41d387210ce61c8e14183aa8e4311ec23a869d8d3a0eca1d3c4b50c76195437583fd085619cc14183a68e2f1244184870787a2128a37fc13503d508d6095823503b91a5e244847b07321a5c26b469f81e21a7a353c6a703dd168e03f81ee8b3b0c54252459b8816146a2a3c30f0945147624984a288db0ea423684c8847b00cc11e85010a721472278c47d05ea12dc25c8289055506be37f83d10b4a0f642d1839707be169c1f185950e0e16841e5859d0b36151c0d782cb05a21c5c1808309062a167c2ba82db09e20f0c09d872089e310e421f82ab09e201041b580f107151c5e2cd859d0dfe1c1c2d083df0b4e0f442d281af05961c5c344c43d0d1106be37f83d10b4a0f642d183df0b4e0f8c2ca87070b420f2c2ce859b035e1c542d4843d08b21084344c6890e3f0dc427241af8b3a166c2a3830106120c542cf857505b61c7c0e081af0e4301041b9807d80fa0be238fc46108c610e421084f105560dac1c4471d887a1184380824f06ea13aa38dc4b5072e110c20e83c309ce0fec09b813b048a047c0b347198876106422c47178b521c5624784a08e270dac17082f68e2301ec020470f82060e42386c1af00811c2e1dc84dc8e13105c1cc83b28e0f1c2438385a68e130f7c37f47078dfe0f2c1f183d907a20c3c2ca85a30b4a12841cb848f092616a42cb8705887a04f41e14703887a1b1a37fc6ff0dfa1682369c4b50da51bfe37f849e8e03070c0d880408dff14842d484930b2e0dc42528301062a15d403f82f905b60c242cf4521891e127a237c46f05d113be2778521052d1bf618784a48df712a426446f9896207fa37bc4a509420f6424786728deb0f8c25240f781ea03dc30946f3892e08dc0ef46f18a460a5a129c25304aa0102377c37109d113e618284a0848713e429442418482090a376c11b0b151bae25b84b905551ba62cc80690c211b9e24984a08dcb093412780408dc704340ac46e1847e07b236fc13503dd1b76249849e8db70e5c1d946d98666135a36bc2b9056e135a36ac4b509ad1b4e21e84e68da3001c09146cf89521b3620784c88d9712bc26543bf877e13b2364c13503a207ba363c24b09cd1b161ca83cd0755090e12180408d8704e4360c24703e107a609a81d103d11afe0c180cb008106b60d6813902b11af60d680408a170564086812289ef13dc28546b587361ad235dc3d5093d143619f830505d9141e28385410a191ae608e800c8c47188c00646b78aba18fc02046b580ca00322fcc5f90aa60032359c6150206198a358c4b509c91abe11b84de89fb00cc14b84fd0a82148a356c23304c91aae16d82fa819f0e5c1f383c280bb033c02e80848d53037413546a78222074c00646a585b60be2351c2db05ed1a861a284ca8d3f04040204505806613e428244f581e604140204499893213d234ec27f05d513d609681dc89e30d241a882aa8167039413340b185a20e32017c0b3016200bc050809f0003000401984f10a8213f2279c00109ea13ca34dc34f06b60aaa34cc24b04a2087a34bc34b06ae0aaa34ac0370072096a349c39507511a46000829709e614f4292468f86a6135a346c2d103821182345c3cd093d146e25784c8834f00cc0d384fb0a7e146a344c4bd097e0aaa343c0fb01da0102342c3e9027a0562153c2a700191a0e341866d079e19ba341c3d5079a19d2340c19f04c9) (ReplayFast.packedGroup 6 0x16742c345cb8c7e172a3ebc7c707c614842c983a70fae12941ed83e10b161f4c2c747d7860214dc3c247d587b612923e9c489083e135a3d7c7af0fa3107c21587cf8c9a002c004800c8f5f19bc322842500161eba19cc42706711f3618684a48f97175c20f85d28f93089427347c5845a1ea219cc42d0cdd0c9613d827d090d0b5e16b80a306721f1419247c7861a1bd23e2c2d706420ba215fc2bf057a136a3e1c27304ea11ca3e0c5b90016002429747bf860619c2009c51500251ef60c684488f5b183c3d647bb87921922181c30b06051ee616584628f6f039413547b581ba1ece11682668f63179c00580090ab112562588364828704340a1416f82de1cf221ac22d04c90d9e0d1826486cb125421a84dc86070f74181416d86ca0d9c27e402d833200b40b647af801214f23d6c00b001215523d5c2fd05f2006c17082e3001609ea3d4c19704c917e600580090bf1172e00585ca8003057400041c5806e07123aac49703b91d4e33183db0b791cee16883908e3706541ff84fc8de30b44231463b88860e741fd46378b260c4c33546338b060c4c2ae462f862a15ea315c3150b25189e18783150b11188e2468399090d187e0eb81d50549182e2478725027e14c22fbc1c703bd178e0e381dc8b9700242a645b587ce1c6a2b6c30f0e6d00362b6800c8b07158430545658ade178a2aec5450b0515662a885ca8aab15542da454d8aba188a2a0c5690a8114f62b2853c8a6315cc298452f8a9614ba295c54d0a55155e25c85f6855715641554279803609e2147c2c3051d147e2ac851e8557155c155400b80160aaa004c00905550036319800c8c17189c00645e38c6e00322c1c5830019172e2f1800c8b6b182c00645418c5e003229ec62b001914c631d800c8a5f16d4006452b8b96003228fc61f00190a96152800c84f309e4006427b84f6003214dc29b001909de13b800c84fb09f400645198a3e1462287c51f0a1d0a5e2988296806714c401945278a6214ba16cc53d05b1145629e85148a1314f428445038a821bc216cc52b05b10a5e29382968067140c01944ff89fe00ca291c2bf0a451cde1ef84a48d6b09f435a46f3861a023a35fc3510e751a5e13e86968d27124434545f785ba1cda21bc3cd0d2506b60e586f2826307d40d64013802604c2097c013025d0b6613982d886d30afc21b4075857a0da2008c01100e901ce00880728a230b1c3aa444b84a21442145c277051500ae00a802a8053005401442d585820b52169c2c105a5021600b8084888f0b1c22341438032050a1bdc2c506f50a3613b828c88930b1c22443bf858e112a147c279051d06260c4875280bb005c02e40f781ee0efa2ccc24b04e10efe18483be8a6f0dc41c543bf877e06ba280c501006503de10b80f68a2313042764243852e090c28c425d80961afa07bc16f04ba03dc2bf830d0a22155430785370b3217dc3c784a1094a184c247849107961a1c30e861706e2050422284ed0d7311ec1e145f781ee15fc29b859904ba0c3428885550c1e1e3c2508613091e03ec12c861c84bb03dc2bf830d0a22155430585370b32097410885f7095e129425083cb08d2124430b84c905d60ff413f83a50c2a047c1cb83b30d7207f423c8789810207b229bc30d077f0d143ac425d81ee15fc18685110aaa183c305879d042217dc257878f094a12843098469091e187412e84c905d618641d283e10a6d097612e825881ef1ea42fb83bf0f1e03dc2cc86a7868a1b2a1dfc78f0c261444353876d091e124430e861700fe0c6c1b882f905fa121423e83bf03e51a9e28887890c320c2425284a107c21a9c2d847898f521e3c30985110aaa183c305879d04ba096430e84e386121c5212ec039006e0b4412e878901620db4271878305551e3e19e878e8f5314441088599068a0b943ac8301060a184c03f875f0c3a0dc417c82e300d91e9e18686e68eff06ec0d580408a6f1dfc2d84523852e10dc29185410a6d120617c848107851e9604181ec8f47005c00c81f28f4311fc0f5479f86121e1a3cec33306121d623cdc44108bd1e6603f82fc8aa717ec2a9479787c214823c4c78904b11e561f084a48f2712443c8c3cf09391e3e18287588f1b0f64251478b823e19b23c4c2d10f011e1e1ef849c8a7f10f422d44fb89f600ca288c76b0bbd13ee27d853f0a2114e6001806c8a0314e42804731891e1cc23c2c305061a16223c1c42908bd1e0621d841b08bd1dfe08f861488df11bc265476b86121b9a15dc051057600c2194c329064e0bda392c48f0e491d3e124824700811c76249876a8d1310f41f2839707861d3c00c827905861c7416586888efb11f4272477b87c60f442e0477987c615da3bbc3e30a951dd6249877386121dc61f184a28d7b06f435e476f89d613a4163847f07ee07ac09e844684b3095c12c80408d4f07e42aa860b09221a9c30b476d86121282028c02700a11dae18484a28ed30b1c16084608ecf103c205866e8ecb0f8424f4763872e0f02353c07f027a1a9a3b0c46905d11d7e25484ca8ebb0ba423484a08eb70e5c3a745538aa601023acc4a108ca132a3abc07106c60be23aac3970732112a3a9c3f902d11d4625484de8e9f10f41e0474d873e121a3a5c42509ad1b0e0fa86c28e930bec17e82e106f51d1e1a084ca8a5314a414b4743860e023a39bc34f0661)) (q (ReplayFast.packedGroup 6 0x4b43a7425d825a097212cc12d04b1094e09682528bcf04b437245d9825a1dfa2e6c12d0e0116e609686968a3f04b434f44f5825a13d2120c12d0481010609680408a1304b434343d78b5a0f5c2f8450785ea1b5c14644ed8092013c0ac430b86161cba197c32f090d05961ce84c302c90f5e1eb85ec8897066c0a743d788ce0f5c42840a5867a1d82008c055014a141c0084431816e01aa19cc3390bb2108c33d43c988ca13c2150c509002104b61e482a1093e0f3c1ea8649025a1912202c30d09450b1e1ef859c8587089c13242a3862a127214cc3d50a4104b609685b905860b1c1f38762850f0f3c290412d85420a1c09682a105320a8c26484050816112c32242a3854613b2162c409068e133a151c2c3058a124c42585e6850f147c2f3412d8546179c143860f0ca20a841f082190b9a066c0a58521025a21ca151c2870c1e0a841f0852105461952143c651086208941438655091e13b63b282a0850f0b1416384b509d905b6143816c8a3f0f8436e444b889617321d3c0d7074d10c61b382a188620a82160c3db029d0a8616382c10542116432644ab80ee07ba225c11d0a3d04b623d82c3058e049c09687ba85430a84218c2d707930b0c16282c7091e124424986550c92179c27588390efa11ec0f383c885af0f2c24f42a3858a0b1c43b42a18542193415182c1058e11840c782d70862192216bc64507b61ca416b44318d261912151c2a105860b1c40987630c910a863268431084619142dc84ab10ea1a4c324429985420a8c1628299058e12bc25485f908961952255c64d086216e40da82c1058e12aa43bc24b09d510c621885b88ed3067427e443190fe193416082c70862183c0df84ab82aa1182218c64d10fe10c432283eb110110c61518299074610c425588770ca912ae247868b0c920fa409e87690956179a440c1510ed11d560e382330ea921fe32688750c9221f6248887890f70c04250487987a2127a43bc4b5107121d61f482d690d7072c4354873858e0b14272865490e3148433c486f8b760f6c32c47578eae137a436c465099121ae11b8754885b122426b842d043d21a623082b508b5219e182849c90cb0c2437a417f89be05fc26d486388321ec240dc3130e29084610885fc8fa307dc0f647bf86e20c6c1c544fb89f6039a38dc5c50f7e197a0b2c165083610e41fd44b3812e122c1a784d6878f006400d83c685af0b0c16383c6834b069438d42bd89660b5a0b6c2bd02d9182e30587308f97107c40d463b883a1f4219cc3390f9517ee25e863a8bf317ec2fc428f80360a3a430c0570139217e08d853090bb0ecc1fe84ce90b70d241a8800a90b3195400580090a61215e11f81cf03d51d0e1f38742905b0f9c41648558cee086c2d24853807200a409847a58e9e1e94020427d80ae09f2428c4050751213e10d8596909b0e7c09b83c290970b8c04082fe9093019c2ae48478982094427344538b2e085c2e442c98592114a422c017003207ba12bc13904ae07aa421c1d30f111bfe0e886fe9083074c2a6483f8c22067c2e7483d83a2074c2b24495846e125200ac0150032056241dc24d0882139a41cc2c7058a13920b1c52502c613fa41bc36d097e13a241ac1d30a5d20ce0e8813f03dd20c6015809c905f12a43a3473383a61cca416c397023609e41e242e986660ba23f9c2db062e122c1a987f28fbb12fc3ee477d85860b14163877d05fd076600581d8864b002403541d980120aac0ec832490570f34251482980f607c2413c07f06321aaa412c34106261d62411c313094112b619d84ac9043111412684e68c130f6440f83090c1217f240fc3d909491a3e245868e8dd7099c03886ea903b07bc24282f890370f9440cc39701f312241d940eb81f203aa40bc439073a0f0a075c0eb00811d6e1f2875a8c13127c247860909261774252830105b61bf42ff837105f201fc2ce857c902b10f427280d509cd204e24883d3093d12ae0c786ac880712ac20184c8860f0cf4183846e895b12b4265481181ba023a407c4a90fd50ffe1ff880e8e37065438d84fd101f12ac264480d844a02ca405c22504cd20260e8813f03e5034e17d82f701a6015c042474985fa0bec3a4848501aa1e92403c28b07650e061648380900b0e74243480383de20060e981d104f1111e0c684468fff0b6c17a47fd8dae0a2a3fdc1d103d51fe6071826a8fef04741534743872e0f120c2c0970fa505a60728742822b061408a81688e1b070438646e1839e1b823fac36301ae0e2a3f9c28d05e91fc61a882cb07211e0e1a4836d07151c460fb874f03d607b40a08710859f07440e98276837706ec16787828fdf0c743f6c3710d45143e0ff820107e6029428785288fd7102c26447d987c61f623f4c3450ebd1f9e19e84ca8fcb0d8c3a8417582ea148a11ac1cb04691f8e21d84bd09c91f861cf813f07851f662ce87cd8b0e14d618484a4882b08dc26e4297882a0a5c29a463f849607b21d3c63f0b7615dc18685c50f9a170c3ec85b10942123c24984910b8e0e9c2d687030b811f6618685b90a96128424784930922171c1d385ad0b8210f427387d9044a02cc2de47cd8c7e0f7c3e647df84961bba3eec2e1090d1f362dd87cd0aed18fe1f1863e8fb70dc41c647d986e202c412c84ea8c7f18fc2c887cd0cbd1f5e328800b0012159231fc7d707c6) (ReplayFast.packedGroup 6 0x123411e40e5810e189c07283818e6e199a072c0e5047a009409e82db052a11fc1eb40c38926124418180250186185c2ef861b05b612d42458295070618641f4843d078e1f841c043838186009424886170926177c16d83030c3612d424582950c2a184c1898744852b0e5c01084868187124424780c30d3619dc3328313052a061440f866c852b0394189849106660d742d28811094a0a541c1469b8606124c34d85eb0be62034369469b804a0c0c1f4843d078e021c09e87e10786189c23d8483072e0e04334863781ca0f5a1c0c7470382116c21381228187124416d80c30cca0e0433a40c3810e030c33383f38c4e1cda19ac801090d0c461ad88768187124c18980c30e6e17c2061c0e50626030c11ec4a504070f7c1ec866e82e70e7c13e40c3804a04f401083d6811f09440e781f2804304f4400874280230c44072848f08ca11ac047802101161edc13384c909961a5c0618173055e0cd411e84fd00220fcc10143d78dd6022a1c0c0e5051e0c44045869b07010c0e24787250e6200941818087027a07d4399882d0ce60f6431b84a4874f08542d44303891e19ac04386370606207c339437985c6121a181c48f0e4a0094398813d0e8618740728801056a202c0f942b58e4a1cc4012813d010220b2012c48f074e00942e38491092617042d6824b056a0dc4275843d058e170a15ac0250b7a0c4c3dd8025074e123c2e384910b82124c2d68303056a170a181c24b087a1d6c1f287030d8e13ac00d84bf06f21f042e68868856b00942de80b186261cda012c3a70efa009415a830301621244249879d07ae092c2f785e906e20d24278c325097a110c27243d78f3a1244232883706e21bbc27584bd064a196432d843d09e10c961a883170d0e002413c86a281630e9c3be8303056a0094192824b049a124c2a8837109ea179c05883d6864b021c1d3877d06061f6441b808706e21bbc16d831709d612f429b874901fa0c9423e8371062e0ef4394844509e91b1e25e86c686070ad42478673010e123c31587d4856b00943be83a70606124c38684bd097e0ad4270824b049e09342a887b1008213d41de82cd0bd21e741c642b586061c3425f84bd08ea11fc2498491004a1df41d380870e361e743a785cb0cb617a43d1837109d6111421e84f50cba0ad41f08133071d1d3e1a8835506491c8618b82890ffd1c6e181870d097e12f423e8475010e1f6414486bf05e91c361d3877d0606021c38682e50fb11c3624980870dde092c2f482db00bd1afe18086f480bf0c5c1b882f90e921234377824b049e0914126808509ea017c29b87830c460d440ec4303891e1d8a174c48f0e4a0e5c398848d05b61d3a012c77d074e0094174849109260c0c2f986770ade092c1b886ef106e13ac25e84450fae13d438d83bd862e1afa181c493010e12d421886ef049617b418185e885d30e9c3be8025091e19fc33983db0e1a066e1a9848b05b60c5c3904025810e11a42488493004a066c18687dd08fe11d425a84bd097e17cc33b856f0fae092c1b884eb088a13d415a82e90fb50ad616682b50562010436d8083077a07ca3eec493110202ae24984910912086c3d583710dde1394125824f048a17bc1cb84430f620d2c17087dd0662018603080aa8f5712241ab87aa8337066c23a847d096a12f425f865f0fae0a2418b835105e9066e249819b11031f7c2f9419b892610c4377824b0bd1009624785730e621c9433f8397012e122443f8661061a0f8c01282190ec2176c199814f030a066c33e487f86a60b6c18b8487059e1ffa43bc0090016160a43ac72d0b51216e42d867690e7002c090485b8cca20942d2428985120aac004800b04ed2146004800b0a8120e6246835b0f5710ac36a46c788861b1a3a7c48703a614be0e88530874f11a43a7852f09221f1c2e087ab0b760c341d384a507960bac436827f074a0ff42df86db08ea0f7c2e18835887a1c7a1d3c7c70f5616ec186852f0e9e16c404385c5096a1bbc112876104ce0ccc1d347ab8a5e1d3c3e38371092616b424885c105b60c5c3a482c70b8610f438f84eb097a12fc12c87c105a21eaa3e3c3150de91eae1a883888f4b11a4174818488630dc416d831706a60be41c5805708611e5602b806a8a5f14bc3ca86570f8e16f23cac52f06261eac30885b1014a0c4c3d284910c2e0c4c23482eb04fe1f2c3ca86188f5714bc3d585bb02d311a41898169094a0a4c17547ab86261bd23c4c2250da514be3d5877d0b8a16f418987bb0626129424885c10b62123424985ad01ca1d3c04381fd07960f7c3bb85c3087a1f8424985ad09221704133886d044a0ff436d852f059e1e223d5c74f010e12d43be86270f561eee40f85be8f570b6c24985ad092217042458397090e074441a47a58faa18523bfc1d103a6160a3bec0870c4e1bd23a7c087091e1d3c2e34763810e1d3e31586f48e93005c00d82fa8e8f096427484e706f21cbe22080408e530a3c17b44f189e21972052c61b014a1842386c5c70e1a19ca388c4690cae0c2c331470d86061982380c11f0ba91b961fe84c88d7b10f41e1469f86a6141a34bc4650e8d04b609686bc8d0f04b442d4325825a0c920ecc12d03b1195609687a48ca304b43a440eb825a03aa326c12d0e211926096870c801304b400441a9825a06a2322c12d0f55002e096800a8c1f))) (q (q (ReplayFast.packedGroup 6 0x9640f581ed028201ec0204029802200a42c840ab827a0a3a053c2830e6902961f88174804b119c012408b89120d4c43f80858ffe12dc25c828880bf1c8c2c340298b160f242c7402585060f741d5401580fe0a3c3284011804a004400a8491092600a402f85ef06e2092c0fa84e90dfe11fc05980a480bf005400880290926009423483710116017c2f4830b0bda1a2416385f080bf124c01280150052004404383710116029c2f9862f05b6017c2f687450be202140df83e907fa14fa053c087004a004400a849300520dc40458469096a10c405580db0bd100a600a8011004a123c04385730e621c9409e862b014e19cc0588661062e0b6c3a2867d07d2205c42984f500521fc41b5885880530fa442984f503ea0be4041812d0d0a00a4024838e8163123c01280150e621c9405380b10ce5029e0fa813d0e6620b2052c2570caa13d40de8598810b0dc418b82db05f2119426683330a6e015c0798084811704f412581f50f4213a202fc05f091a12f425f80a4802b11a400a8491014e19b4045830b0cb5022e00a80110e4a0dc404540a7802a124424985ef00221c941b8802502361504147884a81170c5c14786a2802b11a400a80a7092617a404580db861617b2045c469002a029c24985e9061a0bac13f8731002200941f38397011617cc43683fd0766047c23a85c9081620d42f8408b802a029c24985e9061a177c012846905d609fc398808b0f96089408f85f10d021722053c0150e62021c008802509260dc418b86a50c5e029c06d85ed0e8a17c4072c43d01c9036e41680070119029e2498371062e1a9409b808d80ae156200ac02508d204f400a80a702e60234308830d06160f1c30a408d804a04f418a8185087a076411e8315004a04f4234846508d60f9c1cb82c70cba192c31887610d4212941a1833705d621b413f829307fa1bcc04683b301b601c423c882d011e07cc0298605044a143a0ecc3150e6e19ea0c2c011062a061425240e587d203920c2c3cb01c905ce0c2848d014e05cc21e81d882e70614012813d08ee05cc1e14185814e00940088371062e0b6c17c8185088610f406f81d98406167206fc2db062e0dc417c80810d460a5406f8278830b0044012813d02d205ce1e5859c82d30c5c16d874907861f8413e40eb86920c92072c6b90e3d037e25f80c38d0e1c82053c015004a04f40ed848f08d218e4329861d0cfe029c330830d08de12941a1833707960bac436827f07fa0e9433983970766047c23c882d0bb60a4c1eb80530806023406d82a10a49029e2478025027a0044043831705b618ac37b83e7072e0ba424682b507860fdc17c836b014b1d3c39040158022005425a80a506e2139421e80a7061a00441b884b509ca10f406184890479030e186802500220dc425a84e5087a08f409e8397105a00841bc40a7858e1972052c011010e10c2045c011096a1bba00ac48f012e123c012813d08d200540458661061a1d8419980a509ae0c2c33983e7072e061420e87bd0785022e008802506a6122c18b82db052a141a00ac48f0c3a15cc012813d002211a404580150cc20c343b08333014a135c18586730856107442c882d06d60b8419880a708590056245887f090600540f9408b891e15cc012813d039e07cc03880150cc20c3404580dd074d0296244830b0ce5005624582db02e6121a008c01509220044052865b0cca0c343b0833d067e2152059c0030a8102960088493002a009405285eb027a07d4399882d0e2102960088493002a0c4c05285e90ec20cf419f884f0be5029618980110d360c0a008c493092200541818025002219942f58657027a0c341c083e9087a0f0c1cb87108023124400a80110cb605a430b40118626124c00a80b3014a05a432f863d0c42156c00840b3804a037c09e80b302d211a418982eb04fe0c2c30a83e7072e1f2c40c83c30c320ff421983df059102ce0618225002a02cc30840df892600542ef81690bd1030e18186d30626030c0b480e481870c0c3698313002a12941ef865c816311a418540158606119406181d90922199400a866d016219dc42d82170d9a1752058c025092612442f781f504961bfc18980de802b076424886650626009406184930bde07d41818087078a216c0588675037e16641f5801510a603aa058c1d9092202c433243c5804a07d412586ff01bf086c2d280df011601c40f681d30a8107660618303010e124c0ec85eb0c4e1a6a0ecc49301860c0c0128313078a209434d85970c6e124c1f3848d094a0f7c2f881bf087a14fc434820d082e076425f87b083b30764272469b804a04f412581f50e6607ac416847f0e0608f21e2c3130926030c181802500c20f1431bc81f0bd907661bb81d8878b009418180c30926018409e824b03ea1bfc399856503ea092c37f821902450346241813d10020f12030c2db072e123406885f30aa212d410d85b51072121c3d883770aae187c03040d1827a092c0fa802103d5018627480d100c1030e18180250922124c06186130c2e177c1898637103e185231bc13d078f0f9c1cb83c3087a039639b86188187030c249849101ca159c332862d0c8e0042072c0c3092603942f5854f0bc2179400840e58606039421e802507d2021c09e83c30c4e120c1cb8637103e198a072c49301ca17ac1c1c56d0be10396043862701ca) (ReplayFast.packedGroup 6 0x18439385ec80c3124c00e85ad00260c3c23480610e5a17a2061c0250926004c00e85ad0bd6030c0a6822501c617b20b1c551096a10f41f488150c9221a4141886308b505361ec86fc81c712d408f85c90d0217c421e802a8187124c00986d307050096012801300fe030c0fc813d00431ccc0f7848303a20084071814d07961af410140e384f2209a061c013004a00742de80c30b7e038c2dd814b87b20502061c01d002600a42dd8305094a0f7c3bb814b0b850096008801d0aee04f400980c30b0e1e1404580cf0e6e0092061c011002600742bb84b505b6122c14a86270117207c2c5402386b6029a00ec0c30116008c009801d092600442bd85f306e20c6c08185370f3a17a43c184f08187008c009801d0022092c41b80c303ee01fc377831b0309030e363824b014e0dc437784eb08fe11143d184f5077a1f62045c023002600742498011011615ec1b8831b02061ac41c7838b08860acc1a587b08117008c00e8013096a1f7a00ec493011600740118013049601fc3e8880903a6030c1f1814d8a6a1532061c801104d00a618c80288057122401540a7801607b2012c43d0b1d008e35f80130926009405380230bbe0dc403f82f905b621943084023814e0094009849308ca030c1b88023029a17cc2f683c90be210f441a8283097a132c3d8833305960e220a6c01306e20df403f82f908fa0b6c0a640238926009406180a702c617cc24985510bca17842a7801306e20df423284c909960ff419983e3004617c421e83e508b613ac12e838a82c7004c1b8837d00fe00a417c847d029b20d443283e30cbe18f4310855b00461972061c0a7004a004c24984b506e2139422184450186005c03f851f0f7e0d2c1ab87b081870dc417e801b0a3e1efc1ab8644814f009423280a70c26030c30d84cb067a0d0437440c38186029c30a83db0c26124c2ef80250026038c3088141860a1292071c4b505b6209c245806504f220043a640a781c6030c0a281410ea6029c33140e38186009424980e3029a17a42f585f30d2e053e03481ae829b0514009846500fe0b1c3a986410c4a157c33486630cae209c39a827f050a0a0426584a506660a443ff814f029a01a403284790342049c13c81af011e07cc0848609044a058a071c0c3004a004c24981690bd217ac03481af0ff2038c0d182670f1217c20b4c013096a0514233807f058e1d4c331865705b6209c24582f90bea0ddc1ad8877073a0cd2061c8650185050618286f48187030c16386568187009424980130052022e16385ea8057107c13e402985b612341cb807f104e0be4400848709c2202415040258026004423384650056162c1ed801d004a161c21882db0b2200a4265843d06661c7c23a85f4804b004401580250b1500ae4328011002615fc00e8371092615ec2c382db05f200ac2c7843d07ca05a40f384ea80570044009801d086216441f1837d0a8616042c28022803b004416385888027123c00887310b2601fc185848f0e6200442c9857300fe0074015801306360b1c335402b83ee03bc0a086c0803b123c00885930e6201fc06181f7003a0ba42e3401d8d7e1cc424780110b26030c0fb807f0ae6027400e85c705d6009c307401d891e00442c98731018607dc0cd8661003a0094339401d8e62123c0088593018601fc0fb8193028a066c330809d0056012400e867d01161c3c3ce867e803b123c00885930e6207dc03f819b0cc2027400e826105ce176c10c80f70cfd0b9e1f0844a83371cc403f882700ca200430581ee8327123c00885930e6201fc0fb84690cd6194440081ef061e182c032806310ea1982061c48f0022164c39880c30b8e1afc00940c380fe0c0a009c48f018619cc30e86530c7200442c98493092211941ed819b0cfe1cd4236840d0802132c25282e70cc2019403485310b520a44084833b029e053429281930025066e24780c30ce60f6c19b819b014e198219bc48f0e8219aa15ac3050fa9030e24782b50cfa00442c9873100fe0f9419285c7058e19ac1f185350cc20b6c24682c905f204fc1b5881701850b26150882681170e5c2b9808b0f96122404b87fc856b0ad41808736856b123c30e80110b261cc403f82b505920c2e2e3830383f20ba609e87330a5e07ba164c48f0ce60b241ea83c90faa0ba433f42c9891e00442c9873100fe19ac18181a305921f5215ac2b5044a123c00885930e6201fc18585c7064b07e409e88030e850c2e24783670c390c0e2e381f9027a200c32842b5891e00442c9873100fe0bac2e383e102660ad2175c1f9027a07c215ac48f0c3a068c1f082b50ce60f2433f87d5059219ac174c19b06121982164c48f0022164c3fc83050e7e16a215ac3e1091e187432986390ae20e5c16382b5004619fa15ac48f0cd615cc15a8730858f0c3c37a42b5811614d433042a180ca09e2077c0ff01de0102149c07f0fa10a0e25f837709c909f61f287cb08b2116c36b804f809e0b5211ec13b008107b6004855c832b08bc0ca826483b30024005853c830b11fc23e81ed09c20be20b1c46508d608040ff80a10146027c279816282f70dc414782fc82e70a3c413414b896a10f41f2841f0e8e039e22c80bd809e116a011c1a3002211940a7826b0046052c1b384c907fe05ec05e84090a0213f428984ad01cd036e23287e68167188c14440b1908a)) (q (ReplayFast.packedGroup 6 0x137c116857c8a6f08ec19983530ebe164228cc48f0a3114be368806a8477138c2c340c18476080406084de888f14a4223883680470d3c011452986da1ac2292c0110a33189c2504515840a061c0b341138226143e2d883818022053211cc3cb0283004424f41138472044c08c80110702050403488230afd0506111821f05b605021c0c23902360464309850f00d2088c10f84bb06a60c741c0450f8c2a00442bf8509862a1e3211cc55500ca13842bf4179847207fc0bc84dc8a0f0fa435e450580221aea27bc3170ffd13d61a982f489e70f642ce44f187d21c12267c4bd100908f608687fa818b031419c40eb8c5e1282072c26701120ce2064c31706e20b6c17c874909021f8c07584cf0712032414782d1047a0392189c313068513b6210846289c30c541a144db86261b9a267c3170a6d0e9e14483a6899b12d43e94481862e1fb223cc43d07d21924276846088e7010412c844509cd11be12c82be88db10642fd42fd884a0bf2235c1c7039217721bbc6e70be10176170837700b911a622084570a120e32233c8770832199a232c63b0f5e1064337444b8196096a1acc359043d10ae36b842b10310d7e212835f0da90fe61868342857f13a427383750e5d04561fc8114839b0afc254864e82bf07340af86f882fb05f426e44358f72201a218c3090eb910b61f18520881b05342e24123891e048c24f4409829a15da200c4b906961f4a1f9c30906850f76101849e87af000c2ae43c9878a138c32c43c787b2127a1e2c3d90a410ef60eb82788757084c2e7405d85fe017419840a58df61d7c157832101490e9e21083b2874b1314243439f898a0a2206bc7b301ae1fc2033c35505ea019c13b41e7895200440f3438f88fa130c262828905e905ce1da8172870701942b2438185b60d9a1bcc11900190da60e5886b0df213740be83f506060da428c853a80e7145c27b80728607072c258830310d50ade1ef85208323064415b4295891a0a52091c01102450d9e245850686870044250433f802213e219cc0110bed0cde00885e2866b00443b2419d86fa06720c9c35303250c461d1833881c30384135404587be127a007c00f0089079e3f281e68617071c239430383fe042e085812e85fb0d5c26b42e989120fac20f85b90765068607081a085cf0c6c3cc42d985c6020417c42b788061da2150c2d908e502363e9808d0f950a1610a86a90b41067618987850b0d061620784ce82ff019442f4015802a052c335412384661c2c3aa4015802a052c2f5861305420a1436e817f0cc60f3403485a1030a08cc2af8641028a17443aa826504ce05c40ce80d909fe048c28a8109025d0ad608f821e82ff046c0bf42a182960a463b68656833f067c21a428b851a1ffa142c14b0b7a00542f5828187c61b7213ec4b10eae17da134c63509521f0a0f9c39f028307540a0404f809e116a0f6c34f0511079e2fb85e309ba01c409384330901068e20c85ca83430674134419b82fa07720c9c34f0621062e0318530830b04640bfc0650b0505a6184865682c707e403f86c90591005643d816302d200520bdc13d105905a609e81f900fe05a439986c904f1005643d816303f200520b4c07f0ca1058e0a585bd029b0f8c24f414b861e12820a0c4bb0916121a09bc48510021caa071c0630a81037e38a866a808b011427d40db86021c52061c4ad080611c429480d901c21412046c2b700bd01f61bd82fe80bf0a2c3e5402982fe148c26d402182d6048200ec0630ac9004e207846c8023004c248801d0cca1c94008858d0636124c2f7807f02f500760098491092617bc008858d00fe1c9400e824b0fa2074c0e88540803b004c24880290cda00442c684930bde0074010814b0cb500a6009849100be19d4008858d092617bc00e80210cb60c14014405f8922004c008858d092617bc00e80210cb60f7c0a0402183f201fc413806510021b7c2a0401d8922004c2e0801d0cda008415a865a803b124400986170042196c182801d0cea00a601480db0ced00a624787a48043004c24884930bde00440b9858c803b004c24885c1002216340d1801d0cb61fe403485a4803b004c24885c107c20502009c4930022004c00e8021005215ec2d6855100c2017c2f8406186360dc421e83e9106a039434684eb08fa062c03e804080bf124c01483df00c200a4249805f0bda004c008857b00420c6c16d808d079217ca046c4b509161a7a02fc4930052004c008857b003a16b41ef802100be018629a85e880bf0c6c1b884930d4a046c04640298042004c014813d06e2017c03f81f90636207202fc013004200a409e80e50022163c00883df00c2162c02f83c90b21017e00880210026119c218805e80c30044014802100260f7c3e6813d019e110c24680de8053008400e8013002215dc03f837106360be423e82db106a16ec2e183090e6d009608d85588043124c0108029004a17b2014c493004205342f540258926008401285eb002600442bd801d0b5a17cc37e83df0be200a406d85e8805310f4067813700ca1562010c029027a004c030807f03f20082030c029027a00442c48061029a162a030c0110026033c21e83f30b1d00a6012801d0b8a16f400e80110aee004c06d85bb005205342df402589260094009801d0b5a17ac0b185f107be131c23380c30bbe086410d85c90b2e) (ReplayFast.packedGroup 6 0xe7e1da83be86ff0ed41bf4085873e0212068c0d101090f0627880848777141c042439d899e02121cbc6bd01090da623c808486cf11cc042435988da02121a6c42b0109079e0f38084868b213404243258e7202120f9c1f301090236046808482f705ec042405f80be0212189c833010902c60588084819f033c042402b80560212175c2eb01090bf636d8084852b0a54042406180c2021217dc325010905960b2808485cf20b404242e390420212167c81701090b163698084857f1f2c0424299902a0212147c64d01090a363f0808484ab17ec04241fd876a1dea0f7c5b5010904ee09d8084827f04fc04241c1887e02120d3c445010906962218084833f10e4042413d827a02120c8c3bb010906161f48084828f0f9c04240e3876a0fba06dc3c3010902ee1e08084811f0ed4341403d887a021201dc39d010900d61cb808480370ed41f64019876a0a3a00bc685010900161f280848007000c37380168007006c00280030612153200bc0db002e051c0474017800a000c05d8551007a00ec01a8019002e038c0f78011030a1adc250801b8036005c18086aa830b154400883f90a8a1284180813681c7001400185310aa2006c0c28561032215341fc80e30a8906460c28561000a000c298801b090106160028003030a0cfc2a6418586fa00140018551030a152c0fc8633068506160a281fd0aa2006c4134147843614e2047c08f0ade12bc2a8801b000a000c06d854d07f2151427185310fce1584071c37105cd036e2a8801b000a005c00186ab104e0c5c1eb83130b05023e2a8803d007600d400c80170aa6023c2b98005000602ee052801b002e036c35540a589c61532042c19f09360b0c3328089010a185c052810306a60e2c1c8848b01760ac40d3828d09ae10741b5828881770294161866506a6122c04487fe814b004417d84ad0cea126c1618665010a185c08180a501121c3c1688677002215a40a281fb037e09c411281910c1e09042f385ef0c060da433c40a586660fcc32d8677093600442b482f3014a170424f83cb07b60b3c33640a58586199419980850c2e12b433a86770936040c0fd81bf04e20644265408581ae19b404285d50936004425080bb0612196a044c30106850216042867701c6180c25780890d9a19b2044c0a50cf2021433b80e30c0612bc24d82c30cca15a404481470bde1694350865b063a14ec0d2867508de040439d87f10f060ccc428843b0f9206120d2c0850cee038c2cd8602828f067c034849a814b038c301822d0149038e24d81a501c619e4034814681c7038c1618665034a15a426081c101ae19b41f582c5053200dc12a82be858b0b0c33284c10ad2105c2108851069a0db423484e485331924378872f08b507061ff85c081c719d40d2814107c2170434180e3093506961308085044616940d281c10b82035c3c541c1893602ec1714185810a19dc3d481850b8219b43408675038210ec1f5841708b502960428677101e021433b87150022127c13380a504c9069604286770cb6034e1a28430810b067c161866506a6126c18e81a50cf2021433a829901a619b2042c0850586199425d868f06a6122c24d831d05fa1f4c20c885103bf0b741b341a5833e0b0c332849b051e1fba0cfc3f30cb502160cf80850cda035e00883c6810b126c16186650912035c04b81a7028e0d5c18e808481af180c06b816b04c20b0c33281a50d1e051c33c419f858619941628675033e0d6422387ab03bd111e0088683093d0d661548446833f180c06b819f0cf10b16301849b05861994008856908321094428834b058a19e40a384b1045a1ecc26f831d0fe90b161a5836d0a52110422b851f071906961ac86d481af035c2ea8141034a19d206bc0d70cf217541618665096a109c347865b00220c2425183cb09ee10ec16284630596214420083d90cd913de1e5845b058b06d43bd40d78baa126c1618665028e0c742458353058a19d421384d701ae069a162c5d5058a0502256c01100890efe0c683be8937004425083150b1910d6244841f0b7210d2071c11b01c50dfe0df841f07d6116c24480770d8603bc2cc83bf0a220a7c0328806859f123435a885c858700440a5426389621aba0efc41d10a1069e25c84b710a1064625784a90c06091433c414789c6196a052c263093618b405240bb80ca04742a040a589521d4405284dc8113191c3168567008f124c24f84a1044e072c24981dd03be12bc26484cb055e0b0c133817108a2051c023808901760dfc0d384fb095a0642069c48b010a0a3c3e9867501a616343f7853e81a715a424584f705b6021414782cf010e034a167c2db059e1c4c059453b87fe1704253853b0cea132420587008a7f0f7c438453b87fe17041f5801108ea11ec2b4853b0766046c13b84a1062a01942c6453b894e1b921ffc1450ef6050217dc77b093d0b8e33683db02810b1622681a587c2170408f868281a30fa4068873880f30b8c03c82fa800312c410086f9013e0284000405780ae1632070c3ff095a0b1427e81a501c10aae155800b001209dc13d82f48a6f08dc13e4415896210520c3c4e7030e0fea1cfc43d108d0166261839e80af015c2ba823b0a421de442483d90dd9015e290805707b2162a02bc519072e08ec24680af091e14dc38a830100d6016416f805705f2121c1b184a7071e)))) (q (q (q (ReplayFast.packedGroup 6 0x192c00b865300c2032405f8584802f21f41c085b70c960614161801506860c0418a83090b0a18f406881bf03f6040c00b82710fe2179411280df012a030c3f940df870216dc43e818503ce193a068c011039a183416d887d070216dc0348065014a07cc15a80d70c85030e0df843505d2100414440bf87f218f204cc3150e0d00be41f865c802b0054017401781a2005a00ac015023e035c331404f83a612aa024c1810285005629280150bd621f4024400f832e1ea4114822b029211c428d800f0822030a024c07f01ae198c17d802f870216f200ac87d00920a042de802f07d61b9c00a866b007a0d140b4858300ca189a00ac049050216f401786e707d6005425484c907fa013c17e811b04ee189c18480650cad013e2468168805f174401780490cc60054112840f009e132436784a7003e19aa024c1590ccd00be2e88337005e21f4024405590760102027c40f086d01260088045024e00543128667009219ac254801102fa00aa024c015005a0eec3318393081e0f641d4402f866e049c0e380150ba2004431285bd09320cd40958667005619ac0168753093d00b60028035072d00ae00884a90ea21374201875f0df60c841578522803f00f4273401b807a139200ac66904b6005425682dd069e12e4245866709ae1f4c1fe866307b200aa00ac525009e174400a86130cd2096c245855f0c4a1904043801f00361dfc1498225049608fc1eb866b0bfe010c25881c9040207fc0af821b02ba05842d0809f0146140427e8513055a03a443b8467005e12dc36c401b8036012200fc5eb0cd2096c00a804f003616f40248667003e1094233401f8cce0044334825b002a184c409820f0bfe08d402785d1038e157c3128641013221ac0d68237096204a437c820102b6058402a80bf01be21dc156821b0b42028c34884ef09fa14cc016801f03320b0420940df896e00ec0cf83fa8133122c33580970daa0b8c0c9803b04aa0dfc08b8166809300443b285bc80371744309801b04fe012443b828905720ac433180990cce06fc23186c50309012600d85d10092037a0dec13d036b0a5416f82e681bf184c04a866704fe026433181ef056e19aa04cc3d5080e0eb2024c4b7091606d426b82f30037012400d4095830a0262024c0df009217ac04a86dc836b0ff420e84370cc502660df8419033e116a04ac3df07b20f4433382bf0cc500060af800080930bbc0c9848b00ca160c1d080488037184c06f848b003606d40ac85eb0916113404a82df03f60b4c034858301320244364409983f600c42c1805107ae1bfa04ac1fb05ea02640328069012a0b4c018858303d201441eb41b588ce135a0acc3df0db9006e30980df09161d2c16d801a813703bc04e401b83f6122c17a8301012a019404d829b0236080c00d850b0a3a04b42f5824903d1006e1e5801b062610c206fc48b08fa12dc0c9808905e9013e00a8613043219a2024c1d1090d005612d8669009e16f400a801102b10056245844d002a0ff420f8419084a119c331875303260b74015c4a506020bd413f83ac802b16f4130848b102600ac2e880150cd60b1436a819306ba087c1028358805716f440982610916084c2ff80df0cd612d401e82c505321b5401583bf03260d6c16d845f073a0b5402484a50d2a0134180862703c2079404e40df89b20ce40de4015832e098400884d9002a1f142c482850bfd013e130825b002219a41ff80df009e168420a835d089a122c36a84cd06be119c33182dd072a0f3409985f4809f06d413080af043e02bc226826109160044215801509b2013c3318395079a10e40c986d5084a119c25282dd060217d221cc2610022005426c804f0cc60f340da84bb083210ec00c84e70d3208142f583fb0a3a0e8418080790b0510c628e85ea885700442c48519009e1424331421d8876039a027c66b083e0fac266883903261c6421d804e836b084c10e85a1036a109c130848b002217fc19c84b50daa064c1ad87810876116c1f5866300320b5421585090b1110ae27388270d290ce613080110cd600543da858881bf19a41ff825b04c2004419c80df0c4e005425a818281bf0ce4245842b0daa037a215c33904c2064c25b818301bd0ce62268261002210942338339082b19ac00a8518867300f4141429184560364133425b80220a420c1c03d030a039a0acc7650ccd039e27384e508b6039c06a82530306096412d402b828a0f4c3a9803d005501c60fd8011044a0ce40ee8071024e09341e180ef004e02740ac83010d390ffe256866681a3034401383d687df01e403643ed80221052192c1f9064906f610e85a080a306f4028437f85b6121a0eac1d503ae0032001c00306fd0da6001836886cf000c1b340ef800603ba030c00300c104b6001812c87d3000c3fb428f80060a3a1f3c0030c910f96001861e8353000c0d44277800609da152c003054909ee001827a8537000c14d43d78006183a12ec00304b90966001825884a7000c12943c38006179a1dfc0030bb10a9e00185cc8483000c120404180060102052c00300ce1574130829b054a0a9c26c848f002a029424583be80cf0fe42a6808706860c04319806709e614f21dfc37d063a064c155407d8e5601fc18d807c80cf000c13d848d00ce01aa186c0030aba09dc13d8301061a18cc2a6848b09e90ed6220824d09d5) (ReplayFast.packedGroup 6 0x3440aa81f90a9a04442d140d183f21cca059c1730065026e361809a811f066405c82ba80fb0544138403783f2054c01383d703e1007610d801c806704f40fc85a3006600dc24281d303a201fc175824b10020a9403e403387ae01fc175400d85860fcc32e84e10b1e030c01985f1001a19ec05f848b05b61ffc413807f10020be40a08203032e011c05940338452089c019858f01ca0d0a019c2290392034411387a90b8615ac36e83f30cba004403481ff0b4e04240ee829104ca06840b880330a2e04bc08d808e84530fcc32e800d0cf60b0c30284bb011202c4006867b09760fcc32e82c3017e122c114866f08ca0b7417a83af03aa121a114c01107460f72068c011093e080c1f9865d001a19ec1618047062202c2006c2c3001a005e270858e801b0044006814d0b8500361f9865d04fe123406180d100ca00341cd82290be2005c302838f03aa0dfa114c1f903a204d42d140d184fe0fcc32e801101d203440c087cf045217c443c81bd07ee071200bc6310ad6005a078c10101e2010213fc203028108f616f827a845308a413084c7044705ac111418d84221394026818d03c108e605b8106831b0964129818d089508b606f81930f9d08a6249849f0bae08a41f185c28453047c10141ff80ca00320bac06506f1052e0818270827707d409e8856819f070409d80ce824f035c33940b1891602fc26b403b8bfa003e008887d001e197401d87650b7500ee00784e10b0e00ec11282270bd207e419286ff108100ee32e8011093e0f5432c811f0d02173a016c5050cb1007e17d807702f5003e008814b0ab6188401d865f02ea198401e80170bd202c4270800f0b9e08e408b801f03fe12f407d85ca801f0514008855b0c42003c093802d10de127a0ffc23d05ce08e200fc03d0532007c1b3822502ba1ea40ff85cf047a117a058c5bb0162068e270858681630f0409e81f9090608a405841758076197c257844d0022156c310842d045a16ec00b85e909ba10cc0ba81c505a6173a01dc4c704fe198421682970b76037c0c982d1030a068c01d83c90912201a13fc03d096a09fa173c12b0579087e0b5821e8193032402042b187660ac422c42d5822e006a169c6cf0cb10b460c980df0b9507be0c9832705c20ca417f807f03dd08d60e584b1046a080428b83230a4e01d2165c48f0ea10af61df845e81e703cc0828040855f06741a14297852e197a156c3ab0bf90a5e1e4826f808e1f4a131c3150e29068e21281a2848700e40f3423d8852106c2e5423989d6096427287e3037612fc2e5421181fa13a20ffc3bf07ce173c3d485ba82eb004424f817507b219620bac75f074612a4008816b0c4205d437d816f0676167c26f822d042105d62548621064213240b7c2af07e209ba0b2c19301be0292046c0470119048601a819f0e12105c26183fb02ca001c087827681f304140798262808f08e404b84bb01f2011c08d811d024218442d8848f0ee5048627185fd0b761f142e74047808e03e411c861109c6025a023c0f9012e12dc25c80a5055a134411c84bb094e090c023814505960484002816f057d011e247823d039208b427186210b76047c0ff820109be1374132832307ea20fc0ba4017802e011a007c017001d000600b800081c3005c070426f802e0a5a12dc0170a0500ce00b8032848f005c27f4243812e123c43c423d89c617f207cc0f9096e12e40a2821910e608e42698097091e1e5c3b9865d0f8e1dc42c38301061e096a0abc0fb033103e60ab8247002e086425d85af039208e42dd821b0b2a16ac2d982ad012e129c18482bd0242042407c84a50b5a0f4411b886b03fe05dc0978161048503e6268847b05a20f2c1ef80f90b860ac4231826f04da08f2168c2390a6a16ea003c0070241091e0ab824709a211ec1f581bf0e7a03e2123c21904360ab411c80970976129c123801708d614841ef83d10cba18142eb85f10c62169c1848237057a21ac0ff817702c2090c11a4247812e123c08d829b047207d4123865d06121c1c166c13d0e65091e04b84b5096e129c0fa8843044a091c2248365038b04f4067415789a2025c25c84b70976129c23f847b0912002400585f90f8209dc1d9814707d605540ab87cf06ca125411281eb004900fe01f81c48597138c2dd87970cb902963d680090016029211cc4b709720a2423d823909a203e212dc0fb04b50b06196832e857303cc02042b581f603a40e6429382ba0f0a026c1e1009a0732142c0fd0fc50a0622b84e484ff03f4272427d839a0664066810504c7010415381c108c1096e081819884ab125c13e4235846e0c0a001c1fb000505e62588178818312c4060422b84c203da114c03706d1081614e83a680a303fc02841f3892e098a0f7c37d063d07a61be836083cf0df416a41e586fa0dea00ac38d002907861c58014839b0e2400a419987220052080c10100290416082801481db03b400a40f181e20052079c0f30029065e1b5801483270d2c00a418186920052081c103002905f618b801482d30c6c00a4167870e00520afc2cd00290576168801482b70e1400a414986e60052095c375002904a61b78014822f0db400a40fd86e2005207dc2cb002903a61a8801481bf0d5c00a40d186aa0052064c0fb0029030e18e8014817f0d4c00a406181fa005200bc4ad058600541c085b710fa)) (q (ReplayFast.packedGroup 6 0x440bf876d0cc105be10681ae81cf07d407340dd81ba08540d7416d89c2164a030c061035d05ae1e583cd07aa0f6c092815d007a11820b1c6fb09521374165832102dd0586121845c827703ec276413189b212cc0988066825b16441fc865e824b00342e140678016019a084c1090cb1019e00480670ab900760b5801c80a70af4029403f82d600fa017c16b005d04660b58872800f05ac003411582d61452085c16b022903de1f4805281df06a402940c981ee014a050c16b0311027e1df8052813306ac029403182d600c2047c16b085d01ce0b5812480e305ac110406d884e014a01bc1b700a5003601b858f00da21f40068619027617c402cc3150dcd00de43e806d001a18640fd80710cf601642608245006e0c3c039403785c600da039c00d0c3200041bb40598cfa1bec0a083cb0232169c25486a10cba21f403683fd00e600d424682fd03aa01641bf40738ece05d4029407180da0034107861880db0b0c09a80710be201cc036867d091e04d40fa80010b1e142404c80e70cdd01ce09a80010b1e01cc23f84850022142404c82950cdd01c63028119039601cc09a84e10b1e01c433e8493011d01c604f80710191027e08180c3036604b4110812b017e0782039c65d02c21e9c32e816102da163c0b9867b0c0a05840e581190b4e058c09a814502f619f4258823710d606b4077820102ee042c04f80a100e505ee25a821104da01c20b9c6050232169c353865c82db0c1437341638e2e19720b0c65d0be204d400083f90b1d01b60fa824b04ae01b43b741198232005a09ac00d0c310466034865d001a1864000830906ed031e18c87ff00ca09da062c0c70189021608c8052804700440458023033a02143c3858e810b02142bf821b0aea04d42c580230b0e0bb40454135810a15fc011808b083e09bc10d808d026a00640df83eb08c60acc0f781e882ab08f40e984868047008c09ac57707c61bf404540238046035c2c540238116011c0aa81d305be188c011826f0ada163a042c08b055e0044204814100ae164c25a80850b1e0f3c1ea813d036a162a042c3cb00ae164c09a80850b1504d602b8593096a098420f813504dd057e02b857e82a3065c0f0409b82be0662045c011011601142c7408b8136164c02b857f01160864137821b0a5d022e05f816d017e161c184808d0115029e1f588068137054404d84250832029c08b816300c615fc01984b5084e11340b0857b09ca13a422080890d31058e2128419014e045c25a8280813712d40b9809b092202c426c816282e712d407e801b09ca1154058816d8e2e161a0a8c28502a1058e2c38593096a1c5c18480930ee215da0b0c58f0926109420f8419014e05842c384a10602010a0b0c49309f2107c2c58419084a029c1fe80570b2612d408b8437003505460c98160826b087401140858d26004401e80850afa05442c8816308f611d425e84bf014e05cc2c5816d095e13ac12c84c9037604d20b9c00502e310841584163810a15f40a88591095e0044372816282db0f642a380fc82c70b5c04d416181be029a0a8c4b5007a0a0c0918161083205420b0c4b501260b1c2bb4151884a029a091c0fd0035020620c84250149015e38a823b091e015c0a8858f01020c3c05f826f0d16162a040c057010215dc1e98520810316441e2858b00ae08ec091857b06020064355808102ab046c2ae41238952048c02b4153861e1c520a8c28700ad04e62118052826b103c029413189160d6c36a412f84de0afc0f6808c823f131408f40f981f2118c00a8129054d047e1f2837e823b047402941138016002413c410987f2162a082c11f00a503260fd814a806f00dc06484e881df072c11b86f881cf0b340bd406d825601b2072c1b900a5034612c84e8819304ac09640bd8416014a059c21300a502ae10b8052811f0b6c04740a38432014a04bc0b1096e12e40528096813b05f4351409b853200f422d82a701cd024e14c803d030a060c096845a811f05f429b408981da032203ec0bd03cd01e603c821b0c2101e610d811280b708bc0cd405380b6014c3b585c880b7173c1a18141062a15e41f183d90b56174c032805a80db04b401b4063876a03cc00a405387020d0c02983150af1016e08d852a80a7000c2d54043869e12e40ef4037806e0ae41384037820a09c2019c1170326005200ec101011d000e04481f900fe1b24001872b00f209ea001c1f9026e02ac2d140018002024c01b4001806607e400080d100fe168c3998019013607c4364848505fe05a412582a503c9000603f806303f204e4077809d0602014c019849100fa000408f8219105619c2000c05305ca04d40fc813901de0274031807d003a01b402d83d70086078c11f824b044a0c040a88155006612442858221008e1224001848707620e6426b80a300021e4411640a38f2619f2000c49100021e4430240018922072425883650ad618c42d385d700021be40bc84df0a1a05840b6407d847e092c09a84c7045608840c5875f067a05a2031c1f9027203bc03e405383f202cc09880ef01ca058c2a6805303a601dc04e863f00c6167c051810903e1028e33083010ab600cc248822507ae08fc02185fd039212c410080a3013e13740bc849d076e0a84123410982a207e413840e583f20434371812d01a30924414409b83f2026a059c1550166) (ReplayFast.packedGroup 6 0x9e013824080c7123c08d840c80a3018c138401d8296013c120815d003900c60a5804f006209040ae80508123005404e408d8122023402040b5816e05d405a407d80fa01e40ec40b9810a026205bc47b00fa01e405ac113017501be1618008808f0024023812f083e0014037819f00d102ce00a81e08163020404b40a1802a0282054c3070afd01360f0804d01520102057c0af044500c60578030815b02bc05640a981da06ba053c0b9035d029607a81ae8147136412f40a189ca049a04cc4e9024d025e2738126812b04ac0934093834a049a048c24f024d023612681268113069c0934087848a049a042c24b024d020e21d8126807b00f4093408184a2049a03ec4bf024d01e625e812680e71304093405d83a60172038c005024101be244834c80db12341c7400f89c6003a02fc00f0c21016e08b812680af020c0a482f8809f02bc038403b891a0a7c102402f800a0e640cf80da805b0cfc0074013904a161a007c87d002609840078127005a048c256813480270c3c13080130e6e04d2009c2c70b760c3c0098035001e049c1e086e70bd100b6007812704c213040714013805e1964130802d026a013c43780570076004c32f403b801e049c162803b0dba09442f4404f80b617a4027865880b7000c0d140578d261962017c02f10de0502017c65909c2161c01783cd0dba000c2f4402f89c2161c32c802f0bd2013e1ec86dc805f07e409e804f010a1532007c3c904c6015c290800f005e0f8c2dd8621074600ac2f4811b0a9a01dc1e882fa805712a424782330996058c254848f046613740e3833700b60ee4015402f891e127c00784a9091e0f841e785bb003e17a411986ad089e1372007c2610cbe10b42dd805f001204d40078057079200bc035c1590bd100be143801e801f01ac32f805f00120984017800f0bfa0374135405f8cbe003c2fe8215035e0f2402f87f880d7197c00782ac80bf063c21685bb0cbe003c2fe84bb09b20984059802f0012107c1f5821504de118c22d82b303d20aa4195811b01420f94104839f00bd01a603e845880c70f5c136815d08c5017616082f105b1015624682fd0382067c0798289030203e40ae804102520bc40f04049809205840a14053839e0e92025c1f700fe0c4c164404382920102019c23710d603040bc83ed03e60ee411a401b846e095200ac0fd024d002e0b481508013002c00a800900dd002e10d800a801305a4004800b020605ca00ac48b0012064c137829d02fa0a2a005c009002a064c137800b0116030c02140158012064c13780150065002e0048193002a09bc00d800b0012064c0cb84b905c20cc405a81e0803700540938009032609bc00d848b0791006e04380090326065c25c82e10662005413784d700da087c054800b03c20134083400b824e05f41e44009802a049c004848f0102014c05f809701f6002c00d804b00aa21ec0e680cd0471015600d800b002a049c004808100a602c425d806901e2087c04c401b802a049c004808100a602fc04b80fb03320c0438a81268017005409380090102014c05f809701f6002c231845f0322006a029c015024e0f24005826f0912107c01a800501be02fc403400b802a049c004800b04de02fc0b284e3102601542dd40338792049a005c015024e002400c800b014a05941e4801b82fa1aac0ab80b701221e52005c015024e106414f809707910026005800903fa002c004801b011a0024005803307c616fa019c3d90015006e05f826f07c60f642df400980160f44019826105ca01e40df800b07960254029846301f6002400d806a8067002c226805d012a00cc02e8095037e002c1e58463011a03ec1ec81d880bb0f44005c00b01160054093848f0545002e005805d00c5019e43285ac80c702540518419096e0a7c058805f00e50176005821b083212dc058816900320fba02ac419053e0e6424480a680170054093848f00160154151808a80ab037c081813302ad002e0058009094a0c3400d83090b95006e05f80c309160aaa00ac0fd00360054031829300b9014e226803387b21eba00dc4d5002a01540338055002a006c0798033011212d4058805301be0b443e087170125015600a815d078612d402a4089802a12d4044815d0786015602e812b00a9022600a84b50162014c033886505a1019e07e8062803706c43cd4015802a037c07e8066802b03f4029801b0016002413c827b002a0bda033c015096a063200dc015096a045c0c9818c802b03f425a801502ba03440b4801a80bb12d4274401b896a006c00a801902ce03ec029805d00cd005625a84e9021e032c02980890186040416880148113032c1808053096a022409880e305a209443e980150bd2042412e816b0a3902260658039096a006c02983fd083e109403680670066022410f8115086e042208ac2070aad032e02984b504a6043c07180bf0162030c00a84250196041c05a855700cd043e1fc81690115014e25a843b00a61392071c03b0c21014e25a8419087604ac0bd871908be0f9c029835907f60e640714053825610ec20c817b096a014c273810f022905ee0958419096a056c0ae86d5008211dc0c34177854e052a0bac2d5024d05b641780aa81c31d7c1a0814e815702ac0d740d9832a038406c823104cd049e093816c82e7064c0a84127824e0e042e34127824e))) (q (q (ReplayFast.packedGroup 6 0x1401a403f805e000c01f803c808317cc3ba85c4807f1dac033403d885a16ea007c00f0a1d00be008802f008100d601f8475006a00f407880b68083000c3b6805e807f00f4050402f858600bc0088016805f00bc00183f300bd00be00182c302de00ac017803b87e6197a017c0ad005e203c006402f83f601840df8271019e028c06a804c8057000c27181a280531e7403b8342804f0cd432e4025807a001405c80e508b5006619f865e8007000c003c0470015000e0128003000e02bc0a740038032000c00580b3006a00f4002803b01720a3405d80b701ae009c13c4025804a0062010c40b012d00660108019000e013c0a74021858600640018029004200bc2878135007e00ac2f9403f800e0cd42d985490b5a03640a7402f8052008401a8007018600bc0398103010e00fc04c807d012a046402080e9013500ae01481590cf5008603980b3006a039c010809301b608f424383e503ae038c14d808f017900a60398035007a0014010802f0055008601a80bb01660d14010400b8022002a00cc011000600a400c800a805f02cc08f4019800a0062014c0030022002c056804880430ef41bf4003806a000c02180290096143c01085c50f8a181c0298045005702cc01a8005007600aa010c153005e001c0618020805f203c09a4021800a00d401d804b000e02cc413807f05b60be409b82c10226008409f802e8097007c0034045856e04d2014c003091e00a40058007018602cc00280b900fe0b6c02b80df05f2027c063815b08c500a6001848f001602e40144043800600960258006804700cc29040038006178424781c704d1001e012800709c2008a003c011000e138402180450aee1d942c7800505860062022c591000e009407680f7007a01cc2c7859b0af9010e27080ad070215da003c025000e008c247806f062a00cc2514007804a010c131859102be12a40588577008a0cd42c784c907fa001a022c15f016215dc05383350b1d009e0598035004e02f2003c0b3016200d40028055017a0a34003827680870094187881b02be02c437a8576805701c408c4029816600d4002803b00d202f406f819f04ee009e02e80e2804b00941618026804b009401440278116002418a80330949009601385e10056009401385e1092609d413984a9061500ae01385e109b61602013c4c700060b0c03c80258022009427087790db900960738019008a003200cc035007600f400c80b4802f051404680450249002e019849e8007005c00580030705002e00b800b004e00ac0328025070216b2015c043101e0194015850f01b61552013c0e1002f002c270815e801700d400b80270586040c03180650aca036c08682b70cf6001401d82cf0232060400540638586004405380450cf5009e0138063056e17c2031c02700661b72021c0c30166037c11e875f0666019413b82f480670f8c1ef8124804f005c019804302a6030c0a78027085a16b2013c10303f606fc012814b10c2009c0274043814e20bc2294033800a004401a80b3038e1d7c19986fb0a421c541fe80bd00ca0c3c1f182770066036c088806d0b5d005e00b802989c2164200dc00504fa07840ae8042802f018c00d8017002203ac22684a9002220bc3af83470676100c12d80290a5a031403a401789521fac00b401b8e2a0c0418a862f05b6006c044406380c60adc00b4063814e02440b680a68007018c0014047808e000a06bc0dd000500ae06b802a807700ec001405580aa000a017c02f000503de0de8002819f033c00140f58276000a078c171000503b60e2800280e301c4001401f803e000a073c147000500d601a8002800b00140014025804a000a071c2890005037e08e800281b7046c00140bd8766000a05cc139000502ce246800280a7000c24682dd00a502c607380028093000c01a8005027200f401d804901b502b60828002814f000c002813901ca015422d406d800600d4246817d00da0dfa04bc51b0b5d024640d859080f701ec11f804e811305bc2be408388fe0a3a040c5bb000217a203cc4e10af501360b480a7009901de18080b280b70a3c04a847f017100fe03c8093012d005601e8015009d007608181f7010a09c403d804f007e01cc0e786e1003a016c03b80ac80fb022404b400380220f1c001401d80e6005404080df0411006603c80830141005603980b08007038c338807d00060d041878758800703b400185ed017a038c33885ed00fa005425486a10cb20064048827f01da06fc0fd80c3003903b60788014812317b404880bd80b2162a048c5ed01c619c400a801900fa02f430086cb066612a435086590186098435981e106c607ca00cc0e30ce200443148615093e00ac35684510df50056076801500071384001858a802b17b400a861501da09fc04680190e2e024432c40158dba0f441f9865901ea13842c580c3007a005207ac0e30ce201f4314856301b219ba03dc1f702ee013c03d86e081e310b42df407d81e201f2046c1bf030a0232078c14f00221db432c402b80561b72071c2c301c503b6008814d0b7d038e004827e80fb13842c5405b80b602e200ac01500fa0282046c03d08c221a40ae808c80fb0ad403e40df821607aa06ec399023a055407b408d807a023405b80cc81a3070c13840cd807a025a065c83d051d03060428270817f000404ec8650b89) (ReplayFast.packedGroup 4 0x1403d8016800b00041308003000a03240134005820607dc00280b901ca014200cc003105e006200bc7e9004d003600480130002000c052800d002e05bc0558021017e197a010c02710ca008409240238f1e009a00bc08503ee03340688082801b004c00480010006005c00d8023014a076c00180290f3a07dc000807f02d2003401c8830805310b40404017802600240008003002e006e04e865e802f004c3c7800903b6000c16380808027004c01580170006017c0088043005d005e001801300be04b401680a88027000c00480130cbe1644008801a8027002401580030052004c05880d3002d004e19f8012805300240158003016200c40218029004d00c60088003033a1282014c0610051006e05885c507c61012009c0130cbd0036079816900350026161800d0012002a017c79f026900361618011006200343b680178006010c013400d806200bc00180110586005c32f80350f3e003201ac0e70069005e00882c301a6000c00b805e806300bc00180310082000c3f4803c8063000c01d8003005e12a401886a100bd00c601782c301ce000c3f485e9015a00fc018806b001900c60fd81bf01ea00c201fc0590b0d00be01f802f00060b0c02180448083010432f40458066009c02283350e3a17c2022c76b0b59009e01385ba8087)) (q (ReplayFast.packedGroup 2 0x1c00280090026007c0018001001a010c005400d805a143a002c0090026007c0008003001d0006009800903ee003400280850002032c07f80d1095a19ea000c0010006004400e80150045004600881f70002000c01280270066219c08180c1006e016c0774005801a004c00480010006006400d80010006) (ReplayFast.packedGroup 0 0x10fa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2403052 : (runProg 6 (evenMask 217) (s2403052,get4 s2403052 0) p2403052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h26 h28 h36 h58 h60 h64 h74 h82 h94 h100 h107 h123 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2403052 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1470 u30 30) u157 157),Z2758,Z4059⟩,⟨(R u107 Z535 107),(R u36 Z1724 36),(R u121 Z2942 121),(R u107 Z535 107)⟩,⟨Z802,Z2223,Z3386,Z802⟩,⟨(R u71 Z1161 71),(R (R Z2460 u64 64) u176 176),Z3946,(R u71 Z1161 71)⟩⟩,⟨⟨(R u36 Z159 36),(R u94 (R Z1551 u90 90) 94),Z2791,Z4085⟩,⟨Z605,(R u101 Z1895 101),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188),Z605⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u37 Z2278 37),Z3661,(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨Z1199,(R u121 Z2532 121),Z3973,Z1199⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1581,Z2841,Z4118⟩,⟨(R u7 Z720 7),(R u101 (R u71 Z1988 71) 101),(R u121 Z3144 121),(R u7 Z720 7)⟩,⟨Z961,Z2345,Z3868,Z961⟩,⟨Z1227,(R Z2641 u123 123),Z3994,Z1227⟩⟩,⟨⟨(R u65 Z430 65),Z1606,(R Z2910 u128 128),Z4139⟩,⟨Z772,(R u121 (R u107 Z2102 107) 121),Z3253,Z772⟩,⟨Z1032,Z2377,Z3926,Z1032⟩,⟨Z1368,(R u60 Z2665 60),Z4036,Z1368⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1499,Z2767,Z4064⟩,⟨Z553,Z1755,(R u121 Z2977 121),Z553⟩,⟨Z811,(R u60 (R u36 Z2237 36) 60),Z3425,Z811⟩,⟨(R u71 Z1171 71),(R Z2482 u128 128),Z3953,(R u71 Z1171 71)⟩⟩,⟨⟨(R (R Z189 u66 66) u100 100),Z1555,Z2795,Z4091⟩,⟨Z641,(R u101 Z1901 101),(R u57 Z3106 57),Z641⟩,⟨Z919,(R u101 Z2307 101),Z3670,Z919⟩,⟨Z1210,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3979,Z1210⟩⟩,⟨⟨(R u71 Z367 71),Z1585,Z2856,Z4123⟩,⟨(R u71 Z736 71),(R u36 Z2028 36),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u71 Z736 71)⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),Z2356,Z3899,(R (R (R Z991 u18 18) u28 28) u148 148)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z2646 u123 123),Z4000,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u74 Z479 74),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2921 57),Z4151⟩,⟨Z783,(R (R (R Z2140 u10 10) u58 58) u170 170),(R (R Z3260 u123 123) u128 128),Z783⟩,⟨(R Z1072 u69 69),(R Z2404 u43 43),Z3930,(R Z1072 u69 69)⟩,⟨Z1388,Z2680,Z4041,Z1388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u94 Z1534 94),Z2773,Z4070⟩,⟨(R u74 Z573 74),(R u36 Z1833 36),(R u60 (R u57 Z3001 57) 60),(R u74 Z573 74)⟩,⟨(R u82 (R u65 Z845 65) 82),(R u36 Z2241 36),Z3469,(R u82 (R u65 Z845 65) 82)⟩,⟨Z1184,(R Z2487 u128 128),Z3958,Z1184⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1559,Z2804,Z4095⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),(R u101 Z1932 101),(R u57 Z3118 57),(R (R (R Z675 u10 10) u30 30) u142 142)⟩,⟨Z943,Z2325,Z3756,Z943⟩,⟨Z1217,(R u82 Z2574 82),Z3984,Z1217⟩⟩,⟨⟨Z386,Z1592,Z2872,Z4129⟩,⟨(R u71 Z745 71),Z2057,(R u94 Z3193 94),(R u71 Z745 71)⟩,⟨(R u82 Z997 82),Z2366,Z3906,(R u82 Z997 82)⟩,⟨(R u121 Z1276 121),(R u60 (R u36 Z2655 36) 60),Z4010,(R u121 Z1276 121)⟩⟩,⟨⟨Z493,(R Z1657 u128 128),(R u57 Z2926 57),Z4156⟩,⟨Z791,(R u74 Z2158 74),Z3319,Z791⟩,⟨(R u7 Z1135 7),(R u107 Z2414 107),Z3937,(R u7 Z1135 7)⟩,⟨(R Z1392 u123 123),(R u37 Z2703 37),Z4046,(R Z1392 u123 123)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u94 Z1541 94),Z2781,Z4075⟩,⟨(R u74 Z585 74),(R u101 Z1889 101),(R u57 Z3014 57),(R u74 Z585 74)⟩,⟨(R u82 Z891 82),(R u107 Z2253 107),Z3506,(R u82 Z891 82)⟩,⟨Z1194,(R u121 Z2519 121),Z3965,Z1194⟩⟩,⟨⟨(R u71 Z321 71),Z1568,Z2833,Z4101⟩,⟨(R u94 (R u74 Z697 74) 94),(R u101 Z1937 101),(R u121 Z3137 121),(R u94 (R u74 Z697 74) 94)⟩,⟨Z948,Z2336,Z3823,Z948⟩,⟨Z1223,Z2601,Z3989,Z1223⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z1598,(R Z2906 u128 128),Z4134⟩,⟨Z761,(R Z2086 u43 43),Z3211,Z761⟩,⟨Z1021,Z2371,Z3920,Z1021⟩,⟨(R Z1282 u90 90),(R u60 (R u36 Z2661 36) 60),Z4015,(R Z1282 u90 90)⟩⟩,⟨⟨(R u107 Z523 107),(R u101 (R u65 Z1698 65) 101),(R u121 Z2934 121),Z4161⟩,⟨Z798,(R (R u107 Z2219 107) u123 123),Z3328,Z798⟩,⟨(R u7 Z1145 7),(R u107 Z2427 107),Z3941,(R u7 Z1145 7)⟩,⟨Z1428,(R u101 Z2742 101),Z4052,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1472 u30 30) u157 157),Z2762,Z4060⟩,⟨(R u107 Z538 107),(R u36 Z1726 36),(R u121 Z2943 121),(R u107 Z538 107)⟩,⟨Z803,(R u36 Z2234 36),Z3388,Z803⟩,⟨(R u71 Z1163 71),(R (R Z2461 u64 64) u176 176),Z3947,(R u71 Z1163 71)⟩⟩,⟨⟨(R u36 Z160 36),(R u94 (R Z1552 u90 90) 94),Z2792,Z4086⟩,⟨Z609,(R u101 Z1896 101),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188),Z609⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u37 Z2291 37),Z3663,(R (R u82 (R Z915 u66 66) 82) u90 90)⟩,⟨Z1200,Z2541,Z3974,Z1200⟩⟩,⟨⟨Z334,Z1582,Z2843,Z4120⟩,⟨(R u7 Z722 7),(R u101 (R u71 Z1997 71) 101),(R u121 Z3149 121),(R u7 Z722 7)⟩,⟨Z964,Z2346,Z3895,Z964⟩,⟨Z1228,(R Z2642 u123 123),Z3995,Z1228⟩⟩,⟨⟨(R u74 Z467 74),Z1614,(R Z2911 u128 128),Z4147⟩,⟨Z774,(R u121 (R u107 Z2106 107) 121),Z3257,Z774⟩,⟨Z1038,Z2382,Z3927,Z1038⟩,⟨Z1378,(R u60 (R u36 Z2667 36) 60),Z4037,Z1378⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u94 Z1528 94),Z2768,Z4066⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R (R Z1760 u66 66) u100 100),(R u121 Z2978 121),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨(R u1 Z823 1),(R u36 Z2238 36),Z3428,(R u1 Z823 1)⟩,⟨(R u71 Z1172 71),(R Z2484 u128 128),Z3954,(R u71 Z1172 71)⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),Z1556,Z2796,Z4092⟩,⟨(R Z646 u69 69),(R u101 (R Z1904 u69 69) 101),(R u57 Z3110 57),(R Z646 u69 69)⟩,⟨Z922,(R u101 Z2311 101),Z3701,Z922⟩,⟨Z1212,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3980,Z1212⟩⟩,⟨⟨(R u71 Z368 71),Z1586,Z2858,Z4124⟩,⟨(R u71 Z739 71),Z2051,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u71 Z739 71)⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),Z2358,Z3900,(R (R (R Z992 u18 18) u28 28) u148 148)⟩,⟨(R u57 Z1248 57),Z2647,Z4004,(R u57 Z1248 57)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2922 57),Z4152⟩,⟨Z787,(R (R (R Z2141 u10 10) u58 58) u170 170),(R (R Z3262 u123 123) u128 128),Z787⟩,⟨Z1076,(R u107 Z2409 107),Z3931,Z1076⟩,⟨(R Z1389 u123 123),Z2686,Z4043,(R Z1389 u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u94 Z1535 94),Z2774,Z4072⟩,⟨(R u74 Z574 74),(R u36 Z1834 36),(R u60 (R u57 Z3003 57) 60),(R u74 Z574 74)⟩,⟨(R u82 (R u65 Z847 65) 82),(R u60 Z2242 60),Z3472,(R u82 (R u65 Z847 65) 82)⟩,⟨Z1187,Z2488,Z3959,Z1187⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1560,Z2806,Z4096⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R u101 Z1933 101),(R u57 Z3124 57),(R (R (R Z678 u10 10) u30 30) u142 142)⟩,⟨Z944,Z2329,Z3810,Z944⟩,⟨Z1219,Z2588,Z3985,Z1219⟩⟩,⟨⟨Z387,Z1594,(R (R Z2880 u64 64) u184 184),Z4130⟩,⟨(R u71 Z749 71),(R Z2058 u100 100),(R u94 Z3194 94),(R u71 Z749 71)⟩,⟨(R u82 Z999 82),Z2367,Z3908,(R u82 Z999 82)⟩,⟨(R u121 Z1277 121),(R u60 Z2656 60),Z4011,(R u121 Z1277 121)⟩⟩,⟨⟨(R Z515 u43 43),(R u37 (R u1 Z1677 1) 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4157⟩,⟨Z794,(R u74 Z2161 74),Z3321,Z794⟩,⟨(R u7 Z1137 7),(R u107 Z2415 107),Z3938,(R u7 Z1137 7)⟩,⟨(R Z1393 u123 123),(R u37 Z2710 37),Z4048,(R Z1393 u123 123)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u94 Z1542 94),Z2783,Z4077⟩,⟨(R u74 Z587 74),(R u101 Z1890 101),(R u60 Z3060 60),(R u74 Z587 74)⟩,⟨(R u82 Z894 82),(R u107 Z2256 107),Z3545,(R u82 Z894 82)⟩,⟨Z1195,(R u121 Z2523 121),Z3967,Z1195⟩⟩,⟨⟨(R u71 Z327 71),Z1569,Z2834,Z4102⟩,⟨(R u7 Z710 7),(R u101 Z1940 101),(R u121 Z3138 121),(R u7 Z710 7)⟩,⟨Z950,Z2339,Z3825,Z950⟩,⟨Z1224,Z2626,Z3990,Z1224⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z1600,(R Z2907 u128 128),Z4135⟩,⟨Z764,(R u121 (R u107 Z2093 107) 121),(R (R Z3232 u64 64) u191 191),Z764⟩,⟨Z1023,Z2372,Z3921,Z1023⟩,⟨Z1341,(R u60 Z2662 60),Z4016,Z1341⟩⟩,⟨⟨Z525,(R u101 (R u65 Z1703 65) 101),(R u121 Z2939 121),Z4163⟩,⟨Z799,(R (R u107 Z2220 107) u123 123),Z3382,Z799⟩,⟨(R u7 Z1146 7),Z2432,Z3943,(R u7 Z1146 7)⟩,⟨Z1437,Z2748,Z4055,Z1437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u94 Z1475 94),Z2764,Z4061⟩,⟨Z540,(R u36 Z1728 36),(R u121 Z2944 121),Z540⟩,⟨Z804,(R u60 Z2235 60),Z3390,Z804⟩,⟨(R u71 Z1167 71),Z2463,Z3949,(R u71 Z1167 71)⟩⟩,⟨⟨(R u36 Z161 36),Z1553,Z2793,Z4089⟩,⟨(R Z621 u5 5),(R u101 Z1898 101),(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188),(R Z621 u5 5)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R Z2299 u173 173),Z3665,(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨Z1202,Z2553,Z3975,Z1202⟩⟩,⟨⟨(R u7 Z339 7),Z1583,Z2850,Z4121⟩,⟨(R u7 Z723 7),(R u101 (R u71 Z1999 71) 101),(R u121 Z3150 121),(R u7 Z723 7)⟩,⟨Z970,Z2348,Z3896,Z970⟩,⟨Z1231,(R Z2644 u123 123),Z3997,Z1231⟩⟩,⟨⟨(R u74 Z470 74),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2919 57),Z4148⟩,⟨Z777,Z2117,(R (R Z3258 u123 123) u128 128),Z777⟩,⟨Z1058,Z2385,Z3928,Z1058⟩,⟨Z1379,Z2674,Z4039,Z1379⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u94 Z1529 94),Z2770,Z4068⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R (R Z1761 u66 66) u100 100),(R u121 Z2980 121),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,⟨(R u82 (R u65 Z840 65) 82),(R u60 Z2239 60),Z3443,(R u82 (R u65 Z840 65) 82)⟩,⟨(R u71 Z1175 71),(R Z2485 u128 128),Z3955,(R u71 Z1175 71)⟩⟩,⟨⟨Z261,Z1557,Z2797,Z4093⟩,⟨(R Z647 u69 69),Z1905,(R u57 Z3111 57),(R Z647 u69 69)⟩,⟨Z926,(R u101 Z2313 101),Z3752,Z926⟩,⟨Z1213,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3982,Z1213⟩⟩,⟨⟨(R u71 Z369 71),Z1588,Z2859,Z4125⟩,⟨(R u71 Z740 71),Z2052,(R (R (R Z3183 u30 30) u58 58) u190 190),(R u71 Z740 71)⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),Z2359,Z3902,(R (R (R Z994 u18 18) u28 28) u148 148)⟩,⟨(R u57 Z1253 57),(R u60 Z2649 60),Z4007,(R u57 Z1253 57)⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R u94 Z1634 94),(R u57 Z2923 57),Z4153⟩,⟨Z788,(R (R (R Z2143 u10 10) u58 58) u170 170),(R Z3263 u123 123),Z788⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),Z2411,Z3932,(R (R (R Z1102 u18 18) u30 30) u150 150)⟩,⟨(R Z1390 u123 123),(R (R Z2694 u100 100) u124 124),Z4044,(R Z1390 u123 123)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u94 Z1536 94),Z2776,Z4073⟩,⟨(R u74 Z576 74),(R u36 Z1837 36),(R u57 Z3010 57),(R u74 Z576 74)⟩,⟨(R u65 Z849 65),(R u60 (R u36 Z2243 36) 60),Z3501,(R u65 Z849 65)⟩,⟨Z1191,(R u57 Z2490 57),Z3960,Z1191⟩⟩,⟨⟨(R u71 Z319 71),Z1564,Z2811,Z4099⟩,⟨(R u94 Z681 94),(R u101 Z1934 101),(R u121 Z3132 121),(R u94 Z681 94)⟩,⟨Z945,Z2332,Z3816,Z945⟩,⟨Z1221,Z2594,Z3986,Z1221⟩⟩,⟨⟨(R u1 Z398 1),Z1595,Z2886,Z4131⟩,⟨(R u71 Z751 71),(R Z2059 u100 100),(R u94 Z3204 94),(R u71 Z751 71)⟩,⟨(R u82 Z1000 82),Z2368,Z3910,(R u82 Z1000 82)⟩,⟨(R u121 Z1279 121),(R u60 Z2658 60),Z4012,(R u121 Z1279 121)⟩⟩,⟨⟨(R Z519 u43 43),(R u37 (R u1 Z1678 1) 37),(R u121 Z2931 121),Z4158⟩,⟨Z796,Z2164,Z3322,Z796⟩,⟨(R u7 Z1139 7),Z2418,Z3939,(R u7 Z1139 7)⟩,⟨Z1425,(R u37 Z2716 37),Z4049,Z1425⟩⟩⟩,⟨⟨⟨Z141,(R u94 Z1546 94),Z2784,Z4078⟩,⟨Z597,(R u101 Z1891 101),(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),Z597⟩,⟨(R u82 Z897 82),Z2262,Z3610,(R u82 Z897 82)⟩,⟨Z1196,(R u121 Z2525 121),Z3970,Z1196⟩⟩,⟨⟨(R u71 Z328 71),Z1579,Z2837,Z4114⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1973 7) 37),(R u121 Z3142 121),(R u7 Z713 7)⟩,⟨Z952,Z2341,Z3854,Z952⟩,⟨Z1225,Z2627,Z3992,Z1225⟩⟩,⟨⟨(R u65 Z424 65),Z1603,Z2908,Z4136⟩,⟨Z770,(R u121 Z2096 121),(R (R Z3233 u64 64) u191 191),Z770⟩,⟨Z1025,Z2374,Z3922,Z1025⟩,⟨(R (R Z1363 u28 28) u155 155),(R u36 Z2663 36),Z4034,(R (R Z1363 u28 28) u155 155)⟩⟩,⟨⟨(R u107 Z526 107),(R u101 (R u65 Z1704 65) 101),(R u121 Z2940 121),Z4164⟩,⟨Z800,(R (R u107 Z2221 107) u123 123),Z3384,Z800⟩,⟨(R u7 Z1148 7),Z2435,Z3944,(R u7 Z1148 7)⟩,⟨(R (R Z1446 u90 90) u124 124),Z2753,Z4056,(R (R Z1446 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u94 Z1476 94),Z2766,Z4063⟩,⟨Z546,Z1730,(R (R u121 Z2945 121) u123 123),Z546⟩,⟨Z805,Z2236,Z3424,Z805⟩,⟨(R u71 Z1169 71),Z2472,Z3951,(R u71 Z1169 71)⟩⟩,⟨⟨Z184,Z1554,Z2794,Z4090⟩,⟨Z632,(R u101 Z1899 101),Z3105,Z632⟩,⟨Z917,(R u101 Z2304 101),Z3668,Z917⟩,⟨Z1205,(R (R Z2562 u58 58) u178 178),Z3976,Z1205⟩⟩,⟨⟨(R u7 Z342 7),Z1584,Z2855,Z4122⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z2000 71) 101),Z3158,(R u7 Z725 7)⟩,⟨Z977,Z2349,Z3898,Z977⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z2645 u123 123),Z3998,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u74 Z473 74),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2920 57),Z4149⟩,⟨Z780,Z2128,(R (R Z3259 u123 123) u128 128),Z780⟩,⟨(R Z1070 u69 69),Z2392,Z3929,(R Z1070 u69 69)⟩,⟨Z1384,Z2677,Z4040,Z1384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u94 Z1530 94),Z2771,Z4069⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R Z1814 u100 100),(R u60 (R u57 Z3000 57) 60),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨(R u82 (R u65 Z843 65) 82),(R u60 (R u36 Z2240 36) 60),Z3449,(R u82 (R u65 Z843 65) 82)⟩,⟨Z1182,(R Z2486 u128 128),Z3956,Z1182⟩⟩,⟨⟨Z264,Z1558,Z2803,Z4094⟩,⟨Z652,(R u37 Z1913 37),(R u57 Z3112 57),Z652⟩,⟨Z940,(R u101 Z2316 101),Z3755,Z940⟩,⟨Z1215,Z2573,Z3983,Z1215⟩⟩,⟨⟨(R u71 Z370 71),Z1589,Z2866,Z4128⟩,⟨(R u71 Z742 71),Z2053,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u71 Z742 71)⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),Z2361,Z3905,(R (R (R Z996 u18 18) u28 28) u148 148)⟩,⟨(R u121 Z1274 121),(R u60 Z2652 60),Z4008,(R u121 Z1274 121)⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),(R u94 Z1643 94),(R u57 Z2924 57),Z4154⟩,⟨Z790,(R u74 Z2150 74),Z3318,Z790⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2412,Z3936,(R u94 (R u82 Z1113 82) 94)⟩,⟨(R Z1391 u123 123),(R (R Z2697 u100 100) u124 124),Z4045,(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u94 Z1540 94),Z2780,Z4074⟩,⟨(R u74 Z584 74),(R u37 (R Z1888 u5 5) 37),(R u57 Z3012 57),(R u74 Z584 74)⟩,⟨(R u65 Z854 65),(R u107 Z2250 107),Z3505,(R u65 Z854 65)⟩,⟨Z1193,(R u121 Z2516 121),Z3963,Z1193⟩⟩,⟨⟨(R u71 Z320 71),Z1566,Z2829,Z4100⟩,⟨(R u94 (R u74 Z690 74) 94),(R u101 Z1936 101),(R u121 Z3136 121),(R u94 (R u74 Z690 74) 94)⟩,⟨Z947,Z2335,Z3820,Z947⟩,⟨Z1222,Z2595,Z3988,Z1222⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1597,Z2888,Z4133⟩,⟨Z758,(R u57 Z2070 57),(R Z3205 u128 128),Z758⟩,⟨(R u82 Z1011 82),Z2369,Z3914,(R u82 Z1011 82)⟩,⟨(R u121 Z1280 121),Z2660,Z4013,(R u121 Z1280 121)⟩⟩,⟨⟨Z522,(R u101 (R u65 Z1692 65) 101),(R u121 Z2932 121),Z4160⟩,⟨Z797,(R (R u107 Z2217 107) u123 123),Z3326,Z797⟩,⟨(R u7 Z1141 7),(R u107 Z2420 107),Z3940,(R u7 Z1141 7)⟩,⟨Z1426,(R u101 Z2740 101),Z4050,Z1426⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),(R u94 (R Z1547 u90 90) 94),Z2790,Z4084⟩,⟨Z602,(R u101 Z1892 101),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188),Z602⟩,⟨(R u82 Z903 82),(R (R Z2275 u100 100) u124 124),Z3613,(R u82 Z903 82)⟩,⟨Z1197,(R u121 Z2529 121),Z3971,Z1197⟩⟩,⟨⟨(R u71 Z330 71),Z1580,Z2839,Z4115⟩,⟨(R u7 Z716 7),(R u37 (R u7 Z1974 7) 37),(R u121 Z3143 121),(R u7 Z716 7)⟩,⟨Z958,Z2342,Z3866,Z958⟩,⟨Z1226,Z2639,Z3993,Z1226⟩⟩,⟨⟨(R u65 Z427 65),Z1605,(R Z2909 u128 128),Z4138⟩,⟨Z771,(R u121 Z2100 121),(R (R Z3234 u64 64) u191 191),Z771⟩,⟨Z1028,Z2375,Z3925,Z1028⟩,⟨(R (R Z1364 u28 28) u155 155),(R u60 (R u36 Z2664 36) 60),Z4035,(R (R Z1364 u28 28) u155 155)⟩⟩,⟨⟨(R u107 Z529 107),Z1712,(R u121 Z2941 121),Z4167⟩,⟨Z801,(R (R u107 Z2222 107) u123 123),Z3385,Z801⟩,⟨(R u7 Z1149 7),Z2448,Z3945,(R u7 Z1149 7)⟩,⟨(R (R Z1469 u30 30) u157 157),Z2755,Z4058,(R (R Z1469 u30 30) u157 157)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2403052 ok2403052)
