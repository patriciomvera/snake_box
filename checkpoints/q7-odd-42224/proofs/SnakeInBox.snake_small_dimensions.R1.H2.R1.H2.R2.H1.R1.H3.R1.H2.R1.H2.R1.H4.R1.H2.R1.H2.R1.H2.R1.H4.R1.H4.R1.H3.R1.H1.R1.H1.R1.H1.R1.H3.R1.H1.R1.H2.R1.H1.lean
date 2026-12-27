import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s1320241 : Store4 := (node (node (node (node (node (lf 286725) (lf 20669964308) (lf 53332690018385) (lf 3457321)) (node (lf 11879456905) (lf 1728707) (lf 132506789388489) (lf 3391845)) (node (lf 103914654638221) (lf 15906513101) (lf 1974385) (lf 1245263)) (node (lf 1400875) (lf 9076798002144061571222) (lf 2072701) (lf 123158187999296))) (node (node (lf 11074117765) (lf 16711688345) (lf 15504023779) (lf 3522875)) (node (lf 29139004465157) (lf 125907840311429) (lf 16040943787) (lf 3441009)) (node (lf 35736342749213) (lf 62128917192781) (lf 974947) (lf 98967321215016)) (node (lf 8707709976289488486564) (lf 136903762043081) (lf 1720442135784439870) (lf 138551887888456))) (node (node (lf 84122371432581) (lf 106115557187757) (lf 1892455) (lf 3424585)) (node (lf 100615985504407) (lf 44535120453701) (lf 110016824881924623630434348) (lf 3506557)) (node (lf 15235063971) (lf 6107603027) (lf 2056371) (lf 116559775957036)) (node (lf 1450033) (lf 1794203) (lf 3293443) (lf 138552827412566))) (node (node (lf 918820095555379332) (lf 106115691405471) (lf 57731273498697) (lf 3424599)) (node (lf 50031738724379) (lf 8560262138234951729288) (lf 139104127393965) (lf 1695879)) (node (lf 10847144907794593103878) (lf 12544182333624451366932) (lf 17249018073) (lf 1597622)) (node (lf 8855301943827497287824) (lf 16980222109) (lf 3490065) (lf 8855301943827497287824)))) (node (node (node (lf 1335429) (lf 12819292327) (lf 1585320401457315872) (lf 3309867)) (node (lf 1543675923) (lf 55531042054213) (lf 9150666052579048063144) (lf 3539301)) (node (lf 2214846487) (lf 1679501) (lf 13577312605488510795824) (lf 15033630816)) (node (lf 102815948431523) (lf 1777753) (lf 208915598884972) (lf 16644571200))) (node (node (lf 73735) (lf 1531963) (lf 15504007331) (lf 3440961)) (node (lf 86321931657363) (lf 8412634141899923931268) (lf 68727060930667) (lf 3359091)) (node (lf 53330676293661) (lf 62128917192721) (lf 1007699) (lf 109962437656616)) (node (lf 4228243495) (lf 136903762026697) (lf 141304224751857) (lf 2031823))) (node (node (lf 6198790635083801870468) (lf 139100906021021) (lf 108203214782563847118798918) (lf 3244363)) (node (lf 7895918115861830975622) (lf 99135754527527676485877828) (lf 139104127639781) (lf 3408255)) (node (lf 95119098552483) (lf 14430150867) (lf 2023543) (lf 105565196386356)) (node (lf 62125695672361) (lf 15101288605) (lf 3449251) (lf 16644833376))) (node (node (lf 1433759) (lf 1581121) (lf 57731273269289) (lf 3359067)) (node (lf 102814874558611) (lf 1794253) (lf 7584211051) (lf 2031751)) (node (lf 127005875298467) (lf 14295916741) (lf 1024123) (lf 14228570196)) (node (lf 3557187603) (lf 53332690034775) (lf 3277079) (lf 3557187603)))) (node (node (node (lf 1597587) (lf 12282405017) (lf 141302345490641) (lf 3375413)) (node (lf 10403094675) (lf 97926090784102505085681668) (lf 1925227) (lf 3539303)) (node (lf 12819112095) (lf 909391) (lf 141303419363561) (lf 2031768)) (node (lf 1417261) (lf 53332287332425) (lf 17249050861) (lf 2031811))) (node (node (lf 1122439) (lf 105015911211163) (lf 1603338648727339076) (lf 3547567)) (node (lf 117108257235077) (lf 98530627489893313900199942) (lf 68727060930661) (lf 3449251)) (node (lf 123705863954585) (lf 132506252353741) (lf 679987) (lf 125355600674856)) (node (lf 12819243183) (lf 123709622395033) (lf 1157563659344150720) (lf 131955623329876))) (node (node (lf 1155085) (lf 1564735) (lf 9076870068535266394310) (lf 3342673)) (node (lf 10268893321) (lf 114912455614661) (lf 132507057823949) (lf 3539327)) (node (lf 125905692565637) (lf 14430134419) (lf 16712130791) (lf 116560312827956)) (node (lf 62126769446929) (lf 16980386005) (lf 3227913) (lf 16644866148))) (node (node (lf 2214731785) (lf 1441187619047604256) (lf 62129453998121) (lf 3375457)) (node (lf 1286173) (lf 1925339) (lf 7449960551) (lf 11543969836)) (node (lf 8486322024707362447494) (lf 103367511432038939215151174) (lf 1007723) (lf 15436529766)) (node (lf 12282388627) (lf 6376087639) (lf 3440925) (lf 12282388627)))) (node (node (node (lf 1409359877) (lf 12282306713) (lf 7181475939) (lf 3506485)) (node (lf 7748434236364146507923) (lf 125908377215173) (lf 7181459499) (lf 3309935)) (node (lf 14966579355) (lf 1958095) (lf 8892402629997261095088) (lf 116558702215196)) (node (lf 103915728511141) (lf 119311441764505) (lf 7986864191) (lf 125357748158536))) (node (node (lf 1122313) (lf 9224227824150620029082) (lf 1062977070778040484) (lf 3227975)) (node (lf 10256777031044682629126) (lf 7896134315035445444742) (lf 68727060930605) (lf 3391869)) (node (lf 1335331) (lf 8855446076609906966728) (lf 2023635) (lf 138549740404776)) (node (lf 16040452267) (lf 6376087579) (lf 3195139) (lf 125358687682646))) (node (node (lf 86321394720901) (lf 4362592303) (lf 9076870068535266164902) (lf 3490133)) (node (lf 14563942553) (lf 114912455614601) (lf 132507057627309) (lf 12080701492)) (node (lf 8412526040113757855876) (lf 46734814781461) (lf 16577781943) (lf 16644472884)) (node (lf 97318390276241) (lf 16980385949) (lf 3244303) (lf 138553901154406))) (node (node (lf 5436219409) (lf 581699) (lf 136905372803303) (lf 3490145)) (node (lf 88521223397517) (lf 7315497029) (lf 132507192058031) (lf 12886147136)) (node (lf 1333122667058085896) (lf 103367511432038389123694614) (lf 16980599003) (lf 125356808634426)) (node (lf 169328347856916) (lf 123710025162911) (lf 3227943) (lf 169328347856916))))) (node (node (node (node (lf 9518817198302440767492) (lf 846776247694688404) (lf 53332690018337) (lf 3522857)) (node (lf 11879587985) (lf 1859779) (lf 132506789388457) (lf 3424613)) (node (lf 6936696433977169445004) (lf 1679557) (lf 62129856946281) (lf 1695896)) (node (lf 10994736874783114616866) (lf 9076770979996205891734) (lf 208915598884972) (lf 125357211287616))) (node (node (lf 13221601413) (lf 16711491737) (lf 15772459235) (lf 3350935)) (node (lf 46732801187861) (lf 125908377182341) (lf 9224444023324234498218) (lf 3457393)) (node (lf 53330676293663) (lf 62128917192777) (lf 974931) (lf 12215189544)) (node (lf 8707709976289488486540) (lf 119311441666201) (lf 1720442135247568958) (lf 14227767375))) (node (node (lf 110510650499205) (lf 139100906021045) (lf 61029942616135) (lf 3457353)) (node (lf 118209782161559) (lf 48933703852101) (lf 132507057873125) (lf 3539325)) (node (lf 11476983971) (lf 5704933395) (lf 1859795) (lf 131952938975276)) (node (lf 35737416622121) (lf 14967070931) (lf 3326211) (lf 125359358771296))) (node (node (lf 9961593105864873607174) (lf 105015911309487) (lf 57731273498665) (lf 3490135)) (node (lf 10404368998033204142098) (lf 8560262142083443769480) (lf 8855504637150434525356) (lf 14227767303)) (node (lf 96218610196643) (lf 1531270608053633044) (lf 16712016089) (lf 13423263816)) (node (lf 1466419) (lf 1135030266031145164) (lf 3178773) (lf 1466419)))) (node (node (node (lf 1597573) (lf 12819292311) (lf 1585320401457250336) (lf 3391789)) (node (lf 1812111379) (lf 46734143692805) (lf 8855486620552901755048) (lf 3359079)) (node (lf 4228128799) (lf 663631) (lf 13577312605488242360368) (lf 15302066276)) (node (lf 129204227498147) (lf 53332287348821) (lf 25502392428) (lf 14227767363))) (node (node (lf 188423) (lf 11585104751532957909034) (lf 15772442787) (lf 3473729)) (node (lf 117108257235091) (lf 8412670172895966150788) (lf 62129722712109) (lf 3391859)) (node (lf 53330676293649) (lf 101553310987325458780586000) (lf 1007667) (lf 116559507521576)) (node (lf 7449468967) (lf 119311307448473) (lf 141304224751841) (lf 16913129596))) (node (node (lf 7379382255801213173892) (lf 103915996946589) (lf 108203214782563847118798886) (lf 3293515)) (node (lf 7896026205551422750854) (lf 99135754527523827993837576) (lf 130307900350637) (lf 3441023)) (node (lf 99517413499043) (lf 14698586323) (lf 974951) (lf 13087703092)) (node (lf 62126769446957) (lf 16980336853) (lf 3482023) (lf 138553498501216))) (node (node (lf 927837191354318982) (lf 1441187619047604256) (lf 62129454227529) (lf 3391835)) (node (lf 120409073885339) (lf 1925325) (lf 7584211047) (lf 16912539772)) (node (lf 127005875364007) (lf 14295916693) (lf 8389615723) (lf 14362787926)) (node (lf 12550840499) (lf 6510338139) (lf 3195163) (lf 12550840499)))) (node (node (node (lf 1597603) (lf 16711606453) (lf 9445746397715736690848) (lf 3391797)) (node (lf 12013707411) (lf 97926681079912863791333380) (lf 7449976939) (lf 3309933)) (node (lf 14966595743) (lf 1712335) (lf 141303419363537) (lf 16912679036)) (node (lf 1351106279510458380) (lf 1549291054346977352) (lf 1153060609606910140) (lf 16913031292))) (node (node (lf 1237127) (lf 138001528610971) (lf 1603340847951945796) (lf 3178821)) (node (lf 117110136348821) (lf 98531217785703672605851654) (lf 62129722662989) (lf 3187075)) (node (lf 88521223381137) (lf 132506252353737) (lf 13651140118577370775602) (lf 126455112319016)) (node (lf 16040468655) (lf 136904298930329) (lf 1157563658807279808) (lf 16644735060))) (node (node (lf 24740957921293) (lf 35738356244527) (lf 9076870068535266394278) (lf 3391829)) (node (lf 14563877015) (lf 128106595147973) (lf 132507057823917) (lf 1245191)) (node (lf 8412526040113757855906) (lf 8043744303020015894674) (lf 16712130775) (lf 125356405981236)) (node (lf 97318524526761) (lf 15101239453) (lf 3178765) (lf 138553766936676))) (node (node (lf 5435957257) (lf 175926222913568) (lf 132506789404901) (lf 3408225)) (node (lf 1279039888305635348) (lf 1053962173398220994) (lf 7449927727) (lf 12080840756)) (node (lf 1384489) (lf 103367511432038939215151126) (lf 1007707) (lf 16107618416)) (node (lf 12550824099) (lf 6376054815) (lf 3490077) (lf 12550824099)))) (node (node (node (lf 4630585349) (lf 16711606441) (lf 6778806307) (lf 3522869)) (node (lf 1220629) (lf 117111478853765) (lf 16040960235) (lf 3342703)) (node (lf 14966841503) (lf 1712209) (lf 9445818464106941382832) (lf 126454307012636)) (node (lf 130304007577765) (lf 123709622509769) (lf 7449862207) (lf 126457259802696))) (node (node (lf 40134925950981) (lf 9224227824150619963546) (lf 1044961022799544484) (lf 3342663)) (node (lf 1252047977422446598) (lf 8486430125394151096454) (lf 62129722466349) (lf 3416479)) (node (lf 6644097059) (lf 8855446076609906966672) (lf 2023603) (lf 98967589650476)) (node (lf 12819226791) (lf 12765696389844703002650) (lf 3227907) (lf 126458199326806))) (node (node (lf 95118293082253) (lf 4362592287) (lf 9076870067985174806694) (lf 3539285)) (node (lf 14563877001) (lf 128106595147913) (lf 139104127590605) (lf 1490951)) (node (lf 1368103) (lf 48933972254741) (lf 16577650871) (lf 12483739706)) (node (lf 106114751766673) (lf 16980287693) (lf 3260687) (lf 16644964464))) (node (node (lf 82209907429036952849055752) (lf 811075) (lf 132506789404873) (lf 3514795)) (node (lf 10805813403) (lf 5167947789) (lf 1080995317913600174) (lf 1245251)) (node (lf 1333122667527872520) (lf 119311441748167) (lf 16980598971) (lf 131953878499386)) (node (lf 20669964338) (lf 1008928926708908190) (lf 3309863) (lf 20669964338))))) (node (node (node (node (lf 1106053) (lf 12282388647) (lf 53332287299617) (lf 3195179)) (node (lf 14027202705) (lf 1613893) (lf 136904835899593) (lf 3457381)) (node (lf 1302559) (lf 15906480325) (lf 13577312605488510992464) (lf 14228324436)) (node (lf 10994736881380318601250) (lf 9076798002144061472918) (lf 208915598884972) (lf 126456722931776))) (node (node (lf 13221798021) (lf 864791196094234776) (lf 15369789603) (lf 3375425)) (node (lf 46732801122309) (lf 8412670172896167502018) (lf 1941613) (lf 3482023)) (node (lf 35736342732817) (lf 53331750363153) (lf 974899) (lf 102265856147496)) (node (lf 8707709974640019669132) (lf 136903762043033) (lf 1720439936224313406) (lf 15033172047))) (node (node (lf 110511187370117) (lf 103916399599773) (lf 61029942616103) (lf 3490121)) (node (lf 118209782145171) (lf 44535120437257) (lf 139104396091627) (lf 3359103)) (node (lf 15235080355) (lf 6107619411) (lf 1728691) (lf 16644407340)) (node (lf 62126769446959) (lf 14967070875) (lf 3350935) (lf 126458870415456))) (node (node (lf 1302673) (lf 105015911309471) (lf 62129454243913) (lf 3539287)) (node (lf 10404369013426501148690) (lf 8560262142083443753096) (lf 1957999) (lf 15033171975)) (node (lf 127004935774371) (lf 1531272257522401300) (lf 1153058410315186392) (lf 1491023)) (node (lf 3959857203) (lf 1135026967093543068) (lf 3211543) (lf 3959857203)))) (node (node (node (lf 1335431) (lf 12282290327) (lf 12986944728738332016672) (lf 3457325)) (node (lf 3422724115) (lf 55531042086981) (lf 9150666052579047833768) (lf 3424615)) (node (lf 6375612447) (lf 647239) (lf 13577312604388730732592) (lf 15436284006)) (node (lf 129205167038635) (lf 48934106603593) (lf 141304224768237) (lf 15033172035))) (node (node (lf 319495) (lf 11585104751532957909018) (lf 1876069) (lf 3506497)) (node (lf 86321931657349) (lf 1630279) (lf 68726792478821) (lf 3424627)) (node (lf 10625756950164884652048) (lf 101553901283135817486237712) (lf 811091) (lf 117659019165736)) (node (lf 7449600047) (lf 136903762026649) (lf 141304224686305) (lf 117661971955796))) (node (node (lf 7379454313395251101828) (lf 139100905906333) (lf 108203214755541699262988326) (lf 3342667)) (node (lf 10268893333) (lf 99135754527527676485877768) (lf 139104127639725) (lf 3473791)) (node (lf 125905692565667) (lf 14295916691) (lf 974935) (lf 109963242962996)) (node (lf 35737416572945) (lf 14698586269) (lf 3514795) (lf 126459138850916))) (node (node (lf 1187857) (lf 175926223028272) (lf 62129454227497) (lf 3277151)) (node (lf 981871590655615122) (lf 1794243) (lf 62129856897071) (lf 10470227996)) (node (lf 6715398561535624495238) (lf 14295802005) (lf 8389615707) (lf 15033876576)) (node (lf 12550856883) (lf 6510338135) (lf 3277083) (lf 12550856883)))) (node (node (node (lf 873787397950718084) (lf 12953510041) (lf 1859683) (lf 3424565)) (node (lf 10403111059) (lf 125907840344261) (lf 7315742763) (lf 3211631)) (node (lf 10671579287) (lf 1695943) (lf 141303419363505) (lf 94568469331996)) (node (lf 1351139265060642858) (lf 119311441764553) (lf 8255299647) (lf 116561655005256))) (node (node (lf 1368199) (lf 7010609527555859234970) (lf 130307766132901) (lf 3342661)) (node (lf 1237015) (lf 98531217821735768159698950) (lf 62129722662957) (lf 3219847)) (node (lf 123705863938201) (lf 123709085524113) (lf 2056439) (lf 131952670539816)) (node (lf 11745452199) (lf 136903761928345) (lf 1157561459784024256) (lf 138552693194836))) (node (node (lf 42333143965709) (lf 35738356244511) (lf 8781695141208057757862) (lf 3424597)) (node (lf 14563877013) (lf 110514274869385) (lf 139104396091597) (lf 1245319)) (node (lf 8412490009117514285188) (lf 1744981) (lf 16712130743) (lf 126455917625396)) (node (lf 106114751783085) (lf 16980385997) (lf 3162383) (lf 131956831289446))) (node (node (lf 3288604689) (lf 12953575585) (lf 136904835916005) (lf 3440993)) (node (lf 1279039888305635340) (lf 5436448837) (lf 110620845065368920025317422) (lf 1491096)) (node (lf 1333091880732508168) (lf 103367511405016791359471638) (lf 1007675) (lf 2031798)) (node (lf 12550824083) (lf 105784551419033653416149022) (lf 3522845) (lf 12550824083)))) (node (node (node (lf 1409392645) (lf 16711606425) (lf 7181492323) (lf 3359035)) (node (lf 29139004465171) (lf 125907571875973) (lf 15906726059) (lf 3375473)) (node (lf 8191210140627843104918) (lf 53331750395977) (lf 9445818463007429755056) (lf 131951865233436)) (node (lf 130303739076749) (lf 136904298930391) (lf 1720442135784570974) (lf 131954818023496))) (node (node (lf 40134926016521) (lf 9224218816401005428890) (lf 1062975421309026468) (lf 3375433)) (node (lf 100615582834835) (lf 8486466157489704943750) (lf 68726792429645) (lf 3441021)) (node (lf 11208532131) (lf 1728595) (lf 2056419) (lf 12215222316)) (node (lf 16040452263) (lf 1827035) (lf 3252619) (lf 131955757547606))) (node (node (lf 95118293049477) (lf 106115691405495) (lf 1908841) (lf 3359063)) (node (lf 7969714099905612644488) (lf 8560262142083443769540) (lf 139104127590573) (lf 1491079)) (node (lf 56627600613411) (lf 1531272257522516036) (lf 16712130777) (lf 12886392896)) (node (lf 132503030833297) (lf 14295867549) (lf 3293455) (lf 138554572243056))) (node (node (lf 9731940489) (lf 1614019) (lf 136904835915977) (lf 3539297)) (node (lf 10537361557) (lf 7315496973) (lf 1080995317645164718) (lf 1597592)) (node (lf 11879653543) (lf 9076798002144061571270) (lf 16846250171) (lf 16644522042)) (node (lf 169328347856916) (lf 1004422578034032798) (lf 3408169) (lf 169328347856916))))) (node (node (node (node (lf 1204357) (lf 12282388631) (lf 1585320401457315920) (lf 3244331)) (node (lf 7674638256168252833928) (lf 46734412161093) (lf 136905372803273) (lf 3506533)) (node (lf 2214846491) (lf 1941709) (lf 13577312605488510992432) (lf 14362542166)) (node (lf 102816082665643) (lf 9076798001593970114710) (lf 25502392442) (lf 131954281152576))) (node (node (lf 7231862348606289805445) (lf 1116998272785121432) (lf 15772475619) (lf 3408193)) (node (lf 10182981046450943836164) (lf 7822338331541218279556) (lf 62129722712165) (lf 3539313)) (node (lf 53328528777233) (lf 62127843385361) (lf 1007715) (lf 105564391079976)) (node (lf 7449485359) (lf 136904298930389) (lf 14093861976347205419070) (lf 2031695))) (node (node (lf 110511187435657) (lf 139100906021037) (lf 61029808365607) (lf 3195211)) (node (lf 118209782210711) (lf 48933166948361) (lf 132507057873069) (lf 3383707)) (node (lf 8338730055520019054755) (lf 5839151123) (lf 1126035161941164210) (lf 12215287860)) (node (lf 35737416605737) (lf 16980386011) (lf 3416479) (lf 131956428636256))) (node (node (lf 1433745) (lf 864796144030826654) (lf 62129454243881) (lf 3227993)) (node (lf 102815008792731) (lf 12175328519692063703106) (lf 62129856929895) (lf 2031623)) (node (lf 100617059360931) (lf 14564368595) (lf 2056315) (lf 1695926)) (node (lf 3557187619) (lf 1826911) (lf 3227927) (lf 3557187619)))) (node (node (node (lf 1335443) (lf 9076653868811560468630) (lf 1585320401054597152) (lf 3522861)) (node (lf 1812127763) (lf 55531042021381) (lf 9150666052578913616040) (lf 3506535)) (node (lf 4228112407) (lf 778319) (lf 141303419363565) (lf 16107372656)) (node (lf 129205167022243) (lf 53332287348809) (lf 17249050875) (lf 2031683))) (node (node (lf 581639) (lf 94905178124557991190806554) (lf 1603340847951945826) (lf 3522881)) (node (lf 117108525703317) (lf 56630687899719) (lf 68726792478765) (lf 3252619)) (node (lf 88521357631641) (lf 123709085556937) (lf 811059) (lf 123156577386536)) (node (lf 11879702695) (lf 136904298930377) (lf 141303956250849) (lf 126458065109076))) (node (node (lf 7379454317793297612932) (lf 7084401006900703232156) (lf 108203214782563847118569510) (lf 3178833)) (node (lf 10805780631) (lf 99135754527527676485861384) (lf 139104396091621) (lf 3506559)) (node (lf 125905424130181) (lf 14698602707) (lf 7986798679) (lf 13893009460)) (node (lf 62126769446953) (lf 16980336797) (lf 3547567) (lf 131956697071716))) (node (node (lf 2214731789) (lf 175926223028256) (lf 57731139051561) (lf 3318163)) (node (lf 981886983952621714) (lf 1925315) (lf 7584210991) (lf 11275534376)) (node (lf 8486285992611741450374) (lf 972894631594852500) (lf 8389615675) (lf 15302312036)) (node (lf 12282388643) (lf 6510338079) (lf 3391773) (lf 12282388643)))) (node (node (node (lf 1089541) (lf 16711688375) (lf 6913040483) (lf 3473717)) (node (lf 14161240211) (lf 112713432342661) (lf 7449960491) (lf 3285391)) (node (lf 12819095707) (lf 1827023) (lf 9445818464107210014928) (lf 12215091228)) (node (lf 1351139265060642828) (lf 136903762043093) (lf 8255168575) (lf 123158724870216))) (node (node (lf 1630343) (lf 9224227824150620029098) (lf 1062977070778040516) (lf 3211591)) (node (lf 1252017190627065862) (lf 127008023060679) (lf 68727060930637) (lf 3375485)) (node (lf 123705863905425) (lf 132505178546321) (lf 2023651) (lf 16644374568)) (node (lf 12819226795) (lf 9150593986187843240136) (lf 3162371) (lf 123159664394326))) (node (node (lf 9887797112474236461060) (lf 4362592315) (lf 9076843046387410583718) (lf 3473749)) (node (lf 10805780617) (lf 128107132035271) (lf 139104396091565) (lf 10470088732)) (node (lf 8412526037914533249156) (lf 48933972369429) (lf 16577781975) (lf 131953475846196)) (node (lf 132503030849709) (lf 15101173917) (lf 3211535) (lf 16644882534))) (node (node (lf 5436088337) (lf 565315) (lf 128108608659657) (lf 3473761)) (node (lf 1279038238836817932) (lf 7315529805) (lf 132507192090855) (lf 12483493946)) (node (lf 1333122667527872550) (lf 103367511432038939215052822) (lf 16980599019) (lf 16912924796)) (node (lf 1482805) (lf 123710025195735) (lf 3178785) (lf 1482805)))) (node (node (node (lf 13221568645) (lf 16711590041) (lf 6913024035) (lf 3440955)) (node (lf 46732801122323) (lf 125908377247941) (lf 16040943843) (lf 3408241)) (node (lf 1318945) (lf 62127843418185) (lf 1007735) (lf 16644276252)) (node (lf 6936768500368374268044) (lf 123709622509721) (lf 1720442135784570942) (lf 16644636744))) (node (node (lf 9740205138888510980100) (lf 9224227823600260169882) (lf 1062977070777794724) (lf 3408201)) (node (lf 118207768879251) (lf 1646665) (lf 68726792429613) (lf 3473789)) (node (lf 11476967587) (lf 5839167571) (lf 2056403) (lf 105564659515436)) (node (lf 16040583343) (lf 2056411) (lf 3260675) (lf 16644751446))) (node (node (lf 112711552966797) (lf 106115691405487) (lf 62129454243941) (lf 3408215)) (node (lf 1269787) (lf 7969930299079227113608) (lf 130307497500845) (lf 1597575)) (node (lf 56628003282983) (lf 1531272257522515988) (lf 17249018089) (lf 1491011)) (node (lf 7084346957107568115856) (lf 16980287645) (lf 3326223) (lf 16913465468))) (node (node (lf 10805715081) (lf 1630403) (lf 136905372803301) (lf 3375461)) (node (lf 10537361549) (lf 1712333) (lf 1076488969238724782) (lf 13423018056)) (node (lf 8560081976655523119240) (lf 8191327264458147414166) (lf 16846119099) (lf 109964048269376)) (node (lf 169328347856916) (lf 1843297) (lf 3424553) (lf 169328347856916))))))
set_option maxRecDepth 524288 in
private def p1320241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f9a27ac3a10b4904de266813682c300b40b040b7805602da196c30b06590a4e13b829287f70c4427a43f5861e0fd2148c277052100fe014803e856b00bc15a42b3805e0aca158c02f05610cae185832a817700ac05d40b9805602e219dc27f10990a9e13e82a6809b00c4026404980620122025c03100950c4e189833a86730c4c19c40c980660322065c033019505c601a817082df00d40b7416d806a05b218bc31707f50d4e1408352854b09f415242a984fa0aa227dc31909f513f618c84fc87fb0c5c1fe42bd84fe0af215cc27f057113fe18c84fe857709fc15d404f8062013a1e2c3170789238e2758417089523862ab82b708a108ee11d80628b7316e400146218c621882422c22d03f6184430ec6c70c39020e041884491bf14bc21748dd83b201aa354c6c70d51075e0ee81d700d5236e0c482368d2b15f411b4337808e0cda323c2e709ea191c35a869486130c1c18481a291b31ff4100487790ee161a46bc0c306fd234e0f6824511a523560f688d38afa063411b48c987e60fc441548c386b20d722fbc5f700c50b0620382c106e1220e272845a8bef175435985f6870b028c441437f86fe14e41c248018ad2161a2edc557056e0e122a0c03901b908ee34b85da846b08ec2a08234877f0efc1e08238866f0cdc40046d791862322155c27d0555098601980310dae098436a48d18316128a1acc52d06b210c2467c0bf07012336061838091970cfc1af46158ad21852464c51b0a3a0c1c24d82f2918f0c0c17f82dc918b15141c045c98b9207ea461c27d04fe0b72460c3190626146a45fc521085d22f62c3852906b922ee19f83749173120421b488383fa185630a88830b0d053e0a78438916f05240c4819e916b06240a343e9868a0fa41b846758ad216822dbc6b30b6e000a2e8c6af0ba1198620486750cc122ce1c18385069e0fea458c7f30d6d20160fe880506bd018618480608c9b193417348af88da05ea456c15b041d0b3619282cc8fcb06d4107458984a2083a0bfc52b0a5e16240bf842e883f107420f87e4915714a41af484383fe14c41af46019086180243bc87706bd22a62c288230a191a162c1817f82fe1a122ebc5d700c5229e15788a5882e1122451c47d0ac9172e2e586008bff1ac42ff48a188e610e23f8c7f10bfd192632482e6913f14fc29a889d81860e0a44dc28908d610ca44cc15b02ed225e051836486c310c4296836086cb0e441448364912b0ebc449c4850ac9224614f843c8fcf108c3f345c98c2a185c2e485cb0d7a1a143454137848e06340d24131826204da404c4210aae0adc23b84568b4b154423e85a48d1710bc29385848cbb14ac29288088bc7164c181868a82b31b1c32e415382a600240ac40a78006029c2db86b30bc50fde1fb834f06f9223e058836e911b030c15b8382911713ac1f685a2911307940fd4887882e10ba442c5690b09220e35886bc8373126c27d81bf037208da2d2c2b710a2150c22b43c582320f141fd42cb867e0dca039c2cb00e60b222d1c5a50a3e168a440c575045521fe292852b0b4121f6293852b10f710c443cc7ef03f521de35e86558d621952130c3b104c121d619e838090e714ac2c345f38be601ac438c0e704ca08e22f9c1870be521be14c843690db13ac282483381d220ca329c64705cd17ce13182368b9b17342f945c78b8e194c1b0486b81ce0472434c1890479098609a80dc84bf097c130486187da1682088c239047a044443041d383a601aa433c3ab015e03720cbc193032e12540c24865890e1592345c5770af20bca276c4ed0d15218e402836090c306dc035485f884210da2f7c6bb0bdd2176139885b906e080242cc21d0e45215642a885784361bd242ac22310a708643ba45f58bea0b8417182950675214615b85570705213e2b484bf0b0915be2b78586909b15442a982bc909714d411c4849897221060cb88410b0905fe35286be82c705240e9816302fd211e00a827d04fe0b82130c26100d5195e34286a50cad21160d8811100d5210e2e586168beb0c4c18a82e28b9f173c2fa48418d7e1836352860c907f065c305869e907b1434219869f0d031aec340483b89ae164a33ac5c90ce917ae35a85ea8c171aec305483989ba164a0fcc1f9106f184c31346058d6a181241ac3b507561eca419c34d01311a0e358868290630ed41d187be90132024136482f8aa211d42b2482d8856151a276c6c70d39139e27684e71057018c17385d70d6a191a414c47f0ac9209e3fb82728cf319ec33c46b988121ae435d8672904b0d241c148238fea1a7a410c81b0d3920262cf86c590121b12346c6b10d19207e0948408903b19fc40dc6c70d89206634686b10d95205e2bd8546902b13ac283481387da1022408c3e70b39203e365880d8d621982405c4a50b25202636386248c37173c30d480786920df2402c6590c3104de09b806a8d531aa429940b38166080a2efc63b0b8b018c2e285de9007016c035480180b6021a3ffc47f09a610e23fec7e30d7919662e686588ff707940fe47f98b0e1fde31387f58d761ae23f9c6c70d151fc635886288b7b000c03185b90d6a175a2ddc0030b7a16ea3f7c6170fdb1a94342462f8b9e18ba3f5c6270fd31aec32947e7878e0f5417947e580060b9c2dd86af0c911f8e2e486148c271aec30942ef85de00523f0c1cb04d9) (ReplayFast.packedGroup 6 0x15a4b4c285086d24a612c84ef038a24a42d149678ae2259a45cc33f06e1177e0e7854b09d6105c12c825b11ea177c31c87f305621a7427688b90d59259e2b9882a92cb109c2a3429b8536223a356c3290d59258e28e8517036613fa474c8e90c59258625288ee92bf186c100495d8606256e01282a68d1f118420b868e89db13b4285495984e21b144454957864611c428541f98252028c0fc827292ab12d428348a38aa20ea445148f38fd20d7a40ac417102a1a7c340842e89db13b4224468f91e6197a346c4490d1e1a3432386cb06e214a449749538aee164a32bc65706b925460518200929f1aa4308494d8dee08743ad494b855e203a4a4c5ab0d75251e2678593063214f421b4945920224ba4a1c12304dd25062a98397100d236e0f988da927f07d40748238927b16bc2b28479090e0ad22efc44b0892057c2ef82b092770ccc17249398ab6030c4124937831e051a49ac54306dd209e413858a926715a4275854b0b3a1416410850490472214411850692631af42c5492d925a12fc342492f8a9a0fb42ce48f7896216143fec7fd03f5230e2a6815910360dc447b859c86cb230c1b2492d897e10ba495c55108ae11440dec1bd02d91aee2a986ba86830d0412a85869253208428544e7818a0d4442843218a1a141c194832109cd249e3a6847d0ea92496413858684ab1af432a835c820f0954083826e924706ac0d3817686570cac2854107820e08b220dc649083616ea0e1c1c304b209b2349c559085205a422942e785ce1a4a2c1c4b70b052486185830f080d247e20d842e892f125c0c1490f9132114a3d5c909121e12cc31840158f56004c005801100291cfe0e7826c8d4715e42bb870300161a8a0e4c1c9039e1cfa48ec2410c9122b612888ac923716ec47a46a38e0615dc2bc86a292330ca428546e18a1a1b8419485d6922f04a4137491586160c44285491385020a0c2a349078642101a1fac90707e9212e2ab84771095094e0e1825304d90eee1a083eb07752446188830f0b391b86286850706421b82487c90908660a3431848c184ae2302486c62704d9242e275854b0b3924262538419085d241e1a0835e917313a42538506852b0a5445c4905852a11dc21b490380d201940f049019042141a47fc1cf0f2123f612b86a491f720dc13648f98ff6184c313838384ae09ba063c0c7070523de15684e508a123d612c825b0b8123ce340843091e3189440d879291df105c231842e91db1fb421847938aea095c36f474f839e1e4a19dc74f067523ae3b380130016004428746af8aa61aba474c6790811031e063831706f9239e2ba86de91cb108423a8438918315d436c48618a7a14fc22b820d07050bbe23a842107420adc4048451006a08340b5816910a213ec1a882ef09360a7421b484d88a2115c0de84fa90970adc210880908a206f427d816d093604f421c480f8b3a203c1b8483d839212d4191883c8fcf0a24218479384ae09b23c8c57504ae09b436286d88ec3095c0e7826d0e97189c30988888dfb1bd410986f28dd71a0434f88148dc313a431845e188421784321850d0a161294272843708a20a1415682c88dbf153443046d98a9613ac2cf46958b8218e415945ed8742224a1b0c46f05120d82117c47d08a5038e005869480c7018c11d86090bda060c071822e8daf0fac1f7882a8dab155c22e847108a20adc3cf46c786860d7a19dc0130022002c19d46bb873a159235ac6a50d67189c30981fa8d6312d444d46af88fa0e842b24699892e018c34c83fa8d5b0c8441546ab8aa2228a352c1c704d91a8e00980110ca51a5e15b82de8d2b004c008862284f30c342ef8278860b11d4210843b08720c14153467b8aa216a423c85648197045404a80ca8cdf091402d819e8b7b1e343d286e50b7919ae0c4869500250efe0fa83bf07ba03a4008857d04710cd619a80868cc7108c2a342ed83ea07cc176424183ce07a42dd41db81ce099411a41d5848207540ed86628cd314ec42546678e6212c439a466384be01ac073823488b307cc11e445588aa14dc22c41578346067c26384d30026002c0ab45e3848a178a00ac6eb0029194e36a86668c471ba4331450f8dba194a19dc6d90c450bce37082f284ff00dc13f4315837e143a15ec31506750aee18a82bc85730c5415c42b5862a0aea13cc30d04f10ace18682b285630c34158427984f20ad2159c27905650ac613c82b085e71b7c179401380260bca005c00b05e5004600882f2802b1e4c00a46678dfa0052331c7910029194e3b080148c471d2c00a42ed85da005213fc27f00290a06140801484fb09f400a4283850600522e1c6230b850b9e33782e680c719bc03140038cde000a2dfc6970b7d192e35786668bf31abc2fc45e78d5e179a31cc6af0c7118c635a86528b731ad42dc45d58d661752301c6310c05183e318860e8a671ac429946418d6219022eec6bb0bb9176635d85d880f719ec03d46478cf6198a322c67b0c89190e35286a28bc31a9432143bb8d8e0eea299c6ad0a6517763558532877719a41dd45d98cd60eea173c64b05cd01ee2f0807a80c7177403145d58baa018a2e0c5d900c5000e2e080028b7f16fc00145c38b86000a287c49b0a1e13ea160c38f058117ce46086d68bc707b42f9441f8622191a13dc27b083d0c6613e85e283730c640dc45a58506)) (q (ReplayFast.packedGroup 6 0x624006800905da0914027827503b60974131806b00b619bc0d189d7027a05340a085b30aca0e5c15c845701fe117c19c8301010e047c3dc877f0f961e843ee88a7936e1f623dcc7b90f810ce60c4805b001a0024176824500260ce422c80fb010d1ee63de87b9133e1eea3bfc77f0e1a25643cb87c3114e1f1a4acc70f039e25623bfc7810f0e1dfc4db878484eb002402781f30166062400682ed048a089413a825f00b6068c4eb89e9010d138627084cd002527a618083388a7314e42ae80fc93af068c26c81568167052c059480389be004a07fc72f0e521cb44eb873281fb0624006800905da09140f982a907ba004c335842b08b215f408b85470aaa200c4f280ff0346133426388b701fe068c25280fd050a15442aa845f13d127ae39887390e6a267c39949e98eee1dbc498843293cb06c44f2445f88be27a43e684670f9d27a6231846d0fa9117e398873508be1cca4f3c189048a07cc00681b7033e27960ea826681fb03f41b7480385322792154c189001a0024176824503e62784154814d084a06dc4f2829f0026132c22c81a5022e200a4f2c425029a10f41ee84cb00250aa60c4800d00120bb412282a907ba03f44f1c45900252786006800905da09143cec3dd0cd51e663ce846d08e21e623cec7cf08de1e724efc6bd1001277612888d493b70e941da82b893b30c1c2c942cd807a0b324ebc9b70e6921ce30987f510e607f24eac3cb07b623aa4e9c27304de08040fd81cd11ea21a6050824085db0914075857f05da21a241ec2891079274625f8840835b16840d6859c939f1dd411086f4939b180c0bd49cb83ca1ff42b749c98fd2210a22cc57d08b126be1ee83cd11d524f60fa850e926f15fc0758238919f164c1f083cf098a23aa2fbc351119d04b62fb812c916b07cc2148149116924161de80c6802b1364263801491bf063426384f709452326389888d843a1dda32ac543086d174e2a885d28adb11b446f42f58ab62232160c2bd0ad9043e2158904805715a42c386b7103624bc1c58159067e15341f683710d7a19541ae86c10cf20b0436f81ad0596043c188802b0812101c03b85c10c720acc17a85d50c9e13ac19645df88ce177a190c91506410bbe2ac82ee9033152c40c483d88e220f2356c54d135d0c2e18586ac910f0c3c464480f8a9a203a36bc30f0dad0a46233888684ef09dc14843458ae60d12063c55b018d21862ad88608cd707cc335488d87462232024c487009115b601b893c868315b41a0489d8ab62272450c421114124160f98936877715cc1dd44d18842241214ac4d1052909e60178278822b155408a49b58ab626d23bec47b0ef9264e26789928bdb154c2f640e38f52038a0ddc57d03750af601b82bc857700dc15d42b5806e0ad219ac05b066924ee1d8893a938f050c0b749c588ce073c0bb483b8b5220ea300c60103f5270e34889c18c0605da4dfc6a90cfd26f60c6823c84070064053415582aa080a4ddc4b1130526e63d983490f7d0f0e08d83c3062d24e61c4838f07221c443df89390f65142603b80750a1121360f886228a0b14142d145d38842114442682eb0936174a15cc03705710df62a2837c933312d44cc49b788ca13ac26d49b586a203141c349b3864a04ac20749b1864a10324d7c3ed0dbe14a41b849ad8ad2167245ec7e90fea22f2154c36f06060aa24d5c4b10d0a266a064c4b91109025604a80c8928b117c275894493531b2449749a78a960964279859e85270d740528292934b0c0418948f3825223ca4d1c1290dd926462b484b11321208e25888229343139422a47b58f6a16a43d8499f896224c44cd499d856e0b824cdc4b11333105c22f842e91e723cc20448e38a96238a225c41708be112a08ac55b07da1efa064c1150191265e004816e91cb007c15548dd83de09fa346c0a30e0916de0d888dc8943184c3fa85b703f5025e0f68551084211d422b884d08a205a42be849b0942151c4728437047e025c0128280863f15a42a684b108d6240427484ef0b0a25ec35b831f064e206c46485a08c6714a42ce44db855e15341c783ed0d1a149c296880e89ab1ea426484db01c5092e3d484d5098a038a0ddc57b0afe00520dbc1b70376051a059c24b0165106e19184068833106420d45b78a561612148c5b70c660a424cac1fb0a5e10c24c9c47310bd1df627b842711c115ae4a6877c895f15ac25785849323117c4c642d18d22113203fc2d10a3101261d785af06660b74171801f009201fc0408413077a17ca0b6c1bb02d9263e2d786ba926b0a1449a49019202167a4c6c6d909d624024c5c56d07d226164c28586931307344c3c12b04e526163fa865e90cb0ea443248df896222bc2fe86130d02237c0fd48878962221a4afc95f0cb524c63418930930710cc43e8684929711b40bb486390c608021a2c34507e21534275894a930315a435cc6b90b0d25fe30d81fa92fb056c22748f391e619ca4bdc4b108d622a246cc8d9100122c62b487f8903313ac12c815f0db2206422748a78962229c45888848113022405b49798bce02da452c45f0a9613ac45248e388be238a453c54d09d6229a4bbc7f50b0d25d62a18537113925ce275882292e307bc2ac8169041d25be2a8856492db105c49648218b4620844ab496b8fd20d724adc42105d613242e9c8e512b610da02bc5d50ba6) (ReplayFast.packedGroup 6 0x50400a89e511b615f407e845308fa11743a387690ec60a244dd4085831200340ea814902960504122847903ae114c22b81db0a2a15944ed8224802b017c0c4800d00120bb41228085002a06940d1814b03ae013c0ed857b0eed0216006800905da0214270816284eb11b437588ee833b11f4229845703660adc1a985470afa13ea042c08502c723243ef40fd836613ea042c0850312017c12281a3001a07540f9857b046e06c411e81170fb6099c059c21d0e1d02161228189001a017c0d181d50af606940a481f3046e06c40f08085010208f408b81c10282012c00482ed01fe003c1ec83e10556004c25184e50b26099c2da84fd0aaa151c19e8353043a02cc38586ef0e121c1437f839112ae0a244b5869e81670e8434b401589c20052025c04b07be1f7c0c4805f048a06740d184a5001a002417681f3016603f40b289d713c209d402580ff04a21f443ed82d702c61e220cec18901fa2784128816500be09d41ef804b048a003400482ed01fe07540ce811703ae0a443e887890fb605f416bc46d0e7e189c34087f50d150aa62b487f904d90a461ef804b0fbd021e184866a80bf003400482ed048a017c043866a82cb059445a427580961cda0ecc1c103ae1cd4275882283a7003445b81d903a5097e0d184a5085d03f612280fd001a0024176879c81fb021c122800d033a045c07e85b7116d03f60f980b3010e09141ef819d0466013c006800905da062407f804b01fa05f63e887db09621f7a07ec3df01fa058e12e877481fb09443ef89eb08be1f6c3eb80958ad21b644c686c9039e1a044cd8782809707cc0c4800d048a14e413a804b075203f42a1853f046e08f4043811702fa04f414881a302c603ec04a416388fa228c18a8452812b003400482ed03e602cc1ef827500960ea407e853f0312091411b804f010e03fc2a1816304a20f4c04a872f0e5a1cc439c87350e660c7c40e899a812b012c1d4800d00120bb40f980b307be09d407e853f0312091411b804f047a045c04380ff0a86058c14881a304be0f4c01c84a504a2025412e82d70f821ef43dd856905521b6216bc2d70ee615a4154831f0db21f12154c6c90d021dc44cd876e812b1ee422f82510552025416bc7cb0fba1f4c3ec888b103a23ba04ac70f012a073c0bd85ff0c521cfa04ac7810f061e1404a831e8553094410e846b0eb9097e122804b075203f40f981890a7e08dc0438369001a09d411e81170522068c252817d027a14e42a1816300120bb407f82510166013c1ef825f06360c04009849b05520b8422d845d09960cd42c5825d043a1ee426f870f05ae1e04282878485af073c16b458b84a2137c2c587cb0fba1f043ec850587da13ac282458b8ed61db42b486df0d921b3434086430ee221b447787ce89bf1cbc39687390e6a1ccc1f6893289970f4c4d242d78a1a1a9c317826c85530b5c22982ba85230ea40d8806b010202141b4825f85ca0b7c23e82ba82fb091402583a901fa150c0f981890a7e08dc0438163047a045c13a80b3001a067c0db81470106075403580810412032c433822482c706240f98149116e05f40a3404b87a6012a07fc14d02c6069204ac81d0521012e13a83df0a7207cc0598189001a00241768245009602bc1d682a90a8614fc11b823d010e045c027809504be068c0cf8163027a03fa235c45f08d6122c2508739039e1f72250c58b0d86186c0fd817f0edd122e3ab81cf0e4111ae3bb8747067309b4250862681ff0eb407f848b0aca08842d9425f822e020c0d8806b0102037410580ca812b021c0c48245001a22dc10c89e4809f07cc0c48245046e08f408b8087001a002417681d7009e275a025c1f301660624006800905da0914025866b046a017c073809503ae22dc4eb4095848a003400482ed009619ac46d853d099607cc29c8275031208d404a805f0ace0f7c12f833908d5132e0a684df112111ae3b6876f0eee1dcc3b18435864625ea19cc971041e086c09e81a5094a058c19c87cb0f861f1c4d587c486730ce43d087dd114e1f0219cc45f0e1a25cc387425f809609140c4800d00120bb433581c1061106e64bb89a880970624006804b03aa1be41228087031206e40d28141029a012c006819d022e075c11981d5038209d41ef853903e60024176854704a216cc12f826d0c4a18ac40d864307ba0d9c00985650946117427287070672142c191831f0f410ce618f87dc8373012c006800905da066c0dc8209021e0c1c009431f8ad21b7a12fc6e50f1a1e943cb87cb0f861f1c18f87b68373003400482ed02c61294025819d022e075c0d8806b03b206240ea81c104a2097c0dc876c84bf097c3c0427586920e5c07e41b984da18ac321870f0ec60c8c0dc850c84bf1dcc3b1832303721434353862f04da1d720dcc5010f3211ac398419d8312003400482ed048a11641ee801282c7132c401404b810e14e40f980b30312003400482ed048a012c02781a3033e275c21a813d0282122c07f853f0ac603f207fc5470372116c1a482b8810f0624006800905da09140f9805f00b6004c12f842b08b215f408b85e304ce06dc0df819d0945013e0c4800d00120bb412281f3029222dc337805f002610ac22c81b7010d012e0c4800d00120bb4122804f029222dc337805f0096004c0b18459010f045c035404f84a20f7c29c81f30166))) (q (q (ReplayFast.packedGroup 6 0x7cc02781db03a607dc22f809504a2236c29e81490382021c0a581a50426051c252815b0fb605f4085869d0fe61f5c3e8854b089505f6283810b89d61f5a043c015048a0624027800d00be07840ed81f7010e05240e0809504a2236c2b3853500120bb407f81d308be012c0f981d907ae0c1c18182ff034a04f4107810b043a1c3c385899f0e19042e119845f0b0204e424482270186034c3dc82bb05ba0a442c386c30c5e186c3018273040207ec0bd8177021600640f48071035216f40be87db0fae25143e841d98e62076439942338f061e1412f8786829309140c4814883ef075c26c81a2812b091402f8189009e076c0e98015001a002417680ff010e091404a84a50346070415487830f0a26443c34171814a090204ac45f0b0227ac04a81f704ce1f3a04ac785012a1e1a027c087009d052618481e0809f0784122818900be013c0a48083860e0692027c7230312091400681710106013c11a80e703ae1dca041c17102e6078400a8245001a0024176818900be03fc0d1819f094a13640a5845f09421d5a027c17103c209140c4805f009e069426c8772809f003404181c104a205c400a824500be052c3b9804f0466040c04d875d0e8e21cc486417182e60914006818900be07cc280825d0296067c4818171028e14f418a4171835e05c212fc4b104e9097600a8245001a017c00482ed031203fc3a381730a02117c3b784b109410786122800d00120bb40c4805f002619ac21584590afa039c0f081a30946075c0d884fd03c20624122800d00120bb4009845901ce03f41b441e1848a017c0c4800d00120bb4009845901ce074c0f0825d010e1c9a12ec1f30312003400482ed002610ac12e814b028e0914335805f08b2039c10489e684bb078412e825f048a003400482ed0312017c07f846d010e1e0a12fc25d03c21294122800d00120bb43358251002a062402f80ff010e1d2404280950f0909760f0800d00120bb400984c7048a19ac3c3825d0ee50786006800905da004c26381e10fb6003400482ed0026131c0f0824500be062422c80e703a61cd400a80ff0f9e129412f8757010a099e3ea893111dd097e122805f0312003400482ed00261164073866b0856052c10989e683c3003400482ed0026131c122805f0312116407381d30cd610ac07f801503c2097c07e80850e42052c4f3425f8b0227aa0fbc26903ed0786122805f0312003400482ed0026116407381d301fe131c0f0845f002a09a4252866b04a207de04a82d70f990786006800905da004c263819d8336021404381650852017c0c4824503e607dc0ce819f028e06bc0f041f78012091400682ed01fa021c033806504ce0c1c335419d829606743ac419b81fa0914006800905da062402f80ff0edd021607e8245001a0024176818900be03fc3b782450312003400482ed00be03fc00a80fd033602143ba8163094a1284236877282c7154402f8189048a069409e8162833b04f4043855104bd0216043816503ee017c0c4800d00120bb4122804f13ae14d42be81c103ae004c07384d9046a06941288083027a040c042809b0f1223ec100419b82ca1c8c07ec1650852012c122800d00120bb40c481f3001e076c0b48559066a075c19c80fd033a1cda07ec2450312003400482ed00be03fc07e849b0fa103f6122818903b6003419a81d703e610a40b48147033615640b187db002a012c122800d00120bb40c481f3085205a40a38559066a066c0b1833903b6075c0e0846b002603f422d82b707ae1ecc3df802b0f910ce61f182450312076c006833503ae07cc2148169028e066c025800905da017c07f855902ca005419c81630937087438543398cce0ce21f1c2450312076c006833503ae07cc2148169028e066c0e0804b00120bb402f80ff010e059400a848f0d2603f446a82510fa20f8c258846b06710f8e154878685231d4c3ab856905210ce6398872b0e6a1ca4498889a866b0cd40c4800d00120bb4122830901f6278a19ac18900be09140d1855902d210a400a85810096003400482ed06120f8c009857d0936178c349845b06720b6c19a433983e60914006800905da062402f80ff02ca05a421481470296275c02580150b020f8c18480130afa178c0d1849b0d2614e424786ef00be0914006800905da062407f801503e610a40b48147029605944eb84cb061219ac12881a3094a0ce2265c189048a068c0f9842902d2051c0a581650ea61d5c2658720867302cc0f98189085205a40a38559048a021c00a800d00120bb402f80ff04be1e0c0e783388a7314e410e848e8a73011c19a41d5819a25c2043c189001a0024176824503aa273c12e8086845f154411745058d92167a1f1c30907c5097e02f80150296058c0cd84cb094a1d1c122825f0eb9132e2528245042e137c10e86f904bf11b40c482d704a2236c2b3858511ee1af4297868304bd058e122800d0312017c00a81a303aa02140b184cb0296137e10e86f2899702cc23684b1043a1be416b825111b6159c2c288f70d7a14bc341842e88d711b4258857d11aa128c12884e50a0e15a434f89010d0222fa1d0c26d0cba1aca0b1c18900be09140d1808502c61dca1b4c18900be09140d1800d00120bb44f2866a862b279411b42918ea212c43a686851135058e0a58189001a017c12281a303aa052404289030096) (ReplayFast.packedGroup 6 0xc4a183c773039e097c2a4876d08422024229876309ca11c4191850b0c8616220fcc7230a4a056c0fc845d08f21dcc0e7860102ed07e637a825f074a15242b281f905e316a414fc2f10eed07e60ad87230a4a1dcc0e7829f0eda1dcc0ad83070e46073c37a825f074a15242b285b30a4a10843b0894d0af6139c2a381f503e6143c2c281f889cf1db41a481f98ed2256c0fc853d0e2d0c1e3918773039e097c292884b053f1dbc300894a84bf15343b54035806a086c102c2190e21010e13688ad02e900d601a87890e6e097c14f87110a9a1efc061854b0fae14942a482050fa207ec30b87ed060e1f6c1e887b30612010c3cf43098a42139a021c39f056e010a183c46d060d08162a6854b0fae15242168309040a0f443ed82bf099e264c4508319804a0f5415343098e2215343df80c30a961524216820508e20c1e0e785250a9207ec30b87e30b9618a40bb874f0e7e056c184856a84bf00d412f829f85e21f7a12fc0350f9215343df87890e6e1c44290852504be0a7c18387d103f6185c3f685130b021c442a687bf0186152c3eb85210a920c643cf846f08620a1414487b313720dbc19c825d013615ac247c12911f10c6615b877d10a211ec1a788c701c50c1e2a587d70a4a133c4c9831903f61f8c31482ef0e3e04a41488383038e0e742b5429f8f9215343df854b0fae1cdc38885210fb6073c14f87d108da0c1c1c4883107321e7c24787b306460a2421886890d0e1a0c30186450d42252c164895702b60f8e15689a0860f1f6c14f87d108da073c3e487110a9a1efc06185250a9207ec14883070c2e1f8c08f81290072172c314871f01ba252c39f80ad02b609440f7820e853f1f6c0e787c90a9a1c44292829f10620f8a14fc7db039e1f242a687bf0a961f5c38885250a920a7c1f1c58d0f3d0a7e06182b708ee0a7c235804500ca17d212fc0350a9a1efc2a587d70e6e1c4429085250b6a097c3e881fb0c2e1fb41f1851390620e643cf87b309cf11bc3f343e38f7e14842a483e30f3e11bc218828505121ecc4dc836f0b1e0f2c1ed80b101c607bc4b243e381860adc273877d10a211ec4ba845708a20d3c0b4851301c60f8c311425f8a9a1efc2a587d70e22133c4c984731142009412f88310732169212fc54d0f7e152c3eb854904be0a7c2d242ef849209342b588fd0e890a7e40484e702d2188a01ac2ef053e14842928549043a162c2a68707006a252437f845d08ea1c2c1e881fb0e0a185c14488ec853f0a7c177c21d05dd0a7e14f85210a4a0874377858b0a9a1c1c35786ff0b3219ec1cb87050b7a164438545bd8a9a1c1c33d83970d5e16de267899312ba22822d2c303054d16662c5829f0a9a1c1c35786ff0df21c2437785250e1e073c2c6c1fb0c2e1f8c32186290b19095612a88008b230a24237887a8b1b255c2cc873e8b17152c386429f843a0a7c177c2f10e250a7e10e854d0e0e152c38686f90dde157c2b085210a9216a438781cf053e1c142c485cb0fda0bbc385846d115e10c401c82850512267437f42ef8df21c3c0e7870905de1bfc2388323072217822c4c5250c2e07ea14fc21d0dde16a438781cf0e120a441ef89a284bf0d24210825f0b0a13842a385770af2163414f885e8b0b0a8c2c8885e8a7b0f3c1f088ea8a730f3c1f080e28a3f0f3407144fd849208e2270c1f111b90cb61968406853f0a8c14f82f30022004c13e44d98bf60582265c3d5078e038a0f7c1ef1099066e0cd872908c21cca0cdc46f08c61e6a04ac19b0129013e0cd804e801b066c00641f7833607da042c19b010903f60cd80fc8943066c270449f8336275a00ac19b0029012e0cd804a8937066c4a3400b8336002a008c19b00210efe0cd83be82af066c0ab40138336004a0ebc19b03ad11ae0cd88b28633066c18c445983361692098c19b026104460cd81108897066c2f1406b833601aa077c103078203ba208c3c507010fde1e9871e87c70a5c16e439d848e1d121cdc56b06d31d2c1c1433983da15ec2a38427065f0f2c1ed80e28127024c0f9850e862b109c2be88de846708cc15b825f904a083422b42058fa21efc3eb879f04be0adc1cd847702d20fdc273862309aa0a7442f40438efa0fdc18a830301c500d623e86bb073a139c021847d0069010e0cd839d056e0fdc23e845509ea115c24f803308520a0c0058297065e0b7201ac19b056e2184273803502d208140b5820d1226176c1fc841100d6010c1714335856e20241048096862b11ec19982dc861307b42c443078a4a18040bd42ff8ffa161a178c52505db18540fd42d78eee1da41ef8716855315f417883c5062e046c11c823503da063439e42918a4a1acc13942678a3e149447b425f8fae1efc3cf88090fa109763d9871f07be1f7a119c543056e0e54113c905100d078609581d104e5076e157837083b321a410041d39296247c0b041a98ba200fa0d2c4bb01fd06764bb86c883371ea4381821d0ecd05962b4892482c701c4091803f0ba217020a5c0e9127e082c04c414982561712085c61b111103fe0e38194812b0f841e78012810f0ebc1ce82b8810709b43fb884e80bf11f4470404f801a059407e8723009e00340f0805f02c6136407e819d0ee5017e0cd800c809f078402f8189048a013c0a58082809f00340428758801b0914006800905da062402f80ff03c2)) (q (ReplayFast.packedGroup 6 0x1fa41b24455932616d441c441f824610221d5c993099e0a9c01288a08047084410c821d00450d4e1448862827704ec0b0431f883e070c3f8892284bf1b44364861b0d0226520cec4750ba5034e08586d080b715ec0f68559009e112c02d80a904bd016e02d8133009e15ec08183cf07c203a41a98913060e002a042c569033a0c7a011c02307121d643e487890e6e1efc1f680d3010a1c7c094836113020eac3ef879f08aa1d141238492810b1efc1f68759059a0eac15c80850ad61e4c36886c90c5e1fd4177856f0fbd021605786e70f1e1e9c2208249048a0e1404287df0e8a188c2b48017095f1fe424cc1c7038609b4139825b025617142e0869b048207ec30887e310361af44d68885095e12e41fd42cd8eb21ecc01582cc81a71f2401187bf07da1d643c487370712034c38f812906c20eac3cf898108aa10f4249c56b08b7095c478891688ab0fb4373878f0f4e0c9221ec8e9084f1d143ef826f065f094446a832e864b04a40e3827310ba1894313862d0142206c309867903f6103443f8241064a23d21b0c7590f660cfc17040d381aa1d643c487c900460d843ef83df0eb21e243e480230f7e0f8c1db87c90f121cdc3df83ed0f660d843ef857b084e034a214c62f130e1042213c00706c21f7c0f685590a720f3c1a9830681a7052c069874482971ba4027844b0c4604cc02d80e90205034e06981ed057e0cfc37486e70f1e1e9c2ac844107120264036841102b2206c1b882ad0566021431c862311ea24fc0a585a30412150c4414411838e184431281fb040209b4046c08d03ce029448d43618f7e00ac3d9836107c715ac1e0c1e50f260ee64bf86d086f711bc1bd436183da15641b0836707ba0f342a3842701c502162ac842902d2021422d874509ca071c1d0825101a625c21c2c1ed017a20ca1bdc92d097e14bc2e443618afa15fc1ee80e280470e241d2839907461d643e487890e6e1ecc3cf82a501aa008a152c2a50e3e04a405188f90ad60c4c3ef82470e8a0cde0e3885c8627028c2b483850a6221da152c2a5059b1f7c12682490e8a05ac2b542a58dce1e3c3d382a480470e943ac87890e6e1f241d1879f07321ecc373878f0f4e0e2401187df054b15a42c386c30d8218bc33c81c303df26cc0e4c5690b0e1b0c30d86b7103607ec100808d03ce02942dc85bb0bae23d41f7867480470e943ac87890e6e1f241cc87b30046078c0f781ed0ad6062438f8129014623e20c4c78904ae1d642ba8189004207ec30887e30c3a18a4116826f01be047c08141898f121d6412b888902d618443f187450c3a18a402e888104da06040e0819e82d7222441b88fc81330144438806a8117010402c802707c20a92028c55902d6098c1074023874a1d643c483a30f3e0e643d987c90186156401183510132037c028856b0af603a42a3871f08420c22028c57503ca095c4224023874a1d643c487370f920e8c3cf86e70f1e030c1c4808b0046188c2148169028e25c40c0825100a21d140c4818b0ad615d40f2809504561c7c30e8625122d01460b484290ab2071c13683a10c4a189c31484e51036182c30985ff0c82116c349819301fe07ec156845d05fa124c43f82cd12461b5a011c3a50eb21e243e483a30f3e0e643d980230e8a014438f8129014623e42b5857b061213740e4883886131d6405187d112be225a028c3a50eb20e64011874507461e7c3d9805d00a2137419b81c9914216d2028c7590fa20a241844023874a1e243e483990f66071c1b083a50f12071c3e483a30f3e0e643d9855900461f442378289107a1f6c1c48539084e0c1c27b833d06f6116c1ae815b1382196a011c4210046133c4504023874a1e240e387c907461e7c3ed85b5064611c419b8051004610f4252883f0391022e1d287590f121cdc3e483a30f3e0e643d980c30116188c012802106261d140a981c7132616d419b83618e3e04a4051885c866f0e9406c8103078214e426a895286271f240a887d105120c2438f88970146257a184c559071214e42bb8427060e133419e859306ba16d432d88df0c3607c6444856a811715641c4842902d225c412880630e8a071c13683a10c4e1394309845b11120dec40b856a80c71b9c3d3814d0fa2018c38f8129112e1fac1374063851211bc43e8191027203c4042856b03ca222430886190c2e1f8c30e881b0cb21fb4314822d020e22042d083610862070c13783b9011612640958062818b07c41a880c508220262183c57712c90bc6074809885c3028c47942918016004c14841c9894a13740e4850c853f02b4020829782660372110c2a3111d00d61108711006a08543ba4221806a085e11082170de90a46008865284cf091c2c941dd83ba04cc19b425f815a244a0fcc04700d503460e78956806b00d43ba86f5044607e43ae80d10e46097c292847508f211f43b787730ec6099c3bb83d10ed221e4184425f83f21d74068825f12920a7a0fcc54b0ee1034639181f90eda148c23a847908fa1dbc3b9876304ce073c06882d707220a2432b830883f307e439186f504be0e942a4856505e2152437a825f074a15943b686dd0ee616cc0e78581060e1dbc23680670ec60c8c06882d707220a2418486870d06191435082c907c6255a068c1290521019e1d282b709ea115422b80bf01a2109c214884705c60b8427d829700ce) (ReplayFast.packedGroup 6 0x1104026855b018a030c0108031008a041409384e104fe04f4107826502360e0419e87370ad615d40b581e511121d14308814d0d52105c3e841278186156c44e837f0a8a0a041e1813d041d041602280c30ab60014235814105b2138413f8167041e06c40df82630e6e15ac0b587610e8a1f6c28c851b09ae16c2010c441009a156c06280c30422037408f812f02660da4235803700d61cdc2b581ed04c6083c0ad8167035e06d413f8021020a19f43178603138a1f6c22a8745089609142bf849e820b0094172831b081d00be220804d057e030c2ad802f055a0c34158889d113e11ac1bf863b0a8a01a408283e7078a0f0c10789c7047e1cdc2b5857504ae1684368862f0706070c0a440f59112049c39284630ef101960028441009a156c06280c300ca00c402282db113a227c235837f0a8a0cf4140806907ce0f141e1820f02b6271c11f815301ea18440f840f588ba1fcc40d80f5089a149c20b85a104ae1dec240877882a704e415f82b10c6e181439b856b0aea095c0b581e5064a1684368862f0c42094c0c18880824f180c30d888902f21c92032c005088201342ad80c50186084406e811f025e04cc235803700d60194270827f02ce083c131839a80cb156c235803700d60b4c08f844100ca10b42448127004e040407c83690ad607b413187e50469049e216806b0042054c0eb83690ad6112c12281870afe07dc0ab40658ab611ac15687d108ba12043ed855b00c903d6275855b0fe6206c224844f0a4e056c36c859d04a20f9c462820e80cb13ac39b8761039e15ac13981ed04c6189410787f312f90136061855b056a2274235837f0a8a01a4032812f0786037410789970099001610c800481cb206c0ac86750f420edc3e0405582520fb415780550da21b3c31786470cf209bc1b3837706e2049c1a7405582520fb4157843d06ee0fa41b886ad0a520d1c12d8259125e02dc27885e50bd217ac318823b01ca015420480f50b9e19f221ec12907da19821dbc2af0d59001610880048733105c144865708610016002821d0f110016002821d0f910c9620e84f10bba141217fc94f1111001600280db843a1d62011c2890d1d0016011800501b6087417f431d8ad20fb440086b913161b04091812b0cf220ac18e840685ff20d43d987df0f3e0e243eb83990f7e0abc1f68569130a0dc429882fe854b1ba400682450c46017408180e701d60f740eb849f031a038a06dc21d07121e9c3c786e70fae1f7c2b4802b106220043cf86b70d82206c33c89a703dd0016002821d0e6d00162c08023071200141528835076e04a421e83a5075a036c3d787a30dc61e2c3ca89b70f621ed4192874109ae124c133c57b04cd10f6094883507121e9c3c786e70f661e7c1cc87bf07da0c9421e84938ad61e4c3628382864b0fb4192443d8b021d14123843c876f1c7c1d68718854b08741c4871f0252028c47c856b0af60f8c313867304e609bc20481c704a21d1415283ed10610a960f6835507120edc3cf855b01860a9446d84fa87c7184c4e44005800a0874078825d8b02097206dc7bf075a1eb2002c00506aa036c1da8831059a0f8c418833f07da008c1da87d70dce1e3c3d3838903da15ec0d0874503ba094449f84fd046e06041d18429070e005c0a186228853037c0e3860b0c26064c100801d01fd0e8e0e386d1103610a21c3c3ed03ba096c0e3833f0c4e197c13982cb025623d42f382410112201207fc1c707da182c309819301fe07ec17e852b03ce07a449785c309e2176432641dd838e09b406cc0d90c4906862bd87d70dd2112c0ee87db0b6a073c41c849281b70d5410e83b681b3189c40d861300b321fc0fd400580460e241d2839907461e7c3d982a5000a15ac02c816b0e8901662b581e504ae15d41c483a507461e7c1cc87b3054a1f5c15a86e90186156c06988c10b3e16843ed84e507ce135c1c389b50a860cf406c8539100a026c02c853f11a101662a2805900ba0a02002c3a507321ecc3eb86e90dce1e3c3d380c30ab607b42bd8871000a1d140e380d504a2098c35283a100d6189431384f300da206c30981fb0402079c0f4887f014a16e41f785d681ab15ec0f681a0800b030c0f680d90af60e8c1cc83a5001a035406d80050295124e3e8880b04e91236136826f039a04b21a7c34712f223d2150c5e9016d0826097810283f301c409640758aea07941c18253020e04b412b807504d906860a184fa81df03bc27d4143849215ec11b8095831e02520a0c03103f104fe26784810871001624982b50ab621c427d826309ea0012087c547069e12842c981a1012a16d428a84a281df083c0a1823681170824045810f0129022e0a98141027e09242bd800907c2025415384e680b30164077820f00d205ba02cc0ef022e040a002c2490af60ad4002806b011601640818027078a03ac11882a1070e002c2a184c90872164c2518511091913ee1078237036a05ba27ac2490af60014010802502060f14075823107c20e1c005854309ce054c26681a30b26075c2da44e78992164c21b84a30a2216d222ac1c704e5049e09389b08757073447a4121824204942e0436784b6250a181c3ed11710bce186869483b307640fd428388aa0c0c1d5401387960f6c1b383070a8e0bcc005801300220a0a25cc0a50401124e2bc857707c2002a1b2c2890d02)))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc3ac800d0fae00140f6857b004209243df83ed00b6052c3a281dd04a224fc11b8623031e14e202dc7b30f7e0e2c1f682490af607b4374801700b618940ac82cb016a0a7c04c405b8f661efc1c586e70f1e1e9c067805b0e8a11541c3812b0c2623d412081fa80b70924374805a819f092437486a500b61d12066c6c31001022e15b889f018607b417a85db078a0f0c11c404d90720a0c2da40418c0618bc026403780ba0a7c03580e70411008612481ed0af621c42c0855b0186031401083df08d6014401b82b700d604cc06e804104fe25c400a808a801b00343e440bd83b202060e1812104de0eac13940198f7e0fb4040400d8f12003400287b3003215ac2ba8257017a0334057871f122e189440d87930b421efc4dc83e7022a0e0205ec56b0f66110400280cf0fbe02f43df80270f25033e2b582570f66097448b862510361e4c3df80bd8186035200cc00d0f6608443ac87370032026c057871f025202f446c87de817b1d6404d885b0201006600682110eb21cdc373878f0f4e006405a80c3017a033c3df81050fbe009c081871f0eb215a41f687b30e6e1e3c22089ad12161f6c152874510021adc36181590c36180c0fd807d0a62110c1bc4019801a1ecc10887590e6e1b9c3c787a7000a03fc3df81050fbe0064081c12910021b0c3178102803322c400c4031803a065a00cc3ed0032009e36487f5100100663d9871f070a15a437487370422110433a89ad121609443ed8019082e118c49687450096234c152862302660f74225857f001500663ed871f0eb21ecc39b86e70f1e11043e888010d86186c30180270e8a071c0fd80310402079c0f48445014e00640ba402780960a9431180d700ba0a8c0a88026820b00343d982110e6e00141ef871f0252040431286270c5a206c30986810cf2041202ac38f00a904163df83ed0f661d64082846908c61e7c08787d0820b1efc1f6844105761ecc3ac86e7020a24e43cf810f0fa2105c477820103f610c404e80a103ce0be413b410f85320f2c1b784d50caa12040fd87db0a56242a082c129102504062c08455073a109a07fc44101ab156c4128349056a0e041b783bd05aa0c5c08980dc80fb071c0fd817b0402079c0f48029040500c60e38455006205ea026c1c708aa010c018c11f0a81008612481ed0af621c42ad804d08d6035401b8030801b1e2401080cd013608440028759001a15ac2ba82570782042c3df865b0da2156c2d0807d07ce21d41af400d84221d6439b86e70f1e1e9c01080cd01361104006871f02520cdc07f874502020d542ad81150f7e02061c58360801b07b4373878f0f4e026c05680a90c4600343a282010fc618a435281c304a203e40a187de80431e24108844100420e2c3d3878f0dce1cdc3df87590ab6030c03e856b01021c7c09480a301fe0cdc3a2810182021f7c40088730d86189c081c61b13a504062bd824701df07b407740ff8252094442d826e81030084002821107161efc061807d0ad61d6404080fe80fb1d6412b807c81ff156c39b86e70f1e1e9c22081ed041e03543ef85690b0e1adc40d89a701f21d14006824509f605bc29f857f00d20c5c1c040f98ad2161c361862f08aa03d609581c881ab092406a408187161efc06183910f3e08443ac86e904a200c42b5807d82161b442ba87590b42100c1b44065880609ba018c26504c601ac0a0829680430844220802107da0cfc01880b5040e082c1b986650cbe0564406862f0c3619c4365881f00561e4c3ef87a70f1e1b9c39b87590e3e15ac177857b046e08e40c080df00ca1e7c0d08745097203fa018c02107da08441aa803106c21c7a018c021067e08441aa8441000a1e9c3c786e70e6e0b343ac83c10ad607b4018802b0fbe050c2bd84fd046e24fc0c08623002e01943cf81a10e8a0e1c1d1842880cb1e9c3c786e7078215ac0f6802b0fbe15ec11b818109fa03ac19f82af06060f8432f880d01c61b2c46984290e8900c63ac83550e6e0b3437486e70f1e1e9c132826300d601b409980dd008e01f4040879f020626dc15780eb04621f6c181849f02b210443a2402f8bca05742dc40218f7e08443ac80c30ab6110401087370e3e04a4051831311f20f8c3ef856b0c4e15ec0f6845504de1d14128824701dd00862ad8005018a030c220804d00ca00bc01080310072011407c8069020a043c39b86230ad6095c0b581e50e8a04440ad89c7028a040416a843b0fa2105c23180f505a104062ad889f0202272c3ef41118aea156c107811b07020dfc2a1833d05aa051c21d81810fa2220420b85330c3d043e0028441009a00c4022810501f201a402380d70ab60314061826501ce083c08e87a70f1e1b9c39b8623138e0f9c0068143047e077c3a285b10ace227c2be83a312160b6427f851b0fb504162a284e111390406126810e81eb186c07a40f9800a110402680310ab60314082403180420014220804d0ab60314061835501ba047c097813308d600dc0358031108e13840b3820f04c606dc2a1842507020f9c18b82e905560b9418d840d0cfa18bc1c1856a8063156c235803700d6047c39b839b03da098c107815b035e06d401880f90e8900c608f81c708aa189c31486130fea17fc0fd81770a56118c3e88587006103e602e8245033d00c614e843f05ca009c180810101f206ec0884021800a) (ReplayFast.packedGroup 6 0x206c31781ad01f326240e440d387221d8c1c5876b043e1d1c0698251011601f4124857b022a1dcc0e780f90ede017c39e804f0a1e005c07e81e301fe1a4408782a90a7903fe3b9846d0dba1d943af86db0c36180c4a5815b03fe027c1ab835b00ce1dc420b827502ba10c425384b30b8619fc32685730d51019e2a9847d00cd03f62bd8249022608da02fc46d039e1d943af86db017e12d434486a704ea141c217877109ca105402f40f9839e022c12c825b0eca1d7c36d8101014e1cf43b883a3017e13ac233890b0d4e15c42b9830b0a15034e1c5876b07221d943af86db03ba034c39e894d049a0404027807d0af61dbc2878115002e1dcc0e7846d01fe1a2436889090b42168c07c85270ae613bc313843104e20a3407e40ff88da073c31780f504e2101449440f98d02184c2d0887f0a4e03e40ff40f5839e18bc301827102c622ba012c02b000a03fc3b7810501ea036404582490af604543b9846d039e094412c825b0eca1d7c36d80250ce219f433986770c3602fc3f486810c86210c39e8909013e02941ac835d051a044c11a823701be078c1dd830b0832142c2ca85dc821f02a415682b7114a1dc2012c08b049215ec08a8773039e09643b2875f0db61024012812b0e7a23d405f85f9021e1a242fe810a822b16a4467410b88da12d44cc81d2820b042c06c87650ebe1b6c0ee80d30e7a2534126857b10761dcc0e7846d020a00962bd804f049a009428781f501d208f4089c18d0a790416338867d0ce6206c31786810b42168c138857309de04ac3d581230bad009602e824d0af620ec3b9840708360c6c3b180450a7a133409b8267004a157c17240ff800a041407f80f581b21ddc2b482590eca1d7c36d80f50d7104461a1880481ff022c10f82490e8e039c3b981110ed60cfc0458251049215ec49f825b085a1d943af86db022619c433e867302b21fa4165835f013e029404485e50b7204e428780bf01fe1cf2089c33f04b2096c4838409083604ac06a89670c7618d4089865f0d920c0c48582b282271fa414983e28223022c12480e70ee6087c3a3825904b61d943af86db02021cf41d180bf0cfa241c3b2875f0db61024095841b12ce1d8c48580a70ee1039e2d480e6821f184c1f1817103f50416082810b804e1dda082c21f0e8e077439e824d09ba034c4a6857b020220ec3b5853d0ee60cfc211818d039e128c27285a310421b243b187e9090a25a41ae40d38aea034c2d04101809e01f428780ff8a7a054402e813681fb035432640f986b610c2053c2b70aae11dc210884b014e04fa067c2e7098102a629d837c80fb02a403e402b800a033c002802b0ed9039e23f849a805700143ae802b000a020c1d283890e2e1da43b583ed067e0b8406cc21f0e8d03560918148805700ac00280cf875a1dd2004c55108ea002205fc62f0c3611540fd82010256023203ec1f5017e01f2066c7d708d21e7a015c00500561db2053c45708a204f40de402b8712001404183a5076a276c10f855d0ac2158c3ae87230ed2029c00480cd0ede022c3b5876300560fb4237877706ca09242bd86730b2614f420d84c50ee50336004876b0e8e1d8c3b7802b078211bc3bb894d06ca09242bd86270b261a9429e84cd0e790026210892b08ae002409e8304814f029c3b540ad89ba099a053c7470ee21d8c01589b7055e0f043bb877306062534011824909361dba04cc28f0861022e12b875a810700143ba407d86a20bc203ac1e703d2029a017c27b016e00bc2264005843208740024063911218443f1861d0c5201d202dc569038e213c25f884101061b0c12d82590c5e09cc037812c8083014c066402183ca0bfa00cc0d904dd00360e78434800b1f243c48211001a1f5c2ac87370dce1e3c3d380050eb200641aa80210e3e04a408187df008215ac2ba82570706189440d87930b421efc4dc83e71199016636180538c5e186c05e404186aa156402089b9067101061f687590252040431386130c4a206c11486e70f1e1e9c0ec80370e8a091c19783ed00b21d6201bc6070c26182c0e381dd03f6096447a81e700a6065a010c3550eb21f5c2ac800501e200842b5825703ca09743ef80370f7e0ee4473403781860d241c083e7004f009c33a4021815e03c41aa87d7000a08a41c283df0fbe00843df83ed006e1d140208251010901061ee824511aa147a01bc5690fae1b9c3c787a703ba096c12c8037002e188c01886250c4e18a440d86130bfe167403e84e508ba1a4a018c1c708aa04ac2eb8605019a000430d860f0062080201bc569095d0086057838503da156406180210e8a010406640198e6e1d6400687d70dce1e3c3d380050f6600643ef802b10021efc36186c10c5e186c33c81c3017a03e438f8745021615ac122808b0f3e0e440f740218dd207b40278051048a00dc31140198e6e1d6400687d70dce1e9c00280190e3e008404d80ad0152188c0ea8251009a1d1407e856b0aea079447c87fb0216048c09586110fc61b4430e86290b3e08ac0e1874f0d31013642d86a480331ecc3ac812901460cdc47c87450ad6091c2bd804d01160062026c7b30f3e013418440218f661cdc3ac800d0fae156400280210ad615d412b83c103ca05ac08587bf0e8a1b4406180c5049a16841f383810bb6150c2a2879f03120e44311806302d2051c0c585388043)) (q (ReplayFast.packedGroup 6 0x5c12c86f504362004361862f0da61bec38080f90ddd005e40086c10cf21b0c31786b7103615a436986fb0e02167c018826d003e069c0e44015800a1c14002870900ca001400a86f504ae253400b8247049201fc37840178dea095c4a681ed0af6094436986fb0e0208e406f801711aa020c376868d025203cc2f885ef0fc6189c05e807481070f840758290802f1bd4378801700ff1bb43468129066e01d200bc6f10dea095c4a6857b00f21c3c03a857b0dea07b41288239127e03c406f823703021b4c37d870100fe005c04a865280ff072c03f81e10c4a189c1dd860b0c2606540d281fb0956247203fc1cb04b2096c47a824103f6185c3068193034a015a00ac07f000a005412682470dda021437b401580fe019400280150dee021437680830e1e20ec054c3e10d450216346848e81071d8402e4015800a0054376868d10b6245a00ac00500fe01942bd883b0e1e005442b870b0da61bec377873f039e189431386291036184c2ff820103f6252c052809f0a56079c32e81ab00061b6426c407f80ca001437880830dda01fc124808480ff001403286f100fe021637b816b00b901fe00280650de201fc37680838d1a013402e407f8af608a437880790e1e1f8431386130c4a206c36986fb0e0207ec43f86f507d6034c03a40798b520f842c983cf098a0a4202ec8570ddd00562bd8581002a01741f083cf00be194a03ac21b0ddd01960028710804b07a4012404b8aea23043c886d103a20714317861b0c4209bc0fe8107014604b201bc18d034500c635b86c3103618bc032867480570fbc20f4025813e044200fc12b04e201e42074005800a088c0414005803e00143b6401f800a1d740028723003e020c00280d8803f00dc002801f0db61d7c3b2877702061c5a00fc037004a0d54015800501e201d403f825104ae096c12c808b0eee15a400f87f90061007e36e80af048a012c042836f135e0efc0c6827d046a007c06580fb01b9021602582450a8a14fc1a5834d050208dc1ee818d001500c630a803080ff01d401b80050eee02143b54075804a03c401b8355000a01fc128825704b609640458777135e15a42c3857d0d8618bc30d8031048a063411b81e303f500c63b2875f0db61cf40fd803100ea080203fc025015e020c015834906de00dc00286db0eca1ddc4d785691002124435b86c3103618bc33a859f0e7e1a940e1826d04de0f9c27287730e7a03540e08941098e1a6c1fd8441056a121c03f4037800a1c8c0418005006e036203dc237015208f201bc07b004a020c01580050ed60fb4055808b07be1c5c09480b10c4e18b433c80370ee219ec3b9861302521d943af86db03b223d4194840a806f1dac1f6808b025202c431586430c4e184c2bd82570eca1d7c36d81d911ea00dc0e6873d048e20ec3b9846709d62462058c57b08aa09cc39e81cf048e20ec3b940ab8b020d5416b876b07da04a400c407b8106087c0028747000a00ac012807b0105024e242886e80f70f7c38b81290eca1d7c36d85530692014c344807b011602fc3b780930ee219ec3b981cf04e6189c30981fb13aa078c18340938af6105c2318431050a27541b780ab0162024c416850e817f154c1a4822113aa15ec211866301d224f203dc6db0eca0f7c38b875f00a61a9c094826f0c4e18b430981d9017e1dc433d8773039e00641f383eb07de250415b876312ae11c419184e909de1b8432485c105fa00f403d40bf8ebe0f7c38b86db04de189c30981d90c0e189430e876500a61b442a98349088200641f389410bee0ad414d850f027202fc074894d0aea07940b5822b0b3e269c24b40e983e6205a05fc42b13a9009601280050eb9009600280250e4502e619f83430171029e04f86c6804b00940418005014e1da2054c11701d9029e00287650ebe1b6c053877702060362053c0d90252028c47c8337129a1cf42bd824710761dcc0e7885c80cf16a441440098572002202fc1f501d226f4008405d879e0f8402e8151026e002a012c083000a1da438b802b004a001402f80d90eee15a43b2875f0db6161c361862f131215a42c386c30c5e070c0e4405f87ce0fb43b583ef07d6087c3a380a90722100c2008763017e019c128808b0b3615ec08a8773039e029c3b7846d00be142c39e869d0fe6043c07e40bf849209344a6816b0e79019e03383691299019e36e87650ebe1b6c114857b022a1dcc0e780d304e21cf4314862b020217fc321876f129611b40ad850b00ce13ac3b840a987da1dac10f874707ce0fbc1f587650ebe1b6c07a82510116166c124857b022a1dcc0e780a70ede11b407f876300be1cf407e80a9055a0adc3b884170bbe0ca427640a7839e022c12c87650ebe1b6c080873d017e1a9c0688763014e1dc423383210a1612ac18540f581ea25340b5873d049a1d843b9883b0aee14f207ac76b0aa617dc36e87650ebe1b6c11482490af604543b981cf01a61cf4080804f0ede143c236801701fe1d8c07a86890d221eac087863701fa0ac4452877102da019a07ac7630ee6073c36e87650db6180c07a894b02b6057c033877081ff11b41b28289064618fc34f82cf0a160b2401e84ef09d609e2069c1cf0d4a013435a83a10c4e02940f3824109de13a430586070c9206140d240258056001401280d301b21ddc2b487650ebe1b6c2c386b70d86) (ReplayFast.packedGroup 6 0xd54021807100ae01341d9821d0cf61d8c3b884690ede0a2420b84310d12186c10080a307b21c5a026c355002a0024021807100ae013437f405788fe133c22c8439063210da026c01500120d54385846f0512013430c86170cb21fb4218852d082e1c3433d838906b90136100868d00c9010e00a80090b560d54038804300d2015c1d9821d0ee61d8c238804b802a16ac1ff87650db61d7c3b884eb009625341ec8717014602b439e804d04b609640e7801500a6028c35386d110ba141c285811f024a12ec18d89671022104a02bc355002a16ac034870f0dfe1bd402b870c80d301d441740578aaa1c0436983ff09d6012c4a681ed0af611c40e787010df61b4c1aa845907b2151c376833d0d1a014c32d86a706be0d8c161850a8087015c10e876300ae08743cc87730b5608741ff87650db61d7c3b7828900861d84344894d08661ac425282670e79015e3cc85ab0e1e1b4c37d87010dfe1c2c3b0894d00ae1a24029806587b21bb202bc28908661ac425282670de1010e0e7862f0c06014c06a803d115d00ce39d857b04ce276426683c7067500260048713111a0026074801500660d54004804306660ebc24385af04d222542f68049058214dc2aa82e3052a035c023880108261b0c1de83e507fa18bc2f980eb00d2046c08c81df011609143344043802a0ebc1aa802385820ccc1d7848705ba0b8c46388e4801301c401980150012263c22e847908fe008c021821d0ede0a242b482ed0b0e14bc35e86830861010e386870b082e0a24218868313bd002600480238dfe08743b14009857215a400a85af06aa010c3b5833f071a008c2a88479001215941d980ec804715a419f838d012e140400a80230ede015c0324097861a0c44187880e80cb1b6c1c68313002a0ffc05a405788fe0e3418985af07fe094404586f50ee21d9436d8717076611a415785650a6e14d402b873d048a013c3ff893f02a2143a02bc25b04b20c4c02b88bd0c4e18fc22a80730259008e2b4819b0512260c12f84bd095a244401186750b3e0fcc3af85690512097c4888983095a12f41c6833f06a6027c1a08649063e179c15780b7012d008e144838d067e09643b886db0ebe0abc0118375017e0dc2021c569002a0ffc2aa821d0da61bec380870700820cfc1c6806508f203b4210845108ae139427b820d0086167c36886cf0c5e191c13781c301ba123408483728087087438086d30df60104376855507fe094412b894d03da010c3788245126e0f5c148404384b6096402081c700ae22f431385fd08aa07e402140ed8e021bec369870b08de0a241a989830682029404f84bd095a10643248431048226fa032c7010da61bec02086ed002a0ffc38680ed00ca02d6043880080cb11fc38687010df61b4c2aa80150b5e094412b894d03da0194378824509a6235449b896306620a42032c469038e02d433281590c06019420840b584a20abc234838d067e02a41ba859b016a083c0ad89c3089d015e0e3825b04b215a4142828b050e10dc252888510821b0c02b862f00de1152076c469071a0cfc1cc870a80930ebc160804881d70ccc1d784870b5e09b40e085f281931adc400409780460dd2019c8c9006602ca043c6b70d86206c31780dd0ce901d6043819c806700cc380821d0ec900ce07480750066025c0e7856904da1894313862910361fd42ff859f110a1394258850300ee026e10e876e80ef154403b4097839e15a42a8826d0c4a189c314881b0fea17fc2cf888509ca12c4281870b00ef11d4210890e806700cc369821d0db501c607580d90de900ce03a80330dea1d7c10f87470882073c00a83ff01da2364052809f04b215a42c382ed0d86079c3178603000609cc2fd807102c205d2019c25b04b2073c2b480750aa200541ff80eb043a1bec0208033096e160c41386c30d7e04b403880770c06190c284856d11521394385845d0842114c0ad81748067005410e86fb00821bb412b894d03da09442b4855107fe03b4078846d08e21c2c37f80330136098404b8335055a1c1c4bb833f014a073c313865f0bfa1a7c1398071008602d41bc859b07e2142417684a9123900ce03681cf10ba080403886170fc6172c31481ed039e080402187e300661af406488850de21294469844b09a215fc14840f18df615a42c387f5002a0ffc07681cf0c4e17f4139807102f503b602085690ff20352075c21309bd01d6464807501d32164377407580ea02ce059877281bf084c3b9407580be03a410e870d00be03a410e846709d615a437986d30df61c0406f405f843e01d2008c3c907ae017c2be801081d31dc43a387650db61d7c27584670ad2037e3fc81cf008200541ff827301aa01dc038850b139a1a9a06ec1c304de0434246404b83ca095c02540d5839e070c39f827304b604b2069c3d5078e038c12589528197072c4aa40c58906133c22c8436817f0fcc1f8833f0c62221c2f280730112171c31f40b1878e092a057c4690e6d02ae1cf88d6812b073c1c682af01520fcc40c809481530cfc1c681da812b0abc2758465068a142c283844905ee0c9c20e882a810b12d440a4083858e0d8a00ac26906aa005203cc0a900f101fe329855b0189019601e817a802b005403280050df901d610986f4802b001400a86f8802f171436b8651065900560028705002a019400287090e26))) (q (q (ReplayFast.packedGroup 6 0x1b4c37d870102061bb438583c10dee0074378831507ba009e1e68290803b15a40e3884f13a22364361801d0c5e0132006c6d30df61c04038870902061bb42aa8581006a001c3828269057e003423a882f084216cc1ee83cd0522130c27b885f0d2611441b682a300fe0ae2006c6d30df61c04038870902061bb42b48035000e1c14385800d06f61c3c37883dd079a0bb414881e500d1005e36986fb0e0201c438481030dda15542c08035000e1c141348017004e1bfc24288930b660f741e682910846130c4374027806a001c382855500e21c3438482bf056a009c02f82bf0b0200d438383ed071e039406440278e12155400387050e021bec369804900f1007e1a480c6802f1c3436986fb0e021c2408186ed0ad200d43858463133e0144378802700ea0f741e682ed0b0e0a440bf86b70d861b040188491097a206c3178679003e00ac4d3801680eb094412b86f707ba01d2013c2bf004e0ad403cc05f0e0d01c601a80070e0a15a438086fb0da60f4c2c380590dd9017e1a4822680271bcc0b98035000e1c1413483a7072e0ea438487070dfe01c4112856300be1c4c009845b0f261bb4368862f0e9e23f438786f1049a01e2009c0350e021bec36986f703da15ec1ef86ed00aa004c386405f806a001c38283a70e120e5c38383ed07121c04369805f006a001c38283a7072e1c1c1d486ff004e1c2436986fb0e0215a403882b900921c34210845109ca06e2024c25908d20abc26d84f10091009e38486d30df61c0408186ed0ad20fb401a870b06f60f0437886f707ba009c03ac1ed048a234c49b829080e3155437a405f8cea1b44367862f0c36191c4c48367038617042f3820101120dcc29881fa804f0944013400d8ad20032014c05f0051015e313868108da12d402b89350865015e31586430c5217fc23681cf00ae032c0bb86ff09ca056c1174069862a1bda02bc4b50c4e18a431586810bfe190c219817b058a143201fc555007d0146231896c80470f5c1e480e2801f003c37a80230e8d003e00780db0de5003e108800e8047087c3ba400180a2000401a802300a2000401a805700cb08743a34057843e014600086f5006a1bcc007c2130e2100060078501000101261c78048809b00d424c40438ab2010a025c461073101262a6831c802f248400b4043872a08ca010c035004100461228010806716b406940158a9e02a2004c1ed00a100060008009000e006c00a4001800200cc10c80070e6e073c13686270c2608444a88758807f15643eb4033800e1c42000c009000e1c443ba8001005b086439b4001800e0054000801b87b21c7a000c0070e221dd410887590146216c00386e70f4e1c443ba82110eb21e3c029865b0146073c12d8259017a020413986190bce04942e6801b017602dc05c8001011e259c1b182fb01ed006e003871104ae15ac3ba82110eb21b9c3d3878f017a185c2e581cf04e60494040803300a61a9c332865b014607b412d825904a200541ff8043067e0e34000859712ce0de417983630882119c17c817c8003001c019838d067e1b9c12c87a7039e1c443ba82110eb209cc092878f017a185c2e580810bf2174430880530cb6028c0168467007e00040b0817500360d8a01fc5f90ba2090401f86a9027605d2016c0070f4e1b9c12d82590baa193c0e7802d02f600fc000816102ed00b635381cf000e1104275817d005a0bdc28540438c961c443df83930186156c2388899041d00ce00387110eea08443ac80a310b6001c37387a70e221dd410887590f1e014c32d80a31156096400386e70f4e096c0e782570ad61dd4108875904e6049411d866d0f1e02f430b85cb00a61b4432d80a303da094400a83ff00661efc1fa80c30ab6242c2ce820f0fae13940ad894b0fa2108436a81768067196c465402d8d4e1a4433281cf000e1e9c373878f002a0ffc23380950655002600480070e22001c4294009800e1f7c00480070fb6001c01687370ad21fe439f402d800e1cdc0e7825b04b2095c1288569000e00541ff878f0dce1e9c2b5877500821c7c019812d00de01b401688490e8900b6374844b11a615fc0164033839e0592016c3d701c5008e011875880531c44011c2110ee90026004800f800e1dd2004c0070e2208443ac400790aa03a400480150b56010c1d786ab04d2001c44a84850a6e0af400783330092039c267813f05c6145c28e8047033206cc0ef400f8aaa1bd406c87730096119c3b84007802a010c1d783550046002400a85ab00860ebc35582bf000e253400787610165003e4a685ab075e1aac15f8033001d001e22f85ab07b2001c026802d00521c5438e871b04ce073c25282748053028c10086170fda00a43a187d512c2099a014c0a304021f8c31486170c861fb42e581cf115e252c42e8915038600a409281210ba217e401f80010132105c0b0402d838e00b438e80850e3500b605182010c2e1f8c2e587ed0c8618a4016404d81361c2a016c0b3038e05dc0168915038602042fc810a806700cc47f80de8067087c386400f8eae23fc02640078b5615ec1ec80570b2627641e3800f0066001c266821f0521001e271849d000d003e2528191038e138c24e80070ea61d5c23688150099001e0f5823d00f6001c007809102a9015e12182470ea61d5c245873b08da0214026c92712de1d52021c0150012) (ReplayFast.packedGroup 6 0x264c3eb801507e209ea007c0070f3e00a43ac8711006a09a400287b300021f6c00187df0016003c3df839f002222742db82b48023001c3cf80290eb21c4401a8269000a1ecc00087db00061f7c00986170b96186432c85ad00160cf400b85b70ad603341ec80ad0e3e1d1405181c706c60d7c163817a801f001c01487590e2200d413480050f66000c3ef80130c32196419f838d001e0d7a004c0070f3e00a43ac8711006a09a400287b300021f6c00187df0026185c2e586190cb216b400587a70dce1e3c12b856b015a0f643a285b70e3e071c3eb80cd014605ec0bb803b007a057447a85bb0686020c0534003800e1c443ba802d0006001c01487590dce1e9c01a82690e2200141ff85690f1e01040104003800e1c443ba8219000e00a43ac803504d21c4400287b300021f6c00580090022000c39b40118902011414e893a8007096401480070eb200d41348711000a1ecc3c787a70dce010438f83ff00c615ac40082ed0d86079c0f4862f0c36183c10080a50006090430488f5039a09cc03781970e8a013c00886228013001c0148759003e0024003800c8013001c3ba800700461f5c014878f0f4e1b9c3ac8737008200d41348711000a0ffc031856b0e3e00642b4801d0012094401040098186002403e81350dd225c4311829f00d60fe4013401d804600fc00387b300021f6c00587d708e610840148759006a09a438880050f1e1e9c373873700820ffc3cf85690f7e0ae422884f90042001c3d9838d067e00043ed800b08e610840148759006a09a438880050f1e1e9c373873700821c7c09a83ff00c615ac374801c804700a40038759006a09a438880050f1e1e9c373873700820ffc00c879f0ad2110405782b50eea008c3df855b0186227c010800700521e3c3d386e70eb21cdc020803504d21c4400283ff00c615ac0f6871f0ad20944077820f048a056c3a281c702ee25dc2fe40238052001c3ac878f0f661b9c19f838d0046095200cc0070f3e00a43ac803504d21c44002839f0572214c00380290eb2007c00387750052001c3ac87b3006a0e2418982690e2200141ff87a70dce1cdc00087db001600643eb8473084215a401f845109f2008400c803f0052001c3ac87b3006a0e2418982690e2200141ff87a70dce1cdc031856b00021f6c00587d708e6108438f8135073e1efc19f86e90f1e0076128825b04b2095419f8569006a0a2c00e86a9118609041f385c100da01ac013c0c110d50066003871110a60062011c2af067e15a401a828b003a056435488bb002a079c0f483f30b7e0a8200cc00700521d6400c801f8a5e0bb200cc029000e1d643d9803507120c4c1348711000a0ffc3d386e70e6e1e3c057839f0f7e15a400f80190043021c2c34019855e00d400c86110c7a08040fd80730119007e157833f0ad200d4143828b003a05643f986a9117600540f483f107e600ba00ec6b70b0d006615781590fe600542cd84488017001c0058737001b214c388400b800e002c3eb87b300021f6c0148759006a09a4388800500321f7c2d6800d0f3e0ccc23d801b0162145a00dc4f70995003600387d100521d64388803504d200143d9846f00321f7c144800d0026186432c801b0a5a0a240518362803300a400387590fa2002c3eb87b300021f6c01a82690e2200141ff87a70dce1e3c020871f00c6016c2b58745062a008a006c4310fde004a005c0070eea001c3e88205000e1dd4003871100521d6401a8269000a1ecc39b800d08c6105c220800b0fbe004c30886170fc618742e587ed0c5202644778431094a0a1414682890f3e00641ec80070e22030c2ad80070e3e129400087db00521d6401a82690e2200143ef85ad0f4e1e3c019801d0322099c2b582570aea0794116822b01c21254067401d8e3e1e9c37382690e8a093c0e381ed02f605dc0ad815f041e094413581250352048200cc029000e1d6401a82690e2200143d980010fb60ccc3df82bb067e0b7c01c8045008e05ec0e081c70e8a005c2b583d9048e0f541e38061006e038a00bc5750041004e100800f8146006a005c029000e1d6401a82690e2200141ff87a70dce1e3c2b48041125a1c7c03187450ad6013c008862307920f5c005880111a60944043400d87120ec41cf879f0f7e0cfc0254007801e00a4006800700ca08741348035000a0f443bb400f801e088c006400f80520034032821d0e460034003803504d2001410e86db0ebe1d942b483d30b0e016438b4007801a003c01a8007043a1da2006c02900ba1bcc1348173002600343898225006a001c3828555002e1c2400c80670e1e073c1ed83cb07be0a4437684c9084604a413986290c5617fc32180930dfe034423884e509d601dc3864019802e1c242aa8035000e1c14385801d0cf61c3c0e787610dee07b41ed83cb07be0a44376830702520d241b582730e0e015c1f686f10032091c4ee401d8e16005c3848555006a001c38287010df61b4c386841708c60f2c1ef86ed0252014c1b486890d221a9c477843105f2007438785a910ca1bfc15a8055003e1c1a00ec129039e13ac471885d01a2057404e80a104ed005e01a800707a21c12006c01302e61bcc01a80070e0a1c0437d86d304d2160411280710e12040c3768017001a1bfc355847d0b66010c383801d084221bc14a84c3004d007638483ed0882)) (q (ReplayFast.packedGroup 3 0xc3ef800b0f6600043ed80290eb200d41348711000a16b426784590dd2004c30886191036196400483b109020ccc21b851d0a2e0a140d984e50262104c1ec83e70e3e028c31983628013001c00187df00161ecc00087db00521d6401a82690e2200142d684cf08b2002424180c5029e0a9c17583310a2e006c4b14009800e1cdc3ba8009000e00a43ac8711006a09a400287b300021f6c00187df0026002c007852d0a4e1e7c30b85cb0c321964308881b0f6600d400887bf0b6e1f5c15a80cd07b202ac38f83e70146169c1b1835f088e0b1c0bc40118a5a186432c861102b21e9c373838d004a0d7414282870516) (q (ReplayFast.packedGroup 1 0x1d72000c0070e2200040148759006a09a400283d1000e0034000800700521cdc3ac87df0e2200d413480050f4e1b9c3c788010d86014c1fb4001800e) (ReplayFast.packedGroup 0 0x3042e00140008788800b1dd410a8710800700043c486f9043a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1320241 : (runProg 6 (evenMask 217) (s1320241,get4 s1320241 0) p1320241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h18 h27 h30 h58 h60 h63 h64 h92 h110 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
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
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1320241 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),Z2440,Z3512⟩,⟨(R u71 Z366 71),(R u101 (R u65 Z1703 65) 101),Z2685,Z3776⟩,⟨Z692,(R u101 Z1934 101),Z2859,(R Z3949 u12 12)⟩,⟨Z1023,Z2219,Z3158,Z4072⟩⟩,⟨⟨(R u65 Z67 65),(R u92 Z1439 92),(R u121 Z2516 121),Z3596⟩,⟨Z457,Z1757,(R u101 Z2742 101),Z3828⟩,⟨Z761,Z2025,(R u57 Z2920 57),Z3981⟩,⟨Z1124,Z2257,(R (R u63 Z3234 63) u64 64),Z4112⟩⟩,⟨⟨Z178,Z1528,Z2594,Z3654⟩,⟨Z525,Z1819,Z2777,Z3878⟩,⟨(R u65 Z847 65),(R u57 Z2070 57),(R u121 Z2941 121),Z4008⟩,⟨Z1182,(R u110 (R u101 Z2311 101) 110),Z3325,Z4145⟩⟩,⟨⟨(R Z295 u69 69),Z1582,Z2650,Z3719⟩,⟨Z609,Z1868,Z2799,Z3920⟩,⟨(R Z943 u27 27),(R Z2141 u58 58),(R u92 Z3097 92),(R Z4037 u27 27)⟩,⟨Z1233,(R u110 Z2375 110),Z3397,Z1233⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u92 Z1372 92),(R (R Z2458 u46 46) u64 64),Z3524⟩,⟨(R u1 Z389 1),Z1726,Z2695,Z3783⟩,⟨(R u7 Z710 7),(R u110 (R u101 Z1940 101) 110),(R Z2883 u64 64),(R Z3953 u12 12)⟩,⟨Z1054,Z2223,(R (R (R Z3183 u30 30) u46 46) u58 58),(R Z4076 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1447,(R u121 Z2529 121),Z3616⟩,⟨Z467,Z1761,Z2755,Z3833⟩,⟨Z774,Z2031,(R u57 Z2924 57),Z3987⟩,⟨(R u7 Z1146 7),Z2263,Z3301,(R Z4127 u60 60)⟩⟩,⟨⟨Z188,Z1536,Z2615,Z3665⟩,⟨Z541,Z1839,Z2784,Z3882⟩,⟨Z891,(R u121 Z2093 121),Z2999,Z4019⟩,⟨Z1195,(R u110 Z2359 110),Z3333,(R Z4150 u60 60)⟩⟩,⟨⟨(R u71 Z330 71),Z1606,Z2657,Z3733⟩,⟨Z631,(R u101 Z1891 101),(R u63 Z2808 63),(R Z3934 u60 60)⟩,⟨Z958,(R u110 Z2148 110),(R u63 (R u57 Z3106 57) 63),(R Z4041 u27 27)⟩,⟨(R u57 Z1245 57),Z2383,Z3427,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u92 Z1423 92),Z2469,Z3563⟩,⟨(R u65 Z418 65),Z1734,Z2700,Z3792⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1974 7) 37),Z2890,(R (R Z3957 u12 12) u60 60)⟩,⟨Z1076,Z2234,(R u110 Z3198 110),(R Z4098 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1487,(R (R Z2565 u18 18) u58 58),Z3620⟩,⟨Z481,Z1787,Z2764,Z3861⟩,⟨Z791,Z2051,(R u57 Z2928 57),Z3993⟩,⟨(R u71 Z1163 71),Z2267,(R Z3313 u127 127),Z4136⟩⟩,⟨⟨Z247,Z1553,Z2641,Z3696⟩,⟨(R u92 Z580 92),Z1845,Z2791,Z3886⟩,⟨Z909,(R u121 Z2106 121),(R u121 Z3027 121),Z4025⟩,⟨Z1202,(R u110 Z2367 110),Z3353,(R Z4155 u60 60)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1631 u28 28) u64 64),Z2666,Z3758⟩,⟨Z652,(R u101 Z1901 101),(R u63 Z2817 63),(R Z3941 u12 12)⟩,⟨Z968,Z2191,(R u63 (R u57 Z3116 57) 63),(R Z4045 u27 27)⟩,⟨(R u121 Z1277 121),(R u63 Z2394 63),Z3454,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u92 Z1428 92),(R u57 Z2493 57),Z3569⟩,⟨Z436,Z1752,(R u37 Z2719 37),Z3824⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z2000 71) 101),Z2908,Z3971⟩,⟨Z1113,Z2253,(R u63 Z3229 63),Z4108⟩⟩,⟨⟨Z141,Z1496,(R Z2589 u122 122),Z3645⟩,⟨(R Z515 u12 12),Z1813,Z2768,Z3874⟩,⟨Z811,Z2058,(R u121 Z2937 121),Z3997⟩,⟨(R u71 Z1171 71),(R u37 Z2291 37),Z3319,Z4141⟩⟩,⟨⟨Z284,(R u63 Z1562 63),Z2645,Z3713⟩,⟨(R u92 Z591 92),Z1851,Z2795,Z3904⟩,⟨Z916,Z2126,(R u121 Z3040 121),(R Z4031 u60 60)⟩,⟨Z1220,(R u110 Z2371 110),Z3385,Z4160⟩⟩,⟨⟨(R u7 Z344 7),(R u37 (R u1 Z1672 1) 37),Z2678,Z3762⟩,⟨Z680,(R u37 Z1911 37),Z2839,(R Z3945 u12 12)⟩,⟨(R (R Z994 u18 18) u28 28),Z2196,(R u121 Z3137 121),Z4059⟩,⟨(R (R (R Z1309 u18 18) u28 28) u30 30),Z2415,Z3501,(R (R (R Z1309 u18 18) u28 28) u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1339 u122 122),Z2442,Z3515⟩,⟨(R u71 Z368 71),(R u101 (R u65 Z1704 65) 101),Z2686,Z3778⟩,⟨Z699,(R u110 (R u101 Z1936 101) 110),Z2860,(R Z3950 u12 12)⟩,⟨(R Z1046 u5 5),Z2220,(R (R (R Z3179 u46 46) u58 58) u64 64),Z4073⟩⟩,⟨⟨(R u65 Z68 65),(R u92 Z1440 92),(R u121 Z2519 121),Z3613⟩,⟨Z459,Z1758,Z2748,Z3829⟩,⟨Z768,Z2028,(R u57 Z2921 57),(R Z3982 u27 27)⟩,⟨Z1126,Z2258,(R (R u63 Z3235 63) u64 64),Z4114⟩⟩,⟨⟨Z180,Z1533,Z2600,Z3656⟩,⟨Z529,Z1829,Z2780,Z3879⟩,⟨(R u65 Z849 65),(R u57 Z2074 57),(R u121 Z2942 121),Z4013⟩,⟨Z1187,(R u101 Z2313 101),Z3327,Z4147⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1590,Z2651,Z3722⟩,⟨(R Z621 u5 5),Z1869,Z2802,Z3921⟩,⟨Z944,(R (R Z2142 u46 46) u58 58),(R u92 Z3098 92),(R Z4038 u27 27)⟩,⟨Z1235,(R u110 Z2376 110),Z3412,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u92 Z1373 92),(R (R Z2459 u46 46) u64 64),Z3528⟩,⟨(R u1 Z392 1),Z1727,Z2696,Z3784⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1962 7) 37),(R Z2884 u64 64),(R Z3954 u12 12)⟩,⟨Z1056,Z2224,(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),Z4085⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1469 u30 30),(R u121 Z2532 121),Z3617⟩,⟨Z470,Z1763,Z2757,Z3835⟩,⟨Z778,Z2033,(R u57 Z2925 57),Z3990⟩,⟨(R u7 Z1148 7),Z2264,Z3302,Z4129⟩⟩,⟨⟨Z189,Z1543,Z2616,Z3668⟩,⟨Z545,Z1842,Z2786,Z3883⟩,⟨Z895,(R u121 Z2096 121),(R u63 (R u57 Z3010 57) 63),Z4021⟩,⟨Z1197,(R u110 Z2361 110),Z3335,Z4151⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1627 u28 28) u30 30),Z2659,Z3735⟩,⟨Z635,(R u101 Z1892 101),(R u63 Z2811 63),Z3936⟩,⟨Z961,(R u110 Z2150 110),(R u57 Z3110 57),(R Z4042 u27 27)⟩,⟨(R u121 Z1268 121),(R u63 Z2385 63),Z3443,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u92 Z1424 92),Z2486,Z3564⟩,⟨(R u65 Z421 65),Z1735,(R u37 Z2703 37),Z3816⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z1988 71) 101),Z2893,(R Z3958 u12 12)⟩,⟨(R (R Z1097 u18 18) u30 30),(R (R Z2248 u12 12) u60 60),(R Z3206 u122 122),Z4100⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1489,(R (R Z2567 u18 18) u58 58),Z3632⟩,⟨Z485,Z1788,Z2765,Z3866⟩,⟨Z795,Z2054,(R (R u57 Z2929 57) u58 58),Z3994⟩,⟨(R u71 Z1165 71),Z2268,(R Z3314 u127 127),(R Z4137 u60 60)⟩⟩,⟨⟨Z261,Z1555,Z2642,Z3708⟩,⟨(R u92 Z582 92),Z1847,Z2792,(R Z3895 u12 12)⟩,⟨Z912,Z2112,(R u121 Z3028 121),Z4028⟩,⟨Z1209,(R u110 Z2368 110),Z3372,Z4156⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2674,Z3759⟩,⟨(R (R Z675 u30 30) u46 46),(R u101 (R Z1904 u69 69) 101),(R u63 Z2824 63),(R Z3942 u12 12)⟩,⟨Z970,Z2193,(R u63 (R u57 Z3117 57) 63),(R Z4046 u27 27)⟩,⟨(R u121 Z1279 121),(R u63 Z2401 63),Z3456,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u92 Z1429 92),(R u57 Z2497 57),Z3570⟩,⟨Z440,Z1753,(R u101 Z2729 101),Z3825⟩,⟨(R u71 Z751 71),Z2011,Z2910,Z3975⟩,⟨Z1115,Z2254,(R u63 Z3231 63),Z4109⟩⟩,⟨⟨Z157,Z1497,(R Z2591 u122 122),Z3651⟩,⟨(R (R Z518 u12 12) u27 27),Z1814,Z2769,Z3875⟩,⟨(R u1 Z827 1),Z2061,(R u121 Z2938 121),Z3999⟩,⟨(R u71 Z1172 71),(R Z2299 u46 46),Z3321,Z4142⟩⟩,⟨⟨Z287,(R u63 Z1563 63),Z2646,Z3715⟩,⟨(R u92 Z592 92),Z1854,Z2796,(R Z3905 u27 27)⟩,⟨Z917,Z2132,(R u121 Z3041 121),(R Z4034 u27 27)⟩,⟨Z1222,(R u110 Z2372 110),Z3386,(R Z4162 u60 60)⟩⟩,⟨⟨Z360,(R u37 (R u1 Z1678 1) 37),Z2679,Z3763⟩,⟨(R u110 Z682 110),(R u37 Z1912 37),(R Z2856 u127 127),(R Z3946 u12 12)⟩,⟨(R (R Z996 u18 18) u28 28),Z2198,(R u121 Z3138 121),Z4061⟩,⟨(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R Z2432 u127 127),Z3505,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u92 Z1369 92),Z2453,Z3519⟩,⟨(R u71 Z370 71),Z1712,Z2687,Z3780⟩,⟨Z705,(R u101 Z1937 101),(R Z2880 u64 64),(R Z3951 u12 12)⟩,⟨(R Z1049 u5 5),Z2221,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4074⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1441 92),(R u121 Z2523 121),Z3614⟩,⟨Z460,Z1759,Z2753,Z3830⟩,⟨Z772,Z2029,(R u57 Z2922 57),Z3983⟩,⟨Z1127,Z2259,(R (R u63 Z3236 63) u64 64),Z4118⟩⟩,⟨⟨Z182,Z1534,Z2601,Z3658⟩,⟨Z535,Z1831,Z2781,Z3880⟩,⟨(R u65 Z853 65),(R u57 Z2076 57),(R u121 Z2944 121),(R Z4014 u60 60)⟩,⟨Z1191,(R u101 Z2317 101),Z3328,Z4148⟩⟩,⟨⟨(R u71 Z320 71),Z1591,Z2653,Z3724⟩,⟨(R Z625 u5 5),Z1870,Z2806,Z3925⟩,⟨Z947,(R (R Z2143 u46 46) u58 58),(R Z3099 u122 122),(R Z4039 u27 27)⟩,⟨(R u57 Z1242 57),(R u110 Z2380 110),Z3424,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u92 Z1375 92),(R Z2460 u64 64),Z3531⟩,⟨(R u1 Z395 1),Z1729,Z2698,Z3787⟩,⟨(R u7 Z714 7),(R u37 (R u7 Z1971 7) 37),(R Z2885 u64 64),(R Z3955 u12 12)⟩,⟨Z1058,Z2225,Z3186,Z4089⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1470 u30 30),Z2541,Z3618⟩,⟨Z477,Z1765,Z2758,Z3837⟩,⟨(R Z780 u12 12),Z2034,(R u57 Z2926 57),Z3991⟩,⟨(R u7 Z1149 7),Z2265,Z3304,Z4132⟩⟩,⟨⟨Z190,Z1546,Z2618,Z3670⟩,⟨(R u92 Z575 92),Z1843,Z2788,Z3884⟩,⟨Z897,(R u121 Z2100 121),(R u63 (R u57 Z3011 57) 63),Z4022⟩,⟨Z1199,(R u110 Z2362 110),Z3337,Z4153⟩⟩,⟨⟨Z334,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2660,Z3754⟩,⟨(R Z647 u69 69),(R u101 Z1898 101),Z2813,(R Z3939 u12 12)⟩,⟨Z964,(R u110 Z2161 110),(R u57 Z3111 57),(R Z4043 u27 27)⟩,⟨(R u121 Z1274 121),(R u63 Z2388 63),Z3446,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u92 Z1426 92),Z2488,Z3566⟩,⟨(R u65 Z424 65),Z1750,(R u37 Z2710 37),Z3820⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z1997 71) 101),Z2894,Z3961⟩,⟨(R (R Z1098 u18 18) u30 30),Z2251,(R u63 Z3226 63),Z4105⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1494,Z2580,Z3641⟩,⟨Z493,Z1791,Z2766,Z3868⟩,⟨Z797,Z2055,(R u121 Z2935 121),Z3995⟩,⟨(R u71 Z1167 71),Z2269,(R Z3315 u127 127),Z4138⟩⟩,⟨⟨Z262,Z1556,Z2643,Z3710⟩,⟨(R u92 Z588 92),Z1848,Z2793,(R Z3896 u12 12)⟩,⟨Z913,Z2117,(R u121 Z3029 121),Z4029⟩,⟨Z1210,(R u110 Z2369 110),Z3382,Z4158⟩⟩,⟨⟨(R u7 Z342 7),(R u92 Z1638 92),Z2675,Z3760⟩,⟨(R (R Z676 u30 30) u46 46),(R u37 Z1906 37),Z2829,(R (R Z3943 u12 12) u27 27)⟩,⟨(R (R Z991 u18 18) u28 28),Z2194,(R u63 (R u57 Z3118 57) 63),(R (R Z4047 u27 27) u60 60)⟩,⟨(R u121 Z1280 121),Z2404,Z3458,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u92 Z1430 92),(R u57 Z2499 57),Z3589⟩,⟨Z446,Z1754,(R u101 Z2736 101),Z3826⟩,⟨Z754,Z2022,Z2911,Z3976⟩,⟨Z1121,Z2255,(R (R u63 Z3232 63) u64 64),Z4110⟩⟩,⟨⟨Z160,Z1498,(R Z2592 u122 122),Z3652⟩,⟨Z522,Z1817,Z2770,Z3876⟩,⟨(R u65 Z840 65),Z2064,(R u121 Z2939 121),(R Z4000 u27 27)⟩,⟨(R u71 Z1174 71),(R u110 (R u101 Z2304 101) 110),Z3322,Z4143⟩⟩,⟨⟨Z290,Z1580,Z2647,Z3716⟩,⟨Z594,Z1865,Z2797,(R Z3906 u27 27)⟩,⟨Z921,(R (R Z2138 u46 46) u58 58),(R u92 Z3088 92),(R Z4035 u27 27)⟩,⟨Z1224,(R u110 Z2373 110),Z3388,Z4163⟩⟩,⟨⟨(R u71 Z361 71),(R u101 (R u65 Z1692 65) 101),Z2681,Z3764⟩,⟨(R u110 Z685 110),(R u37 Z1915 37),(R Z2857 u127 127),(R Z3947 u12 12)⟩,⟨(R u92 Z1001 92),Z2217,(R u121 Z3149 121),(R Z4062 u60 60)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2434 u127 127),Z3509,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u92 Z1370 92),(R (R Z2456 u46 46) u64 64),Z3521⟩,⟨Z386,Z1723,Z2690,Z3782⟩,⟨(R u7 Z707 7),(R u110 (R u101 Z1939 101) 110),(R Z2881 u64 64),(R Z3952 u12 12)⟩,⟨Z1051,Z2222,(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),Z4075⟩⟩,⟨⟨Z87,(R u92 Z1446 92),(R u121 Z2525 121),Z3615⟩,⟨(R Z462 u12 12),Z1760,Z2754,Z3832⟩,⟨Z773,Z2030,(R u57 Z2923 57),Z3984⟩,⟨(R u7 Z1139 7),Z2261,(R u63 Z3237 63),(R Z4126 u60 60)⟩⟩,⟨⟨Z185,Z1535,Z2607,Z3663⟩,⟨Z538,Z1833,Z2783,Z3881⟩,⟨Z859,(R u57 Z2080 57),(R (R u121 Z2945 121) u122 122),(R Z4017 u27 27)⟩,⟨Z1193,(R u110 Z2358 110),Z3331,Z4149⟩⟩,⟨⟨(R u71 Z321 71),(R Z1604 u127 127),Z2654,Z3727⟩,⟨Z628,(R u37 (R Z1888 u5 5) 37),Z2807,(R Z3933 u60 60)⟩,⟨Z954,(R u110 Z2144 110),Z3105,(R Z4040 u27 27)⟩,⟨(R u57 Z1244 57),Z2382,Z3425,(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1393,(R (R Z2461 u46 46) u64 64),Z3534⟩,⟨(R u1 Z398 1),Z1732,Z2699,Z3791⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1973 7) 37),Z2887,(R Z3956 u12 12)⟩,⟨Z1067,Z2228,(R u110 Z3187 110),(R Z4097 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1473,(R (R Z2563 u18 18) u58 58),Z3619⟩,⟨Z479,Z1773,Z2762,Z3854⟩,⟨Z785,Z2048,(R u57 Z2927 57),Z3992⟩,⟨(R u71 Z1161 71),Z2266,Z3307,Z4135⟩⟩,⟨⟨Z191,Z1547,Z2619,Z3689⟩,⟨(R u92 Z578 92),Z1844,Z2790,Z3885⟩,⟨Z906,(R u121 Z2102 121),(R u57 Z3013 57),Z4024⟩,⟨Z1200,(R u110 Z2365 110),Z3339,Z4154⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2663,Z3756⟩,⟨(R Z651 u69 69),(R u101 Z1899 101),(R u63 Z2815 63),(R Z3940 u12 12)⟩,⟨Z966,(R Z2167 u122 122),(R u57 Z3112 57),(R Z4044 u27 27)⟩,⟨(R u121 Z1276 121),(R u63 Z2392 63),Z3452,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨Z35,(R u92 Z1427 92),(R u57 Z2490 57),Z3568⟩,⟨(R u65 Z431 65),Z1751,(R u37 Z2716 37),Z3823⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1999 71) 101),Z2906,(R Z3963 u27 27)⟩,⟨(R (R Z1102 u18 18) u30 30),Z2252,(R u63 Z3227 63),Z4107⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1495,(R Z2588 u122 122),Z3644⟩,⟨(R (R Z514 u12 12) u27 27),Z1799,Z2767,Z3873⟩,⟨Z802,Z2056,(R u121 Z2936 121),(R Z3996 u60 60)⟩,⟨(R u71 Z1169 71),Z2270,Z3317,Z4140⟩⟩,⟨⟨(R Z269 u5 5),(R u63 Z1557 63),Z2644,Z3712⟩,⟨(R u92 Z589 92),Z1850,Z2794,Z3898⟩,⟨Z914,Z2121,(R u121 Z3039 121),Z4030⟩,⟨Z1212,(R u110 Z2370 110),Z3384,(R Z4159 u60 60)⟩⟩,⟨⟨(R u7 Z343 7),(R u37 (R u1 Z1666 1) 37),Z2676,Z3761⟩,⟨(R (R Z677 u30 30) u46 46),(R u37 Z1908 37),Z2833,(R Z3944 u12 12)⟩,⟨(R (R Z992 u18 18) u28 28),Z2195,(R u121 Z3136 121),(R Z4048 u27 27)⟩,⟨Z1288,Z2409,Z3469,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u92 Z1436 92),(R u57 Z2503 57),Z3593⟩,⟨Z450,Z1755,(R u101 Z2738 101),Z3827⟩,⟨Z758,Z2023,(R u57 Z2919 57),(R Z3977 u60 60)⟩,⟨Z1123,Z2256,(R (R u63 Z3233 63) u64 64),(R Z4111 u60 60)⟩⟩,⟨⟨(R Z163 u12 12),Z1499,(R Z2593 u122 122),Z3653⟩,⟨Z523,Z1818,Z2771,Z3877⟩,⟨(R u65 Z843 65),(R u57 Z2067 57),(R u121 Z2940 121),Z4002⟩,⟨(R u71 Z1175 71),(R u110 (R u101 Z2310 101) 110),Z3323,(R Z4144 u60 60)⟩⟩,⟨⟨Z293,Z1581,Z2648,Z3718⟩,⟨Z599,Z1866,Z2798,Z3914⟩,⟨Z924,(R (R Z2140 u46 46) u58 58),(R u92 Z3096 92),(R Z4036 u27 27)⟩,⟨Z1229,(R u110 Z2374 110),Z3390,(R Z4165 u60 60)⟩⟩,⟨⟨(R u71 Z365 71),(R u101 (R u65 Z1698 65) 101),Z2684,Z3775⟩,⟨(R u110 Z687 110),(R u110 (R u101 Z1933 101) 110),(R Z2858 u127 127),(R Z3948 u12 12)⟩,⟨Z1019,Z2218,(R u121 Z3150 121),Z4067⟩,⟨(R (R (R Z1312 u18 18) u28 28) u58 58),Z2435,Z3510,(R (R (R Z1312 u18 18) u28 28) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1320241 ok1320241)
