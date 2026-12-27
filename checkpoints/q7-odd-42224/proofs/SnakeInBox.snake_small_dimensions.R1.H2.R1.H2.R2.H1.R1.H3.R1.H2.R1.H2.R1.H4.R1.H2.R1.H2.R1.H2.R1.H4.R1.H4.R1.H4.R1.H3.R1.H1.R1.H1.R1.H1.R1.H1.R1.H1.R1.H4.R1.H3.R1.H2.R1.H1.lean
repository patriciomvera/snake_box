import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2479355 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139650191573046) (lf 286725) (lf 286725)) (lf 1324114368627269666) (lf 647245) (lf 15906726059)) (node (node (lf 1302673) (lf 16913268832) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 8043744303020015894674) (lf 16577781943)) (node (lf 87421443301523) (lf 279255615845777434) (lf 139103053766813) (lf 3260687)) (node (lf 14966579355) (lf 12953575585) (lf 15504023779) (lf 1695879))) (node (node (node (lf 4630585349) (lf 13893107776) (lf 4630585349) (lf 4630585349)) (lf 11879620745) (lf 6241755205) (lf 139104127393965)) (node (lf 11879456909) (lf 4362477613) (lf 990910679573217428) (lf 16846119099)) (node (lf 17593863946260) (lf 16980123805) (lf 69825498701915) (lf 3211559)) (node (lf 88521357631641) (lf 55531042021381) (lf 125909316706469) (lf 116558433779736))) (node (node (node (lf 1630343) (lf 17047249022) (lf 1630343) (lf 1630343)) (lf 129204227498147) (lf 909391) (lf 1144045712696787118)) (node (lf 10134659219) (lf 3959840803) (lf 119311441764553) (lf 9445881521099734106334)) (node (lf 972865490711117960) (lf 34638576148527) (lf 140202699612319) (lf 3342663)) (node (lf 1335331) (lf 8412634141899923931268) (lf 9076870068535266394310) (lf 14362574934))) (node (node (node (lf 7379382255801213173892) (lf 2064591) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 486415151055323148) (lf 123709085524113) (lf 67076786634802)) (node (lf 117108525670547) (lf 34088551858214) (lf 8255168603) (lf 3227907)) (node (lf 8117288054694580748428) (lf 105015911309487) (lf 123710025113761) (lf 3178861)) (node (lf 3020201989) (lf 360328107062231048) (lf 860233) (lf 125355869110316)))) (node (node (node (node (lf 1204357) (lf 12482895930) (lf 1204357) (lf 1204357)) (lf 12282355879) (lf 1486246157188972620) (lf 1941613)) (node (node (lf 1433759) (lf 139653278580836) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 50583239802948) (lf 8523833435)) (node (lf 118208171548823) (lf 549471593488007194) (lf 139103322218701) (lf 3195157)) (node (lf 8191210140627843104918) (lf 17248559281) (lf 15504007331) (lf 15301927012))) (node (node (node (lf 10000343173) (lf 125357211287616) (lf 10000343173) (lf 10000343173)) (lf 96768164659336) (lf 14027432133) (lf 7449960551)) (node (lf 14026940553) (lf 12953460911) (lf 1761367) (lf 17249050845)) (node (lf 88520954929301) (lf 138551351525532) (lf 69825364451415) (lf 3195179)) (node (lf 123708011454623) (lf 11953940565911115702276) (lf 1044961022799544484) (lf 126454038577176))) (node (node (node (lf 1188963496839159812) (lf 123158724870216) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 837765199746654370) (lf 1958095) (lf 7315726385)) (node (lf 12013723795) (lf 12550824099) (lf 119311441666201) (lf 9445881518900173848766)) (node (lf 102815008792731) (lf 69823216705567) (lf 9371950412022486253726) (lf 3260747)) (node (lf 2886000675) (lf 1468220762757857351) (lf 9076870068535266164902) (lf 2064540))) (node (node (node (lf 95117487743109) (lf 123159530176596) (lf 95117487743109) (lf 95117487743109)) (lf 11611185293) (lf 1728595) (lf 2023603)) (node (lf 117108525670533) (lf 105015642841255) (lf 14967070875) (lf 3293443)) (node (lf 6375612447) (lf 140200551866527) (lf 9445746397716005191888) (lf 3252619)) (node (lf 11611185315) (lf 110514274869385) (lf 15638241481) (lf 102266795671606)))) (node (node (node (node (lf 1335431) (lf 123157785346106) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 1794243) (lf 7315693613)) (node (lf 2214731785) (lf 16040452263) (lf 121510599237843) (lf 17114833147)) (node (lf 118209782210711) (lf 12953542829) (lf 121510330736797) (lf 3277079)) (node (lf 53330676293663) (lf 1728707) (lf 57731139018789) (lf 10470227992))) (node (node (node (lf 13221601413) (lf 13423370312) (lf 13221601413) (lf 13221601413)) (lf 127555161342088) (lf 15906480325) (lf 8523735087)) (node (lf 7674638256168252833928) (lf 864788446912544912) (lf 51682885550102) (lf 69827243532351)) (node (lf 119307817394327) (lf 35738356244527) (lf 105785658223678075989245982) (lf 3350935)) (node (lf 123705863938193) (lf 125908377215173) (lf 61029808365639) (lf 12215091254))) (node (node (node (lf 110510650499205) (lf 139651399532616) (lf 110510650499205) (lf 110510650499205)) (lf 1053944579064422562) (lf 6510223433) (lf 60480119504944)) (node (lf 1677893651) (lf 409636) (lf 123709622395033) (lf 141304358772929)) (node (lf 120407194820755) (lf 96114251522628260181950494) (lf 53332689952801) (lf 3195229)) (node (lf 12013838499) (lf 7896134315035445444742) (lf 7047274597) (lf 105564659515436))) (node (node (node (lf 918828892453732493) (lf 139652204838996) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288719399) (lf 6107619411) (lf 1859795)) (node (lf 30238247673875) (lf 135801968320663) (lf 53332555767885) (lf 3211529)) (node (lf 6375596055) (lf 9371810785588751483038) (lf 9445746397715736690848) (lf 1278087)) (node (lf 15369281669) (lf 114912455598217) (lf 7315742819) (lf 12214460470)))) (node (node (node (node (lf 873787397950718084) (lf 139650460008506) (lf 873787397950718084) (lf 873787397950718084)) (lf 15637733541) (lf 1679437) (lf 130307900350637)) (node (lf 5436088337) (lf 35737416622125) (lf 121510599237829) (lf 17114816747)) (node (lf 1253401) (lf 16980074669) (lf 8265136760400524181660) (lf 3178785)) (node (lf 53330676293649) (lf 55531042054213) (lf 468429893160960036) (lf 105563317338136))) (node (node (node (lf 7231862348606289805445) (lf 15033983072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 32438613270563) (lf 15906480269) (lf 131407411994799)) (node (lf 3422724115) (lf 417827) (lf 9076770979996205891734) (lf 69827176415294)) (node (lf 7969714099905612644488) (lf 35738356211743) (lf 140202833862871) (lf 3342661)) (node (lf 123708011454617) (lf 117111747289221) (lf 468430992672604198) (lf 13423050824))) (node (node (node (lf 10268844169) (lf 15033172047) (lf 10268844169) (lf 10268844169)) (lf 59926403964965) (lf 101553310987325458780586000) (lf 1007667)) (node (lf 5704425477) (lf 294932) (lf 6376104027) (lf 141304157438144)) (node (lf 981886983952621714) (lf 106115691372703) (lf 53332622835744) (lf 3244383)) (node (lf 8338730055520019054755) (lf 40136939708425) (lf 7047274569) (lf 13892943916))) (node (node (node (lf 385055) (lf 16913186902) (lf 385055) (lf 385055)) (lf 4228243499) (lf 14295916691) (lf 17114783975)) (node (lf 47832447049751) (lf 1107986125593821334) (lf 139103322218715) (lf 3244301)) (node (lf 12819112095) (lf 4362584096) (lf 7181475939) (lf 12886007872)) (node (lf 30239724199971) (lf 8560226109437932765320) (lf 4501501009324950700074) (lf 123157516910646))))) (node (node (node (node (node (lf 286739) (lf 105565599039546) (lf 286739) (lf 286739)) (lf 11745419427) (lf 745549) (lf 16846282987)) (node (node (lf 1433745) (lf 139653010145376) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 1744981) (lf 16577650871)) (node (lf 100615582834835) (lf 549473243359494186) (lf 123709890928845) (lf 3293455)) (node (lf 12819095703) (lf 17248559295) (lf 15772459235) (lf 14228185172))) (node (node (node (lf 2483200005) (lf 116561118134336) (lf 2483200005) (lf 2483200005)) (lf 15637815461) (lf 7315497029) (lf 1067481769849749676)) (node (lf 14026940557) (lf 3288702993) (lf 972894631594852500) (lf 17249050875)) (node (lf 13745371906056) (lf 16979959965) (lf 69825498701911) (lf 3227943)) (node (lf 123705863954589) (lf 11953868503918762827780) (lf 130307766132933) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 13422420040) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 1712335) (lf 1144045712428351662)) (node (lf 10403094675) (lf 12550856883) (lf 119311441764505) (lf 9445881521099734106302)) (node (lf 1269787) (lf 34638576148511) (lf 140202699579551) (lf 3162443)) (node (lf 2617548835) (lf 8412670172895966150788) (lf 9076870068535266394278) (lf 15033663584))) (node (node (node (lf 1155085) (lf 17046683727) (lf 1155085) (lf 1155085)) (lf 130304007577771) (lf 1008921229322191048) (lf 2056439)) (node (lf 86321931657349) (lf 34088551858198) (lf 6376087579) (lf 3252619)) (node (lf 2214846491) (lf 105015911309471) (lf 123709890961617) (lf 3244397)) (node (lf 6778363941) (lf 468414498119122952) (lf 128108608659657) (lf 126455380754476)))) (node (node (node (node (lf 1335429) (lf 13893058618) (lf 1335429) (lf 1335429)) (lf 15503581351) (lf 1679555) (lf 7315742821)) (node (node (lf 927837191354318982) (lf 16913317990) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 50583239802900) (lf 8523833403)) (node (lf 118209782161559) (lf 12819325107) (lf 123709890863261) (lf 3227925)) (node (lf 1318945) (lf 1153027620231053472) (lf 15772442787) (lf 15436144742))) (node (node (node (lf 11074084997) (lf 126456722931776) (lf 11074084997) (lf 11074084997)) (lf 127555161342116) (lf 14832771277) (lf 8523735147)) (node (lf 11879587985) (lf 12953460909) (lf 51682885648454) (lf 16980484317)) (node (lf 84122774184073) (lf 138550948757660) (lf 69825364418591) (lf 3309867)) (node (lf 88521223381137) (lf 117111747322053) (lf 1062975421309026468) (lf 16912678936))) (node (node (node (lf 1188989885118226436) (lf 125357748158536) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 1053937981860438178) (lf 1712209) (lf 60480388137040)) (node (lf 12013756563) (lf 12550824083) (lf 123709622493385) (lf 9408965512754617893054)) (node (lf 102814874558611) (lf 69823216672815) (lf 1843297) (lf 3342667)) (node (lf 6644097059) (lf 1468229558850879559) (lf 9076870067985174806694) (lf 17046929534))) (node (node (node (lf 95118293049477) (lf 125358553464916) (lf 95118293049477) (lf 95118293049477)) (lf 8707655931444491223180) (lf 5839167571) (lf 2056419)) (node (lf 702645114753925252) (lf 105015642841239) (lf 9224371956933029675162) (lf 3326211)) (node (lf 4228112411) (lf 140200551833775) (lf 8302034753247350751392) (lf 3187075)) (node (lf 15369281699) (lf 128107132035271) (lf 128108541542600) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 125356808634426) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 1925315) (lf 7315497005)) (node (lf 3288473609) (lf 16040583343) (lf 119311307530437) (lf 16980599019)) (node (lf 6715326495144419672198) (lf 12953542813) (lf 139103053717661) (lf 3326231)) (node (lf 35736342700049) (lf 1859779) (lf 59930162274341) (lf 94568200896536))) (node (node (node (lf 11074183301) (lf 1597519) (lf 11074183301) (lf 11074183301)) (lf 127555161325704) (lf 13758931085) (lf 69826438291503)) (node (lf 1204243) (lf 1466419) (lf 9076798002144061571270) (lf 69826438225983)) (node (lf 119307280507017) (lf 35738356244511) (lf 123710025195735) (lf 3178821)) (node (lf 123708011454621) (lf 117111478853765) (lf 61029808136231) (lf 12483526714))) (node (node (node (lf 10268778629) (lf 14227767375) (lf 10268778629) (lf 10268778629)) (lf 1417261) (lf 53331750363153) (lf 59380607877168)) (node (lf 5704425491) (lf 409620) (lf 1008925627905638600) (lf 141304224555201)) (node (lf 837756402579759250) (lf 106115691405495) (lf 53332555735073) (lf 3244381)) (node (lf 11476983971) (lf 8486430125394151096454) (lf 57731273498697) (lf 13087637548))) (node (node (node (lf 918828892453707908) (lf 123159664394326) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228259887) (lf 5839151123) (lf 1859763)) (node (lf 30238650343447) (lf 855784546461073558) (lf 1567305453124927564) (lf 3227913)) (node (lf 6375858207) (lf 1581121) (lf 9445746396616225063072) (lf 11543830572)) (node (lf 125905692565637) (lf 128107668906181) (lf 7449960547) (lf 13893025846)))) (node (node (node (node (lf 1089541) (lf 13087801408) (lf 1089541) (lf 1089541)) (lf 11879637129) (lf 5436448837) (lf 139104127639725)) (node (lf 5436219409) (lf 3288719405) (lf 119311307415701) (lf 17114816731)) (node (lf 18143619768341) (lf 16980074653) (lf 9298167940976811278492) (lf 3244321)) (node (lf 10625612834976808763408) (lf 46734143692805) (lf 486445941139210276) (lf 13087473688))) (node (node (node (lf 1122439) (lf 15302418532) (lf 1122439) (lf 1122439)) (lf 58827831877675) (lf 663631) (lf 140203773452463)) (node (lf 5570207763) (lf 417811) (lf 9076798002144061472918) (lf 69826371108926)) (node (lf 972865490711134356) (lf 69823350956087) (lf 123710025162911) (lf 3211591)) (node (lf 123708011454609) (lf 125907840311429) (lf 495453140528185382) (lf 1278031))) (node (node (node (lf 110511187435657) (lf 15301640271) (lf 110511187435657) (lf 110511187435657)) (lf 59926672416805) (lf 123709085556937) (lf 811091)) (node (lf 10182981044251920580612) (lf 1499191) (lf 6241869907) (lf 3162371)) (node (lf 10805813397) (lf 140200686117047) (lf 53332488618016) (lf 3277151)) (node (lf 1351717) (lf 57729796874309) (lf 860261) (lf 116559775957036))) (node (node (node (lf 647215) (lf 139652339056726) (lf 647215) (lf 647215)) (lf 7449468971) (lf 14698602707) (lf 17114783959)) (node (lf 10256632915856673923090) (lf 1107989974220062870) (lf 123709890977949) (lf 3162383)) (node (lf 14966595743) (lf 35738289045536) (lf 6778806307) (lf 1597575)) (node (lf 56628540137507) (lf 8560262138234951729288) (lf 16040960235) (lf 125356540198966))))) (node (node (node (node (node (lf 141839281831940) (lf 13087752250) (lf 141839281831940) (lf 141839281831940)) (lf 12282290339) (lf 876623) (lf 16040943787)) (node (node (lf 1302663) (lf 126459138850916) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 46734814781461) (lf 2056315)) (node (lf 118207768879251) (lf 549473243359494170) (lf 139103322218709) (lf 3326223)) (node (lf 14966579351) (lf 141300197744817) (lf 15369789603) (lf 14362402902))) (node (node (node (lf 4630683653) (lf 117660629778496) (lf 4630683653) (lf 4630683653)) (lf 15637717129) (lf 7315628109) (lf 1135037413930401964)) (node (lf 10805715081) (lf 4362477585) (lf 990909030104334484) (lf 16980599021)) (node (lf 17593863946248) (lf 105565599924380) (lf 53332690001951) (lf 3309863)) (node (lf 106113677910169) (lf 11953940561512800755716) (lf 1062977070778040516) (lf 123155503644696))) (node (node (node (lf 40133852209157) (lf 116561655005256) (lf 40133852209157) (lf 40133852209157)) (lf 129204361715875) (lf 1695943) (lf 7449976913)) (node (lf 14161191059) (lf 12282388643) (lf 123709622509769) (lf 9445881521099733975230)) (node (lf 1270064574955216914) (lf 69823216705591) (lf 8265145767599913156766) (lf 3195211)) (node (lf 2885984291) (lf 1630279) (lf 8781695141208057757862) (lf 15302099044))) (node (node (node (lf 1207006482650996740) (lf 17047347326) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 11611234469) (lf 941365585509941392) (lf 2023651)) (node (lf 117108525703317) (lf 30239925518358) (lf 14967087323) (lf 3260675)) (node (lf 2214846487) (lf 140200551866551) (lf 141302345474257) (lf 3285391)) (node (lf 6778298373) (lf 468418346611163144) (lf 15638257893) (lf 16912842796)))) (node (node (node (node (lf 1597573) (lf 116560715481146) (lf 1597573) (lf 1597573)) (lf 15503646887) (lf 1794253) (lf 7315742765)) (node (node (lf 1187857) (lf 139653412798566) (lf 1187857) (lf 1187857)) (lf 16040452267) (lf 46734747664404) (lf 8255266875)) (node (lf 100615985488019) (lf 12819325099) (lf 139103322218653) (lf 3211543)) (node (lf 35736342749209) (lf 1614019) (lf 1876069) (lf 2064519))) (node (node (node (lf 13221568645) (lf 16913006656) (lf 13221568645) (lf 13221568645)) (lf 1044931881714614408) (lf 15906513101) (lf 8523735143)) (node (lf 14027071633) (lf 11879686289) (lf 51682885648406) (lf 1153060609606910172)) (node (lf 119307280507029) (lf 1564735) (lf 105784551419033653416149022) (lf 3244351)) (node (lf 106113677893785) (lf 125907840344261) (lf 1062977070777794724) (lf 139648178307096))) (node (node (node (lf 84122371432581) (lf 126457259802696) (lf 84122371432581) (lf 84122371432581)) (lf 1053944579064430763) (lf 5436448841) (lf 60480388137008)) (node (lf 7748434236364146507923) (lf 837769598262853778) (lf 123709622493337) (lf 141304359002337)) (node (lf 120407060603027) (lf 69823216672799) (lf 53332690051153) (lf 3244369)) (node (lf 11208532131) (lf 1468229559387799623) (lf 1908841) (lf 100067101294636))) (node (node (node (lf 918820095555379332) (lf 126458065109076) (lf 918820095555379332) (lf 918820095555379332)) (lf 1433647) (lf 6107603027) (lf 2056403)) (node (lf 954848892909928580) (lf 100617327796375) (lf 1810525) (lf 3350935)) (node (lf 6375596059) (lf 140200551833759) (lf 9445746397716005191840) (lf 3219847)) (node (lf 11611185285) (lf 119311039013061) (lf 1925227) (lf 13087719478)))) (node (node (node (node (lf 1597587) (lf 126456320278586) (lf 1597587) (lf 1597587)) (lf 11879637157) (lf 1925339) (lf 13429720636300764741676)) (node (lf 5435957257) (lf 8781505959783715651750) (lf 121510330785941) (lf 16980599003)) (node (lf 7895918115861830975622) (lf 16980123835) (lf 139103053652125) (lf 3195163)) (node (lf 53328528744465) (lf 1613893) (lf 486445941139456068) (lf 100065759117336))) (node (node (node (lf 13221666949) (lf 14228676692) (lf 13221666949) (lf 13221666949)) (lf 1400875) (lf 15906611405) (lf 110621361574202983892762670)) (node (lf 1543675923) (lf 450611) (lf 8191327264458147414166) (lf 69827176546398)) (node (lf 88520954912905) (lf 69823350956091) (lf 140202833862875) (lf 3195205)) (node (lf 106113677861009) (lf 125907571875973) (lf 495453140528414790) (lf 12886179904))) (node (node (node (lf 110511187370117) (lf 14228774996) (lf 110511187370117) (lf 110511187370117)) (lf 26941055131685) (lf 5436416017) (lf 1007715)) (node (lf 1677893637) (lf 3355738132) (lf 1008925627905540248) (lf 141304291885280)) (node (lf 981871590655615122) (lf 140200686117051) (lf 53332622934096) (lf 3277149)) (node (lf 15235080355) (lf 8486466157489704943750) (lf 860263) (lf 109962706092076))) (node (node (node (lf 253969) (lf 125358687682646) (lf 253969) (lf 253969)) (lf 7449485359) (lf 14430150867) (lf 1728691)) (node (lf 47832447000599) (lf 1107989974220161190) (lf 1567303803656110156) (lf 3293449)) (node (lf 10805829787) (lf 35738356162593) (lf 1859683) (lf 12214919222)) (node (lf 1026915284114751620) (lf 128107668971721) (lf 7449960491) (lf 116560447045686)))) (node (node (node (node (lf 1409359877) (lf 109964048269376) (lf 1409359877) (lf 1409359877)) (lf 15637815463) (lf 6241787981) (lf 139104127590605)) (node (lf 2951695242168969035784) (lf 4362477615) (lf 121510330671253) (lf 17114816699)) (node (lf 13745439023113) (lf 12953428125) (lf 1826911) (lf 3178789)) (node (lf 10625756950164884619280) (lf 55530236715013) (lf 130307766132963) (lf 109961363914776))) (node (node (node (lf 1237127) (lf 15436636262) (lf 1237127) (lf 1237127)) (lf 10994736874783114616866) (lf 647239) (lf 1144045712696983758)) (node (lf 1812127763) (lf 3959873587) (lf 9076798001593970114710) (lf 141304358756543)) (node (lf 972861642219094152) (lf 69823350956079) (lf 140202833862815) (lf 3227975)) (node (lf 7084274890716363292816) (lf 125908377182341) (lf 131407277777095) (lf 1695900))) (node (node (node (lf 13490069641) (lf 15435874383) (lf 13490069641) (lf 13490069641)) (lf 216197523944275980) (lf 114912724066449) (lf 811059)) (node (lf 86321931657363) (lf 34638307680295) (lf 8255152219) (lf 3187075)) (node (lf 14832378013) (lf 140200686117039) (lf 123710025179345) (lf 3318163)) (node (lf 3020202019) (lf 44535120437257) (lf 7047258185) (lf 117659287601196))) (node (node (node (lf 1216014783430770704) (lf 125359358771296) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 4228243495) (lf 14430134419) (lf 17114783927)) (node (lf 10256777031044749778962) (lf 9076653868811560468630) (lf 139103053766869) (lf 3211535)) (node (lf 10671579287) (lf 4362469408) (lf 7181492323) (lf 13422878792)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 15906726115) (lf 126456051843126))))) (node (node (node (node (node (lf 1106053) (lf 109963645616186) (lf 1106053) (lf 1106053)) (lf 15503515811) (lf 876635) (lf 9224444023324234498218)) (node (node (lf 1433735) (lf 16913301604) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 51132995510293) (lf 8523833451)) (node (lf 100615985504407) (lf 549473243359428634) (lf 123709890928797) (lf 3178773)) (node (lf 14966841503) (lf 12953460897) (lf 15772475619) (lf 15033491552))) (node (node (node (lf 4630814725) (lf 123158187999296) (lf 4630814725) (lf 4630814725)) (lf 15637815433) (lf 7315496973) (lf 1957999)) (node (lf 11879456905) (lf 11879702701) (lf 990910679573102740) (lf 17249050861)) (node (lf 17593863929864) (lf 138551351525548) (lf 69825498701855) (lf 3326247)) (node (lf 123705863954585) (lf 11953940565910847266820) (lf 1062977070778040484) (lf 125354526933016))) (node (node (node (lf 40133852274697) (lf 117661166649416) (lf 40133852274697) (lf 40133852274697)) (lf 129205167022243) (lf 1827023) (lf 7315726417)) (node (lf 10403111059) (lf 12282388627) (lf 123709622509721) (lf 9445881521099197104318)) (node (lf 87421711769747) (lf 69823216705583) (lf 9371954918371161129118) (lf 3244363)) (node (lf 3422855203) (lf 56630687899719) (lf 9076843046387410583718) (lf 15436316774))) (node (node (node (lf 86321394720901) (lf 117661971955796) (lf 86321394720901) (lf 86321394720901)) (lf 130304007577741) (lf 1008921229322190992) (lf 2023635)) (node (lf 117108257235077) (lf 34088551759894) (lf 14832853203) (lf 3285391)) (node (lf 4228128799) (lf 140200551866543) (lf 141302345441489) (lf 3342703)) (node (lf 10773348923200854310916) (lf 468418346611146760) (lf 15638257865) (lf 139649520484396)))) (node (node (node (node (lf 1204359) (lf 117660227125306) (lf 1204359) (lf 1204359)) (lf 127005875298467) (lf 1925325) (lf 7315693645)) (node (node (lf 2214731789) (lf 17047715966) (lf 2214731789) (lf 2214731789)) (lf 12819226791) (lf 50583239688212) (lf 8255135803)) (node (lf 118209782145171) (lf 9224227823600260169882) (lf 139103053717709) (lf 3227927)) (node (lf 53328528793625) (lf 1630403) (lf 59930162520101) (lf 17046757502))) (node (node (node (lf 11074117765) (lf 139650862661696) (lf 11074117765) (lf 11074117765)) (lf 127554490237064) (lf 14832738501) (lf 7449927727)) (node (lf 14027202705) (lf 12953460881) (lf 47834259308566) (lf 2089087)) (node (lf 88520954929289) (lf 35738356244535) (lf 105785658228184424664121374) (lf 3277119)) (node (lf 123705863938201) (lf 112713432342661) (lf 1892455) (lf 11544002604))) (node (node (node (lf 9731907717) (lf 16913072200) (lf 9731907717) (lf 9731907717)) (lf 1053944578930204834) (lf 6510223437) (lf 60480387940400)) (node (lf 1220629) (lf 3422855189) (lf 119311307448473) (lf 141304359002305)) (node (lf 102815008776339) (lf 96114251527134608856825886) (lf 53332690051105) (lf 3178845)) (node (lf 11476967587) (lf 127008023060679) (lf 7047274597) (lf 102266124582956))) (node (node (node (lf 918828891648401540) (lf 16913170516) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719403) (lf 5704933395) (lf 2056371)) (node (lf 1237015) (lf 105015642742935) (lf 53332555817045) (lf 3178761)) (node (lf 4228112407) (lf 7084410014100092207262) (lf 9445746397716005126304) (lf 10201653272)) (node (lf 15369347237) (lf 128107132035269) (lf 7449976939) (lf 109963377180726)))) (node (node (node (node (lf 1597603) (lf 16912957498) (lf 1597603) (lf 1597603)) (lf 11208532105) (lf 1053962173398220994) (lf 139104127639781)) (node (lf 3288604689) (lf 1450033) (lf 117112149942421) (lf 16980598971)) (node (lf 7896026205551422750854) (lf 12550774941) (lf 9298167940976811344076) (lf 3244315)) (node (lf 53330676293657) (lf 46734412161093) (lf 486445941139456036) (lf 102264782405656))) (node (node (node (lf 13221798021) (lf 14362894422) (lf 13221798021) (lf 13221798021)) (lf 32438747504683) (lf 14832738445) (lf 140203773485287)) (node (lf 1812111379) (lf 483379) (lf 9076798002144061571222) (lf 69827176546366)) (node (lf 720660063086346376) (lf 35738356211759) (lf 123710025195679) (lf 3227973)) (node (lf 123705863905425) (lf 125908377247941) (lf 495453140528414758) (lf 1597596))) (node (node (node (lf 13490004101) (lf 14362001487) (lf 13490004101) (lf 13490004101)) (lf 24741897609229) (lf 6510223377) (lf 1007699)) (node (lf 5704458261) (lf 3355738132) (lf 1794139) (lf 141304291655872)) (node (lf 981886983952629915) (lf 106115691372719) (lf 53332622934048) (lf 3211615)) (node (lf 12013887651) (lf 1646665) (lf 7047274569) (lf 11543371820))) (node (node (node (lf 385041) (lf 126458199326806) (lf 385041) (lf 385041)) (lf 3154468903) (lf 14698586323) (lf 1126035161941164210)) (node (lf 47832446984211) (lf 1107989974220161174) (lf 123709890978005) (lf 3326217)) (node (lf 10805829783) (lf 4362584112) (lf 6913040483) (lf 12483354682)) (node (lf 1368103) (lf 7969930299079227113608) (lf 7181459499) (lf 117659958689846)))) (node (node (node (node (lf 2483101701) (lf 12885549120) (lf 2483101701) (lf 2483101701)) (lf 15637733513) (lf 7315529805) (lf 139104127590573)) (node (lf 9731940489) (lf 35737416605713) (lf 990910679573217476) (lf 16846250171)) (node (lf 18143619751945) (lf 16980123821) (lf 53332690034775) (lf 3227941)) (node (lf 10625756967207516225552) (lf 55531042086981) (lf 130307497681093) (lf 10201194520))) (node (node (node (lf 1368199) (lf 2064579) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 778319) (lf 1076488969238724782)) (node (lf 3422740499) (lf 3691405331) (lf 123709622509781) (lf 140204310257855)) (node (lf 972865490711134344) (lf 69823350956063) (lf 140202699612375) (lf 3293511)) (node (lf 8265006124671624773776) (lf 7822338331541218279556) (lf 131407143297191) (lf 14228357204))) (node (node (node (lf 13490135177) (lf 2064463) (lf 13490135177) (lf 13490135177)) (lf 486415151055323172) (lf 123709085556881) (lf 679987)) (node (lf 117108257235091) (lf 34638307581975) (lf 6376087635) (lf 3195139)) (node (lf 14832345237) (lf 140200686117023) (lf 141302345490649) (lf 3342687)) (node (lf 6778298403) (lf 468418346611163204) (lf 7047258185) (lf 123156845821996))) (node (node (node (lf 1187975) (lf 126458870415456) (lf 1187975) (lf 1187975)) (lf 7449468967) (lf 14698569875) (lf 16577781975)) (node (lf 10256777044239291965458) (lf 1531963) (lf 121510733455517) (lf 3244303)) (node (lf 12819095707) (lf 12953575601) (lf 6913024035) (lf 1105999)) (node (lf 1324087980348203042) (lf 8560262142083443753096) (lf 16846266603) (lf 16912924726))))))
set_option maxRecDepth 524288 in
private def p2479355 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37409b4a47806603b2522c5d50bc22132273c4e709ca12ca521c05f0281239e01e803b11cd29061ac83570115240e1578902947f19f436386c5089219bc30182f5041a18fa51ec2ef045128ee1b5836d011528e62308570946f042c09f4a3588d60f1c2574a33819e22ba364c05901611b1e36486630d8d28c62c185a6945f11ac2574a2d885e16aa515c4510ca528a6105863b0b85266602b89988eef1ddc0454a2781ae27ca512c1f10b4d288e11f81d8944301741184a1f88e2147c2554a1d8ed61b6c00247378ed21cda50dc05f0461286607784ae8de71da43794a178bae0f1c1ef4437897212ec23d854680db10dc03649f393e60b4a3a5c4a5094e11d426a44098e961022507c2bd141d285615a8a1381ae0b4a508c2b505c9283e19789e4941b199c24f4a0b8a261282504c47509821282503c4fd09d5281628384cb094d280e22983e492130be417b828f1211280606b812693ff017c1fd49fd8bae0e6c4fd85b90b6a07ec31488a693f715f42bf88a693f3195c24540f181e603c445b49d78732275a4fbc45107cd27d630485aa93e7197c24549ef8a3a12f24f2c0f505c524ee1e385b891bb081446e48ad8d2221943498841113e21c4456893b0d2e206433689e513de22224f2c6910d2e279440c49f193821f9a37ec6fd00f927be1db89b5094927b61e385770b6927ae3a484a491eb078c47a49e986421f2a4f3c7cb064220ba4f2c2b705a2078c4e84181830205624f1c32f05c10a0e141824c939b17444e649e188d6122a4efc4330b55277619682f693b711442ad47478e8e10224ecc46b0911275e2bb859493ab042c25c49d3873217742cd49d18fce0c8c3e549cf81ae065c09049cd8aee18442cb49cb873223ea4e4c399091d271e19682f4938b078c45949c38cd617a42d349bf821e0be24dec0d7091926c608582f6913f1a5c3488819056e2104432893b0d2a1a4c337866b0cc626f406780d70f961eb444f8321105e1a9419187e7137e0a84168837703b6078c196832f111220042d5843305ee058408189b093830a841be49bf8542062c1be49bd8d221a5c4ddc8bd103126e60978228936f081417a49b5856e1d2606782d28dcf1024373874893670a240e98250936305f40ac49af876a16a24d6c6550b2d260e2c085e5130526ae4c781f1045e169c2d48431005a0efa464c1a7119126a608582f8934f160433f83cf0bc6171a4d2c5e50455268e24b83be934319dc187847702fa05524cac4fd1329267e06b82d8933b06d4157838a933701f41a8872f8e021d94397499983e208ba4cbc17b0156022a383c00501b61b6c3b58706932b11dc25249938b020ec42f185a8932317843dc498f83e20ef42d4498d8d22160431b86170b861b0c30385a7040e082c1aa81ef0491262e299847b09652626083808a930f062c1bc498586760dda4c1c1eb0b4d26062c185a492ff039c251474380aa0ecc1fd46dd8dba1d0c204497d82160f3c25c497b8c5a148c35d49798aee165a4bbc76d0dbd25d622b865292e70f542f383d08be717bc2f9859492e30604274854692df11ac256496d87c602541ef496b85a6197c24649698aee16da4b3c68b0605259632c86b892c70d141714961876216924afc62d0c95257615982d692b7052c47547458e8a10224acc67d05ed255e1b383690115255636689538a7219ec362495181ca253e289894d88ea12824a5c1af0271252634b869d111d251e15b82d6928b148c35c494386ca0bda4a0c20906c20bca49fc671094124f622d857292771a4c34a841692730d741af808a926f08c40e68232926b0824045493383d608ba498c5810b4924be30f85a6925b16042d4492b886210bc3564929841a08ba493c6910d59249634e830e92470f3c33f84b8924319942d3491f876216a248ec205058a0be248dc205045124661ad867d0d85245e2bb85d10b31245600c8913871a0e3c1fd4911856a0b52483c209120e0d5c487c66905f5243610282c505e5242e142890982f2022a483c35705e5241615482090461240e154808a9203007416c48ff846608c40e681f491fb0ff41fd8429078523b6338858511da128a47dc46b091923e633d84b691ef0f3c2e347158eda1c5247ac6110b3523ce2bb859891e3133c06f813c91df07bc11447298eda1ca241ac835003123b606f801891d711e40664805900a1ddc00c48e98d9a209a473c4d1037204fa472c18102a9238e1a286b891c318bc31488df80fa102437e876d0e89237617a82f90306045246dc671092616a246cc5050941235e23a84b891ab1a5c33b48d38b0217942e140c782fa031c08948d18a4612b2467c17f09d5233623a84b29197037c23c84a0919306dc04548c780fa012c37d876b0ddd1c163a086ed80fa1bb438248c583b60b42461c1e305a123060d481bb011522fe1ca848c917b0adc16948bb832e0de245cc47f0ced22de002807d0dbe1db437e48b5856e0ad440383650fdd1b8e00286e18dc61b82459c2b705a122c615a82d0915f0ad416948ad89fa143c20b48ab86b60d9419248a98102020c1b748a7800a102437087690e8d229628286ac8dd7001437686ea8827104c00c48a38cba0b82450c0f5095d227e2808515082d22760fe862f0b6d226e07c852506722266256865f05c5225e1d8849e912b176c2ea888491270cbc448c2a106ed) (q (ReplayFast.packedGroup 6 0x1ca639486fc966b0d1435b4b3383260df2598c2970c9925661ad8958965f10ec21f8554965b16042f185a696571f5c46f4b29819e22fa593c195008e049a213c1930dd1097e2c285aa80cb097c12e842700c92c960358038964706341bc4b2186860b8a58fc861002e003400a87b690ab147435c483190aa20c258ec19706f92c6e1a6834b0df92c660b78120958b194c56284570df92c5e15b8304962b2be42458b05960e2c12589c6cf0da6220a474c8e9105d2c4621d84410ca1123e20e841b091d2c3e1c883930ced2c3621d843f0ab12c2e43186cf103d2c2622784f10aa92c1e245842109192c16373875509e52c0e57c86fb0e021d3c3ad852d08d623ec245842109e52c060138aff8dbe1c8257ec18d06660de257dc18d02e2048257cc46d09b2122a57bc52301fd067e533819e95eb110421f86b495cb1a2c2938ae4958b194c326844f15892bce34583470c621ada578c6270b852bbe30486ac95db183c3a34aeb866a1ae2574c335159d2b9e31686b48b2f182c2bc859695cb0d2435c4ae3875a178c2d24ae1828614742754831801a20c256fc64d065a189c3614ab790422ada554c00d15512b7629380fe95b70cf419f86e895b31a2c19a894495af17ec31f4ad581820452569c1970f852b463458944959f1a2c5484acd850e18fa565c3990b312b2627784f108112b1e19a8376958b18ac39a4ac38b02194c32886090c4e16942e08ac1872a2afe1e283de957b1ba439e83ca955700345554abb8a42149c46f4aaf801a2aba55cc46f09152ade00b8015001a1df255ac61113a52ace22788de956317d4395c0050e5608f2557c015002e1d42556c6090ca52aae00b801510092aa600b80150ed120c600b88308e0b10f438283cc953b0a843294a5d8b52169c21883be940f19e431b85c093fb19b425049a390b222da4b9c1f714ba0b92492c6370b0e181a11fc2c3047e07a410281d90cca0be417a810706c2022c02c82ad0451244e06f8103106a04dc4a080590115210625a84b70cfe0f4a41fc5830ced20f61618365124920ee16582c9082120e615c82bb0dc510d621a8431094902c602780b0906f15ec3304835859611e4080814f019920ce33a84a48b930ad417145c58b8a19942e44831802a1dc240dc67505921fb61c684a48fa7179448940198f0e00623dbc78d0fd91e6e3b7879a8f071dd43e9477d8ef21eda3b8c78310691db63c2876c8ed71e2c3b547698ee21da23b2c7890ec91d763c7875c8ea31dcc3a847458efa1d123c0c695140d1dee01a89a2888b11144b944178f02105a398c77f0e610e3e020838e87ab11141ea43d1888a0f421e9c44507a50f3621e83cc879710f41e543c9887a0f2220bc77b082d005e00b8416801b003420b4015802a105a00cc83900311fb641f80188f371e6c00c47d38fda00623dbc81b00311db641b80188ed720f400c47698f6e00623b2c83b00311d7642080188ea31f4c00c474590620062398c833003110462088018871f0e3c00c439187220062205c40b00310e361c6801887270e4c00c47278e621c9a389c7310e251bde39886f680fb1d7403e40058eba001237ac75d0de91cfe3ae873e8dcb1d9437247238ed21c8a38fc7690e3d1c3e3b4870e8e171da4385473d8ed21cf239ac76d0e891b7e3b686de8e131db43a847038eda1cd237fc76d0e111bee3b586fa80fb1c0c03e46fb8df601f2374c6ff00f9001637480048dcb1b9400249ab872e27f24c6c00d1355244e33c898c91db0e4c47648fd922623f2514c6791451281e23b8a0693470e344d14743899e1d0a4bcc5d112f125ce1c7897292830b0c4a04963857a258a31ac4410c6914c621f85308a5b10fc296452f887e14ba22cc43b08b1265e1b28a9c88cb111c4cb43bf871a0efa030c03b00c1110e221846488cf110c23344638886118a08ac03d0229045e01e8116822700f4089463f889218fa109c03f0425151e223854689030e4424043c1871a0f0231ec4490c79190622486408c8711243214549888e15222a2c4470a890f561c783d487a30e3c1e843d3871e0f4a4b8c44712e1031e01e80c6954f118404549698c5a25a2552c8150bb2201a551c6d10a7215b2550c35b0da20e2a54fc46b01ea12b24ffc3cf13fd1c06380807c92ef00144bb870c953b19f434e86ca953703d4172492d8bca24b254cc6650b552a5e06b88bc952b16042d346df8dbe0012549c04f04512a4631686b6951f14743654a8d856a0b82545c54b0da9242e055890a9513086c09b4a878b0a0762542c65d0b2d2a0e08782f68e3b22f440146db800a079c36d876b0e392a062cb8a7f8cba0b5253ec0ef03ee0b9253dc24103b129e606c86e1828a0014370871694ef014c09f4a758d06044417b4a73947e1b14104866f05e929c608584b48eef202c3bb4a6f8ce219b43034a6d80b204da535c52b0a52237a242c4850911299e533807c94d301f40cd8a678df61dac38c4a6583b622c2531c6370d85298631386508977111c2218570896b12d433384ba94bf19fc1e784ba94bb03bc09d472f8dba1cca1a7c34f0e5e01f2380c7650e01296e0fb81db0459296640888190a46203a52bc1ed0465295606b879087870e341e144858cb612142cc4a53820a12da528c1ef1259293e077896e926b0bdc17a81071269293608181369497082417a4a498206) (ReplayFast.packedGroup 6 0x14e4263856c94cf299c0ce4a23859216240f48a2295e307dc5784bf58d3e18041874b498ce21692489c00f122508fe008823e92fb1a0c4be48d988ea2362588c58b16912b162918ac4960710fc58148e19622238258ac43f16292e8e5fb8bf4970b10fc5c244578876115a553c43f174529ae21f8a6a897712ec5534abb887e2aea614c1f1186d2fc60078bf08a531a2429449998f76237a484cc1f121126364cc898c92fb13244be4aa98bca2aa246ec01111b927b62e789ec90370b2c40d47d38d9e1f4a47bc2ad11ed275e3348c2e8ba7174c4eb4c138bd2304a607c5e9181d307633e8c1c93ab1a0c4ea4b4985922d22571c58115c52d462668b50937f1a0c4df4b138d0630a2474cb1311d1249634c8924940f161c5034aaf8fb22aba555c80b155520d606f8834888b010422243d580820f521e9c04107a531161bb837d066206643744b5990ca00345ac4c438cca2972620c3b1094530fe1e38c3d88a2175c1ef439d873a07942cc4b5990ca005c00a875c96a3199c5a8417d861e05f45ac4c3b8bae0f1c5b94c398132025c3274b7396e612ba36ac38b062a1b5261bc5e9076a304c60685ac986b08343408b6095270abc5494bc981ae2f2253ac35305860bd247bc1ed152501762f38681041a0f3c02e85c7055e0aa453a405d841a179c02e88f6933317a44cc405d8ce6199410685e700b930ce1c186ac98630ec44c0c5e913012d862f28b60917f15d432d88bf0b5130be33a82ed097929d633980a687a301041e840a7948229d40454061814e01841174c2d858608241b082f497cb175c3168be49857162410385c291bb004c46e485590aa12f2614c47d021e12f2565c5d30aee2b2a49dc5d30aee24ea613c523128a195c255418385f2060c17a4c25830e12f2611c035077d17e6314823b0bf12b560c28ad4984318440f18978982f263c1de8c170b06144427f800c885f128c250842f0781307e01e803f05f10ac611580a705613076104836b05e9306e32a85b8983308ac015823091bb0b1446e4a57855a013c52b49b7858a26da60bc98f01d2305633884a4966f2cdc2574c1380ae0ed41fc4bfb83ba1b8a02ecbfb05ea08c402e8a4098230cf431986b693bb0b0c4ee4c0f80ae07c41194c0d885a119a605c6270c9d302641282a10fb92e0629189690c5a07dc5c04c0790460a843ed4c0590560a843f14c03865a25ea600c2c5058e1df25ffc3cf07f52ff61a28ace97f700ec01f823097f32c6c37e85278a4e1ae25f8c2c714822fc40454bf78892111c3604bf5811624e41c5817b0d892fce2bb85cf0b6d2fc608682f697df06641ba8303038a09bc45b4bed81ca133c25348d9897e23625f5c5350d361b125f4c2c5041e0be25f3c2c5071d029e11580a7045d26fe16389be955316040f881eb071e171a487c7bd15510bce48782f297cb0f1c29185b50caa1ad25f1c33b0d71277e145828f03b110e621c89de859b005c1664be188fe030c27542cd802a003420b82cd161d2f7e0f18b9c97bb0ad44614bdb88a215522bdc5790af52f6633684a485f70abc1548a410116041c17d4bd7820623c246bc10b0d06130c46b4bd58cf22f524c4c681131129fe24f84a1072a033c53f85988747287439983a297ab18ec1ae86c297a7024c4cd4bd1820e04fa0bbc14102ee04f25e7c20d179b1a0417a4bcb873225aa5e4c39909192f1e02f8232978b0b4432e85989787077c3714bc1842e0fe25dfc101026d2ef601083a8812b0254048855897772cdc2554bb983ba2e7a5dbc1c305a12ed61e384b097671d5c2974bb181ea0f1c257865f05c9044e29c84b3096a19b423e811303061b125d7c65f095d2eb607284a69757199c2514ba986ee0df45ab83370332237a5d3c19906f92e960c581369747149428f88de968714745a14ba185b20b4406a8838973f1bf437486df107203441694b9d950a0b425cdc0ad07ed2e660ed82d88a5314a45734b97867a0cfc46f4b95805200cc1174b9388a22e1a5c8c4510bae257a5c7c1f70b752e363178650971702d407d4b8981de28ba5c3c5d7078e0f9235ec10b13aa12d433a86bd05ed25a62e7896893db18b44f64b858a4614944cd4b83952219542da4ac586f61aec4a28191033218c4315868911be2b1422b84250aa910de25a84b9086e19d40c38a7497030bd419686ba96ff11442ac4b7d85420dea5bdc2a506f92dd63438b7495db11ac255460b8c162bb25bcc475093d2dde3168a910d761a1c55d4b758d12237a5b9c65b0b692dc62c3867696df039c251802d02792db627e84a096d71a2435a4ab3876625fa22bc45715652da607a89e50cbe12b25b3c6110f9d2d96149863e96c7078c16c4b4396861b025b0c5810b8d2d7e077851d10812d7633a84a096b7133c2514b59861e0c4c0aa4b5786720a260c8837883a70a240e942d583ca0b520e9c1d304952d5615a833b05c52d4e32283de96a3141c07284a0954f15b42b9853d154d2d3e27b85350ad92d3632c86b69313290417a82f7042226225a5c47108e6229a5a4c24703b12d1e16282c707192d161d885a90ce2128a5a1c6270b692d0629186b4967f043c23e892291c3194c3268457089e238259ec34306821ba259dc06304760982237c46f09192ce60b281710aad058e199837902c60c12079c2bd01e62c8259bc65b0b7115ee3a3857b0dc5))) (q (ReplayFast.packedGroup 6 0xbd4223832d11221f7c51188f700311c16106810b137e34144e4832d00320de40718053174915e62bc8c5f0f9515e61068681138e317c38284d307a22d844448d27103222cc0f187e70646223a11ec661060a0c242bc83310e5208f2693c0e50f1e083434082c312b60bd4223832d11221f9c5118d268e0b042c3828d05032233f262fc9c7041a1a0408c8d210e0a134c1e8848316c2317c694852315b2204c40385df1a56196432a865705a60b441ce84ad03be02d43834d2b8a46083434089450d6a0cb431382f50ce63342694c80f10ea0adc3458335116622f418281df19e3008c6784c5f8d0208344e383d116c20464161880b05ea04cc1968cc106ee0a5c11481db05a20b6432c865d05720aec4a2884718be21d24e3c20d0d02017c2f389290462076c14b82d106ee0acc4e34705841a1a042d784a9021613244df8d0505f2272419682b306ee0de4169818b0332033c09b804300a61c143a24d2791ee1d72692c1631a470ddc04b8a668e7f1cfc3924d21867e0a2205fcb8b01f602fc1694d1f8a462bb255ec43d157934763e08ad90f65346e43c8ad9102d34660728d109a2f151c25e4be9917a20124e4c68117d112161cc848513911c162f08451053a1c124b8c13112e1345606e80e30f6d344e06e80e30ed9344606e80e30ee1256e161810312b525c60d58908821f11f408780cd12e22c4a5b8c69316e133a62c48ce899db14e408584c7096e19b425a80410d9a334c4a9829319da28ea4b6c3e312da0122685c99d19ef342c3624cbf83c61f7a642c673041a263465f420f8992083a52fc39913ed1bde1ef83e7079a1bdc02449a78216130c46b8a7717cd25f601a85a88423003400b8cf6841f042c1e7897d167e178c4d38a5f140e11ec01f8211041e150c1c8808b190a00325cac20d172a2d845f382f892ff0ef44bf47058e0a0f92687c20d05f534362f183cf075a0fea531c69914c5342e2a1808a9a13083417d82309a0f014c02f842e9a0b08341794d0380b204fa680c1b5034a022a67fc69b0a7e1b0267ec32d06f133ee0718b24925f07bc4974cf98986254267bc0150f3533d609d8141021201640454bff866e2ffa679c1ab011533c605b870699df18ec6684bad8a262eb2676c8c9147133ae30f85aa99d3083c2e34ce7983e28ec49a4933840a24ca672c1f100ce00e2671c083037d338641f8ca699bf0cb4313851d0d8d3376071804d809a050266cc05b19b1336e02d808a99b306ac0a04b9580a6083417982f918322e544858136931b17944c64cd780a629dc09e890b006608a266ac0dd0ef9044e262811299a71a4436686c099a3172c22285c2999f17841ef4ccd8c6e161c2e54ccb8c2e16aa60cc673041a171c60c8be699931a6441f4cc78bca16044c78cbf0ced33162878ca899870d9416182fc998317842ed884a997f08345f38b60997b120c432851099770e544ca4cb98b020ec44b089950c2e18746554cb78412022a65ac53f162532ce0ed88b29963143c27e8b5897cf0b1c5f34c47988e15ca657c503099624f2089c3cf022532b62848c9e9957003400a80170ed932a600a800d002e0062653c3bd076e105c652c015002e0e32651c015002e00343b54ca18a1e327e30e8926993b161433b49438586250a47cc6cd0a7211d425f850511b223e4640856d0182056c0754c9b8766129a64cc69d058619da64bc03d007e0bca64ac8690a1a1efa649c8830a1a1f2a648c2c70ee1323e1398b9e991b07dc645c32d05e532261ca83e6990f21bc3ed83230f7d31d62ad84d90a61314e23a8c74888f111c629405d888e0172481c44712050bee22382fa859b111c1664bf1888e2fc2053c447014d305e2238c16886f111c21b4989888e2622006c4470019005622380149227111c489423f888e08fa00bc447002d29062238a409217111c4854a3b888e28ea4abc44712ad24e62238938926b111c49a4909888e2422464c4471191230622388c08117111c0454bff853a0dda02bc057075e2ffa642c051075e11741ff4c8395522692030c5e500c1320624f8035094101862c08aa9131a018263fc0a9015e08c263ac4c1112d2cd60208914883b155c20e85588a2321bc3e4851109fe2c7a432c51309fa143c4874861866a0de2410c0ef10170b0c17c47f38d162cd23ecc32f06ed1ef60cb89c0888f31d44108861088e22443ec83230f79111e430832d18fe219422387f3065e202a63fc861066a202e405831b0f79071e509899f0cbe071c2468027173e2cce1528b3293631a0c16189b098fb0a941bd4c7b83322dea63cc1f701de0bca63bc4510ca131d643083210f7931ce06880d50dd531c61e384aa916f070c45b44498a4625ba223c44708921a4433e86ca98df195c5734c6d88f20e42635c0ef096131a608182f898cf1a0c4d84c658cbe0b425f7c2b715ca22cc45e83350d160c14011837706f202dc5f74c6395b62e9e14f8ba698af0a5c62b4c6183321bb2624c2bd1891317e1ce870698bb130c46641138cf6044a62dc0b505c9316615a833b05c1315e196837698ab26143fd4c53830630b40454c518e360672450c46b1141313e06986de92ef03640698977171531361038a2287d70fac2e183d498970ad44f24c49868a0b82623c429094d30de33586c494a711f45294c2f83060bd40ec828b06e11bde37b874097ef) (q (ReplayFast.packedGroup 6 0x25c43ae805310aa04dc044818b1a7333f465b4a6b94d62b9a671c17919c60dc2691cbe50e8930461048228851f1a2c35b417582ea209c2bc887f051e03bc08588731a72133c434896f0a561f0c413885902323524408868b066a21846088d229a930c6c4404d4786f20ddc04b829914cd350e1da8ce5185134e643988490bb20f1c3168b72851f0a3c69c80cf117a20446a087c3176b038c5da4d41921a08fc69fc32d11221f7a69cc7871a72017c09b818b10c220444a087c3104325c44104d3989a632343e14d1d865a1acc5c782f299e30d8c4864cd58dbe1c840ff4c8d89061e1c08c814910221a2c19a82b711660c1445e8303038a33c2147c683099224741e9828f019e22f440882c30f8634fc5dac0dd00310a3e341891d021e00640298137031621844088cfd136105d62bc81750ef20a3c28e8523104a1a0c08584c9123a0f4c25e8b130cea0e4469f87b4851f05d42bc882b051e03bc0858825191a208c2678bb5103932364b78824851f05d414787b4977712ac32b865b0d7232342dc428f82ea1de42bc882b051e208c26184cf0292209440e88030bb20f1c568832d05e607dc5dd428f82ea15e44158483051e2094269805f12f60cb448682f304121de442a877d01ba3502147c683123a0a3c1968c9705e60bdc10482c70efa1ed442ac05301c63502410c1a101150a3e2bc84c907a61ae434588030f6a1a0c1618c1f128226c41b1808b123a25c469f8cd4829303944b8894112b605241b1808a82eb20842bc817510aa0a3c077810b0e0b1c1444588791a7212c242ac4cf10dd0a3e0ba88210af20f4c14784d302f71c1468d88551a221f1c4a082db023205ec69087c1017e1c3c68e80cf05a6197c2558d39878e213a68ecd39065a24343b48053026e062c586855906fa026c56d485581ca25c44a0895b02920d8c3c6808a82930b0c4b8890d192e0bcc65b82f7034205243318137061e0c5c029841303a50a3e6a1828f0a3a21520bac8210af205d4077810b1a3a133c433886d1a8b148c637cc6f0959347652c831b1a22148c3e04d118f8234bc2584a599a22296421f8bee9a232bac68886b9066a201c5da880e9a23195c34584ad101d05d641081750992133c4338ad918c7203418d87be82eb20840ba8c630a46350c3e04c6382ea10fc28e857907a62084147831b17de2962147c683098612f448e86751a220a3a0bac57902ea2bac238c31b0f8d05d64108c631a86134c68e894102f605d406780e7083a0cb448682f30e8a1db40fb83c70bb22eea20ec96505a505ee0078913106a062c0458b0d011a10741bc833f067a35120bac2c305b6046469c832d067e0cf448682f70cce1da4029813703162c342ab8559083a13b425283b90f82351c0df817b02ea1e041be800d013617b438086ed08121c4423880bf0959351e0468d4596ea2b9a69cc987128200ec029805901160d8c48687451a721db26a1c4c30f7d318e2bc83d31042215426980e50a2625c418d8c63058e23ac0a38cb7065a1ae434588071a72203a631c0e512e2318c09b818b0342218465b8807101e0cb469cc3c7184d318e021803b00a61fb4486891d065a199c35c84a50d160e54403880f154a0f1c1f147ed87221fb24b8c059035604da42ac68309862474688828f058625c4406482198c615e44458c6310aa13243e488790a46293c02f84c91042350c09b81a1035634e465b4d439a2a34e448648218f1a017c4a088211a2a350609b8cf3834233ca410c90d065a18b44104d3f81c60a3a087c2c7021d34f622487c09a67112443b4c6390aa13242bc82db0232318c694c7c11a3a11ac29187bb095a0c646944c6390aa13242bc82db023234cc19a831b102a203c4048a5908d612b46318d3b86461f3a699c855099215e469988770a460c6c5754d3390aa132418d8d329a730cb46994d3791662052699cd3315d2296265bcc97196e0bca699c62d0d75215624184d302161a0c2bc8d331a6e033c69c82c310aa0cd43d94d39890615e469b80cf09a6042c34182f7065a21561e9885509160b4c1bc854f12c92156234865710a934de2bc8d330906134c0858d37058e0b1416187690f66014c19a89869a6f120c269810b0d060bdc17c8205065a15e41e9810f1a661da40298987930e04da699c48309a6042c1e98d331a6b033c06e80e31a6a0b141618be89a6b1a0c60f82f705f208141c8841117d212f41b185469a67120c269810b0d060f4c1478675058e0b1416184bd0a3a30944b88804984b001c0298137031606ac0d0808b041233f41794aeb902a25c63458aea851f042c3418c1f05ee0be44b8810f040a0a3c09b805300b20e44612808a9a6302445334d2f8f8e34b61e387b89a531f1c63187ae9a4b25bc631cd21017e1c443878c631a49349e14f837c9a4b348435d83790c6606643804cdb8076336a562cc27087a2b1262fc29319a1288e43c844910dd208635d87058a4621e22bcc5790e0a1ed2394c8250a4608343408d2b0cae1a2c256882110051c162bc8827105e1c14412872910061a2c69547298af20c6c4164705841a1a0408584c3099226fc68282f91392208c40e877d190a001c0718053105204dc485822903b607b455a87d08af315e43e185791106216408c89c70e0a134c3948811056e1a2c19a886115e63492394c0e50f0e083434082c312b6) (ReplayFast.packedGroup 6 0x10a463f846682bb017c0d081070f0e05740678bb505b208146a58cbe82bb209c02f81411a92062c4308810817f043c062882710d20574295846b05b6046442485d9078e12bc0778d1d0342010c1f28379017e02643878c5083431e1c09e813f019e2ed40d581a1117a2434045836110210576699896f109203bc02f813d019e2ed445e8d4110210316062815d105905ee34188fe82bb0314087815d0d020dc4575887902f603bc5dd417b841a1a0468289c905f2335c16387b682bb03143e480c5086e043c394866708ca039425084a309fe057401d805300be10bc653817b01de040c1788a59071a07ac588415d8cce0394250815d028111960628437021e119401d805900be346c38280ef1282022c0d083630276243468a4465818a10dc405810f08c91ca60628437021e0dc439488f101de041c4fd805900be022c6168a5893f723c408380e5028206ac0458c2d1a3523c6072813d027625c402989090cea2d1c251472990f2148c4458d33109e017c394880b81de288a394c91d1a2a04f221bc10f0d0623fc3e441d591e2039c1c740c5821e07543bc80c515d61ca2062c10f1056031441284370f691686073877c886f148c699881d086e199c5058823149e148c699881d00be04fc0d581a1180632da21bc05f086e03bc4b784ad104611a450544379ab2247409e80e30ef90316415810f0d0627ec21b88ff07a61a0c085810f00be04fc55281f7086e0f140628ac5105107562d0880b03a92eee29184ad0cae34aa5b7c20d0d02179455489289017043c340837115d6202c3e04ad98b12317a405c523021e1a041b88aeb041a34ac32c865705a612b406780ef154a04ea2d0c10f03aa1a041b88aeb041a1a042d085231a562b6432b84ad01de341448e82f91016335c163880495d70834340810b086e26fc682891d19ae0e3a47fc9fb01ba325a0eacd1111fe0754333810f17ca338c3e385230ba22eec1e387b915d6017c4788b6f027a1da4067890d065a1072671c8ff19c60752692c05f1a49344647f81d50d060f540878be51a22017c3e28d25876217a41fd4d118f8e338c29187b91a5e17645dd4ce38d061f025f2c8ff03aa1a0c16d81191a521efa47fc1d50cce043c50588ff05b604645f2831b06463492613c0cf13c12f9634185a0970330843ee4aeb81de31ba512ca25077e1692505c0e5141523fe42e8bef06362052232c13d02b604fa0eac1d511fe11943e387c11aa20b0c5c0446591fe042c087846500be04fc55281f703aa10dc1e287c7158b15dc2e885b8954b202c67182f291ff119402f81d50b1a0dc40878d59192e2a940728513175a0c8c66c8177028212844fe893f07660eac045867508ee2c3c1048c2d126a005c617890b05160a4c0ed88ff0c0e17343048bad072a166a552c05f1ab216842918ad9063620344b780ef123a04f4071880493bb30843ed45a186362b12232c10f07a610dc613810f07a610dc18d8ac50a462b645758807154a2f920eac371021e277468881d507aa1f14056c05f0bd224cc1fe83fb076a24545a38103027e02b448441d5821e27ec3e280c580be042c09f837108ca338c48580c5181e23c40ea446580be042c09f82f705e619d41f98209096e119460740c58bd2017c085813f05861a5c4d88909121602b4607823307fe03b42d080c50ced344608783d3086e309e3e08d510586148c68880ef05ee0cb46978c2693bb0dc408789dd166a216c5f7831b1025325e08589fb086e2474071838e966b017c6ac85e91266245459a80e307aa350a1b8c03d007e02140438c9710160dc26acc10301ba04f2692c52315b220243e78d2510192cd64fd843701c6037459a49dd821e0f4c21b89dd10ea22144258d578a4634ce2ec8be5878e2eea4eec323021e0f4c21b86d713ba03942898bad094227f423b86ad0c2e329a4eeca4513b92b1642b8bef101d27766ab852317ca21b46028d3315d603bc4ee8ac497cb0c6c5f28ad9100d355e4238877181231ae3168c76977731ac5dd4d558f8e2f943dc4437821610da6a9c16f095932e62f18cb89aa31ecc3dd8bee93f71a0c08584370e5e04f44fd83d283ab1a5c1618683021611d44058c1f161e075446a49fb80aa2f9a397c683021604f409d80a5121115e615c83a388460e8a20dc09b0ab10fce33a8be713a905d61ca8c3c821f05d441788830af2043c43d888d07e621c426788510836052407287ca8837223443884cf10a20f1c50f85d901de04cc25884af16e6149432f865b0b7207dc462888d10a20f1c2ec8863045208bc14b85eb08a2238461e86290b1a2e1c211872f177905261e38a1f0bb21f2c1e388710f1e218c08c8d350292010c40c83e307ca22cc45e841b004e27ec6a6c473016a12ba4fdc9fb0e0e2c960e185b887e705d44178579021e0f54446848309a61f2c1f980cf117a206418d888e87e7017c417878f1a6a040c0838b2505e20fcc3ae8d4b0fce353c4998d4c9a9f17a46a6cc211111352e0f48229054e0ab404543f39a8622241f9822f03da34e661087e6964b20bc02f8d35020e040c592875d136e0cb469c88910fcd34e610281e9047e08a41538370964b041c02f878f1a8622241f98c210fce295c0f6808b041208ba1f9c3f318421f9c0f68b249a6b25c409b818b034234e2087c4c907a6042c3e58d350d06042c48e878f021e)))) (q (q (ReplayFast.packedGroup 6 0x1ac42db8c7918dd2c062ea862d08d60cfc19e833b14aa152c58080d901a62e0c1528adb10721b8c2bf8660952b179454a4ba7902a204c3408c85179d2c0623582d305b2197415c82bb0b6e07fc580848c9607064c63e49f98d0e1a244fc46318d6e1ae43188b0293f3195c4fc4b8386fa10bc3284b6d8d0626a2557c61d155d2d7e0b48a66884f06342134b3583920802582c0271071051e0b28ad0821b04340a380cc95ef01640a04af18132067251cc4d114712bae2358c7095cf34cc2ec83c70d6616ea56ecc4915e21ada52ac6af06e6120c01049f9960a27e238ec3e107ce17641e6402180421c7441649cf84fa16da38ec0210136208c3cc86f181ae1a7e52c871c890b07dc4b443a1915e1fd2025c4f1089e156a010c04b10de012c04d88810f56035c01084f113e50dee340820d11a502fe15d837a8097026c02587a510b221a406b8a9710220b4c16c865f137a009c41c831b15a60de41be812701262b6a025c3a1090a026c2788021017e1e42010c197140222ec50989cf0676012c01040bf81361e7c05f43a181360e843df8a5513e50e865978bef07420c6c40643a1813627cc06b8b2f017f2fbc18d87968043197c15c82bb137a008436f8a1d0e1a1ccc1d283dd07b2156468f8adc8097197c15c82bb179226f41d086df0de21c34025807515ee025204dc09b017e223a27fc66d0d421a7c27f4ad980a60ef40d04ad18046172405a8ad092a3039c47640bf813602fc3e5489b86321f9a05fc09b15ce21c405f8801105e2b6444182b510c62bac4a8889a95d70ad443184c311370b4c43d85c9113622c407b802315a12b9e04d882f110602fc40082b510c61f2c1698b57116203640698ad115b30cbc1fe49c783ba271a568c37706f22a3404b8271116d2b1e3168b82954b081c1c74a2386361f0a4fdc2a1158d122e2c18cca8137026c41380bf0ff20cec42c81190b9231641bb837904e2025c0b28a668137122c04d882c901711dc5b6409b891602fc3f5880b104a0ad404d848302320b4c1688aa500462a342e481c301ee1c1a405c09b0986122c4a887b48917026c05f880b0906046424587fe91e335543e0480b8232026c241880b09170ad41698c5916aa22c405a848a901702fc4fd47878fd20c6c3d8409b813621bc04d80bf105a1ffc3e4880b062e1e1a405c33b10be23c43f2478790be2fbc40b45dd8bba18442288a9c896b062c5bf409b8136208c242c85317de318a04dc09b103e288c08c82b505a60b443da80d901a60c8c18d87d1100607741a2896315a22b620fcc5df0909026e5118119013613c419d8379032206642a78be318b22ae435d827f16e9026e0fc82b505a6036404d437b81a60b4a0fcc33b1572148c405889b03321e1a04dc33b157231645aa84b5167203f456c871103f21c040cc837b0136156a16ac0d905a911be069846e95b31bac37286df0e2203f403c807516722fe43438ac8958b0c8c3da4ab9888210fc35d4aa5868a297e4018a5986361ed2527c31b0f9d23fe0f888fe944702fc3f589fb8fe21ec45f789f186361fa24e3c6df174e1bf247fc1eb0f0523c6690837706f20a6414f86e90dfa23c4278854f16ea1ae2478c9f301b2313c41c88d583ba0b422d0c0df0b4122e65af86b89043162416488d49017148c19d8be30cb21a1c34482e111361aec2ac827f08ad1e3e1da85ac82bb18b40ae47878d761ae43188b0916e912d60698ab88213042425a4729859622e20f9c05503e51c1627e8cc48a9b0644630452b8cda1a5427fcca7094900c601883c0885f0264533441b812e106a1b0c62703ee17120bdc7e107321f520a4c33b066a1fa2087c42f006e128a05fc0bf0f9602fc417810f06c21e3c0a48681041a2bac4e3885107a22d8444485df111e0c8c5d687e7072a23d20a4c0e51106120c3c7888d02f621ec0a4885100be33646ac814102ee022c0c5820906fa0a5c15082290fce07a40f6875c829304642ec83c7029203bc257865f0cb611cc16982d10b72122e01181c30e0d119615c82bb0e0d0d8605f836110e110de236853086e316cc3284361817e220c3c7810f06e21a041068aeb06c2010c02f885107a22d8444485df14bd0d8605f810f0f1e0dc4575887b105e1f2c6ac8b6f11120d8406789cb138e21421b0c10f017e20bc3c7814102ee062c0d5808b06c227c21b8c0bf11061f2c3c78863021e0b6c08c888d02f621ec23583710086017c42885d9078e12ac51783e50a4a03bc2a684530916033c5c5813b0e222084136870086e302fc087882f0f9605ec43d846b111a223c1b880cf117a0ff618d881886e31e3c69a814102ee03bc0c581ab095e022c1e3820910a20d843f38d4f04620a5c1be436184120c5c1538819196608a20f9c3b5034307cc67d415d8b6e195457340c5840a26dc2c28c2f061a076205fc10f018a02fc3c38aeb06c2209c3e1820d0d021e1c0d0815d020e2ed44db8d4b1a7d0d8610686810f0e014c02c83610206041c00c808b15b226da1b0c68113920be4163801882bb1e1c0bb8141031606ac430808b185a204205fc0c5110203143e180c5021e05ec439887f104e1e1c42c8119017e0c8c0728c8d14161f7c077867508d2199c25684af0a560f1c6a38849065a336449a40bf821e05ec1ea80c510e621fc3c380bf00be06840ae887d166a17a417883fd07f6) (q (ReplayFast.packedGroup 6 0xa2e4928a63039e0926186828b049109ee1a3830304f61ada6a3c0cf1731350e3338505093d2af625684ab01f22af26a0c205188d33be1058cee922f245c4094d3f82e2172269dc1b71a02026a69ac3c70bb216e2591c3391645349e0c98d268a5f14bc2564d2f85320dda695c07710dd092e125883c9a530cb4448409d808e0272518c161030215b230cc6191461347e33786ca95070b1c541406983da01a24f7c9ef16fd2f0e0f5822a97730cc406a8bb889e3070c36d41e583ca2f0a160c4f109de121c1604d0b840e0762396c36506d60db445e8776888b0ffc22283f6838f19f40458a3b0c761b0a03bc1c70e5a035c03b82d306ee0adc1508cff98fa1eca396c1c706360c8c54b80770e59274e0f189d298f30ad415b87e882f305e41b741c790be01dc1bb829d06f206340e34bd38a821b12569cccd102928060b8852e8f0f0d9417a472d91221f3a03bc0d70c6201dc44782d3056e15ee40c831b0f950f762848621124d0d46286832481ff24ac30e893080ef18c406b832d07ba11ac67f80ff032e01dc16d867d05a60acc32e82b713e625ac583857b0e5a1d4c1a884f3050209f426c896f01de0bf41068943102a1d362ea85b680ef035c03b82d3056a0adc3c340ff87ba285407f843d087e2bb21eec63100ee227c06b832d07ba25543e082d3056e0c6c40743dd80ee0f740cb80d715a60b4c15b8591863620421eec3dd10ae285407f43dd87ba285458680fe87bb0f7416d832d0c6201dc44f895510b203fe06b863101fd0f76196863100ee227c4aa8a150ff101de06b8077117a342a03bcd1d00ee035c2358cff05b60cb431882d313e6197415b82b90576205c4cf896b160e009c2bd8a1d0e5a1d4c3998351050209f4139837d032e13cc26c896f01de31e444585b715d616441d2407785b6217c06b863100ee22040cb80ff85a60df415b827316322f4c500407790f219f416d885f01ae0cb42a585390d960b4c313865f05720aec4de8b07133e2c642bd8027038e1d3436f8a1d04e601dc38687330b2603fc1d281230bc20f743284d1d942a1ffa68dc811065e1fe2688c32f0ffd0a36302828d0c7d343e20b801518c1142e3e4850b110101a6034826a9a171a4434e88169a1310fc67d4c79858631e267fc1731aa52c660b38b188b3316643304cfb887a33b65768856960b065c58648e589d2239222cc96f01de250a1edc67d136d074e30281d280ef01dc140864f0c9a0f6c22c459983960b922bdcb05133d0b062bd859884730b0411c896699d32b6c2138d2699cf080c0ec4ce581b2335e0f082d8828f18c467287db0f7e335c42981470a960ddc14e8b5f0d721a2c18b880c99cb051c4484ce38b2a10942444cd9801e001c3cd4147866a051c3188c6299af1abc1b9809b14aa1e820a3c14710dd03c617082e303fa07ec0784b698a462da2666c3170fc5325e33686930d2a325a665c2bd13c9331e165838e97432ee45d04cc5813e0582661c57d0b692ebe07a8bae969b2d3425048b98d1622e44b14baf975e27925a6c49f190203841c64361853a109a173c0f5169a0d84173403180620f04218826a92a30ec42f4891f12a22d1264dc0e7193532fe1de80e7094d32b631685d70b69326601b838c992f329c24f404d81ce0132646c0e101d21e6a63fc5d90ba2212a581c87902161eaa318c37b1606035c3184b03867e0cf45814c798d02083417e4b0386f6284c0e3865915e918c61bd8b03157229542a58630969b2d344f24c61801a005c587437b95f60dec52a854b18fe31e4448832306ee0a746304c798f761ecc3458c7898ff2bec1bd8c7e990b10bc3294ba78bca2e9a630cab918c21f3a4d4c20d0d0219ac33789a919a131863458c6098ff224463ec31b06321eba63ccaf318c31ae45afc37906ee025c5af49c783c2271a062c1eb0189317e3408d08972b1a045ca44478586111a2fcc60d0bf1316633e8ce693ff179c4ff40c5858a0312628c67b1a1510be21d842e989f001c66b4c1f8d02331a5cac5e51729111e60f84468bf31a342fc46bd8d061af242ac00710a9311e0088d4a985f1a046874c198cfa33b2601c6691831140e2818c46809f013c67249ff899227fa4c6c5811319015e2f3805687d70fac1e8410d858e043251cc1b71471256e070895a9567133c5594bf98cd232125f2c67d193129462f28a5094db06d453647058a0a1c125f1c6cd19592f2633d8cfe977719f466149438cfa250a531c67914c52ed633c8ccc88671a046744031886600c25d3c581125d2e0e02c822886f72bec19a833b0f0e0cd41968afb17060dec2ea85db174d0dee19a87b314aa0cfc19e854b1a762024150837d085e194432986270c5a184440a837b10252e0e1968afb05862e0c2ea8bcf08e12e0e19682c3067e0cf452a854b179e0c6418d87bb0f5e1f1c150862d17052eb618d879096030aec1694111807a04440454afb94aa152c42f814701ae2c04581863193f21ae457d86309603217c19e833f038f035c0e341479602217c5d687ff16aa0de4457814711612eb642f8b01175a222c3d58a550a9608341bb8379054a0a740c58bb510f2299c0b4816512dd2ed6263810b137e272453b87b6975b29542a5862d0d760ddc1bc8169054a0a745334b018f56217c19683350676205c3ff82c3136221e45e7888b0baa2c04316832d0caa) (ReplayFast.packedGroup 6 0x41c26989030bd21e3a2b0c78b0d06042c536891d120e34045f8813700a61daa093c7c70ac2033c18b81268b2f07942cb45618ac221b44da881511c623640a648e3936a158443680cf11c6154e3f1854b10ba20ac602837d14aa31ec44889f3115e059c4cd855305021942471c9b5102a236618987c69157132451b46d5899e25422b0c561136a20522b0c88b0ac21b543f187a90f7a0c5441546d5819e1b5445787fc8dab039c06f876b0a961e2c16482050f0e026c1a9890d020e04a448186d4913719ec49c8cf690ef09a401781f48f1f1e3c11981f114921daa3c7c20517851e2623a84c309411dce15b83088e7b035466b4127917a2052049c2d305720b640cb8121024e0de41be816f0126007c647472d8d16238a395c61719451c4e3328c368d7f1a543498ca28c9319ec36146478c6221b22fec2c5040a2e0c62c45f582060b1c4b88c588b870cbc5ab8ad08b7b0d14182449f893e15a61d8851317d9127e4368321029b22542e6888b0f8e053430b85830b86169a0a6c82b00ee1ea43e3888b093e173444a8a450a960ffc3b580dd0c62223434885f510ba0c8c3f18c051382224463d80bf031606442b48ca309ae140423f814d0b7a0c6c27588150a3a0cc458488de87ff017c1da80e303e2013c1c08c0d18520ffc26483d48beb0eb430e85ad0b870c6c0ed8d368b7b140418d814d102a2cec0b0456998f6225431885e1148a173430486490c8e0ddc1be81670b7a15a4306859a8b7b184c2cdc3230fc515a61bb888d00ee1ea402f885d0f1615a42aa851d0b3611b428f848910ee0e54264867b14a616b40f889148b3701dc5d484090e8e1b9c389873d0eb603ec1e58a2f0a6115a642e84ef11be0c6c1988814893f22540f585850382173441587c710ba24bc2d487e3180a0e544e0846f12d6064406c831b0dc6311440a40eb893e097c245847701d515863e38253199911ee42e8b3306461f8c44889c1031a0c6c40a88b3177222f21b0cadb06f20d841bb44458bb20f1c5d743f1876228121f5c0d116010f7602f85e7045d075602f84c30d06042c46b891d03aa04f21c3c47b0966262c29f809a870317a43c7418189d206021b4c2b70d1619821b3c47d020a12e2185c609144903f617282e102de03f2148c27b0046259c18286b70bea071405b872a837b09ec011834512c631244b386b7016a070c558415b918212ea09acc7905a1045e1d983ab194902964a885e91a4a263c0f5838e805322b401480a50996141449f84a10cce11e425383b107660eac33a8d510d9a22942fd81350d8618042658505094e0ec4405815b07660e5425084790cea24fc08b41358b9a22545038aa50b85045e19686090d9a045c3c487e1112220a41ae83810975045e2cd859503b6078c2bb87511a161f8a052c4cb115a141401484a70756128433a8d5107660ec41ca8479127e22243ae80a50bb62f140ed81e30fce090453d86070522081c32140a58996141401484a70766128423c875d115a0eac33a8d510762199c49f88d90c3618042fd87e7111230844468d0b008307346684029899622b44dd8029019e14140208889112e19c4052861701d7187420b40a587622e642d54041917a20645b1889a8053141426586cd114a056c01480e51196029419280eb082e24ac49e845b1a862de40db813507ee0ffc02083d50b7a255c36140eb8d9a185c08b818b034e06dc0aa80eb065a255c3bc8b7d0ee5045e2fd85fd17ee15cc2b6846111ca03ac35f89570ee600fc3c483eb18422ed43c540eb8bf61b0c3348bf4814b141426586cd114a06e465784170bf6132c0dc850515461b342b6853d1196246408b857308c2239c09f893907e2350c36140298a0a033c26580a5005206f420b4029864223e428286cd099624ac49e845b1a86127c1c381bb08f203ac003802917460fdc5ea83d4837b1b3418a88a50bf6246463c82d2814b23e426586cd114a056c28280cf014a1cb416982b50f99056e366850507ba186c20b40a58996141436688a50c1202946a380c310522f8c1d8848b082d030e2ed8bde814b094c28286cd114a182426580a5064a056c2b98caf0896105c30b8d2914c6225454e40a58d9a229428284cb0636029433486671a8632041d580eb082e003c0618bf50d7e15844ab40a58d9a0c6c47c8505114a132c052836906ce0c2c0de849f08f203ac00380290976022c222856188c215a2222c4cb0ac211120dec3ab092e105c2fe8676814b1b34452850509961b14361853d0bf6105c495893d08b606f404180a515ae0ffc2de83f68e5b19f439683251156250c56a86c48e5b19f406784cb02b615cc6578461082e17ec39686c29377033c28284cb08ee225c4dd86cd1112176c45e8a7f1032078c44d49bb8a0a132c23b88971902105420680cf115a22943118319064626ec29a8b4f0f022f8407581a702a5105e20b8017001a00541c68391093d354640584a10cce343a6a7c023173d286633a846914320be245cc3451171352e07483bd094d352602381950249337e1688cd3856e297a5d7c0f5175e2dcc66f84b0804300844174c6d8b02264c44b898f03d631b25e6c2c317991e1e33e878697d7059c698434986920c140b686b896cb1934329862f085d0d1e1a38b6517d5330e1fc844b0ca1305612d8650924b18a466143478a6a334a186cc150b55))) (q (q (ReplayFast.packedGroup 6 0x104a1c8c0070721102e003840a9083001c4204957800e2902485c007121525360038a3a9297001c4ab4939800e24e249ac0071269232600388c89183001c46048ed800e23b2045c0070115240e0038902927f001c29c8955147224e249ec2070b0124c669382b705a207741698afd1a9e0cc46974705898212ca1a8c0070906104c3b48cbd1a321fb21a3c00706e602143cd86af0136102c208841306a20d1a042c0850f6d0d462a584cd0e0a105a042c0850efa01dc3b8893106a22fa2498c0070826033c65e87ec925f1a0c4ea810b098e345a496c3c70bb218b461d80ef19162b1a2d7c5af15990a362d7828c824f2f34093492b98da049a494ccef024d0106020812692472a5409343dd87ba049a145c28b024d246e2d78ad6838f071c09340ff81fe049a478cadd024d0b9e173812691cf30ac09348d99352049a469cbcf024d229661a8126912b2e9c093488d925a049a410c821024d222e2d788f0910b2dbc093487f9392049a436cb71024d21766178126841f083c093484d9a1a049a415c8d3024d20565fc81268227044c09347fd9806049a3f1cd05024d1f4e60f81268f8f294409344338866049a3d4c9ff024d1e3e62f81268f1b2e540934785931a049a3bfccd1024d1de665c812680af015c09347779906049a030c061024d017602e81268eeb3134093476f96c2049a3b5caa9024d1d9e5ea81268e7f24c4093472b9252049a37bc989024d1afe59f81268d032b8c093467f965a049a33cca07024d191e56181268c8728a4093463f9306049a31ec993024d18ee4d281268c731f4c09346379246049a105c20b024d16fe2df8126840f081c09343cf879e049a31ac63b024d17ae31b81268bcf18e409345898b12049a106c20d024d179633c81268bc719fc09345cb8bca049a2e3c5e7024d171634081268b83178c093459b8b5e18fa109c5af0425161e2e581268b03171409345038b8e049a238c5c1024d0ffe2d7863c87ab16bc44a43d38b5e190a043c587024d00fe2c08126807716bc1ea40118b5e17aa007c5af07a5001e1ff8011000e003c01f877900761da201fc011000e003c402803f0efe0cbc03fc8b3117a01be56885c9007b05941bc403b810e166c0d98011001e001c0378771007e00ec01e8a15026e1dba037c011000e003c402803f00fe28cc037407f800e003c0088769007e166c26684bf19b21e14507847080df166c003800f002220143b48507007e01fc4a687850c6a336407a8a0f12c61de43ae81b30da2140c5a78a31063a01ba31ac03b007a252a2e1ca33026d166e01f82b50022001c007801905a60b443b4878d007e1dfc0088007001e0c8418d877d0b862012238c4710ef115861e5873f040111ee2ed865088e30c843c64087946600fe01f878d0022001c007808586421da201fc011001e001c3be803f0eea00f4042803b1166076c1148c5705e50216042807f010e1ddc1ffc78d0022003c003835186361da21a3c6310ee1049e1ff888b08e20dcc23d812710fe20542b0825306a20d1c2cd886d0c62223433e88930ff9166e5a8832486a320542b0812710fe1b342cd4347902a15841a386f708f6049c43f8351115a1afc3238509099a325a1a8c56104a60dcc093887f06a22294323888c868f20542b0812710fe18d41a386f717c61caa37bc9c511090d1e20a83468c6b20542b0859b93f622321a8c351124d15863b387e288f711ec4454291856e22f445983350d162244148447b8f1e20ac3d4847b0f8d143e30888e6893f017c08588ab120e34020dec68b0379049e4458127110a22543e3859b093b230c0f186111509049e4458127093e13f42878ca30c2e30c442684510b0621743d484ed148a276c0c5849d00860f9c1ca88d90915127627e850f1946126424581db03d607c416c88b10ed6033c52687fc8933126424e8140893f222c09384ed10da1f1c28085151946185c2c1849f109a17a44c085a7072a076c6328488893f049c445886d09da1f1c2808515194621743d4849f13e603641eb845113b618d41ca8561091518d61f389d901221bda2b0c88b024e21b427687c70a02145465186170b06289442e87a913e6033c2a581db03de089445886350ac21ff247cc09107c9127e24f8a4491cf078c540485d8f8e222c09384ed0a26289c4364127824e21744454127824e22544428b9d1116049c3e3888503c6166a42ec7c7024e2214308859a8b2f1ba42cb88de824f049c445414d8752009401382d6824f0534436812711ce20ac42e84a7094a19c447787e30c6a1ef426787a891df07bc675485d91ce053443683b10c6a1d9e19187c68c6b20ac522884d08a2152c42e87e3180a22443de8a9d1382194414087a90c1a153404d87670d5e18d2473c3210f8d22de12a86528f1707ac48d41319a0204c44834553899e34920a6c14d0f5201dc1ffc78f105505362a5878f013620ac09384830f8e1e2c05f88e3029a154c3fe867d0bea0ffc02980590ed628ec4db43ff8a96026c415878b07fe062c679837d04120a5c4778c048aa721744588b5717fe271c2e18ad287ff152c42e8137028203bc2a987fd0bea042c26985e907fe24cc3b5455398f60ad44588b5717fe22dc172414d829a22f440a83170aa5238e06c896b004e0b623c7c78f0f8d236611285a48f1f0c8444545618ac206b43c581370282) (ReplayFast.packedGroup 6 0x12ac404885705860f3c262815b0d7e262c21980870e62015c4d243af86421eea0adc5e3079e140a089c405108600a4429843f087a044c6768405108600a4429881f00ee1e7c02f84d110c61b34348807b0bca171c1e787a90a72255460c83870cf223f41d78a3912960b32089c405108600a442988630d9a1a4403d843f0ece056c67d805d0225056e460802910a6218c366869109a2017c49f815b0282215c2768c2688830c544044405887a10ec2028395199d101603d8441080a216a220c4410876177c325861110be1f5c19187ba880b172c01f84410876169430485e10c9510062768b2e87e33424429407b80f600642298863088210ec2ea8b2f0ca2192c27686090f76217c19189270fae0a845854255899e21f203dc2550aee15fc32e84410876175403d881f0ca2192c150840508020b44169802303ce1c7c3b1861480f7175412a857f0cba110421e852b0f3e16ec1f8807b0fae0c743dd407b80f60b441f581e119a90fc62ea843d0a561e7c12a857710b615fc32e8401087622bc50980cf18e6214c3dd873907e205341ef88428e9722bc168802303cd14ae29587f10372114c43186d104aa15dc42d865d0e96022429e835f0d8e0e2c2d7891b0d321b144a98857118a10ec54c8921072a17a450b88428e971d2c45f845310c6095432e874b12721d24536474b92060e2a295c1b908a6218c550835b0cfa1b44539853d1205114e12a865515e909562ea8254861318c4429425786762ae212ac43d088216d204ec3230f7a1f9a04dc34511e1008604d8019148a1e644178021105a207c1f587b50a26293406780d514a20b44529880315ca1a2c13d83230fa2078c0ee8829173e14ac04e874b0c2e1b5c356409d832a135c4ca86e107620c2440e825504ae114c04e474b956e329c30e874a8a571a4c2954a53948a29644164a51948a334c4164a4d948a292634f882c8a4f2c642934a45949a1f2c00c8a45032e29343e488610f6631f40cb837d117609cc6908b0d1491293600c8a45032e2c34526888f14a2348445d837d04e629265248ce894a32934522888f0032065c4308a4f902e0c5c3f24a4d949a293c19187e6949f29143de8018949b006452287bd06460064522819710c2293a524c19706fa0a7c586809301aa2e82522c01901361eac3cf87ad17de1e5e5d6879691db0ec426788ec94830ab4153808a9373263410489b9120d10c634d8430807b0ad445882d3007a0b8a51dc103128509ae4d9826a946f0b1c6344a318b8a29d24d7c5e9135d28a60da8af694470d145484a0f8b8e281602f878e92a3175c1e38c1a91b70b0c3c34881835a0e2a43ec3b100be25442a981eb03e200ec48a847501be128a439c3b1168a236c2524859807e19da1b3c3cf06cd21262608636886324e45e9808a80330064218474b894a1d2c2f48b489023171410687d308f21dda3efc61718611e960f5848a892b1aa41c544918cea199c24884950f4a050402c87c392ae24d23d2c6670cea26340da83571269029626780a4815308144db82fb06ae255c49b898d013e02a43644591931a04fa2b4c5890b8a0b1433b406f83aa003c46b4019803222043e1831b0f8620442b482b705a2076c45e806f0b8a08342c888950c7a248c41587df1092182431382a10bc21932061c61101851c76267892a8ad31c742ea849d0542224443e837d02ce28140f081dd0f860c6c408833110b2064c04880990f4a15a467c8849170e21ca42cc859173e299a502c8b31409281e1508adf1121281651188108b2321f42c889c506461f7a501c9570715268e30b8926917f0cb4441c0ef0b91006600c8431886222021c2c385120621a608382f2904f197416b81db117d1c6631685d5078e2e3c4964431904e0c843e1401990d2220403b87a50032220c43e88950fbe1c642e685e110922244196843111a6288c68d443180be0acc16881db111a248c3958431076a185c68d883b19511c66150807711220df405f816713460acc16982d101b2076c0ee8923143a182438c8af10ca5268e3e18891065a234c18d8d1a910722042ed849d0e391fe610683dc8033220400c887d18421c7650187de80df21643fc8d1b00dd096642a807f820e022a00cc86914aa220c00c867d0f8616443fc889300fe1f7a00cc5d510d2295444180770f4a216450187df0542224405f837d065a059c3e18b650c1218343098a231022346c15b88bd11660cbc19880cf01b2076c0ee8259134610bc69885f5114e1b7c046868f0e761c344db8c59061203ec00c867309c60e042d5896f10920e5438e49cf8c5e273a501c3230f8501fe42c87f90632204468d807e807b00f456849ff808e280a4fdc2c90486339a4f9c2af0d910bf62e282fc893f11d42f18676800f001c24f4131800e04c236ac0070da9226e003889a9393001c69d492b800e24aa08bc007022d26ee0038cf282b7001c0ad48b9800e22e24d4c0071931029600380a4838f001c0e349a5800e31824c9c007169925460038950815b001c05647ed800e1fb242ec00710b926360038d009313001c67a4983800e31423c7c0070f1d1e36003878c80bb001c02e42fb800e0bea053c007014d26060038b468977001c25d46f7800e1bda4b5c007161d20ee003883a9037001c40d438d800e0e321c9c007072510460038410922b001c48a4413800e)) (q (ReplayFast.packedGroup 6 0x77436a8955134e319a4aac85110f60f4445283c712a7353438340a78d06255c52580a68ba70f1c2bb83990b6a2d4c2e947c3912620ba086c10301ba25c4086808a8a0314043e1493f804e009416c493181c603743ae492b86121ab2478c33706ed140616282c70eb9071e406850111e221c42f2892b0f4224c4196832f0fea083446987e3136e19bc1638815020e1dc443581c711ee27143ed493186ee22cc14b81db00421fd410685fd045201640298c9118b124ae42f8c86884f07942138b7b0dad23f615b830306ee0de445988bd07d609bc0e2842700461b8a478c291101922163c681031109237e2ec83c70b691a5619780208a0320342ea8ae910e223c4280886a8a2b22440ee83310d29140643788df0d2222cc0ed87bf190e14ec28a850111220a844498831065a1fd42c186170cfa169c36185e90c4e31dc42248f1901a22cc0f18c8691bf1a4449386090c3e1f6c4498a070cfa1fd233fc40f077e122a0d8c1b101150a2e30b828b0cfd237621986ac85130ccc14443cf86da110436241bb8bc60f3c27341a9835206ec045474f89ea1b743a748c98cf610ec36245738b8a15ca463c4e90a69230623b84f7112d22fe17b8c6701de28d443d48a78cf6332202bc3b100ae265400a45638bc611d42b1487d8232033c1eb85e108a22dfc26a811f1912129a431c03d19420c244d18d0e8d7f0f1c2288b87095e12c402284730a4a1a5637186d68777189c238419f8122067a01ec03d0d2a1a5c4018cb3077500f645683bb0ade1a5c0ed88b30d7d0086010803c86c300841b0485f804224c22cbc0210b2d024e01080928c170084305485b80422faa160c0210581215e01088a681e30084078485380422e5a213c021084d213601089f8908700845af481f8042271a404c02116e91536010854c847b008411e47f1804229a23ebc02117dd1eee0108a668f3f0084622476380422b223a3c02116ed1cd60108b9e8e6300845a5434f80420d3a395c0211679067e010819e8e3b008458d47058042237a36ec0210db91b9e01086e68e03008439a440980421022376c0210dd91bf601087008df7008437e407d804201f2374c0210df51b6601087468daf008437446d3804226aa368c02113351b3601088c68d7f18c440646a5914a08344df83d08d2b0c841dd81db0d2e1a4e16882b70f6515ce106882a877715cc1dd86950d260c8448743bb8cd618742d583950ade1a5c1dd82d30cbe0adc246880c877715cc34b83bb056e10a619087b2877719ac30e85ab077610a421c85730ade22b434b8321019e1a14336866f0cd61ecc33c85470cc61a943d846638cc619bc3e146a592c60d1462480ef060a0c0c0fb8143046a0764066840a8cf31efc50987908ae719e433588ad0d2a1a4c34b86850cc62adc30e85ab1386248c1dd881d0ae62a441968719136e2094541840a8cf315bc45686950d261a5c3188831101a187457489228ae7200c51187ea8ae32adc00a8017001a0d1a2b7c6930d2a329c335856f0d4a16aa2b7c69310ca1a4c34a8ca70cda351c252456d88b60fda2b5c79300ee1f422b3c62f053619422b2c5c1007e2582010c02110bd158e1e787048abf1624103815a8abb10ec360427b8d1609ea1a4c68b0691152e30889d286cf13241b34547836a27ca2a2c083139114f62678c9a8a770c2464a44d38a96134a0dfc54b037d146e2a5851a8a33152c28c45178a96145a26ac54b09a914e62a586d68a6f152c36c44678a96119a231c54b08c514d62a585468a67152c2a240198ae20062295c56b003114362b780188a1315b400c45078ae600620dbc1b7003106ee0dd80188347068c00c41a7834e00620d4c1a900311416299801889f713ec00c44f989f2006227bc4f7003106e60dc8018897f12fc00c44c7898e0062262c4c5003113462688018899b159400c44cb8aba006225dc5630031117e22f801888c3159c00c445b88c20062229c53b0031110629e8018887f14dc00c443d8a6a006221dc539003110ce2848018880b116c00c44018a0e00620d7c1af003106c60d8801887e3143400c43af8abe00621c3c4cd00310c26282801884af1b3400c420f8da200620d9c1b3003101ee369801880bb132c00c40578c2e2582010c3af004100a630e86808043207c014801908021014421881f00520064582879f00be0084348807b0bca015c2e3843f087a01744298aed0f76215c1e7820f099221341c3867906360b3202ec5c70e3900a603d8057080a210c2e380290d9a218c1848505099624aa014c07b00ae101442185c700ba00a443183090a0a24aa014c05700f6017401f84051086171c35786430052214c03b879f119212ec28687ba80bb1014421843f087a1314265885715da214a02bc05700321014421805d04ae1e7c58283af103d095e26784c907e1017602b801900f6101442185c700ba1fc412b881f160a1e7c02f843310120cbc3ec8297151a296c459443390b6176c24e83190fad095e220885b138a0c7c3eb405d80ae006403d84051086171c21f843d087617141068257140a017446e885715da214c50c85550f7613b44c9425780ae006440f8257101201ec20288430b8e22cc58281db0f3e017c395425780ae008403d836502270b0c469405780f6101442185c7087e10f408983af103e095c57a87f10d0a195c34585c5041a) (ReplayFast.packedGroup 6 0x8a410482f1123621bc1c38a8b097619b434c869b086a2c7a25dc6770d9611dc299448192b22a2c1c3886e81db2b9c54840878ce60b1404380ed045208cc4dc81f705da0ba41c5813f026e12ec24085010b55180e49887ca8baf223c427871910f1140635382fa890301042a582c508be0104545831f0642120428045cf90de039c3db454b89a2004222fc6cf05f734543e440ed810e0b14163866f0cd219cc020890305f606941ac8107043a2f4409b845f097616a407644bb806a2602076c2ab0a9603b407384ba8a97038c25dc75118421d92076c0ed006a0aa448182ab052e12ec2a586cf110d152e2ea854a897730842e784bb0a97260c36286c3007611043138cc309a512ee36787e488bf240c0d28087020e04dc33482fb043a0aac339804108be038c01a85a90976140669c8888897719a417d81f709031f144b4804088bf19a417d821d03ee0abc16282c70ce601044c085010b520e9e3168bf30ec9021e334808704360bea043c05912ae26e41c582c7058a014c043875d05d71b3c3db4087858e017c16280530e8a01042eb805912ae003c33a86690e321db408582f3097a07dc28e815c8083283c2e2820d10ba0104114863b1372014c02c86f712ae19cc33a82c7058a1f8c3b284130e8a104420580ef020e042c09581331956110c0458d0712521dc42808549073211ac2448449074d010642e804100b208943fe86f68083152c04181db041a171417588d316da0be4196835b0206021c0f485890082189c32084150bf6180c22f8481097515a64a3881289771e3c2e688850146221c147888e8923251c40c448191a6171443684911865117e2408568851f1adc4d6868b16cd021e10682eb16da234c1ad85c505f2040c196854b036a020c3c785cd110a076c42e80a3141e26a435d8033005e07b405881410896021c3138641081e118c1c3864b08be2224147881288bf117c30886b70d161f3a22fc85110e22ad43f34087836a0504442820d0b8a283c46c877f0aea021c22f862308c60e1c23084bb0d5a028c08c86cd911e2c0c43788170d1611ac15b866088bf19c4215845f094a134a35dc41307261a26320877e85d7152c0da80810cea0b1c16282eb02161f8c09b835b00662f9c208892e85d70b1416386730a9606d4041820d0b8a1dfc344835b05d6190409b803308251a262e28673041a1dfc16382c51352152c0da8083110a217450787e3133a21dc3648689028200cc209840b0c82118c1074689825a11842698463085620ca2a5c88510ba08342e28a0f0dee255c3398675058e0b143f189a9020e042c045877f1252179c35d868913520acc36681410dce07b43aa8a8b070e221c42787e50a9621ba3aac07b092a20cc26946e78822102c0fa831f163d1b360ed80cf05ad1a2608580ef037206b434446bb8fc6042c077885d071622040dc8689825204c425187cb1a7a1efa343c229137201645014111914a22142b9878d102a234c1e8805905260442315c68b066a23f230ac5e910e50c360f883bd0619154e0db81a7834e022a239c667056208141e38a1883ab017c0ea855307c300ec44243d988f20e421d3c4ed0a550dee03b8483028e227a1a6c8b305120774371819f0f3d0a6612983248397116c283419f853e0a6436b412383ee04860778a10804f0ad401382d081ef11e43b5402781ee1e4407a8a11038617241a6834b00ea2d540cf80d50e6a076c06780270f7e1ed415a89630f660484092804703961ee2090c07501ee1e4407a85c914220d341a5802716aa067c06780d5038631cc39c80d10dbe1c8410081210e6a076c3df87b5056a258c3d9811f0132048c69681cb80ba0dec3e288c303950dee2f48b44824712c41f086b30f722dcc02e85cd0ba22d143e24121824212c425786b30cb62dcc46f85d1074d04861ca87bf1a5a0174253853b0f91009e07a846b137a035c51789110246048401383d901221b321b4c3870612232a18cc4d1148503de07b87c883970c443d740f7823201d407b87bf0a760e1c0e587b5067622443d783190f6a0cec3d98bff10861cb20e5c1b900f6142418a851d0e5a1eca07bc11900ea11ac1bd87b5062a1ecc5fe872d12c61fcc624836915e603dc31581cb162a080406c8afe883711cc07b84ac839307243f8855680eb106c03a8345067620b42c0c81706261f22255c2a9131910a601f85cb131e24f4208441b80ea0d1419d8a5f062a10a21cdc1f1135d07264b08556812b00fc2d3408f8a46196c25586550b622d0203ec05f099e050203acb690a4622644a286bb12ca03e432b86890d0e189c17084ab03ee09fc1e285b30b02115c2e6855500ea1ba403e8abd10121bbc392842107ce0124000820080eb148c4a286890d761a1c44c80f912ca0b8413f8657095616cc22b85550ab207dc31383c50b02173407b80750836025404783e708421b9c36e86d90ca61d543b084f507320e6c30a86e30386072412e49618132155203ac0750a46251420d86570d121a1c25584570796155439d8701084a194a20dc5230835067e090819f0245255636e86ee81470834518409f8146027c1fc491f80be2142408c5e9123d0ac62e2820d0fa615cc2e58811102a060c23c828714821dac15845f18daa223a2f7c5f10bde237a36ac57b13a20a8424188bd06fa062c1bb885f11660cb43d681db03c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1db46a2875c87b700c40ed804103d20f6c1968353080a116c30887e7051f18b4147445b91122b3c409440592f2257c44443db933a26dc54586a914190eae4ab8467081610ac50689b6836b0104003803b099e0fdc5eb81b908b610144ab8035099a28344db84130822105a0bec35b0cfa0bcc4db81070826104420583910cd6105c25186cf01ca146a039cbd7099e17a400380310432088c2e68395135226041f783ab039e07a424c807306b60f6a039cbd7000e010401881db00e606d44c6866312ae241c14a862707fe10540be88f3111221d4409868b168101ce26780410062076c03e80cf01ca01cc2a38957006a2a2c18a8947122d126602081b90b222f4424c80e50a0e14ac039820f0a92151c20a895701160ffc14a4383814e17a4435803103b601044bc861110de0c7c3ed4037807600dc01981ed0706133c29e859114520fdc21584668707277443540a78062086402083830c06175c0188041014e1dc2301c041058e040c1798959065a0d4c4388389959e20321c1c041001e00c410c822311ae0dfc3018389070610443ae835b05e6041c175c2eb0cd719f41ad8a73071614cc0dc43898c060dfc020800f11ae0e24018866b014e1db2335c041006208644964603808200c42ebc1f1002116460dc838702810e26018884506fe0e0c3a281f104390e0e01881eb04390dfe08180df01d9087600880408437241c2c840ed920e263409b40a783d60042043c031042e01644ab82f2806319ac0fb808700820dfc0188c67065a01b62ea838880630dfc020806d01da175c10d8137019e19ac10281f70062029c1d385d50c5a219c1c4832d071608741c188270b6d0e9e06f80e70ed90dfe07685d7043604dc3358205014e180a036c0ed0bae0e9c343821b0062010404380a70cd604dc09f838700da0dfc11985cd065a08140fb8603071318b454886550b6d01b60fb838b05ee08741c4806d10961c64444406d927601b21c4c6650711086e33580ed0062016410d8a028d0f017c268813e8baf19ac10480310bad19ae01886870c77240c1bf88688baf041c177899d011512ae1908d1488bf348c3ae43a781da029c0188041074e1a1c1c581f7040a255c177821f14d90e9e07680a70082240c1bf8107121a0bcc0fb821b026e087e2ea815d0c0503b625589b8806b00d41c540a78062021c62c835b133900d65e889028063010404380310bae08244c680a7007603b401a821f10f5029e0858d03014d087e36786bd10f100d6076821f006a2144367884e806b00c42eb82090c46021c4c680ed043e0e9c0958107120608cc2e6808b05e2040c02084a9007608140fb80ad08be12a401d80350eb90e9e4ac891f027d087e07680410062175c1048623131a08140fb808707ae176425d80ef12b204fc53b8059043e1d744ab893501be21c462185d3111103b602080310bae082431181f70c7603b407781070256240c11985cd074e19a61e38b36874f175c10480ed0062188c17881030c7608140fb8041074e039c33443a7895200ec3a280ad074d19a601885d70412188c076812b020e240c11985cd131a022c1788103008218ec254803b0d5e08140fb866b108a1dc40568035806a19a2335c10301de033c59b896f0892278428e84ed0a56116c3a280e31a5903b635780410062175c1048623131a08140fb8087027e29dc02f8059043e255c49a80ed0e8a037c621806c81db03b431dc6af0c7600c42eb82090c46263410281f7010e010432d813f17a2040c08582f11206022c01d88470eda2f1c05680350b9a19a61fb848108b5196e02f8059014e211a31dc6af008200c42eb82090c46263410281f7010e0f5c31d813f14ee016410f8957014e24d43b6866501be29741c1463b8062175c1048623040a042c68987c08c472634514807f0275175e043804102320e145b682290086017c02c8c5912ae0bcc2eb887b10a2223c5c9807a8baf03bc2ce8b030642222c03d459d8b3a213c6a2807a8b3b175c6ab807a8937087c62144959a5a2b1c3e5443590f62b3c407438992fa310a0a8c00f11ae05421c1c43510f500c60208131010e0e241c18c670062017c2688bc707ea17a411485cd03ee08142408c5912b21b3c36481030f92019c3db448195160c843e5815d086b25a443a415d8a460572018c0870706319c018848309a6083c1e0c07b04d7319c2eb804081db1c64020403187120104076803102660044119403181da021c1c18c67086a00c4269825180f61202018c08712b20e0c4868c6700820e1c01880e702a3037c24d4031870e0e0c17981f7010e0bdc3338959121a241c6338389008204c409b8a6d0086014c24d8031092a12941ea839513ee01b6425896910a100c60458835021a0cac03684a5078200c4207825080db0434045815100da103c1354435810e10d224dc76d0e8a355c3ae4151821a03340a8851a81db0e0c1c4808701da08cc02c8133126a248421ac6a7090103b6043838318ce04c421a80ed05ee0bcc2408a99043e01ec09b849b09a503b621a80870706319c1c481310082040c0838133025a08a43c581f704120bc42ce884509a6219c107895101da21c22cec3870a0212642d584e5092a19ac2c18a8b0b361b2a272c4e50a65140618687ec89770f1c69a865b095d10d6043838318ce0e2402086a70b3a12040838133025a) (q (ReplayFast.packedGroup 6 0x14c02c874501430b1462c403383b600cc3a2807183d607a4036c84b139a1f52019c01b03e207b442580330fa9010601b88510baa010410482050e8a01b462c82ed005501b6073806d077a013c3dc406d8022212c52b849d0fa9010601b88510cfa08a4117801100821d1416289b7150e31643c3890b055a0a0c20786011992097c3bd8493028101061178011045200dc42880e7077a00e40508c590ce620cc2d5843904ce01c4289884e806f001c40e85d50d5e18b4318884500de211c01b874500a6039c57488070082151403684470cca01cc0f881ed1096021e61087d480e708a41178297002219341de89f480db07dc104815d034d010609b814101de35141c340358c5a00d201bc007103a18c4422806f108e18b42ea8ae9100e08fc3ea803591220a8419e833f0ca20df4326841f013218344048a6a8067078c5b188c311ea25e405c8578806319f436589970d3226ca017c10b005721543dc4007808200c4003805f005607ac63f8041000e017c04380ef021604ac0188221025e01644ab838b005607440f5821702fa022c60e82250152199c099810f005e073c14a862703b600cc32d8acb10e900ce5b983c7039900be433859d10e100ae01880070442021c02c8957025604cc085810301de085c0be808b0056017c02089a90eda104c3a285d9078e2dcc3138a2f052a1dc4132824f175629d2003c031008201b40be802f000e042c3418b6d137e003c076821b05e6247433a84bd0066131c1ad84110a6900be036817d120600dc018802f043603bc081803500e6029c01984110eda1124175875c814f01cc017821b020600c40a081ad014e07c43b440a7805e28a40a081ad0c4600c410d810300e626a401a8041007601b40be8903046200441fb8467081a103c20581ed014e19ac36787c8814f0d5c1ff8295049e027e18a87c880e700d40178041007601b40be8903006e120c018800b039e07440f5809f00e6188c5148357183a0a541ff840f0786119c1fb407380da05f44818231006207ac0f48037006a00bc10d81030b9a120c02081db0252291c0398313065a0d6c22d828f1a71027e01881eb00da05f4481821d046100d6036817d120608c40188041013e07ac0088031005e06e40a0821b020600dc241809f148e029c0dc8141006a255c0af81ca814f00dc01881b90282086c0818483148e0c4c0f580cf0082076c08c807b041e15a42bb86cc813f00c401781b9028200cc10d810308261db43738037006200cc08180ef00da05f44818231008217a451a8744805f01b40be890304621734020809f005e0b1c08180ed05e6256406e832d06a6029c26884950869029e036809f005e040c0be8907011600240988903046200dc241803109a617a41fa81f504d21b2204fc03103d607a4098806d02fa240c1188037008200442688073065a0d6c1a9845b086a25ec69c407385e626dc1c580ef0cfa027c545402f826201b40be8903046200dc020803100e607c401981ed01da03bc01789570a960e2c053809f8642027c3e284491701029e4438c210fc9027e36789e8805f07c401783f5002101ce3b6806d02fa240c1188037008200c403980ef145e0f1c3a285e903ea0c7c3db407380820bcc196835b06a61d74567880480db01cc018820900da0104085803b040a040c4d480ef043207dc1fd862300661db425d874480e700c410a8209131a01b4177838b0216041c08182f105da027c053820f00f601ca053c031042a08141048041131a0e2c0fb80a700e61a8c4b581f107aa1202053c031042a08244c6838b040a010436780a70a660554096832b03da1eda096c311107a074c4cb40a7882a1a6c208859b0d9607b4472824b0655027e01b848300620854036810b05de081408189a90412041c0458041007604b44c6838b05e20bb410c8313064201cc10784d307f2027c22e80a7082a1a6c2cd86cb030213940b040a782b2145c0b0407387162a2c268826a805f00bc058406d81da033c039804103ee0cb4036835306b600c40ed849080e703b4053895900e5029e0188033019e08140ed82c70586251c402407381da319c10281f7008201cc255821f0f8101ce0188215041226341c58687078100de0398905131a06d405380370ee20b1c08180ed027e2564128815105e509464388041065a0d4c1c44151806208540fb89590082319c1c58867043e094201bc073014e24144c68031008207c4019802f01da188c083810b1206022c11880b105de2674230803709a5029e0da8905131a00c4020806f06fe029c4d4815103e200cc01781ed01da164407781071206022c11880b103ee0bbc178899d055e118c206840f085614cc2cd8bd90d950abe1578b8110e90abe25d81cd8b3a21420dac031039a18ec49b417d86b221a20a8c17d070e029c1bf804100de00c4209876d02a20abc10a85af0cc60e1448c845e82a30104053817d070e241401881db046207dc0da8081020e03b4067815112ba31620dac37f008201bc3b6841108261d1429984bb01de03b40a8835b0cfa25642cd8d1e82fb029c1bf804100de24144c6821b17a203bc481893704621d143b681f70975029e020806f00760dfc482898d099e1d0c5e88915120624da039c041006217341118219014e001c2f4803b006e0e0c2678bd700e60fdc225821b01de06d40be83ab07b6) (ReplayFast.packedGroup 6 0x161c0a38031005502a60338cfd00d902860208071098619d423e868302162474336896b16da082442a8053041a1324036832d00ce00ac2ea8379031604dc3df80cf0c6200c4043c8bd12861eca038c06d00e2062c67e806680e301b4020810b027e29dc02f805907e62db4104820d010e022a037c06d00821a0c08584c700de0fcc5b68209041a01c4484808b0d0e021e0c3800f14e101c602c81b7027d01be02084c700da1a0c0858a77189e06dc174890880db0104341810b18ce19d403684c707e612dc53b8453036e32da036c06d0082042c3f185d10aee0bcc0fb806700de16dc63386750b720f144ea84c9005601c41cc85f31596275c28e8119028e1a0c5418031073a11bc0ef8bcb0a861bac0678cb70ec601645d2855680e3010408587e305e601bc104868315062474038406d80da010408582f30412319c339805f115613244dd83f307361f12036c0670082042c3f1806f05e6082463382b30ce626c43418a83123a00ac00789d70a3a01b4038c77110aa1efa036c06d10aa20141c684130822102c3b280bf11c62c7c1a688ef0ea101b63b4805305a6033c25a813680cf0104341810b123a001c033806d0efa038c3da406d800e010403380dd0f69019e341810b123a001c033877d058e26fc541872f04120834264800f0085019e00386830216006c0298137027a131c26484c3103a208c0338083011208244848cb705660a14114823103b607c42e68829073207e416b846f0581019e003810b10aa1ed2021c72f098e042c23e810d019a2c4c0bf84e9118e250c0ab4041808221d406187c110f20c8c3ee404180e2203c020806d00be221401d85e90baa32cc1198297009e0ed44c0804318b20ab43ee404f87f216b42258aac808701b433e805f000e20942f48933076a26043b681031a520bda020c07100da19f40208013058a08140f585850086316460e8183150e311c114824d015618040278867199216ac24984970281013e207800b09060efc3d2887880830f44452806d0d5e001c412804100121db2020c84700da001c41281f1009e316433986750082219c1de898f12fe16ac2e683870c1211443e08a9d15b21f72020c06d18b219bc4a68071101e0adc0f88053003619f4003882505a61f0406780d304b20224104802f04521f74143834d0d961b0c1d78040809f014c04180870f8226ec689804f12e205041ca88670f82019c04189bb00e2203c15b81f100a6006c0368007104a134c23782d1014202c423084cb147a28fa050c08d055a1f7428a89c102ce2242043c3a7077a013c3e0407180e21f02039cc0f015e304a038c31b10f101b60038825023221ec3e080a110ea01b40ea80e507a2211c45285d5014e203c4ad8087020e01cc3b681eb0b0a27ec04589bb00b201c43c58387052e31aa039c1d50baa039402983bd03e2013c0458209185a18b4332807281431f04003882510f6046405080a7856e0cd434587d70d7209ec42140a1901e030c18b87dc810f1f044a0895b01ca25c442a808b19e21db2038c14100e201640454071840a0b1461682430cca199c0ec81eb1a0d01b631888668087014c02c80a10ed901060038141031606dc1be808b005e3022019cb3716e612bc13f8cd50cbe2eda018c7cb006221ec0858683123a1d744988c2480631f2c08c82db078e00c40208033117a22cc6a6802303ba1b7c383870d15d628bc0b880fa8083033c49882d305b2070432e82bb03c2237c69a827f19a900ce40c806d008200cc021805307c61d741ca8205088e199c038890d12820d8c045407181de04cc51784a310e101b616d818b137606bc1be837904da250414f80ef170a12c2019c033026d01064b8803381de28bc25788710cbe230c2f8888880631f2c08c87e700620c5c40c4031878e22f44598d4d004601c2004c02b0baa046405982c7020600c462c8009008200cc40c88bd1166008c3e5806d10f601c603481c30db6174c383406d858e2db423e8209021901a669a893b0afe1b6a019c2c700650026163803118b20104163803118b2040c004881900672504019808b019a0d8c33382f680130b1c0188c59020602cc004802b138a22f4459888903b6008c1a6888f0daa21c43e581af112204dc19688bf09360bca018c059020600c42a28137008303743e5403180b228ec018803782060b1c33e804105ed00c606780dd117a1eca015c02b000e207408182c70062037c01b88510cfa316417b805900830cb44c34037858e037c08188eb0286001c40e86af006e201c4898545006500de3458335162d00ce0a78941011500c6003881d108a040c163863110a219f417b88b505a6033c2fa87b8805700dc42880a7006601040158745058a08142fe8c59045e1e1c1568011150e0a0c20783bf0916213a015c033006e21440538007103a1754036802b0faa00c407187b88057010401b8851014e00bc015403190a2046415088910f720df4427818b02ce00f409b81410216134c1f8825715de2d92017c2a7182100ae0198845000e01b401b8851014e00ac01780ef020e211c4b7808b1482147447b8a5705de00c403485a30c3e246c0d08997065100c6146803080db010401b8851014e0044425822f046608240438a41020e00aa020c1db00821d140f881ed00d901060ed8070806700dc42880a70baa120c0198040814f))) (q (q (ReplayFast.packedGroup 6 0xc7c40b4047808e0f9404c8124849712fc466421f843e156a11dc4df09b61552118c4e109ba1552112c52116d5087e26c8558843b06440cc86fa843713bc24441ff84fa07fa10cc13312da1bd439241b1897e22e20d1c1a30361085e2418ac5042b047c3da41c5818602e208fc0b901a2047c190881d06420c6c4018513136a271466f81c5105107e615b868b0b7907d6151897483a707ac085415f8c26192a068c0d1023f0c8441140bd8d160ad44b1830504721ae457282d1017a138c0f086e081a302e418d83211006034408f8799070e144c07284a713fa202c67c882506d20adc4e288291a96329c1a88617038224ac16982d111d2008c31f862d0e0e02d461d411f81720344190831b10060adc1eb89c51052178416881db03ba078416983eb019e31cc36f87390e42047c41283d103a605ac0bd83c71246229435387eb01ea057c4b1882e82d70adc203823b0d1a1dcc181816b0dc1074e4148395029a122c4ca8419156d05ee1ef83e3089a04740b6c731095d047e25f894e81a30c8418d8803056e144c0e98799138a20a422885e105a60b4406a80d103b6077436f86e30e761d4c0bd84a908ea27ac1ca83df07ce0f34023811f0ace276c2ac873509b213d40b9816d0c2622dc020417b819e1784228879907ae209426a887d1016128425385230cce0e54417817b07be0f1c49141d3856e0f5c08c8cf9104a0f440e988c31051074e22885e105a60b440ed802303ba1c1c05a80bb1a9a23441e3882f0bca248c0bf888c839f12940e784a681371a2c04d41d1938a02e20e7c47509a902e605c87e4839b0af41a2868b060a2b8439641cb89a206e40a041c583b618520dbc5530a5506d623a84bf0941069e02e88c0834322740fe83371145067619c82e2830301dc0a3417d910604da05cc17d01721f343d783210301064e12b8ca0818f031c4204187807e172c04d41818d2a1f420bfc6090b46167c1dd864a82fb31f43e7417b8d221824353864b0c4e1b0436181870a65057e15a80f513ca1114508827d0401057615f8c5a82b317a402f868714fa08ba050c0f51421020e01e885880b711ac268808300b602845948140815708342e380aa82af1714106881505e905561628c9c82a3234c24282f4817302e43f283210f5d053e12b83f1124d050e25f8b78826716d42dc827f03fd02e605c87af06361f92098c3eb19aa0ae45db4115802616140f5820516222f9440889fb177611d41e88115114a06142cd899681db0b445e28b9d05720aec49f83a281731f443e782b701721f6c318856b00ee1f9c01884a908d603b42c681310faa05ec2ef848d08de0b4406781e50ba6076c3d7871b041a01c40198229011a06ac4b88297028203bc1be84d312de05a40ce41318ad600c415b846b05aa176c16881db03be1fe405f85770dd61984347868d08120e7c67140ed81721f6c2b5803109521f4431887e70f9e0adc3f080ed00be17a44428933007622cc16987af03b6033c2fa822f0ea20824039825881db1f8405c87db0ad600c425487cf056e1f541e888a505a222f405f80d9026502e63f280ed0f261f3c15b87d1017222cc0ed82d30fae1f9c3488143026217442ef87f90fa9050e01180310fc2075415887d5078e3534099c4f100d104c63e8879301721f3c3eb87e7056e0b4c06781330faa017c2678037026219d41628ab30ea104ce3e887cf0f2600c405c88b303be0a243eb87e7056e0b4c01181db09061c1c05d80b7016a353425683c70a3e08340388033011a1144114823d052e1a3432983770c1e0cc4595413198b2307402c814113761eba05cc79301721f9c3e880a70f9d02e61b483870612095c19280e5141602e40d78675030205046628c5881db1f3c15b87d101da04be16980d115fa22cc096c1df0253019c087c331084d019e57e82b705a6034406a88fd0d1e0de41bb81930e6a1b8403340ed864e043c3e787d10fc203b43e782b705a603540688afd11661b6c0e288fd06f20ddc020868f028a1c540c9829d0df503b601e832d066a1f9c33e825712561b1421e80ec821f0c9c24187cf056e1f440cb87d705a60df43f380cf01a219f434887af15fa0de44598513065a0cc40ed82a5084e1bec3f087090c2a1f542f089db08a22dfc28e84d90d9613d431384250c9504362e3855e8217161440840ed8c2e2aba05cc1af070e100428440af871606cc19540ab86b2255c4818a20809b133c1d98b9b009902a621e84f90a1902860458cdb036e15b409f8087878a2e22019c05900a6017c01886af0cfa31644a68071146e19d44c082f30baa00ac077812b02660f1c2518a2f006501c610685c5006212a462c894d0ce60bcc494807e806700c416d88710cfa31644a68447058a0bcc406877101de22f400d8d4d006501b65838af90e022eca033c26f00830c0432c8306806301040858683123a019c036832d00e21324018800f041a26fc5b6838f0566014c021c2d3019e261a018c04100e200c403682c7137e082402180cf041a042c34180a1097a1474264832d00ce1074004403180da01040858683014212f40c3806f123a00c420885350ed2250c4a68805136a25c2018c041021601c4261806700a600c442a80a9031604dc3df80cf0c62021c3e5403180821a0c0298071098613240368067023208241b5828505262db411886730b9a) (ReplayFast.packedGroup 6 0x9c3e040418066002c02082b500b61f141c2863105a202fc67287cb03b607742f289230dc61b7c304861d0c2e2244150890f17fe0ce41be86d7043a30e4046843d0c4e09a202dc03317ba31f2020c033062a1ed2019c00b00661f1402082990709010601987c5007a1ecc15b800b0906094404b87b100b60b4433c82d3017e33943e581dd019e179436787670c72172c371818701fe03bc1668a6d086100ce3d981d10f660adc00584830f6a0a6403b81810f221f2c16a88b3017e076c0ef81e5000a1c5c39280410f620834019807080830adc19782e1040201e40208277028a1a3c18141fb841a3164019c033055a08a20c3c00b0ece0b8c196872b0d8a023428e889b0425016e1a2800b189209ac11c8ce5017e08dc57f8b34806f009c3e085e30d16061c127400b80161ed401b86950f66002c3da803700b62d5c5ff87c9017e22c440f8c7c80b7002c3da8037056a016c3e288c301b31f2434a8cfe80b7002c3da8037115e036445880bf0f9218c43e5825706f6021402d81fb13461ab448782678c1210f418041fb80161ed43e480370c621f2c12b80bf116222bc06c805b03b60dec27684f9051a122c1ca889113b20cb4133405b8b1a1b6c63e81fb0f660cbc546403780161ed431887cb0f621f2403b8791017e016c4718397006e1b7c63d826e806f017c0e082b905a60b4406781db03ba077c01b87c50ed20cfc1c0426f80161ed403b87910f6202fc02d803108d61c341378191043a03ec4b785510baa0a745c6426f86fa0de4139826f0df50e5e00587b500b6238c3d88c7b0f7211442ec800b0f6a01dc3c880311a5a30fc5c38a1f124a0e5c4aa804884cb19f41e7405b80161ed431887cb0f6219f403b8791006212a401d826509a2017c05687c501860eec2a98bd100b6022a1ddcc2d005e076c349426580161ed403b87910f6200c423587c90f96095c33e837b0f7234b42ea8c7104ca28bc0b8857f0afa25dc036421392de1f02005c7c9062a1ecc04b87b100161b3c5fe87ca812f0adc24180070cf1002e18a87b317fa1f2c2ea83bb04a20adc16881dd017e339450e86ef090619e40b581db1426025c0dc808502b21ee4005890f09ae02a442b844b08860e5c1f3808d0091002e1dd83150f660adc16881db090619e40dc8159010a0b6c01e89a3091613b41ca83bf13b2002c109826791921f0204bc25109060adc67282d103ba02fc0b586eb03b60b4c3b18267002a025c26b846d0d1e19842ba83c1193e243a1e0c6ab145a146204bc16b0dbe034c42b8041089e012c30986fb012e194a1ddc24f062a1eca1d9c2930aa506760f58207045903e607c819c875f00c43fb4253801a289429f8712848334ac3d54017856e19842fb8772801b005c00642158b16090430340858c3a10cc4934015857a2ce4590400d802a0034042879a824b094c10a411f84a6047a057c253015d034612980d08173049405c402f805e02e2145c25305150eae1298c06874f290405c43a38f8e02e21cfc77501710e4e47780b88493094c124438f9a8202e2101c20301710e2630c80b8870b225405c41f383e602e21c1cc4701710dfe47b80b886c7295c05c423f847e02e2131c2630171090612080b886b3094c31243578c3602e2035c06b01710aae15580b8849b094c12643418c4202e219fc61f017107b60f680b883d307a405c42ad855a02e218ec31d01710cf633d855c848b0d94469421392720d741098a928407162c53d40bd868a02f2069c0d314f1006600c85090856110a0d2c58b040609140ec4089811206944c4427f84fe0a04546432b82e634fa12ac5e904a90ca601887ea862f0c5c05c43278d221b3c32483210f81030609f80c102810c963388ab311d90c8e4358875110e33e43e2431f98ea1562188c25710c505760ae8706860f115c60a828484230adc190867881ef03dc108879881ef1e5c15b81c501ee1e84169879101a60364182c34d05290bc663d828902171e7c14e86d681ef1e4407b87a701860a5207bc1c50f2203dc17488b318f60adc169848305de07040118707016a02ec0ed82890f5a1a441918155017211d415087a306fa1e7c25784ad02161bcc1e285510f3a01245c388a485df1e446468513038a0a5415b82d31166008c0ed81e305420d343d380b30c2a14043ce8609145503de17487ad0d2217542f085db041a1e743d3863d01ee1f4a0e2c1c504ae01ec3d682d785d21e620abc5050a1102ae0558156838b0714108c3210f2107160e283f10f210716108879905d222b43d686ad1346186c0e242118f320ba445687ad05de1ab430482f1042210f416b830185422704448818b065a1434363844b18150bc630e8621038b07143d342ef89f210cc10842e985d21eaa175c05d112d0ba616b8891066a1e5a16bc0b906461e42160c47508f20f641e8876b02150afe41d867680830d04546827700810abe3de8790854f20bc3de87ac84eb194c13a864a853f0f945de83de852b0c8c05c428f8b120e4a0f7c1ef01710a3614684330a150a3658f83f1121d0a1622b864a850715f42fc426f8a4a354a136c09911f109ae15e834512cd09a634e894b0d950186352820d00c1099e207841513460c8428c4265878e2d0c575425f878e27fc5d880f503f607f435f4251863e02e2127c7c90f8a074618f81d0836311d40d841258622)) (q (ReplayFast.packedGroup 6 0x21ec1e380eb105e02743d6800b0a2603940ba84a4813b0274005412d90e204b4400882f00ee1eb401883c7003e1764576800b052a0a842288c3d124a28ac63d856708462a9a096c801062a001c108881880df20042e28061914a0f44254803100c101b645285cb041a00fc2e287d3131e0b0200fc01f0f5a04b4447806d00de279a075c321001501be01e807710e224ac19f885f0af501b600f888f11d2002c3d6829510be0ff200fc88f025a00f44008119000e01bc06c85d500da21c418481d5070e0da44288cbf078e1d740e0847303d603ac2508395019e0f8c16c82d3003e197410c40d9800e171401f820d0b960ac43c2808d146e1dac52e406d900201bc254803b025a01b442884d100be17a449983fb076a0362036c80100de11ac2ea8119111e0f1c6388a2f124a05c4036897702a7002c15c88d5052904ce0618036825b22240968132828b0c6c0054133911e0b4406182b718fa2062096c88903c604a601b888e81b3002c6ac875c815b0c5c00540a98942027e200800a812f06bc005408d80de12a4268805f07c202b203fc553028204ec02c807e80cf05a43f8405b889a194201bc2950015009e0d9800a80271eac43c8ccb102d002e009800b049e027c3d9400b80161efc00987c9007a019c04b886501b21ecc15b82d105a6076c06786150f72009c01b86ad011a1b3c31687ca806f002c3df87c901b21ecc15b82d103b6025c43282d3019e18543dc803708a2009c2f086090c3a1a9c5c8864b121e1f2c313899517920e5461f87c0806f1f2400587bf012e219400980d90f66019c0138283056e0b440ed82d3019e18543dc85e103ba078401e807900b618743e0890f1a5a26546a6839502f61c1a013c7c900161efc04b8865002603643d982b705a2076c16980cf0c2a1ee42f0803d004e248c44686a7194e11dc3e987b1006e1f2c3b3810d089611440d480a8821b0e5455f817e812f1f2400587bf012e1f7c3dc409781b2025c3d940d98f920c54009409780161efc3e4803d00ce185c046801300f2025c30282b705a2076c2458923072a18b461f87cb0f820c9c23a88a703ae092204bc7c9007a185c2c180670c0e189c04b808d0f71025e3e4800b0fbe1efa046c00b0f7e004c03c85e108a2192c328825b00260c54349407980f624aa033c7c904a2004e03387c50026308403c87b500ce1f1400985770ba2002c3df87c9011a31f43d982910f961a4406c860906820d5c2ca8cbb121d02363e48c7d0f6a02343d8800b0f7e01e403387c5002615dc2e887b3117a22cc178802303be1c8c371813301660fac1e28791006234b4267805f00fa05dc0df838f009a0d4203cc0cf012d019e03c80cf00ce025e45e809680f304343d9806700f1043608687b100ce004c3da800b0f7e22f4459829100461f2c09683b1025104b6033800b0f7e04b43388583197a1292096c3930f9104a60f7800b0f7e0edc1de8981025211dc1ec890f040a080a094c00b0f7e0ef44c0800f0f7219f42c68cc9194e1a6c0aa86770ed215d405986db038634d465a87c0821b019c046409983ce000c06d40678f6a002c3df80130baa0a84448837d0316059c3e4803d00ce04a4309860d021a14ec06c82990f96261431680350f6219443e082c3013211d4341814310a6135c670410d8f6a0a8400985d5021a04b4328410d8f6a0abc009800b0f7e1144086412d8f6a31ec15781290c1a184c44882a106fa059c00985d50c5e191410e89990e06163400587bf04aa1ee414f823104760f1c2d8866100620ad43d8412980261ed4150837d031622440b385d500161f24033803d0f7e193431687cb01b20abc515810d84aa1ee206cc2571255019e2ea86090c2e18743268653121e18b431786290896135c3e5845704ae02a2009c7b500161efc009806701b2076c0f081dd03c61f1449185cb007e18f4304898f0f721da405986e3054222442f0837d0ca619340b3809905021b5a06cc0d901861f1206cc8b30f661f2434b82d105760ae415982d9004e002c3df885908ee0f6400d88390e0e04641578b3306c20c443e5406780ce22cc04b406780161efc0ed806701b21f1431e899081b3176c033c7c900ce19d433782b300261ed41c287c5011a1ec410682c3058e1ecc3b482910f96036417881e507d61e441bf807081b3002c3df853b04ae27ac356826507720d5c0a9890f087a1e0204bc0790f65019e03387b1011b03643da406780261ed403387c503b6002c3df87c900f21ecc14887cb03f60bbc1f58afd0259009e2e2802680f331f43e44067870a1f22009c1c10f6a002c3df80130f9601e43d988b303b6019c31e87c50d2a1ec43fc808c80cf019c45981db0bca081c0e087b907a217843b786950f8a1ec424e82c503f602363c883eb15fa04a2033c8b3117a008c0e084a90d2a1ec4018879115fa2ccc03383310e6901e63da80130f961794103800b0f7e0e7c164807908ea20843e440798f6a224419685e500161efc46987b117ba22c43e281db0c7a0f443b74013840e1624009800b0f7e1abc14887b3073e0b241508891130a0cb43e487b105fa1a5c2e289a1093e090c1238688804f009c3d8405b8a7606d2020c475109100ce2e3805f021a0d9c48a400b8f92002c01980410f62016c01980410f620b0c0058631048a1f2a02dc0a30f69009e2f285e30f96) (ReplayFast.packedGroup 6 0xc6c44340c590be02c601b8887006e002c52782b7025d0276004800b032e218414a8085949e002a040c01100ee006c0e2406584ae002201cc0e901c21eda016cce5017e2fec168401b80e200b401c8011017e3394005834d003627c201cc03700e100b60388039006e004403b802d0cfa03dc032819106f205bc0404065817e339403b802d0cfa03dc16d806503ba1b7c386808480cb0b4415c88390dbe1be40cf837d06ee066410e827900c9006e5ab801a80e3004401c8afb001201c403b87ab00160c5c40b82b711660bc414480bf11c61c3c37181c313c61ffc042c0fb010325bc018407180ee1eac67280bf013a0d343ff881708b200c201cc01100160dcc28e80710072205c57d85370012252418b8891017e0cb404e86c50cfa1ffa00dc8b1103e006c47840738b2e101c37d87050dbe11b427088368073004401686af00e2002c0a98295018622444e08ce5054202fc63d81730aa2153c04e86d10dca1bac140875b0e72194432780390bc2184c1d240718a3a004400580bf11c60c140088631001222f406788e3017e22cc15b800b00ee0dcc3d5853705e20d3437181e50382070c44389e30ffe19f42fa80310f6e29cc25481f300a60dac26989bb028100e64ec8437091100b63188008802300443fa802d0d2a2032016c00b063621ba00dcbfb033d004603880110f42065c4e08081001601c41b98175052a14da008c081101a01c40168011006212a401c867305660b1c1628771003607c4029839b05a6211426980cf078e04f40bb8d4d05da0d341d38228807301c41b9808102ea051c004801118b201cc01c87710206002c68c89708073316402c8c1d007208140f58933150e17a4126867f0a6d01ce008802d00e2051c0048c59183a00c4254803b00e6134c00589bb19b902060a380090cfa00b400882c306ca02043d08a3b126a26c4018803b11b6250c4db81f701de1dc425d8073108902060408c7d10dd02063de807190de05140a3800906e605d412b886e80d70ad45198972805b004401685c100d600fc0a380090bca0e6c04280b1106201c4473877108fe0afc04040b1802200b42e080b103de0e22058c02d002200fc1cd85c1028e00242f285eb11ce1dc405985730fea21bc145809d04ad0216008802d005221ba038c1470012179400880710bd600b401f839b00d61034042883b0cee11fc3b5877112460e7c0a28358810b051c00485e5002201c43b785eb005a00fc1cd85c10c862034040876b0ee2248c2d483e9033a0a5c3ec87f517ce2a1c126826281030dcc0ba806b002200fc0a380090bca02cc23f8677058e02043fa4071828e00242f5802d002200fc1cd806b0bca0dcc2df8207041a1dc43fa80b300e220c423f8677059605d4040c86f04ae02741c240718b8200fc34083ad085a2f042d4402d908a0dcc0a38009002202042f0803f0bca172c01683d108e2189c03883ab10de193412b8085061501c606c8010805b051c00480110b9600fc3218081005a1e842a984c710de095c04280c5037e20c2016c8450022172c0a380090bca17840388845005a004422a80b101b30e1443740b18fea0ad41d082d117fe2c8c06a81dd0e6900b600885cb01022114035814700120dcc2b9820d114a036431385eb07a2178401683ab10de22443268257010a0cb43048252805b172c01f81ef0746248c52e802d0c122cc41164081908a051c00485e50022172c22885e100e3191c15081ef07460434491406b802200f443740118022030c435404385b211941684011821e1e840388043028e002404087f50072004400540398cfa07a416282050bfa060c1d340118ee2346402981ed00d600bc01c825913760ab41b180b107de0042021c1fb028e002433e82c71476040c62c880d05ee016419682b7008501c608787a1028e002403881fb8fea020634a80ad101901c62f2820d00e228dc040805906fe0e3c3b8410f90d621bc63e886f028e00241b9880d02ea095c0cb837907d622cc57e810e83cf175401a414790de318c315814682db12ec2f783c7038605b20ebc43b0011034606b80d10015075623b838709ee12820e8c87900ea1ffa0bdc92b0c3a185c0bd40c78a0a031c27541c7835e0b4a0dfc6990bd60cf20d9c57f164906be067809f036906a6120882c830f10fc467418191ce24f42f183d082ff154c263898882f70c241c3841682eb071c4114171818620a20b4cc21105105963f586310fe9055e23a84c1188104b600387fe81cb03940054129863a002a08fc1650b91031627c81568013002444740a5876a1ea2037c3b1014a037c23c8b5a801300240998888801301bc19f800b00120c6c40c83210f8501be03780c5007a1ab408f88e8806713242f18032823f0024005831b0d2a2062062cc9300df223c0378129018a0dcc08f800a818b002441788930af5027615a809d05a101be004888f056a002c14a806f105e0b4405f809d96ae2ffc40f406f8642223a00fcb570dad0026447800b0012007c19082a705290026004801f1002001c417813311120754438800b052a339405f834d07f90026004888900de0c540e8881880df00244448851003e20bc2ee8036801303ac417816910a200f4037812d003e200429c809d0f5a0024062875d03e2039c1de848b132a32c45ac861d0d5905a6428806f025a007c40086670d06)))) (q (q (ReplayFast.packedGroup 6 0xe941a58a110002158205cc5e1109e176c44385d5007e173405c815b10f2029c3d5800d105a02ac3ff807501ea052c3b7882b078a065c51784af0a2221bc234863d0762129406c876a814f00fc0ad887900de017c44287ff0036029c03a882d0296263450d83dd12061dac06e8bbe8173178442785db110e17540fb820b041a1ffc05c806f00be045e00d882d131a284407785c281731eac05c8113801a20b205cc5d50bc2213c2ed88870b9a02a63d580a910de028c50940a9841a1ffc10381f7007e263c3db80d902ae028443c40a7807e082c0ad887900ea052c0b6882a8087221c01a882d0086029c16880ed133e0ad409687aa814f20b40f18128808700d441680430146029c16840a3856e0ad440b80a30ffd029e44381e3006a0136094882c8087221c01a882d00861ffc15a88af11860b440de80b88087221c2bb839d006a20b416d80070f56010c43c804d102e0adc13d813112d10136341835305860542021c5771276237c3198130806b026401a8887001a1eac14888170bb605543ff80310952010c05385770076013469986b311bd0136241884f01da133c02f81db03c62f5c017823f0b9e1edc0bb804d0115010e00687ab0bb605543ff848300620a4440b83790316244c02189ed109e03b403e81db03c602a42e740438b8a0ddc14b800d041a111c02c822903b60b4402180ed0cba0e72053c32d0676044c3ff4035822e04cc660800d02aa029c3fd8813058600d463e411781320dcc09e830902d2003416b83690a7a0d1c1648c7d0186045c0aa87fb006b22441968373001a0b5c018803511a5045e63e83d5022e033c0c6411781320c241b9800d05ae14f41b4834707aa017463e80c30b9a0a8440584a1094e199c08b88e70bce01fc62a418d81860dcc00682d7115e0b643fd81db0ff105a601b80c302d104f609e800d05d104f60a2813c82d30a44409413d8132133c02f81690062080c07284a1027a11a407788d082d305a40c1c2910fd105a6101807501ca2824148880e808306ec020415586760082008c2e900ee0042095c1d7024a071a083c1d7024a092a071c18d0306022a020c04101c6158a073c83b093d037e6a382db0652039c2d08c01040a037c0548107103a0be443f87190229037e06f81691039037e2d0820501ce300416d83290952037c6a383d707a204ac10d85c511a60a3c2c381d913be18140f3412b8b4208140738c011a8e033c08a82f5123a053c0bd812b045e173441688ad02aa143c414415582aa2a1c24b848b049905a62d08d4703a605a43fc421b85b61c641944107820e04ac1c740a9840a133c02f83830452041c5e8890b05e500961c380e501510076012801d01a90866072878884270364074877c83db039404f84a6830b09c432841418972038e0c281ec80ab01540718140835706ac045421181c603743be400b87e2002a107c4fb0015038e071800a81d303a400541ab8356002a0d6c1ad0015080e289800a83f70c4c00540dd81ba002a0f9c6af0a7107b6357853483d31abc1e941e78d5e1902004c6cb0011071e3608008837f1b1400441af8d8600220d1c6c70011067e2208008833b083c00441978bd600220c9c541001106361af800883070d74004417b86d600220bac36d001105b631a800882c30d54004415386b600220a7c3650011052e2f28008828f1a6c004412f8d320022092c67b0011045633e8008821f0ad43a5410385121e7a00bc68d002d03ee241812481c300f40bd40d58bc227da028c46d04350136028804c819b055c3bc40b18d421ca204ec68315050266318801081270044411406f864a01ba042c65108a2213a031c2b7001a0bc416982d10e161c7c0118098803f2ffc00f40398346002a006c00d01262ccc03b801111220ddc1bc800b006e0a740c686ed0ebe0c5c40b82b7117a18ac47e81c70236195c347852f10f1003604980770022002c04e8039028a018c0d7800d00120cd4042400d812601dc00884010162046412b8193029e268c133800c810b02c403b80110ade203c04280090292079c0364085812601dc00884010162095c0c9814f1346099c555406380ee02c40428039028a00442b7809d0e7a063459982d30cba0ae463c873500da0a0413e874c8073027439e809300ee0044042800b08020dd40c6818b065a02c442f8817019a00e403181b509fe0ef46a5830d182e21e4252805d0c1217342e584690cce213c326803518e2189c5478008819b07041f58b33016201dc00881190dc61cd41b08bff001204543ff40638802206c0da887909fe0f643f682eb0296213c066830f02c203bc11a806304ba09840ed81e10c12184c0b68922813b002c01b8a4f016200dc0f7809300ee0044042800b0802063459988bd066a0cbc19880cf01aa002404e87fe810b270407080b1006e0df414e8093166601dc00881ef010a22f4430832f0016033c06a80090ffe100404ec6150cfa0272042c9c1006e0212070c0370666021204ec84f07d61b5c39a8839038e0b4443c83d103862a6c03487ff041a1dba049c09311760cb458e829d032e1ef459980b100ee00441b980cf0016027414a853703de03842768615109e17842288b7f043e14740b986c70df6189c384864b084a13d2070c55713b61474427871310210366070800a818b10f400440b18162030c00580c51026) (q (ReplayFast.packedGroup 6 0x4820b1c22d007e089c0c685fb02c60d6205cc18d0402077a009c7ff056a231410480b903f6004a05cc84f000200fc03a845110f2178c1168087844e04340c640178172005a035c087002d00ce0198016806b00d403540e181c2005a031c03500c504460888016821b043400b406d80da005a037c06f002d0236046801682af055c00b41ef83de005a126c385002d092e01a829e84930e8c00b404f809e005a0e9c1d3002d05660ac80168107020c00b42458aca005a01ec03d002d069e0d38016848710a400b4241806a1b6a11fc615002d015e02b8016812b025400b423d910a005a11bc39b002d08d612a8016821f00d408740298052005a116c5cb002d08a64158016844f248c00b403f807e005a110c73f002d086e31f801681ff03fc00b414d806a0532106c76f002d082631e8016840b223400b42018712005a0f8ca25002d07ae65f801683cb23fc00b41e39266005a0efcca7002d0336066801683b3314c00b41cb9862005a0decc43002d06ee54c8016836320fc00b41af931e005a0d5c617002d06362d48016830b07ac00b417b83e2005a0bbc035074905d601a83a882e3187400b4163876e005a0adc3bd002d05462d28016829f169c00b41418b5a005a09fc583002d04161d88016815717a400b4061802e171405580608143026c40b4089802e01bc01f85cb131e0094044866707b20f44103876e8113005c2f184c301ca06b4044813b1312240c082820b0eed010e00b803f0b520edc05040358b1a005a017c315100d005e0178035027e005c2ed804280ef036407487b6808700bc03b8251008504ce06c80e90f05048627381410965004e40b83450362004a085c7010e3903b6100827f030902ee45887fe816f03bc08d89ee805f01dc094802e816b0af439580f080fb00343ca402f80ee00dc0174073967214944b7402f905a00344168073002e05443d5853701f21ffc01885db0906039405a80b7109e03b4267805f00fa076c0bb802f035502de3ff83c7021204cc40b40b5806231ec08a820d0242205c15b88bd051222cc0ed81df021602ec05b80b5047a12b4342851d038e06fc1498175074e053a0a8c07300e301c44164133856e31ec16982d11a9a042e14481e50215030e08a80f680e7005c03980c3025103760a5812f032e06ba039c017026604fc00687ab02a201cc3ff838701ca027c03f8b5d01b9054600b80c3027e03e616d8021015a0292039c017018600dc03980778186005a039c073027e024c03b812680e7005c09f807303ae0494254809300621ffc03b80bf116200845ff81e5065a0ce405286d712920a94004837d0c4e10bc23d4073812601dc09380f9006201cc0b4884e80e702fc2ed846b022a0b6c1cc89cb0ba627645e282cf041a0794090881702b6176c1cc8bc503be272c16785d311c602fc03b85950aea19543bf81630c4e25dc326864b12de0a9414e844d00e503e643c87ff08d6176c15a88b1017e2ffc07c81e50dae0a9409685930c16163c0a889d882d3025c268805f00aa2f44060838f0f6d056e305858f02a31374330414f9706022a06ec11501b904fe0b8813d806e20b206ec20901b904ae03288ad03ae04ac28483b3037d049e0e287aa8243053c0934017802e221a084c1150586053c08482f501de07dc3344103822a067401381530716240c0cf81bf034619bc09785af11a5005e0758829006e0a8409e801b090600343d3832301ca27040c58199032222440a28813112622cc45e8103066207840ee870f0dc62e2c05b80bb00fa12b400b81210c262a9a09ec0eb105200343d3814510260adc09e87fb027e33042ea88c50ff104fe0758829006a04f43fd8115028a204c01b82a100ca22b4006837d11220cb41988333035e189c2178650827b051440980eb0d2a20a2096c00d00420df419b8339190904864258cc11455045e06882d2821304540a782f681bb05ec17a40b9833a06e402c80e30716240c15482270442067c0d1891b0b36248409781be81531bec309860d0e01029e263819f0211029668888168147003441240a1807e052c04a8359032e04bc238812b07a1021e30a88110b0632f2035c84f110e17a401f806b02b621e4043806f00be221443787ff0142134406e882d0c62052c45780970ede033c1e28b89027102862f480a6810f00fc42785e902b621e43d5808710de06a423580ab0ffe03d45088a9f145e0f141e585030e82052c39382e706961ac410082dd0b31021e31e81db001a20b405182d080d7221c42781f7041a1ffc04388790142029410687ff041607dc037805f142203bc054855300d502a600d882d035a04fa052c20d0ffe082c0fb80a500de017c08b84d0814b08343ff81f7014302843d54087910e17a40198087098202a40d44087841a1ffc01f8207014a07dc09040018bb617542f08887007e213c05c80870f5600040fb8207041a1ffc0508879098a0294090c1210c6d029623e839b0721021e2f0884f0bb6221c037886f0baa00cc43c805f110a1ffc05c84d1056a0374416863102960b4c067809700d604e4043876e8067029401940dd80be22143ff8a33039500062ea85db110e00fc2e685e1109e056c43c80b90f56003441680ab01461ffc000886f03a6263c02e83d90e923102000c0f5007e11ac06b8b0711f622841e283cb0a061cec0a5870305ce) (ReplayFast.packedGroup 6 0xe6000862d044a175415b8ae515e60a0c18382d0804303ac010402783a6080c00980cf115e04ca010c0210072134401380070156017c3ff805501820ad448a818502b100e601087ab007221bc06b8043917a160201cc09f0026074c03b40218042001c01087ff035a02ac02f8581117a22c406781db026e048c11740338ffe2ff42c0402183f6008402287aa804321bc00081d3004201dc0ab806b002621e40bd8cbd07b2104c2f681cb0bfe0b1c30485d50362045404785230c5a25ec4e78c6f044a05bc142401383a60414009402183a601dc3ff8a6500d5004e11f84a502f60f62000c0010072004c0198081004200042e2803301ee004c04980d70d3e00ce0008039006500fe5008a2e8073044402f823c8067004c0d4802180c20002002c0c5041e1422000c005000200cc01080650082052c01e803f00b2051401c836f115205e40cf81c7032e0b3427c81870a1a142423f8443046e0fb420881850409010601e817111b900e6032814b007a06fc06e80c5059900ce000824d0042004c0b282b5012618c40a28803068a07e445e82390e5a0d2427180d2804303ac000c005045a01040198043023200e43ff882d109e000415089c11162008409681db066e0ce442d8609085e32240a040398ffe03e44164033800a00cc02c8039029601040ce81fb008604a463c87ff05a6033c0bf83d1041a07dc17082e5065a03bc54480ae808b2a5c40b4033802600cc020822d0026001401f802703f6010c3ff8817068a22f445880cf03b6026c0be80530379010e009800510de34740934033813220b2002c00500860134009801b0fd6052c0198045103900ce126801300361fac15a8093028a285405f88e305a2200c3cc81db03ba00cc10286eb02d620941ca876313b10136026800581d6001201ac32b0686047c5bf40058ffe010c0098057000a052c15a8879006a0f5c1e884d3041a07dc10382e501ea1eac0d682fb12e501660a5816d00d900162548129056a285405f8ce505a2077401a80010dca001422887110e4a03b407e4057802621ba021c01300ae010c00d87eb00ea20942f1803f045a026c52f405781d6010e021804d802601c2021c03f03a2178c0fd822d01421ffa009c04d002500a601e805680270174009804301120f440a5803d005200fc11681af041a11c4103819707b2020c02c81df044205c403c82cc80b301740a58013007e08b40d7808900860f44106820707b2020c159805900520464241883b082202cc169813503ba078438340898052004c043c203043101e616482cb06a101760448013010e017404a83d100520c241c381eb06d200fc11680790116089c10d89a902a101e611684150822090c103818500f10256014801306120862045c171035615c2043c0590026022c0448145042e021c0c1408b802600a4044803d045a07cc07f808b0ae206ac10186ac811713f410c408981d6004a043c075017a203a03cc1e7050e08aa02cc24d0027013402c80130ffe01bc416406d841608a202cc079011200a2009c059002601b2037c695102d01b64a4814b007e08b40d7806d02c6065c0c283d90cee20ec16581df08160d640a8406d807e11c4014806f035e239c03683d080f3004c0a587ff056a01e202cc7ff0026021c40b869500b220b2043c013029600fc11681af03de09241cf80b901620e32036ccc7093d01660a58029007e08b40d781ef055602e4119822b08ee051c02c820b040e19dc071808b131a104406580c903260622026c04d0051004e0148013009b0444021c06f005300a4026804280af05c40d58d0e8087010c3d5404d807a01b2021c029001a0184416402f82b603a40e74029805e010c01481c5001a03ac10b4029809a1e540a580290f3a011622885e11162076c0224029807e08b40d78795056a00a40e982d30f36033c02b404d849a052c0268087115e0b643f781db08a217840224087801a01f606880eb1039013601f822d035e08240e981db07b20b441598082808700bc3d587ff001a0ad4416807d009a2314021404d8f560034026407d8ffe0ad4017814b00f30104427800108a22314022c22d007e021a020c3d7006900be0208045049a017403c81c500fa076c05d805d045a00ba02ec309048a069c02e80290356105a03cc1c5061200f40a18095001a077c0d5807901f501f60e28209061200f41168205044e06ac0ef8095005e01f43f780d10fd60b4c18a8c78805f0f4401780a305ce0cec15a8116814703ac051402f908e0034625881d068a00ba04ac477097e031a022c041049a01140ed8095019a22c43ca40cd83b6299405dc07d0fde034416c4095805208b401f809503ca036402b409580ea28cc0664045845a00fc1048205029e01143ca879d00ea178422880950f4501160208205045a00fc0a781ab03be18241ca8209035e093400680bb0fde03442f0845101aa0b4c5938275008a196415c85270e6902ee00684fd08ee00f401f8075039a22bc068884701ce201a04ac5e30219010e0ce8209045a010a009c0130ffe055441640418026044c16b401380261ffc020809503b602ea04ac7ff14661ffc11681d5041206e41c382b5007e02540c6815b03be17ec4b98181027608ac3db81011205010603a88790986178c020884f000211445198120808301040ec4121898611d43c484a31582))) (q (q (ReplayFast.packedGroup 6 0x401e800b012e005c00a806500821ab40a281ab10062adc15b84d7000a00b426887590022207200ac001001a001c00b8097002a1fac38c881d0156017c18c81e30421005e003800d0016209419484c7002a049409540158002001c5fe8a5e802700640138007001e000400e80bf11c6175400984a90076051440182b7050600b4168871b03b6077450e86eb0e661d8c4ec8073002a0f1c4ed826d03350056003800d001e00741ca881d02ee02ac02f804f00960a8c0cd4013801a003c00e8007000202fc47180130baa0ca415a88b1005a07743ac8a1d0dbe1bac399873b0e1a03f40fe8015103a11440a28803006a1b5c18f82a306e209b200ac00d0002001c00e800f0eb20ca42ea83d7079224943b181451006005436b81c903ea14c4309817700a1004e00381450072200a008c3c7002d003e00180070125000e00680e5001e00040068003061207541c384a703be038403284a10cce2d74014836903d61fb401e8011030a069403f81e914de085412382a102920dda007c0010baa003c0098003013d004e000800d046a00fc00181d5070e232c0f581b5094e12845ae87ed075e0e540ef8469030a0f1c1ef8c71034a112c28e81b6801f0034000801d046a003c00885d50006120c45888af0046213c0aa810710f20f1c0d98952802300340038045001a001c000801d000607541c38033090600bc012809f03da209433a847903d6077c1c683c7038206140d2807f0fd622bc458802312a5000e006848301ca010c001801f010e080c0098011001a00042ea82a106fa06640c8803f075e114451583c70ace184c01086d680230074150837d033206445ff82b5116222bc0f0854d043a1ba439c86ff0dde036c02480110806053406a88470a3e106a00fc001001a010c00182a10baa120c11a837d109e06440cc8451145619442b386130c1a153436b8021081216c41e38231047600c433082b50ffd000e00680010baa010c2418037046a213c031881700061ffc01887190211000e00e8c7b116222bc00f80230e161c7c06d8003021d010e006800700020074019882d0bb200dc0438825078e114450f8925187e159c0218613084207d42ad80670aa9011651980df0fd5010e00384830066209436e873300021144026403f801a000401587ee8067001c0068001046a2072010c7370de6008449f8174804300741f1896d03c2240200ec1190019004600082a10baa2d5c63d80a911c100360088021001a049a008c01d004200cc00887bd01861e5434a8796806700dc00ec01d0f550086003802101261e6400380d71491009e003882c8043001c3cc8019000e00741018033103a034434f4019800e04f2008c00705ae007400c809300221bc200cc00700420b5c006801d04060fac01382db0066006406882d903c20b4c00085d50c5a196432e82b915221d344e78cd48067001c0e982130025009e00387eb004e01f44574021800e0b5c01b801d800e044a00cc007001a207200bc03f15d9001e0218007003a00cc0218019065a000400b81b901d601143ff40198002005c0dc819d0042003c4ce838b12060aa40cf80a70346006431385af12360e1c09f840f025e06fc0f882230376308c09b80ef004203ac000884f187621e2022c8af019e05f2021c033003a040c000801d024e0084019800f01d607ec42787ff102e17640948a15026a0fac43781e103ba041c3718879016a0f1c07a80468067007401980430002001c2ea862d03720084022807b062a014c1e38529187632b456389250b7615fc19682df03fe0e2c390829700b61c02029c0010fde2ff44034045800218b442787ff078e30ec56382df0b75010e019801d000218b4093804301d60004010884f0e321ffa021c001004203d461d80eb109d00ce021800101d6001c0194043808603ac43c4043803a04a407580430002175431687ab10de035c4268045144e1ad454884d902e614b427987090ead010e07584bf08ea027c25080cf008500be04f8218803b03ac0108055000e014c08a8153136e07ec02b8129000211442ea856705b6205c15b88bd0f560b441f5801d03ba04c43718059142621e4017886e80b300045c3811d097500be00087ab001e11d404e80b70f6e352401786d709da063c4ed405581d6014c02a812900ae1ffc2c080010042046445e8035116200740ee80590a3a017428f8c3f078e3534369870680bb00042ea88b103ba0ad422885670232003c43c812518ba21bc01680bf0eb21b5c36f831f054609b438680850b6603f202cc001003a11442ea856700420dcc5bf85550fe20a8c048826d010a03542d9848702b9015e010884e80ab014c0108129109e1eac00080210baa003c3ff825f10f2049402b881702c2015202bc0010baa097c43c82b508a2159c45e80f305a2285400e81dd10de1cd423a80b71a91015600080210baa097c43c812508a2159c1b982ff129201545bf821f0a3a0cac29880090eb6189c37e82a30109015600082b5031e06541a785c901e2046c0f0891080a703ac000802100aa1754094884f000e014c3ff405580020154010862d0baa04a4427808517221eac12d899e80ab03ac00080210c5a17541128129109e02145c8829b0546184c3068abb0e9e2f6a029c0010c5a08942288b910ca2159c309860d0546042c3a3404d878e092a022c48f02bd) (ReplayFast.packedGroup 3 0x7c00a84d901de00ba004c167065a0a84012803110f21ffc05281d7024a00ec4a48009004e2982003c0ad000d00060848000801f00b400740038006006a006c08d001900c6018800c80770684000402b800200ac006403999ca003a01ac4d10019007600e885a806700745b28000805f25bc0074029817e003a013c01d085d0096318800e804700743dd4021970e000200fc9d9001d00663178000802f017c006401582720032009c5d5000100461e38000800f000c007800d0002001400388e3017e006c40b869511661ffc1208169038601a40154007801a00c4056800500de1ffa002c0130032009c0068007001e)) (q (ReplayFast.packedGroup 2 0xddc1be864d0ca6059c00c8026800f00dc000c0050026001c44882a106fa059c01280030012003c3ff8115001a00ac008800104da205c1988022801f004c0028003000e2244150837d0012059c019860d0c26062c01c8029056a22c4457803b001e0774067801d004e1b6437580210e72213c0bb8035002e) (ReplayFast.packedGroup 0 0x1400382a1000600940008065007a004c00586ad0c12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479355 : (runProg 6 (evenMask 217) (s2479355,get4 s2479355 0) p2479355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h26 h28 h30 h33 h44 h56 h58 h59 h60 h62 h64 h84 h92 h94 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2479355 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4049,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z940 u3 3) u20 20),(R u37 Z1873 37),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z320 71),(R Z4151 u62 62),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1149 7),Z2112,(R u121 Z3040 121)⟩,⟨Z520,(R (R Z1468 u30 30) u157 157),Z2365,Z3386⟩,⟨(R u71 Z746 71),(R u94 Z1635 94),(R u121 Z2516 121),Z3920⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4069,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1008 84),(R u37 Z1910 37),Z2799⟩,⟨(R u71 Z363 71),(R u56 Z1197 56),(R Z2166 u122 122),(R u121 Z3150 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u94 Z1542 94),Z2385,Z3500⟩,⟨Z785,Z1732,Z2577,Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4102,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1056,(R u37 (R u7 Z1974 7) 37),(R Z2856 u120 120)⟩,⟨(R u65 Z415 65),(R u57 Z1253 57),Z2251,Z3258⟩,⟨(R Z598 u92 92),Z1564,Z2424,Z3651⟩,⟨Z811,Z1761,Z2641,(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z189,(R Z4129 u62 62),Z189,Z189⟩,(R (R Z1100 u30 30) u150 150),Z2055,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z473,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2290 37),Z3321⟩,⟨Z700,Z1590,Z2470,Z3810⟩,⟨(R u26 Z881 26),(R (R Z1840 u44 44) u164 164),(R u60 (R u56 Z2664 56) 60),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4054,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z948 84),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2753⟩,⟨⟨(R u71 Z330 71),Z4157,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1167 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨Z526,(R (R Z1472 u30 30) u157 157),Z2369,Z3413⟩,⟨Z754,(R u94 Z1647 94),(R u121 Z2529 121),Z3928⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4073,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1932 101),(R u56 Z2807 56)⟩,⟨(R u71 Z367 71),(R u84 Z1213 84),Z2170,(R u94 Z3200 94)⟩,⟨Z573,(R u94 (R Z1549 u90 90) 94),Z2394,Z3519⟩,⟨Z794,(R Z1737 u33 33),(R Z2591 u122 122),Z3955⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4107,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R Z1070 u69 69),(R u101 (R u71 Z2000 71) 101),(R u56 Z2872 56)⟩,⟨(R u65 Z427 65),(R u121 Z1279 121),Z2258,Z3262⟩,⟨Z628,Z1569,Z2434,Z3666⟩,⟨(R u1 Z823 1),(R (R Z1787 u3 3) u33 33),Z2645,(R (R Z3978 u14 14) u62 62)⟩⟩,⟨⟨⟨Z285,Z4133,Z285,Z285⟩,(R u94 Z1119 94),Z2064,(R u121 Z2938 121)⟩,⟨Z484,Z1378,(R u101 Z2317 101),Z3325⟩,⟨(R u7 Z714 7),Z1595,Z2482,Z3854⟩,⟨(R u84 Z891 84),Z1848,(R u84 Z2689 84),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,(R u101 Z1898 101),(R u56 Z2766 56)⟩,⟨(R u7 Z339 7),(R u71 Z1174 71),Z2144,(R u121 Z3132 121)⟩,⟨Z538,(R u94 Z1528 94),Z2373,Z3427⟩,⟨Z768,(R u101 (R u65 Z1703 65) 101),Z2557,(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1937 101),(R u56 Z2815 56)⟩,⟨Z386,(R Z1232 u120 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3227⟩,⟨Z579,Z1555,Z2408,Z3613⟩,⟨Z799,Z1752,Z2606,(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z180,Z4113,Z180,Z180⟩,(R Z1075 u69 69),(R u56 Z2028 56),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u26 Z443 26),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2267,Z3300⟩,⟨Z638,Z1579,Z2444,Z3743⟩,⟨(R u65 Z845 65),Z1813,(R u60 Z2649 60),Z4002⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4139,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u7 Z1135 7),(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨Z496,Z1387,Z2340,Z3352⟩,⟨(R u7 Z723 7),Z1603,Z2486,(R Z3898 u14 14)⟩,⟨(R u84 Z906 84),Z1857,(R u37 Z2706 37),Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4064,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1000 84),Z1905,Z2786⟩,⟨(R u7 Z343 7),Z1184,Z2154,(R u121 Z3142 121)⟩,⟨Z546,(R u94 Z1535 94),Z2377,Z3469⟩,⟨Z778,Z1726,(R (R Z2565 u58 58) u178 178),Z3945⟩⟩,⟨⟨⟨Z87,Z4090,Z87,Z87⟩,Z1028,(R u101 Z1941 101),Z2845⟩,⟨(R u1 Z395 1),(R u57 (R u26 Z1244 26) 57),Z2220,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z594,Z1559,Z2414,Z3641⟩,⟨Z803,Z1756,(R (R Z2618 u59 59) u179 179),(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4118,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1083,Z2033,(R u57 Z2925 57)⟩,⟨(R u26 Z460 26),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u37 Z2278 37),(R (R Z3316 u120 120) u124 124)⟩,⟨(R Z651 u69 69),Z1585,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3753⟩,⟨Z859,Z1822,(R u60 Z2655 60),Z4007⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4145 u62 62),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1143 7),(R u121 Z2100 121),(R u121 Z3036 121)⟩,⟨Z512,(R Z1391 u92 92),Z2358,Z3375⟩,⟨(R u71 Z739 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2493 57),Z3910⟩,⟨Z928,Z1867,(R Z2722 u181 181),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4050,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z944 84),(R u37 Z1875 37),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z321 71),Z4152,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1158 71),Z2117,(R u121 Z3041 121)⟩,⟨Z522,(R (R Z1469 u30 30) u157 157),Z2366,Z3388⟩,⟨(R u71 Z748 71),(R u94 Z1636 94),(R u121 Z2519 121),Z3922⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4070,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z1009 84),(R u37 Z1911 37),(R Z2802 u120 120)⟩,⟨(R u71 Z364 71),(R u56 Z1198 56),(R Z2167 u122 122),(R u94 Z3188 94)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u94 Z1546 94),Z2388,Z3501⟩,⟨Z788,(R Z1734 u33 33),Z2579,Z3952⟩⟩,⟨⟨⟨Z141,Z4103,Z141,Z141⟩,Z1060,(R u101 (R u71 Z1988 71) 101),(R Z2857 u120 120)⟩,⟨(R u65 Z418 65),(R u121 Z1274 121),Z2253,Z3259⟩,⟨Z599,Z1565,Z2427,Z3661⟩,⟨(R u1 Z814 1),Z1763,Z2642,(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z247,Z4130,Z247,Z247⟩,Z1106,(R Z2058 u120 120),(R u121 Z2935 121)⟩,⟨Z477,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2291 37),Z3322⟩,⟨(R u7 Z707 7),Z1591,Z2472,Z3813⟩,⟨(R u26 Z882 26),(R (R Z1842 u44 44) u164 164),Z2676,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4055,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z950 84),(R u101 Z1890 101),(R u56 Z2754 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4160 u62 62),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1169 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨Z529,(R u94 Z1474 94),Z2370,Z3415⟩,⟨Z758,(R Z1657 u92 92),(R u121 Z2532 121),Z3930⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4074,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1933 101),(R u56 Z2808 56)⟩,⟨(R u71 Z368 71),(R u84 Z1219 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u94 Z3204 94)⟩,⟨Z574,(R u94 (R Z1551 u90 90) 94),Z2401,Z3524⟩,⟨Z795,Z1749,(R Z2592 u122 122),(R Z3958 u62 62)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4108,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R Z1072 u69 69),Z2011,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u65 Z430 65),(R u121 Z1280 121),Z2260,Z3263⟩,⟨Z631,Z1571,Z2435,Z3670⟩,⟨(R u1 Z827 1),(R (R Z1788 u3 3) u33 33),Z2646,(R Z3979 u14 14)⟩⟩,⟨⟨⟨Z290,Z4134,Z290,Z290⟩,Z1125,(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨(R Z487 u90 90),Z1379,Z2325,Z3327⟩,⟨(R u7 Z719 7),Z1597,Z2483,Z3866⟩,⟨(R u84 Z894 84),Z1850,(R (R Z2694 u120 120) u124 124),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,(R u101 Z1899 101),(R u56 Z2769 56)⟩,⟨(R u7 Z340 7),(R u71 Z1175 71),Z2145,(R u121 Z3136 121)⟩,⟨Z540,(R u94 Z1529 94),Z2374,Z3430⟩,⟨Z775,(R u101 (R u65 Z1704 65) 101),Z2560,Z3941⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1938 101),Z2824⟩,⟨Z387,Z1235,Z2217,Z3231⟩,⟨Z581,Z1556,Z2409,Z3632⟩,⟨Z800,Z1753,Z2613,(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4114,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1076,Z2029,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R u26 Z450 26),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R Z2270 u124 124),Z3306⟩,⟨(R Z646 u69 69),Z1580,Z2450,Z3745⟩,⟨(R u65 Z849 65),Z1814,Z2650,Z4004⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4140,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1137 7),(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨Z499,(R Z1388 u92 92),(R (R Z2353 u14 14) u62 62),Z3353⟩,⟨(R u7 Z725 7),Z1606,Z2487,Z3902⟩,⟨Z909,Z1858,(R u37 Z2712 37),Z4040⟩⟩⟩,⟨⟨⟨⟨Z35,Z4066,Z35,Z35⟩,(R u84 Z1002 84),(R u37 Z1906 37),Z2788⟩,⟨(R u7 Z344 7),(R u56 Z1186 56),Z2158,(R u121 Z3143 121)⟩,⟨Z547,(R u94 Z1536 94),Z2379,Z3471⟩,⟨(R Z779 u14 14),Z1727,(R (R Z2567 u58 58) u178 178),Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4092,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1032,(R u37 (R u7 Z1962 7) 37),Z2850⟩,⟨(R u1 Z396 1),(R u57 (R u26 Z1245 26) 57),Z2221,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z595 u92 92),Z1560,Z2415,Z3644⟩,⟨Z804,Z1757,(R (R Z2619 u59 59) u179 179),(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z185,Z4120,Z185,Z185⟩,Z1089,Z2048,(R u57 Z2926 57)⟩,⟨(R Z462 u14 14),Z1341,(R u37 Z2281 37),Z3317⟩,⟨(R u94 Z690 94),Z1586,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3754⟩,⟨Z864,Z1830,(R u60 (R u56 Z2658 56) 60),Z4008⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4146,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1145 7),(R u121 Z2102 121),(R u121 Z3037 121)⟩,⟨(R Z514 u3 3),(R Z1392 u92 92),Z2359,Z3382⟩,⟨(R u71 Z740 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2497 57),Z3914⟩,⟨Z932,Z1868,(R u101 Z2729 101),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4052,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u84 Z945 84),(R u37 Z1880 37),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z327 71),Z4153,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1163 71),Z2126,Z3105⟩,⟨Z523,(R (R Z1470 u30 30) u157 157),Z2367,Z3390⟩,⟨(R u71 Z749 71),Z1641,(R u121 Z2523 121),Z3924⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4071,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1012 84),(R u37 Z1913 37),(R Z2803 u120 120)⟩,⟨(R u71 Z365 71),(R u56 Z1202 56),(R Z2168 u122 122),(R u94 Z3193 94)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u94 (R Z1547 u90 90) 94),Z2389,Z3505⟩,⟨Z790,(R Z1735 u33 33),(R Z2588 u122 122),Z3953⟩⟩,⟨⟨⟨Z156,Z4105,Z156,Z156⟩,Z1062,(R u101 (R u71 Z1997 71) 101),(R u56 Z2862 56)⟩,⟨(R u65 Z422 65),(R u121 Z1276 121),Z2254,Z3260⟩,⟨(R (R Z621 u5 5) u14 14),Z1566,Z2430,Z3663⟩,⟨(R u1 Z817 1),Z1765,Z2643,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4131,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u94 Z1107 94),(R Z2060 u120 120),(R u121 Z2936 121)⟩,⟨Z479,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3323⟩,⟨(R u7 Z710 7),Z1592,Z2475,Z3823⟩,⟨(R u26 Z884 26),(R (R Z1843 u44 44) u164 164),(R u84 Z2677 84),(R Z4015 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4056,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z952 84),(R u101 Z1891 101),(R u56 Z2757 56)⟩,⟨⟨Z334,Z4161,Z334,Z334⟩,(R u71 Z1171 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3123 57)⟩,⟨Z531,(R u94 Z1475 94),Z2371,Z3424⟩,⟨Z764,(R u101 (R u65 Z1692 65) 101),Z2541,(R Z3936 u62 62)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4077 u62 62),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1019 84),(R u101 Z1934 101),(R u56 Z2811 56)⟩,⟨(R u71 Z369 71),(R u84 Z1220 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3205 u122 122)⟩,⟨Z576,Z1553,Z2404,Z3609⟩,⟨Z796,Z1750,(R Z2593 u122 122),Z3959⟩⟩,⟨⟨⟨Z178,Z4109,Z178,Z178⟩,(R Z1073 u69 69),(R u56 Z2023 56),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨Z436,(R Z1282 u90 90),Z2262,Z3293⟩,⟨Z632,Z1572,Z2437,Z3691⟩,⟨(R u65 Z840 65),(R (R Z1791 u3 3) u33 33),Z2647,Z4000⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4135,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1129,(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨(R Z491 u90 90),Z1381,Z2329,Z3328⟩,⟨(R u7 Z720 7),Z1598,Z2484,Z3868⟩,⟨(R u84 Z902 84),Z1855,Z2700,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4060,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z997 84),(R u101 Z1901 101),(R Z2778 u62 62)⟩,⟨(R u7 Z341 7),Z1177,Z2150,(R u121 Z3137 121)⟩,⟨Z541,(R u94 Z1530 94),Z2375,Z3443⟩,⟨Z776,Z1712,(R (R Z2562 u58 58) u178 178),Z3943⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4086,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1023,(R u101 Z1939 101),Z2832⟩,⟨(R u1 Z389 1),(R u57 (R u26 Z1239 26) 57),Z2218,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z583,Z1557,Z2411,Z3633⟩,⟨Z801,Z1754,(R (R Z2615 u59 59) u179 179),(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z182,Z4115,Z182,Z182⟩,Z1077,(R u56 Z2030 56),(R u57 Z2923 57)⟩,⟨(R u26 Z454 26),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2274 u124 124),(R (R Z3311 u120 120) u124 124)⟩,⟨(R Z647 u69 69),Z1583,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3746⟩,⟨(R u65 Z853 65),Z1817,(R u60 (R u56 Z2652 56) 60),Z4005⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4141,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1139 7),(R u121 Z2093 121),(R u121 Z2944 121)⟩,⟨Z503,(R Z1389 u92 92),(R (R Z2354 u14 14) u62 62),Z3357⟩,⟨(R u71 Z733 71),Z1614,Z2488,Z3906⟩,⟨(R Z915 u90 90),Z1861,(R u37 Z2716 37),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4067,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1003 84),(R u37 Z1907 37),Z2796⟩,⟨(R Z360 u136 136),(R u56 Z1191 56),Z2161,(R u121 Z3144 121)⟩,⟨Z548,(R u94 Z1540 94),Z2382,Z3488⟩,⟨(R Z780 u14 14),Z1728,Z2568,Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4094,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1971 7) 37),(R Z2853 u120 120)⟩,⟨(R u1 Z398 1),(R u57 Z1248 57),Z2222,Z3247⟩,⟨(R Z596 u92 92),Z1562,Z2418,Z3645⟩,⟨Z805,Z1758,Z2626,(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4122,(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R Z1097 u30 30) u150 150),Z2050,(R u57 Z2927 57)⟩,⟨Z467,Z1352,(R u37 Z2284 37),Z3318⟩,⟨(R u94 Z694 94),Z1588,Z2466,Z3756⟩,⟨(R u26 Z869 26),Z1831,(R u56 Z2659 56),Z4009⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4147,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u7 Z1146 7),(R u121 Z2106 121),(R u121 Z3038 121)⟩,⟨(R Z515 u3 3),Z1393,Z2361,Z3384⟩,⟨(R u71 Z742 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2499 57),Z3916⟩,⟨Z935,Z1869,(R u101 Z2732 101),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4053,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z947 84),(R u37 Z1885 37),Z2748⟩,⟨⟨(R u71 Z328 71),(R Z4156 u62 62),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1165 71),Z2135,(R u57 Z3116 57)⟩,⟨Z525,(R (R Z1471 u30 30) u157 157),Z2368,Z3412⟩,⟨(R u71 Z751 71),(R u94 Z1646 94),(R u121 Z2525 121),Z3926⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4072,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1015 84),(R u37 Z1915 37),Z2806⟩,⟨(R u71 Z366 71),(R u84 Z1209 84),(R Z2169 u122 122),(R u94 Z3199 94)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u94 (R Z1548 u90 90) 94),Z2392,Z3506⟩,⟨Z791,(R Z1736 u33 33),(R Z2589 u122 122),Z3954⟩⟩,⟨⟨⟨Z159,Z4106,Z159,Z159⟩,Z1067,(R u101 (R u71 Z1999 71) 101),(R u56 Z2871 56)⟩,⟨(R u65 Z424 65),(R u121 Z1277 121),Z2256,Z3261⟩,⟨Z626,Z1568,Z2432,Z3665⟩,⟨(R u1 Z819 1),Z1773,Z2644,(R Z3975 u14 14)⟩⟩,⟨⟨⟨Z284,Z4132,Z284,Z284⟩,Z1118,(R Z2061 u120 120),(R u121 Z2937 121)⟩,⟨Z481,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2307 101),Z3324⟩,⟨(R u7 Z713 7),Z1594,Z2478,Z3825⟩,⟨(R Z887 u20 20),(R (R Z1844 u44 44) u164 164),(R u84 Z2683 84),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4057,(R u65 Z25 65),(R u65 Z25 65)⟩,Z958,(R u101 Z1892 101),(R u56 Z2765 56)⟩,⟨⟨(R u7 Z336 7),(R Z4167 u62 62),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1172 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3124 57)⟩,⟨Z535,Z1499,Z2372,Z3425⟩,⟨Z765,(R u101 (R u65 Z1698 65) 101),Z2548,Z3938⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4078,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1936 101),(R u56 Z2813 56)⟩,⟨(R u71 Z370 71),(R u84 Z1225 84),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3211⟩,⟨Z577,Z1554,Z2406,Z3610⟩,⟨Z797,Z1751,Z2594,(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4112 u62 62),(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1074 u69 69),(R u56 Z2025 56),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨Z440,(R u26 Z1296 26),Z2264,Z3294⟩,⟨Z637,Z1577,Z2439,Z3742⟩,⟨(R u65 Z843 65),Z1799,(R u56 Z2648 56),Z4001⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4138 u62 62),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1132 7),(R u57 Z2074 57),(R u121 Z2941 121)⟩,⟨Z493,Z1384,Z2330,Z3351⟩,⟨(R u7 Z722 7),Z1600,Z2485,Z3896⟩,⟨(R u84 Z903 84),Z1856,(R u37 Z2703 37),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4063 u62 62),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z999 84),(R u101 (R Z1904 u69 69) 101),Z2784⟩,⟨(R u7 Z342 7),Z1182,Z2152,(R u121 Z3138 121)⟩,⟨Z545,(R u94 Z1534 94),Z2376,Z3445⟩,⟨Z777,Z1723,(R (R Z2563 u58 58) u178 178),Z3944⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4088,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1025,(R u101 Z1940 101),Z2843⟩,⟨(R u1 Z392 1),(R u57 (R u26 Z1242 26) 57),Z2219,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z593 u92 92),Z1558,Z2412,Z3635⟩,⟨Z802,Z1755,(R (R Z2616 u59 59) u179 179),(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4116,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1082,(R u56 Z2031 56),(R u57 Z2924 57)⟩,⟨(R u26 Z456 26),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2276,(R (R Z3315 u120 120) u124 124)⟩,⟨(R Z649 u69 69),Z1584,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3752⟩,⟨(R u65 Z854 65),Z1818,(R u56 Z2653 56),Z4006⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4142,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1141 7),(R u121 Z2096 121),(R (R u121 Z2945 121) u122 122)⟩,⟨Z509,(R Z1390 u92 92),Z2356,Z3359⟩,⟨(R u71 Z736 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2490 57),Z3908⟩,⟨Z917,Z1866,(R u37 Z2719 37),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4068,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1006 84),(R u37 Z1908 37),Z2797⟩,⟨(R u71 Z361 71),Z1196,(R Z2164 u122 122),(R u121 Z3149 121)⟩,⟨Z557,(R u94 Z1541 94),Z2383,Z3491⟩,⟨(R Z782 u14 14),Z1729,Z2573,Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4100 u62 62),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1054,(R u37 (R u7 Z1973 7) 37),(R Z2855 u120 120)⟩,⟨(R u1 Z401 1),(R u57 Z1251 57),Z2250,Z3256⟩,⟨(R Z597 u92 92),Z1563,Z2420,Z3649⟩,⟨Z808,Z1760,Z2639,(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4128 u62 62),(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z1098 u30 30) u150 150),Z2052,(R u57 Z2928 57)⟩,⟨Z470,Z1358,(R u37 Z2287 37),Z3319⟩,⟨(R u94 Z697 94),Z1589,Z2467,Z3757⟩,⟨(R u26 Z873 26),(R (R Z1839 u44 44) u164 164),(R u60 Z2661 60),Z4010⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4148,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1148 7),(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨(R Z519 u3 3),Z1447,Z2362,Z3385⟩,⟨(R u71 Z745 71),(R u94 Z1634 94),(R u57 Z2503 57),Z3919⟩,⟨(R (R Z938 u3 3) u20 20),Z1870,(R u101 Z2734 101),(R Z4048 u62 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479355 ok2479355)
