import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2477830 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131954281152576) (lf 155653) (lf 155653)) (lf 128104984289447) (lf 981902380672499858) (lf 1085498367650955440)) (node (node (lf 385055) (lf 138554572243056) (lf 385055) (lf 385055)) (lf 106114751733905) (lf 69825498701915) (lf 69826438225983)) (node (lf 118209782161559) (lf 532528) (lf 61029808136231) (lf 3342667)) (node (lf 1008911880251736208) (lf 1794253) (lf 62129722662989) (lf 12886179904))) (node (node (node (lf 4630585349) (lf 15436636262) (lf 4630585349) (lf 4630585349)) (lf 15771984035) (lf 122610110881991) (lf 2007219)) (node (lf 3288473609) (lf 3422855189) (lf 140202699612319) (lf 3260675)) (node (lf 14564139161) (lf 55530236715013) (lf 57731273498697) (lf 3309933)) (node (lf 2751766533) (lf 14832771277) (lf 139104396091565) (lf 11274838056))) (node (node (node (lf 1368199) (lf 14362001487) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 1794139) (lf 8523800631)) (node (lf 10403094675) (lf 1107986675685277862) (lf 1859683) (lf 3227927)) (node (lf 121506572181645) (lf 12027736550504854511682) (lf 7047028777) (lf 1105987)) (node (lf 30239321546787) (lf 1958095) (lf 110620845065368920025317422) (lf 13423181896))) (node (node (node (lf 92919001391241) (lf 126458199326806) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446929) (lf 8389369933) (lf 2072701)) (node (lf 85772108734596) (lf 11946770586) (lf 486445941139456068) (lf 3211583)) (node (lf 15100797085) (lf 128107668906183) (lf 7449976939) (lf 105563317338136)) (node (lf 100617059360931) (lf 132505178579089) (lf 62129856946257) (lf 117659958689846)))) (node (node (node (node (lf 1106053) (lf 13423370312) (lf 1106053) (lf 1106053)) (lf 6789194545579406164104) (lf 6174687300) (lf 974931)) (node (lf 1187975) (lf 8855301943827497287824) (lf 69825364451415) (lf 572024230268092478)) (node (lf 6715326495144419672198) (lf 565315) (lf 4353927054535982366758) (lf 3342673)) (node (lf 3422855203) (lf 1794243) (lf 13429788193594314408012) (lf 1278031))) (node (node (node (lf 9463472261) (lf 16913031292) (lf 9463472261) (lf 9463472261)) (lf 130303739125901) (lf 8191327264458147414166) (lf 1859795)) (node (lf 9731940489) (lf 294932) (lf 1843297) (lf 3350935)) (node (lf 10671595675) (lf 125907840344261) (lf 62129454243881) (lf 3309935)) (node (lf 10773348921001831055364) (lf 13758931085) (lf 130307497500845) (lf 13892911144))) (node (node (node (lf 40134925950981) (lf 15301640271) (lf 40134925950981) (lf 40134925950981)) (lf 16040468655) (lf 14967087323) (lf 17114783975)) (node (lf 7748434236364146507923) (lf 1107986125593821334) (lf 7181492323) (lf 3178789)) (node (lf 4228112407) (lf 8486466157489704943750) (lf 132506789404873) (lf 1695879)) (node (lf 56628540153895) (lf 53331750395921) (lf 140203907735787) (lf 15033794656))) (node (node (node (lf 6198790635083801870468) (lf 125359358771296) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318524526761) (lf 139103053766813) (lf 8389607516)) (node (lf 30238650343447) (lf 69823350956087) (lf 128108474425541) (lf 3178821)) (node (lf 10537345169) (lf 7969930299079227113608) (lf 8255299691) (lf 10201194520)) (node (lf 8486285992611741450374) (lf 132506252353681) (lf 508967238281003088) (lf 131953610063926)))) (node (node (node (node (lf 1204359) (lf 1695939) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 6174572564) (lf 1007667)) (node (lf 1302663) (lf 417811) (lf 105785658223678075989245982) (lf 17114775774)) (node (lf 1677901844) (lf 1614019) (lf 9076870068535266394278) (lf 3211615)) (node (lf 11208532131) (lf 1679437) (lf 132507057873069) (lf 15302099044))) (node (node (node (lf 11074117765) (lf 13893173320) (lf 11074117765) (lf 11074117765)) (lf 1062946280693907596) (lf 9076798001593970114710) (lf 16980549861)) (node (lf 14026940553) (lf 279253416822489110) (lf 6510329936) (lf 3326217)) (node (lf 14698111123) (lf 1026932878649893058) (lf 7584161893) (lf 3219847)) (node (lf 95119098552453) (lf 1695823) (lf 62129856929895) (lf 126455112319016))) (node (node (node (lf 9740061028098951421956) (lf 16107044943) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 1071953480082866342) (lf 999920078253867162) (lf 16577781943)) (node (lf 172051) (lf 106115288604825) (lf 15772459235) (lf 3326245)) (node (lf 1302683) (lf 44535120453641) (lf 132506789388457) (lf 15436144742)) (node (lf 10846928735012546469922) (lf 62128917192721) (lf 140203907735727) (lf 16912842876))) (node (node (node (lf 95118293082253) (lf 139653010145376) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 139103053652125) (lf 16980541676)) (node (lf 47832447049751) (lf 69823216672799) (lf 9003074085041039229124) (lf 3227975)) (node (lf 15100780689) (lf 8560262142083443753096) (lf 16040943787) (lf 125354526933016)) (node (lf 26940786663433) (lf 712787) (lf 508966138500743216) (lf 13087801408)))) (node (node (node (node (lf 873787397950718084) (lf 15033983072) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611234467) (lf 531476438915366982) (lf 549504032302579762)) (node (lf 1695919) (lf 12282388643) (lf 123710025162911) (lf 3187075)) (node (lf 101715094462613) (lf 1613893) (lf 9076870067985174806694) (lf 3195235)) (node (lf 1351717) (lf 6241755205) (lf 139104396091621) (lf 17046929534))) (node (node (node (lf 13221798021) (lf 126457259802696) (lf 13221798021) (lf 13221798021)) (lf 3288719399) (lf 123709622395033) (lf 974935)) (node (lf 1204243) (lf 531458844581478422) (lf 15101321437) (lf 3260687)) (node (lf 14832345243) (lf 1630279) (lf 57731139051561) (lf 11275395112)) (node (lf 1026915284316102818) (lf 909391) (lf 62129856897071) (lf 12215222326))) (node (node (node (lf 110510650499205) (lf 17046683727) (lf 110510650499205) (lf 110510650499205)) (lf 62126769446959) (lf 8389369947) (lf 8389615707)) (node (lf 172037) (lf 105565532782744) (lf 15772442787) (lf 3309863)) (node (lf 14966579355) (lf 468418346611163144) (lf 1080992019110461608) (lf 10470227992)) (node (lf 127004935774371) (lf 123709085556937) (lf 140203773452463) (lf 13087719478))) (node (node (node (lf 112711552966797) (lf 139653278580836) (lf 112711552966797) (lf 112711552966797)) (lf 132503030833321) (lf 1135028616763637916) (lf 2089087)) (node (lf 100615582834835) (lf 1581121) (lf 9003074083391570215076) (lf 3195211)) (node (lf 15101075609) (lf 876635) (lf 62129722712165) (lf 139648178307096)) (node (lf 468396903785332744) (lf 5839151123) (lf 1085498367919587536) (lf 117660629778496))))) (node (node (node (node (node (lf 286725) (lf 138551351017536) (lf 286725) (lf 286725)) (lf 128105521160359) (lf 6241804309) (lf 1085497268139327664)) (node (node (lf 647199) (lf 139654083887216) (lf 647199) (lf 647199)) (lf 132504104607913) (lf 69825498701911) (lf 572024230805094494)) (node (lf 118208171532435) (lf 12953526449) (lf 4353927054535982596166) (lf 3178833)) (node (lf 1008911880117485712) (lf 1925325) (lf 68727060930637) (lf 1278019))) (node (node (node (lf 2483200005) (lf 16107044931) (lf 2483200005) (lf 2483200005)) (lf 1053937981860438178) (lf 122609976631447) (lf 2023651)) (node (lf 5435957257) (lf 409636) (lf 140202699579551) (lf 3285391)) (node (lf 7969822186296669536392) (lf 6778626117) (lf 57731273498665) (lf 3211631)) (node (lf 6778331173) (lf 15906513101) (lf 132507057627309) (lf 13087604776))) (node (node (node (lf 1630343) (lf 14362992726) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 6376104027) (lf 7986798679)) (node (lf 10403111059) (lf 1107986675685277846) (lf 6913040483) (lf 3277079)) (node (lf 990878240020267148) (lf 127008023060679) (lf 132506789404901) (lf 1597575)) (node (lf 56627600613411) (lf 1712209) (lf 110621361578709332567638062) (lf 1409103))) (node (node (node (lf 110511187435657) (lf 131955757547606) (lf 110511187435657) (lf 110511187435657)) (lf 11215908654132681310224) (lf 12839492374438441861196) (lf 68727732019293)) (node (lf 1237015) (lf 11946770586) (lf 486445941139456036) (lf 3244351)) (node (lf 12953313433) (lf 128106595147913) (lf 7315742819) (lf 10201096216)) (node (lf 127005875298467) (lf 132506252353737) (lf 62129856946225) (lf 123157516910646)))) (node (node (node (node (lf 1204357) (lf 647235) (lf 1204357) (lf 1204357)) (lf 8560118009301034123428) (lf 6174687252) (lf 974899)) (node (lf 1302673) (lf 1466419) (lf 69825364418591) (lf 572022031244836926)) (node (lf 7895918115861830975622) (lf 581699) (lf 4353927053985891008550) (lf 3178845)) (node (lf 6644080675) (lf 1925315) (lf 13429788191944845590604) (lf 1695900))) (node (node (node (lf 10000343173) (lf 17046683715) (lf 10000343173) (lf 10000343173)) (lf 792728653582860428) (lf 9076798002144061571222) (lf 1859763)) (node (lf 1187981) (lf 1499191) (lf 53332690051153) (lf 3178761)) (node (lf 10537361555) (lf 112713432342661) (lf 7047274569) (lf 3342703)) (node (lf 95119098552483) (lf 15906611405) (lf 139104127393965) (lf 117659019165736))) (node (node (node (lf 22541666230281) (lf 15302516836) (lf 22541666230281) (lf 22541666230281)) (lf 11745452199) (lf 14832853147) (lf 17114783959)) (node (lf 1220629) (lf 106115288719529) (lf 6913024035) (lf 3195173)) (node (lf 6375596055) (lf 1646665) (lf 132506789404841) (lf 14362402902)) (node (lf 30239724199971) (lf 62128917192777) (lf 132507192090799) (lf 15302230116))) (node (node (node (lf 7379382255801213173892) (lf 126458870415456) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106114751783085) (lf 139103322218701) (lf 68727664902236)) (node (lf 47832447000599) (lf 69823350956079) (lf 130307766132933) (lf 3227973)) (node (lf 12953297049) (lf 8560226109437932765320) (lf 16040960235) (lf 13892780056)) (node (lf 8486322024707295297670) (lf 8265082710607389065360) (lf 508967238281003056) (lf 138550679928886)))) (node (node (node (node (lf 1335431) (lf 14362001475) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 1761367) (lf 811091)) (node (lf 1433735) (lf 3691405347) (lf 123710025195735) (lf 17114710238)) (node (lf 13745371906056) (lf 1630403) (lf 8781695141208057757862) (lf 3244383)) (node (lf 11476983971) (lf 5436448837) (lf 139104127639781) (lf 15436316774))) (node (node (node (lf 13221601413) (lf 117661166649416) (lf 13221601413) (lf 13221601413)) (lf 1062944631225090188) (lf 123709622509769) (lf 2023543)) (node (lf 1450129) (lf 531458844581576742) (lf 6510313552) (lf 3162383)) (node (lf 981871590655615122) (lf 918844288368394372) (lf 62129454227497) (lf 3277179)) (node (lf 125905692598437) (lf 663631) (lf 69826572574827) (lf 131952670539816))) (node (node (node (lf 9740205143287027277828) (lf 16107823216) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 1450033) (lf 1810525) (lf 16577650871)) (node (lf 1677893637) (lf 105565532897448) (lf 15369789603) (lf 3211559)) (node (lf 1302679) (lf 44535120437257) (lf 128108474212521) (lf 16107233392)) (node (lf 10847144907794660253730) (lf 101553310987325458780586000) (lf 140203773485287) (lf 17047060606))) (node (node (node (lf 112711552868493) (lf 126459138850916) (lf 112711552868493) (lf 112711552868493)) (lf 132504104607919) (lf 1135030266232520908) (lf 16980541660)) (node (lf 10256632915856673923090) (lf 11732417495893667069982) (lf 9003074085041039229092) (lf 3260743)) (node (lf 15101075613) (lf 647245) (lf 15772442795) (lf 126454038577176)) (node (lf 26940786647049) (lf 745555) (lf 132507192107217) (lf 109964048269376)))) (node (node (node (node (lf 1089541) (lf 15301640259) (lf 1089541) (lf 1089541)) (lf 15772000427) (lf 531476438915366934) (lf 2023669)) (node (lf 927837191354318982) (lf 12282388627) (lf 140202833862815) (lf 3195139)) (node (lf 119307280507029) (lf 5167980613) (lf 1908841) (lf 3178861)) (node (lf 2751766563) (lf 7315497029) (lf 132507057823949) (lf 11544100904))) (node (node (node (lf 7231862348606289805445) (lf 131954818023496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228259887) (lf 123159866687688) (lf 974903)) (node (lf 1543675923) (lf 100617327796375) (lf 15101305049) (lf 3293455)) (node (lf 121506572230805) (lf 56630687899719) (lf 7584161865) (lf 1409159)) (node (lf 1026913085091496068) (lf 1712335) (lf 69826572574767) (lf 12886310976))) (node (node (node (lf 92919001325701) (lf 17047347326) (lf 92919001325701) (lf 92919001325701)) (lf 35737416572945) (lf 6510321741) (lf 8523833451)) (node (lf 86321931657363) (lf 1458346) (lf 1876069) (lf 3195179)) (node (lf 14966579351) (lf 468418346611146760) (lf 1049465172316979368) (lf 92369177608216)) (node (lf 100617059377319) (lf 132505178579145) (lf 8855513644349823500462) (lf 109963377180726))) (node (node (node (lf 918820095555379332) (lf 131956831289446) (lf 918820095555379332) (lf 918820095555379332)) (lf 106114751766673) (lf 1135030266232406172) (lf 69827243663455)) (node (lf 118207768879251) (lf 4362584112) (lf 9003074085041038983332) (lf 3244363)) (node (lf 15101075601) (lf 12175328519692063703106) (lf 68727060930667) (lf 11275567144)) (node (lf 468400752277372936) (lf 14698602707) (lf 1085498367919587504) (lf 123158187999296))))) (node (node (node (node (node (lf 286739) (lf 139650862661696) (lf 286739) (lf 286739)) (lf 128105521160357) (lf 5570600981) (lf 1007735)) (node (node (lf 647215) (lf 139654889193596) (lf 647215) (lf 647215)) (lf 132503030800529) (lf 53332690001951) (lf 572024230805094462)) (node (lf 118209782145171) (lf 12953518256) (lf 4353927054535982596134) (lf 3211601)) (node (lf 1335331) (lf 1794255) (lf 68726792429645) (lf 1597596))) (node (node (node (lf 4630683653) (lf 16107724912) (lf 4630683653) (lf 4630683653)) (lf 97318390292645) (lf 122609976533143) (lf 2023635)) (node (lf 5436219409) (lf 409620) (lf 8265145767599913156766) (lf 3293443)) (node (lf 1269787) (lf 6778560517) (lf 7584161895) (lf 3244399)) (node (lf 55528088969221) (lf 14832738501) (lf 139104127590605) (lf 109962437656616))) (node (node (node (lf 1122313) (lf 15033172047) (lf 1122313) (lf 1122313)) (lf 11879702699) (lf 8255168603) (lf 7986798647)) (node (lf 12013723795) (lf 9076626847213796245654) (lf 7181475939) (lf 3326231)) (node (lf 2080595991) (lf 7896134315035445444742) (lf 128108608659657) (lf 13422878792)) (node (lf 30239724216359) (lf 53331750395977) (lf 110621361574202983892762670) (lf 1695916))) (node (node (node (lf 110512261177481) (lf 138552827412566) (lf 110512261177481) (lf 110512261177481)) (lf 11216124826914795094032) (lf 139103322218715) (lf 68727664902236)) (node (lf 17044108140563) (lf 35738356211759) (lf 468429893160960036) (lf 3277119)) (node (lf 15100797081) (lf 128107668906181) (lf 7315742763) (lf 13087473688)) (node (lf 127005875364007) (lf 123709085524113) (lf 62129856716849) (lf 125356540198966)))) (node (node (node (node (lf 1335429) (lf 1695811) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 5503483924) (lf 1007715)) (node (lf 1433745) (lf 450611) (lf 105784551419033653416149022) (lf 140204243271902)) (node (lf 1253401) (lf 680003) (lf 131407143297191) (lf 3244381)) (node (lf 6644097059) (lf 1925339) (lf 132507057873125) (lf 14362574934))) (node (node (node (lf 11074084997) (lf 17047249022) (lf 11074084997) (lf 11074084997)) (lf 1062946280693907620) (lf 9076770979996205891734) (lf 1728691)) (node (lf 14026940557) (lf 34638307680279) (lf 53332622934096) (lf 3211529)) (node (lf 14698127515) (lf 125907571875973) (lf 7047274537) (lf 3252619)) (node (lf 125905424130211) (lf 14832738445) (lf 8855504637150434525356) (lf 123156577386536))) (node (node (node (lf 40134926016521) (lf 15435874383) (lf 40134926016521) (lf 40134926016521)) (lf 16040452267) (lf 14967070875) (lf 17114783927)) (node (lf 1677893651) (lf 106115288719513) (lf 106993846205060452603936802) (lf 3227941)) (node (lf 6375858207) (lf 44535120453701) (lf 128108608430249) (lf 15033491552)) (node (lf 56628540137507) (lf 53331750363153) (lf 140203907735783) (lf 15436447846))) (node (node (node (lf 86321394720901) (lf 131956428636256) (lf 86321394720901) (lf 86321394720901)) (lf 132503030849709) (lf 123709890863261) (lf 8389492828)) (node (lf 30238650327059) (lf 69823350956063) (lf 134705812644037) (lf 3342661)) (node (lf 15100780697) (lf 8560262138234951729288) (lf 15906726115) (lf 117657945423896)) (node (lf 1384489) (lf 8855446076609906966672) (lf 508967238280806448) (lf 139650191573046)))) (node (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (lf 163834346455083) (lf 47834326425623) (lf 811059)) (node (lf 1433759) (lf 3691405331) (lf 140202833862875) (lf 140204243271902)) (node (lf 1677901832) (lf 1728707) (lf 9076843046387410583718) (lf 3277151)) (node (lf 12013854883) (lf 6241787981) (lf 130307900350637) (lf 16107405424))) (node (node (node (lf 11074183301) (lf 123158724870216) (lf 11074183301) (lf 11074183301)) (lf 1062946280693858444) (lf 123709622509721) (lf 1040503)) (node (lf 1712273) (lf 531458844581576726) (lf 123710025212121) (lf 3211535)) (node (lf 10537361557) (lf 1026930679425286276) (lf 7047258185) (lf 10201653272)) (node (lf 125905424130181) (lf 647239) (lf 62129856929839) (lf 138549740404776))) (node (node (node (lf 9740205152083120300036) (lf 16912449615) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 35737416622121) (lf 6510321755) (lf 8523849851)) (node (lf 1677893637) (lf 105565532897432) (lf 15772475619) (lf 3227943)) (node (lf 1826975) (lf 468418346611163204) (lf 132506789159081) (lf 16912539772)) (node (lf 96218610196643) (lf 101553901283135817486237712) (lf 131407411994799) (lf 105565330604086))) (node (node (node (lf 95118293049477) (lf 131956697071716) (lf 95118293049477) (lf 95118293049477)) (lf 106114751766697) (lf 1008927827197264028) (lf 16980476124)) (node (lf 10256777031044749778962) (lf 11732696719620923834398) (lf 8707908163813707907236) (lf 3342663)) (node (lf 12953264273) (lf 745551) (lf 1071986469458690218) (lf 131951596797976)) (node (lf 216195324652584968) (lf 679955) (lf 132507192107185) (lf 12885549120)))) (node (node (node (node (lf 1409359877) (lf 15302418532) (lf 1409359877) (lf 1409359877)) (lf 11745452195) (lf 531472590289027094) (lf 2007267)) (node (lf 1187857) (lf 1466531) (lf 140202699612375) (lf 3227907)) (node (lf 14563877015) (lf 6778593349) (lf 62129454243941) (lf 3195245)) (node (lf 55528088969251) (lf 7315628109) (lf 132507057823917) (lf 100066832859176))) (node (node (node (lf 1122439) (lf 138551887888456) (lf 1122439) (lf 1122439)) (lf 7449485359) (lf 123159866687640) (lf 8523800679)) (node (lf 3422740499) (lf 135801968320663) (lf 15101305041) (lf 3326223)) (node (lf 121506572230797) (lf 12027664488512367419458) (lf 7584161833) (lf 12214919222)) (node (lf 1026915284316102788) (lf 1695943) (lf 69826438324327) (lf 1409091))) (node (node (node (lf 110511187370117) (lf 123159664394326) (lf 110511187370117) (lf 110511187370117)) (lf 62126769446953) (lf 8389402717) (lf 8523833435)) (node (lf 86321931657349) (lf 1458330) (lf 55531981545509) (lf 3178801)) (node (lf 10671595673) (lf 114912455614661) (lf 1080992019110232232) (lf 11543969816)) (node (lf 127005338443943) (lf 114912724066449) (lf 9372026984762365821102) (lf 12214460470))) (node (node (node (lf 253969) (lf 138553901154406) (lf 253969) (lf 253969)) (lf 132504104607917) (lf 1826911) (lf 69827243663423)) (node (lf 100615985504407) (lf 532542) (lf 1892455) (lf 3260747)) (node (lf 1008893188419813520) (lf 1695949) (lf 68726792478821) (lf 1409180)) (node (lf 468400752277356552) (lf 14430134419) (lf 8892402629997261095088) (lf 125357211287616))))) (node (node (node (node (node (lf 1161964990027153412) (lf 13422362691) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 128105521160329) (lf 6241689621) (lf 974947)) (node (lf 1216014783430770704) (lf 132504104607889) (lf 69825498701855) (lf 572024230804963390)) (node (lf 118209782210711) (lf 1597507) (lf 4353900032388126785574) (lf 3244369)) (node (lf 2617548835) (lf 1925327) (lf 13429734148749317144652) (lf 13423050824))) (node (node (node (lf 4630814725) (lf 16912449603) (lf 4630814725) (lf 4630814725)) (lf 130303739125925) (lf 9076798002144061571270) (lf 2023603)) (node (lf 360314359609655304) (lf 3355738132) (lf 9371954918371161129118) (lf 3326211)) (node (lf 155037179559963) (lf 97926681079912863791333380) (lf 62129454243913) (lf 3285391)) (node (lf 6778298373) (lf 15906480325) (lf 139104127590573) (lf 11274936360))) (node (node (node (lf 22541666164741) (lf 15034081376) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 4501428942933745877018) (lf 7986667575)) (node (lf 14161240211) (lf 1107986675685179542) (lf 6778806307) (lf 3195163)) (node (lf 6375596059) (lf 8486430125394151096454) (lf 128108608659625) (lf 1105999)) (node (lf 56628003282983) (lf 62128917192781) (lf 132507192090855) (lf 14362706006))) (node (node (node (lf 110512261243017) (lf 139652339056726) (lf 110512261243017) (lf 110512261243017)) (lf 11216124835161333678096) (lf 123709890977949) (lf 8389607532)) (node (lf 30238247673875) (lf 35738356211743) (lf 486445941139210276) (lf 3350935)) (node (lf 15101075615) (lf 8560262142083443769540) (lf 7449960547) (lf 109961363914776)) (node (lf 6715398561535624495238) (lf 132505178546321) (lf 62129722499121) (lf 126456051843126)))) (node (node (node (node (lf 1597573) (lf 1597519) (lf 1597573) (lf 1597573)) (lf 8560118005452542083208) (lf 50583038361620) (lf 1007699)) (node (lf 1695889) (lf 417827) (lf 105785658228184424664121374) (lf 17114775790)) (node (lf 13745439023113) (lf 811075) (lf 9076870068535266394310) (lf 3277149)) (node (lf 3615787041520735256611) (lf 1053962173398220994) (lf 139104396091627) (lf 15033663584))) (node (node (node (lf 13221568645) (lf 13422420040) (lf 13221568645) (lf 13221568645)) (lf 8707655931444491223180) (lf 9076798002144061472918) (lf 1108019663920054450)) (node (lf 1187977) (lf 34638307581975) (lf 6510329948) (lf 3227913)) (node (lf 10671579283) (lf 125907840311429) (lf 57731273269289) (lf 3187075)) (node (lf 125905692565667) (lf 8707854109071898083468) (lf 1957999) (lf 125355600674856))) (node (node (node (lf 40134926082057) (lf 15436734566) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 14698569883) (lf 16577781975)) (node (lf 1677893651) (lf 101717107875993) (lf 15504023779) (lf 3260709)) (node (lf 423372451913875478) (lf 40136939708425) (lf 132506789388489) (lf 15301927012)) (node (lf 56628540203047) (lf 62127843385361) (lf 132507192058031) (lf 16107536496))) (node (node (node (lf 95117487743109) (lf 138553498501216) (lf 95117487743109) (lf 95117487743109)) (lf 106114751783081) (lf 139103322218653) (lf 139104597410012)) (node (lf 47832446984211) (lf 69823216672815) (lf 130307497435301) (lf 3211591)) (node (lf 12953297041) (lf 8560262142083443769480) (lf 15906726059) (lf 123155503644696)) (node (lf 26940786663461) (lf 1728595) (lf 508967238012370992) (lf 12885450816)))) (node (node (node (node (lf 1597603) (lf 15033172035) (lf 1597603) (lf 1597603)) (lf 11745468587) (lf 52232641372183) (lf 679987)) (node (lf 1695903) (lf 1499315) (lf 140202833862871) (lf 3162371)) (node (lf 1677885448) (lf 1859779) (lf 9076870068535266164902) (lf 3318163)) (node (lf 8338730055520019054755) (lf 7315529805) (lf 139104127639725) (lf 16912711804))) (node (node (node (lf 13221666949) (lf 125357748158536) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 119311441666201) (lf 974951)) (node (lf 14027202705) (lf 531454995955236886) (lf 123710025212113) (lf 3244303)) (node (lf 10537361549) (lf 1026932878448541828) (lf 7047258153) (lf 1278087)) (node (lf 125905692565637) (lf 778319) (lf 69826572574823) (lf 139649252048936))) (node (node (node (lf 92918464454789) (lf 16913129596) (lf 92918464454789) (lf 92918464454789)) (lf 62125695688745) (lf 68725987057755) (lf 8389615723)) (node (lf 204821) (lf 101717040758936) (lf 15504007331) (lf 3260711)) (node (lf 10671579287) (lf 468414498119122952) (lf 1080992019110461640) (lf 17046757502)) (node (lf 100616656707747) (lf 101553901350691461298487312) (lf 140203773485231) (lf 12214362166))) (node (node (node (lf 112710479093893) (lf 138553766936676) (lf 112710479093893) (lf 112710479093893)) (lf 97318390276241) (lf 1135030266232520860) (lf 139104597410012)) (node (lf 10256777044239291965458) (lf 11732696719070564040734) (lf 9003056068993060733092) (lf 3162443)) (node (lf 15100747921) (lf 876623) (lf 1941613) (lf 138548666662936)) (node (lf 468400752277372964) (lf 6107619411) (lf 132507192074417) (lf 13893107776)))) (node (node (node (node (lf 2483101701) (lf 15435874371) (lf 2483101701) (lf 2483101701)) (lf 15772016811) (lf 531476438915268630) (lf 2007251)) (node (lf 5435957261) (lf 1466515) (lf 122610245099679) (lf 3252619)) (node (lf 119307280507017) (lf 4899512325) (lf 7047274597) (lf 3244397)) (node (lf 6778298403) (lf 14027432133) (lf 139104396091597) (lf 105564391079976))) (node (node (node (lf 1237127) (lf 139651399532616) (lf 1237127) (lf 1237127)) (lf 4228243495) (lf 123159866572952) (lf 8523800663)) (node (lf 3025491222364862709779) (lf 828762948696850582) (lf 1013431976714764496) (lf 3211543)) (node (lf 14832345229) (lf 12027736546106405347394) (lf 62129453998121) (lf 12886007872)) (node (lf 1368103) (lf 1827023) (lf 69826438291503) (lf 1597612))) (node (node (node (lf 110512261111941) (lf 125358687682646) (lf 110512261111941) (lf 110512261111941)) (lf 62125695639569) (lf 68725987057741) (lf 13946306041455445885018)) (node (lf 85772108734610) (lf 1392794) (lf 59930162274341) (lf 3326257)) (node (lf 12953313437) (lf 128106595147973) (lf 1925227) (lf 100065759117336)) (node (lf 127005875314855) (lf 132506252353741) (lf 1974385) (lf 13893025846))) (node (node (node (lf 647185) (lf 139653412798566) (lf 647185) (lf 647185)) (lf 132503030833297) (lf 53332690034775) (lf 69827243532351)) (node (lf 118208171548823) (lf 4362584112) (lf 61029808365639) (lf 3293515)) (node (lf 1008911880251736216) (lf 1679555) (lf 68727060930661) (lf 12215091254)) (node (lf 128104447402149) (lf 14698569875) (lf 1085498367919390896) (lf 126456722931776))))))
set_option maxRecDepth 524288 in
private def p2477830 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa345214a458c1e1992521c66d1456137c1514a3f88a606cc27d8319074a102423983ef0896112451f4a418c2610142724a3f8e7e1fc40d984fb06320cb4204892907e20b843fc8219086e192c00c80fb085528f62bb84530cd928ee2bb84fa89eb06cc26784f49473286c4024a3788a6286a496c2c3058203f44964a3583b60b02519c16b02f211da518c5250a7620e24d7c635135d28be071841a945b18b421548d38c9e0d0c267850f085e16bc46948cb8f46232c3bd45f78bee150429587b08bef17dc3d2490187820efc34942818502240244fc383113d28ae3348a298c1e102227dc4fb0c3a13d2513c3f1083928961bf838908e5288e1e585f0944307742ec8510943f252c151447b93be1f8a23bc47b070211da4c6c05f1319287630582a4943719543344a19899e280250bc45313a928562298a1381ae2752508c94b0549088e2b88222941f06ac10c822a92e3186c30e897087ef0fdc23f8418941b19543434a0b8c4205a449f4a098e5e1a5c00346eb8e5a1baa503c3190811281622e85f107960e4c4b54a0381ce044a357c72d0d5d280632485cd0a1d27fe30d89fd8b3e19ba4fdc2cb120927e6216842f07f6129a4fbc275060927564ea82a493eb1c041bd49f3834614cc0fe49f1851a0ada4f7c3cd06b127b6314851893d7035c08b49e980ce0db24f3c527063e27942838503039a16c445049e58992132c45049e388ba102a4f0c60f0815277e14682a293bb03a4073869e93b7068c45249bf863a26fa4ecc3cb06b5275e15389d58c2e102a4e9c0eb0c8e0ad24e8c33b0a0d273e13d826b013522661318899010d1ad635a8086939b130c28149cb8b56268a4e4c1df0581271e1f8840a938b150c27949c3879612ca4e0c63b0fd91bee37d837a937f130c27049bd820210b24ddc1bf03ed26e62728613081926de18e88e4936b0c7420849b382020b0a4d8c04f022d26be31b887e935b040416782c29357035c20649a981ae0a9a4d3c2830c0526962aa86028dfb075c16046a386f61a8c37e49a380f208d24d0c04f0225228e31884d1114619ba4cfc32d09ed26762f783550b5e0ce428c499b843608ca4ccc1b5041e13cc27b83a7005e0cca464c1651191265e29f83cb06b12656267864f0686151428a48b38c8a22ca4c9c4e30c1a199a4c8c523039207da4c7c0d7055106f614b82dc837306e400681bc81830304225813285ef021c17b86e58d721c9c372498d836a083a4c5c155131302cc04d49878b9226162c785f89307171c26a850e9303124c4bfc3fb084d25f607e809a92f70a3415a497985d21a1a4bbc271013525d632a866492e7032c453497183be14524b7c28704e6026a4b6c0b30492026a4b5c6650c1e196432b840b08120dec06c86f7864e1bdc39786e88d331a6437b837a92d304041a1842c92cf16dc241868892cb130c27149638e621a6a4b0c26107a217c24afc3490a9a0d124aec6550ccd060e2b585dd049a0b6a0bfc17f0116060a4adc0a105fd25662b0856709c1255e0ac844d094d25561f8841a92a70d5c05183548d17035c054c2a500d7185c2064029841608341678029015201aa344c68b0c0a1a224a8c60b0c221a1a4a7c5d104e218024a6c16b02da1fea4a5c6110cd124fe49f8949842e0b6a4a3c2170135251637c837a92871ff42cc88009283125c3258690927f0b7449ec129013524ee22e841092730a5c46246a986f61aa4380493789061a1a49ac15105b924ce30d8672926308440c88212925f1174259492d83b6026a495c2790366084a494c29f053a0062493c1ad041d24962d384f2924715dc490c4530cdd247e13c85a10c0524760ef820e92371734347491985ba188433949178d861bce39386f2922b0d0c327842c9227143434a491183ae0a64162490f8c9a1a3a486c01912170c44189836c921318ec483c28d056524160ed82c7857e189c163490383ae0a6415f490184de026a47fc5a10ce123f61b7836d073e0cda47dc3e30c0523e6325842a91ef0d0c28a46c78e621b1a47ac53109c923ce479827504f22002479c7bb05061f3a478c6310b4e19c2477c1b30aa60832476c1b304111b6e39886da91d70b4413a820891d30f8c1b748e78986147c27248e587e21032471c7a5106e154441d46d78e4e1b5a470c1590265237e2dc85b111bb021c1bd86b50e621be246dc2e905f5236626785470a21235e0ab80c30211235624184ae91a711f434148d18aee19c2467c1c90a0923362ce827f046a02b430148cb88da119c1c748c982ee026a2fbc52d107117d612985f70bea07dc0cc84f2918f021c02a86b30e5e1aaa462c12905b9230e32285050c2a0ada460c071046922fe37a86bd810e1aa435e48bd83320a8a45dc19303d522e62018618916f059c0bd809a8cd715dc33548b588ba19a2459c1c90565224e322889291630a140308210915f193434848ad83460a8a455c61b0d211a7e00380870d361cc435a469d800e1a7c34e48a984a60832453c28d0549229614682a691471194235838e9143001c1bd869d0e5a1bea44fc38d08f1227600386a90d4d226e043826511331acc39786dc912f05c40b0809a912b152c0ef821087170e2c00c48938392141430a82b29123073c2dc8504911f03c424282e7111b106c30b82b491172224439852510e92226298851f10f5221e3f285310fd1) (q (ReplayFast.packedGroup 6 0xd1a09dc24d0445030609d80c092af0efc4ab48d7807e235a552c4c30a092a8e218884295431d6454fc28d14492a7632783430a1d2a6e1f880eb083527a61a189e88d731ae40434963800e258c35f470188ba1c0254cc64d0d292a5e148828f03421a72372c6850bd6095c3724a9587ea1862372c6830bd6053412f82f38dca0bca50ec0d714392a4e07582b69523188c30d84f884a30774128469b8d36001a547c05704112a3632a8a82951716dc3424a898a6e14f443a4a878b5e1412542c47d0d292a0e22e86649503188416d4a7f863a0d5253ec31d09cd29ee22e89d694f318542714a7180ce1fca34bc00703521a5c39786c89227244c1644a6589c618541534a59892e0f8c21984be948b29144f14a0582560b72465c45d14351be613f826d013511e610c82da860711f4343426b86f6170437c87310e4501c603887bb08a62964537875c80e301c44658a7108f2198423b826b04f628140b3830314c929de3298107058522de224869088f328dc3308a0508ee0a5c225847907560eb41188217116e29d601f80410eae19341644a738ba217fa538c8cb0f0129ae080842894cb026c52dc297007e010415f4a43852e291a49fc297127d28ce3ad81a30ee1289606b82a48e03278c30786650b0615ec38049e781ae275a494c1a310e9232e0388297113f04e416e46a78b3a13ea038c6a70efa1a9c3dd817300e11aa61f986188d4f114c3538a7108a61a9c3548071125205cc3308a050eb21e1c39b80d713ae102c0cc860f0cca15dc44f879504fa08b410b88b6913f114c06b89d70332104418c831d0f2215dc27d831b08160fcc1fa87890f061984502889f0c7615ec38088cb0a8e1e4c4f3834f13d524a6353845314de1d82353c66114661a9a380c9d7081606840cd83f507e62282244c48b09122372353c07102da1e02239ca41081101c635484530cc2289423980710f721f243e08a430f961c0421f875d01ae22944f1841103320fbc30783f1063219943e3857709f624a43258a5b0f36013c4d086a701c61f3c2168339132d296e3e0873b0aa2151c3e783470796109c23e84ac92531f243dc875d01ae104418c863b114a06643e08a430f96278c30786650aee13ec1f983f50c261f4c494813d0f3524a628d831b0f861ef42a885470f9e1f344f385b70a0a0d3c34282af02251c063308a330f751a9e2a0857714861f2c31d87c30f7a22944f18411033206840cd861307ea0fcc18c831b000e13ec35385430dce1f3438081c90a0a15841bd46f78b9a17ea253c6950b5e17a21a6c4ad069a10620a0c15f0135040e325869480e31aa4038866108e6040c21f8141007e010c048874d0e6a035c4f183ef07e21d2c214842d0892192c25341418cc211dc0b78a6482072964038c6a908a61cfc3ea87f30ff61bdc3b080d7114a278c0cc83ef0c1e0fc433287f90aee01c4081879f027b013c4f54103938623ca038c66108ee11cc5128141046a08b4038813d00ea085c10c89290032026c08180c88def1fec22986f712d7270c40046f78cc211dc39f84730dee09fc136815d01351bde330847708a61cfc2398a430ffa167437b49478b3a06cc27d46f7827e05a40ae894704611aa64b58a5b0dee2964229817314d61d643ca87830f121dec06b89d7081606840cd860f07ea0fcc00386650d4e15ec2c186a894d71d643ca80d713ae102c20881990c1e0c6433285770afe29ac3c84a718ebe29be06b8a1094db035c3bc4a6b8aa613ea103c20706d110be50d885a885310a4312842e8d971cc43654a678c9e0d0c2174a0586fa0e1423c46f792d6296c1a5845314d628143de87c30f721f3c3ae80d7114a102c208860f07e6009c33284df0af6160c37b837a947f035c2054a058cc211cc23b834b08a629b40af8a3f04a609d41358a05013528fe536834b08a6299c39a8a6f0e72035c4f58a0503e6275a502c7470e821d343a987350e72035c29e89d708161044013819b07ea1cf45218a3f140929be01e80410e7a23bc521874e94db19840b7847694d71984519896a94d30bd4372c6e5010d1ae639386b894b7114c3308a5b08ee29645358a69007a05bc5334a6b8f721d7406b88a50332102c208860f063219942bb84df0f96153c27d4a6994b6296413e8a6905ae0c12534c66108ee05bc13e84530aaa299c0208735041a035c0cc89d694cf1984532c47708e604e40af809b0cd7085c16f414188a6032c0a089d708160664307866b0469270631a89c094c7068c3e54a61851a22ca52fc3c306720daa225c44b05b911ce1be838508e5297631c863b0fc1296e52c845302e6295c5084a598cc228ca52bc0d70eb10cde188833694ab1cdc0b6873494a715242e6860094a305cc3c544b9897222dc2e88692949f0a34456493d85be09ac13d893c9493035c4e34a398332277a50fc3f1081125ae51c879f0faa114c52188a701ae1d843c0816d0fea1fbc1a584530ff6287c4b586650c1e10241c984b2943f229c3f7834b08a6287c06880d9033628ac51fc00707361a9c19386e70dd928e62298a390aaa154c40087fd147b15fc3364a398faa114c51c8a3d0f761cfc3fb87f1147e1e042368467071e292410d8929149b01d4525c1b1046529263fb87f10f02119c1c78a4784360b6a51fc453147a1eec3308a430ffa06cc27d8a3f06321d8406b84109487) (ReplayFast.packedGroup 6 0x24ba5bfc5670c31237e2f885eb07a20f1c46f4b7d88ba23525bdc45d14dd2de630f84f084f709ec4604b7787ea10325bac5cb0bfd2dce0a584ae96e313142704b6f8c26141a5b6c5c90d192dae37d84c70d392da63c188dc96cf095417582fa96cb0c940d289b88e43066c34d437b8b0e0dec3904b63905623725b0c25b06012d7e074811496bb062c30c4b5b8b661a125acc46116af160c3324b5587660edc256410f821e07e25a9c30d061210225a8c9b1022e10440238326969f0ecc1dc85e8833b131c0ce4b4d899e15142794b4b961623725a4c5b10a052ab61598aad05692d1e03a803a968b01e41d74afb95e62bec2c086ba81cb033c0728110968716042bc84df13ea22741fa80cf08192d0642b8017001e00543d14b3f8c6216643374abf96762afa59ec5a10b562ce259dc5990b4a2ce64298017001e005400c4abf90ea212c2cf8017001e2afa58ac5a116292cde31c8954966b1f3c2cc87ca9667038c1614b3184ba1eea597c2f105de1ad2532c1a314c92cb641086fa833b06742714b2b82920442592c28f052206845924b2981ae2c9e0d182a8964b1a745724b2384ba0c02590c3d10bdd1a8e38786a2963f07dc00f81fa963b013c0fc4b1b88aa12ba58cc3b3077217ba58bc3950726104258ac5a710e92c4e12e82fe96230c5418b862e961f0ecc1db84b096030f1c22d84ac8e1f102c1cc840c8d471a8c38784628e172c0435986b90e161c5424683f111ca102c1cc8462961b009c34d86d296170c34184840c9613169c583c6310ced2c16388848c9607052c0884b0187e6110c20540f7890603da223c3f308aa12042234aff8d661ad4374869b07ea102c2068399064d2bf61dc83b70d052bee57984e706461aea57bc7a915ed2be62c086fa95ef003c00b80150e392bd62db863d0d05179625885e50d112bce2bc84c509c52bc61f9845508152bbe194854509e12bb62c9867695d7038c1644abb8fee2aea558c00f15612ba61ef860295cf121c07b4ae585d60bb43524ae38986148c2714ae187aa1a643814adf8ad6176a56ec7df002e003c00a878495b7143c28a824f09492b6606880d911412b5e18e84e495ab2274569c45508b627d2563c3cd078a2b1a49bc63f126d2a2e31e8a8a95a31a94378833e959f130c2834acd8a720c744dc4acb8b4219d2564c5770ce92b1e240848711b92b16025811693db27b42184ac387ea039c05f4ac18f8a1f3c2cf8ab5801e2ad255fc0150e592af61fa840a9577005c00a800f0e6d2ae61e388dc956f10a4215804307f60ff400b8314956b005400b8718956718a42134ab1802e00543974997809e265a556c1c515592abe23e8690955b07044ee48bf876a22fc1a04aab8c92174c2874aa984b215ec46e4aa78ba613542ba4a9b860e1b9c34f49e5852e08640d581d7032e188c16042bf852e0afc161865105b608640f441318262124c228495f885210ac3278222928b1344317482d852e0b8a414c29f053a0e22412c12d0379208614782910d39207614b82da9033189c16e48158ef6068c3c845138a26188c28b4811842e086437f809a80f700cc03d480f94121a7436486fb0b0a06a2404c231045616442ce8017001e06ea3f8c7f70436003c3fb82190436005439b47d98c8e2a6a00cc75300311efe3a687d88f471d543df47658e6a1d923c2c73d0f451cde39f87848e671d2c39947318ea21cc2397c7370e5d1cb63a7872c8e4f1d5c393471d8e721c7238cc73b0e311c5e3a287168e870ef44af438f8e920e3a373c7470dcd0c4e0218312860f1d0418345dd808217721a3c3bd068d0d161de834484470ef411146ff8e921bfa1a0c3b506810cfe1da833e867b0ed419e434186160d0219fc30b067d0cf6185833c871f1d0c1c74017802e0e3a007c00f071d005600a838e8033209400c47d9903200623dfc82900311d963b280188f471f6400c47858fe20062399c81500311cc641080188e5f1e1400c472d903a0062393c82d00311c763d180188e331efc00c47179012006237fc81100311b9e407801887130e2400c431386260062183c30700310c5618a801886ff0dfc00c43118622006218bc31700311b7e37386de8da31b9c36846c58dce1b12358c6e70d610dee38b837a810f1c5c04340078e2e001a350c7270d411b3e39386ce8dab1cb436a46cd8e5a1b32360c72d0d811bc639686f0899b1cc426646bb8e62251234dc7310d351ade398871c8d671cbc359465f8e66197a266c71909990dee37f837a810f1aec04346b38d66021a352c6b7010d001e35280068d431a8400348d38a8a234a496c2cf125926660078998911f191c447426b877209aa485c30f13c9060e1e0818291fb242c47e48a3862e228a448c645112128863248a2089eb151c27a499b8b2e266a4b2c51f12c9257e189895e93170a5c4a4492b8aa224aa266c30f0999170e1dc85c287ab0ecc1ea432786120c9a2e0c3b90b8117161dc85c489230edc248448d876e1232247c3b7091d0f4e1d983d287af0ecc1eb496d878225b245dc3bf13150cce188833280d300f403443eb87760faa1f6c3bb07d9042e01f810a821300fc08445dd849622ea0f4c04103d1176e1e085da83cf01040f341eb808207aa200c31508010cc61888330866b0c4419a44a5878217721a4c3bf09490d1e1898348868b0c4c1a242238626))) (q (q (ReplayFast.packedGroup 6 0xb6a655c04f0fb532a60cc8ca788a6279a652c2170455328e09682dc994315bc16d4c9f88d204b448c4c9d8c420b7264dc58f15b9326643c82e90fc9325e22f866c992b06840cd869c99271924289850f09ae243c61181e69923120c20c8c07067e014c647c6b10de9323616682c2991725444594c89851a19140e482b6990f17442fd4c6f843616442e38574972b04b42284b798c522de25b4c30b16d125a63298968951f033c54744d989b22e525f1c0410086144a58cc3bd0782144a372cafd0dc92bfe1308be2881f2c2c57f431b881e0c6a385c3b70e15237e58c88de98bf0a344d44c21961e3082563c3b7158d316631f8c5897bf0ee45ef4ab987662ae25f9c3b717e52236323888c9777191c5dd4489876e1222626c63f0d052efe3218bbe973f06d463748f7859623da5b4c3b7173d2d8e42c8b6293cb1e245b44999859e27924c6c98d133125a621b896897af095c5eb4c0d8b4630325c4c54517112b0e32c8b84951f0a5456149bf84ee2a3a15dc6270575148629089be8217154c0854c138aa631324dec6531379271626789c4972b0a745ca44478cba111a577c4cf15dd04c61fe813095832cd45604c118ca6317a59ec54918212cee2cc8c1295db18c45764b358b2e2cf258ac59316752ad658a8b349557135455543a98f8a2ad203dc3a900f51d0e0218742868f010c1a342238086088a63bc85b001e31da642c43917312d261f983f5113a2d22641c19303d12d2637a89f5067a2d22640c52904ba07da63fc453081131f6261852115ad0b8610d82e098f7165c33845278796149c1aa4c7987960d52190c321034e139263bc85b002e00543934c758b2e19d2639c52706762efe5df841c98e3188c30d84f298df154c196810b189213ea636c1df0ca22eba635c29705812a3e0d88a8e98d3194c06148f78ca223da1b0c43106c210aa47bc1df0a9a31a447b4b9f890612045cf498d8aa62632634c62b0c4627225d7c547175d319e2c9867098cb0c641aa4c2f833e30ba15dc62d057610c21a2c043068928d614b8a3498c70a5c0de80c3058531862388674806b0c141378140805700340158035006e084c27b8247099e07aa567c521159d317e1fe8105086131761e684b298b704ac0a149d18a42130c4e84c59890624dc307841898af19543414c55807e0104162402d841600b41084c5384ee015c628c1b104251bf614c86fc96df2dbc20e410b80be0cb41b540c38186042a627c63d05d616fc3424c4d80be312e0da821298930e8c1f64c4788ba120c32a8665095a17845c54c458e060f52621c34306d931062e8868e987f190459786b5090e1a1a61ec3c1077e1a3261dc0e1083530e6261851d0a09103e1868309081d042e0ab810a866f0a640f182c4805f00bc19b4c3785320c4a558c78b156125e631a8978931305444c445178c9e15341a18516986b27843324c338cae15f43334c31881a184c2704c2f89be2d0c1f9840c985b20841514b6b898a2daa615c5b70a09308e3248c229853114c33a497d8ca225f2613c57f12b9309660c84e298471764347491d859e247217bc0a105ed2256167889482a7054c0914c21847612cc25780a5029a1a9260fc31d0151307611e82390a09306e0ef8651059e0b0260cc6151159305e151861509c930560cf869c9827150c267863109e127f623889fc828305bc0a04c118b8e135454e4c0f8b8e13542884c0d84f2268a5c4c4cf132a2e2454e403380660ea41994bb18c622ec2605c0a1014617c25f6c64d060a2fb44b64a198a8628625f8cbf10ccd30262e686490d1d301e05184b08bdb2dbc20c45b38b6617b2554c2610b062aa2247c711091d1a7e0e281c10d3d301615b850701c60ce42164c0387de1022600c45d095d2ffe08980cf01aa1a6a5fec2e90c82241a5fac28d17ea0bea5fdc4570cb219a25fcc6690cce0e745fbc4570df52fd615981ef05452fce242847f11b92e3623e8b8c97e3183427040cd8d6a1a9434d8821019a0a925f7ca7905452fb60aa86908a1706fc2854beb84ba2fa629981a303ed2f9e0cc82a897cb0bac17688dc97af14a45eb4be18af62f825f1c259155223745f0c6570ccd2f7e2dd85b311b92f761548a9705492f6e1f880d713c500d60158035041d2f660df850897af16e42f74bd5817603ca5e9c52706760d625e8c51d0c7a16dc4e64bcf879612c25e6ca8b0c1a140a5e5c42d13f218b453b4bc9867614225dbcbb709e12f0e32d8bc2978f0fc420c4af98af22be25e2c0bd01e52f0e32e88dc978320841534bbf8c26140a5dec65d0d052ae61e88ab8977703ac4e9861708352b8e0d18ae297730ce420f4ad988aa116c56c4bb780720cca5dac33b0a052ece1e5853f0bdd03863078b8a81bf037c00580e0952707245494bb18b3219c25c6cb8d0d192ebe2678514975b0b9c17e4bab856e0acc350814917531b0c07a4ba787b60eba5d2c1a7054d11e614e8478940b0a7c5024ba38c822e8a4bbc28512ed2e8e14682e905692e8614b82c2973f0cf45cec6f10df52e6e0d184e497330f8c1b84b978c221a124bec2cd05820b0c0f2897c972b08840cb4b9385320a6c188429385260a5434d4b918bae1a3a5c7c1c903f52e362d78502971718fc241868286371044578831b11b92e2612781e6970f13843098408970b11643344b83820a0ff448a4b8187a2) (ReplayFast.packedGroup 6 0x304415d86ff0586042c071883101ae26ac1a7811295270afc1658c62920333c442d89011086120c0bc884692030ef41df81010576323245fc2bf059631aa3d4c2bf077a0f040ef82c10c5614622c3ccef0406161c3fb87a91086311c52888468f531ea431a82bf040622fc1458615051a1f7c32982c1037e077c4278525185522fe3c588bf144a1daa45fc58702d61fda3d4c5870fee0afc16882cb0ed62a7c3ef42bf857e1ea23a4c33b0831161e480885b0b0e0ba417687df10b61d24427895d10b61954101880d07622bd4180866908862aa22c3c90110b6195410182bf0f522a2c42787490fbe19044ae89070afe06fc2c3884a8e93080c15f87a9077a077c3288baf184e212a2c3c547163112262c18c96870f160c336437d80ea050a15fc3870fbe0a3415f8203070e1f7c31d837d0a7a07b41de83bf05ba20643168ced187a213c42d81c90b6e195415b86830a12038c20b8aa2870f06f41bec489070a0df41c38ab0891304ac1df83c10912161c357448982d612222c3c2bf040607b42ef87490132025c047828912ba15dc2bf884b0f8a34542c34489857e1dac2448a9319d1122615f876b117e1224549885a917f080c3e2857f10960e141c3837d1a3a3452244c6790f8a122423c81ed057e080c56d876b117e02640f48655109e2a2c57a814d0b6e18d4152876b040614f40f6828b0c2a0a3428287df047e31a416482d901c60be4089804b1a0d2b6e06b876a917f0afc101857f109615dc54885e786321a2a244c2bf04061f142bf884b0aee1dac0f684890c3619443278d0b0fbe210c41880eb009e0452244c2bf040615fc42584cf09fa15ec2c1853d10b6195431a85df101a0ef41c383c10a322b6c0df85451062013c0fd825f04ae178c2f386850d060d640a68489117d2a4e1df83c115321f7c31d828d0d2a192c32488431526213a4f6c3bd077e0f044f64d0b81322d342a281af03ce2c6215fc8571a360afc68587de9a3718c433885a70f890afe15f87c498d30b0463482c6857f346c3fb8857052e0b7415f861b0c62212c0d18d1f131e1daa68fc385012e323407c816b02650afe68d87f707820efc349885b0c6a0a5c16e81ed070a026404b8d1f026605cc4238d210ed60b3415f80e30202210c691c48312a9348650a8857040614f433b8b090aee212c612c1a31849347e14b82dd070a0e1c1be8d1d82562ac268dcb230405346606882a49a13183c57a4d05992a1bea679c4c7031d33b61de8099078218ac14e81e70a31329e071841e952f2a5c4c7485381f20b12101c20319da214c1dd83c10bf126ce3068504838f071c0fd442f8ca626ca101c42f10ae080c6768385070e0df455888db88de19d2357c69310b5080e682842f0f8a080c3ef885310ae33b41dd83c10bfe19c4129861b187a236c42d420390ae33b41de83bf0d5e06641018c110ca634544258d090cee114c653876b020210c421483ef086e33cc2044d099a12038c080876b1a2f035c0884d15836e06bc37f42038d5e211c678885b1086120c257885319e2216c2418199052e33ec28d8ced0132114c33b861b07e22cdc20c80e308f20b2416181bf040607a43d4854903f220c4687c35109611abe4238cf110b633b43578843090619d4408c453095d161e116858704691abe1df83bd18220a5c6768749070a025c04782db05ba204409980751a1e08d22c3c0751021123602986af0d4910be3e28d0510a610bc68b8cfb091a161c688c0d90551161e0d381a1109615443d4448d9202216c4ae839d0caa34543ef88531a1e12a428d8ced101a1d241de8385012e023c1c383bf06fa344415282a90c2a0a3c14888210332001c38f87250db212341bc84430b0e2ac46588683034617043d481d1045a08d42aa850700ea20c419d88111822210a246c7130caa20341d8848c9a230e141c3837d01ae2ac40b6876a891b1bec2b08d110d0a1a0c176848c9a2f211c22e842f920210ba559cab30a313456480885b1a270ba417e4d118a36158c2b0857d1096153c2a18831176a213a687c253060134360e482b0996706c46594d0b949e212a684c3bd077e186c30f8430882b10542834d0787620bca682c7c50fee33b442983bb078209f42ff4d03847207e2680c61b0ce133fe1668cfd8ca604045d04cfb8c6618d461e885a99f3068c4c94195832a0b6a67bc1a303f133d605d82b699e70c744184cf18c9a30f2676c385070e2b046764cef9202216a676c8570aee24046744ceb852a039c15b49ed8c9e27b2674c95d10b5339e2388469002d3396318867299c711e43e24ce188ba19b266fca890f65337606b877099b71be42d1823099b3036441042b9834621ca158c2b90c160ac266bc7e30ede035c4ed4cd58c2a181c1594cd396a6034434d4cd194121aaa667ca4f0fa9258e06c80d112c62f52666c231045615dc0cc84e2925324a43d948098f5a097443645298462168c404451d8a3a332c439852910e9332e291853310f514763d787b30a3a1ec2664c671075619ca663c04d13dd33162d38676985f035c5d28c2f054d330e0678abc9983197424086830bc212b265fcb690a0532f646587ea99771cf43ef814102be25bc3dc821705be04b409b82310b46164456e4cb98a6a0c746184cb788ba284265ac58f0ce932ce03a823499631a1c1218682995f021c3944cad843e)) (q (ReplayFast.packedGroup 6 0x133c31d86090c1618c415181990f72169c58484f908a6281a42dc35d099e109449e86050c1618cc0808a9300b225c441a886f1646150443682a50b9a150c50c885b17c60ce430f86690cce10ac3e484070aee128c37c8a7692e324f4549810109b6182c3198b2318fe187c4b8842b09460a8c6768199057e1f4444087970df223043574c7f89b6182c1518ced03320afc4e2888080b304041a18969170615144ca8a6715560fec02081e503c6128c18a809b00b2003a549c6310cc2133c26d86090c162c8c1518199057e271427c87cf063231fc584435d8c721fe442e835d19da21921aec93d0c722c8c1ae886294ef17f41e18354884b07b450e8425138328cc5494425943a07b416c8761143a18ec3af86390eda24f4319806d0eea173450c8425174101b650e863b0ebe18e43b686350c66097429e8759052e2e8453a82c114ee04140df81e503c607dc0fd809b0eca0664022806d0eba290c16e812d001e16a419789a3007602dc06083ae927b18e431a8a1d13821de443381011a3a270431a8a1d0ef21d5c31c8867020224f45e5c2cd1a2a0794163493d8c6a28743bc893d02da1e6249ec93d0c6a21c45e588830c6a2c8c4024d1f820231a249ec635143a1de431c88671382040449e8d1d98d21eda49ec635127a21e25e5c6350c72219c4e086331a3a16643188bcb138a06bc3e94bcb899e1d5c2cc8b3b0c62271401c872717262f2a68ec63519da2212529c3e714a5346e251809a850f0a1c3014d1582ea058c04d4539834614e2685c0dd168d249631881b31249341e00a876499f70b9412c82fa99e305a404d4cef801e005400b872c954f086c553492d8ef624b43cd4ced8c0a22d2674c1df059e315404d862b19cf1764288435d9432166459d834506ba273a671c5a709f1336e3028be116b21bea64bc1e30a29315662a87de924f075c4934c93836a01b401d4c8d8b5e11f434947218c160a94151802301a21c82031c0630135318663087b498df0d2434a4c69859e077c16345398c0e14e2631c0db0e6d31863038877107a068c29cc31d0a721392623c1690d5d310e2d58c608a33127434845118a321d0c2884c3d8ba6135428c48bd917a082261dc46908e22b7261bc04118d530ae2c984f8984f18dc31c886090b7181430582a310b6199a212c42515312fb65f688750a6a20ea55bc12d156d304614b82c897db14ec298883697970ff43174baf853630da58cc34106a92b6e0078015002e1cca55bc015001e005c3df4aa3927a21ca549c60b05452a3e00a8017001e1cc2528c5a50cdd282e2e9890e93f30d0c2e68549192527b61a288611432218a4e7c5cd0a9217e24d6c5491401262600b871692fb167c1ed85f892ef22b442f4971807e010c216496f97da243a49fc129069124f630588ac925b11a42cb8af69203133c0d984f690b7066442d48c9837e0b1a45fc0c305b9228e1a48690913f298c3cd48978966110c248485b8aee13ca047c08f19cd215e0478cda8503023c1404529811e14a2427c08f131100d604780349097023c5e54141811e0502423c08f12f9210e0478976801f023c0074015811e0052418c08f139d20360478ab68fef023c49e4017811e005a25cc08f09711f7e047892c8df3023c37c47c5811e27e23d4c08f14151e2e047896e8ed7023c45146ff811e2322357c08f127d026e047809a8bbb023c44b458780be0cac621449392ae10aa1eec5a90925016602c832b07ba0dc2249c1b7065e13ea233c54d068625c2058c0b1016e08421e0c4d518dd0efe2498467077b0fec5ca43b181c62e821cac33906ad0e162a483e306cd0afe55a87d10b3a220215dc0431219080e42f85a70f8d042625783950961040e14b82c4812f0c744d5408f99f6023c3fb82bf012e210c084810310b60ba417582ed0fbe06543b580d7040620341d88189944a263c30b8189081a009c04c80cc82070efc1e08102832b194c14b89ac812f025c084417d84c20bfa084c08f05fa1fda04bc08f0fee025c3e2847902121bfc502878a8267028c2f741098036080c40683b1077e0f0445382a50fbe208454c885b0602098457240978f16034406b83bf0782025c357409984c20c0204bc08f0fee0c0417482ed0ed6080c1d8826115ca05b4360884701e6348a047c099070a186c313858710ae19cc04b808f14a2227c0be40e7837e031607182c681330e1415d80970132235c08480c505b9026615d87df187a216c04c80e7109e27b452888430ed6211c24187d881cf0aec04c8c3d10b6039c3ef82030a4a16dc46181cd0266210c5288847090630ea099c76b0fbe080c2ef82bf101a0ef404783bf082606542148431024a04cc1fe834b0866338c54786ff00362e7c44e884b0dea0cf45e840e78ed61f7c10185df057e20341de808f077e03ac0738843032a10a421889ed02660ff4427834b086616dc67186ff00362e7c4258bd118720cf40e683bb913a1bd204cc2bb01320e160b5878a813306fc3ef876b0132210c07589f081330afc1de83bf078202640ca88d7026610c42a68629153906561de8097077e0b74316829f021210c2099c3bd070a025c1df88d7085210c41fe813302e610fa04cc09903d617740ca42bb840633c442d82bf05961ea442785b70a4a1bf41de83bb077e22fc0df8c390a0a1424425860d0c262bd4480876b1526) (ReplayFast.packedGroup 6 0x2f2e2418b3695a3348c4324a7581c62cda48ec1df0ca2245e1678c6a915b22b448b8d1f0875144624181df0ca21a0c2d782c10c56144248bc2cf03be1944033854d123a0664151828b058122b648b87fb100a1fbc3fa84fd0556043445687f3086e1fe42418a93166e0cfc37786f50d8a02f40a48a7514b922b61a588ac922f245c5684b9d84b62b92568c8710f5a2d9c422865109fa0aac0868ad1087621741a5830105fa096c1768ae514ee1b0405e8a2695a30404302c2970c092976257810908aa1aea48bc8ad086e0d2c27e82ab021a29743cc8aa3122e1e3252ec8ad086e0d2c27e82ab021a2974568882b10b21edc442845d116a2844515894b0cda195c32c8ad981a20e6c68282a295a32a8c568497188ae117c2b0897104d52b46465891710c929764568a5d159b1d5c62387d294bb2a8c21b834b09fa0aac0868a5d0f56245e2418a93166e0cfc48b80bc95470bb417e40bd97aa03cc05e82a494bb2d9c21b834b09fa0c0417e825b05da29dc52e8a930f8d287650e87c69527120c5e34a77876a2b4253ac65b126d297614b84370ca228742418b3701c60b240208c46943b0a5c16e812d1486310c56d4a198b5619d2505c6af002200243994a07861631644094393890624dc62c8a1f095a196c32e833f07262e724fbc4af0212115435d865b171624dc2b382ed178a18624f6c7991383232c3cb48f9874a23e24d7c79111e21df24d6c53712dd25fe4658720866f194419b48ad824222b24bbc5a1046125be0d1831d09ca11cc56684c5098e2b62239c31d08e626d249ec8cb0f4522b621d8101052e22b247ccb3b0b320ccc01c89c4915b19441614887996209ac341472181b603743d1463381b60374399460b83ca181e462809a83cb19440f282c88c0b0484161449385360ff408284930191129e26b8c9680b3016431b84a710d626bc4a08c26894f016461386370c761f9c50e8773020218cc2538539859e2e82253c0590c6e1ec455180590c6e181425388b510f9129e02c8637094723c43e640598c76128c319893d14ba28743af8059092e1cf434685d90dfd128e3198059094624f424b869080db04ac06440598c7601b402c8a0680db01b42518d1f00b2287429c406d80b201b430287b5116a1eb21abc35712a60142251ca1d0c7222b43b640598c760164319893d14ba28743af873d09461f5461181751a361a42251c0590c761f8c31d8633127a297450e875f00da1e7430587db0c7218dc3038c0909461fa43f28887094d182e21b834300ce15344f48aab06de0e7c56e849d12fd128e2678547124a1ee202cc93d0e420d7439088f9020201b449e86390c6e28743038c6918121e7c3d987ad00b21ebc29884a30f4a129e1e5832101320c7421044a3820231a4036893d0c6a18cc21b896914ce18b42518a750592079404d81690ef50166036893d1812040463487b30c7218dc50e860b0c66133c31880590f4a14ec1e582a501b20264151842103320c6420384f9095a15dc23e84a680b310dc02c48f98e4222b631c806d0f56077c167893d0c6631a452d86fd01f203f43998ce9137e1f1a390c06d143a1d6c390885b8ec20b2c4fb875c8e432874036875b0ede18e43b68763127a18d4305863318121dd439087710a620a9406c80d101320a8c0cc819f0eba2824355805110b61d9c18e89d890b7077c1a185170a9a176428a862b09ae29d41648105020e1d9404d805f04ee0832390c4cf0a8e24943ae442186aa0d6c1a08c8f00a101b6036893d143a18e4210817912821db2210c4210c76281c390806d059a296c42d81011795216e31c842110ca33b442e4721943a108429cc77719da1dba210c63b0c16108429c88ad0c761c1647887b88a7324f40368c23059a296c68a4421884224f40368c230c7618d450e86330ebe282c28c84251992188453a81410eb1109600780171a0d108649e806d0c72287452e876d06bb0b3452d896e80db24f41ae894100da1fec2108ced10051086036835d084a28743b084370fe6108429c87fc884301b41ae8425143a1d8421b87f30a821fec3f786390c6e182c267863105461c8453b81990f761bbc1e585a70682319427c406d86ba10940f6885b00da25dc47c843719da3182036c85b0c76281c42d835d084a18e431b86050c1601b421b8421108a205c43788350a820a9406882a30e42199c3348c950dde1c141ce8459080e336c1a0835512a60f5a210c42510b60d7449e8b2319da22042e68a1908422a62036c4cf06ba10940f6893d143a0b6421f806d068626b43ba49718132237242dc35d084a18ec54988f912e210dc42d4977943a1dbc43484370a7220d24b8ca9303da18d4305897111f307b450e89c090b71f9429c87da86bb109449e86390c6e28743fc876d06ba10e4419853910be2c8c4f6435d8c72182c1ae8976884b18ec212885b11f2244e0b6877e91f318cc49e8c7f092e040447c84290c5a244a63fc639166305b43c64a07940e1f8a42dc85b084a18ec3058b3111592f8e16d82dd042e04a404d4b3183da18d430589718546068c40a87cb052e29d462348ad915a1f9242dc60510b61fec4b888b5100525c61ae885b0ff624f4212863b0faa01643f9897114ef2ec440049718c6215041e589710cee114c4e149718aee169c59885f090b718ec42d87e312e2281e67687ea92e3)))) (q (q (ReplayFast.packedGroup 6 0x117440140b58ca62f544f640ab852e325a006c00d09060fc4517800d0156104c27e89c1052e2352055c00d0156186c46582ab021a02543da893308e224b433840ab801a232c27e80ab0e3502ce6a184b081570434155809595260ed42418b3712ce0c04176825b15b22b92006c00d0f1a05a43e38479141500c62408b1a801b040432984fd0062003414b8095059231fc0f4400d801a02d40808653023a1f1419c88cb03221e5c4818795030202cc05589bd0ef902d627e81010ca604743e282230086124c2788181011a02d41b88039172606e20c8c52d0ef50036080865309fa0474006809502aa0544215862d05c500360068653023a124c08084fd0f8a0ce4111835f06c6060405980ab00760c4c28d89030f2a153c3be87910432130c666400d8ca60474249810103c2024404a8155085618b430f800d0592064458841e18ca6047424981010f8a060404682970373194c354800d8ca613f400681e9059100c608e8031145a06e427e86530202232c0f0422b8986147c28341e1812a0a5c16481e908f2336c3e841b9823a13f445681b90ca6124c27841b98372047427e88ad0ca6124c080815d02d21f14021809b045624345d781e08457194c3e2804301360a5c16481bf048e092c5a3869900ea08aa34cc01b113e31243d7851f17a21a62624c52d19021a643e54b47865a00ec09b82dc937b168411a41b9823a13f44568653092604040dc803d00ba26f45d786a98d520c4a4dec1010ca626f431683150d53064416444f180ba0404329811d0f8a1aa403141b989fa22b43298493020205740b487c50086026c32986a90ca600e41b883c3096211f421586290c3e0fec27886af037113c627883a3189216340074a2d89fa04043298339145900c608e84fd115a194c080803106c628b64de87c5085218b404a895705c70b2464182e28063047427e88ad0ca6124c080815d02d21f14021809b00621aa65d7831303c3078416440318ca61f14021809b06be0ce428d84fd003600c426d85590bbe1aa401d8075113e1a6238dcbd50f691aa62ef801b03321a6626188cb12ca140c4738b0f0b7a0c2419185890e3e1c6c41086990cba1aa2018c6530f8a0d7c0218339006200ec03a87cb0a36153c3e789038b6e194c28185090c1a06fc341847d145a0b22018c4fd0062240c0dc855911961be42ef8877156a085c11849038332146c2a781b70f9e16dc2818615054522b60808653044605743e24605830e141a08ec11d0c0a0654167843b0f3222b408d80dd01b6240c39348ad80ce1d5c1678d3f01f203f45a382bd115a1c9c3e98d4b83560824674c26904ee026a456c8ad041e06c43e94b479a7e03e41678b470dfa1c9a5a3c0fd00ce1d5c16788ad0fa6314c0d8809b03b6083a456c3650fa621b60d88b46823f076c104411d823a22b44358605059e352c071810101f203f408d811f068e217443683f1166e1e3c1678b9f0e9a146c28f8869124e22f43df4b9f8ff60b3c1558b9f0f7e26643e44b9f8e9a205c0f6801b05fa0bac340867f117a21a426186190a0a0a3c1488ce8917b0cb46498b9f1086304a436c85d0e9a20d4295833b083a2efc30b86130b6e141c43681bf108622f2658c0dd1961353616789029a971d3416789051a8e1e3a69cc68117b20b1a674c69b0da60742658c0db0f7d232620c86131192141a53ac15d013525c632a8a1b18ae25745518cb112e114e63c68ce9083d047608e8d39086e27046a4848314ea14e26a4c8cb10c914e63028539059e24146a3c15d19e114e64658754823b047429c4d45979621826a0ca35013514e629c8d39086e350469dcd3b0f19350e05282fe9a83181469fc2cf127205a469b4d3d920a026c008800900261ccc69dc483095e114c49945398a72181269bca5b1a6d0c0e1f7860f060610c269cc2970c0a0b3c217843a9a6f241404d4ad789862b5a69ac59d0df208d2697c8cb10f9344614b82db058231861258c8297ab0a5c6304acd843615d2302cacd0c0a20143fd89ed9196200a302cacd115a1814437878f10e21eb4435810d0f9211e44f6885d108a1f2432a866714360e743a6881705560fc422c8bd509160bf43408d11013a1aba688cc4f05fa14b457288dd09920c0430c8505104207bc6884bd59436116432a8a0d0d0625541768d2e93db0a5c329810117a9181656689ed159a18143db8d3391961ed256cc6c101791816566860515b107f660381fc9a630c2c186881309061062697c5bd1a5b1aec695c6bf01792b66695882b10b2221443388b508ba284430886570cb2287c56c866c9a57232c3aa8c470fa1181608086530c0934a646587d09a4f1fec4028483166e038c25784530f7624cc14b847917a934966338aba959b04745668d238f1e34863a68c470f91347614b865318c3336c5ea4acd98c21e646308acc9a371d5c6234d0788e231da676c2970ca6325e63f8bd498c30a5c64b8c61115a2352674c79315c30cec3c348d58efa1e3446a847908a624cc5ea49678616120c4b389370d12196c32e83b505fe04245708255067609aa64bcc9719b731fc16d861b0442023c3394c97915a048464781e9058d323e163824b05b52b8617f81090962096c5704063807a018a630c29718c2194c63fc2c918d7064c16d4c658f061e243c3896f0f213186456865317ab0b2416d824b03d1) (q (ReplayFast.packedGroup 6 0x25604a81e9001a1f5408686a9069610dc3fc8483166e0abc25784530e0a11743fe8ce510051c161f885370346276c67b80d9080e239c64846a98d5227b2362c0dd18c5144614f85108d531fbc3fa87f30a8225bc3fe835f8c62339423884691a4902560f4800d05d21f743eb810d06360d2c21b87e109060fc404a8a9306be2cda18dc2e911961fac3ee87d705d60bb43ed854112de1f946728453187631742af8ae50636034434cc0d90c173254616451181f601b20f4c00d03d21fd43f787d514c2182c1a584370ff22a4c19f86ef0de21c94288460b920e07143f787f30576200c32a845d150628343428561158e12ca15dc7ef0fea1fcc2a0896f0ffa23c43dd41e983d20aec21b85f687770eec19f45f7869613f4006839317ea1f822dfc1a3063a276c23984e501a2036422d84550c1a0c3c57e8b6a8a7319545ac8bde857700345fa822b8fae1f743ed88cb0a8214e20f4c00d03d20d2c21b822b05760e4a115c22b10c110063f080950fcd07a62fb800d0b7e10ec209810d0c1610040f48d2e8c1707a440f884d107225bc4394401821a07a442688390f9a25ec4838b09038a0704229800198ba2dcc35a86a508021b0400080f48b7f1f5c3ee87db119617dc29cc7eb12de1c143f24511890624dc4a886890cb6197415986bb038a2c042e044f1863a139c23984e5073a115430684c5098e335437d868504821b540e943938826281c5498937076a0cfc32d865d07261bbc22d86ba889f0c94272440196a61a6c14983f5056a02ec205434d8f960c743e043378c3219f428242c589061e7417489790c220acc54982bd8a021a2215dc96718b108ae086822b086e1f843d5852d05d207a2115c7db0f4a0ba42fb81e9839222cc686889319aa141c14a8951077216fc185848701ea1afc36182930d72096c58f406d87fa01b2006c00d0fa6346c3cc411d85223462081c32d036e342a058c5050c1a2bd2006c00d023a040c058822b0f1e194416781e90dfa32c2115c1df0ca20b3c02d822b01f21bf43df422b8ca20cdc162829b0f7d07a63a682cf02a6182a058c10301621e3a0f0cd09083502c608e800d03d20d1c081885d10d61d3416783f104560d3403381e101fa100443482bb0aa60af4108836f06da210c1cf80b107d9100603381e101fa1d34167851f080232c40eb8d4b0f91100603381e101fa0b3c2008b9e869b047400681030ff608ac1f882cf106a14ac19d841d01c634e417e41e1859e0782115c2cf06e2255441a80e300ce07860918d4d1961040e08181e113d907a632981e883c3040c00681e11a3e0b3c6a48c6901c60d320f0c1031382040c227800d059e078401e806100ce13c4071890514e90786081844f1a9208ac07184831a5e34c40f044f19a92120c6a283710a2108ae0818539001a0b3c08e84f1002608aa29cc103089e003408e85388c1705a46a045399a92120c1678d2f1a620dc428880670a72038c0f0cad1083e0ed40f04539859e24442784511919620f2278c97f0245113e006811d0ca607a44e0434d8906106c30785108207003448e810283d30b3c0f480db089d040e08186531a760d340814493807a048a1a6c49309062cdc071834c8927194c1a687c7007e311a1d8c8730aa60db4493832d0e610d3600682cf02d2194c31388c51a7908ae31388c5191e33c2081c00d059e124c081878d09060ec459b4103801a0b3c2498101023a040c0df84f1069a0ce4115879289e300341678c37023a124c2788195068e1e4403382cf0aa6249c1b6832d121a2e4c07c82c289e30034167811d04460d343c682cf052e120c5998538892700341678c37052e28d44628cf0889f0b3c08081e9069a244406e831285770b3c03384010aa6249c48682bb01ba0d1c0a988bc880303e406d8122857707a41a680dd01b60aea1b8c52b06760d8e65388c8869b0404425400d801a348a05ec149083502d660381fa801b02f44f680bd0f020a5c05e873f001a1ffc08e80b50ff2120c59b80e302d2182a0c8c44f080102f605e87a10f4e00340c887ab09060d344b887b4869b02f40c887ab09061e843d3800d0556043454983f112aa0d341afc33f0dde1bd436289f6869b120c4aa87a10f4e0794229845b08aa33943d7831d0a6a239406880d916d613940cf869b154634aa0f2c3f1069a287a0c8c0bd1a66047405a877a817b064424182ab021a2a4c4aa83b515462d9c05e86c316c21ae20c8c00d023a06443c9878d0efa27040f28101052e299c171c95705b907963c3854111e231920c8c11d03223524080821911960792125cc1909c9079614b81e50eaa351a10cc10119d9064650e80b5852e231432981011a3a1f140f2804319e10036691800d032202d20f4c6530202212c217812303d2088a08cc8e70f5d003608c8cfd001a0aac10c877b01ba036c38e84790f35086608680950f1a18cc23c87c683d301745d741e18caa120c50d845f08ae313c62b8aa30b7a237418081b9814a12c208cc0b5023206463c080dd01b61cdc23c87ba823302d408c82970322232c3da877b01ba036c66d871c832302d408c84fd0556043404a819119da1e320c8c10d055602544658297016a04640dc819119b618ca0dcc72108f21f420c8c65309fa2f520c0c45319c902d600680b501c604045e587f8816b003427e8781016a1fe42418d27095e) (ReplayFast.packedGroup 6 0x2704465875505c601d40d8816903c90b8e288847912790b86096846906f907960ae82ff0136094c6524001800202543dd84790e7e1e0450288f10e6e0b84229867306fa05a4310812903ca0b6a170c1b100b61e0406e807500760c644cd84af081211f41f782e106562aec096846908a10b860d8805b01ba01d401d87f3066230344b5426b8a3e2732132c53508e5072e0e580070612287a0e5c28d054a03640e5401b88aa1a24120826480031c841748095021a000450380070f8e1e3423c8a05072a006c3198733039606c403a84531336050c09682ff001e094c4e5400785d2204438d40018e422e8c0718001000e188430d861f05c610aa132c68910222b4c13586df0b6e0bfc0dc826484d7116c344835f04d5001e2098721012a043400383950036072c229867283970ba44088bfd17462d4c18d8b7301ea020436181cb0d720af617f80b3814a12ca00dc0d900362292003c4130e422e8c07182e910222ff41468001012a07b408680070696019c15e87cb0f7a17dc3e6851f098607341c9808101a20fd4076870f05c2186435480b2872703645d2400785d220445fe8ba3000e1f2c1a687bd0f8214d442584f1034e1b3a003c18105d220445fe8ba316a60c6c5b987c107261f2c29a89b501b21082000c0010e42025441a800708761fe403384830f0212bc2298479140a1cdc0d880dd00ea0df401d899b025a0cac55d40078fde1fd4146809503da043420984370fe60a8c0cc88f10ffa14d418e819f034e1e0442580070d36020436c897b056e0bbc59781d3079a254c23c8a050a420d6c28087370aee028403a85ef11e608d2425c0d116ed020644e86a10d361b0c07a808100fa2dcc61f865b15a50af62a982bc906b344c390401b8036069c3c88479140a1cb2408c3b9076e1a22367c2e90842020403e848716e625e45e782ff0cb6099436f8ad2884303d435f86c30d821a6c37981cb039a0d04352895b13dd0e565fe8ba3051a07b426d89df030e0a945d680d901a203d40d486cf0d850c0e18e84f0857b0ba44ef819917fa0bec0df88a880031c8404a81ed021a1eec3de87c305d22ff40df82bd082610dc09087c11022187430d86310f960d3429a84f10332067c0d380010f9a0c0c2a587cf0796267413084208607083c28a8045072900062098ba301c62ff4174828d09fa130c0e7822300020c0c206861901a2196c56a48118f821eec1748bfd057a1df43e187bd174607b41c987cb069a13c40cf81a7106a11a4339439390221df215ec43b0f8e0d2c2418a93057a0e4a41ac535082606fc3e181ed106a1f34327884b0f9e19cc1e5845318ba1082425c9fd0a96303c1d44835839e1484491800089e314d4278481199ca11a42388c6707511c86006873d012a1dfc3dc8479140a1e140d880750e411d360ae85ed01351c866a385ed84d2329204ac0950e4114be297833b0bd91c6e24182e912f21844307865b0cba0acc44784190d1212c412085010e0b2ae42e0826b0e560f2435e45e5865a13ea058c5b7016116fe0db873686bf179417f431b81a22af2170c28d0c322ff40e78bc285770a7c09582e1002907a6584846908e201d40db899b001d079610b809a812b0794006879f0faa1fbc3fa809503d20aec3fe8537063612bc240867f06bd113e0e48aa486bf0a340d189db01a2036452084090c320c8c5b5431b8a6e1fbc3fa845b08aa068c4ed80d101b2101c5b584e4857707943c0835f13d907a600687d506361ff429b82bb08fa120c3fc844f0ffe07a42df87f2857714dc3f787f50d0e2544306865b05660ad40d281c1057603bc44e8ad3095d0aee506880312a20ad40718c8b0ffe1fe42fb82ba86370c6c4f6800d0faa120c3fc847d14c21ffc0f482ba86372834401881119c908f611c823d172e0aca0f2c1e506361dea354c65b0cf632fa227c4c30a46072468680e308520ce428342c591fa00e41b641a5834a113a158c1fb04572c7c02941e98686299c07182b083cb08ac174800d03d20c6c3d087ab09060b141c989790cb6197448381e50d12090422d8bcf04d5100612082b283d307a418d8d3283d308ac00682d305d2025418d8ba30a22038c0f487050f4a1aa423c871d01ba1002158c64f05620ad40df861112a21a1423e85af156517de533891512ae18b416e440180ba048a1bec0dd06f90c6e38d822a82070174081422b801a1dfc3a6841311961fac1158a05063508ae086800d0f3a10042fb822a8e9b003465e800d0fc21dfc3a68511063700343ce873d012a0b4c18d87b908f21e1402e80dd02a605a404d821705b60b7c31081390ce51f163188ce518ce30ea3a6c00d0fc200343ce873d012a0b4c3dc8479045614443c2805d01ba01d40a981690136085c58982ff0fd2094c4bb451181b61442115c22b0f39025604a8781012a1dec04a871b001a1dfa04ac0950e431fec00687e30f5a1c6e1748bf4812b025438d8d3289e3239c278471b801a02543cf87210f3a0ba438d47218f3a0ba41a584370f560b141c9471b801a1e744bd80e308761e940f487058f5e1aa423c870501ba036c38e470588f20c7429a879f0a221c7400480750e0a19cc49981690286187c0ae8957025a0bfc04d843104a6085c19c852906aa0f2c3d9470588a611c4234847315ee06644cd46a9913e277a0f4c63119ca11c42348c6715ed))) (q (q (ReplayFast.packedGroup 6 0x26f614b8c8e925b0b3c62a43ab875624b24dac0571925268e21b89e88b0f15342c3499d80b227c2430c64310c125ee32189d09203151c480497788d233124b8c05912f504163298104812b18c404a495b8c9a3042492c64d174123163248c3c894f194425342bf89b60afa010c02105f91c2e2678924876314f43ad418380c20822010c81705d20084073c77f02da1d7a010c70b05f6205c33c829701ce14942988021059e065441a834714621e4c21c8067140a0ec2010c2970eb200843b8846f03062c1a073c29703da205c46282cf032a20d40b687830f121e4c073878c918b0a5c3ac8a05194623143ae898b08f2290c3b28425001206c42d5809b04ee268a42ec46f08d611943be8a4315611c3e318870e8f531e44584877c8e170bec385829716461dec16e812b025a1e6c23c8a430e3a2bdc00487a901011c2e591875a8d0f14f40fd467f8bd617bc1cb83d2820f00fc083809a85f7205c25482fb104e2154440840d01ae19fc0be85bb8d461a1c58185ba8cff215441382eb05da062606b8188881b0bec440870b05fa1ddc42a882703da0ba43f58297032a0b3c432883510fa1494073c40d0b6e183433f850501ce0782206c5250b6e0fc417582e912de0364068830104c22b94410869d0996186217dc70b03da0bec411895d081a035c1528617051e0a4415489ab09be009c34b440d85f6256a1b8c37101ce2172186c6810ac234b44aa42fb85f619544b8810d01ae0a94537861708c22bf44c7800d081a2f84013830c92e30bb417486550e1619e44b887dd0fae1cf44ae8b5917c2286c4bb85770afe1dfc3dc84590fce32640d98be50a8e133c04e84f3131318845f1497185da25dc14b897112ff1d8c60d881e92e319541768afd143611645ac897080431dcc010877092f31d740ca87c692ef286c22c865516b216dc292887115fa25c657f830092df0fc415282a90c2a0a3c148850503a22c3420649578ca20b0217dc6550d0a0bec333470b92ae25bc44046a38cb6197435145bb8d0a1a1c2dd870a92df1ed440b896b16251a8e30786a292d7215441388bd12cf1e5c0b6877692af0bf44ab882310a21ecc45e895712b71e5440b816d0ee9255e17e8b230f4e1e8417683010caa199c5548459143524f623085850cc924ce2328af6924f16941d4491d802a003c4c4491588d62862483c5ab15b924162328ab0920711bc33948f990820ee41db8c4c85f7178c17d48e986120c3c27048d585be085c2ee48c9952e289245ecb61144a2c944c746d7880e0aa233dc3471159122e261833b07e20aac30c848b159e313c14786c30dae07421b1c60d0cf60d8a245c3f105560d8c30c8a2709162f12459c57712c919ee33d8502915b155447448a9886a29aa438c30b061e140a430c3f10e910dc61b8852b06761a045df485d86e214ac19d86810a1120d632889c8902f19e417c8006845308a416f4721804e10421a7c0d5069d1c6e0db8d34820b0ff4082842a8e1f11c452846a38d462782384c54f0bf90ef623483bc8d9f167c33a4353825a20a416e4007800e00043b087fb06a62dec40146a989be0e6c1bd460b847e14121a9c00706a6114c3c086730cea188416e8ca10f7604b42fbc5ab157513c64c7876086a70004509876080ab1044259811701462c5c1a983d500aa10863588708878f11c42348aba822b301c08a43618d5e09fc460434f808e045a186ca11054a11645964303967e23e459d42e38b2e086c11641cb8646104207bc45b078e12ca04bc47108d21092040c4710b5619da00dc479161207a4238846905761d92003c0070002006c3b78845102e21bc06b82a50caa29bc30b828f0522116423082a91356257401384df1042282437d86c90ac206a43428b6115c9006e0408b7b01ae209c00d845b13a90206465877680db007c06b81a30096013c0cd840e804319440ef88d8800f0004003876f108a205c06b82a50552185c4d5802710420bf4180811701422b92003c001001a0204000845b0036001c3ac401b93d60bf4512898f1a2e0c0417481f3012e0082003c453000233943b8801b0346001c3ae830d0ebd006e000876913be0a8c154875f0522036400d875b00da1d72040c0010102295c4ea4081800200345aa89d50636035c06c801b0eb61d7403681cb0ebd01b6171830c80372a8c5b08b670c161a92003cba301c62ff40df82e91022000415582d5000e0a342298ce50eba1d6c3b8876d08f224cc33983930c42187c0368199033e020405c83f510961d9426e831d0c321d9c32d805f0036083c23e836080db0a341c9875b1022115422d88a50606032c06884070ece01b45b584e50eca146c0d8805f041d008630b828f052226ac010869b14121afc374832706a60d3c2588a9315cd025e30b828f0522025c4d583250d361ab435f805500fa03dc603430d852e290c16e812d14321092171c47908e211a415d84250eca165c10d8a4c801b0c3418489ab0ec50006000800d0fda21c41718805110a117442c882b116a28ac5d6866d0cae19641cd82fd0d760c0417280b30d690e56026869e85c7000400687ed0f32277c0cc8a050fa611e4171872686bf019c195803a85c701d44cd82e1188631da0f2c5b71799000600680010fc6344c3fd409589a230aa000c001012a00344f68cbd03ca0ba450380071a91079665e8d2905d2) (ReplayFast.packedGroup 6 0x142c48187890f0622f2285c631113e263a0eac635102e05f448280d713aa2c9c2298b090f5223d443a419783aa065a21ac075046510363ca846f0cee188416e8479025204ac00c83d7801233a4659437186c61df423788db120632d43108ca315810d8e2d082790cea32a433d433587c61c220f1c26d0bb906965748105976e13ca02ec0e700ba18c40be84db034a04143ca846f156a19da082c05d1762039a02ec05d12ce069202ec2fd05d20dc402e8655066a18d4206830d01ce069450d845908c225741b189130c6a19540be82971662040432982c9020a150c63082da820b0a5c08086530592010421a857709b60f5c0828a6b12be05b4111861f07f62de43be83c103c62c441978ab087af15dc57e847d09321a0c2d785610bf60dec37c87bc86c70ba41b187db0a160d8e31a8afd05d60bb40be81a5095215041b1830b06120d544a983d68a170c343e08745188e1e1a1b8c335061a221c0d2405d80ba0bf210cc4790e610176174830d034a039c31a840d00ba153c32a833514361164230895d06e2086417484390caa05f4598850b0f721dfc23c85110f09142e31a8afd09b60a5c080865311a60b240df850b06f60c2c187881f0a5a141a285c5770abe1584341847d085620341948b78843308643ce4371866a0c340d2888706c605b43c1436387e218d457e817d01ce136c1bd85630c320c0412d8ae519b22f7210cc54f08721ce43d5836304310cd617e81a5061a18d420682e906e21954073855102fa24cc19a87b90b3a06cc13c86a70a161dfc606823500ea0cca285c2790b3a154421c83e300ce17f445688ef049e143423c81ea866b0cd414b82cf106a136c31a8a1b08b211844ae85770fbe142c4bc47df859e296c2a881b3125631c403087de8a171ef43e087cd06f6158c28543718c6a1fac14b82cf032a0cd441a8865107a0dc443e49338fba065447c49158efe06543c6422184420b6a186c2fd034a05f43ba80e70eb20ba43af875d0e6a11e40c4846d14160cbc186837e920b1ecc42ec79b11ea1dea41ccacb0f9519ee48a82e30cea236c482462d985210221c2ca870bf50d8e4b4861f0ca62cf44b48b83068618b41fd8385094e2c44195800e81cf039c17e4321802200243b240e781ce0ba40d2817d06421fa43bf846f11b6240c65a859f0c42328c56e4321834a039c0be8297064221d43c8846f1946236c65a8abe86430a5c0d280e706420d8c41c867b10ba05b43bd85370c6a0aa41518c1701b218441848a7915fa15dc46d877b060220845ce483982fa20e242ec1a3113e16845218915126619d241cc16d0f290d8e14b817d034a0d8c42e8cb50cea16845608ca30ef90d8e41c829702fa235c18e824b0f660b3c0ca883510c60d8c43d48d58c3623fa190c17d01ce06943ba82970eb2236c651859f084a11bc65a40e7834a039c22982e90642286c3f54321834a039c2298321143621da190c635081a0c840d280e7052e235433d8a371279235619081a501ce114c50d883d12d60c743da8a1f032a2192190c1a501ce0ba43af875d0eb211b40c441a58c6a205a073c1a501ce0c8417489130c6a103446a82970cf624f64b587b491ab0a5c33d88d50a6e1ce43cd8c470ef5235614b867b14361b5c443c16d0ef51b5e0d186d704950cd614b867a864318d420682e90ebe1d743ac818908f2282c195876500220c3609588d481cf039c0d2c77102da1e42073c2e901ce0cd441c8297034a20f44b587b5059e065441a886506c621f20d2c635107205f417582ed05d21954619895d14362bf449e8459023a0c841f881a5061a201c35d86ef0d7e0cfc079841c861b0fc418e89b701b2278430c82a109c9069631a83f1023a2bf426189f70c32201c14789f5061a227406c81a512dd0c8631a865515fa0a5c41c84a90642221c187897f0f420c245cd488795fa1aec58288868497068c1254321907213f419088330ca615f60ca810101550c862618c7d0642068c0cf880f0f42065440943358c6a10343b187690eee1d7432a866715861d642c2857d03122f94505809d066a00243574839852e147c29b85351072306c3d243d5896204241ea4a3188c20dea517c483177528b63e6847905761cc250ec109188a12c246bc17d10751c0e46b845087af1acc38183d6943313242814a138b46180a505c3df0b462d1201cc039062119ee21c82cf00ce065441a867a80bb153c02e832d1909142e19d8a2710c2038c340850b058d27de19d88610d02140a47ac5a111b5122e028819f19a10d8e19d805906c6122a1cac0490729206e2cf8c9a83130a5c5218ca3084905f6010818901ae05f20c4c2ed05d606222ddc65103be0b220c4c0210c6a04340068a250312184457e419186120c3c47a881a82fb2c2c010863502fa204440b84a913ee19842dd40c7818e0642503c00f002e2c424fbc5df05f718d417d40218c6a00824f8c06306d1051e0c388a4828b051c0a2895105691c2e2a3870a8043177c010460987e218224f7c0d919a5268e29a8a7c889f1914227492d8c9a24b24bbc54d13450e8e318897687430e841d186748c1318245a446a38caa1a8a382c3b90e0927a65878a5c8a5f190c29740b18c7a02c20f2c63d03c927861878b6a93a3190c639402b836a00aa38dc0090e35148e0048d46889f148c22749cd8c7e2a4a4e4c0131a95)) (q (ReplayFast.packedGroup 6 0x36c06e821882b305643ff87930bba05bc2f38273060a1e4c2b988ad05ad179e0ac87ff0f261d440a045dd82b21ffc2dfc16b0f25166e310861b13ed15ce2b987e7051a05643ff8283144a1dcc2bec2d1060915ce0ac87ff05960a0c182455d80b6312a105c1d7041513c60a0866b042e04dc11843ff84fa0ffa0acc2f9095201640ac8679000d056643f815900d61dca0acc4f10fce12a43c982970c9a0b743488ca30afa0562297c31901290d4e3e6875100ea01e41a98a2c89e3177c426881f00d61e4c3b989df03321f3423c8a050e6213c443e88b508ba2b0c32b8a2b0d5219b2278c07513362b2c1708471151d12e6358872a886b196422b866487ff05042e885ff0d2611f41ff415982b20d221ffc3c309610f660748110877f12e452c41058c961a3a081c64d0f6221ec29e825d0f26040c0fb81bf052e24e4164881d194604043518c6e82071ec43a88199057218c43e6808102060e8c5848a8f08a6025426883191726300c317410383321ec403a82b90c620e8c2d381030e1e08cc2ae81050ae62a3a0c1c2cf0532075c0c1892c866b0a6c0b4892c865f18c463341e38b1a166c00741318c6e14ac19d89c88093150431c81c9067614bc41683f70a12121430a84cb0992335415b824301de0122036c7bb100601b43fd84350ffa1fd43f7807108ba11e418d813103c6032c3628a7b15e230d420889e3138e1d840d0819b192a15dc18c839b07de1fe444e86fb09f62a44376857b064e20041a589a10a8610fc07182230859078e23c84b30786281439b8075028604b45008335065e0eba098c479036e281439b406d89e2035c03689b10fe501b627880d7100610d43fe80710f7611e4036831906520cb447287370ff204c415d406d89e2200c21a87fd0f760d2c0f6810d05b20efc03689410bcd01b621a87fd0a8a1ffc40181e309e2035c39f87f5100a19545458af5029a17744f58237009601b445282f2877f035c23c8071077e1fe41ff8a0109f606dc39b82bb07b22d121ffc479025a201c23e8b950c52187c1ff85bf09ed201e3ec81bd0fa90efe5f384fb077e28022f3c10d00b21fbc3fc88070faa0a3420e41e389e210d43fe88010a9e179c0f186a70f751fc60cd828f054513c627887608a17047428544f18952253221ac1a309e2200c02c87bb0e7e05b44a68d470002085c16d862708ba2abc257433588f20aec3f884350e6d078e3c087bb0e7e06bc0db873703c61fcc0b6813d0ec1078e2ce812b03c60cd42ee824d05bd179602c83fb084e260424e8000878b154c2f2435984ae097c35c40fb87fa03ec2164049998e237435a83c50d3601241ac4a37825a050c16e8075105124fe33986210c360b74651893f0d2103d615b82b3029203d2103c20706cd28c6152828d0f7117de2fb87ba9433185415241e18c7e0782509c04d1417097c0fd4a018b52165455d45f78b2e17da4e9c19911e6084a20ec0eb07e210743ec82b713a607040e481c5029a29dc19f804b17fe1bba4fbc8e10d22056416e49c981d62efc646841e92ff120c20f4957852e255a4bcc621129125be2d88a1892d7086c3fb82308cd719ac0a045e38c9a0b022d6c5e313210e061c0838d0b590eee1f88b37083203bc1dd4967883610640788a7692bf1a0c344823b178524f60eb89c888e70c7429a89b901a2036447a84729267152c5004493807e124a495c1dd19cd244e0a58970917f05dc68a8000905b18e419d852b0a0d170e1dc8caf0b850bb632682ed1059201e14b88bf1249149e0d98094845f06c4117430b8c5613442c2420b835a082a184c30b0612201c293881e920b193414b870f15da328c5028a069207069c60a48f588b6115420381f091df2cd4560858f0f9d015e02b81b100752386620809a91b70f9c4d248d3914e1fa245ecb15157e163c43a48ad8ea21abc3e6468b86121a2a443cac30c1a130c26486691462199a437c0d7183d204e54f877e85ef166c2a785f880d70bf4409806b10de0aac42c82f690df01ac4098a9f0fd9217629285049027204c54f82f7108b0ed41db840c9027204c4208a9f05ed205e32585df0d221a3c23e849d0b9212bc5608c289027204c54f8b0f05ed204e40982ab1282211417b481392822a7c3f1480d85b20b0a17bc0d700d60c0411d8b2b05ee27aa3efca9f0fd51ea61e884b28e1b17bc25885af15091c263478673116e3324338856b0b091a8e2b8824d0bb519ee6648c9b0ce116161c785848bfb0fcc2054585802a281a236c79708da21ba117c06f045d0ef624e83bc8397116c0e54565994631da1f0c3e104fe284a2b1c3b708c5142e56188a086c721041b14463876a2f1c420440d8c722f1a1c3c44d11c10dc62d78a9886c7204c46e42ed82761a3a175c5850cd9075610a8cf2819b11841c3406b85fa0bb4175806b0c6a07541a7882701ae263c51280a9051e009c0668301014227aa035c63503aa0d3c06b806a869f2bf432a885483e32784272406b9436118431a895d0602045c0508b0b05d60bb440b84a902fa1a8c44d8ae5069e26c40f981f10dd62e145a58c330ac61594207832700d6063a0eac36303aa18d440b817d06e205f43e7436383aa198431a8817095205f408680d7001a0d8c4c78a2513aa02a4013882107321c342318441166a10320eac635102e05f40ea87cf10ba0bf431a881703aa) (ReplayFast.packedGroup 6 0x2cf4003454b981e001a2a4c9c5000d151e59d80068a8b30240034543908e001a28ecb83000d145657780068a272d34003450f8dee001a286caab000d0946128800689eb288400344d789ea001a26ac995000d07760ee8006899f143400341d983b2001a1a1c343000d12ce2e780068947176400344938ba6001a214c5c7000d0f3e2ea8006875f135c00341df83be001a1c7c649000d0d963278006868f152c00343218a8e001a169c54d000d0af627e855a85131944003426d8a8a001a114c549000d088e27e85da83d713f40f5420f8a26001a0f8c515000d06ee287800682731734003412189aa001a059c4cf000d024e27e8346812313f42ac408989fa155a020c4fd044500fe2a18006807b16342fc400984da002454f8a54802711642fe4011879e17ba004c013002200240f8803f0f7e00f43aa845d04da0c6c14687410e8e22d45158ac30cda0a8c32b839b03321c6437d82d3192a1ce201fc013001200443df803d0eaa117413687410e8e1cdc01f82e505ce010445a8ac30cda195c1cd830101662372020c013001200443df845d145500fe009801100120bf439b403d84da25cc190801300120044397873b007e07c4090826d0026002400887bf0e6e010401e8747011207b4048897112120bfc11c8253041208440cc81b30a3622943a780d901a223d404982bd16e6226a048c1f1011200fc090826d0c76004c00480110f7e1cdc0008091008200f417284290ea608a4310861b0c620b7416d8ca30e9e04e409b821b0a620e3c2d58093033214744e5820f15e2094c251870d0e8a0f0c1b283ae812714c4136828d0026004400487bf072603dc0f8803f0e821d1c4528af308e6034447a8745096612bc21b83d117e61d2a044c1f104da18ec009800900221efc0008093012202242148289037608a60408493071e11a409686770452050a249c597043619dc23bc13905bd06ee00980090c4218c416d8ca30376086c4e5838e88532b2c47f881708d2186c451432180120044009872f02d607c2169c041007a23aa0f8c26d051a004c51283208087259401384e0807f0b4c009800900221efc021803f03e21d2c214842d88fa12ba1a9c0d3174907c600981f106422924169c01303e20c841a9874b01ae0b4a1a9c043007e0d4c30d861f08590d4e2298013001200443df845d0ce61d52169c26d01d604420f8c26d0026004400487bf0556010c01e803f08ee124c0f884af096611f41e1872f085205ac3a582d3143e0c641b48745063a270c3a787530aa2251c39d41f18026004400487bf08a6116c22e84550e5e1d540b5873706a6101c0f88b090e7507c600480d901a2010c01e87470e9e14740f884730a3623f43a2451d81b203441368013001200440cf82fd175a1c641728a9b159602643a944a38e821d1c18e8cb91096240c57c447792e609b21a9c8a704d90ae624b88a884db1cf4136803f0082304202ec06b00b909b6009800900221cbc136873d02e60ae40098011001201ac39b42b994b600fc020895b0eae004c00480110e6a0b3402e873684db1cf4329874b007e01044ad87570026002400887bf04da2df43aa426d8e7a186c14b86730ce233242258ca1071d088629b82a30c221b5c33441a5853a0882003c793000e21ac0b681a4838b09b464341a58ee601ac3ff800710d605cc3c941598c6216643b588fb0349037e0c089d4800f056443d82b90f62001c59187fe800f001c17c80df00e221f206fc0df094621ca081c98b1a29037e15c87b1038a1dcc3a88a4f0fce1f344c58d1505721ec40ac8059149e1f9c06f887d038a1dcc25487ff0206000215cc007057221f43c9846908e21f345478597145a086c1a98a4a85731f3433081c50ee6001c25482b908ee1d4431442b982b221ec0cc81b310e615fc444899284f706dc27c41c5942a001a06fc87b0afe136c3d8851d0572264a003c5bf10e60564445887b0a3221f40e285ff0bce1e4c43e8059095219e400381990b7e1f3415c87b104ea272c06f875104f6165c51b8a8e84f71e4c02c84a90cf2001c3a8867704f626222f3c15910f62bc44dc83230bcd17fe0ac887b0b7e21cc28c887d0f26071402c84a90cf21994003451988ba28f20e2c5190ee61e4c0b581590b7e222c28c85ff0ffe07143628772838b0364068877310fe21cc0ac887b0952213440f87b10206097415c89ad13e62fa43f38af311ea07040e289ef0d5a1c8c02985c516411b163c980df0ea21f341a9847918b6351c39886b1836217b22ffc5190ee617fc3c9451990fe056443d85bf0f2621cc25480d70d6221f428c893e8d6311742bf8c348a3321fc32586750f9a31d42d58519151d177635285dd11b91aa60d98ce28b7f16fc3d886a90ffe0564591887a8d5316fc3d887930d52339443e46a982b221ec426881f0e02199606b816b0ee516fe2df877301ae1e4c5bd88a710fa1f9c5768b07104a169454745bf8f261d442df87e713be06643e6862982d20d4c3a645bf8b7e1e4c02c84a900020cd4314864d059e016c37e87308c530b3c3ff87511a8e0c040ed825311da1f322ffc751114e1f9c62387cc8153036405480270551086603382d10425037e3e687930ea208643b9806b01be1ffa2f3c84d103e2bcc4dc86fb064a2f022eec90315e515ce48186fa826b2f7c4af85ea81bf037c09a866a8433))))) (q (q (q (ReplayFast.packedGroup 6 0x5120b1c2cd02c514fe3218748897f14fc50944a98c7e25fa07dc43701f50bde1ed82f6811b02343ff443b895210ea21fc4a9087d10f6254843c88eb12a423a43eb89520faa1f6c4a907d905fe254817e869312a41a44001897e00020bbc177000105ee0bd800082c30584000416582ca00020b3c167000111962328000897712ec000417982f20002219c433000110e621c8000897b12f400043e987d200021f2c3e500010f8e1f18000896f12dc00044998932000224dc49b0001125624a8000892f125c00043df87be0002235c46b000105b60b6800082e305c4000446f88de000225ac4b5000105ce0b980008dcf10a44c2451d8c62169428a44a7802e005400786e685730ae437f4467850615f215cc04102b220bc16983b7076a016415c87890fea1dbc57e87dd0c1e0a240ef841910820a5c1a184330ee6119c28e8981094e048437385870f151e260b987888f5b14c42f4478f821a039a3b9c365068607c22b1c40d10810ae642c83b700b22504231415982b214ec15c87a700822d3c2bb87c3076a0ecc1aa8319063a135c4244159808221440ac85478a8a21620e2c059069d056615c87a710a20edc1da805902b21fd43b787dd15fa183c20c8841032a07120acc05900820ae43d38b0f00020d3c1a383b50766151c14181588a8f2124277c53514fd0ae602083b5076601642a0835506320c742b1884905720004277874710a913be2a083b707720ecc318854710a217a449184ac857301041dc83b3057218c42a3885111a217a215cc059069e250442c4041876e0ecc15c84c310920104000874710aa12b42298b3f09de21423a3c3b707661b2622e84ac89df010400082b9098621241dc83b30a4a2d542f4845308ba15dc583885480830ae426188490996185427787f50082202c15182a5004606a436480d1141113be0bc87690572185451243bf914e0a8c01181a88573016415c88490a3e1d1a15cc05905722144292874685730ae43d380590e8e14ac41783bf17620d3a1dfc05910b21bfc277876900d6158c1df87f48dff2c3c00044ef8aa210e40338b990dfe216402e87f5050623ec27782188dff0f8c4a786fe8edf0ba440842b980b214b43a340418a5a01643a38041038b01ac3b440418ede21443e1852d076a01641dc850903921f7430683b70d062164309877300020714020882f0e920ae442041c58b3a153c0e286fe8ee72d54229845d167e21523b7c52d07720ecc12e85ee8e8f0ed41dc85028d332c3c610845f17ed19262cb86488ae715cc1bd45338afe14cc67c45a3823a277c56180cd17c23412112c69917b9000611287fb0002168c4048300844b1e3c3e48479140a1efc03a8225044f057c0a0874d194908963e48479140a1efc17c80010f5a06dc4348225044e20744a68cd6844b1f2427882250e8d168e00087ad0b461e3c3e48d210fc6293c4ef8869033211e450287bf00ea05743b945a38ede01ac3e487fb04fa168c3c746b184ee09a404d462991b622cc31440018f1e00043fd87c908f20504335812b026e1ac43df45a38f9213c433585a30b222ada42bc57f0a62240c4c9447b859e213a000c06b0ede000416787e3147211ea429c9df033e008c619866d08c2142a000c00108f701ac3b7878f0f9211e450287bf0a4601d42f6400180b20be4035876f00021f240cc81ab03621efc23d884f81f22492426c29b10a5211e16a82128a87154c4cf417582ea150a421c2cf124920d614b85e2906302cc31748298e9a04a43354163860a058c3a040fb868603ea3a9c1390d1909be1658305037a09bc3a9481f824210a42ba4245848a1d4a140c57d02c60a0240bc4531595201e07e82c68daf16dc292833b17b203122e3c2cf0dad123642580d913c1087626d892918be136c49488a50f66171c26d892915ae03643d985c709b624a4428819783920a3402c82b714c205244c88cf7047602842464103853a08740cb40098012040a303c0090c0d166e004859a89e3002427843ff80120ffa1dfc009077d1ffe00488be8fef00244b547e7801228da335c0090cd51f360048d468073002401c47b1801224123c9c00911c11e2e0048a0686c300241b04773801234d23b5c009188d1d5e0048d148eab002442b428180120a023a9c009109d00d60048034828300240a045438012150a3a8c00910851d3e00488288e9b0024418431180120c4218bc009062d0e2600483888e970024486438b80120e2a18ac00906291d1e00487f686ff00241bf46f980121be23a2c00912d91d06004878a80530024014473f801222ea37fc0090dfd1abe00486ae8137002404d4247848e079a39ec7d50efe32ec3f4473b890e12ba062c5b7018a2742351c3470512077c0f844fd89fa1a8a003c957000d1ce648d80068e6b24cc00347319256001a385c4fd15bd0c2627e83088def225400346ed9306001a2ddc5bb000d1b5e41a80068d8b31b400346778e16001a181c303000d199627e8d10815713f4055465189fa309a327c8d9000d192655380068c53294c00345ff939e001a2f3c8c5000d176e4fc80068bb3240400344a7894e001a2eac977000d174e63480068b0f161c003446788ce001a2e7c4fd18c1173653380068b8f13f466545bf91ee001a1e0c3c1000d16364b480068a2f145c003455b9846001a2acca9d000d155e5c480068a9b) (q (ReplayFast.packedGroup 6 0x104c69880b1028e120c3358c0703c22e2c307865d0cb6106c20c82af067e07d437781150765078631d8483180e19ac05a85410a6e146c0a382ad016216bc33e81e103ea0fc420c8619067e062c2b384cd0ddd04561e484ad08a604520f0c1bf055e2ee41074115833214f429b851b156a0454059863109e5045629b88391511042605984f2816b18ec058814705de0bc42418115016a038624184131a62078453b86ff07ee03840848bde83c3120c5e74115822a120c31d80870162051c0fe80b583c202d20fec483082634c417782f105d20d3c36e81fd0562106c20c82af04ce343c0fd42b1862a0fe464a41fd85e20bbc1a786dd0d560ba453b84a9055e099c1584115828e0bbc17882e9022a0d3c36e81fd04ce07da0fec147090607861578b36822b120c33581fc810f051c1788483082618ec0758d31055a106c08a82b707f2021c0698462810f120c075863b083e0ce40a382ad056e06fc058841b0c1e2e2c2d7820f05de0bc408a80870e521b6453b861303a6061c5e7851b0b82158427181e10f5e0d1c43a41e1864200fc3d940b1828e120c31d80b101d60ab420d841f056e183c2808b8a8163051c241863b0162072429681e1063e0ab630b82ad08350c7e18f82b683c3120c30981e108310c7e20a8336816302c41f8814705d2120c31d8b37139a0ab415781e1066e147c18f83950f662ec43d74395872a1dd41cec16b0f290e562338bb10ee10c7e4008bb10ff9078630684ff171502c60a3848303c2149415780b0828f28bc24184130c7634c444689370d12254407880ef0c1e197432d85af056610640df82410672140410787050a3612b40a3834f010e1bfc2c386ab0db20e641ad839500a2000c0e94147890618ec49b865d082634c4344865b111a03c44a882b30482183c20c85010e0a12b40df85af0672083c28d80ef073a301c1ad83990662101c18f81470d39027e04f84b0873b01f424184131a6224dc344866b0c1e197432d84190e0a0cfc25686ef0de20ecc392839d0be2170205ac483016a19ae24181b88b23096c5c743838596001e0ef800681a7068406988a4844f0a7c16e812f0135054623c815107060e3415d872700ea1fdc2c888830b2e22142ca887902d605cc3b7877882a320a423c816b0cd605cc0a884f1028204dc3bc812b025a085c113872718ee1d540db85ab110621e4442876f88ba035c2bf8a448d4b012c50545658aca163c3388621148e1f4a2b2c5e10ce619d4310859f0ac917862348d0685730ae435243558676130c18e8861144e25ec281852112a60d540a5824112b217842e14027804e0094154476980d61de40b687988ea7037406d87268e8f04745618669145619b44a58657073600bc151439f86de0e7c1b647118a562ed2380c17101351ad624a86b48df711ac3374349820a0d22379c279134905ee0b3817b01351bae2c78cb50ce211d43108cad0c0d1b261f1836e8d7b192c24b869080cb01941064085851202121bdc39d0ac20dea35dc46508d6020a181c631060518060bd81670c011ae63798714807b10a401e46b5871e1d4a359c6eb066115ce2cb8906805f00bc2b945a3805e168a352c02f10a51236017848c832f00bc0cb469f805e1c022eec02f0bb9012601780488a1700bc2854359805e0d62304c02f15f1176e01788868b9b00bc47a45bf805e22821cac02f0729161e0178bc285e700bc1794563805e18222a3c02f185d1436017889889df00bc56944a7805e2bfa24cc02f17f1118e017869e886700bc5344427805e2d0a207c02f15590ff6017840e877300bc59743b7805e23721bdc02f06f50ed60178afa876700bc35d4377805e27d21bac02f0d790dce01786b886c700bc35a4087805e021a1a7c02f0d650cc601786fa862b00bc35242b9805e203a0e2c02f1215056601789dc81ff00bc463408583be193a041c05d157501fe3ae806380d61eea020c02f0e261c4437886bb067a25ba017c0410572215403188490f5a018c42483b5076600bc277882e805f00bc15c88550e8e0f8a017c02f0106056403f882e805f2c3c01782290f1500be03183b7076a0214198802f0ede0edc1da836f0686158a042c06310920ae442a83a5074e17e430181390966216432a88f90f1220bc219873f0001020e31a854680ff2c3c1f18229076e118c1a1843306cd018e3c580ff0f4e018c3b4806b0fea09b41bb837506e60214041807f108a0d8c1b2834309aa16fc0ec87dd161e10cc0e288590a1a125c21383fb07fa0c542c384a6838b18ec1a740ff857203fc0e2885881ff0ddc03f808501060dcc1ba884506c60d0c1b281ed04da0ae442a83b90766176c28688510a7a1d1c2f48433092e15dc2138b7907f60ca4253406380c62114420406384da0d0c26a80b30ab2093c07f8b0f086e126404d806307ca0dba07fc43706860ae442a83b70766173407f809b00c60dbc36483e48f5b21441dc83b30afe1eb21a7c34f0573010415c878b82b220ba3c4c3b5076613ba3a4c36f06da0e7c00742b9857221443a48acb0f85180604d8741096618023b7c4330ac51d26114845316aa11ac1f184650dce129a15cc2b90f4e0ddc1ba8373010a020c03f83b9076614f42f485770cea114c5aa846f13c904d65a781348777191c1dd46d78c7a1b5a37fc64712cd11ce0ac84728c7f05644d641458c82) (ReplayFast.packedGroup 6 0x1f0406287ce81fb046c3e5879b059e245c311861b131a055c16380fd01f2026c38c81ad0205055e3cd82cf052e178c3e9810d0f7622c401087ce82371e6c14b85c709b604343dd811b01ce1f4a08dc79b0072130c28f82cf052e01642f18925037e038c59b847d06e2141208ac2d30229025617c80710fa2114c3de877d08d211c423783a90abe02543ae826f06ba1e6c3e9811b01b200c40ab87cb113e14dc5208409064604820abc2f900e21f443be84690192054e3188670824330b419840958636157c3de80d713ce2bc42088199063202543e581cb023f240c198411b93ae10440cc852f113d042e318883081b70c6451d40c98b26249a046c4db113e065a044c15708a10186090857480af155402b402d80720864016405b8766123a02bc06708721b2201cc19501b60b3c10580db059e213c02b80390f8e036c02d82cf023e1f343c6405781b61934167806100ae218c1a387c7011202340ff81b1109a1cca046c0db0112036c33c82cf011a016c399878d023e148a044c1ab0305015e02b87c6800f0b3c003405781b61934167805703be2134044862b05321cc439989bf013603f42e9408983b6036a02bc5df00c2042c044806701b60b3c064811b0c4224b4045893d02a611ec399806f00ad054e319878c8193042c2ef80610112019c3a180db059e10e41b483e5125a0a2c15282a3019606640a980c88237177c030810b0112019c06d81770f1a046c19a899910da1cca08dc0db0c9a0b3c319811b122105de2ef806102160224033874310be0da43c6851910ca02040b483ec80c3036c33c82cf041224b4045806104021f1c49e8c5302ed080606d892d00c20b3c100420985360a6439982cf0f8e0ac413485230f1908060ef821104ee1f1a0bbc08d0e65042e0bb878c816f304c05b810a82ef036c23d864d059e1bf43998633052e24b44da85e302ee314c3e34177836a0a5c326820109d213b4275862f1182031c17640db84de1fe402e886680b7016c03082130e65032616781770136047c3e3408d859e0a6c07c808d125a036c064412f905a25ec265869681930a6c09780c90c4a0b0a046c63708f6023206dc0db0f3104be0978d36805b099c1678209107e00b438b820b8532075c2f1402d8f82082c104883f04e20b3c016811f84d2047a016c02d041220fc421819501c603f44198b3701361ac423e82af045e1c2c54c42af89fa2a62105c20b0e2e06c43e0427180b6018438b8213853224b2105c1ab0f81082613787f311ae00b613787f3021a00b42a8820b04121c5c15c81838532060c142892c8413082c13787f30bbe07b401688e30aa2043415c82cf00b61f0413c82090c6e0abc0ca8833037e130c28285af0c9a210c0718a8512a9082e0168551033207fc105883f03b60a2c151420b84de1e3c3f941db859e178a016c2cf055e00b431b8061050a084c498821103321c5c0df81b5106e130c4b28577070900b613787f3059e043410582710ea2026c0ed802d0e2e0a6449682b981ce20fa138c26f0fe60b3c07e82708563016c6284271924a017441f420b859e082c13842af859e146c292852b0a3e20ec41b820b055e09c638b855d04e2148c3c342af8a56099e167826f0fe60174427883e84170b3c0eb820b100e1d4210cc33b0a5618dc5b741fd888216fa0b2c17702ca026a0fac45d0e8d048e09187e90f9e01ac3ba876b0f29076623584651671048e3ca806b0eea048c3e7882303b222043a381e988ba05b20ecc4790c6207a404083a305760062091c82310ea048c4408147851a0a8c0d3819f149e229c6198ac3023a0ae2091c8750f9e1e5423c806b0eea039c4418a0500320b8403a8123001e020431089490f99048e324899b0362087208ac3af03b21dca084c1090eb203ac68b4109805605e4689878081c303bc64a8314816b0f8c2fc408787f203bc20d402b810e00ac0a382e916fa02c6401816b0f2d021e5be802b09061f643bb406d80da1e02015c14705d2120c31d8087016a0ab401580e101621e7c3d9831f054502c6241814705d202c431d82ad005604244008347054620040cc88f30f7623fc2d082e3123e188433a83a108960f1c23a41098906021c01580e108ce0e72070c1f50ee900ae31d802b0162051c17782f10906038433584af07a2114c56485f08057051c04380b505d204540cc863b0906104c698851b016207f419b82b10056099c157853514e2274a015c483028e0ba405881150c76104c6988087016a06640fe83370562146c1558467072a08641a58bed016618c427b81090b4a10ec1998b3700b600ac07181228433066428d883b11e608621cac483028e0ba40588115010e02d40fe83370a3614ec29883bb0c620e521ddc199106e086413a87ca872b14ec05881150332146c05984f702120c642bb863b082634c40a382ef09060fc42068b01143e1bfc19f84550cd60f4437785b307650cde0cc851b0f3e0c7c3d9853b0a621e943d780b30c62147427b8109065a164c57b874f19461dea18fcbb1113e23fc4bc8756856306641688267055e14d40d3819f07750abe40087fd128618c42a442678a621ff433b87ba83fb1d6c0fa87750a621dc433b875c83eb1d7440b84ae83c306d42a14115828e18ec24182ad054502d6058814705de0bc4241863b016a150408a8a77178d045605a85410c76))) (q (q (ReplayFast.packedGroup 6 0x55c01087b90aee00bc0be87d305f201fc31d87bd051a1df41de87c707e2223c07680b3025e1e6c29e85eb0be2023c0818ab8825f0e3c1de87310f9903b629288de818b00bc12c826100421ee40ab8003008603240be87d305f201fc12e879b0efa0ef43e3888f06c61b2c096828d0c62136c16e88190c561d3c4ef83bf0f9a07840c3818b0e6220b43e0408f8ad22dfa021c157000615dc017817d00d61f2c29889610086268c65c852114460c741e5802304ba09645b8835b0bd2171425c80508087010c1c88157000615dc01787cb0a62258401087b90c761ef40478379098a03142f580dd0ad216d40c185dc818b1f2c0178531000615dc0478b71064a2bcc3de819f018a00bc12e879b04b2023c3e0800300860e9c0ab85770f9614c44b082f900fe00843dc863b0dde0d8c44787c7067a25bc2ea408f8f82000c02183a70722055c2bb802f0f9614c44b080210f720be403f863b0f7a023c12e82590f360a341c9812f06c6223c17381ef0f8e0acc15a84ef0baa03b40e6889c825f0a341d989e907e62bc422a844501a227bc30c818d029d023e021839102ae000c2bb802f0f9614c44b0817d00421ee431d87bd0bd60a341c980dd02060d8c1ba808f0dea1cac09785c482070b9420040dd85ce0bfa047c241051a0ecc578845503de27bc1ba8102808700bc3e585df00060e040ab80210f7215dc0be87d30f7a0ea42af856b0ada010c04787c7031e06fc06e87c10ab20b4c5f5879a81bb14c44b0863b134632e4511802303a209640a7408f8a622584447808f14460c7412c8a1f06ea13ba047c531010e287c270808f1861021e1f8853112c20c8c67d8bf30dfd010e2af8157000615dc017853112c200843dc863b0f7a14840e789650986066402184e106320c8c06e87c7111e2fcc18a8087120503763e080210f7200bc0e78157000615dc4b0863b0f7a104c06e8507067a1bbc37a829306ea0b9c15940dd800615bc01087b905f201fc0df81c909b21e6c033877d0a221c6406e803b026e0b7a0c7c7cb0a62179c19c83430f820d3463c415785f2055c03f4003800619d4237877c825f130c4ce850718720cf42d880ef029d023613083d10e19000e33a877d005e05f43e9845308d211c41d48003071e12bc23e812e800700843dc863b051a114c0f7877d08d211c41d4855f005e1ea418d808d0f7a14940e783630db6085450281ff030a000c0e684cb031e1c640a7819903361f2c1e2879a83ff0c6c34d89ef0e4222920e7c891039e0b9466a41ef96e6075617382b4829f0a344ce890902920d8c18a86db0d36240c0ea414584561a1a046c7c1011a054c3e541038e5607342e2408d805e14ec18e808d09c2184c316408f88b61154246408d805e1ef433a831d1096114c204826507e6240c304402f85f201fc03580210f721ef43e781030f96039c3e9828d011a1f041a685350726212c3be816d0c7e11cc3cd819f0d361ab41ab8339028a15dc33886750b36114c2348471013a10241d4805107e6157c047802e828b138429084c10e6902361a580210f720a343e7806b0206039c3e987cb0efa0e4c0a286710cea166c234847107ce0ea42ff89870a3e1554046879a828b1df464f88ee8207198408140e981d20514243814e83b701ac073412f89261a5208dc4d3053a18ba04ac09503b6046c01087b90c76025414687bd025e1f4c151865516b2034406c8ac317c2286c2df840316b904be097879b0f7a00842d187b8825f00843dc8095051a04bc151877d01ae1d7406880d90f7a2b0c0668be10b7e067c3e58321016613d43e6412f83da00843dc8095051a076c151866d0afe025406c87bd025e28ac56180cd17c207a6359832683b71df406b81e90eb904be01087b90c76025406880d901ae0a343de8697019a19a40c381d7025e1b0407a41d78cae1964198401d803a008c0fc41d1852a33d20d6c4050c31018e2f580630bd106ae35f825f03de0d8c07a80f1056d065631d852d119d060e14a8a9482ef137c45240a58772103a04aca310043029401082cd0eba035c165879b012a298c154409580420294166875d01ae025467287d109b60b2c3cd87bd030605dc4f38cc3082206840cd839b14121ba45a84177804205dc3be4183814a0084166875d01ae1df461a817788ba05ca0b3c541163904ee09d8304814b008405283048277059c3a040a5837a091440e408f87360e5c1ad4063814a1432010c13b08a6018c3ae80210f9e023c3e58b3f0fa211740abc16d0ef904ee01087cf011e1f2c3dd813b0fa218c459f805d0fa6193434785c90efa27f423483a88277008408dc7bd0e8d040e15f815281fb18c4237866e8043008459187ba818b047434d408f80421eec591806300421eec29b81a309b61ef4073877d0fa619341258bef05460aa419283230aee2084203871f0e8e16243e8855f0d1e19d440e808f027502de0df8aa503bd00b6281850704820742010c07f052e1e6c167811b0f9603140eb80fd004200b43e9884f125a1c64142855c805b01743dd4021821a1eec3e7802d00421f4a016c79b018a075c0df80390826046c3e5800701260b3c14b884f125a249438c80e3016e00b207ec0c5037e1e6c08d87cb000e00e416785530aa21f0401687cf01c6249436b87d2818b1e6c08d87cb000e00e416782970bc61f4c07e85530aa2) (ReplayFast.packedGroup 6 0x18ec43888c302920382077c0a3008e006c08681c90a5a18ec0778509022e17bc1a88145084219fa077c44f003a028c023825d000603bc40187fd01d21e02077c01b008e05e205dc86510be080c0a9401d8146011c00d810d039214b431d8049032a14244618615029203bc09983590d86007419d80f5017603f200ec049039214b431d88c30292045c284801b021a011c0998257069e1aac0f98053003a2292099c1170bd617bc2c1835107a610840a2411784be04ca07ec3510bde07cc45240ef803614b40e4810d0146012431d88c30292065430a81fb06b21b0c08b863b0a5a072405181fb04ae0124461814904be0c540fc887101de3252051c0fd014506260ca84cb024b0a3415188a7034204920c1c5950b522ce207ec195061e176a051c093008e006c0e4852d0c76028c4328881179220f421c83e3089e21dc2a7836f008a0a4c0fd40a38146011c0f6821d10ea339419781d88147028c1028047089e062407e8047039214b431d818315c214220c4c047003605b43c840a3808e0814527885f01fa1e32026c1a3003a065a024c52d1125011e0e4852d0c76230c43881950a12224c0a484cb008e0b94026804901de105c051825d04b60d3c50e40a3963e07ec34e8c07062901362968893008e065430a81c9118618ec284801b021a0b941748149039214b431d804d06e61b0c08b404d8b22028c02681410d720cf20a0c8970961045e07a80bb114d011e02381950992132c3068615039214b4449844f0c7621c400d810d114e0a8c0e8801d192a1a6c24c863b114e074435f80f500560a8c0018117057e05040c488f1110106265d8880307fe1e5a0a0c8851762220a08bc63b031208ec0d5409d8b4e000a023c52d089e18ec4388047028221da023c1950992132c29688930392230c0a4844f0c7621c400d810d0cc2045c02387fd05ca000c0ce8875156a23fc33a859b08a602740ff8362833b09740c44047889e011c00d4189976607ec2f585ef01460e5c0a2858b0d6e1ab208bc44f0a5a224c00d82ab19321ff4023c16b0f21006e00d8047039214b407588c2808f006c0e4852d0c7633ac43881950a12132c29681c9027a0cf4377869b008e007408b41838c62166459f854f07c617e423584650c0617d4311830a8037006c3bb8763028305042ed819482830a340e4852d054a065400e8be10c1a132c33484610a15006e227801b0ee104960e88baa820f0a2404b40c1898616dc3208bd11122060c19e86f50de21b7c30485e90bd60f44131409781821d8413780971466031e4788002812f025c00dc00300361d6204bc1bd018e1de448788af04e2113421280030b56025c3ac40c780061dc4063877507621d6c083812181b22d92083c17f07621d6c3b1863f037a049422383b515e6041c090809d0d5e1d62090c6ad00a60d8c68189f2820f121c5808120812f03043b08675012e2e440a040c781822ec43b880c714661d6c29b8763020e15dc2c7859f09ce138c0ce8a65084a0c9419184c501a207f2083c7610cea05fc3ac809708e211a40b786ea818f216c060c1070eea030400184790eb224e450281890eca16ac1eb87710a620c343bc82f90eb60b64519825d137620d2060c297061a1de417c86310eb224e450282dd0f6220740608453012e087c0d289450ae2026c3b283ef018e2a642048423063224944da82d8820f0c343bc868f0b92041c3b88b3f012e1d62083c30d0ef21a3c2d786910e720a5c17c8059020e147c26187670a0a06fc4ad85e302b60b643a887930aaa18a40cc806485730c343b040bf81de02fa0bfc17f0ec205cc3ac417f82fe187c18687790eb2000c2378c750cea16ac212849517290ade59b80b715d505fe339817f056b31ec00142b387c608a430042af9596000a14dc2af196a0abc2ef82b30c360a6c33742b38d220abc24a86cf08490abe237875885371dd4102c5a1000505fe232829a820f0abc290857700060acc02c864d055e14ac1a584c309b60a5c34786910b5e17442e4850504d606fc19d82c105921db4083849d084a0f8415e82cb040a0d840bf42b38c9a0abc34786bd0b5e1db419d826a855f193439c429b88d6109214cc2290ab10a5647f80028527094c30182858b3a000a0f4c8cd0005009656186690cda28ac5088657073600940f4426b8c6e09aa13ecc4102c909ee54188290aee13c2138c56b0ae22a04338426981d6044a133c6710c36152a130c3a3000506be0d7800284b3005c00780150625092e0358770848b0ebc18b423f80d61db2117c645180906ce0d98002845732ac3ce4219843211ac2364219968211bc55842158c6e26ca05ec485017900061f18000842718742cb8acc8417115c660843483cb117c5ab40d5998616dc0c1896f0a0607942848613099608fc39d840b08122ae406a85e9073616fa104c6a70005080613d8002839f190c19d8b8d10c1063e13e8002831b1be4294418389022ef20abcc5d079a110c258414f88aa1022097c40907ea0fcc2df41038486182a076c3490d2503a62378b0881b7117453d8199186a036c49d40c982c21c02062c6bf01e902966058050812b151c010c0d71971000e00187bb00421ee414682a501ae1df40b5875c811f0bc4074407f8bbe23cc2aa85fa80871a6c052402f8afe14c45f84003800602543e84003818a000c02180c90882)) (q (ReplayFast.packedGroup 6 0x1e64174879500721e341c7806b0ef61d643c189b7063a034450f804108a619cc30e873102c900e600084db03b61e641c7806b0ef61d6417c878300721e1c18e884b0d7a010618e853100d602341e5847309160d6a01cc2d300ce10dc1a185e5073e2ac200ec77b06ba1e02000c01d0f0218dc02e879900722eb402085df00021dec00d8b610b5e298417281050d26170c3c6847d0ad2159c1f882ad0c31000600e878100ba1e640008797008200e44ef8199040a033c14a86750b3606241318621089601cc55840418f2a00743c08039175a33ec04c831500021e5c3c1811d13be240c4d74039803a1e0402e87990efe1934000879700d61d643c1811d008202a4024834b00a61dec01c805b0d421a6c361805700fa03cc5578b3680b7061414782a30332067c23d87910e5e02741e24057803a1e0403587590efe1e0c08e8041015201241a580530ef600e41f8863706020bf411d80bd06c5014e035852d16c21fc434e8a090d361c1c35580531646015c1b182fd029a0f5202bc255038d01263bf801d0f0201ac3ac80490f1a040402b80390ef5015e00e878100ba1e6432681ed015501263c3852b008200743c0805d0f321dfc326806b0c6e1e0c1f88ae10a7e073c513848500ad01063bf804100921dea02bc6150996258c1524049803a1e0402e879900d61d643268048808300743c0805d0f321dfc326806b00ae1d62000c01d0f0201ac3ac8783000201746708799023a19b433384610c22075c1518c950ef601043bf864d00af0b3c51a8164808300743c080010cce18441518783023a19b423081d712061b3464a82a501b206a40c3877b0f221b04561863719c201ac3ac899d01ea03c42098041012610e4033855300ae0dbc3ca83c30a4a129c2f84041803a1e0402e80010c6e1e0c3c38ae110c2289c33686671586052c230865700b5000600e878100d61d6431b878300021d1c508811d0cd215fc2c1857b01b218443068659054600940eb85bf192a1b040c3877b105a03d448a400180821dfc00e878100ba1e64326866308b2118422e845300d61d64054811d038a0004167877b00932c8c13e8794800300743c0863701520a5c02e87990c9a01ac3ac8783106a249421780e30f1a2cdc51383f115c211f430c84390d2a0a3c000824f0a16157c11140418cc61164230863701520a3408e88a7038a22e200ec01d03da0d643cb86370f06030c3ac80410caa01240bd845d003e12bc4e18a830a4a03dc06a857b16d1012600e80c30eb2035c08880e313f6204a020c01d06b21e5c061875901ae04440f687830f3201040bd86bd03f201243bf404181ae004c31b845d003e2f6c25789c30a4a03dc020834881870a0400ec3590f2e030c00e81090eb233fc0bc8b7d0f19042606b801d06b21e5c08880e30156194c0fc878d17b605ea00ec3590f2e030c3bd86370efe02ec084801b039229843ca8681003a0b5c600813a803b1e0c086801c81871e641ac8797023a0d8408680d7153e32dc3bf864d0d7a030a1b0c7990ef60be43c1875906d21dfc1468361054632543714369903a0b342e7883486c318dc00d81c91912298407e801d01e20bd21acc0c706b1040e309810286b30d841ac87950f22147c3bd881518fa25942bb867508a6275c06b8759009a058c3bf435986b21dec1b0c26f0efe0d761408aa086b31e441ac877f0346006c2d6896486b30d64004875886b307b41abc815131d0d46352815882eb0a5c0ba434f807e143a1a6c06b10090d260a58490866f0be4146873c83ab03c40ea4243825a281411882430711070e0e681c30f390cd60358776866701ac3b340c3852e0b7406180aa865f1eac3ad8bdb0f690c9e01a87b28497005c125431f8c62169437d4317813a13e2187c7d5061701ac3af42ff95e6139c4dc84e50b021734263812e84970054007806b0ec9060e12587fc8007060c001427b84f6000a109c213000506360c6800285630ac400140e981d2000a0a8c15100050bc62b9800285db1bcc00142e98c92000a171c6b100050b862ec8002858f135c00142c3948e000a004c00900050b061e08002857f235400142bb8d52000a149c979000509fe3f3800284f317b400142778a4e000a13accb3000509c633b800281030204001426385c6000a12fc2e10005096e38d800284870df400142418ed6000a11ac3dd000508ce6668002846311e4001422d8e9a000a10ec8c10005086e5078002842f1be400142039486000a0fec99b000507e64c5800283e7247c001406f80de000a0ecc27f0005074610d8002837b165c00141b78b2a000a03ac075000506c613a8002835708cc00141a58462000a03cc079000501ce0398002833b16a400141978b56000a0cac22d0005062611a800282a706c40014133836e000a091c2770005033e13c800280ab033c5014035806a1e5200fc0d714f611744f5801f00a900d60918133006a2002099c14502661dd406b82cb11a5051609188008267048c0b58800824b0bf40a6805a822f085c00140fd8482090c48440ef829a244a026c1c9009a276a070c7d500721e7a05dc5b70035028e32d8b5a804f30cc017866d1326009c1cc819f0a1501263ac80eb0f190076146812503360a8a00dc01b003a104c08681c90a5a18ec4388188803b007422780a30a5a072407781fb0176095c12f81f90092) (ReplayFast.packedGroup 6 0x1ac3cf40e78a36060c07384c30ca219e407f83550ff103fe388823e81db03fc10280ed01ba2aec00b800f002a092c1888313020a11f424b849b15b60404337861b02122474430854482130f8c62089f08203037407f8100820b037407f8661043203ea080c661043103ee10280fa81ff081424a846501f722ac33740ed840a03b425a867481ef035c15481a305da1e7a078c6910d26186c2f9866e81db1a4430d84bb040a19ba073c3330fe503760468cb4818708fc3fc408d88de0002040c46508d62b6a03bc46b13fe1a3a017c59b03b2087200cc16d053e0a7401782970f0a05ac39b80191a2600ea00cc29d005e0a7c03b871d051605ac39b82970f0a030c00c853d04ba0c1c31386210c56020404687a301ce0a9c0fb80d901a2037423140e7862206640d183170e59030e14f802f053a18841838081052a1e8a03bc29f053a00bc14b878500ee00ec0b58d130e6d01de14f829d005e0c1c14b87850c4e1884145862b00ee1e8c040c0db018607d203bc1ed060e0c4414a82bb0502006439687370a6202340748325063a14c4151811d19f603c2038c6910075017602e803a808f01c4401402f8f9a03dc023802f0c42097c040800e805f05ac07c815d005e01dc03a825a80ef01dc17d803a80ef1f34313807708ee09343474077805e011c3e68075022e04cc12181ab033a003a017c7cd022e11dc121816b02da1f340ae80e701f6011c0078077022e00bc0768249034903ee073815d0f9a189c2e8869501fe04fc22480fa81ff090c3e6815d008e003c03b80fb822e0632073c10d01ce00ea07bc07501e500be2bb8075052e00bc07b40f980da1e7a017c02f0ffa21d459187ae805f293c19387b50f3e14c4017899306021374129823281ef1fa43f587e50a661e72023c7cd0c4e011c5c8803a81e7054c13c40478f9a087c31580470aea15dc1c6816d02d604340de80f703c6039c07940f7837a15dc17d80f3951a200a023c7cd02da05ac2d785cb0ad609241e785d700760a5c02380d58faa05f43f44047808e344c13a879e8173151401d40ab8d6a00ea00ec43700ce15542a68365068600742f28748812b19cc23285f70ce101ce0778bce807701cc146803b0549021e1ec828d054e0d4c04a8547033e010403e815901fe044a03ecc0b13d500ee01d8a6c80b7066c0e088a5021e267201dc05b10f200ec04387b680b701f402d4087949e01ca03ec03b0f6e20ac02981f500f500ee01d807a80a310dc00ec365003900ee06a88850076031c43c403b81aa221400080ab0c4200ec2bb86750586178201dc07303da01f41938531051a0e4c0008281100a20ac1188753021a014441f806701d200ec579831912ca021c2ea886680770c64039882b0332137c4b0804101e202e43938075007503c60cf828d00b2240c44e869b062a1bd436982e703de223c48484ef067a25bc0e940e9851a0e4c298884b05fe067c481889d01d225840208bad062903a62bc858109de04ba028c531063a11cc4ec884b033e240c34d86ad00a2055c304896080fb035403e888481b733842bf81f481ab20ac0fa80d50502201206ac07317f6026467d8bad17c212245b140c388ba270c012407380e61edc3f6826f01860d343bc40c38fda02f61208000815719cc33881bd0bc101f62b2800080f705b4000407380e62c8c00088830aca221441581f50ed101ce00081511009016e063888480af03a4000404982e60002020c0fd0bd608e411d8908807315dc0ca401d85a6019c08a80fb0e95000600e80390bbe01043cc82fb0f02012400081790eb1000602b801d007201043cc85df05f61e0400080d70706229c3bf4057803a1e5c01c878300a61dea024c01d0f2e01044658798808300743cb80410eb22dec020875900d61e04000855b02f50106024878100ae1dec00087570362128c0204057803a1e5c01c878300a7047456180cd17c20894198404980722c8c00e879700721e0c08e8ac317c2033419888570d9a00043bd80070efe0a344ef83bf030e242417384a7060100e6000879500ae00043ca805300721d640bc801d138100e601c88128083045c128403980721dec000838280731e5401c851b0a6e15043c8804100921d62020c787003a1e5c000806b01ae1e0406d82b280731e540008039007e01040cc8209050a01243ac806b0f02063c0f4807b031101263ca80010092015e3c0805d00a715143cc4049803a1e5c1428001031e0d3c3cc88cb02f101061518041131e1d62020c001051a1dfc1448611003a1e5c45a81790f02017439c8798807307b43c8881505460aa460b8407003a252c3cb401d803a1dfc00080390f020a5c14480090eb2010408583ef030228fa020c01d0efe000401c8781070600241ab8758807300743bf829700020a24035875900ba1e642a287950072171c3c8877b04ba2fa40df82dd12b603e41c386908073000400e877f00ba1e6414482970c621c2200ec01d149e26ba00ec0010ef600741388790803b007400084db03b61e642a2801d00d61d643bd863b051a0e4c020878700ce000416984db03b61e64174879500721e34298838f0f060124046805315621a4445b844d1231014e31d828d03aa14c41c883a1032e19d422983a506360dac19c83f719f61772024c001071e10e4348847d092a2f1c5588339073d010600084db03b6)))) (q (q (ReplayFast.packedGroup 6 0x26820f8c15f03df08b418241e782de026a0f1c6710ce633240de810119dd06ee03587f881db06ec076834483b301ac40141d780ea08c43d18193853e04ac16e415b82561e8a06fc0df0f3d0546035830c81db044c0b6803a81d305940c540ab8f6a006c3f54077815605cc03b40b984962aea044c16500e101de12c81ba80d3002c05c406182e6062a007c15b0111002e10281d700c208a403b800f001603a40a8801507b6167c4be80ed0cea078c25983a506d601a40b181e70ce2187430d81f082a3163c68086ec81d3018411480e9099e25f412c858f01da0542074c077001e018411481f3002a01841ed82290b3e180c13980ed044d01de030822900ee03a40f981f5002d03a61148193099e03a44be801680ef0ebc030822900ee083c0dd81930c3603a4664801680ef018411483af0852005c66486210c3631ac0f8400f80c208a40f781d900ee07cc00781f587b6167c0c7860283e7163c133407780ee0f9c1ed8151001d01de11480770dce003c2cf832b03c6180c2fc8247099e058c21e836683b301842a681d9001d07be030838b048a0c4c188837f03de0a642598229040a03b40af809a83df0184114807715b600ac56e81630d4610f41b3836d07ce01a2030c061020219cc0f4c6210215075e080867480c3075c2c7842900c1078e1a389a683af075c0ec891c83af0c0c2ef81e3117a075c67741e380ee076400b8015001e0c1c31f8af7068e0a0c2398199040a07cc056c189015a0faa0ecc59f03af06a433a41d58cea114c1d682650332063c0c441d3900201dc40141cf891a13820e3c60302c2085a05ac2290169070607b845081bf037c2bb81c10ffa14dc61241c181be027403640df81be1d8459487fd01ae01b44ea86311241037e06f806d1002070408081a905822aea0e0cb3f0ffa14dc0d18ac917dd037e03d80df01a2036429e87ef03821fc444e86f5038e06640d187fd19ca027405986310a26114c27c87f306320f2c50f8b18838f1fbc06f80d101b214f43f8889d0dea07044ef87d5038e1ff467281010352080c55d41c780b2277c3ea80d101b21fbc23982ff15e61fcc19f832302e211041fb87f90406163455d861f199107063f781c081bf0aa43f780df0383014c40140df8346037c3fe41ab835206aa0b8c2a90546036414785be8253056408840f3825204ac118873700ea03cc0b8809a836b01e40c441ab82022aea0a1c179031500060a1800082c30584000417182e200020aec15d0001057e0af8000827f04fc000407580ea00020b7c16f000105a60b4800082d705ac000407980f200020d4c471000104a60948000826f04dc000412b825600020c6c679094900ee346803a83171a3c01d4183892600ea0c0c4a1007505f624e803a82f7128c01d41798ba200ea0bbc5c9007504e609c803a82e70e3c01d416d8c9600ea0b2c64d0075055e309856282a31bac03b414f851a0efa0a6c6470839052e31a868282770bbc11e413188c20baa097c53b13b1049e1f9814e81df1954342403d807e00f2001c285000503a62c7881e819306d41e240bf806a337a04cc0c90001017624a803a803301ac0bf8005800a12bc012805d01320be40988019114d0266000806b017d006600082f908a6101c157801901d2051202ec02500ba0004035864d0482025a012c025013100160128005013301ac3bb802f825e0002002c05d000a1934557400580ba0094000806b05f2001401781450262026405fc12f0ec50266077805d0cf2000417c80bf0032114c3d481ff19f60d8a00ccce5030600640968098817f0a34077853101d20e4c67d80bf0f5225842038176817f0a3418a836306e61a7436381ff0e2a0fd406884550922049c05f413180020c3c097c019025a1f32017c05d08fa00bc00082f9061e0064651867b1036186c33a8b6d187500be4ef819900ba0004102802f0529026667281830032060c0b486068117132c42e4005851e11f400082f90546067c0458005028a22ac14a4005851e0a8c0c3899d01de062c0cd819f054a0014000806b013233ec1b98ba90cf211f402c83f108fe186432f855f0ad221741c78695094604bc3e68cdc825f0984138870f15ed022e3e287e480df022c171806f02a60622012c45d16a63384515894b0546137c012845d16a6270c0fa412d822e0b6a08ac0cf068e0ac2030c1d100c1044e24b803a821f195408740cb8002065c0de8cef08d20a3415280cb04fd043e13d80008217328c00040fb840a0a540768621052624d404d40ed87ce0a1a023c80100ee042c0238285000203ec55d800110020a14059812d19463274076874e82170b04400410990ca00ac3f540fb865203ea082c82500010406234800081f701e45d340f7825a0002078c4cb0c0903b6196820081cf0cd440140dd94f226a2040c2890b76203203bc20500ed008606e81db00421fca03bc07708ca19d203bc0770b1e19c431082c280ef01dc01d808101061aec36740dd83b61ff2040c081031e163c33a817b097a2dd2040c20501da19d203bc20500ee05e414d808100ee039c0bd408181ba0f7c1f185450d7a03c425b8465010222bc48e813115b903c61f4866f01e2186c24d879281db1984232821881cf09cc5394077840a03b4235831f07be27fc07d807718821cfc24b85af02720594301829b0306039c03580f681ff) (q (ReplayFast.packedGroup 6 0x27ac0cf8c0b025101fe3f7831b138e17f42df87f90abe063428b40719656039405185be80d31fbc5ef86e50bd6095c2c3401d91960132005c327009a076c01c801d0f6a1e7c102800b031e01c403487a5057a11cc0ea8603033202b2038c327055e08143ad898f033207da034c039009a1e7c0058147055e114c18d80090f3a00ac14687ab086e01343ce802b0f5600e43cf800b0a3e130c15782bf040a1e8410c81a9020200c430f8af7045e157c0fb81c3033216fc1918118803b01340ed801d00d201c403f804d007221bc15c407180720c7404b857700fe200c0708c29143d01a600e804d03b623cc193807100d201fe137873c80d323cc034832680e30a04026803910061fcc3ea80e1040a019c2aa82cf090601fc37b82110b5e147c0df82150295007602681db11e60c9c01c801d08e6066404b857700e206244378777027e0aba04bc0390a6a02f2038c57d007211cc0cc88030cea06540e881aa803b01340ed88f3003a0a340348a250eee1d9c2aa80fa80d3013440187f3057208144c7807f0cea06ac0cc857103290076026802b03b601c400e82d100d204544328051107901c6026802b03b623cc23380390a3e130c026863503b6200c3f987f9040a019c2aa843700fe16bc1358505067206fc162820c80df05bc04d811705bd010e31a828d00b6034c021406180722ca415c405d931e340404b404d80ba013401c806f00e214640304093826e0b7a030cb2900c101c6026806f00ba00e4038816b012214643ba4091831e0c12038c07103da01bc04882d701130a5c04440918072013402e8519007201c403782cd034604b2046c62103d20b6c0e88424811305bc04a407180720134037805d0a320186193816f024e189c04a404d80de00e4026816b0eee2ca43bb88270f6a06c418282cb0fd6021c19387eb0eee035c0af816f0222026c075817903162192026c06f007201840f68155009a07c416b8b29020d01360aa8061007214dc59481a318fa085c026875e80c301bc02e803902aa02440348327017e01c43d0875b010e1e74044808d00c2024c08081a915ed024e33a815303e901c6137807108a604040d48b5301261d7c56e80d70636279c2af81cb15e2047a049c26f00e2114c5a981a9020201a41938087011a1092038c069064e024c33a8197037a01c40f48adc80e319d42bb88e900d20c9c049861f010e19d40de81970aee01a41938173084a010405e876702861db41f8807108fa1bfc04f83d1180e06e405340938ce219cc080817705e1024602e815500de00e4261851f01261e8410c875b01ae263c0d3819f15e2055c1938091010e109c3ce852109c203a404487a5063216bc23e89eb096209ac0228a5e82af186c093409384de05742ef851f098606c418281810ebe1f5c0a380d7131e072c5788199033e06d4213852109c21f6c0ab8319147e114c614867305e2186c04980708303057428f81770c360604229842d00e1060628f84c302ba05dc30d85df0cea15dc0cb81bd0a42138447480710632021c0d88305084a1d9c049c17d02de024c21e83ed040d05de15a88d1199219cc4748101010e10920aec327057e049a0aac16b00dd054e0c081e6828705f438180da825f057c0f3412d866e0a8a093c14300e205540f3401d803a1fca037c12d00dd036e0b983fb02fa0d0c21840bd863a049c5c3845b038101be10080db00de00d4102820f0cea06ac0bb82128103038c040406f8072036c10080bd03da1fbc04387d5021a08c414b810b0406025416e85f700de02e2043c0d70a62021a05ec05d0072036c1008761025e02f43ea4147864a069c473412b87260474151819f120616fc304845b025504c60b4815d013504be4b9876103da1fbc1468393014a1fcc118812f0e6e01d40a9835f03fa2aec0d58000825f0a7c098412b86462e1a052c531063a11cc4258127025e067c4818a090c121aac05240db828e017406d803880df04ac037837e803b00743fc40db90061fbc06d4201840204b43cf41f5832e07d210cc671075619ca100c1cf0401085e0b28096840304b4100420f8ce219cc08088ee831705b40c5420180721d8405e8cce800303dc0004147804a0172098c169012904b6002805c8197009407c406182f6018205fc0390a6202fa046c1730306062a02ec04900b900ee2d7803a80bb00e4065805d011a01ac03d817f047e04b4098806b0ec61d1c22c8461023a02a46198171033e16fa098c63902ca14c414b80e900e216bc23e82b6825b01ac0bf8763028e1d7a04ac935025a026a013c57f0a6223a4013408d822605b4038405d8262200c04680950cea187c02e85f6826300e43f7807b0ec2263c098819f034e30cc28541f5837a2bda065c07b0196078e3cf806b0eb5032e03d81e3019600e20bfc17f0eed032e035817f0196039a0f1c07b0ec2073e594803883830c7429a81cf1971032e0d18220807300e400281c08073070406588770ffa11740b5816f02be1dc466e822d0136279c61a8117033200e20e0c1c100921ff20e0c06b00f61dc2065c0cb0ffa001406587fd03b602340f186750c3e06f40cb8cef00bb01740e041b5832e06d2065c1f5037a065c67780cb19ba229c08287e4819707d400480cb0fc9053606b828d029a013c13441f582d607d20fbc18f027e06220faccdd185227520f9c3fd02b2) (ReplayFast.packedGroup 6 0x3c3cf80470a7a2d645628031165601a4019c8c90af60cc2018c635002603bc5068b030a71003e00082b90c6a0a5c0ef80bd015a0ce40dd8081144d002e02480038006003c005800105120a5c1c188cb0eee20f43da80d70a82013c4d080e3059206fc0b381fb0332094c02b81d70311002e0008003119602dc02b8203168200c404d80a500c23274072815a80070414000c0010016000a011c0b3027200fc02183e3013e00f403b4011809a024a001c001006e00cc001802300fe0514008880316461ed2008c07f028a004459180de80231e7c3d0879d0f4a33ec0668ac30021008e011807b01cd008e0388145004601ec0068052804701c40a2834b00b203fc3cf87a100461e7203fc03f008501c609c804d0169015603d813d0571010e0b980b3027203b2008cbe10a760bf41d982e70e46129c1db85c50021008e14689df023a229c0668ac317c2049401183310a161bc43608187067e103407a40378066000400b4033800201ec001802785722a7c187401780660262001c0490003000400b80028043066418c806e802f001407580de8007000400280b3100603e406080f30006188404a812302d202bc423400380fe01c418c857708ba28a45414001818e000401b80030fae1fac3ce80430fd21a7c06b816b0ebd000e01b800100061ed400b883d104e01540218881004e008200bc8270f6a005c4328055829a00860b58776802f02dc05980b10ab202b40728183037e267407180db00ae005c0188060800700dc02c845d16a6000c02a808d00421a7a046c45d13861e9202ac45d000602dc02a869f01ae023c0b580b30eda08c450f831903261d9407d809b011a01fa047c31b051a104c05880ad030a06fc0ff80c480ab08c4058816b065d000e00e80670005009e1e5804f132e2d7c0134043827200fc026818f0bf500de000812f006705cc0bd80be804305ac06b89c30ecd0056146863501ae023c06988a5158a066c01082ef081d0006000809d000200e433840018002003e01289ec8003003c0b58001002a15dc5468056802b000400a8033021e1ddc41387eb107a1ed406b804f0a822b1402a8042806703cc0d8810701d1005611880b101e606c407480a3032a00c418881d10029003e4658108800305ac0008453003a15dc4ba87df0eed000600e80010aee2574084400183d20fec1b280b30c5e03743a7800105ae02c421f800f03dd000605980e101a200cc01b8000801f127c007842a8127024c083c033031102fe0ee80be80af01d40418b40808b011401a400b80ae002a010c02103e5011e023800a81f704cc00540f784ee002a079c1b30015027604e800a81d709c400540e9858e002a001c0030015031e063800a81cb06bc00540e185c2002a06ec11b00150216042800a81ab00841bd403d807a002a068c1e100150326010814e81830c8400540bf8c9e002a05ec6c5001502ce059800a816f09b400540b18aae002a056c4d5001500fe01f800a814f339400540a58a2a002a051c0c90015027e17b800a813708d4005409780420ff2049c2090015021e548800a810706dc005407f89ee002a03ec54f001501d60ce800a80e313cc005406f89f2002a030c4fb00150176268800a809b0a1400540458aa2002a01cc631001500c6194800a8057154c005402786821bc438981408043136c005401d82be05bc116809b022e024c0d2400b803a01340ed802b100600840a282050fde00e4013800b0a6e068c09080a3164e19d42e68a41035600c4204855f00c100ae0158027003a00840058045039e00e4013801d0042002c0d1806f15c615dc038816300b901c6004877480df05d40834045804e0074010800b02d6073c3bb402b804201340ed873d004e00e400e8021149e002a010c039009a18d40138531005604340538045001a01bc0ed879f01ae072c01885df013e01f406e80211862067c0d384dd00e207e45ef81350bd2018c05b85eb0956307403f406f80de00e42988045014e00ac04f80dd033201d2038c039009a18d401381cb006201c40154075852e09bc1018935020a08b40da8af680df0114053801d04de1ed2022c0a70056013401c85df03b601143f7808701a90116022868b0055011605380390056021c3ce81b10a62011404f80dd033206d41318add00cf03dc028c15f00dd011601c80a70056007404387ea805700ac155804d004e076c05380450f3e0ae40708bcb01c60b3c4de8130808b029c015804504de1d6a022c009005701140268039004e14c42ef81db014e025c3f7879f05720354015828d07261fe405287f30182019c1698437068601441b282c50bca0e7c03a81fd0105025e0538097114e1e74140875e812f029c04b80ad0f420a043b140ad8542034402686350072009c2988031120604ac30484c50cb606b45b8409781b2034404b40a7807214c40d18121012e028e14880d1054d025e013804d007214c40c8803115e60bfc030c32302e1011600e8777003a01340ed80b0803b0074013c07b00920134030804d03b601243cf8039004e0c9c03d80990572035c43787f30aaa27ac02281f9061e0b544e988a4804f025c0138038812f012402681db012e1f543cf829701e60b7204fc0390a8e185c4d584df131d025e02681db0092074c02680390a62076c024828d07261fbc03d8099057208dc06b89a90a8e))) (q (q (ReplayFast.packedGroup 5 0x3c185400780061d84003800b00062a7c3ea400780061d8400380f9000600e406b809d014e114c0d589e708220174010400780061d8400180d7001a029c2298007035500360018cb710050026026807d07c6071a003c411063203da002c0030002001c06380e7028a0ae432a8b590a4a16dc0a887ef0c7a035c009800503c602ec01986e4800b000c07981ed0572001c0a28151000a2a7c18782970406042c05c807904f20262002c00101ae18f42db80ef165614945c0800513c6040c1794005800219540f2863d0b6e1494438814b090e082c00b857b06ee1b4400240078006054415c80070012002e0fc8098800f035c0058007142e0aba005c0030bbe1984036801e8013000c013400780060762002c0010c6e03240e6808a8007012404480c702d600040048003000e0be41848029002a0f2c00280010ebe1d6c5eb81c91912298425f800a800b00042928007061200a400a80050fd602ac3da85b903923224069805b06a1001600083cb000e00141158bd30fc200040b68525003a15dc03a80830bd2003456e40058002001c18482f9000a023200ac00705f220f43b387db000a1e92006c17d00750026063816b01120be439e800911020c9c41180050ee90026048803105ad000e00680150006027405384531386002400080070fb602ec3d281b101e6065408b8756800700340538453002a270c00380030ecd0056011800d82d60034137802b021e1ddc09e87b4801b000417c800d0b6e149401583cb0bde005401b80bb006900de08787ea806b000431e80730276143200ac0a1125e27ac3bb400d8062043c3f5800d0eee00543da4031800e00d414180108057001c087883c802303cc01a8045002100a6079812f00a204dc13c4007818e001a011c039041d000e06b8039013a029c22981010352279c2088199063201bc0438002802f0104031400f801e0002003c0070091003e0b28664800f05ac003400b829210ca003c08900020d2c00387770fd6075c06b828d00160b5c3da80ab012226a444081a1033616e41ec8ac5012d002e000802b036203cc10d827903d60834032805f044e1e8a003c45d00ce00742bb8075010630d406b8424800b000431b852d01a6016c0e4801b14c2322467580fd0292056434d869d00961b840fd86990b7a0bd2001c62b00ba1612000c0c70002000c0038005019601ea002c00302ea0002001c00b01ce000c0028023028a003400b805303c5001600580e7000a2dec3b0400b81120002001c00302a200040058803001e1fcc01480550f3d00a60ef8085018203cc0b080990e8a00a413c400f8002054415c80d70c6a004c32a87ef0556) (ReplayFast.packedGroup 2 0x5c4078850b01920364006400b800205fc00380cd15861d8c5f083310de204740b885250c6e0014054850b01e20cf40928b3706020bf40a484a68013000c000800700320094035817f0ec600140a280090e8e116423080a9001e1d6c16c87f10a16195c33380d50036002a007c0cf0021003650c802c8017)) (q (ReplayFast.packedGroup 1 0x1ac0bf87630c6e0014004852500a604745618be1019a05c4006800b067602a406181c50a1605b4089818700761412006c00115860cc436a86cd023a) (ReplayFast.packedGroup 0 0x2f000600040038019004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477830 : (runProg 6 (evenMask 217) (s2477830,get4 s2477830 0) p2477830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  intro h3 h14 h22 h26 h28 h30 h42 h44 h58 h60 h64 h80 h90 h93 h94 h95 h106 h125 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2477830 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4075,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1003,(R Z2112 u106 106),(R Z2910 u128 128)⟩,⟨⟨(R u7 Z314 7),Z4163,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1225,Z2385,Z3231⟩,⟨Z529,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z2613,Z3670⟩,⟨(R u80 Z808 80),(R u101 Z1891 101),Z2765,(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4094,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u93 Z1067 93),Z2201,(R u121 Z2934 121)⟩,⟨(R u7 Z340 7),(R u26 Z1296 26),Z2424,Z3323⟩,⟨(R u80 Z591 80),Z1728,Z2650,Z3816⟩,⟨(R u26 Z878 26),(R u101 Z1933 101),Z2794,Z3985⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4116,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1148 7),Z2276,(R u57 Z3012 57)⟩,⟨(R u65 Z418 65),(R Z1389 u95 95),Z2488,Z3425⟩,⟨Z696,(R Z1791 u3 3),(R u60 Z2667 60),Z3913⟩,⟨Z919,(R u101 (R u71 Z2000 71) 101),Z2829,(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z184,Z4142,Z184,Z184⟩,Z1202,(R u42 Z2346 42),Z3158⟩,⟨(R (R Z492 u90 90) u106 106),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z2562 u58 58) u178 178),Z3608⟩,⟨(R u80 Z788 80),Z1852,(R u37 Z2703 37),Z3945⟩,⟨Z954,Z2053,Z2862,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4080,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1017,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u57 Z2921 57)⟩,⟨(R u71 Z319 71),Z1233,Z2394,(R (R Z3235 u64 64) u191 191)⟩,⟨Z540,(R u37 (R u1 Z1666 1) 37),(R Z2619 u179 179),Z3696⟩,⟨(R u1 Z819 1),(R u101 Z1898 101),(R Z2777 u22 22),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4100,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1112,Z2218,(R u121 Z2942 121)⟩,⟨(R u71 Z361 71),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2435,Z3328⟩,⟨(R u93 Z628 93),Z1750,Z2654,Z3824⟩,⟨(R Z887 u22 22),(R u101 Z1938 101),Z2798,Z3989⟩⟩,⟨⟨⟨Z157,Z4120,Z157,Z157⟩,(R u71 Z1165 71),(R u101 Z2304 101),(R u121 Z3036 121)⟩,⟨Z436,(R Z1393 u95 95),(R u57 Z2499 57),Z3488⟩,⟨(R u7 Z722 7),Z1817,Z2679,Z3920⟩,⟨Z926,Z2026,Z2834,(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z188,Z4147,Z188,Z188⟩,Z1209,Z2365,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z499,Z1560,Z2570,Z3632⟩,⟨(R u80 Z795 80),Z1866,(R u37 Z2714 37),Z3949⟩,⟨Z966,Z2057,(R (R Z2880 u64 64) u184 184),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4084,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨(R u71 Z327 71),(R u57 (R u26 Z1245 26) 57),Z2408,(R (R (R Z3260 u95 95) u125 125) u128 128)⟩,⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),Z2642,Z3752⟩,⟨(R u65 Z840 65),Z1905,Z2783,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4104,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1126 u94 94),Z2222,(R u121 Z2977 121)⟩,⟨(R u71 Z367 71),(R (R Z1362 u28 28) u155 155),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3359⟩,⟨(R u93 Z644 93),(R Z1759 u106 106),(R u60 Z2658 60),Z3868⟩,⟨Z902,Z1958,Z2807,Z3994⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4124,(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z1177 u95 95),(R Z2325 u125 125),(R u121 Z3040 121)⟩,⟨(R u42 (R u26 Z450 26) 42),Z1437,(R u121 Z2519 121),Z3496⟩,⟨(R u80 (R u71 Z733 71) 80),Z1825,Z2686,Z3930⟩,⟨(R Z938 u3 3),Z2031,Z2841,(R Z4015 u22 22)⟩⟩,⟨⟨⟨Z287,Z4152,Z287,Z287⟩,Z1215,Z2375,(R (R (R Z3206 u94 94) u125 125) u128 128)⟩,⟨Z512,Z1572,Z2588,Z3645⟩,⟨(R u80 Z799 80),Z1870,(R u101 Z2742 101),Z3954⟩,⟨Z976,(R u57 (R u42 Z2067 42) 57),(R (R Z2885 u64 64) u184 184),Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4090,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u93 Z1054 93),(R (R Z2191 u44 44) u171 171),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z332 71),(R u121 Z1276 121),Z2415,Z3318⟩,⟨Z575,Z1712,Z2646,Z3767⟩,⟨Z864,(R u37 Z1910 37),Z2790,(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4109,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1135 7),Z2267,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z387,(R (R Z1366 u28 28) u155 155),(R u80 Z2465 80),Z3386⟩,⟨(R u80 Z682 80),Z1765,Z2663,Z3900⟩,⟨(R Z912 u90 90),(R u37 (R u7 Z1974 7) 37),Z2813,(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z180,Z4130,Z180,Z180⟩,Z1191,(R u42 Z2335 42),(R u57 Z3111 57)⟩,⟨(R u42 (R u26 Z460 26) 42),(R (R Z1446 u90 90) u124 124),(R u121 Z2532 121),Z3505⟩,⟨(R u71 Z746 71),(R (R Z1843 u44 44) u164 164),(R Z2695 u124 124),(R Z3939 u14 14)⟩,⟨Z947,Z2048,Z2850,Z4037⟩⟩,⟨⟨⟨Z293,Z4157,Z293,Z293⟩,Z1221,(R Z2380 u106 106),Z3211⟩,⟨Z522,Z1606,Z2592,Z3663⟩,⟨(R u80 Z803 80),(R u37 Z1885 37),Z2754,Z3959⟩,⟨(R (R Z994 u28 28) u148 148),(R u57 Z2080 57),(R Z2906 u128 128),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4077,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1005,(R u42 Z2124 42),(R Z2911 u128 128)⟩,⟨⟨(R u7 Z315 7),Z4164,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1226,Z2388,(R (R Z3232 u64 64) u191 191)⟩,⟨Z532,(R u80 Z1649 80),(R Z2615 u179 179),Z3689⟩,⟨(R u80 Z810 80),(R u101 Z1892 101),Z2767,(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4095,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1072 u69 69),Z2209,(R u121 Z2936 121)⟩,⟨(R u7 Z341 7),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2427,Z3324⟩,⟨Z596,(R u42 Z1729 42),Z2651,Z3820⟩,⟨(R u26 Z879 26),(R u101 Z1934 101),Z2795,Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4117,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1149 7),(R u37 Z2278 37),(R u57 Z3013 57)⟩,⟨(R u65 Z424 65),(R Z1390 u95 95),(R u57 Z2490 57),Z3427⟩,⟨(R Z703 u94 94),Z1799,Z2674,Z3914⟩,⟨Z921,Z2011,Z2830,(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z185,Z4143,Z185,Z185⟩,(R Z1203 u22 22),(R Z2353 u14 14),Z3166⟩,⟨Z493,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z2563 u58 58) u178 178),Z3609⟩,⟨(R u80 Z790 80),Z1854,(R u37 Z2706 37),Z3946⟩,⟨Z958,Z2054,Z2863,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4081,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1018,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u57 Z2922 57)⟩,⟨(R u71 Z320 71),Z1235,Z2401,(R (R Z3236 u64 64) u191 191)⟩,⟨Z541,(R u37 (R u1 Z1672 1) 37),(R Z2620 u179 179),Z3742⟩,⟨(R u1 Z821 1),(R u101 Z1899 101),(R Z2778 u22 22),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4101,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1123 u94 94),Z2219,(R u121 Z2943 121)⟩,⟨(R u80 (R u71 Z362 71) 80),Z1341,Z2437,Z3351⟩,⟨(R u93 Z631 93),Z1751,(R u60 Z2655 60),Z3825⟩,⟨Z891,(R u101 Z1939 101),Z2799,Z3991⟩⟩,⟨⟨⟨Z158,Z4121,Z158,Z158⟩,(R u71 Z1167 71),(R u101 Z2311 101),(R u121 Z3037 121)⟩,⟨Z440,Z1425,(R u57 Z2503 57),Z3489⟩,⟨(R u7 Z723 7),Z1818,Z2680,Z3924⟩,⟨Z928,Z2028,Z2836,(R Z4011 u22 22)⟩⟩,⟨⟨⟨Z189,Z4148,Z189,Z189⟩,Z1210,Z2369,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z503,Z1562,Z2579,Z3635⟩,⟨(R u80 Z796 80),Z1867,(R u101 Z2729 101),Z3950⟩,⟨Z969,Z2059,(R (R Z2881 u64 64) u184 184),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4087,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,Z2170,(R u57 Z2926 57)⟩,⟨(R u71 Z328 71),(R u57 Z1250 57),Z2409,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),Z2643,Z3753⟩,⟨(R u65 Z849 65),(R u37 Z1906 37),Z2784,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4106,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1127 u94 94),Z2254,Z2999⟩,⟨(R u80 (R u71 Z368 71) 80),(R (R Z1363 u28 28) u155 155),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3382⟩,⟨(R Z647 u69 69),(R Z1760 u106 106),Z2660,Z3870⟩,⟨Z903,(R u37 (R u7 Z1962 7) 37),Z2808,Z3995⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4125,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1182,Z2329,(R u121 Z3041 121)⟩,⟨(R u26 Z454 26),(R (R Z1442 u90 90) u124 124),(R u121 Z2523 121),Z3500⟩,⟨(R u80 (R u71 Z736 71) 80),Z1831,Z2689,Z3932⟩,⟨(R Z940 u3 3),Z2033,Z2843,(R Z4016 u22 22)⟩⟩,⟨⟨⟨Z289,Z4153,Z289,Z289⟩,Z1217,(R Z2376 u106 106),(R (R (R Z3207 u94 94) u125 125) u128 128)⟩,⟨(R Z514 u3 3),(R Z1574 u29 29),Z2589,Z3647⟩,⟨(R u80 Z800 80),(R u37 Z1873 37),(R u101 Z2745 101),Z3955⟩,⟨Z982,(R u57 (R u42 Z2070 42) 57),Z2888,Z4067⟩⟩⟩,⟨⟨⟨⟨Z35,Z4091,Z35,Z35⟩,(R u93 Z1058 93),(R (R Z2193 u44 44) u171 171),(R u121 Z2930 121)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1277 121),Z2418,Z3319⟩,⟨Z576,(R u42 Z1723 42),Z2647,Z3810⟩,⟨(R u26 Z866 26),(R u37 Z1911 37),Z2791,(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z87,Z4110,Z87,Z87⟩,(R u7 Z1137 7),(R (R Z2270 u106 106) u124 124),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u1 Z389 1),Z1381,(R u80 Z2474 80),Z3388⟩,⟨Z685,Z1773,(R u60 Z2664 60),(R Z3902 u22 22)⟩,⟨(R Z914 u90 90),(R u101 (R u71 Z1988 71) 101),Z2815,(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z181,Z4131,Z181,Z181⟩,Z1199,(R u42 Z2340 42),(R u57 Z3116 57)⟩,⟨Z467,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2541,Z3519⟩,⟨(R u71 Z749 71),(R (R Z1844 u44 44) u164 164),(R Z2697 u124 124),Z3940⟩,⟨Z948,Z2049,Z2855,Z4038⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4158,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1222,(R Z2381 u106 106),Z3225⟩,⟨Z523,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2593,Z3665⟩,⟨(R u80 Z804 80),(R u37 (R Z1888 u5 5) 37),Z2755,(R Z3960 u14 14)⟩,⟨(R (R Z995 u28 28) u148 148),(R u121 Z2102 121),(R Z2907 u128 128),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4078,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1011,(R u42 Z2126 42),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z316 7),Z4167,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1227,Z2389,(R (R Z3233 u64 64) u191 191)⟩,⟨Z535,(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2616 u179 179),Z3690⟩,⟨Z811,(R u101 Z1895 101),Z2770,(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4096,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1103,Z2214,(R u121 Z2937 121)⟩,⟨(R u7 Z344 7),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2430,Z3325⟩,⟨Z599,(R u42 Z1732 42),(R u60 Z2652 60),Z3821⟩,⟨Z880,(R u101 Z1936 101),Z2796,Z3987⟩⟩,⟨⟨⟨Z141,Z4118,Z141,Z141⟩,(R u71 Z1158 71),(R u37 Z2290 37),(R u57 Z3014 57)⟩,⟨(R u65 Z427 65),Z1391,(R u57 Z2493 57),Z3430⟩,⟨(R u7 Z716 7),Z1813,Z2676,Z3916⟩,⟨Z922,Z2022,Z2832,(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z186,Z4145,Z186,Z186⟩,(R Z1205 u22 22),Z2358,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z494,Z1558,(R (R Z2565 u58 58) u178 178),Z3610⟩,⟨(R u80 Z791 80),Z1858,(R u37 Z2710 37),Z3947⟩,⟨Z961,Z2055,Z2869,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4082,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1019,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨(R u71 Z321 71),(R u57 (R u26 Z1239 26) 57),Z2404,(R (R Z3258 u125 125) u128 128)⟩,⟨Z546,(R u37 (R u1 Z1677 1) 37),Z2639,Z3745⟩,⟨(R u1 Z827 1),(R u101 Z1901 101),Z2780,(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4102,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1124 u94 94),Z2220,(R u121 Z2944 121)⟩,⟨(R u71 Z364 71),Z1353,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3352⟩,⟨(R u93 Z635 93),Z1754,(R u60 Z2656 60),Z3854⟩,⟨Z894,(R u101 Z1940 101),Z2802,Z3992⟩⟩,⟨⟨⟨Z160,Z4122,Z160,Z160⟩,(R u71 Z1171 71),(R u101 Z2317 101),(R u121 Z3038 121)⟩,⟨(R u26 Z443 26),Z1426,Z2511,Z3491⟩,⟨(R u7 Z725 7),Z1819,Z2683,Z3926⟩,⟨Z932,Z2029,Z2837,(R Z4012 u22 22)⟩⟩,⟨⟨⟨Z284,Z4149,Z284,Z284⟩,Z1212,Z2370,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z505,Z1563,Z2581,Z3641⟩,⟨(R u80 Z797 80),Z1868,(R u101 Z2732 101),Z3952⟩,⟨Z970,Z2061,(R (R Z2883 u64 64) u184 184),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4088,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2185,(R u57 Z2927 57)⟩,⟨(R u71 Z330 71),(R u57 Z1251 57),Z2411,(R (R Z3263 u95 95) u125 125)⟩,⟨(R (R (R (R Z571 u16 16) u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),Z2644,Z3754⟩,⟨(R u65 Z851 65),(R u37 Z1907 37),Z2786,(R Z3976 u14 14)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4107,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1128 u94 94),Z2256,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u80 (R u71 Z369 71) 80),(R (R Z1364 u28 28) u155 155),Z2462,Z3384⟩,⟨(R u80 Z679 80),(R Z1762 u106 106),(R u60 Z2661 60),Z3896⟩,⟨Z906,(R u37 (R u7 Z1971 7) 37),Z2810,Z3997⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4128,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1187,(R u42 Z2330 42),(R u57 Z3106 57)⟩,⟨(R u42 Z455 42),(R (R Z1443 u90 90) u124 124),(R u121 Z2525 121),Z3501⟩,⟨(R u80 (R u71 Z740 71) 80),(R (R Z1839 u44 44) u164 164),Z2692,Z3936⟩,⟨Z944,Z2034,Z2845,Z4035⟩⟩,⟨⟨⟨Z290,Z4154,Z290,Z290⟩,Z1219,(R Z2377 u106 106),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨(R Z515 u3 3),(R Z1577 u29 29),Z2590,Z3651⟩,⟨(R u80 Z801 80),(R u37 Z1879 37),(R Z2748 u125 125),Z3956⟩,⟨(R (R Z991 u28 28) u148 148),(R u57 (R u42 Z2074 42) 57),Z2889,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4092,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u93 Z1060 93),(R (R Z2194 u44 44) u171 171),(R u121 Z2932 121)⟩,⟨Z334,(R u121 (R u93 Z1279 93) 121),Z2420,Z3321⟩,⟨(R u80 Z579 80),(R u42 Z1726 42),Z2648,Z3811⟩,⟨Z868,(R u37 Z1913 37),Z2792,Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4112,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1139 7),(R (R Z2272 u106 106) u124 124),(R u57 Z3010 57)⟩,⟨(R u1 Z401 1),Z1387,(R u80 Z2476 80),Z3390⟩,⟨Z687,(R Z1787 u3 3),(R u60 Z2665 60),Z3906⟩,⟨(R Z916 u90 90),(R u101 (R u71 Z1997 71) 101),Z2817,(R Z4003 u22 22)⟩⟩,⟨⟨⟨Z182,Z4140,Z182,Z182⟩,Z1200,(R u42 Z2341 42),(R u57 Z3117 57)⟩,⟨Z477,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2551,Z3545⟩,⟨(R u80 Z785 80),Z1845,(R Z2698 u124 124),(R Z3941 u22 22)⟩,⟨Z950,Z2050,Z2856,Z4039⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4160,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1223,Z2382,Z3226⟩,⟨Z525,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z2594,Z3666⟩,⟨(R u80 Z806 80),(R u101 Z1889 101),Z2758,(R (R Z3961 u14 14) u22 22)⟩,⟨(R (R Z996 u28 28) u148 148),(R u121 Z2106 121),Z2908,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4079,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1016,(R u42 Z2135 42),(R u57 Z2920 57)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1228,Z2392,(R (R Z3234 u64 64) u191 191)⟩,⟨Z538,Z1659,(R Z2618 u179 179),Z3691⟩,⟨(R u1 Z814 1),(R u101 Z1896 101),(R Z2776 u22 22),(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4099,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1109,Z2217,(R u121 Z2938 121)⟩,⟨(R (R Z360 u16 16) u136 136),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2432,Z3327⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1735,Z2653,Z3823⟩,⟨(R u26 Z884 26),(R u101 Z1937 101),Z2797,Z3988⟩⟩,⟨⟨⟨Z155,Z4119,Z155,Z155⟩,(R u71 Z1161 71),(R Z2299 u173 173),(R u57 Z3015 57)⟩,⟨(R u65 Z431 65),(R Z1392 u95 95),(R u57 Z2497 57),Z3443⟩,⟨(R u7 Z720 7),Z1814,Z2677,Z3919⟩,⟨Z924,Z2025,Z2833,(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z187,Z4146,Z187,Z187⟩,(R Z1206 u22 22),Z2359,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z496,Z1559,(R (R Z2567 u58 58) u178 178),Z3613⟩,⟨(R u80 Z794 80),Z1865,(R u37 Z2712 37),Z3948⟩,⟨Z964,Z2056,Z2875,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4083,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1020,(R (R (R u42 Z2142 42) u58 58) u170 170),(R u57 Z2924 57)⟩,⟨(R u71 Z322 71),(R u57 (R u26 Z1244 26) 57),Z2406,(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,⟨Z548,(R u37 (R u1 Z1678 1) 37),Z2641,Z3746⟩,⟨(R Z833 u145 145),(R u101 (R Z1904 u69 69) 101),Z2781,(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4103,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1125,Z2221,(R (R u121 Z2945 121) u125 125)⟩,⟨(R u80 (R u71 Z365 71) 80),Z1358,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3353⟩,⟨(R u93 Z637 93),Z1757,Z2657,Z3866⟩,⟨Z897,Z1957,Z2806,Z3993⟩⟩,⟨⟨⟨Z161,Z4123,Z161,Z161⟩,(R u71 Z1174 71),(R u101 Z2320 101),(R u121 Z3039 121)⟩,⟨(R u42 Z444 42),Z1428,(R u121 Z2516 121),Z3493⟩,⟨(R (R Z728 u16 16) u143 143),Z1822,Z2685,Z3928⟩,⟨Z935,Z2030,Z2839,(R Z4013 u22 22)⟩⟩,⟨⟨⟨Z285,Z4151,Z285,Z285⟩,Z1213,Z2371,(R (R Z3205 u125 125) u128 128)⟩,⟨Z509,Z1571,Z2586,Z3644⟩,⟨(R u80 Z798 80),Z1869,(R u101 Z2736 101),Z3953⟩,⟨Z971,Z2064,(R (R Z2884 u64 64) u184 184),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4089,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u93 Z1051 93),Z2188,(R u57 Z2928 57)⟩,⟨(R u71 Z331 71),(R u121 (R u93 Z1274 93) 121),Z2414,Z3317⟩,⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R u101 (R u65 Z1704 65) 101),Z2645,Z3756⟩,⟨Z859,(R u37 Z1908 37),Z2788,(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4108,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,Z2258,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z370 71),(R (R Z1365 u28 28) u155 155),Z2463,Z3385⟩,⟨(R u80 Z680 80),(R Z1763 u106 106),(R u60 Z2662 60),(R Z3898 u14 14)⟩,⟨Z909,(R u37 (R u7 Z1973 7) 37),Z2811,Z3998⟩⟩,⟨⟨⟨Z179,Z4129,Z179,Z179⟩,Z1189,Z2332,(R u57 Z3110 57)⟩,⟨(R u42 (R u26 Z456 26) 42),(R (R Z1444 u90 90) u124 124),(R u121 Z2529 121),Z3503⟩,⟨(R u71 Z742 71),(R (R Z1842 u44 44) u164 164),(R Z2694 u124 124),Z3938⟩,⟨Z945,Z2035,Z2847,Z4036⟩⟩,⟨⟨⟨Z291,Z4156,Z291,Z291⟩,Z1220,(R Z2378 u106 106),(R (R Z3209 u94 94) u125 125)⟩,⟨(R Z519 u3 3),(R Z1579 u29 29),Z2591,Z3661⟩,⟨(R u80 Z802 80),(R u37 Z1880 37),Z2753,Z3958⟩,⟨(R (R Z992 u28 28) u148 148),(R u57 Z2076 57),Z2892,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4093,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u93 Z1064 93),(R (R Z2195 u44 44) u171 171),(R u121 Z2933 121)⟩,⟨(R u7 Z338 7),(R u121 (R u93 Z1280 93) 121),Z2421,Z3322⟩,⟨Z581,(R u42 Z1727 42),(R u60 Z2649 60),Z3813⟩,⟨(R u26 Z873 26),(R u101 Z1932 101),Z2793,Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4113,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1146 7),(R (R Z2275 u106 106) u124 124),(R u57 Z3011 57)⟩,⟨(R Z410 u137 137),(R Z1388 u95 95),(R Z2482 u128 128),Z3424⟩,⟨(R u80 Z693 80),(R Z1788 u3 3),Z2666,Z3910⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),Z2824,(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z183,Z4141,Z183,Z183⟩,Z1201,Z2343,(R Z3129 u29 29)⟩,⟨(R (R Z489 u90 90) u106 106),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2560,Z3551⟩,⟨(R u80 Z787 80),Z1847,Z2700,Z3943⟩,⟨Z952,Z2051,Z2859,Z4040⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4161,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1224,Z2383,Z3227⟩,⟨Z526,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2606,Z3668⟩,⟨(R u80 Z807 80),(R u101 Z1890 101),Z2764,(R Z3963 u14 14)⟩,⟨Z1000,(R u121 Z2109 121),(R Z2909 u128 128),Z4074⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477830 ok2477830)
