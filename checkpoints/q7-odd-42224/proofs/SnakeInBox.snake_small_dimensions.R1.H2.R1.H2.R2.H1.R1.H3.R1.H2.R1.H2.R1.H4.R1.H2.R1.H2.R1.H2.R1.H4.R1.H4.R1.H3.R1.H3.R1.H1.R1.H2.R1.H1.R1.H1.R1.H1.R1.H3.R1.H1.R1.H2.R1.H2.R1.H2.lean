import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13087473688) (lf 155653) (lf 155653)) (lf 2751766563) (lf 5436448837) (lf 62129722712165)) (node (node (lf 647185) (lf 17047142526) (lf 647185) (lf 647185)) (lf 128654404575394) (lf 531472590289027094) (lf 974947)) (node (node (lf 17044108140563) (lf 139654083887216) (lf 17044108140563) (lf 17044108140563)) (lf 4093943829) (lf 69825364451415) (lf 572022031244836926)) (node (lf 6375596055) (lf 1630403) (lf 61029808365607) (lf 3195205))) (node (node (node (lf 2483200005) (lf 109961632350236) (lf 2483200005) (lf 2483200005)) (lf 1026915284316102818) (lf 663631) (lf 130307900350637)) (node (node (lf 3288473609) (lf 15033983072) (lf 3288473609) (lf 3288473609)) (lf 7449468971) (lf 1794139) (lf 1126035161941164210)) (node (lf 13745371906056) (lf 1107989974220062870) (lf 53332690051105) (lf 139654890127584)) (node (lf 53328528793625) (lf 1026932878649893058) (lf 9076870068535266164902) (lf 3342673))) (node (node (node (lf 1368199) (lf 13892911144) (lf 1368199) (lf 1368199)) (lf 127005875364007) (lf 62128917192721) (lf 69826572574823)) (node (node (lf 1204243) (lf 14362992726) (lf 1204243) (lf 1204243)) (lf 35737416622121) (lf 1810525) (lf 8389615723)) (node (lf 1269787) (lf 8389140541) (lf 6913024035) (lf 3162383)) (node (lf 123705863954589) (lf 468418346611163204) (lf 7047258153) (lf 3195245))) (node (node (node (lf 92919001391241) (lf 15302230116) (lf 92919001391241) (lf 92919001391241)) (lf 97318121808009) (lf 6107619411) (lf 1974385)) (node (node (lf 1677893651) (lf 131955757547606) (lf 1677893651) (lf 1677893651)) (lf 106114751766697) (lf 139103322218715) (lf 68727664902236)) (node (lf 121506840682637) (lf 140200551833775) (lf 486445941139456036) (lf 3244321)) (node (lf 1335331) (lf 647245) (lf 1080992019110461640) (lf 1597575)))) (node (node (node (node (lf 1335429) (lf 117657945423896) (lf 1335429) (lf 1335429)) (lf 6778331173) (lf 7315628109) (lf 62129722662989)) (node (node (lf 1216014783430770704) (lf 13893107776) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 792728653582860428) (lf 9076798002144061571270) (lf 811091)) (node (lf 100615582834835) (lf 4026826772) (lf 105785658223678075989245982) (lf 140204578693311)) (node (lf 12819112095) (lf 5167980613) (lf 4353927054535982596134) (lf 3260743))) (node (node (node (lf 10000343173) (lf 123155772080156) (lf 10000343173) (lf 10000343173)) (lf 25841275035683) (lf 1712335) (lf 132507057823917)) (node (node (lf 5436219409) (lf 16913031292) (lf 5436219409) (lf 5436219409)) (lf 11879702699) (lf 6241869851) (lf 974935)) (node (lf 84122774184073) (lf 34088887336986) (lf 53332622934048) (lf 3162371)) (node (lf 35736342732817) (lf 56630687899719) (lf 7047274597) (lf 3277149))) (node (node (node (lf 22541666230281) (lf 126455112319016) (lf 22541666230281) (lf 22541666230281)) (lf 26940786663461) (lf 123709085556881) (lf 69826438324271)) (node (node (lf 1812127763) (lf 15302516836) (lf 1812127763) (lf 1812127763)) (lf 62126769446953) (lf 8389369947) (lf 8523833435)) (node (lf 120407194837147) (lf 4362592303) (lf 15772459235) (lf 3293455)) (node (lf 88521223381137) (lf 128106595147973) (lf 62129453998121) (lf 3285391))) (node (node (node (lf 7379382255801213173892) (lf 17047060606) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560081976655523119240) (lf 981902380672499858) (lf 508967238281003088)) (node (node (lf 172051) (lf 126458870415456) (lf 172051) (lf 172051)) (lf 132504104607917) (lf 123709890863261) (lf 16980599021)) (node (lf 990879889489084564) (lf 1581121) (lf 128108474425541) (lf 3195173)) (node (lf 2886000675) (lf 876623) (lf 7315742819) (lf 14362402902)))) (node (node (node (node (lf 1335443) (lf 131951596797976) (lf 1335443) (lf 1335443)) (lf 95119098552483) (lf 14832738501) (lf 13429734148749317144652)) (node (node (lf 1302663) (lf 126456722931776) (lf 1302663) (lf 1302663)) (lf 1062944631225090188) (lf 9076798002144061472918) (lf 2023635)) (node (lf 118209782161559) (lf 100617327796375) (lf 140202833862815) (lf 17114833089)) (node (lf 14966579355) (lf 55530236715013) (lf 131407277777095) (lf 3195211))) (node (node (node (lf 11074117765) (lf 138548935098396) (lf 11074117765) (lf 11074117765)) (lf 1324114368627269666) (lf 1712209) (lf 139104127590605)) (node (node (lf 14026940557) (lf 117661166649416) (lf 14026940557) (lf 14026940557)) (lf 11745452199) (lf 14967087323) (lf 17114783975)) (node (lf 119307280507017) (lf 67074370387994) (lf 15101272273) (lf 3252619)) (node (lf 53328528744465) (lf 127008023060679) (lf 62129454243913) (lf 3277151))) (node (node (node (lf 9740205143287027277828) (lf 1491116) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 468396903785332744) (lf 8855446076609906966728) (lf 140203907735783)) (node (node (lf 10403094675) (lf 16107823216) (lf 10403094675) (lf 10403094675)) (lf 11216124826914795094032) (lf 6510321693) (lf 17114833147)) (node (lf 1286173) (lf 69823350956063) (lf 15772442787) (lf 3227927)) (node (lf 123705863938193) (lf 128107668906181) (lf 128108608659625) (lf 3187075))) (node (node (node (lf 95117487743109) (lf 1491023) (lf 95117487743109) (lf 95117487743109)) (lf 1400875) (lf 6174687300) (lf 508966138500743216)) (node (node (lf 1677893637) (lf 126459138850916) (lf 1677893637) (lf 1677893637)) (lf 132503030800529) (lf 1008927827197264028) (lf 139105000063196)) (node (lf 1302559) (lf 35738289143840) (lf 1062977070778040516) (lf 3326247)) (node (lf 11208532131) (lf 1679555) (lf 7181459499) (lf 16107233392)))) (node (node (node (node (lf 1089541) (lf 11544002588) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 14832738445) (lf 132507057873125)) (node (node (lf 1695919) (lf 13423370312) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 119311441666201) (lf 2056371)) (node (lf 7895918115861830975622) (lf 855784546461073558) (lf 9371954918371161129118) (lf 16980517089)) (node (lf 1318945) (lf 125907840344261) (lf 9076870068535266394310) (lf 3342667))) (node (node (node (lf 13221798021) (lf 105564391079976) (lf 13221798021) (lf 13221798021)) (lf 127005338443943) (lf 53331750395921) (lf 1957999)) (node (node (lf 11879587985) (lf 131954818023496) (lf 11879587985) (lf 11879587985)) (lf 16040452263) (lf 16846151899) (lf 16577781943)) (node (lf 972865490711134356) (lf 499741) (lf 6913040483) (lf 3350935)) (node (lf 87046200935750735069642768) (lf 1646665) (lf 57731273269289) (lf 3195235))) (node (node (node (lf 110510650499205) (lf 1409103) (lf 110510650499205) (lf 110510650499205)) (lf 92919941079177) (lf 1728595) (lf 9372026984762366017742)) (node (node (lf 12013756563) (lf 17047347326) (lf 12013756563) (lf 12013756563)) (lf 132503030849709) (lf 8389369933) (lf 17114816731)) (node (lf 51131384602653) (lf 106115691372703) (lf 59930162520101) (lf 3244315)) (node (lf 123708011454617) (lf 8560226109437932765320) (lf 132506789388489) (lf 11275395112))) (node (node (node (lf 95118293049477) (lf 15302312036) (lf 95118293049477) (lf 95118293049477)) (lf 129204361732267) (lf 6174572564) (lf 132507057660081)) (node (node (lf 86321931657363) (lf 131956831289446) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827497287824) (lf 53332690034719) (lf 572024230805094494)) (node (lf 6375612447) (lf 12953575585) (lf 1062975421309026468) (lf 3260721)) (node (lf 15235080355) (lf 1794243) (lf 16040943787) (lf 92369177608216))))) (node (node (node (node (node (lf 141839281831940) (lf 109961363914776) (lf 141839281831940) (lf 141839281831940)) (lf 55528088969251) (lf 6241787981) (lf 68727060930667)) (node (node (lf 385055) (lf 13087801408) (lf 385055) (lf 385055)) (lf 128654538793122) (lf 531476438915268630) (lf 974931)) (node (node (lf 47830433718291) (lf 139654889193596) (lf 47830433718291) (lf 47830433718291)) (lf 491556) (lf 69825364418591) (lf 17114718431)) (node (lf 6375858207) (lf 1728707) (lf 56631493189671) (lf 3227973))) (node (node (node (lf 4630683653) (lf 10469629980) (lf 4630683653) (lf 4630683653)) (lf 1026915284114751620) (lf 647239) (lf 139104127639725)) (node (node (lf 5435957257) (lf 15302418532) (lf 5435957257) (lf 5435957257)) (lf 4228243495) (lf 6376104027) (lf 2023543)) (node (lf 17593863946248) (lf 9076653868811560468630) (lf 53332689952801) (lf 139654890127552)) (node (lf 53330676293663) (lf 918844288368394372) (lf 9076870067985174806694) (lf 3178845))) (node (node (node (lf 1630343) (lf 117659019165736) (lf 1630343) (lf 1630343)) (lf 6715398561535624495238) (lf 101553901283135817486237712) (lf 62129856897071)) (node (node (lf 1543675923) (lf 15033172047) (lf 1543675923) (lf 1543675923)) (lf 62125695688745) (lf 6510321755) (lf 8389615707)) (node (lf 6107160603) (lf 68723839311901) (lf 7181459491) (lf 3211535)) (node (lf 106113677910169) (lf 468414498119122952) (lf 57731139051561) (lf 3309933))) (node (node (node (lf 110511187435657) (lf 15436447846) (lf 110511187435657) (lf 110511187435657)) (lf 128104447385737) (lf 5839151123) (lf 62129856946257)) (node (node (lf 1677893651) (lf 138552827412566) (lf 1677893651) (lf 1677893651)) (lf 97318390276241) (lf 123709890977949) (lf 68727664902204)) (node (lf 121506572181645) (lf 140200551833759) (lf 468429893160960036) (lf 3277089)) (node (lf 2617548835) (lf 745549) (lf 1080992019110232232) (lf 13422878792)))) (node (node (node (node (lf 1597573) (lf 123155503644696) (lf 1597573) (lf 1597573)) (lf 55528088969221) (lf 14027432133) (lf 68727060930637)) (node (node (lf 1302673) (lf 117660629778496) (lf 1302673) (lf 1302673)) (lf 1062946280693907620) (lf 8191327264458147414166) (lf 67078128943186)) (node (lf 118207768879251) (lf 4026826772) (lf 123710025195735) (lf 9408965512754617893054)) (node (lf 14966595743) (lf 55530505183301) (lf 4353900032388126785574) (lf 3293511))) (node (node (node (lf 11074084997) (lf 125354795368476) (lf 11074084997) (lf 11074084997)) (lf 56627600613411) (lf 1695943) (lf 139104396091597)) (node (node (lf 9731940489) (lf 17047249022) (lf 9731940489) (lf 9731940489)) (lf 11879702695) (lf 8255168603) (lf 8523800679)) (node (lf 119307280507029) (lf 67074370535466) (lf 53332622835744) (lf 3187075)) (node (lf 53328528777233) (lf 1468220762757857351) (lf 57731273498697) (lf 3162463))) (node (node (node (lf 40134926016521) (lf 131952670539816) (lf 40134926016521) (lf 40134926016521)) (lf 22542605918217) (lf 123709085524113) (lf 69826438291503)) (node (node (lf 5570224147) (lf 15435874383) (lf 5570224147) (lf 5570224147)) (lf 62125695639569) (lf 68725718605853) (lf 1040507)) (node (lf 120407060603027) (lf 4362592287) (lf 15369789603) (lf 3326223)) (node (lf 106113677893785) (lf 114912455614601) (lf 7047028777) (lf 3309935))) (node (node (node (lf 7379454313395251101828) (lf 12886392896) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1044928033423917192) (lf 6241804309) (lf 508967238281003056)) (node (node (lf 1946361877) (lf 131956428636256) (lf 1946361877) (lf 1946361877)) (lf 132503030833297) (lf 139103322218653) (lf 16980599005)) (node (lf 990879889489084556) (lf 35738356260913) (lf 125909316706469) (lf 3211559)) (node (lf 6644097059) (lf 876635) (lf 7315742763) (lf 15033491552)))) (node (node (node (node (lf 1597587) (lf 138548666662936) (lf 1597587) (lf 1597587)) (lf 125905424130211) (lf 15906480325) (lf 13429788193594314408012)) (node (node (lf 1433735) (lf 131954281152576) (lf 1433735) (lf 1433735)) (lf 1062946280693858444) (lf 9076798001593970114710) (lf 2023603)) (node (lf 100615985488019) (lf 105015642742935) (lf 140202699612375) (lf 17114734817)) (node (lf 12819095703) (lf 6778626117) (lf 131407277777063) (lf 3244363))) (node (node (node (lf 13221601413) (lf 139648446742556) (lf 13221601413) (lf 13221601413)) (lf 100616656707747) (lf 53331750395977) (lf 139104127590573)) (node (node (lf 10805715081) (lf 123158724870216) (lf 10805715081) (lf 10805715081)) (lf 12819226795) (lf 14832853203) (lf 17114783959)) (node (lf 119307817394325) (lf 532541) (lf 15101272225) (lf 3285391)) (node (lf 53330676293657) (lf 7896134315035445444742) (lf 62129454243881) (lf 3318163))) (node (node (node (lf 9740205152083120300036) (lf 12886310976) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 468400752277372936) (lf 8855378520966094717072) (lf 140203773485287)) (node (node (lf 14161191059) (lf 16912449615) (lf 14161191059) (lf 14161191059)) (lf 11216124835161333678096) (lf 68725987057741) (lf 16980599019)) (node (lf 18143888236565) (lf 8523341871) (lf 8634112179769926238370) (lf 3277079)) (node (lf 123708011454621) (lf 128107668971721) (lf 132506789404873) (lf 3219847))) (node (node (node (lf 95118293082253) (lf 1695926) (lf 95118293082253) (lf 95118293082253)) (lf 7181000739) (lf 6174687252) (lf 16175194345)) (node (node (lf 204821) (lf 131956697071716) (lf 204821) (lf 204821)) (lf 132504104607889) (lf 1826911) (lf 2089087)) (node (lf 2214846491) (lf 35738289045536) (lf 1062977070778040484) (lf 3309867)) (node (lf 11476967587) (lf 1925325) (lf 4501501009324950700074) (lf 16912539772)))) (node (node (node (node (lf 1409359877) (lf 12215091228) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 15906480269) (lf 139104396091627)) (node (node (lf 927837191354318982) (lf 1597519) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 123709622395033) (lf 1859795)) (node (lf 1253401) (lf 1107989974220161190) (lf 9371950412022486253726) (lf 16980517057)) (node (lf 35736342749213) (lf 112713432342661) (lf 9076870068535266394278) (lf 3178833))) (node (node (node (lf 7231862348606289805445) (lf 13087604776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875314855) (lf 62128917192777) (lf 62129856929895)) (node (node (lf 14027071633) (lf 138551887888456) (lf 14027071633) (lf 14027071633)) (lf 16040583343) (lf 14967070875) (lf 16577650871)) (node (lf 972861642219094152) (lf 1024061) (lf 7181475939) (lf 3178761)) (node (lf 87046201075363972919820304) (lf 44535120453701) (lf 7584161893) (lf 3228003))) (node (node (node (lf 92919001325701) (lf 1695916) (lf 92919001325701) (lf 92919001325701)) (lf 128104447402149) (lf 712787) (lf 8855513644349823500462)) (node (node (lf 14161240211) (lf 123159664394326) (lf 14161240211) (lf 14161240211)) (lf 106114751783081) (lf 8389369885) (lf 1144052860663447770)) (node (lf 3394471143134332092428) (lf 140200686117047) (lf 55531981545509) (lf 3277083)) (node (lf 123708011454609) (lf 8560262138234951729288) (lf 132506789388457) (lf 1409159))) (node (node (node (lf 112711552966797) (lf 15436529766) (lf 112711552966797) (lf 112711552966797)) (lf 129204227498147) (lf 1761367) (lf 16175145169)) (node (node (lf 86321931657349) (lf 138553901154406) (lf 86321931657349) (lf 86321931657349)) (lf 12282388643) (lf 69825498701911) (lf 572024230805094462)) (node (lf 2080595991) (lf 12953460897) (lf 1062977070777794724) (lf 3309873)) (node (lf 15235113123) (lf 1925315) (lf 15772442795) (lf 11543969816))))) (node (node (node (node (node (lf 1106053) (lf 10201194520) (lf 1106053) (lf 1106053)) (lf 6778298403) (lf 6241755205) (lf 68726792478821)) (node (node (lf 647199) (lf 109964048269376) (lf 647199) (lf 647199)) (lf 95119232770189) (lf 119311441748167) (lf 1007715)) (node (lf 1252017190694215698) (lf 491540) (lf 105784551419033653416149022) (lf 17114718399)) (node (lf 10805829787) (lf 1859779) (lf 61029808136231) (lf 3211591))) (node (node (node (lf 4630814725) (lf 13892812828) (lf 4630814725) (lf 4630814725)) (lf 1026915284316102788) (lf 778319) (lf 139104396091621)) (node (node (lf 3288604689) (lf 15436636262) (lf 3288604689) (lf 3288604689)) (lf 7449468967) (lf 6241869907) (lf 1040503)) (node (lf 17593863929864) (lf 8254890027) (lf 53332555735073) (lf 139654084690112)) (node (lf 35736342732825) (lf 1026932878448541828) (lf 1908841) (lf 3195229))) (node (node (node (lf 1122313) (lf 123156577386536) (lf 1122313) (lf 1122313)) (lf 8486285992611741450374) (lf 101553901350691461298487312) (lf 69826572574767)) (node (node (lf 1812111379) (lf 15034081376) (lf 1812111379) (lf 1812111379)) (lf 62126769446959) (lf 68725987057755) (lf 1024123)) (node (lf 10404368998033204142098) (lf 8389107741) (lf 13060772241828668530722) (lf 3244303)) (node (lf 123705863954585) (lf 468418346611163144) (lf 7584161865) (lf 3342701))) (node (node (node (lf 110512261177481) (lf 16107536496) (lf 110512261177481) (lf 110512261177481)) (lf 792726454291169416) (lf 14698602707) (lf 62129856946225)) (node (node (lf 1946329107) (lf 139652339056726) (lf 1946329107) (lf 1946329107)) (lf 132503030833321) (lf 139103053766813) (lf 68727664771132)) (node (lf 720662262378037388) (lf 1144019871287591070) (lf 486445941139210276) (lf 3326241)) (node (lf 2885984291) (lf 876621) (lf 1925227) (lf 1105999)))) (node (node (node (node (lf 1204359) (lf 125354526933016) (lf 1204359) (lf 1204359)) (lf 6778298373) (lf 14832771277) (lf 68726792429645)) (node (node (lf 1433745) (lf 123158187999296) (lf 1433745) (lf 1433745)) (lf 8707655931444491223180) (lf 9076798002144061571222) (lf 2056439)) (node (lf 100615985504407) (lf 105015642841255) (lf 140202833862871) (lf 17114833137)) (node (lf 10671579287) (lf 6778593349) (lf 4353927054535982366758) (lf 3342663))) (node (node (node (lf 13221568645) (lf 126454307012636) (lf 13221568645) (lf 13221568645)) (lf 56628003282983) (lf 1827023) (lf 139104396091565)) (node (node (lf 10805715085) (lf 13422420040) (lf 10805715085) (lf 10805715085)) (lf 12819243183) (lf 6376087579) (lf 8523800663)) (node (lf 88520954929289) (lf 67074370535450) (lf 53332488618016) (lf 3195139)) (node (lf 53330676293661) (lf 1468229558850879559) (lf 57731273498665) (lf 3211615))) (node (node (node (lf 40134926082057) (lf 138549740404776) (lf 40134926082057) (lf 40134926082057)) (lf 26940786647049) (lf 132505178546321) (lf 110620845065368920025317422)) (node (node (lf 369309464572100627) (lf 15436734566) (lf 369309464572100627) (lf 369309464572100627)) (lf 62126769446929) (lf 6510321741) (lf 1007723)) (node (lf 119857371906203) (lf 8523358271) (lf 15772475619) (lf 3162391)) (node (lf 123705863938201) (lf 128107668906183) (lf 132506789404901) (lf 3342703))) (node (node (node (lf 1155085) (lf 1597622) (lf 1155085) (lf 1155085)) (lf 1044931881915957384) (lf 5570600981) (lf 4169459615997977296944)) (node (node (lf 1946361877) (lf 138553498501216) (lf 1946361877) (lf 1946361877)) (lf 106114751733905) (lf 139103053652125) (lf 139105067180253)) (node (lf 990878240020267148) (lf 35738356162593) (lf 128108474179749) (lf 3227943)) (node (lf 6644129827) (lf 1486246157188972620) (lf 7449960547) (lf 15301927012)))) (node (node (node (node (lf 1597603) (lf 139648178307096) (lf 1597603) (lf 1597603)) (lf 125905692565667) (lf 13758931085) (lf 13429788191944845590604)) (node (node (lf 1433759) (lf 138551351017536) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 123709622509769) (lf 2056419)) (node (lf 118209782145171) (lf 135802505322663) (lf 122610245099679) (lf 17114734785)) (node (lf 14966841503) (lf 6778560517) (lf 128108608413863) (lf 3260747))) (node (node (node (lf 11074183301) (lf 11544100904) (lf 11074183301) (lf 11074183301)) (lf 127004935774371) (lf 62127843418185) (lf 130307497500845)) (node (node (lf 11879456905) (lf 125357748158536) (lf 11879456905) (lf 11879456905)) (lf 16040452267) (lf 14832853147) (lf 17114783927)) (node (lf 720660063086346376) (lf 4362575901) (lf 8302034753247350751392) (lf 3293443)) (node (lf 53330676293649) (lf 8486430125394151096454) (lf 7047274569) (lf 3342687))) (node (node (node (lf 84122371432581) (lf 1597612) (lf 84122371432581) (lf 84122371432581)) (lf 468400752277356552) (lf 8855446076609906966672) (lf 140203773485231)) (node (node (lf 10403111059) (lf 16913129596) (lf 10403111059) (lf 10403111059)) (lf 97318524526761) (lf 53332555702301) (lf 16980599003)) (node (lf 33537319477269) (lf 8523341855) (lf 1876069) (lf 3326231)) (node (lf 106113677861009) (lf 8560262142083443769540) (lf 132506789404841) (lf 10201653272))) (node (node (node (lf 112710479126669) (lf 14362787926) (lf 112710479126669) (lf 112710479126669)) (lf 1342130966160039970) (lf 5503483924) (lf 16175194289)) (node (node (lf 237589) (lf 138553766936676) (lf 237589) (lf 237589)) (lf 8855234388183685070992) (lf 53332690034775) (lf 69827243663423)) (node (lf 2214846487) (lf 35738154827808) (lf 8707908163813707907236) (lf 3326251)) (node (lf 12013838499) (lf 1794255) (lf 16040960235) (lf 17046757502)))) (node (node (node (node (lf 2483101701) (lf 105563585773596) (lf 2483101701) (lf 2483101701)) (lf 125905692565637) (lf 8707854109071898083468) (lf 132507057873069)) (node (node (lf 1187857) (lf 1695939) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 123159866687688) (lf 1859763)) (node (lf 144128933447761928) (lf 1107989974220161174) (lf 1843297) (lf 16980385985)) (node (lf 53328528793629) (lf 125907571875973) (lf 8781695141208057757862) (lf 3211601))) (node (node (node (lf 1122439) (lf 109962437656616) (lf 1122439) (lf 1122439)) (lf 100617059360931) (lf 53331750363153) (lf 69826572574827)) (node (node (lf 14027202705) (lf 139651399532616) (lf 14027202705) (lf 14027202705)) (lf 8781505959783715651750) (lf 14698569883) (lf 2056315)) (node (lf 972865490711134344) (lf 8389107741) (lf 6778806307) (lf 3227913)) (node (lf 88521357631641) (lf 40136939708425) (lf 62129454227497) (lf 3260771))) (node (node (node (lf 110511187370117) (lf 14362706006) (lf 110511187370117) (lf 110511187370117)) (lf 97318121824393) (lf 745555) (lf 9372026984762365821102)) (node (node (lf 7748434236364146507923) (lf 125358687682646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849705) (lf 68725718491165) (lf 2072701)) (node (lf 86322065875085) (lf 140200686117039) (lf 59930162274341) (lf 3178785)) (node (lf 8264866511433774596240) (lf 8560262142083443769480) (lf 128108474212521) (lf 1491079))) (node (node (node (lf 253969) (lf 16107618416) (lf 253969) (lf 253969)) (lf 95669055742114) (lf 531476438915366982) (lf 8892402629997261095088)) (node (node (lf 83572884127876) (lf 139653412798566) (lf 83572884127876) (lf 83572884127876)) (lf 12282388627) (lf 53332690001951) (lf 572024230804963390)) (node (lf 4228112411) (lf 106115624206496) (lf 1892455) (lf 3350935)) (node (lf 8338730055520019054755) (lf 1925339) (lf 9224444023324234498218) (lf 12215058456))))) (node (node (node (node (node (lf 1204357) (lf 13892780056) (lf 1204357) (lf 1204357)) (lf 2751766533) (lf 7315497029) (lf 68727060930661)) (node (node (lf 647215) (lf 12885549120) (lf 647215) (lf 647215)) (lf 130304007577765) (lf 119311441649815) (lf 1007699)) (node (lf 1252047977422446610) (lf 294932) (lf 105785658228184424664121374) (lf 17114587327)) (node (lf 10805829783) (lf 1613893) (lf 4353927054535982596166) (lf 3227975))) (node (node (node (lf 9463472261) (lf 117658213859356) (lf 9463472261) (lf 9463472261)) (lf 1368103) (lf 909391) (lf 132507057823949)) (node (node (lf 5436088337) (lf 16107724912) (lf 5436088337) (lf 5436088337)) (lf 7449600047) (lf 8255152219) (lf 974951)) (node (lf 88520954929301) (lf 8254890011) (lf 53332622934096) (lf 138554573062336)) (node (lf 53328528777241) (lf 1630279) (lf 62129454243941) (lf 3244381))) (node (node (node (lf 22541666164741) (lf 125355600674856) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 114912724066449) (lf 69826438324327)) (node (node (lf 5570207763) (lf 15301640271) (lf 5570207763) (lf 5570207763)) (lf 35737416572945) (lf 53332555816989) (lf 8523833451)) (node (lf 87421711769747) (lf 1564735) (lf 15504023779) (lf 3260687)) (node (lf 123708011454623) (lf 468418346611146760) (lf 7584161833) (lf 3211631))) (node (node (node (lf 110512261243017) (lf 16912842876) (lf 110512261243017) (lf 110512261243017)) (lf 1044931881915957412) (lf 14430134419) (lf 62129722499121)) (node (node (lf 1946329107) (lf 125359358771296) (lf 1946329107) (lf 1946329107)) (lf 106114751766673) (lf 139103322218701) (lf 68726725247036)) (node (lf 8117288054694580748428) (lf 1144019320927797406) (lf 130307766132963) (lf 3178789)) (node (lf 6644080675) (lf 745551) (lf 7449976939) (lf 1695879)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 10773348921001831055364) (lf 15906513101) (lf 13429788193594314408036)) (node (node (lf 1695889) (lf 125357211287616) (lf 1695889) (lf 1695889)) (lf 1062946280693907596) (lf 9076770979996205891734) (lf 2023651)) (node (lf 118208171548823) (lf 105015642841239) (lf 123710025162911) (lf 17114833121)) (node (lf 12819095707) (lf 4899512325) (lf 4353927053985891008550) (lf 3162443))) (node (node (node (lf 10000375941) (lf 131951865233436) (lf 10000375941) (lf 10000375941)) (lf 1324083581899038754) (lf 1958095) (lf 132507057627309)) (node (node (lf 11879456909) (lf 13893173320) (lf 11879456909) (lf 11879456909)) (lf 16040468655) (lf 4501428942933745877018) (lf 7986798679)) (node (lf 119307817394327) (lf 67074236170266) (lf 15101305049) (lf 3227907)) (node (lf 35736342700049) (lf 1468229559387799623) (lf 7584161895) (lf 3244383))) (node (node (node (lf 9740061028098951421956) (lf 139649252048936) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 468400752277372964) (lf 132506252353681) (lf 110621361578709332567638062)) (node (node (lf 10134659219) (lf 16107044943) (lf 10134659219) (lf 10134659219)) (lf 11215908654132681310224) (lf 8389402717) (lf 1007707)) (node (lf 119857371898002) (lf 69823350956079) (lf 15504007331) (lf 3211543)) (node (lf 106113677893777) (lf 119311039013061) (lf 128108608659657) (lf 3252619))) (node (node (node (lf 86321394720901) (lf 13423263816) (lf 86321394720901) (lf 86321394720901)) (lf 1044931881915941000) (lf 6241689621) (lf 508967238012370992)) (node (node (lf 1677893637) (lf 139653010145376) (lf 1677893637) (lf 1677893637)) (lf 132504104607913) (lf 1135030266232520908) (lf 16980484317)) (node (lf 990879889489035404) (lf 35738289143856) (lf 130307497435301) (lf 3309863)) (node (lf 441375855776923683) (lf 1695949) (lf 7449960491) (lf 15436144742)))) (node (node (node (node (lf 873787397950718084) (lf 92369446043676) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 15906611405) (lf 13429788193594314358860)) (node (node (lf 1695903) (lf 139650862661696) (lf 1695903) (lf 1695903)) (lf 3288719403) (lf 123709622509721) (lf 2056403)) (node (lf 118209782210711) (lf 135801968320663) (lf 140202699579551) (lf 17114603713)) (node (lf 8191210140627843104918) (lf 11953940561512800755716) (lf 131407143297191) (lf 3293515))) (node (node (node (lf 13221666949) (lf 12215189544) (lf 13221666949) (lf 13221666949)) (lf 100617059377319) (lf 62128917192781) (lf 139104127393965)) (node (node (lf 14026940553) (lf 126457259802696) (lf 14026940553) (lf 14026940553)) (lf 12819226791) (lf 14967070931) (lf 16577781975)) (node (lf 7969714099905612644488) (lf 8389140541) (lf 1859683) (lf 3326211)) (node (lf 87045020344130017658339344) (lf 8486466157489704943750) (lf 7047274537) (lf 3162467))) (node (node (node (lf 92918464454789) (lf 13423181896) (lf 92918464454789) (lf 92918464454789)) (lf 97318121824421) (lf 8855446076609906933904) (lf 140203773452463)) (node (node (lf 14161207443) (lf 17046683727) (lf 14161207443) (lf 14161207443)) (lf 106114751783085) (lf 68725987057693) (lf 17114816747)) (node (lf 51129505521685) (lf 106115691372719) (lf 59930162520133) (lf 3195163)) (node (lf 123705863905425) (lf 7969930299079227113608) (lf 128108608430249) (lf 10470088732))) (node (node (node (lf 112711552868493) (lf 15033876576) (lf 112711552868493) (lf 112711552868493)) (lf 96218878664867) (lf 50583038361620) (lf 16175177905)) (node (node (lf 172037) (lf 139653278580836) (lf 172037) (lf 172037)) (lf 8855301943827497320592) (lf 69825498701915) (lf 69826438225983)) (node (lf 4228128799) (lf 12953575601) (lf 1044961022799544484) (lf 3178801)) (node (lf 11476983971) (lf 1925327) (lf 15906726059) (lf 85772107743256)))) (node (node (node (node (lf 4630585349) (lf 13087506460) (lf 4630585349) (lf 4630585349)) (lf 774711505958748292) (lf 1695823) (lf 139104127639781)) (node (node (lf 2214731785) (lf 14362894422) (lf 2214731785) (lf 2214731785)) (lf 4228243499) (lf 123159866572952) (lf 1728691)) (node (lf 17593863946260) (lf 1107986125593821334) (lf 53332690051153) (lf 16175079617)) (node (lf 35736342749209) (lf 125907840311429) (lf 9076843046387410583718) (lf 3244369))) (node (node (node (lf 1237127) (lf 11274936360) (lf 1237127) (lf 1237127)) (lf 127005875298467) (lf 62127843385361) (lf 62129856929839)) (node (node (lf 7674638256168252833928) (lf 14362001487) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 9224371956933029675162) (lf 8523849851)) (node (lf 972865490711117960) (lf 4362575901) (lf 7181492323) (lf 3326217)) (node (lf 106113677910173) (lf 44535120437257) (lf 7047258185) (lf 3178861))) (node (node (node (lf 110512261111941) (lf 15033794656) (lf 110512261111941) (lf 110512261111941)) (lf 128104984289447) (lf 679955) (lf 9372026984762097385646)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 105181121531399715726917660) (lf 68727732019293)) (node (lf 121506572230797) (lf 140200686117023) (lf 486445941139456068) (lf 3211553)) (node (lf 8265006124671624773776) (lf 8560262142083443753096) (lf 132506789159081) (lf 12886007872))) (node (node (node (lf 385041) (lf 16912924796) (lf 385041) (lf 385041)) (lf 128654538801323) (lf 531476438915366934) (lf 1007735)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 100067571941522) (lf 69825498701855) (lf 572024230268092478)) (node (lf 4228112407) (lf 1614019) (lf 61029808365639) (lf 3178821)) (node (lf 1351717) (lf 1053962173398220994) (lf 1941613) (lf 105563317338136))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11ca51cc33b060928361c68a0c946f10ec1e34a35844e094a519c3a90b1528c617382d7013524461678911011128be4198a2d86720c123a1c743011128ae1c383c29453037c1824a27841226ca512c07b0521288e088813a944308ec18d4a1f835a0dd250ec4d108e5286e22d8472943310542bc4a178b9a15ca4a3c0ed128d285621d852c9427045418f41a5866a06923c9c79307d906960d283709423022c0468364941f116c2384a0d8a72157a503c111091d2816113824e9407011412a49fd8366047a4eec0d513b927d607a84d113c927c62b1868908e927b61c6895293cb0e3423c49df82220c724a3c1a708ad242e1c3847888af0134092435f8da222ac46c835f0da61a544fe890b08ae279444b89f113be07fc4f6894711ed277e18380df13bd27be03d81cb02dd27b60ff820910d2213c03d82e10525279636888ab11b20d7c4f689e513f927a635388fc8f2b1a543ca49e58da20ccc45586d311b2242c1af89b3060a07fc06f886900f60a4c0b782bf13dd1e562ee857288af1b4445586d311b227f448589e511ca0d7c3fa86bd08ae0ed44f88795112e0ccc4d9830503fe037c4fa44578da222ac46c835f13da1b4445e89fd13ca239445588d90da6242c50188970e3624042e2835f0d2a1c74477843b13d21e541d383c1070e0e3447b857908ae07fc23683068f2b1b4445e88ab11b21b4c485871b12021c74477843b140a06fc50384f30322065429581690f2a282e06f8a0983fe0c1a503c6970d1a1224249810f093d281636a86d10d2e1a3428c84890926127c095812f0216053c0b449e98da2236436986950d1a27a41e083a70b3e166415c865c93d31a541c3838d13d1280e368833311561b4c46c890b06be1af44d9830503fe037c4f889f4940317442b949ff80f605ba2b6c0f308e9115e46c886900f6115c20e83870ada11d414980df06f605ba22bc457011a02f449149fd8da227f24f2c6d113ca27f641989f7867224524f2c6e90da227dc06f845b0d521af434a868b060e254c0ff838713c927de37586e90da222ac46c835f13ee0ccc44b886900f605bc1bd81cb052620544fdc1ff13f303cc18349f78dd61ba436888ab11b20d7c35e830303fe27d6434807b02da0a440a08271065d27ce15f837c93bf03cc40a81cb13be05ba4f8c6d1115623644f6835e93df06641ba49ed8c6e21a24f5c12d04c927a62b888f693cb156c2bc88f68f2b22ac0cc87f50f2a205407d80f9002e279443449e784660c6a4f2c8ab0da6236448586d506be066434c868d00f60a440b581f713ba0c8c440479591561b4c46c890b06be046c434807b052205ac14980d105ae0a0c00480fc8e670fb4399879493c701ec14949e1856207dc14149df80f621a24eec18d029d276e026812093b30e742bb49d78d0a15824eac66f078218e41d385a293a7086c13585730aee104c01683a2926b071449a49d18b9210ec1e249cf82220c7a4e6c5470d6e0ec42e7859e93971744133422581e60c2a110c221001208924e4c6070dc5271e10d826a938b062c4e1c0b9013527062e78576937f143c087848c8a17142c4dec465091126ee086809a85bb0b7404d49b98d2603723c7c6510476166a179c38712a50b7e17982df01351cae395878f07d926de08883b1091d26d632084fb0dfd26ce1998302936314e42b049af8fa61cb24d6c3b70bae0eca4d5c6bf0dc526a62f385ed0abd06460c884bb0a31269e22d847e934b0f0c05183c08e0303cc18246ff8e0219fc37f49a38d960caa4d0c1cb039a22324bac49b12e9267e32386f8933b1164246499b8c8219a24ccc6950de1265e1d88492932b1e441f649938d6a0c724abc89d12ad25d60e6813692af255c2ee89748e731ce43cc499186720c224c7c4fb0df92636199837486bf1b4c36a83fe8037007400d830686bb0d741af809a9317133c2964989846e026a4c3c341102526161a0886693070b9410c826e9303084c135497f8a8e15c24bec33f061525ee319857292f318942b94977847609aa3c4c7530f921e224bac3ef085210ac1d283d692e70ec435b848e92e31b14372496f8b2e1c2a4b6c969111d25ae11982fb063d25a629c85a90ac5259e00b837f07020f6a4b2c23712b7256c1ab89638d260c824b0c23305f60c624afc2ad12bb062404d495b86ae0c624acc2db046e09b24abc42908560f724aac2db0135254e22d847492a31acc246494f8762167a3abc7d30ead25364a682e105ca224a4a6c85305de21924a5c2190bba09a24a4c4d108f1251e1cc8578928b1c3c4464943907a22d42ed88b88e9b1dfc3e8874c928302241f687430fa61e4249fc4d1035a14a249ec141065924ee2a385d10b3524e627d8528926f06941ba493583ae026a499c5b7116d24c622c868a925f022402987410fa21cea496c78d0e97022439c874a92570b9442b4929870e11d2493c2f100c209b2492c2090605248e149828f03e60a0a490c0730525247e0d68370923b000c044872d0fa61d0a398c0030e5f1cc4397491b80060fb439787cf0f25246636286e2922f1b1419b86e2922b03d4182491381120b44488c7410fa21dda487c5d5047609b2486c38d08e10fee1fd80169217139427683fe89ab10dc26a852c898f131c27a8528921321ec2d7887c920f241c47885af11e5241e2dd85a911f1241643c85bb10f9) (q (ReplayFast.packedGroup 6 0xe8a3f0c42b13590ffe3f383fe8efb1f943be438180860e021dbc42b076d0ece21583b2876b10ac1da47b38fce1eca1d7c423075d0eb621183ac8757108c1d543ff8fc20ffa00ac01507fd002e00583fe8027004c1ff4017914e005a441c8a1002d21b645480169003200400b485590da005a41dc883002d207e44f80168fa7229400b47d1903e005a3e7c8a3002d1f2645580168f8320ec00b47bd90aa005a3ddc899002d1ece44e80168efb226c00b43f987f2005a1c0c381002d0e0e1c1801687e30fc400b437f86fe005a1c2c385002d1cde3be87368ee31df43b847658efa1d923aac77d0ea91cfe3be873e87db1ecc1f640898f660222001c7b300051e2e3d9878a8e931f243a445458f9e15123b6c7cf0ed91d463e787508f0f1f3c3c347458fa61d123dcc7d313291cb63e9872c8f6f1f4c3e047a58fa61e923c0c7d30f011e5e3e887968e831f443a047ab8fa21eaa2a2c7bb0a891e5e3db85448e931ef42a247458f7215121f6c79707d902263a480888e831d0404447358e8a0222001c73500051cde39b800293a7002c4e94a7781e629da3bcc4270ef129d62ef8a7495031ac454045758ba215d24d8c5a9136126b61c089ac9307176c4c1464f884e193a221c42108851936213864c8a1310942844505884a1412283c4250a0d11162108444938b10b44e243a386fe0e8a035c03d00d501a601e806888a710a4229445588521152228c42908a1046601f8118848b0104122465b885e196a121c04104851466216851888d30e0c23443a186fe0e8232cc42f0cb11976217865c8cbf10bc32f4553870a154a28dc42d0a350ede1c083b687670e041d943b587020ed20c8c42d03210bae2168429160d034617580d116352c7e32085390b112c7651d86e496370cec48a8823148e2bac26788330e2e20a258cc3451627136c53e4af58d6e0ec42cc4a41876229023a3c747011126be00189af0e9d034657a80d11582201a068cb1305d62a8457a80d106f92c3622f868a81a30d5c1ac8a9100e605ac0b780d101fa053c004803507fa2c3258bc0a70cdd2c56347857896272bd456087fc8e5b1cb40014b1189e629c2587c33b06052c3614182889617015c1324b098bfe0a2a57ac2eb15ea107c439837d06b62bac46c4b078a6a231257ec6410df52bd61758af506fa2a440398357154205ac1ac8a6f01f2053c1fe8afd12452bd61758af50e2e21c45758880960b0cec4d54b038b82171c4794b018cd219c431e82cb12812bfe13d828a95fb17fc57b4afb899e1b8249ec93d02d12be61c683c095ef1b1419d86e295eb299443b4aef81be28e2573c6c515d90bae57382ea92bf02e44af4ae795de2b9a576c4cf0dc92b9e19d8ae710d629944468aed15e92ba60b580d102dd2b9e5748ae695e7152c0fe4ae986761b144358aa115d22bca57ac7010ffd2bce4438aeb112d2ba63ef888915d22a32575c33b0d4a2bac53e4af1822a0c72577ca6513422b9a394c003041e1ca43e8876695db2bb4523888715d71364264833b060a03dc074846b15d52bb635186a50d521a9c44b888b1122044424b850d12a2122c34f869712df25bc1914aeb86761b1434586e30606079c2f4891a95d30d1c039830501be24f40b34ae795462072175cac10ffd0b6617582d901351f1e074891c8f2309ec0fe472f828a000c39787588ef30fb432687910fa61f1a3bac7790f921d8a39cc27507da1ce43ba4ae589e61222571c6bb022e0c72570c03f00821fd435a832295bf04442454a03940604fa56ec067027d2b6e3fc820910192b66079811e95af08244794ad58c5215ea55ecabd04a92b4e281850112812b465538470959f0e9c4e84acd8a9615e2565c70b0c7219a2562cac501112b2629383bb08f92b1e04481b7158b1d043e8875c958718a410c857a958303cc51c4491811a022c1b3448b89161a4424847698fa61da255fc6b70762124255ec045026d1d1e3e4874695771104165866e957317fc1494ab78d4a220255ac20910c12ace3548874874b0dfc1d24ab181ea11ca557c0f308e52ab61a28304955708241834aa981e611e2553c68908da158a552c10b09192a8e1a289149543130452345758432151c2ba4a9f822212324c4c31d063604344c44a9d846e0c6a54dc5af0b8a22da54cc347152f18e437d4a95896612c424449e98d4a27a2549c69f09192a461ac8357013524ce49985cb0b6a2122499c93310792a3e07a8a1a92ab0bb44aa4a8d86c20d8c04d4a8b822204f2544c061017d2a1e0a08164950b1b9434384709507116c2404a818472195c2cd4a7f8bb215c24e3c05f138d29f635f86e494f7151c52f4a79934e238253bc38d0b8a27c253ac2f114e7019413644f588c213d423e4a718d7e1bf2537c073039205ba536c7d10e52000a3c1c7cf0f0529ae07980f5036d29a61a286e694cf019c1364a65899e291a531c43b0cdd29861c384708e7b1f3c39e49d78dce1b8418089d694bf1ac4328859894bb123c24884650a31296e36284d70dc92966419833f112d295e1a088968f331e641f64a55841216f412a4a5386660c12075c0eb1459294619f8914949f1a7c18e4a4d887a0f124aec31f063a0adc4ae4a4b899e292636283370dc9291e19d8970948b1a6c2d14a4381e60492520c06707b528fe29f8541123528f62678472946b011451a4a3b8d0e) (ReplayFast.packedGroup 6 0x2b6c10082070c6626641c3847508f2117c266872d0e6e1e643a1863d15752d1e0d5852c923f19c45a384410e850cd659686cb069a2f24408871910160cd43fb8a5301be05a40a0833306590cd619a891e97932cb45e3c34d178b0b245e1c33306dd2f063b9847309bf101426f4b2d900a2054388870f0e1a1ffc405881105922cb45e08333136603a407b8b9d06ea080439681b50e852f0652987fe943f0cd450f4b2d8696068c5964bbf898614a25dec7110e3a23ba4a2c945112d2eee5dc89010e3223ba5dcc70f0e1a23aa5dbc421084e19ba5dac403080211e25d9c63311e52ec60d98ba8975f0e0c1c286a084e7110c3cf879d0e621ee4366827306612eb63cc872b0e6e1dfc5d5c86d072d2ea621084250a552e9e1cb8952974b10dc2668671080e11e22a2c2c3009a10ec12982a50cdd08a61618b7108ea10145c4868b058608a42a24b89808e009412a42298452079c12745458a8a17b42f4866a8a8b0b0c39587930efe1514337866b0876155c1cb45458586190c15285450ab6093a3d4c8d70e22221a3d1c437099a149a202c473080a11d226fc7330f52137a282c7730e821d1c3d187b10a0a116c4a98473080a137a3a2c6a50092049405380a500fe171c33882530cde09542f386410e891ede396876a8e8b078c365874517461edc5c4872d004a11e4204861497471dac118474583c6117c23a868b046215743a2876a97431c7438d88ea82b305642394b958ee614125aac6b70b9e2d520adc15b01e60d7c5298b94973f0d2c1b84b9d85820d241b74b9b9732225c386889297331c4438d8900972b0c1c1048b910e22214c3d3888e972321a447b87a78c661bc23d2c5c716e21d0c39a87490e5a1e1c02689db08760f1c1e2845f02060e241d78b950d151e5e3658b8516da047a0adcb8102b5067e0cf8181023d1dce22e84a308e5160e27d8106895b117426184f7095d056e35286cb01e60c1418383390402081c104815b019201fc03e80490242049405280a70c921a2c2398475095a10142e583c504a6160c118876b0f4a1d141f584de8c93116c22f8581935e041a256c6a50d1611cc23a8405072e1dfc3c187a709be0fac25187970df216dc2c0825281931b2c5c9864908ae047c5b6874906a62e2c37e86fb0c961dcc25680c896db1b2c0c08b6c8e931d043a1877f0e5a117c2398475080a0e5a324c6cb17262e140dd8ae90ec21d8c1a987310df6117c32586490e921a2a5c2c17702f21bf2574cac50375056e35280f30d960c1c104820704020c1419c8b93171e2dc459e815b08ae047c5c2835317161bec325877301930324397415b81e61a9459e8b8f060e0824103820103fe0c1419c86cb17262e445cb83530df6056c325871b1122214c40e888f0b9a2ba25cbcb710e8202243a18b850eee1dbc39685cb009a0b4c22f82530d1611cc11884cd172b14fc3dc4b9181e61a9459e8b8f0d960c1c103820117262e2c5c84b93884e109437c4b9196e21d0c396845f08e6133429087b90c7a1be25c7c6cb09fe2db25c6c2030a7a2a9c3454b478ce219ac21b8b4697171b2c1a986450df52e26101820b0e5a117c345855b08e92e1e5b9856507261ee25c2c7430f021cb422f847308ea13341cb415b8dfa1bec212852108f211cc1c3845f170a2664319815b10c926664cc8578970b23cc0adc645123901b60ad847900da2e0e1c3803a96f721045bd4b8181e6294a5bfc6090f252df61a686fc96f7002c00a80130f812de61a68b5696ef190435586f896eb06340b54b738c0214ec2b04b7188ba130c2394b6f8c7a18043354b6d86aa1bf253fc39914fd2dae1cc85cf0ae12da604a808b05f12d9e369861f0de12cd64448b3496cb116c50e4b2980162ca25b1c3a70c721662574c8890c661bc434a86d30daa15c42b98039042a1f6c009807b15d12d861a783510e6916b629c85ad0ac11e6e221872b0f352d7e365834d131d2d7607f812096b721cc00a800b00261f8a50ec0ed14392d66365898e96af1b2c57e4b558762151c4e685990572197412185f503e215ca5a9c0e901ee246a5a8c38d0ac52d3e26184cd0f312d361a6836e969706d45a4c201040e1f1a219c43d08662cfa5a3c63d0f71263e356898e95fb1aac57e4b458e6a1e1c1d64b438b862d061c689f0967f13dc27f8940967b01240d88124948b29142494b3380162cca59dc2cb04a92ce600987ce966f117c2394b35802a004c00587da8ee71b2c37d8331054217bc04487cb0c9909d621b89408007000c3b982749667004c00a87bc96631a6c2444b2f8bfe19c2596c2c906e52cae00a80130fd92ca600a80130fa12676279899c964f01344e84b25895a1cba591c38f08f12c86211892d075d2c6e2bb857308260e8a583c08b05e926b635886530b31265641f891c91570b14301894091531afc538837106de1b940bc84a30a0a02943a587b4914f194c2a685fc914b1df448e48a385c20df2450c48b091a1adc1da489f80c6113405f489d8d4a27a411f87c89137015c05f48838a761a2a436c53d0d1521564238607109520ee40b8209105516762ce868f0b41005e3f88016903f1fac44148018fe621b23f6c7d510011f8e3ee88548fb71f7c41d47d78fd2207a3e9c7ef0fa51f463eb87d08f9f1fb43e747c98fea1f223e0c7d90f811ef63ed87bc8f771f8c3dd4899806e))) (q (q (ReplayFast.packedGroup 6 0x1b8c20484c50f25316e1a38c5983320df262bc2c7036a0dd262ac1990269314e070830498a307fc56a4c4f81be04fa2dec5bd0412093a626c5b31875312e16288ab12821b043714c498c8a18f44a04c4788b631160798a3c988700a401a826a9883085c03c82930bef0a242fb8282987f089c2c64c3d809610fc61b4c3b8c8619ba61cc0c3020930de2d883a907892c7e2d38b1e986b1a6c3478a0698670bec35c823f0645302637886950ae529de2e2838d14ee08142b6868908ba3022618c43b0a5530be57e86850b0d30b6245848f14ba1a7c0ca8ae2984330842b84c298d8e30a2615c45b08f92dfe3008b7e98531b244a0438b87160f02613c6890b0d309636486f884eb110413a4c23857e19ba2d6c2090b592d4e26184cd16a5308601c83a2983f0ea42c34c1d887617243374c1b81e62aaa60cc4110af5305e10a821d07f530562a3859e92f3176c4bc4c138d8a21fa608c1a306e1303e341845b08be162c3968c0d8f0a0eaa605c20d060d0b7617882dc9577081c55d4c0997ae157a603c3ab0f0e1e4a496c5890b0e08b44964c058c02246a496c92d075526fe34f8693137d26ee548831b063a09044dd4c0385f60bf41bf4c018d5a13ec37c4bff8c0e245a5b1c6ad08fa2d8c37c4bfd88f22dc41c4894084870ae41214bfb8abe1a242384bf989921b924b9c11508ce25ca49bc2c9126d2fde22081b113152fd631c86f892430b9c4904bf388be11d25f8c175030214a20b9c34b02e60dc25f7c2a5053a093a0b9c17306592fb62ad868a97d714ec2af4be993b605d422b4be7849e089c18d4be58f2614f43984be385d203425f0c4cf14f92f7e203861097b30b041a7836e972f0a9c4a04aeb80362e5c4028bd9148e133c4058aeb0e2e2052139c27306f92f761ca820b13e12f6e06f847897b3201436287ff066e28e44d98a470dc603a407b8201099e1024264873710162bac3cc88150c062e963898810972f2b0400d4b898d8a180c3714abb8e862816100872c8c2318441f687c293fb079c34549d18c7a1bea4e0c37d15c628c24c9c35b1325265e26c860b0dc11eae21084250a4d1e9621084270cd1080e29e82028e93151c2e785728e83037c49442cf918e250200dc04700360b3c3fc44bf868e0dc2167c5a5109a2e0441c871b109616ec2d788471092151c079830703fe25ec41a401b8ff2213400d871b020f2e0441c401b8ff2213442584bf10721c4438e884f108a03cc3528b8f171620fc5b88307020e11040d881250a5a006c05084cd123e19bc31e83ed0f8618541028bd6820f2dc43528b8f17161b2c3a187410eee0b3c5d287b90c7a19bc37c843b0a46041a3a2cb2107891b6635b8996820f1a945c58125020e047a25fcb810ff1107631d8586820f1cd449787510002007c4a9810684e7248454842299702204a0adc6870d9a1b3c2028798829301e401d404782b6204c02385a50b82172c2db85c711ea22ec47d88ff0a8e2e0444a871f0e2a23b448186a502920d5438a8903117623d42a3871f11da05241a988d301e62cf4183820702f708043a441498d961bec5ac863915ea238a064c25503c6094a023c15b0192011a03ec6a5171d011e409814901e601f447f88d30452240c389871511da22540d08b71157627f40cf8bd908ae04940bd85290a56011c201827284531a943cb414991fe204c3f988d511a603cc3808b81060e0ce4433889503fe081c100820910620ba438f871511ea23b44818629167a1a94365828b05262e5c43f827100e60a541a98a9101361bf45ac833109e6238c0a08117032d032e11882528193056c40988d301e61c045c083070672081c100820901922dc406581a11576290c5ec811f049a1cc40bd8ba50f261b3419885ef0bd619aa065c0f317021c0419c8307040e080410480c9167a2dc44698149058609343a487350242274439880cb0206101459086a7097d032644a88ed0e2e240c3528745019105263808339106203cc18382090402081c0ff8b81112a219c33088d30a3a2dc459e8ba50e4208a425f854502921e6439587370efe117c1cb856c8293151445d8b7111ea179431f81490cd619bc5ea85ff08620e6403d841c897f1d2c3d286cd0f3108a60798b3d060e082447a8201040e234c35486a7097e151411488ba897f2f6c3a442298d521a9c4e088e311f607fc50289cc82932e942a286f311a61b340a482291062116c4a484d1034e2e241cb85290efe1eac28441498db20a543f988d511a61b3431f82290cd6116422d85ff11c6144c25f81491462248404d49c18d061a9c23a88fb070e151c4e04bdb96422c9a5c3cb73170e18243dc4bd981c6040408f4bd78c1218042ae87990e6e117c071847497ab235400a800b00262002595c6d50da6201c0058b2a97a71b4c36a8b3496732f3c59c4bd18c5a18dc5e54bcf8c4a18c45e5c8d1002a002c0098016967323cc464862b002a002c59c4bb3979618b45d94bcd8d52269a5e5c8650c4a21825e4caab111d2cb616488528407080c2b04abb83420cd60bf811e82b7056c19a8b2d0ffe1c7440586a50e3620442e38b8f17161b2c55d80df01ea1fec3fb816f02d201e403d8141095a2cac37888050bfe18cc48f880d15b60b2c5c387429657201c36986d516552aee59687ff0e3a202c352871b1022171c5c78b8b100a2dc418387fb03fe) (ReplayFast.packedGroup 6 0x18726a4c6a71a911b862ff86c50dc21b8c19b88890e3e133c4624d49919a351e11d8872948b1adc5224d4587ea0fdc1f781d90396231426b89c29a8713b427280149a8313045574d3f8576197a69ecb03109534ee079880c9a7308244784d378ec206e269ac34117c134ce35c823f063534c61c6886e855f0abc32e4d2f81d21cb2696c3ed0f8618524d7c0f701d226bc61c4d2b875e2932694c34110d5349e1a3836e851f0a3c14485ff03fe158256bcad7109534961a089aa9a47085431a82909a43211416488ea8c6b188431a4d1f8c6e188c00a46358c6a005268ec67f0dc529360258a4c9a3718cc36a86f097af03cc6058bd7060d038e0718b369a33198c322852d0a4e06c459f4d178d9213dc37c86630a4d345608180cc9a1b11642394b0983fe0c0a16fcb0903a621dc0e588730fba06fc16f8c7f02a21c54440871b10fe2adc36587fd06760c1453e80ef01c213145c78303135607fc2ff8d0d0516214262ec73118b934360ff827105620cbc0a2875919fa1cc441b820504ce176c43c4b099a1a34540b4814110a21c6c43f833b18260ba419783030dc609c40ff8b089a2b1c6c577887e9a2716fc1c68c9a9a2301e41494d0f8dfa0a9c37c47cb81121f2a5f7c1ff17dd34365508d0b8e3621fa30cc6190ae534260e7806f02dd2a9628684671549341e3068d0589a61b9a36dcbaf07f60fe436d4cfd840e08043984ceb89f611f463983ad00a2338639f878c958b2b140dc462f80f605aa30ec62f0c3a2f52667c69b0ae132fe2dd866e991f018409a49b78d7626da625c42b085e1672624c2cd18952c063d28b008a0b10942824bc1884a2f02607c689181d2ea65d48c8e886710942194ad3884e312213ac42104e917262128ad28a8b17242a24b3f884a2cfa659c37719f931ee10d8cbe980f10946034c41801a32ca594c5cd18f5274e0048c40808f091c023495d99a625724e3c9c713a526de24c89b694b71744594433d867a296a626c2c3189931f62e78c7c97f31b0c5fc4aff8c422bfa585c2e3161528363498cea8b5716ac5064cc78bba331a661c5dd19852dae35a8cce940f1aec5034a178a8e285a256c6c9095929fe2a38b6a8c4f189c53f489d913a2ada509c6bb1425320e35d8ce097a3189464149bf892e26fa5e7c62317a12ef630f8bce928b2ef44a248a78dae229a4d6c54d13592cce42d8b328fc3010c3f043b780860eda1dac04307692bfe10a8afe82bf05040af833104e20a3a681c36f06ea0d24680c1b50e6933d646c800b19e933fe1a08b911205107622e845f0e6e107267ec2a9063207de0fb8244883b1e343cc83ab083933ee260847094b307640e68a5896a314e42d58b5099f31a3c58d45b1887616c41e04cf7875222f21c8c391041a158a67ac8d9002a004c3e44cf3832a12dc28c4c278b620ea46138480997f17741ce8cc7197e15ea678c23b0d723052674c2ed123932e631982929617085c585494f8bae1ae411d83b1129e167c17682db19d10f3624983cd0919253e11d85d71972253a603c4fb09ee301a4e3c5dd138d32e634e868f0476175c65c4c158ba23052677c387078133b61a38b5897af08145eb4ceb8d3e0c442494ce98d3a339a4acc959046e0b6c674802b04cd0ece02183b299d30234034895899cf2a44571809a9947328c034826a99cb13ec61840d581aa0c722d0c5b10c821682671c23b0b3a19d41334ce188ce04542494cdf887a06d42964cdd887a14aa519c5ab0a7228ca66dcc9d18b9064e18f8193063533660ca849299af1afc37c4cd585fa0462669c03f00820c7a668c26719460bda667c23706c20c6a666c267005609b2665c2e300ae332610b826e93cf0bec4f34cc780be0e741ec4caf8676219a06ac0d5195d32e665c831b04da01945484cc58d560d3c32586fa8e9b11cc2388bf101ee03a41cb874d0209330e02f8cc1843609ba65fc40f08a932f635f8afc99770bec17e87da997300f4020826c996f1aac58f4cb385fa2a44659809a996b14e42d385889967044c18e4cb180ce09ba48ec06504dd0db60da836d0656079414b891c995f063408c4cad85f608fc18f4cab80d604f2014c139005204f2654c0090489329e26d8a1a994b0bec1c04ca384ce02d41354ca1868a0cfc44a4a1385fa284a594c5470436084c1c0859e943323dc4fa88bc93872094594496386821ab6164836e8633258c18c45a187521ab427d85870d0a1be20c2c18513850ace35b85d7076216820fec2b3056e07f220dc41b1431327e51d86e0993b1b0430286e2993711d464cc6890abd2f5e2ae8bd708ba11d264bc43b0a4d2f9629d8be498bf19042c4432185da0b6c548809b021a0c82265c4cb18bd26ee35c89ba992b0d141814c93821a04f2648c13f030e04ea647c29b0a5a14a405481830e691db63b6873481cb03943984c8d853a0a642c44c8b863e1a7c4a84c85840a08346424c8981ca0c12643c2050e61321618280e50e59320e2e6897e990303d44f6462b89da18ac3784c7f839e06fc04d4c7d8a8e27341218af498f7151c31482190ae531e605080a30ce131de260801a98eb066408f4a7b8b9a29ea639c0a3013e14aa638c49b15d531be1d4847c98db081418148ab859a182c4554c6b8f5a141a634c1ff0aed319e22c847098cb133c2944c6387522a0a630c4c518bf1b0c3724c5d8dca)) (q (ReplayFast.packedGroup 6 0x46444486dd0cc2023c214842d0de61c84376811d03b22a8429a84970936230445783f5053e233208ec61d0cc21bcc36e87210a661bb404787690bba10ac21483d5070e0474460845b0ada201a08ec42b011e1bb42148769198e201c30e86610de61b743908119111210b424a848b12ae03fc02282eb0332074c08e80ed10491da630e86610de61b7439088af0ed214ce29981191112023c3f384a910b51da630e88070cc21bcc36e87210232222417581d3104a03b426d8769143623023b4c2eb0dda023c215842d085e122c07f8769119a1adc420c5470ba21662175c61d0cc21bcc36e87210a3a2a8417547698c3a190435288070b8a198437986dd0e420464444819903a6209407684db08f211cc08e8689077a161a376c61d1192181c58244a985c203421fac61d0c8216bc35286bf0752309c2c68afd01fe089c1a3831910e5046619b8118811f023c42043ef811e210411d8c4a8233187436281191392232208cc119119a023c420829f8ba2351c6254119853e232408c86c50c3a023c420842d085e1a9c2d786e30bfe182c301885b043205cc51c83030dca00841f78347069221cc35a870b0d2a1e542bc88af070e0fd41ba841f09922504053809f078d0fd630e808f083e0b344558743094a1da43458541041d0fbe362861d02e6107c196836f095222aa14fc6c51392187208cc61d16f22362072c60b1a09038630586e6811f21cc04780e11111023e07281190dba0fdc48c808f048e1874330809906d20be416486950d8a0a7c214842d0dc617fc30388c910b60dd43728d250ae615e40cc84c10e4e14d463885e31a9e08fc3d9828300660a32072c11901c2222419b861d01c22224164842d085e0dbc1a3834d1a9a2362070c1190d8a2914376861d0232107c1fa83f707de1b8c305860314720c0c52380df0402081c26080e5138605a46a281d3100e23140708c5c81cb046420f84cb01c9291619d811892330cdc08c429f82320cec08c861d1232182c5c480c1083e1b14372829f060612a446849199232046226ec60b09ba1b9a376c14107ea025c0a780c1053f0464362861d067628e4197832d17120c0c01081e5053e000a0abc42b085a10bc522411990e62f0c44488d50c3a0fd41fb83ef18b61a6434b868d0d7a1b4446c86a50232354c4608d69118a13ec5ac834706a60d5418e831b01fe0424113847f1aba300423088cd0c7a216c11f82750dda14ac29389c302ae28b26a9c42b085a354a08cc119119a316c6a7823f044e235436888d9100e1a3434c8bc3111210ac1fa83f7085a0fbc07589c310b61c7446286ed1906230427d8b59068e0c746b2c0ff17991bb61fb8099050618742e383f5012e053c3d980791aca07fc01a824f02da0afc37689229acb187414882890c660afc2de88c88233187446a8c5b0da2236440385c70d4a1a3434b8699048e19842158099012e10b42be864116ae0d1c18e831b044e09142c48cb5002207c434488c90232122442d8d410c6630244cc83d10bc5316e62d86b511b21ae446686bb11822f0c44488d51abb187432086cb180233ae38e88c498b72f0c44488d5048e0fd41fb83ef0e22236435286cb1aca201c4fb89c30e3a072c4628b8f1ad6037c6ae88c10c3a171c3528c010c7a190427d841f01ee116c3d18bcd0d1630e462d8755169d316e35284fb179a116c5078c5b15920afc675874d0ab609526aec42b07ea025c047842d190604446ae814f026a12646b6c165004e01aa6b5c42b085a216c183820911921e9c2608a1b08e6230422c8d529ad32f0c4448d678e3a23526b2c8d51786222438888d90c3a1a945c58bc31112235420f885b0e3a23145c78d651a82117c4fc80f319fa2cf439a4d658f4e306c4644d6383960df26b0c4c11435357e0d385288edb1db4118415982aa05626aec42b085a2b7a5e1c8d510e618741648bc3169b0d1c6ac8b4c9ab703a41824d59885a10bc3688d4d8d6a1c2a5a6c34d11b12bae0cc8a49848e2baa468ccfd0f251b8629e81ee890703fc241461d9a9a235452486e1085e10a430e88d10e3e222433e871311b20afc19b8b4c8dc32344524861d085210bc33e8d4d0dc13556084831e8dc323546ac8d551ab60d0437088889ab7210446a86c5118a0afc20f83f5012e0fdc1f786e50982135c4e1885b05d222241ba8199034605a468189b3029e030467e4d5981be28e446a4d4d949218744688429085e19f438d870d11b2222415f83331699352e342858898db08b412949df8d76277a524ca4911aa31b438c88d098db29246a688d111aa352c462870d18da2362692c21d042a1eca636c41f171e26cc5298333069a1b2c196802106de0dc4062836c949335341a088d11492357c6ae8c6d1a4a0c2e07b830a9a4b083410388c90bb62102636ca530682356446c8d2508121304468841f07ea0fdc214842d07de03d407480f30992270c40381cd0a6a125c4608d5b0f26184463687309abf353452588c49abb1a9438988d89ab716942f485e70c0a23242ec85cd115e307c4664d598e262342693c2bf1a4d355e0da874a9aab0b9442d4d538222124a688c2171a21354610b802f0525353e215842f0d2a1a342d14d4d9112234438f88d10e36235453288c498b713ec4c78c5b0a51352e352870d11b11b86174885a81cb03943c9461d91a2216c1fa8bcf0dc2) (ReplayFast.packedGroup 6 0x31d41be4d238676238a68fc33311190a7e38086a7053e3476199889099ff1b44675c3330676225214fcd1d19fe33ac14f8a5f034208ec38282b299ff33fc68ec33310d533fe0d08ceb0d4a1a8c11d829f0bae0ec42cf869d15c233fc682c3330672207214fc1a10d060ccc4428119111e174414f4cff834208ec52f86a30bae0ec4159859f0cae1a742a78323022a045c1c2809b00ae01bc67f80b9017a0f6401b84b499ff03cc0d08a0904d133ae3548ce78666222a666c61f0af132d635386a911bd255e33f830312ae1b8a652c69d0476167c66681b299471aa438688e298ff31fc47985bf117131fe2e285bb116931c611d81b3182931a611b809a94bf1a940798c6914be0c12634c6a506be2adc63481a113d21aa447287f5126e22f43418aaf023213045c84c698d4a316e5c088969883119c35041b385fa32920d0c6a50366068442787170342211462d8c4098bb0ebc1e04c41834206cc352884f0e22213203ac07502dd068656081a0928f27342258241013506860d981a10e2e251a5e1c339106129760058013002a1f5a4a3c6a50e3a240a0d0c68301e606844a38c45155a20a24a3cbc318ba06cc4a38c40943b004c0058015103d251e62e81a1036628743888831128e22ea50ec1a114ba1a9c3418a1d105931760d086a50d0623bc50e883283432b040d04c5b81e61a0c51e41a183422f0e0798bc3155623d25e1cbc30e2206ca0d0cbc303660684620c71111d906865e180f30d521a9c0d98c5b18821c4445d8715034223fa62dc6a718971c4447d4c4197861aa40d9811b0d061c4443f88e30fe6273412088c9155e30b62608046978703cc352890317862f2655588f697871a9447780f30d521a9c0d98369178622f40d08b9a978729744f44bb38016087a16fc2df10f91516354871511c106862a281a1164d2d36009801500161f4a52fc33b1205068659e845703422c820d9ca5f03662e04079870f168f28e444a4b05924a237255ac3b311be29ec470476d84a60a8c3b64a5f94be2e044464a9186820c1252fc1b30d062e0441c80f314be28f444a4a5f81e61b445e48683155e13043d388528ba7174c52f43d5868e0f52215c5cb0b8e22e20d9c6a5112e213c0d9851d01e62a34352842b17752a3630e830488571a941af80f308562aac1828a77938233fa0d9c11b0366127c35289e901e62aac47b8a5d8b9e0a7e2a3829e83671a9444b88ef0366297445e804d14852976352889711de06cc35488e513d22adc35183b1119a295e07f8ad8948b00fc020831894631a0c08c88e6938323bc2758832824705fc091495783fe255a4ddc22713130d1c18c495f8cfe27224aecab51069255e2ff857292ab0b241ba494f8bfe3472047c08f1a8524de047894e926b023c4aa4919811e347a31ac08f0c6924360478d2284e7023c1394185811e0612190c08f064123660478c4091ab023c67348cd811e30b2464c08f18fd231604789ba85bb023c16e48c1811e2702005c08f0015004e0478012915f023c5184015811e0052455c08f15212226047895e90e7023c546435d811e0d7242dc08f13110b6604782d89083023c4ae4825811e2972403c08f1269026e047809a8fcf23ec1a088908f671a0c267890c8ed334a443f44b582ca05bc25a814e8ddb06442464447930a214a1cdc0590736111c1ef461d94ae240a2d8c5d10b61185e047895506ee045c18c460f8c0225022d8c54714b6271c65140b7816e02f413644b989721a82299c33b139110be1bc831c885b0e1c2b6442b867e24da214cbb310ce18a447f441f8cfe0d044e444038086259a1fbc529080614aa1f2c60f07ca185a1f7c34d07a90a7e34180f30ada0c1c1c38c6882330e342b6408f811e046446a86a5053e236443988070e2235643878889068e23140d983d586660dc21b3c05b00750ca61d485b0851f1e1c1d54157859a0dca04cc1b5059a0dd2047c08f1112046446a83331366294c01080df01ea03a44398b4d104a046446a836f06e2066404c88c509d605a4387814111b20476365832c8133187416282cd083e068c3a1836d0eae1cb4367814503ca0ca2047c28f011e23641ad8872812f11045a3408f851e0d1c047861d0856107c04c8097085e1bcc1ea88c106ce2d5c35d88cd023a0fbc11d8157119216942eb85a3022222bc29b8807072229da1eac3d50232359a1eac28f068e2d64462428f87aa2364147811911aa21cc35d86b91182233438e861d0c8216bc46284fb18021a14343858908fe089c1fac0ff06310f5608c871111a90ef639b878c85d7072c451428f90e6187408c88d51ab2236404782eb119a19042d789e7085610a4216828f044e32d42c4858d11921a143448b7707aa201c1fa8c83141a1ecc18e8cc701fe22bc079856d077a04821fac11907ea23521eac11911aa356446c83d507eb230427d8cea87ab10ac2168111141a0c72147c61d023223546ac88d9011e0bac46686410b5e279c215809907ee10a418d828305fa1ecc14788c9198e086c457861d023223541ea82bf0cde10ec67543d5811e0c6407f826506fa011402d81990246201a147c08f0a72216c1708217051e009c13242eb811e10ac217823b06361a742d1411d811e10ac21788408233291c08e88d902322224267871711890a7e0478d490d4e1aa446688c110e604440ab411d8c3a)))) (q (q (q (ReplayFast.packedGroup 6 0xe6c44286d1159d33fe44e805910d60e6c4428cff19d62b3e43581110d4a2e6c2e586830876298437884c108e6285429380df033213cc09b848b008a2b3a530c5ff0c662cb4338476d8eda21dc1998a611afe21fa530c547113a1a0c368830303fe214431987a70af21304530476d94f6151c02c811106661db46ba88ed174623ac2e689569aeb1db46a3c30501ee03a41818d7f0402234c5dcc7310e5a35d21cdc111076226dc4b985cf139a2afc4d684650082090411f85170706026c1cd800a8edb044444e876d17722e8e35382c90b8e2554182819901be04dc02286ad140a032412982a317451db644e86d10dba04442a385550d4e1a0c3b6830303fe33ee2148a170af221941c38cfb0f4d339e386842a8edb0b242e38955060a06640d181b501be04dc02286ad176e03243b6405581f601545d2c1c9026d29ee354888b11b6339c53d8d7f11c529ee44e86a914f61c344704a7b8d5222fc52c4059848e068402c865195b606844d987fe80b306843ff889d0ca2251c5d286510a3a06843fe86a910121a9c2e38a7b00b2200c55bc30512aa1ab450280f502ee1e143af83af0372029c02583c4928f1c3c52f4059822e045401f83b10b9e27344a38241047e0f7404d80590fd929ee0d086a910122274328850d0a8e1ff4351895109161a7c199831f0b2a1c3c4ab88128ca3151c0d086a91012201444e880b156e204432885cd14f62bd41d388030b9629345e4c67f066605cc4c6cb9d13192ade0d0880514b319fc1998173173a02644c6ca050e85227635486a503421a8c55b88150fea2394088889d131a213c11d8d9d14260c7c44482fb0f92016c1328a55842e21a24c6c6a5156e068440a87f50d522394088889d12b6263424c88bd1b422adc35281a1102a1fd435488e5022222744ad898d092e23bc6cf86a3090b1214392495b9b1a09044ad498d8d4a068440a889d131a07344198a59122926363528897113a066452a8da712020b244c64a559b461c9244ec6a50342205435488e5156e04443fa86a314aa2274427823b1b363674509831f11560bec0308c8f1a8e1f2244ec6a50342205435488e5113a126445e8da10d4a068440a86a911ca2adc351889d093222f424b88ef1886240c2a3848517922402621c67f18830cec576448586be12125e4c5cb0d4a23bc0d088150d52239455b81110d4610ec6c7838710d228bc53bca65120528be1af86330af2085410e87c9137f0bf4620489d956e1a940d0881514aa1aa447281110fea04f444e884f1b3a0184455489d8d4a068440a8ab70d522394088813901be2f2455b86a50342205435488e514aa04440148139113a26fc123813d0fea364c03580b50d4a0da43fa88690e3a034448149bf86b226fc571489d81be1a940d088150d52239455b81110d4623340d9831f113a03e45174a558d4a1aa447281a1102a2adc3518a551202310c4278dad0932125c45e88ef1b3e0d7c6d084858a8e173453b82fb047e1a84242859e988704443fa823b0baa310c6d54dad8d4a36b447b82091b661a946d68a5512021c646d3c6a50342205435488e5156e04443fa86a31b62213c11d85d51886369a6d8c6a51b62225a6d9c61d060536c63528daf944e23da6d6c6a514aa368c4804da58476310c6d24da38d4a17342a386a911ca2adc3518da30c4a29dc50b821510d1368e352861d12ae240a53bc5470fea18945e8835f142e00e43e48c031881295635286a911ca068440a86611b461a9444b81a1102a1aa44728ab702221a8c53b8a55109e08ec0148dab94260c7c6d4c2fb0f91295635288f7059229526d2cda51829369e4668da583660c7a6d1c4970e4936866c588f69b3f1a9430e8d7f1205367611d831894ab1a940d088150d52239455b81111556037c09b804514a929de2aa86a5112e198439287230a3a0d7c53b830501ea21a44e087a694ef0cfc53b4d9b84760c826ccc0730969365e67e83890f25365611d832104d9364e2a385cf139a2bd403182b90135364610e85789b1f1a0c1e38475008a037c09a4d8d83aa070c04d4d8b8412350a6c4c0fb029125ee10c897a9b0f1b942648d6e9b0b004c3f64d838392026a6c0c6830d0211d418085629aff19fc57647098d321a5c18e8709091935f616e890e9af708ec6b3809b0d3a35e632b8d249aef15e41e4857292eb018c51489749aeb19fc5ce81730e8635ce1638d029ae318cc2bc4d6f8cfe2e244cb87929ad70d041814d69847e167a6b3ccd310e6216a4c0c2331301357610d806f0075077e04681de940b0c14181802101d228126a9c0631aa50db60d1836c9ab3018c04d4d53839204fa6a2cd451099353e1648c1c9a9b21e43b4887f12be21f2621c05b04760c6418f8ca51886222409a49c78ba2271a6a4c05b005204ec4448d47806a09926a1c6811a85351634088f5117608246a1c38d0b86158a52fc9870ffd0a7e0748cfc8343068414f871714bd34a611d8a13126e16c2692c5a30fc2166a63ac5c5078116764e488e10baa19442ce4b31892a175c1d88b310b3d068652f86a7053e06840798c45860a1c44518c33b11f5068614f86a914be068408d86a3188a236c43b823b06b60c64509803f126e22cc2d88a30988b1c0414f86a914be06843418c751a4a311443f4d2594be1c4414f4c7584760d6c18c80ff007e1c440798d230c2e) (ReplayFast.packedGroup 6 0x111602f86a3113a2acc02c88370e1a21f40d087fd114a21bc43b8681088a21e2340c5bf0d020e440d086a90d4e10ec1c68d81013202c2452c4990762019c2eb8a41135a0f742058b5b0a2626f2222c5470ba225ec428405f913a1c4402f889d0d461114088897313e608ec509831f05f60a5c3ed800510e62c2c4294297847622741b18347114a0a5c543800500b635f44678806950f1df440348a58476227440f800510e62c2c42f42978cfe0ccc0b9832d1366294c195836f013203140ff8021052e079415f88a500b6099253dc69d0476271c63849f392e60d1c02c8839107e201c422497380be11140888059113a1aa435381a10d0236743868839109621144f988470b7625cc41e843b07220ccc04c838d016125ce0888c331b3a016444e86a50d4612644db8973157e1a7c3e084f30a2e2b84191805d0482026c5d2893f102d27ce02c889d0e1a04446ce884b0da21aa435381a10d46151c199839b107a171421d830501ee026418180b103fe0e1c23785790a4e17fc2798aca873712641cd444580be1b7402c889d0d521a0433f86a3111622fc46d8843194623844a7834706c20ccc4f988dd0b76298422288b094c3019c2eb8977140b07fc4d949f38476151c2e88c1512f633440218a5b021236924a7c6a900b2210c11d889d0d46367452289e7021204343eb8d7b1616217202fc89d0342017c453c7110ffd017e0d0880b100a017c1a38807866619fc18280f70f3b03a41b7837106da0c0a222c305065a0dbc1b88303072203141b6405f834201643fc880b0d52202444e86a50d461c344088333088a20342dd830501ee03a404c830303fe08143fd8a6d0e76013c02f865190060e3451b405f84760ec415985d70cae167c34e854f15c20c8c08a81170fda026c02f82e304d111162a385d112f61fea058c3c1078e0ebc670804e80b3016444e8717016211142e9c877188621fa222c44500b22274351835b148a174c3288111063a0c644ad869f044e1c544db842b060a037c09a804513e6094a328c6a90162238c46d8d7f0ba7227402c835b088a02c435486a31a46044418e8699088a1aa402c80b1113a0d6c5228d230d46044418e869f136e256c1be82bf0632089c34187150856174c12782090602239c51e88f48ba7016444e8715088a1aa4058835b148a348c3518111063a1a7c4db842b12b60df415f8319044e1a74341824f04a607fc1808475070e15e42bb85ff0b261c2c28b88af10ca19c41df8856888b0684058881306760a9e6bf880a84fb00dc2bb4167945204d20aac00b002a3612058c89d0e22016644e86a90d4e068433f80590162055428e8497092a201440185cb0e1e297c222881282ab059c4468155188622520aac167016201640d087ff093222140aa8d8b111d05560b380b100b206843ff8499110a172c446889d0d521a9c352854702aa0c0c5028b9b03fe214c3c2843b0c660ebc677857882ab151c36885cb10d61a94341867f0d462e6c21d8a610de213042398471142a149c06f8155070e0664279881d0af22af427284ed166a194c453870b04e207cc1a3827d06620a14543416781620164123833302ce19442e982a7093235fc6a2465182ce0ccc05880590d521a9c33f86510932201c46188ed1166172c222c30501d20c0c50286e30dca33f43c2879d081213242378d6f075e0f044d28444900f0ccc0b38d468edb255435680991a9e2e240d18b968ca3059c19981a11016204c0d088050a8e19fc4ab85cd02e62e7437186e51022180c30584c5013225022e9c1a11016239c24c8d8b1165059e0b38bb8854f091c0d0865082cf151c2aa889d0da21b7419980b100b21a0c0b3849919ce0c0c0ff8cfb0606080410381ff060a1aa435381a112aa1ab40bb80f501d20a9c42f88b3140a18cc3c2875f0af20ebc0dc838713490a9e1648bb70132174c21d8d4f14c20a9a2e9ca6d0e5a1cec3a180510546094a153c579054e0e1c59083c082cf0ccc02c81a1060607fc3fd86330e92127a058c059113a1aa435381a11116202453d851d093622c42e583331b16237455b8ab480b3227435486a300b2174c3b6888b10d61434552811112a2122c34f869708ca010c55e896f100e0d8c439814f129e1c3c44a8aa115460c1429a881d01be02c40b3494f8e1e33aa3b6c5d300b21db46758b05159e22744a7824702221c4c1818ba315ad2c16351889d00b21db42e9894f19d6091c35486a70cfe2c1443f830310a2081c1008bc910de172c551881b060a073406f80e9027e1cdc37280450f1a11bc1d783c297930ec463e8bc90a1618d25e4c50d0762173c2858489135a333c1cc8b5a960b1a8c44e894f0a1a04444a8848b0d3e1a5c021871312de0d1c439809d0d5a233c5e44abd8cae0d84385494f8d52238c1a08b050d5219fc1a088bf113a1a9c6b581ff040e08044a78ab5060a03a43988d86929f253c3a4476d8ba6199e387889c8ba71db467f888f04120c0c3b68cff111e08242e98d431109174e67f888d0eda223c10485c100b21aa4445886b0222227434083b1157e30d427985d311262aac06f8d810ac211bc29485270332199c55e4cff8eda2ee61998bb9124a239a5dcc30501ee03a418182090402231c5dc4ba581f62e92567c92510f11db633f8a7b0eda223467f8acf15da2252567ca7b0eda223444e805910d6)) (q (ReplayFast.packedGroup 6 0x221c2be811b0112221424c888b09f6257c5e683ad0f0a1e343aa897302ea05fc4a8878881130a7c4468001112e20e45f08895110e15f41dc85cb0f661274447847b171e0c14181885301d203dc100863319fa1cdc0db878d1a561cd2000cd0502a20a7c44688971072221c2be811b000202241dc8499111613ec4af8bcd075a1e143c687890eaa1b1c600898f0bda05fc586810481130a7c41c81510002223444388850b961ecc44781e90112012c21e852d078e133c1c386ed112907a614f888d171e225a044c29f111a20e444285cb112e221c3d9888f0a8e127423d8151000215f4675833b10a618cc0db874b0e6a1d0c0448b210f8a1d5c3bd81e903fe0c0467e857908be24a20f4c5cb060e03a407b873103d2093c169843b142a11bc1e041e98d9607a40f5868b08ba11ac0a285290a5a2854198843307ca1bdc2f941b78d962e2c1a988930df62fbc50b4001911a225c2be811b036e0ee424c888b09f6116c4af8bcd075a05d43c2878d0f021d5461c8105080a254c0008aab072d06de446857d093a221423d85cb036e01fc052804b149a03243b78252836f223444285cb112e221c3d9888f093a11ec2be8ceb0d962e3c0db87610ec61e1c3a383af1716343c449852319de2f4214fc29f13e723bc461884506662f644dec9bd105232244e489e993d20dd41b882c716c127a60cd81a90e69272667e8302937b23bc4228bd91186046c0a886cb069a0fbc4cac173131b0dbc0528ac48f172944414476f84620ebc3c5876e8f1314a41fb84c30f710a9e074840711a20c0a14fc2a706660a7c46b884f0f120dd41b882c7058226cc529834b16911e2646b81a3036a263214fc97509320ee42be811b053e210c27d895f179a0eb43c4897292eb0d44608497398720c1214fc499077215f45ec83ef034606d44ab895f117e1cd44d9829f14a5257e27d8c2a92af108c5a249518d8e263a153c2a70d470ccc5288833102e208c35147458f4e1bb42088744929f2d7c471494796be210a3b6c6f10c5a1c92351c6cb069a0fbc2a2c9b314a60dbc1038544890b20d41858bd90d960fbc4d98b8f14a62e4c35142a7893a0a9c46b884f117a172c3d988f7090a18744818aed099e2a1437386c10d860e243b68610890b1ae4242430b840e0c2a452c51909250a9e02f82a6913b1ae46564807868221323e3c6cb0df51ece104838d0ac61e745a1853b0a7a2d4a3cec38d15a22792376cbd10e491a8e0da82010f8d0a9e24e81110d721a8c34f82fd05f60ccc3768bd9054e22b4182830307de2e3c5a542a7893a172c365834d0dfa0dc4279852303320a9c249474597a218941d18039142d1bb641f87c10d960d3400c879d06091a8e35c85f5063e0c7409a824106ca022c0c78d6c8d03171421d82c50e8919fe11d86b90baa167c34e831f032604c46be46679a1e1de437c436d81d203dc1b645f5825e0ae22e9c0f901f61f5a2a2c0e906d9107e3658333069a0cb215cc1c910810456233811501ba064464141a185fa119c08a86ed01b902c62a78d6880b31a9c02c89e9016223a438b80590d4e02c447489e90d4606844078cb5092e21ec088850d0916010c1da870f0e2623e447d848d0d2e1a7c34d88910fce2a8c416897510e6216c38583230572107c32d824511e217d40f88d7681631a9c02c80b113d219fc3888c4111f50a5e38688fa81631a9c02c889113d202c447c870d0d0223ea058c6a700b21a8c65a81a1101e21ec14b889102220ccc12388cb0d52151424c8a9b076a22dc403830508760d1c07b8319063a283404c84f3016211bc29345458d4e01643518cb50342203c43d8297022222444658545076a201c5038347149d1516448844580ce0f0e02f813a852f01643538891052e23e433f83c311f61f9c57643c380b21c344f4429780b21a9c42488cb14b1017e06f8a5280b3227402f82970e2621f438b8297113a017c33080590e1e353202cc29710d6227402c883700be151c2e883330e1e255c43f429780be227435182970476111428683c30222125c64543c3913a017c38b8713034220440d083c3101a15144098a5f12bd1516333805e8787068435182970476017c222889d0a1a2cc440185c5100a016433f8947182a0e9c3878813060a03dc372846f09920f0c4d28d6f0e7a013a222c05f113a1aa438988e10e2e1aa444583330342202414b823b0d4629841d98c1511ba11144af88e2888b1aa444581a1101211141a3805f066619fc18280df01ea209c0e684eb12790a5e02f8059113a1aa40d0867f0d461fe442181110a1a125c245895100861a7c34b871312de212c387834706b621cc41c8ceb013a0c1407b80e906de0b140b9832b136607944ca405f852e017c2e942a7874e121c1e2804502690a5e2a2805f113a068433f86a3114a08ec14b835b063229140888d291026203438a833b1392204214bc8a50476151402f86a3054e04446ce8a13063e1a7c17d8a7b136e0a5c4468895111e1ecc44242a780be068452f805f03420a9c40948a580be016433f884d18822112340c3411afd16761e189a5009d151602f8059113a1aa433f86a311c6210c11d859d06b60c6c6918a7b0a8a272446e459d8d520164421823b00be238c0d08809113a19fc351888b068229841d98c150b3a2372222c1a10d52253c404405f80be2274222871110d5) (ReplayFast.packedGroup 6 0x1b1c5a787930eaa1e0c61c8ba686d71d3c115872c858f0d44163836b06da2d82549c4f7177d295634f81b3140d118e29c83178b52162a0fcc6410d76161c2c68685044e2bf437c834709e62a4c191411582221aec1da8a07104a122c34f8095011606f46798137064632a403540c388c6030c240408983c6162a000c089112e00040fc811514a21274419805f00ce225c3fa8ab30212043455e831714aa1f244348ab58422099416a82e30135295655a8a5504d52af644b8067156604340848abd0f92279c43482330422099416a8364957b043403387f5156a21a46658217013608dc1354ab587a221a40a4c21702912ace5308135033206f41eac3d51499045624c83b514a220cc02f86bb022225ac3fa811514c21f24199805b156e04d404a8199097e29320efc18903be0d924c6c00500b62adc16a8217056f08dc13240898112223400088e903f20adc07f811111b62f34281878b111a230c08d81510d960d3419983ef198a2632558c39d1aba31ec16e8cc29537281413242b7856e017c54d45f581f617d254dc49d00ce2a6a4f9ca6115651bde1a386f7187e0c6215bc499076a017c15b45f581f2207a15bc6bb12d604544f9881e811307e400085f50fbe022427984fb11161aec088849912d60ed42498c830d3e11641c182b7156102262fa808901fe04445e6888a811317d455a881d01122af24ddc47d0d0e1a2437e89bb0b152af61f2888a956b17d40fc8089111612740338b59068e258418c82370fbe2adc3ed80f9156902260008891110e07e435d849912d6221433a8347148a0c6418e823705fa1b2c5c783530fb61be43238ab7103a134407a808917f92ade02d80fb156b298409a8ab3837a026a558c81d09a22ac2552c6471801267e1a780a91852267c4a04a9b826a2a1e0cc83ee94c301840e4813494b306f46c142b781f60ada08ac2fd022917d62fa842505731b2c1a683330571293e06f8c54949b2914634831893e70ccc02d834d137b31541b8499594a220b22fac6cb16f90ade08886bb19a60c7418f85f5022a08cc15b813500b601841c18cd90135253e31482d9052507de15881f6854f03fc4d341f983f20a9c44b888d11d722546758be08ef7343c2948527170a029c56342a783f2000415388ef11d2230c42288ed06821afc66289bc8c5f0dbc1b882c715890a9e0fc82a7109e201c5f0884c86db1d444b942a783f20db431788d70c3a240c4728aed099e0c1436086c3141e0a9c373462f9a6a253a1b6c49903f20db446b861d120622f457684cf060a1b043618a8501d2365c181436d83f234d44698ceb0d960d3415cca5307de26cc1b6836e83f307e415c8433903a341448a42b983f220e400088910b6e0ae41a1c88b111a225c448845b12be1b2c600857f0d150ae64468839110e1aec0888499076a22143d9888f10a60d0c34c86970da61b5415c8493166a0644276862e868712641da81110d761e9c27284ed166a0d0c34f82fd05f6124c3ed81910a3203ec03c81bd02c90d0e2a487a7098218cc08886bb05721a8422c846708e211cc1c380df0af20d0c10a82850865189637886250e4907e60fc89f28edf230c42288eb132907e60fc877b0edd07e60fc812f02560434084803f0ef6213c43484b5149a01e46d44a4d896a26cc03c807303fe08243e4809b11ee08f413b8af28ef707e4088894703f204443bd49e9853e21720fcc1f913e526564148951867e32244e48bd913d123ae42288c3023605444754929813e2b12475c6cb06660fbc5ce8173158a0d34052836e8edf294441941f983f2235c427876f06661f1652989b306960d240748cfd1ae61cd23cdc4ed19e91dbe46b833314a626cc5ce837101d233f40d18d008ddb0ea441043738846116c27d89b5131e1bfc36386c90c961dbc211837307ee1bb416083a90ef107e60fc89470ef700045af876c8edf068c0da87568edb22fc46f86cb13662e3c1f78a53198a2d2a3abcc290e8e10143a98c388ddb0dcc1fb852b058e1e6a340c03d1ab119fe3d5835109f6286c5e68529187206d43a88b60890b18942ec857283f3000435d8499076a07e434c869f05f6124c24286a30cfe0c6412280950a3213943b6467f89e60d1c33ac6cb0df907e635186bb063e000418e82b7048a07e40f881f709320ed42428365032a124c34b86a108ca2464378828b011e1c9433a85fc8be718cc566448586661212219c3af096a0c8c04a8244875f12d40c781648687187c2b885fd0ce61c9215dc2bb1a490a7e27d8bcc836f0d0c5894001800206dc44b888d053e20741d781ea87cb134454743af84761ae40888499063e221453d82d389a203d44f2888e853f06dc446889700020a7c0f5c88b0d9607aa14fc23b0222284c6ce889d0fb6001407d805b026a2224132821710a506de0db88ef053e20a468286cb069a0fbc529815306590a7e0db88ef0fd6230c000811b02a20ccc0f4829f076619fc47586cb069a0fbc5c58994853f08ec0888a131b3a22741a3881f06e203ec02d8c54836f000419981e9093a04440db8d9d034612fa0f5c4fb04761ae44c786f9068e18e418d869d1a4907a603385d7161225da0dbc23b0d7215f423d81110932284c6ce831f113a0d1c1b78371060a0afc0cc81b501be329409a85d5008a016c00b86810f7502260d58cdc8003000414f888d112e))) (q (q (ReplayFast.packedGroup 6 0x608a819111de1fd446b800103f21ae411d848311ca06840228067117a0ecc60a88f70b7e0e344f68a0f078e03a407b84cd098610ec5f289010ac617540ff8ce283f3064444b88ef14a220cc08a87f511ae000408d88fd03f2239422d81a1008a019c45e85b5075211f454183c509fa03fc28f843d08e6037c61c81390ea627cc14a8746834306440008115112e2944419805f0fea04fc64881c9013621a411b82d5153504560c8889711de213c0008a51106604540d088e5054e06442018896854f239445e88d70b96225c3d9845b06d6337c312847309fa03a419989b303d72e7455d41a18d7223bc08881a103d62afc1d889b7104a33cc0de8c330f92017407d813683d7044435c884f11ae22f42e587b311ee151c434836b03d60a9c3e4806b142230ca153c02d145e11120f5c8f70a8e044435c889710d20dac0f58a550f9230cc10a81fd14a60d9406f81bd026d07ae07d81eb026e0e1c0cc82a708e104560c8889711de213c46b811b11fa045435d88e508b60d0c19989b314a6315c5ce82010412081c074836b0e5a11c41c784fd0e85100e6d7845b080504560c88897109e23bc47e800102360454472845b068622f46d7840390d223bc2aa836b08e20e1c2014445948e240a201c8970e4a176462889b2871f116c4d3852708021d321b5c4c1099e100c481434388b6235c2db83a90f6613d423e8a8309fa0d0c1c4838f06d603a418284730c3a1304201c35f17210dae51f810506d6162a1a1ca0f0a3e0f0208ac84f11de235c5288833022a06841a1805d0f92078419989b314a6315c5ce820701d21cb43a183c383462e7a1a1c84f11de29444198869022a04441a187c9057636ba0d0c0f903410d0e46b81e1066626cc5298c57173a081c06f80e9026e1cb40cc8b9f0e850aee1ce81eb843a362208ac05f022906b60d684d11429077e2c4868516ed06460c8800103be0d0c3f584830576236c11d86b9111a07ac4148d0503d222cc1d98c151902239a0f5c23b0fd60f0c0f5810d088a17d215dc23b0d721fac02d806108060424086881f01360aec4f344038d72227418f82fd103d0d0e0ef888d0f1600040c881f903be236c4748343111a019c1e1810d0fd6100c2fa8233088b2ad442f4403911a019c0f54343800206440ef888d0686140c22d8151023622cc2da83a9090203fc37b83c3008a0f1468f837112e6029c3a88d368687189c4d388b301fe1112153c99d0a5107e635d840283d72a1c09f41df832200041a187df03be120c0f541df8322000444881df111607e41f2881c83f313ec15384fb0c4e2214033813d039206f46768a4c83bf224400086bb03f2100c1da86bb02220004033813d03be089c0fc83a70d46118e231888e897b08ec35c85d114b625da15dc54f05750d0e0008191068619fc25e848384761ae408881f9142636744b58d490701100e26380f90d350d0e1a186bb09790d0e201862b0a8a0d0c1b6c8cb05710d0e2d4848309f60d0c211836d0c2515160c8862b022200042a28067027a077c113840303f20e9c231899483bf077c18c462b8322151403380010c561a6c25e4403832219fc00084030a8a1d541db83dd11e2231c415836d11b90f7603385dd13020f741ed839d12ce300c084813d017621023aac0010d461d16528882a8d47019c088813d0cfe077c0338111027a0c7418c869f14aa08dc24689c51985100e0c8867f0002151420188c705711a6e08884c703f225ac07d83808807019c31585dd1302259c20180fb076e3244558467f8122024c333c365148918ae08480f90275100e26381f901f603e420146278b6a0ea41a1454580020ed40fc84bd96be120e45f82b8869f15242fe4343890626ea0fcc111119906460c8834282ff05fc23f4191869e20e40fc843310a62e3c36588eb11221ae4443811b02a2064444584fb08b611f4600877b1a1e1a2c1d38639099a130c29b85ed0b4616643338941044e16941658c7304a5064636586b90002044425e84f30dfa06441a380fb01f230cc3ed44bd910e123455f8697110a15142e587b3111d064635c8001034204440a886cb110e046c3bd86fd09820d1c61987db00f205bc0b681bd0322053c25e848c88d312f4234462588b62b24507434f869e20fc15c434f8d960d345c9834e8c27208c15c45458e8a1c920fcc1f906871dbc44642c7991227220fcc57d058e0d0c2a282c7107215f400086bb022223341da86cb0222037c000811b06e60c1407c81f919d5151616388870afa00042638545111516b610486108a8b13ec365811b171e257c5e68c010afe03fc3238b0d027204140cc87890e9d131e35d8111119a02cc09d84c707690db619f836c858f017c2be800102361a8c2a28947058e1db22a2c6bb0222045446680b30276131e02e81b281671aec088813b027202cc42043739a0a0c121b6c1ad09f60dd44ba83710a560fdc263899e86a302a429541f98d76214c2db87df06a213cc246848b0d36116434b8465074e1a2c0fc85391126223c3158485182e2cd21a8c8530dba05444438b770df21dec449864709821334261872b0f7e184c2d6888f1a3618945b386950c4e2cd21a7c3330a8a0dc2163c95f084613ec5e6845b06e60d441a7867f058e1334261836d18e61d5c552894086db130c26685b70752108c27d825504a6082410385850df2) (ReplayFast.packedGroup 6 0x69604f8254833f238c088881282af29ec1a680f3034a29ec35281570c56058c28e8a870dba067a234c0db08d12a6e0058015175d2a1e33081758d4a05d253dc6a514f524be1c98609125d29ee1998a7a8ea717443a94a7b94a2058c28e834d06de0b1433ac62b0cea032e1b8836f014a032a20ec45b083929c607b8d2e94c71ae46ca4a338d7228ca4e3c6b51acd1a0e2eb89c68be708542f9441d8d061072263c62b098d233631e8d188f671aa446643738d7e0dca2e1c5c30f6510e6213843892df1ad44b748c1948a2302153c421054d077e35581de8eaf1aac3ab4a41800a3522519c5d11b4928be3578c26844b0cec11244df800a137a510c005156d28460078ab493e71ae46cd49cf8d263292384c6b50e11271e24c8a409377151c4e3411385fa044a3bdc6af0ef526de3578a32933b1a4c53d499585f634ca4bac4e51a3522a60ea8c8e8edb0da467540b18d7202c2214c55508511d4e2a3897a8ccb171c3fc464b80c209922ccc599077e21820d7c5c704a5045e01f8117013506a60d4837482eb2e040ba419f86e61bf40cf899c82eb06bc47f899506d233ac0ba41e9870e25d20bac87f11a60d3432588fb1026058c28e823b06de0dc40f482cd058a066433288e3076633c447a876d158a05e40ba89a68ccb125c0888a13113a00a4400464b82c6147432086ff06de0dc40bc82cd058a1d4c18241af8cca233c4ca8247069a0cdc35f86fb02c614740d7836f053a22a20d7c6bf14e21bec1b783710a06192a0abc1af02ad267e07f8a828ccb0d3419b86bf0df619943714995932a21345e388fe86e71b1c3648372933b1bec37e86450a090dce3438372932b0d04380834d132a233c425895106821afc4cbc1630a3a18ba4cac34d12c620fc1a086bf14fa265c264836f06e22e1462449758982283a317c62f0df91efe3df861492bf1aec4e7476d86de0dc416682c50ed9253e3188b32928f1b4c36a89c2819705e456240c98192032a332c66506dd18be5ec837102f218ba16ec5df05ba247411b82668227044c0a380dc923b177c16e891d013524be64c8476923310d42e4491380c204fa468c6bf0df523362d183a70901209657e88648f43125c56f477b88b631ba39fc6b91441192e0528625853a244a0b1c6f306d2028a047c16309ca023c48c827b0521160e01983a289bf08744a74433809a22ca1dfc4ed077d0dce26f8a3a803f13444a48125003e014a1a8c6eb008d028e000877b014622544978351112607fc44687ff099e1afc079888715f617fc6238b71147a11e44458459070e1574203888f0c2215ec58a85e70b9a176466b849f076a2b921a8c77b00021ffc44680a3125e0dcc44a80f306a1038e07980e286a307fc26786bf110e2bec2ff86030c16181c68c888f1a2e11e45fb83510f260e1c01289410f0615ec14d83970b4a298a1b9c89501e60dcc26786bf110e2bec37d8b7108f2179c2ae8bde86e7133c41240e396e2038c468435189fe05dc63240a3928e028c000877b111a1ffc079888706e61b2c1a9835510a60d4441c8625111e081410689950e5a1d3c3a181b1024a160c08f43518ffe22340798b71110e08041038b3d06a21d0c071872c877f18c437840a38ef62234000894712be028c26887ff01e62dc444981ff06a220e43658b8f0dfa214c4a685210c5a10cc1458125111e09c400e8205132a1cbc1984351911a134440e84cd098207fc1a8897510a5028e00087ff111a03cc44981ff08e611e40718687070e009437d86fd09fe192c41c8053034e214c4a6862d08660a2c4478271040a0cc439887591199014e23c852d024a028c5da83bf0886014c39f87a08c97221c1048b3d19fa223c39a8bd10c9622424cacb0d0ab619324bac7df0de21b543698b3500f628944f182a90506004400480fd02de06140b649738c6630224afc6610e490d462ff888706a2223c3198852904b03cc5b8888708e6286c22c868711161bf437d8afd09e613fc322863d112210e429681b117fa2094442812101fe1b624a3c77b125f00044fc87fe919b117422f8144904b0074079847308f21a1c22e86fb0c8a2b4c0bd8389125d208e1c984788fc7133421b852c8f9b2dc448d415589da13940aa47898a9215ca31bc4ed0c6e1bc20bdc01d01e60824024804d02f51dee000877b1702202a3bdc3330e02000440282b88b07160c63947798d9213dc37e43518b82082418385650ac2008c0748be480030d4400088808edf0dc4052829d170a2b123b6c19b0ded1d5e3208c2e8eab1524666475381ea2b123a6c87d10ea168443746f78e86321418146a38b7e1e7234dc6cb0d1519fe07b8c0a8c9b03a45f944338866189631982190c4a13942768b350a9225e4392462b884e109437f46259812176c392436b8436084c3f1435186d60d4230eca970b45184e27d8c968b332ccc5b38860887309d432687790f9a10e43a54545873a15ea0efc64103bd131e5698c290df512160748b368907043c245420b874e162a0d0c20b03410aee02e82ba888b0ec435b85cf0a8e2d541218484887b03d4183847308be33f2201c1a31aad0dae000836b10d50ef61de83ac871f1afc4cb8ad286d7000443882b886a3000443b43438726283c20485648487167c2cc81f104850a9e0538ac483f302941a841a1872a158a0c8c861071a215a08acb5111ed)) (q (ReplayFast.packedGroup 6 0x34e41af87a680fb037c03e8a2d105901f601288fd10c6037c03e88df08b628f447d8125101e1c445d1412597021c44448407d804a23f403e880f1702224447e80df188901f606f80fb142e28e46258890804b037c14b88f916e2218c03e81f909f6237c46687e314ca009429684d1105a2bec47883071a7221ec42480590a3a058c06f8b71052e23e44658b8b143e203c0928bd7123e2cc60508910943f044407c80fb0d76287a57dc8fb119615543d3863315f62e9415f8a0913c5009602c829711f201f446687e303f2037c5b888cb0876110428f8479090a2e2c13a87350f062afc1cb8025060d2afe5658b72919b07e403e80590a3a058c06f829711f22dc443187ef0332148c55f81b1119a03441c78c22919b2afc0d8811b00b20a5c47c80df03f2148423c8523033201f428e816316e2232c0238b8b1222247c337840711992afe02c829711f2037c0fc852108f20e1c242852300fa14740b18b7110c6232c4078b31105a03ec07c87d31716291c0f08ac711f602942f9891f0cde23c42f38407157d2cc606f8a2c83f301f402c851d0de6028c06f829711f22dc443188cb0f462f240cc8525088207e429384cf15f62aac42480590d961bf41a388a28a4b2b4c37c8b31147614943374bc9852e23e402c87a300fa037c5b8852b08822b4c5e3c6cb0df12ef656587929517126454542c38586307214bc29717792f0e02d8cc095a308cc5684297852e224419d871b11f52efe19c882c977b0a5c448871b15ce23ea1b6c145065d07ae62b81ea852f0db414b88fc97730e1c3aa429794960a5a5dac607193d2e9e38e88e8974b1b543698b4c86a31b741a84a1f92d61f4a2fdc6b50da2212447c88e90592287c41689b310921fbc0ff8d3910c618dc2fd89750f4e2d3426087550a920e1c6018c670d4117ee0ff884900f234e44ba863305760efc14885e30c4a17ec5a64ba391221fbc1998a5106060c1441681ff01be21ec35a8acd17460b8c16a88730136279c0868a210fa52e8e32587d313a7274c02d82b68c970bec119864b138d2b3608482fd14c2271a50bc7ef0d66294c06f887b022225ac53087d310e6293423381128bef22bc04d80730bee2482494ca390dca102402c8abb08d617a231ac6351599182e1b7824f04aa05dc151892888ff1e9c43143bd88fe11f408183bc8bd317a43454603912a2e5c4438ceb168a07fc10382010d8a285c371860b0c062aee6ad8aba942f285c44886c500b2221c51c86e512122e7e235868a942f214c44788930c52285a5cbc20916892b1603385d704d51296252868a940322546758ae68f9b16ec07989f9041a08145628393090a1f32289c5471401142e02c84650912142c28980008a8b17742a2469b80b21a6a5c8c5d5139e1cfa5bec2c305961d1a4d1c4670216123a2f7c02919550cb6150802113460cb437d85ef03ca03140014b6186762f0a110c22103e234925afc643045a16325aac2cb04a52d4e22c848e96971b143454b498bfe34425a2cceb06052c8e623888a81e303c459144a38946225a5a1c94d1a212ce60bb8928954b1b8c3728409154a1842543c3d9086219ba31dc63b150d29d635a831b14ea21ca150c35306560a8437d4b378432214a598c6f90dfe0a6c6144b13846628423c7c6b50baa1e3a584c6d5029d1e761c685bf13e203a407b86750f3908e611c8d788ad715ac3504b0583e207d418d4afb8cde19c42f38d2c8f97075c6c680008f131aa41d485b50b15048e0bb81228c9f109c3e5864e8c4318843c44af185fa2bc2572c2190ea92b8604682e313a52b461098266959f078c3944acb841a321a33ac4cd098611bc33a4ac982da02b40b44ac581e62f5c64d405780ae085c01d4abf872a246a559c0ed194d0f3624983cd0769208e26688228c372ef459c861b11e52a6e03283d892132fe434285390a7e1b9455986e2920b3584378465b8b5e16222fcc87d0b4a24242e389050a8e25ec41b42b58bf20ad432d43ff87fe2a6a55ec3a911752a6e0098a9a89d320c427488ec866b05dc19a4abb97f2246a4cbc8bf128126162118c2b117d25f63548c2a83f707ec35040e189b203824a8c0a114851dd65c986bf11a519d65f285628c5718ac35283730a0a1bf2317c807130a176c314821905ca0a4c56a8583882a160a312cc210ae5110e33a8157088614741a686cb0ee906de31281b711a621344a881b70c4a213446986a5088614741a686cb0c5d06de0db897d069a265a3dbc7b7019125f6221851d069a25f24cbc6bf0eee1afc35289968eef1a945c946258d4a055c123834d0eee234c1b78371014a1b2c37d8b850c491dde1a6877692fb1afc0ab81b70ee91dde35f81b7048e055c221851d0eeb1a943ba476f8abe1024238408382ae110c3b780830e3223ca3aec33f06090b4607a897c81070d3422181570a3a289c52883331ab60dbc1b88303014a08141068a6d0eba1ddc0dc808305a12ade3b7844302ae1c64408476f94a21a941a684430a3a0da4675862b06de1b2c3b786fa8eeb1bec1b78371053a02945c282d10eea06e255ac00d000a1fb2221c6a502c50fde29583f708852ace26c8610956300ac10f4aa58bce2a1e29f85868947016405144618946118423e46198a921862058c5470b9a285c2b880b1007300e41bf4a7b805a04fa33ac6a517b2058c28e834d0ce9) (ReplayFast.packedGroup 6 0x1a0c012473994c6009236cca3300491ae64dd80248d6f349401241f78afa07da358c995004916c62d880248ccf24dc012465f8db20092159c2b30049196652d80248caf2ca4012465395ea0092311c97f004918765e880248c1f25dc012460b96c600922fdc8c5004917c653f80248bd31d2401245e3935a00922f0c57d1265175e54080248aeb15d401245d5939600922e8c9d50049173e4e680248483090401245978b2e00922cac595004908d611a8024847f08fc01243b1876200922c9c5930049173632b80248b47194c012454f8a9e009211dc23b004916462c880248b3f1ac4012459b8d6e00922aec5d50049154e2e880248a9b175c01245478d720092292c5cf004909162be8244898b168c01243b78b3600921dac59f00490ebe2be8658854315f448342718afa154a0f6c54d004906de2a38024812715f41db40918afa1782021c57d076901064878024807f1734012403d8afa178a007c24f01420942006c0ef181500163ee8093000a1ad404886670fba001435c80250d6a1fd4365803f00820c641a38afd0fe21aec3f4898f0e3e1faa002c7dd001e0014006803d00861f241ad8a44808700f402c81b70fba010c020803f0d960c7c18c869d068e1c6c3f88afd0c3a1fba01ec00f001a00143ed87dd066600fc0208319068e2e0401e87d4836f1fcc13887df036e1f74020803f06320d1c1ad87f506761fa4362845b17f21b9426c833b00b21b143f2869b06560a840f685f10e7109c6007827117022ad201ec03d007e0d761b88a4f14a509c63f980410fba00fc19b86c5007a003c002800d04e2207c4d986e30dca07fc20484c506ba1f641328d2706310d760b9830500b21f9462b81eb173a250406385e884e31fcc19b803d001e001401f800d122a0c143e880df039a04d20dbc7f30d8a1f74021800f000a003419d82710fb62e043ea81b70f922bb43f5850d0f4109c602c87dd0086010401f831f06321a7c1a3835b09262c443fa412596c21b8a08ec0f5194d00961388891023a23ec43183af004a23a409282711122076446587ef09522124185c30b06b90ebe518802511d209c438e889086bb1b1458786e3040224a2138c27111f61b141b487e700b2232c18286e30dca0c0c07b846b13fa24a21a6c6c5060a1b8c07b8303040a24a214bc60b06e909c60d288fd004a1c3c47441a5866605161a686cb00b2294c19689b2824b203c0798125101e2e0408e8890824b28e447d411d804a2e9a047c06702222a2c4b28d8c804b049408e880f004a130414b851d00b2023c4488001148e17ec47d408f804a13040478a4711f5023e43d829711f2049442485c7011e0474407886300b21fbc38888fd0d960c0c182832d01be0d1c0a2819d86fa0afc457810d026a28d418c4145839603d44164125811e0474407851d00b2299447d8305122a20b4431812517460002092c86300b20bac1a3871111fa0c0c051c6cb0659023e518802501460ce468e811d101e00940928059105a13945a688630c4606741a3808f028a0b8468887d30e2203e447e86cb16b21bf40af88df09e61494233810b076a26e42494145804a0a5c47c83470c46130424285e5119621242e3835d075e17f413881450e2223f20a2c0590d962e3c5c586fd066213dc0a282750eb21d6c2968cfd0e8e2df40d243af8a6e152438888f11a7223f42b1830708da1a6a1aec2970e2234fa047c623023a203c0e58025052e1fbc008855104f6023c2fe83af1a7e01cc1ae419d804a20b42728b4d10c6188c08e880f1a3a049414b87ef05d621ec3888d63115e0b5c086865f063232cc2fe85510489023e06f80fb060e1f4c0ff808e824b028c5d2411d81e60c1401284c1052e23e44658a3101e627e423c81ff070e0ce441684e509da2d342f287550f9a23c2051c4ed177d01f619987c50d59009614b88f900fa241c478811d004a1334497402580fa23c414b890711f2135c47d8125023a0c1c102820d16e2232c0128c9b0c9a3012012c19d105a016428e86f3014601f44788d3910920a5c483802511f2232c1c6855d0ab622dc34d860f08b6203c29288de8c1f01643658b8b171e2c340d5891f03622542292c1cb00ce126409f411d852e23e403e88f1120e135c47d819d105a049402c851d0de6028c01288cb01e603a407b880f039605a40a084ad023a2a9c33a847107262f9434d411d82820c0469c886310920bac1a3811c89af133c30389d709ad049647e8711024a2244307880f0a4a23f2307c80f11fa0a5c28e85fb8bf621ea292cba310c5049647e829711f201f447880f309ae049447d44d7899e2ed20cec29700fa241c4788a511122067447e88f109ae312a0d5c735157e25020cec0f509a2016414b88f908e611644fa88b71436237c4978b711476232c4b9880f0932285c0ce81ab0a4a2b4c291866f0df619a414d860e942f14a4279887b0d762a7a4b9c0f509a2016451d8485034e27e43e68acb16de18f45d486fa89af0a5c47c860709ae29a223fc2191ae104be6c6812f12c901f628e805900fa22440b18a4b11f60d7c23f407d93ee20b4012886300fa2d9c4ba87a7169a1a64346807b02de05b41bc89dd063a21ea466c0f7060907e60b4837d031a24d2012c29711f200942e3884910c6241c10c85a512e601f653288fa804b218c06f802500fa212451c830711f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x228411b89eb12c9058e0b1804085d7056437b82eb101603cc2f942b184320a2c158826704ca177403442eb90be18ac446815913420bac577815906761b141a38a47098224f2315c1590dba0da439381590d8a2e0440583370dc617fc315885f11860b9439c87e5069a239c4c185db00b62b5413383a307e601ec37747e58bbe32c239cc1590def2a8c41446ef93c20a32315c15903fe2c3a2fac2fd1aa917ce51c81588a9717744ec450583aa244a219c54d00ce1ce2216c1b70d410dbe08685ee86cf0ec44d1434b901e1fc21a4c8a102790cb62a7854705f61a82153c20902bd066e29c805903361bdc1a48c8d06dd066e1a5819b06e1092e11d85470f8a010418f804516b90616154818482c71f94030880e82bf03d4183415991da058c44689450e362e840ac85c70d96217c43b824b060e037c07980f5101620a44d0819d068e0ddc4078a6f00e61bbc0af8164849721dc446885f0d96171c02c824b01be03cc18080f510160cb441489a1068e0672125c8ed10be0824473863303fe21dc44685c7048e0c1419c88291242203c1258367054e202c4d08d63033a0afc42d85f504a604342a585f3047e011409e857307a200f2153c88d049623b442f820911ce18cc103820103fe016408d85050c8206dc153857916da19242164367849621dc42f88ed0412239c31981ff060a0ce44148921101e171c40f880b0a0a19041b385e9086514164058305067201645c586cb0b8e230c37c86fb06aa05ec5aa8504849721dc42f88ed0412239c31981ff060a0ce44148921101e01645c586cb0b8e089c124824b0c560d541b386f90cde207c4058a43014e141240fcd630632043442d43678c7219042a381b70bd20d9a315cafd0df6151c0db85e90c720d9e262857911660e9c515434381ee03d40748003164a0cc2153c85f01e6276c45989f903fe082447386330bd105664768163111a2e844a28845054e202c43b8701111a202c02c80f30686047c0908159013e2e1402c88c301d62e2c574434380b203cc07f896501d62e2c5b6882910be2224170837d068e203c04e862a82b3230c343815906e50a9e43b8163111a23b44a28ba1054e01641a188db08b60ad4459806706ce1edc13685dd11ce14e434d47b786ee22742e4c10d06310d9e02c834311b60ad445986410b5e23b41138cb70b12239c29b85dd12f6217a15ac6410b5e0ea461f82b48687023c08880430d962d5c5bb834709e6277c5068318854f2234153887705f60bf411d87d9103e016c132821710bd0a9e153823b10ed0a9e1b38059054e239c44688770bf6151c3ec809d00c20c7c13280ff022207fc46d8b8b16e60d0c2e489a686cf16ec47382a78ea6217a0b1c05911da058c4778bbb0e1a0a9c1b388e710be2e044618753108a34842e38a5114a60ccc4d980f701d21ab45ce837504022ce43db4367854e23b402c816306be23bc5c0880b0aaa2944414885f0c6e23a45298a271366037c42281ff10ee2b3411d87e705f6207c1d0807906cd23c611d87e691d3217c02c816311de2e044058a53144e037c07a884510ee232c41442a791da01640b18bbb0b5e23bc5c0880b054e239c29c885f14a6289c4d980df01ea21140ff882910ee2b3446588e905f617fc40f855f00f2016c5c148e9959a232c17d881f15c2344416a88df94422356086809a91972b345b589c7115e1e2e0458d98854f01640b18bbb11de1c3415386b510ed0a9e42f805902c60d7c4778b8110160a9c42288770f16086431986370f4e25d42608a1d0eaa18841c385dd141e0e8c46d8d1115c20aee088825f0fe60c62153c8770592091c02c85af02c60d7c5c0880b11860a9c0888a53066626cc07a86ad173a0dd40ff8829068e2ce431b897504a6287411387550c420c8c43d82bb00790a9e46d82c900b216bc5c088c314a60ccc4d980f701ea03a44aa86ad173a08041a58b390e5a0a9c129874f0cde04142c28a8291932a6418d48c58c9a03dc5f248b785da2a22002c00517c5023e002808e833b00140ce412f800a04ba0fcc00503f117de00285f68f9700143e548af800a2962455c00514e900e600280388953001425448a5800a2472058c00501610b7600282dc87bb00141ee47d9800a1f62450c0051b191d6600287588e73001439c46d9800a1b6230bc0050c2d199e0028666913b001449a46db800a1b6a139c00504e506160028184864300141904891800a2352444c005119121ee0028c0290e7001460b45fb800a17ea431c005175d216e00288ae86ff00141bf4385800a0e121fcc00507f12126002896687f700141fd4383800a0e0a1f8c00507e120b600288a081a30014068480f800a22aa3fac00511111fce00288728fe3001442d42d9800a0b623f7c0051389026e002809a8fd72954088802885bf21ac16f881a8fd313fc5c285288afb1aec5038111092e2292226c5df089a2a6a15ac3a90b6a190451780ff13121d5a11cc57d0569009611c80248443088401245138a2600923f3cac500491f965c880248f1f1e3c01243cd8afa0f32058c0b100491ece3d980248e7f1cfc01247df99e200923a9c753004912f625e80248487090c0124445888a00923eec89d00491f664f9802487370e6c01247d58afa32d23e9c93b00491f364ce80248f8b273c01247a19b3a00923acc95b00491d264b780248d07) (ReplayFast.packedGroup 6 0x2d40b6816f111206fc38e89dd0396146424f896509161d3205ac2af0f4a02d40b3c68d0d320d2a05ac0f5103501ae06f81670d2a18c42b98579073e10441cc841b02d60d7c35286d10daa1b4c35e868d0d2e1a6436e871b0e3a00f403580b5084e111400d442786f2109c222c5fb10a1109e06f80f5050605b44ee831d10a102d604680b50e4e2224157c0f505071c043fb40b58036022c1be83470922263c42e895f0b2a15f2035c37b06ee0abc00d806b016a04fc24e89df10a101ae03582f5027e04d4155849d090e13120c2c095160d059e34a86310ae615e41cf84110732106c0b586d10da61a3436e871b05260a44170885b05ce0dec15789e1007a01ac00d84c50766043c0b3416b8daa1b4c34a8427084a2cd4318841b0af21044429816b060a037c07a881d13c628940b6818502dd05ae3698d0505260a4415c8b6905520a0c008816a884f109434a897906be1b5436986bd0d1a2cd444986310af21e54289839f110a21ac57e8347056a279c4458af107e110960d2835e8847069459a44218daa1b4c31883e98c662cca1f3c01517650f8636a86d302be270a1e2c44b07ad0e6e25b84b8859f13b4301424d8ff62e0442940b180021ebc3d687870f720eac31d4087899e2c72042c49715bd020624a8488800302c41e2842700021c5c2114001878a221c058824d115a109c22288cf0e4621c45c08805084a26141f48081010e0f841f3808508420b3c000839a878b093445680b111a61ddc35383e90102021c04283e107ce1aa44cb83b110e21a9446b8495078a1c5c56f8844888b02c443b8422884f02c442f44218162234c213842108890f161f483e707c2021c04280810d4a1aa41e288d6888b181c33644238eea235a058c00101610f1628689968163195c46b80b1115a0fa41f383e1010e02140408423059e1c341e287a88847108c210861c878b233c2e28bb705921c4c41f40b187d20f9c1f08087010a02044468887078a2e044598805132e166c1d8849906ce142c2f186f30106055c2aa8445119e186c05845e3911a221c5c0880507d20204043808507c20f9c45989970932166c1d8850b11ae1df416785250be2178c307477d911a221c1e2883f084e10843be82b9119d22ce212842312f922361b48425084e01645e387a890b30cec494424b8aba092a313c6ab0c4d0ad635582b4800b0da4002479d849a1e72254c369095114ce36285328b8709342e148298d5e31ba3e5c5b316bd1eae2ef88b286cf12641b347a583aa22da393c08d0f951c862ed8ac285731c6c15c451d8a3a1c8224ec51d0939127e28e849e83bb14740ee44f18a3a13c2277c51d09dd1c9628e87248a6b147439344558a3a1152228c51d08a1146628e851882b314d40ac41d783ae05620edc1db02b107060e08158838b07140ac41c7838e0562271c4e302b11386270815883b307640ac4497892e056224ac49502b1126e24d8158889311240ac444f889e0562298c53102b1112e22581588a1f143c0ac45118a220562286c50d02b1139e2738158839b07340ac41d183a20562275c4eb02b11c7e38f81588a5f14bc0ac47198e320562387c70f02b11c5e38b815883a7074c0ac471d8e3a056220bc41718310ae6386871905711df61648cbe8be318c42f847138ea62162307c0150026002c3be43c590e2000412688ad084a108c30786670789183e3898159110e000412688ad0a9a26cc5d881ff100a019c307471380b21c4a336c5bb0cd10ed62cd83b107690f164be88be849b0f142e2824d107e00043d285ff10b2108c21083c1070e0e342ba88c6878b0f140ac888d119d195e02c87aa878b108c21083c5070e195c63a88ce8caf093441f80010cda16fc463865710b119b61e28387084610841e043c5884610841e288c70c3b16fc57c43c5849a20fc00085530eee234c0db8427084218742b888cf0bfe1714334424d8002108c21085cb078a0f041c3838d118e19b40ac824d1052217e3bb88d29053109c30e88cf1a9e1ea2126c5cb00b2108421183c507820e1c1c688c70cda05640008425084e1dd430e8527119e11bc60e824d060d19b602c866d0e271c4c3d5c6cb17251c4e38788d68cdb0164469877511ae2c3c00081ff049a06dc21384210af21c4c2ff866d119d1dde2128421099e149a000c82902b21ddc46b80010a72231c3d584c1099e234c36887a710b1211646d88049053000429c85411052221c422833306060c14010820f0ece03a453648298eee1c5c46b477780021a143bb458f80b21be2000c0590002231c2d488288003016400088cf0b5e20a2000c85f107e176c213842300b220a42c785b5044e22b446186f30eea239c44688b30001239e402871b11b72e0444348c391ae1c4c0ac88c3100a2ec4443871511ad230e46182e510b1230e033894b10b122ce1778a66911b1c4c46b888d0e3e221a446c14506821c64469485f80b216dc41448458b6e01644148845119e01642138685084a1be446b885f10ef1c4c0ac485f8f56133c38688d2908b16dc2138421059219ba414c423084e161a251c9b3103e2bda0b5cb09013602e40b542b989462e040ac80590002201415c8814903f2ef4308480b8dba2d1239cc209161d1bde279819686170cec18542eb86820c2a0acc15906760bac42288c3061512d608484b48c570b8c16a809a8be7)) (q (ReplayFast.packedGroup 6 0x5d448086b511fe292c24b850d091a1a7c56f872f154620bc0e686f5002e03ec09b805500ba1fcc021874880030aec47f86c50682016422d8a9109461b5407484d909921a2c2a180008e5f0aec47f8aa3105e05d44808b81102203e456682eb10951bd615d88ff03c21b563628a9101ee1d1c57b42bb970220440d289011776294441782bb11e6219443e833313660f0c36a8d5b03fe2b2c56b860f05fa0bec15f89d3002d0aee21281a51776294441789010dba2e044088865085225d43d3863710fa13045e58485066626cc1e1854903fe07ac2b98579109617741c383a3141e2b8468882bb11c11b5652989b301be232c56b42358a9e08d41da45ed8676204a2e8c49b15b9028e58780a3147115fe2bf83ad18021e1436384148aff1bd4345838b0bda0eb43c3835087770eec293454b85de0df21fac4fb08fa077464b8956878f086c2a541dd83ba14a21c5c4fb0d1211f4342857f180107760538526830f1b2c352898f104e1bf427b86fb0c722e3c57e823b171618f42638b2108720acc1c588208143205c38888330e3a1a9436a837d0e3620bc05086bb0a8e209c65b84fb044e0fd45e640a1902e1b544f380a1196e089c18d831905fa061c3e88819042e2c2c2f981dc8143205c36a836904761cfc34e87c5171e2e2c2a6882108760e341e385d10142184236ac2e1103101d608f8075024119f6210873a8cc70e4c375464f849219c2313c4e50f35179e15c87248b571aec4078a9d11210f061d48539071a1dec54189b70b0e16ac4d283c103020a944d486630c9d16b654581110e4e2102089c10901f22984089809a869712541a544bd81f603e43e444a39ab62fe43728a850dce1b04203874d0605125617d82fd0f91108e36c81090979066e19985a9033507460e8809a8657089c4af42698d7613842588465152a124c088849e83b713ec31341c7838e076c04d417d804208042d685eb065e0cac0be80c50e5d0196032826888131c1433e40c780b22b2c2ac868b018e0c12157c547055d0dbe20485e7090d0b3e045836e816b04440ec813d0fd6018c40789de80eb027c24a406b80d60d7c03a8423016a0854167442386be01d4035821d059f069442940b580ea02d403582cf166e20e2167c075016a0d7c36986d5084601ac0ff86d1048e087c4fc87ff02be0c1c40e80df059e01ec0b782b90e4a0732000c00109451d36000881e8617000418542eb80020baa1a6c0010699066e000819a8e970004462407d800201f23a3c00110b106ae00081aa852f000414b41eb800207aa3a1c00115751cd60008b7c8e6700045bf472b80022a92389c001121119d600086748dd7000448d437380020dca065c0010195038e00080e28b5b00042d6417b800205ea336c0011851195e0008be488070004201461d80022b1a20ec0010839186e0008bd68c230004488460f8002340a2f1c00119b5144e0008b4e8a170004496415b8002056a25cc001123d12560008ae8892300045d6448780021842222c001170d109e000894087db00041f6442180021caa20dc0010e65105600087b8881700043cc43e780021d2a1f0c0010e8d0f36000874286a300043c9416d80021cd20b3c001147d02d6502806a80eb01ac0ff86d50da61a3434c8167048e01d405a83e70b6e27e4595830702be037c4a381cb16b60f840ce89dd101e1bac56440b582ce01ac0ff83cd016a0c1c07a80f30fed02d60ff86d50d1a1a641a8830706f213b412380df081610bc58280b513ba087c018816c881703cc3fe43cd80d60f3403a8167048e01ac346869907c203fc088871d06be01d403581ff0daa1a3434c841509f6102a20ac15f060e217441380df0169102e1af86ab0d7a2ddc15c8a7887c30c7c18e835702d501d621083e1081601ac0ff86d50da61a3434c815f060e037c079841510321fec27685fb039601d220ac0b50fee17ec046807705ce248a05ac4ed00f602d21f0c40b02ce091c03581ff0daa1b4c34c8013002a002c1f383e1060e037c07987ed0bf6072c3c5440b8daa1b4c5ad806b079b07fc18380df01e603d440d88510ffa13b44f7439993be0d642be416b83e209120b3c16702d50dae3ef823b14260eca157c23b0fa505ae210806b06be1b5436986bd0d1a1a6434a8013002a2dec01c85710aa6176c12d8bcb15fa0d1c18d836a82cf05ac210871d06be01ac10d821307e2086435e868d0d2e1a6434a841b01be03cc07a82af0ae210542088399081621440b389590fee22240b742af8432154c2ee85db055e21945bb84f30e9a1ff408583cc8837282403542af8aa6096c18f831b02120d1c57e881082d701ac0ff816b0dd60aba1f4c5c510790e7e407831c855f0c1c0af80df102e072c4ff883482d727e43fc404b97162e3c21d83c1078e012c590406b800205ac1b4835f0d4a1b4c34a806b0e360abc318841b0af215cc1c383990b4a1c741cf833910ca215c21d8b8f17160f041e383e9007a19041238b310cdd0fa60008553106a01340258b21158e33921cfc5a50d1a1a641498291057e0b8442d89e1007a064c346869510de21f421d85d0855f1b543698695055d01ae36a86d30d2a01ac157c013002a002c1bf83e90af1059e3d2816680d701ac18240b582da05bc4ee842e80d7037c34a86310af210442058399083605ac1af86d10daa01ac4bc85130086) (ReplayFast.packedGroup 6 0x49e111812f0262024c02a851b113a09b40b1800903e607d410982570bbe049c134850506ae2dac15e83af07e60e9422a83d6824f015428d889d04da095c2ef81630422088c097834901fe04c4093837d068e0d6c4348b57053e238212bc163042607cc111812f069203fc02a851b113a09b42d281310d4e07fc04887150ce6095c09f80df04c62a0c14f8cf684c723745a088b084af22841bc82bc822b095c0ed811484af0a7c45e422382c6088c108885d08b6058c109821102621c5c43085390d3621a2111c163025e076409f803506920424098809300aa146c44e81ff0072088c3e78b510f760f5c22582ec8447058c01a810908a104be02a851b113a09b42d28131025e088c17e810906960c644c980df01f20d1c12b82a109361c74131827104f90a8612b8055025e088c0848319068e0d2c07c80df05fa264c098845304fa26d4219425780aa095a097c055025e095e3d5849d0e3d04be0b18213042204bc02a851b113a09b4098809109360df41a3835b04fa2d644344223825e015428d889d04da04c40b1825705da086c11183d3093a113c04842578fae04bc02a851b113a09b42d281310d4e095c07f812b15060ea43dd85df0bba174400b87cf09ae0a7c12ec8010e221f2212bc7d702620c641a3835b0f922d645ab871f002d01560b1823704ae228412e8054844700c444d4055846e2284119822702c604c41a5813d01be00d42a58347101e0d6c186805501f212f401c838107f60fe41f88383062a0e645e5871f089a127202ac35b068e058c098822304320a8402a871b0ad101560988227068e0a8418a830f00aa23fa18ac6a70629015619d86bf14fa2bf402a430f868e0d6c150871f061e15f619d8be0861f058c111821910cd0a861ad816303fe15f2111c2371142058c12b8233044e07fc1b4822301a216ac2be81310d4e1c6c150830f08a516ae4c888308afb264441945698d9620922a5c163046e22842a5456783fe26422a5c25706f9146e1ac85c888a7058c0ff8991105d114610c87bc8893076c42e440d8422215a1bbc21710ad0d264b2834886972594450813484b3058c12c8061101e0c6218ac5af061f19046a58afc85e7019c24d813c857713ec0ef425d86260df20e1c06105d9058e0e18163046e228415d813d00c20974176c80f06f90aee0b1823711420434189889d06f909a6450850511aa04e20b1c7b702c609920e1c12f026209a424b87170e3e126c38e853103860df41a3880f00c22a24132826f04660c4c2d2813501be00bc131827d04e212f407c86bf15fa005a138cca704e220cc3ab882e84fb23845ab88e484e3329c37641c384d21c7424d871f0e2e125c09781c3113a0bb43db8377021a1fc4113825f04ba04d434780df04e209f467c42718262098c15d834b194e27b418788f684d3070c179826905da16ac24e426984e204c41798043025e070c1be880f06b20d6c030851d04ca09bc1198313062a024409a806b0736218c06986a10ace15a44cc849d04d215f21cdc037005e226c228840f081a2662138c2f3026204bc0e182ef0a961c5438d880f06b20184132826f04660c4c18a85db0cf604d4544802f0086127436d80d3190615f41fe827107350bce17982ef0fc90bce098808f0126019c09781c308920afc44e82db05da1edc1bb810d138e1fc4113823304be04d434780df05e6238447285d30b5e19044138a870643134448542f381be0434098832105420bcc2bb432188660c8427d8a2101f2077c00b4449811e019c098812f06fa32c41328347101e0d6c18985dd044e08cc454834b16b210ce25e8432869723841a588e488670f94419434b996e2372190c4fb03be0f94417430f82621a9c1d482b5150620bc07f8965063a258451086910226005a15dc8b9116a32dc45e42218fae1eec0ed87c8838708840e182650be60c341be426391fe240c45d82b511c5070e11086930d3a04c444e83210386043412f813504c60c3c2bb82ba861f00dc43d42bb85c20da44a688610b4e1c5c38884d710cd098e44e81c30442043409a86930642097c170869d0262098c01b857710d21aac3498321044e0b841b4894d10c22c7c098426385c20bec17e87bc84431a4c0b1825d0641058e030880f0be60df2098c4330a8e08ec3ec8163044209942ea85f300b601842fd880f0d3a0bf417d87a10f9e0fec3dd83f907e203fc086811102622974229809b004a0d2c28d838d08b611c414f82ba84431f64110806104c61f142fd4221884608ec2a3830f0e7e257c1a3835b089208442a786f50441112611d830f12be1cfc1ad8547063e042436a81d5011a1f640b1865d006a00c4224889a8deb18e402c87c710d111260ea813f0fb2058c219844908a214c2224c49d089119761fd83850cba1ada187c6d503aa022c34f82fd05f60c3c08887a1026a0d6c01a81b307f215f2187c2fb05fa1a7436a81d5011a1f640b1823b0a8e1adc37a835b061e197409a803507f51bd636a81d50fb20df236ac7d90a8e17ec407869d0f420434088809b004a0df408880ff084610cc0ec81cb0daa286441946d5853e209c45889f511b9150e0eb81c50135136e0498422857713040ac4175899e128a02ac4db105d000615d8175120221f435a88ff17022044525800111c2125c2868111091a1a5c5c0881110fa000447081110576))) (q (q (ReplayFast.packedGroup 6 0x16c09d8499110a125c510881d00be01be36c82d280bf01540888a21103a01bc34f805b027603d424c8497026a00cc35d80430926062c3f7809b015a01dc02f831880ef0164383872680df0154088805b027603d424c8497026a00cc35d895f13be21043fa80ad00bf017c10d83210075017e18481ff0076214c02f83a080af0444233811301ba320c0c784bb029900ce19986bb022225ac02a8d0510a6058c4c687da80230154445833300220bec11980bd10b9004602b801102a61ad402a888b10ba00cc17e85f5138e0b8c0378a0500bd01be00383a480bf0fcc20980770ddd00ce42e805702a6070c01c837f00660994585862b0fe61722019c85d02a6070c0198057006e04bc008823b00be209c45788df027e332c1e8809080bf21740a981c30066238411d801111ba0154445819b059a06a40cd403380ae00cc1c3801111ba0b9402087e5024e14e455c855e80af054c35a806f016e23842ae85df10ba030402b825b042e17d43eb405782a603040a986f300aa222c02f8a5103861f5c413812f0ba601e402b88de8183084411040b790ba054c35a80b7047617d405e869d05f600943eb8b0b0fe6026c08687a0817b054c35a85f50386271c0c98b0b16261f5a05bc0b700221984037809100ce126c182830301be07fc64880c2816f198403780110122019c0a98055111602dc5288827017a2b3406081490fad030617d88ca817b054c35a85d3025625aa05bc66100de004404880670fc2169446e815307ae02dc41384d711c61b4431b84550116354c58985d2816f0154445801111ba02640cd406f82a61bcc02a888b00de02dc4e3808b00c202f442e8b131996030205ec153138e018405e40b785fa0bec3eb81f305fa0bec3eb80551116217409682d511be088a037c01111ba054c02a888b00ce01bc47080b7138e1a6417e82fb0fae07d404985a707b60f6424d8a5109ae115441388e30c6e21720fac9c70d3a015411d85d70fce1f1410b82f6816f01bc47080670022237402a888b016e02f611d823904d902de04e80670772024c29c85a707b60f643ea849b086202f405b826f044e07fc2c4858b0c860eac3c2878d088a0f9c20184f90a5501be0a9806f138e22ac2268093047501be033815300aa222c34e82fd05f61e3c3eb8093089a0c0c52881ff104e09bc13582ab11bd00460a9801100ce17742118981012601bc47081f5089a271c34e82fd078e1f5a0fac1530d6a019c211809307ba17744c0839d10f60f3c3eb89c716d6042404582f1063a22942b7840880df0154445815300ce108c04985dd0b5e281413782bf00de0e7443d8239138d01be1ec857b08622cba008c1530d6a01bc00882fb0466070c0c98a1110b901be1d987df02a61bcc02a888b00de030602f87d680df01bc10d805b00aa222c52888270182237a037c05b011a07d441388af0ba604fc0fa882700de0234457849d047214c444d423985c62172111ca51104d084e66180bd198d07d602a8a51111507ce665885c82a70154445833302a6015444588e50236110a0a9c055111623941f7841f02a6294a0e1c05b00c207d43eb40c3827e075c04d80c1825e2172010ca511066008447281110d7625ac3e484bd00b628845308135012a06641ea4021848e0ea43538a531366030c01081c280bf01c409386a7048e030417e805f138e294c4d980f5004220cc0b188e5038704c40f183c10e51058e17e895f08ce08dc08941318f1226dc2a0872880bf1a9c030810900be1c9c09a80df01f21d74419405f80c2017c08ac10905fa1ad4098831c80e301c408a885682630ccc1a389bc822b0154442811b048e04c445e808302ae155445c8943022a260a098c055110a294c06f80f5159a2082038c163117a04c403887bb05f6192c4e382e310ad01c642b813102c622f41118071025f0b5415b4071825e04c40b188bd038607cc07f810d11622f3404d862b09e62c2c0388313051208e4109422380b601843dd81f585f6271a0b1c055110a04bc5bc88b8825f0154442811b025e176c09881f50f76058c110c2fb0c960bc44e341f5826201544428661048e04bc4a185db0236058c02a888510ae0b940fa833f0682208445d862d1a2107d602d885705ca099411b86a7024e07cc45882270a72162431c81f484271ad438586d713c107d611b86b50de6070c07f8313134e13cc38586bd06be21dc57688ba838701540e1888483e701544428111038728845288820826310340984163810622f2098c3770f7504be4958857025a1eec119821104cd04b602d8cc8824f16942d785b50b5222e445a81151306215a08ac06100b6023c3dd82fd138e22f402a8885048e051415c862e811f0bec119821315e62b4415482e50c3209fa02ac16300aa098412c812d038501560b1813100aa146c08a808f02221aec4af8a1300860d2c1a4831912d61a7c2498035092e0d6c1fc8518822b058c097834901fe04241118127022a037c01a87d708b60a7c51e825c822b049c111812f069204240b1813f0396045410d87d707ca1f4208ac12f024e088c1a4810901fe0154098816303fe07cc3d587150442085c08a885c83e704bc282813f039606641348163069204240938039044604c404980550a362274136809107ae10c422a83f307e2085c0f987110a5a1344267883083e70d5c1d782810579) (ReplayFast.packedGroup 6 0x185c4f44127844e00dc02c87fb01e60c1c388886905721c744328b8f1716049c41a8237047622242d7864103be0aec1be858d09e6217444e83a7141a2b8a093ca4902f606645214113806e1c44434805900aa358c41a82bf05721c744328b8f1716171c0618319044e16f42cc84a10de217fc25c40c381fe04444f440c1806e0cec362830501ee03cc3fd8055161e2bdc41a82010e8d028e02c8867195e028a048c23b0a9a0242054c0a90c2102f6388886681770d1426e834509960b1c5c48350806f00dc43280bb10a60ae44338447099e051443b8868817700dc42980bb0682128a05dc8650572219a01bc853066600dc4298b2d0b8e02f412a86ad04a60a8c4aa8177017625540da814510d21c3c1858866817b214c01b8955013e1ab40bb8b9d136602ee0b68d5b19f901062c3858b054a08ba01bc83510a601641998145049a2e04434801108f6116c05d85550082215c0c885bf08ea193418180df01ea2b2c1e081ff10321d8411d8025006e099404e81c914c20afc09f80ff06ea12745e6817903710106126801108b619fc02c806700820c0c0ff820511e2356c29c87370d161b3c366840b07261dba05dc835049a004423d88530666051443488610176019c2ee84231302024c52889b3060a20640ff80df159a09ac3de82370426237a05dc861106a0934008847b10a60ccc42b83b30fbe0c0c5298d5b01ee02ea020c5bb0b52219401282f1008102ee56781308173153411a40b786d22a8443384c100b227dc40c84e509da13ac599848501761fec02a8711106a21a405c80f7017e02dc430895d0b822a9c23883930cae1a6a05bc4c11542219c40c84e509da2ccc27580bb0ff6015405c80df03961b4c2a480b7070e283c238885d08b21aec08886a1026a00b443d40b786d22a84433881909ca13b459986d3016e0ae4432854900b2130427580bb0ff61c4443480bf00aa02e407b80df106a072c2f287550ae202f4507847110ba116435d81110d4204d417d8ab0817b171c2aa80bd071210dc20388571336149205fc4f70d922a4c68781dd0fd2187205ec5c700b20d441f687830f860e5c30a843b17162e3c58040bb890a179407989f916e211e40ff83870eaa21844118acb06a102e6183847903fe2ee44ae40b78c3e253a059c2490cd502b622d84fb0c150256247848b096e1462048c359101e2274539406f85ca1f9202bc09b0d02075c1e2813d074e267a01bc06100ce016400887f3004a0c6403880ff18c5009611d8547002211ec4e387f30d3a0c6401288d4806710143b98021882a31aa008c01102221aec4b58033006e00841a3806f0932015c021823b14260e0402d835c80af0044048802105fa284c11b805701be00cc18240918042004408886bb012a124c0ca805f006625ac04883f9015a14643e887f314522982048c01102220242056ca51006d0256008869f08ce1aec088896b0d2e218c048c05b00420d1c01b803306b901be010806f0022066401b8033097d01be0108011022204f4014806700c229544af82370476024404d405f8042004435d8111092e017c52a895f046e08ec037884101360bcc048c19500862b7a037c06103ae04f202fc011092e008435d8111005229040eb830d1081008600886bb0222277c34f8021092e295424680290a1e075c526402180be004408887a10b5214e43538319044e00dc2aa858913be1a7c2c583a7140e1264038838d13522d4450684f30236020c35d8af1006600841c8864d040a0c1428b873701be2934289806118aa14a202fc05f0022044418c823713be1a7401b8067151612644578a55078e1d1202fc037002204443d08319046e277c34e86bb15e200cc4b5807100862834279805f14420dfc1fd83f907e21f3c5738bd508fe1ef202fc93f0fa220ac573805b04360c1441880df12f204d40008199186100de00880330d7604444b5805500be037c04887db01f600d401b881d012a22140568497026601bc02180b3010e277c18c88950d3a28344fa888f0eaa15dc4bc857904be0e6c3188a4d0a2a2cd2037c05500dd02ce1a380550022017c35d811112d602443ed80fb103a02b424b84d102660254442802f00b6037c02c80430166124c2798a3b0dfa149c44b843108761fcc44982f1017d02ce02a849700be037c059881c815b015400886bb022225ac04887db012a017c07d881d00b6037c09e80ad1482062411b823b0136010c0eb8a070167134468640ad8222277c3d0869f0086281a04ac05f006e00d402d811100aa2a2c24c8095111e330c2ee85450fea02e41ef8a4d0cf2103c22a81c4812b016c545805f006e1a0c24c803500b2044429c809513be0c6434f8227140e0e9c18b409580b629043fa8189044e08dc137809b0b4a02ec10583d68123004402a80590d76044417e8a1308ce2bc4113823b0122019c54584990b5a21043fa89a30e1202ec1d384630bba09bc2b583de81230154008805f01f22074509823b044e1aec23382fd01be01640198111110a010c5038493092e13cc2688127010e22544fa888f00d61a8429b858b0776252202fc6bb022225ac02a805f0fb60bf45098af1016608dc11d84990086015a02fc0550066044400c805b0276125c24c888500be023404a8237149a0ab4132826d03fe086c2d2888f071a1a8c18480778c9a19d202fc0550222)) (q (ReplayFast.packedGroup 6 0x9243658238849317142dd8803031a203211cc23b03fe01640c5880d00560b8413382650a9a011432841558416088440882150ffe01643fc866502aa07fc56d806b040e080401586330e221e9c40a84c1090a33f43968785045e06dc2f4857910060e1c309843b18b908be32081c3189a19bc293852d059605e40b641558442204410a822f005601ac02c820b0cca1fe43ff87110f4e2054260815f017e0554320863d0c8a2e3c21c852d0c3a027c59d415584161ffc3888815024e01ac3d384c10fee05542f28b8b171e09d4337852d046b0b2c30e423381ee2f72117c80d0442204402c820b0cca2dcc3fc82150ffe170c0af83070cfe03a4553867508e20e4c11184710d9602fc24842238e222052110c2150e361ffa10fc4c103e1086e27d86cb16ed086602c823b0cce1cfc404869d09f62fd435b421586662adc40a86d10416294418287f701d203dc1e189b3005607fc0f587f90e1a204404c82130e7a2b2c027880d0f4e1d4c0aa85af0c421d542ee8387146e200a109c0990786183c162816c84171c3c38e881503f32adc3ff418d812206320fac49f091107ce39680d483e31e9c01541df8ea600aa0e8c671053a19a20e3c629005507162ee82191961070e2d986410876110421b81270386077c37f86f9045a1a1434386c70cda161c20a817f1819070e2d986410876110421b84fb09fe142c29f8b3f180e1f2a0c7c4e3031d07064ba802a836b085401541a98a9e0e120cdcb811011065626788ba83230864015418f831e139c274418f97aa13ac4e1418d8f9a1cfa0c5c2af0a8e08ec3e688c882ff13f40bf418989f6300409386ff0d0e15fc23e41879a1e07741e641858a8208ac62f416395aa00aa0b0cd910055056e1b5823b0b61054e174802a824b238450a88b0814320ac05088310c0e1b1409240a19056028440d414d85c200aa0a4c86d0e6102862dd82470e221c7441980a10b760d1c407809d030d04ee1b48247005600bc1708b4882670ae43888055102a04cc0758832826704cc23d87111202016402a88150e3a091c2d7813b11ee14e400680f3060e08145b8809510461074345815b0d9a1dc41a8828f008104ee015806b05c208640a441338e22015440a8133106600ac17080f3060e07fc09d806b029318cc3d38cb902c209ca09dc71100aa2054472870101e60c1c02c88f70a720034102845b0d16056c1938d150e6d04ce02a871101d62052095c1450781049e27b8c2481ab068c0da83cc8187130c23840c188e2117c22e86ea817b01ac27587a6816f07040e840af90e600aa054c6330055028e63c804e812b186c0798d1281071afc4d586050c1a0c0c53e80c70ab212941a840379702020a01ac6c10d860d42018c46d0d1500be33580a90cd100ae428803700560d1c01a8869006202ba015c02b10ae00dc06a87fb00aa20d42e5803103b200bc0ff812706fa1a6434682bf17cd00d60188717006d00c601880d50ff500c604a8869006e02f401588570146219421d809510d21ad4017803706b62c1402a81ff1316066405b821f192a00d4018816f1031028e04a88690e2a00da04ac02f012a07fc06189f90ff502560158857005e07fc04a869905fa0bec3de879d024e218410d80c0812b00dc05186cb0de600ac017831d063e0d1c1ac81f1131e217406080550476127c0218094818300dc407802f03fe00dc05b821f02be00d46848818814700ac42b85470d761122015c0c1014600ac42e812b10d213ec5e6812701fe1a64346831c8257028c01b80c10e22049c43386bd1881044e035842c805700bc05186bb15e22c143de80350056044c4fd87fa8227126451140d593f600ba051c0c1006e0d6c434834701462d6442e40a3806e0de41ad88690d960d641ab834701fa028c06a803681472bf4051886481fb1a0454540c1806e03f401b80c10e2e21a2060c02f01821aec5828af10f7a00c401a80370e3a219c09380b70d322c6418e8819025605ba060c0c1141600ba060c113006e03041ab81c702661c7c4324133806e0d6c43486cb068e2bf406ac091106a02dc52440c1806e030438e8866818321743fd8037156620640e980b7018205a434c868d01a9044e01781ff006e015424d80b503b220d442e86a90e3a1c7c38b886710ca21a42e3811306fa0afc0c2805705ea0aac18c8109140600bc06f8035194e1ef440c8b050d1a030202bc45b0936023403180570e8204fa089c6bf068e203c37e86fb013a1404281838e805f044c01b802f06b621a4407809d068e04cc051c71b014504ce43486cb0d4a00dc1b4886515fa1bf437d8b8b171e13dc31c8ad302da0f8426687e30ec612145358307104633f443082af1069044e01b802f01fb0d6c4348347015f1c74051402f805e0bf407e868d063a02bc084886715821fea07ec0370182206407a8aad10ce02bc35d885d07ca1c72057c0370e2221a417e8af1063a217407f829f0e3900be08981270d321a3418d8037063a04ac1be82ab016e089c01788350266037c0b78169015e063404d402f86fa01540fc889d01fa00bc5ba4133857e04cc2e585c70b8216dc42b886510c219dc2f44133848e093c4ae806b1472219a095c03701fe066408981cb15b21fea093c0c1022727dc40c40c1806e0304433871110d202dc08987fb01e6049c18c80ff023e066400d837d0e3a) (ReplayFast.packedGroup 6 0x2fe40708b8906a2102c03089630b8e0b244aa8cfd0506093c151840280a3012c418882f00a2207419d814502ea21dc41940258aba08ec493802480a3014440d401d803a0664068405181aa205c41782ef00a2157402a823b0fee099c0ff804b044a20c208ac04b158220c206ac82f00a203540db803f022a07fc0e38572822b012c587883081ab091c025883110762c3a050c6cd110501de34286cf0cc6158a025c0d5103a068406a881d0e3a014440d85470096205c02a80a1031a056a025c0510e22206c2a388330d4a171c5c58b8f022a20ac03581b703e202a42608077065a10b417e87d1043a15e42f483871042283c0254077898201440db86a508b212cc1fa8471104e0e1c23380770af208743e841158d4a171c5c78b8b0d96082409384450229049e2618148822b01443b583cd001e08c45c6830681ab03540a288330e1a20bc387807d00c3205c06a8145106601445c087f71036167c11d80250bea022c030828b04ea1f4206ac3691a09014602881271a09024e06f8bc080a3049c40e81451066206c126883117021fdc6ad82c7119a07cc1dc8051102e0354396809301321c3441740d580ce0784182830301be07fc102811510561f4405485448127049c40e8b810fee206c6ad82c7119a07cc1dc8051102e004423d809308b6019c353874f02fe06640d180d5020a0a545e685210a460c1450780df070e04d4086809b089a20bc2d782c5187505fe1ba8371053605fc1e64051970216dc62b82d30e6229b4396879f0e7601440d782c101aa0f341b8818307ed0b061608c6c835f0b244aa81af045a03520f9c127103a0b1c4668d5b103609344188821057220bc04c843b05aa0b4c4aa8c4d03e50b56410843b0b6a049c40e8b810fee1a9c40b80110dda0ca461b84f50c760e2433e804e85a7080418142c7824e20740a28833049a1c3c41842bd9926015e02b809a849b049c40e824d122d0a0e1648cfd052d0936093881d066e25c4093881d0dbe08be26484d90d4e2a4407480f702ce2e7a093c12710622d84362828315da076451c80f7161e1b1457b82190e8e080440b4127845e205c093806b029a064438880a903e21c6c11c824d10661c7441784190d962bf4278881b068e0ff402a837d13c21fdc0cc8a57063108be093806b0d4e16dc38881f110660ae438e84c1105e08bc0c2848519fa1cc407b8306824f049c0d0c71b105d049e41585390b521a9c388871d1066190409380a10d96205c58681c3030a0684398873313350aee0f386570e5101de0da8076856f060428442b18e020cec15c8902806b178c6838034855f004443a42ad8b72307a155cb81100509560fb816b04a90aa6000884a854b225c40a8055109d0a862a8825d0bf9039e22f80e708e50a760548578838b2dcc2b289f10ac6182433a853d018100ae0e2802a825b04b4015412f825e00aa037c06f00550a4e65c802a817b02f40154291919600aa147c62b00550016002802a833b0674015428d88fe00aa145cb130055014e029802a85132b84015428795ca00aa142c62100550a06390802a84ff17e4015427d9a2200aa13dc4df005509e64bd802a84ef2bfc0154275961600aa139c90d005509c6139802a84df2304015426d924200aa135c8a3005509a642d802a81a30344015426584f200aa131c2850055098613b802a84bf0b5c015425d84f600aa12dc287005501e603c802a84b3248c0154257852200aa12ac28d005501ee03d802a849b0a2c0154239852600aa108c2110055087610e802a84470b9401541fb85ce00aa065ca97098901ce2ba802a800321f4000882f0442015440880ed060a000419c882e80a715443c8400181962044111823911fe1c7443e80cb102227e40298369019620440008901047223fc4a6802b03fe0c04126837d04e60d1c407835906ae1ba45e78b5900e617dc470828905f61aec23281fa849b0664444811f01fe2592029c0cb0e022042000c0cb102200045c088930de62e6410c88fe8003093447f8001112622240e981cf04a900760798307099e290c00e805284ab032c408800111260b6c015833b161e291c57b8c6118a6134c2ff874d1686327415888f2849b032c4088b810de62e6a124c073005508e60658ac11021088e5c088928443000444940cb8002224c02a887c8043032c0c18020843312a40154217842e00aa0c3c6bb0031031643580111071008e22e84f70d920f8c35286f90c8a12b43f4818716e2030c64b81dd02da1e0401180c517561cc20a4c45d09ee1b2435286f90c8a12b43f48b71018607740b68023018a05220c5c4210f7d04f636389d0819f04f4067813e82ab238c38e888a82770b6401540778c6a00aa036c61d0fc500be00c86bb04362022013c5470033082c02c82150ffe08844088155004e00bc124806d102a1b2c5c58b8f0316203400c8347101e1de404e84450799006602c818b101a279c39f821905fa200c3f6838d0d46006403b89f080db0854453402f842a1ffc0aa81330442204410585af004e08543ff815500b22e2c5c7864104362d5c404834715e2279c3f6813b02be1fda013c2150ffe0554123820b0442204402c81ff044616bc11c8b8b171e190410d8b5710120d1c57889e70fda00ac01782e10bfe04ec1be8d5105261fdc0cc802709a203d419c806c847304cc111c20b0446)))) (q (q (q (ReplayFast.packedGroup 6 0xb663a5855e85af0b5c30182b911250b5e18280f505b2018444a82c105ae0c0a16cc30501d203dc2e3860305a61cdc3c6830303fe082444780bd015206dc2f484c10af222141c3843b141e317216bc209017a223a163c5ff032215ca10bc2bd058d038e07980e3060d04fe02e80fb027d084610882170fb50b5604d828f00c90b1e11e8b3482cb03ec07c87da82a30544278404b82ca012a160c4eb009506f60de804a837f06fc02542498492012a03cc079009503ee07d804a839f073c02541c98392012a0e5c1cb009503e607c804a857b13b4025415d82ba012a0a3c1470095052e0a5804a85631bcc39242ad8de61472155c6f30e4500ce3858032854b144401942a38e2e00ca14ec5a300650a4632a8032851b0d84019428986c600ca141c517006509fe2e6803284fb0d6c01942798e0a00ca13ac703006509ce38a803284e31c44019426d8b3e00ca130c6d700650976359803284a31ad401940578a86015a127c6890839070e35581c282571abc095424d8d560e2a10fc6a70cb5085635782ac8427171451b41858d560612061c45d018505261fe814883e306d410f408f8bb6023a05ac49b0169073636981cc83d7000469e41e780022b5a0e6c61f069d070600887df08f60eca05bc0b7009502665c0821480fb1c3c019406f8572088202dc385039900965258024809f01640d583eb079a109c396845d095621b2012c05914a2012c5c08333136605146ad88cd00660094330809900de109402d82130f0e1cf403e87311596013c0f181e710f209fc41b81c103be0efc5ad858b0a920a1c0f58387146e0eaa02dc333119a356c02d87310425016e5c086b50032109419980590132294c06f89b303fe2334528804b03c208140f1820103ce084c3c3873d009e016c42380a9038207c41df8b7b09820a143aa85a5070e28dc507883d0756162c2f4405b959a0044148869d03d61f3c02d8289049907ae0f881e9051901be012866106d214d2012c333028a00cc52980df119a356c1e189b314a2012c5c0836904421c3440981eb109a088c01288f50e52176c0f0887f159a2f0c4004025909a07fc5c0820510fe204c02c8011135e0094037845b157a1202126c12f11bd00ee10b803a848321dc019417f8a1a00ca034c8b50876203402c824706d21c4407580331a762e2c5c7804b060e07fc03485ff02fd01a60a6827104fa09b44448069025d05fe099817e8047130c01141d78936075a0b7c16f0095075e03181d7027d05a60b4804a82fb2a8c19d8a39161e291c57b8bf909b205f211ec4e5009501ee03d804a831f063c025422984820eda044c541011105861ce8160844b08a444a41fd871a0e4c1ca849083e713842738b3483a70aac442419b8336222a0e6c37f03fe082414e87ce831f05440c741b1954223fa0d7caa1112906a63018838832721ac0ab887c830307340254133836231e452140bd80d607c2028c39d0d05011624c859b00a100ce0198a77035e213c4408045017a04cc0adc54704761534048831b029a1f1205ec5e70065011605e88f7117a06bc440804506d20a9415880950551011605e88f7117a16fc01981af109e220444b82b9055228641c68b810f3a012c51b881503fe0114008812f08f627b4457849d189d02f60ad8133112e294405e804a826706bc42781331101056e0d7884f1102151c02fc7df076611ec008815a806700cc1128814806722040d7884f0326074c02f803305720aa202fc547036e08ec2a986b903e617d432c8b1a806722040d7884f0326074c01988bd0bba07cc3478278806722040d7884f00be064c22d85af03a601641d48829150618ec0c0803301ea06820c9c8f703a606bc427888100b2089440a805500be225c52989b30666037c0ff80f50096270415c81cd02de0aa42e880790b7622f424a812b0a8e08ec39f85f503260d943e481a903f908be24d8067057908960e9871d18b5074e48181d3158220520e9c1d3110206bc42780551519074e06f81af109e240c0e985d1039a2a8c02541d3835e213c481888100aa225c0e988f70d8a017c23d833b07661f7c11786e483e7017c23d849b00ce136c1ee41d386760d320d7c1af13ee07cc47b804b0666074c1b480bd00c2240a05ec5e70179087e11e826115e507ce51381ae83a7240415c82eb120506be4fb804b1102225c0d7890303a6225c0e582b91202171c4a281f311ee08242e18307117a037c0ce880f06b2018c12484b5026907ce0e5835f057224042e381f10982189c0f981ff043a06d40578495097a04240ce813502720d5c1ac80450d020944195849c83e702a40e5826d0eaa203c1c38bdb0339074e4fb804b112e06bc481881501e6074c52484c10c4e27e423c81ff04120e1c3aa88f683a727dc44b81af1206012c444829501e6066408f8a4303a60d7c4fc820902f623dc10f8bf0835f012c560881503960cec03080051201068e07a8b70834302f4025418983a6012a0c1cad3031105fe308867081071a9419d8082818f0cec01acb0f0d8a1b8c0638034829309741394127868e32f208ac6a5171500ae0a6802a81ab07ec1be40518a9a019c05c83671091012e02581150fed012e025883100a2207406a8817024e076410c41278096299441840d580960c2c41840619ab62fe40708b8913920d42028c11b009620c402883411ab6) (ReplayFast.packedGroup 6 0x2cc65b4035810601a200fc00d006e007c42688390e360aa200fc2a9001a01a401b894d003e0ee42df838d13ea030c32680cd093e0b7c15c8813006a03cc08c895304962d0441181cf08b2238c021874d0d76191c24484f30b1d033603489f50552045c02a82de803f003401b82a90256050c06680f3003e0ae416e8306839f1b2c0064143822e0aa2095c11700aa342a08bc2b9112900d603485bf0069033638d8812818f193400686cb00d20d0c41189f1041a1baa032c2fb0f81007e07681a7003d013e07f829f033d0036027800d018e01a2020c54d196100364fb800d00d20104032881301e6306c426887f04fa073c135406580d2003402082730256072c032884d0412033413e8103833a037c18340cd808221fa032c05510fd0106138800c807706fc17a400d858a003201ac38d01862fec26682d8801b00d45cd8069009e050c01d824701e6208c5b880590b76003429c81e10e0227e404a8205049e2abc050868b0a26105437583270ee21e14066804102060eaa006c86b01e6208c5b880590b7627e4006861b012a07fc1028133110a0194445845b14360ef4050851f09fa074421340658a9a08ec12882b3076a18e413f869d0cd60afc0328279022e0c7201dc04f00d2050c12387ff10d60314128845b07ca028c4428067007608420f0c395041a25a2094cbf109fa269a01dc12900d2091c19085bb0a721a2c36780a1007601da094c165025225aa03bc67f1ab60c0c1028acb0dd61ccc2668212807701a433f8247064214e434580a1064a0c9c115807703c208140f7896d044e0e1c2fa87db00f200ea115c0e9019a0c1c07f81ff026a04bc0dec1c9037a026a03bc6cf00ed084611d85f5042223c2051c9ed01ee028a03bc6eb00ee0c04411421387262fea051c5bb071a1e7432680c3042608145658a6d0e661cec0514035809e00940278069112a33ac01a414382860b1441c414380d2306c162814303db0a9c0344143859a013c034886b06be1ffc0a185ff04a2170411982090f3a221402c86f11736130410b8601060e121455381c50aae1a2c4928077064a1b3c3708445044e08ac3a781ed053a13141d8888b0f662fc461c41438b8208cc104879d110a01644d882030aca1584555839308de11b4342853b01d229c437587850ebe0eb427a888b022212641d8848b09e612bc0a1852903ba29aa168c11b04490b360d482c5804a013a145c249113d091601281a883d70c6c66a8318825701a42dd81ea809f0a8c027409d821a146c12282fb0639013e03e8317170201a4027820b0516013c18b8b81025601a2027c069013a0c5c027847b002221fc1208bff0001013e5c082410002013c095cbff0415013e19580110d522ffc02788bb00ce033c11782d103fe04ba027c3331ab61aa42dd845b04a20e340958a0f060608ec56583290b760ccc1c68303040a27b409588cd1ab62e042af85370d0a1adc0b98639135e19ac3348bcd059a0b1421a804e86572ffc43f428b8666128c26484d91ab6233464e8303040a1baa117c543045e0042067c1810936019c09f8c93019e0a2c40043298e661564253868a851b09441464317862e0c32146c23705190c8635480c4862f01a404e82410a660002187c53300d1041e08387f88417082c40942e3983601a204ec09d061e01f442640c1917601a41c684c1031e0b8c2f2860901810c3e034809d144e0c3214bc2c9052d0c3603e8894813b0274034830d0482215436e88070606081410686e70dc61364360874285b30e342df82d91a250c3604e8a2700d1027641c80690412202a034c879061a01a44478055101a03ac04e4069861a21e403488f5013a2e04406811d00210c364238069061623d2184c17f15bd027604e806914ca23d204ec06911ea0274362887906162e04406806911ea0ccc02c88470022116c3458a910dca03dc07484c909b20aec181409d911e0624447806911ea0864185884680d301a4447802500d2223c01b807c80d327dc38e8271013a1c6c479811500b22e3c08d88790dba03cc18382ff108e0534034809106fa073e0cc81cf037e047c07f8a4c81230d1c5ab809080d321e438d88f30e3a31fc03442ff81e6046c59e8207040205ec0b68a430e6206646168484813b21e438d88f30e3a09c44068055108e2c0c4068055108e045402c8b8f0396008c036819d01f603e43e782fb0d6209bc10d88dc80db0da41a3880f013a01b426342f7839605bc09a804b047a277203ac075170a047a17ac1cf01350a36146831a85e7092404d42a5892e0a9424141d5809a084a06ac27d05da075406a42ed8bf60bec17e880113ee03ec0e5880f05e60df41768269021a0baa179c1cb00aa213413988ff05d20672176c2ed101e0df40a982ac85e30fcc27742ed8236072c3ac81d907ca067a175c7590fba00a429780ab10020b9e03c80fb02dd02ae3ac80f905fa04d40b780ab0bf500a609c802905cd0b0e31f82c2835b22ec43f82eb035a2252175c05501d6204a028c467078e0e0a022c05100890ba62e288bb0b8e21342dd88f50b5e0ba44098b81112a063443f42e980ce108c43f42e781f2200216ec14d03fe0ab416e81bf06fa0d6443f42dd91760b7443f42d785ae20e2172cb81156d0b8e45d88f50b7e0e345fd400980120bfa170c87b0bf50b6e4498719112904a608681290515)) (q (ReplayFast.packedGroup 6 0x2e65508a4915821fe201fcaa11491003e0f7800f0afa204c079830703fe00fc156400f800607bc0ad8a65023a1a9400185470286204c42680f30d9602b45c788e3060e0bfc3298353152d000e007800302d201f2028c0b900a105a600780030e32062c0d0871d00a708840ab80528007000c551887e80e717fc039403f807e054c041c0350105043e24b810f0bdd05160d281de8007000c43f830b106d000e0e6887f02d2050c67586c500061b8a040c76d02890146136814302fe0ec40288080839b003c0c4821910fd05462598150831b01ac3788143027a10440734147828e065a011c18d09dd003e0078022837f25240c1c1ff070e0122094c88b015202f40f4813c801f003c085c27101b3299443f40458096065c179400f801e008e012886a801f07ac05486a503d61c6c035800f10fa008c022887509f61e8c37884c10c2604a40ee8182808b1c6c43e806b02860114437802d03fe057c0e586f1098208f415e8c97060e2d6c07384f301be166c05784670216044c24980d90b22012c09ac263039900b603586f1028601242c18411074622640df802d06f604d4134400f83d6062c38d806b0dba1ff443e80f30046003c4828874801f20dc0798b3d0b8e11ec0f3886f08762c9c0ea8be916420e240e882c3001d07be01288ea826b043c09a4045808a079a0f6c387008107ae2be887e8107020c2c182388013001c00441e78b36050c08e83b1048604ca029c33905ad005611f81b500a600520f0c2fd022500c6018800083bf33ac16b41d788560aa421583e880070b1c001405180a2000a022c045000506860d0800282c3058400141cd839a000a0e0c1c1000505260a48002839f07c400141c7843a000a0e2c287000506460c88002805700ac00140af815e000a054c0a90005062e0ef800280e701cc001400f801e062a0dac1b5000502f605e8002811f023c00141bf8526000a089c113000501ae0358002836f003c1b741ab801e1ca20d1c4230005064e1e38002831b105c001416f8be2000a0b4c5530005058e3ef8002828706dc001413d8c46000a099c5e90005047629280028233173c001403f807e000a08bc00f0e5503ee142800281d30a0400140e78c4a000a063c27b0005030e3aa8002814710a400140a184ee000a048c00f090d020e0b1800280f72c5400140798aee000a03bc5d9000501a6007820e80bf003c1cb405d8ae2000a024c579000501062bd8002806f15240014035838e000a018c5db0005009e2ee8002803f000c2a3818d00bd003e2aa8002801b0df40df81ea800700d4006803700062254013806e8007000c01a8027003e07b40018035004e007c00782e30e36003436586a500d2000c01a8027003e170401b81e7046601ec1838675154e02fc23880a103f9003e0018035004e007c00782e31025003e013803511fe054c00780690006007c0e5837d101e092444f85c31175003e0018035004e007c0f68027001e0032013c069004e000c00686a50b7603cc4118023023a04cc4fc8c9b0ab61b2c5c58b8f161a06aa017c76b079a012416580c8804f00343528069000616ec01384d1012e039c0d180f5104628ec3f48b8b0355009e020800d00d2000c01b8083004e20e40fc80c50146221410d85470421009e0208003006a00340188813005e009a018c041001a020c3528069000616ec33081cb00aa0ab4018802317162e3c036837d057e07ec134825f0972146c2ff8227196e151c2fd823f11b21a643e086f100f203ec26082f713ca017441e4041801a19840c9800d0d4a01a400185bb01061b2c5c58b8f004601dc0ff82050ffa20dc0e5826b068e2d5c09e86fd008234c40634077860e00c600180690b76003401186cb0d4a03a407b803116e62a9c0fe81c480630c04074800d0d4a01a400185bb00462b2c03b87330a761b1c0188bea810700343528069000616ec104823316e6008c03d81c507261b2c1838b8d0dd501ee0748306806b2994001400f806e0b7a001c00300d200d436e8091172d000e06181170302024401a800d006e0b6c44a82c100d2082400685c1022a003c101808316e60c1c06f80e902d20504001400f80d217fc104830701be01ea001c0690412003436585c104661cc439680030ed60cc41188355001e05b203dc16f0de201ec5e941178122003401a82e303f1024603480350e721c7404880c18e3e23fa048c71d001a030c01a806904120b8c10585c103121a94365867f060e037c5c68aa70d1614e443f82ed0492075c060816e80eb1a941b98074806b003401a80c30122003401b8895058201a416d88390d4a21ac08c820b0302004408b845b01be03a407b869b0d962e2c0b4816f0a7214ec29e8003028201e41248547066232ec1a387f082330244006803702320b6a08ec61b00d10466006803701e601a42dd80c306e61a945c587970cfe27e430d8075040a326c3248bec812302440618189023200141544119861e024204ac18904310246048871f0551024608e800d00d2030c0c4811900aa1c74135820b0122025445d40c39546030c097c0eb0415030e0f68aa301860464095c055023b1c7442641198e3a21fa020c14d0081030e06181ed01ea045e0068069006e20e4352886b018a27b44428067045e282409740cd823a0312061c00d016703ac0fc408380d2170400686411362) (ReplayFast.packedGroup 6 0x27dc00180070e36072c007801e802f00540038271002e046c0038369005602f44fb80030c8216bc26088370033070c626852d0a4e19bc0bc8234802b001c38e800704e227dc00c8003000e0054011821b0073001440440238006007e470845b049a1a6a00cc47b0046001c35d801901d6007a01ac6bb00d626fa016c71b0001008e00b80030c821aac1dc85af004603d401684d1147611cc04b87e90d12142c41b402d81ea001c0138949015206440f640238ffa007e003800581e602a405e84c1047a0af44fc847903fe0e1c024807b0009005e43e80158e36001a005c4c10179001e4fb801500160a8c0018007005621342db800b0e3e23fc0c4836910fe02d40aa845b0d962d5c5bb869b068e14fc049819c802b001c005830b00061c7c154849b03120da401580d104be07ec13482a306761b144d588370bfe203c28d810d03ee05ac09c825716ee057437b4007802a002c38f88ff0546000c40986a7000e21342db80f303120da43208373030a1bec19a8047171613044fc8075090a286c1038580800f001c43f40158016062408a400f8d760444545849900c61fac1cf400b81b2000c005802b0396003c156825104fa004e1be825f013a09a2007c1cb02a60df4145880e8017000c06c800707722994409884d0b6e27e41038201001623fc0078013155e093c60784070802193a009c201040e03cc26084cd0036017c0cc803b0efe290c08f829514da04040bd400f800603cc23c856d099a093a005c0030402081c0ff85b70d4e0ee401a807704e601045c7838705fe15b41168c0e800f009c0a6819104ce33a411b880f007609aa002c6950d3a00dc1ff4003800e000c0058023000a02a4007801300fa0ae4029401381ea050c0df815e801f001405480070006002c03585470286068401286f105720ac45cd84c1042e08f414e85fd054209940b281bd001e221421d852709e600cc144809b0492012c0a780db03c1003e0a1811d0ca604a2003c005000e050c05480bd098203d423c83870ace0122003c0030016008c002871b001e075c0e582710d4a1c741b4811b017a001c26082bd002607fc0da81c70f82005c5c58b8f017e01b408140138152050c0168049093a0e8c44c8a7a801f04740a180a9027a04cc0b082e1036a00e4124806301f20bda005c0050006151c04c8019001603ac0018547000a006400781d30572088403580a903160684378810703aa130410b83890bca038a007c005015227ec099400b8006151c0028019001603b4007800500061c6c2a38019015209c438e80bd031a069c24f84c1023e03fc294893909e60494416848b0d3e165418f400f80160014001816f023a151c0a180a90e3a02f409e816102a221ec089400b800a000c007801f0a8e006405e84c1047a0af4003800b05f60052003c0bd057a08f4054818d0a8e001c17e80130746044c06180d701b6034c18f842f0096164c09a400b807e071c00580c3070e2aa201fc7c100b627e2014c3870185003e0028003023a151c0a180a9017a04f40b084c1070e21ec6338112800b000c0078005004600a407a8ca114a60b5a014c0290006003c011800502360914120822103be0ccc01f82e9109a0b2414b8375040e08045e28d5b02ee33f439687610ed606e403f809f019100fe1998b8917f2038419980610666356c210841b06061d9c3ad88cd00d20794362817306d900a6001800f004600140a240238382019c0d1400593ee0014151800f007e0014001827d039601542a3837d03f609a42fd851b059e1a6424e82830066165c5064005807e003c0e580030a8e050c352800500460bb417581fb02220df436583b3068e0c4c06540238616008a002c03f001e072c001811b000a0bb4046808b009e1f74014849d049207ec15680c7006a200417e80f908ce03740a580ab05e2096201fc00f0006015c06a81cb023a2a84173803e80472a840e582e70045015e08e800f0396000c352805d05da023404580fd11c6015c2a381430d9602b202ec11d001e072c0018005093604fc01fc369028603440fd82e100ba096c03c402380aa0da42a380d104be07ec2fd88d900c9001600781cb000a0ab2007c023044a2a8c0118225001e000c01f81d3016e09041108073020e046452f806082332e040798457035e2baa039c22503a6090411085c5048e058c1d38ac114be03845c48bf9119a0d4439e83050b3a11bc1c380730dcd02de011802500a31ffc6758700807f008c112800f00060474097803f048202dc1108051020e046419980608233041c0d78a4880a3047409780590a8e050c11d816300a20e9c0cd8a8301fe064408c832305120b5208cc193036500fe0118225000600940d487ff047604645914023807e204c075803f0006003c15188130046007c42680f31176115c0cc804d02422fa440980f3060e081c10080470c923502011c11d025e00ec409815b01e609f418381ff003613040118a1b096612c4471865f02320c44137412f8a8e050c13f8228807f003c53282a2805f062401f400f805e003c58c812e805f0b94017889502d32b040fc402f801e000c0c4802f022a082c45d80f3003e213402689f9040e08045f481210c9231dc5574115843202e2017c00f0312000c0ad80b9041603cc42686a50036130438f89f911fe081c1008797090a0ba408a872d005d))) (q (q (ReplayFast.packedGroup 6 0xc0c0f183a9060a087c01680df0c86126c03380211aca04da002c00d055e0034008824710fe003400180010666001c2d786a7060a03dc181815704ba00940bf84971ab603845fc8b89057600541d38489182624c2000c001000a004c004888b0342002c5474009802600140048007001a000400181a101ea125c330886b02221aec05e84c103e600dc01a80af018603ec1c3803d07922d4c23b4013800200240d440058012001c00c89f7000a0004006847b002601ac05480bd0982085c50d8a0f006e037c1c380c3038e02bc4358cbb04a204243508469002e07244204017806e012c13185fd04ea09e41488044800b00040018661015202f410b82bd006e00140068001017a085c01b86610152222c24c816110d600d452a83fb039e02840a4824905f1004e000866105610026009800903420644054800101ea01ac37884c103e600a423c400980020034123800907ca0312004c001001a001c3308013002e0644054806b0de2130410b82bd006e030c07d8387004e11c450783a308b2222c00880090035005e00082b0802700040038895002e004c00e80030002003c00685af0d4e2a8c6ad8b8901c22fe40c0801506a2105406883a70ea21eb41478171054a141c44581051799007600080070cc20aaa00bc0011401001e000806f0002001c012802f0441001e000801d112a005c00c8013000e00040068109044209040018001001a088435386bf135629f45518bf9030206dc06888d10df204ec1a384f3028d005e0008895002e00041108001001a091c11180d1019a060200bc001002d0076000822105720004110801d003e0064011802f81020902016c0030d4e22c422d8b4a8057003424b8308804700340008221003a007c00c81af05b6008c3ed8ceb1976073c2a182410006003400082210d4e29f435f89ab0992136406881b7012204ec46886f90bd604341a384f3032e05041974023801a2a8c0c082e6803f0034018822301d2023c096837e803b000411082b90002000c353887f0ed21c4c3628a47173e28e200cc0010489005e44a8ceb02e9004e0008cea801f046c006c003001e02640128b810416261c353800d1ab62fe407088cd02ce2a440098a46802b000c1818089119a1d0a009c46b16950036000800f004a08840068240801f0004007800d061a2a8c00087ff001e03cc0d08b46801f000400180130b5e1a9c3ff800d001e069c0768b6509aa134450a8b71023e02c415b8d5e801f00043ff800f0352000407980a9017a130410b89f908f200dc0c1400f80021ffc00080f3002a02f4260800f042d0056000889519d6021a009c001001a2e6c028400d800202cc006400f88f20e1c0e2400d80020034009800f0449004e00082b10341003e0008168801b000433081f905ca03cc0068a3905b5003600680010cc21b740098603001d004e00086dd0351003615c800c801f088c00e400d80020b42003c00110d5001601e80e6800300141518005001a000400180130c821a9c003804306d21c7445d887f0d960ad437c815509e60212000c30b000100360008005001a00540018007041616dc353871d1176003c0758016801f000c0268641075230dc0078c3d0c761f2c48c40178d96000c1b4820b000e1c7445d804d0b6e190435386fb16ee048c0798a43172a1ec43da87350eca19bc21f81ba802b0014009c71d01810036000800d01760004002802e801b1b7400080050e3e2c640c481b1149100060028013001a076438e80010032000c0038015107a0ad441b40018e3a00044268003000e000441e83a90bc21a9c35f833b148e118408b4013800a004c0068017055e210a00bc71d002e0066095887e802f07640038369002a03440fd810f04d10056001812704d500364fb80050e3a004c0c4800d01722132006c00303121c7404a881301e60dcc00640138552001438f400d95fa0d1c1354005800a09c400f8005001a00544fb825104fa000c0e58012802b005400680170032000c21d80f313f228e44268c4d17d20bfa00bc0071176200c41e833b147203945c48c6118a60b4c07786ea801b0054003800d067a06b2006c015003e001400b800300aa094413e8007008605341be8199007630c4146823709e61a7c0fa800c803f0014085401b84ba1a8200cc8130bda2b9a00ac015000a09c200ac00504e623fc15486c502f9001600c801b000a000c08d86410b5e001c1b480bd0982007c00a8055107a070c5ab866f0a5a0d1c15f8c58803f000c2d786410876325c337852d09fe029400f86110c3a10f40b6401f80060a6414d8314800b000c00c801b003e008c2d089f7000a061c01c4023800e200c0758004803f006405e84c10036005450a87fd034e001200dc0030032001c05480bd0e3600b401e89f7057a08f45e5803701cd006600d80030032001c06c857d117623fc05181db11c627dc001815300aa072c1be880f06ae0d64124825904aa031c0508a1307f5006600c801b8cc20ab200cc001002e2994409884d01e62fa422b89db0332006c26089f9090a03c450d82010b01005e00388bb032a291a00ac00710dd00060038000801f000c41486890429000600082ef032200040188082800f001c38e800704e2007c00a801713ee001c0e5800f000619042d7805502360da405e84c10032000c10d8842803f005400b800704e2) (ReplayFast.packedGroup 3 0x63c67e817f04ba09843b08033003218e458b400d948e2132005c001004a0034003833302ae005403088e3003a05fc0ac887f14a6006c01580df00220f2c005401580020094003800900b200141998157109a210c0708b89002a0e9c0158836800b000419989150009003e0078296801b0604006401d892e003200dc00f033d000e0b380028033003c0dc4017801e0412009c5850005004609b800c8017010c00140098b5e000a002c00d000600041998005119a091c6ad8025001226cc43f81ab019e078c09880708013000c007800d00020ccc00385af0d4e233423d80250302356c0ab80e117f22e243a18167002a)) (q (ReplayFast.packedGroup 2 0x2454005800300020ccc003800900b223346ad802505922f14007895505a605dc67e872d0ec21d3c00c80a7013e19bc129801700262a0a001c0010666001c02c800b119a116c0028d5b109a03845fc80031695002e0038001001200141998d5b02ae009400584c1001a0b245e2800f12aa0d1c0bb806111c6) (ReplayFast.packedGroup 0 0x60004012800702ae01f2001c0010666))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h3 h22 h26 h27 h28 h29 h33 h42 h44 h58 h60 h64 h92 h93 h94 h106 h122 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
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
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3947,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u26 Z866 26),(R u37 Z1906 37),Z2754⟩,⟨⟨(R u7 Z306 7),(R Z4049 u27 27),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1074 u69 69) u93 93),(R (R Z2194 u44 44) u171 171),(R u57 Z2920 57)⟩,⟨⟨Z494,Z4164,Z494,Z494⟩,(R u26 Z1305 26),Z2394,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1698 65) 101),Z2607,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3968,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z912 u90 90),(R u37 (R u7 Z1962 7) 37),Z2786⟩,⟨⟨(R u7 Z340 7),Z4090,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1145 7),Z2276,(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1392 u92 92),Z2439,(R u128 (R Z3311 u124 124) 128)⟩,⟨Z765,(R Z1759 u106 106),Z2645,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3989,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z961,Z2031,Z2811⟩,⟨⟨Z387,Z4117,Z387,Z387⟩,Z1187,Z2329,(R u57 Z3110 57)⟩,⟨Z599,(R u26 Z1513 26),(R u57 Z2503 57),Z3382⟩,⟨Z788,(R (R Z1839 u44 44) u164 164),(R u60 Z2662 60),Z3811⟩⟩,⟨⟨⟨Z184,(R Z4011 u22 22),Z184,Z184⟩,Z1008,(R u57 Z2076 57),Z2859⟩,⟨⟨(R u26 Z443 26),Z4143,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1219,Z2358,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z693,Z1597,(R (R Z2563 u58 58) u178 178),Z3471⟩,⟨Z811,(R u37 Z1873 37),(R Z2694 u124 124),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3952,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z879 26),(R u37 Z1913 37),Z2765⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4069,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1123 u94 94),Z2217,(R u57 Z2926 57)⟩,⟨Z522,(R (R (R u26 (R Z1313 u25 25) 26) u58 58) u154 154),Z2408,Z3253⟩,⟨(R u71 Z739 71),(R u42 Z1723 42),(R Z2616 u179 179),Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3973,(R u65 Z63 65),(R u65 Z63 65)⟩,Z918,(R u101 (R u71 Z1988 71) 101),Z2792⟩,⟨⟨(R u7 Z344 7),Z4100,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1158 71),(R u37 Z2285 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z574,(R (R u29 (R Z1468 u25 25) 29) u157 157),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3317⟩,⟨Z772,Z1773,(R u60 Z2649 60),Z3746⟩⟩,⟨⟨⟨Z158,Z3994,Z158,Z158⟩,Z971,Z2052,Z2821⟩,⟨⟨(R u1 Z398 1),Z4121,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1200,(R u42 Z2335 42),(R u57 Z3117 57)⟩,⟨Z629,(R u29 Z1555 29),(R u121 Z2519 121),Z3388⟩,⟨Z795,Z1847,Z2666,Z3823⟩⟩,⟨⟨⟨Z189,(R Z4016 u22 22),Z189,Z189⟩,Z1019,(R Z2112 u106 106),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z4148,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,Z1223,Z2370,(R u128 Z3186 128)⟩,⟨(R Z701 u94 94),Z1606,Z2570,Z3489⟩,⟨(R u1 Z823 1),(R u37 Z1880 37),(R u37 Z2706 37),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3956,(R u65 Z31 65),(R u65 Z31 65)⟩,Z891,(R u101 Z1936 101),(R Z2776 u22 22)⟩,⟨⟨(R u71 Z327 71),Z4074,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1127 u94 94),Z2221,(R u121 Z2937 121)⟩,⟨Z529,Z1381,Z2418,(R u128 Z3294 128)⟩,⟨(R u71 Z746 71),Z1728,Z2626,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3978,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z943 u3 3) u27 27),Z2011,Z2796⟩,⟨⟨(R u71 Z364 71),Z4106,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1167 71),(R u101 Z2304 101),(R u121 Z3036 121)⟩,⟨Z581,(R (R u29 (R Z1473 u25 25) 29) u157 157),(R u128 Z2478 128),Z3322⟩,⟨Z776,Z1799,Z2653,Z3754⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z4000 u22 22) u27 27),(R Z163 u3 3),(R Z163 u3 3)⟩,(R (R Z994 u28 28) u148 148),Z2058,Z2837⟩,⟨⟨(R u65 Z418 65),Z4125,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1205 u22 22),(R u42 Z2342 42),(R u121 Z3132 121)⟩,⟨Z652,Z1563,(R u121 Z2532 121),Z3425⟩,⟨Z799,Z1858,Z2677,Z3866⟩⟩,⟨⟨⟨Z285,(R Z4039 u27 27),Z285,Z285⟩,Z1023,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u42 Z455 42),Z4153,(R u42 Z455 42),(R u42 Z455 42)⟩,Z1227,(R Z2377 u106 106),(R (R Z3209 u94 94) u122 122)⟩,⟨Z705,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2588 u122 122),Z3506⟩,⟨(R u65 Z840 65),(R u101 Z1890 101),(R u37 Z2719 37),Z3932⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3961 u22 22),Z35,Z35⟩,Z903,(R u101 Z1940 101),Z2780⟩,⟨⟨(R u71 Z332 71),Z4080,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1135 7),Z2258,(R u121 Z2941 121)⟩,⟨Z541,(R Z1388 u92 92),Z2432,(R u128 Z3304 128)⟩,⟨Z758,Z1750,Z2641,Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3984,(R u65 Z71 65),(R u65 Z71 65)⟩,Z950,Z2026,Z2806⟩,⟨⟨(R u71 Z368 71),Z4110,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1174 71),(R u101 Z2316 101),(R u121 Z3040 121)⟩,⟨(R Z595 u92 92),(R u29 (R u26 Z1506 26) 29),(R u57 Z2490 57),Z3328⟩,⟨Z780,Z1818,Z2657,Z3767⟩⟩,⟨⟨⟨Z180,(R Z4006 u22 22),Z180,Z180⟩,Z999,Z2064,Z2853⟩,⟨⟨(R u65 Z430 65),Z4131,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1212,(R u42 Z2346 42),(R u121 Z3143 121)⟩,⟨Z668,Z1585,Z2548,Z3445⟩,⟨Z803,Z1867,Z2685,Z3900⟩⟩,⟨⟨⟨Z290,(R Z4044 u27 27),Z290,Z290⟩,Z1053,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z2901⟩,⟨⟨Z467,Z4158,Z467,Z467⟩,Z1233,Z2386,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z714 7),(R u128 Z1642 128),(R Z2592 u122 122),Z3548⟩,⟨(R u65 Z853 65),(R u101 Z1898 101),(R u101 Z2742 101),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3948,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z868,(R u37 Z1907 37),Z2755⟩,⟨⟨(R u7 Z314 7),Z4066,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1075 u69 69) u93 93),(R (R Z2195 u44 44) u171 171),(R u57 Z2921 57)⟩,⟨⟨Z497,Z4167,Z497,Z497⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58) u154 154),Z2401,(R u128 Z3245 128)⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1703 65) 101),Z2610,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3969,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z915 u90 90),(R u37 (R u7 Z1971 7) 37),Z2788⟩,⟨⟨(R u7 Z341 7),Z4092,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1146 7),(R u37 Z2278 37),Z2999⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1393,Z2444,(R u128 (R Z3312 u124 124) 128)⟩,⟨Z768,(R Z1760 u106 106),Z2646,Z3742⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3991,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z964,Z2034,Z2813⟩,⟨⟨(R u1 Z389 1),Z4118,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1189,(R u42 Z2330 42),(R u57 Z3111 57)⟩,⟨(R u29 Z615 29),Z1516,(R u57 Z2506 57),Z3384⟩,⟨Z790,(R (R Z1842 u44 44) u164 164),Z2663,Z3816⟩⟩,⟨⟨⟨Z185,(R Z4012 u22 22),Z185,Z185⟩,Z1012,(R u57 Z2080 57),Z2862⟩,⟨⟨(R u42 Z444 42),Z4145,(R u42 Z444 42),(R u42 Z444 42)⟩,Z1220,Z2359,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z696,Z1598,(R (R Z2565 u58 58) u178 178),Z3472⟩,⟨(R u1 Z814 1),(R u37 Z1875 37),(R Z2698 u124 124),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3953,(R u65 Z23 65),(R u65 Z23 65)⟩,Z880,(R u101 Z1932 101),Z2767⟩,⟨⟨(R u71 Z320 71),Z4071,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1124 u94 94),Z2218,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185)⟩,⟨Z523,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2409,Z3263⟩,⟨(R u71 Z740 71),Z1724,(R Z2618 u179 179),Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3974,(R u65 Z64 65),(R u65 Z64 65)⟩,Z921,(R u101 (R u71 Z1997 71) 101),Z2793⟩,⟨⟨(R u71 Z361 71),Z4102,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1161 71),(R u37 Z2290 37),(R u57 Z3010 57)⟩,⟨Z576,(R (R u29 (R Z1469 u25 25) 29) u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3318⟩,⟨Z773,(R (R Z1787 u3 3) u33 33),Z2650,Z3750⟩⟩,⟨⟨⟨Z160,Z3995,Z160,Z160⟩,Z973,Z2055,Z2824⟩,⟨⟨(R u1 Z402 1),Z4122,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1201,Z2339,(R u57 (R u29 Z3118 29) 57)⟩,⟨Z632,(R u29 Z1556 29),(R u121 Z2523 121),Z3390⟩,⟨Z796,Z1851,(R u60 Z2667 60),Z3824⟩⟩,⟨⟨⟨Z190,(R Z4035 u27 27),Z190,Z190⟩,(R Z1020 u92 92),(R u42 Z2124 42),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u26 Z452 26),Z4149,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1224,Z2371,(R u128 Z3187 128)⟩,⟨(R Z702 u94 94),Z1608,Z2577,Z3500⟩,⟨(R u1 Z827 1),(R u37 Z1885 37),(R u37 Z2710 37),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3958,(R u65 Z32 65),(R u65 Z32 65)⟩,Z894,(R u101 Z1937 101),(R Z2777 u22 22)⟩,⟨⟨(R u71 Z328 71),Z4075,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1128 u94 94),Z2222,(R u121 Z2938 121)⟩,⟨Z531,Z1384,Z2420,(R u128 Z3298 128)⟩,⟨(R u71 Z748 71),(R u42 Z1729 42),Z2627,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3979,(R u65 Z68 65),(R u65 Z68 65)⟩,Z945,Z2022,Z2797⟩,⟨⟨(R u71 Z365 71),Z4107,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1169 71),(R u101 Z2307 101),(R u121 Z3037 121)⟩,⟨Z585,(R u29 (R u26 Z1501 26) 29),(R u128 Z2480 128),Z3324⟩,⟨Z777,Z1813,Z2654,Z3756⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4002 u22 22),(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R Z995 u28 28) u148 148),Z2060,Z2843⟩,⟨⟨(R u65 Z422 65),Z4128,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1206 u22 22),Z2343,(R u121 Z3136 121)⟩,⟨Z653,(R u29 Z1568 29),Z2537,Z3427⟩,⟨Z800,Z1861,Z2679,Z3868⟩⟩,⟨⟨⟨Z287,(R Z4040 u27 27),Z287,Z287⟩,(R u29 Z1041 29),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u128 Z2890 128)⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z4154,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,Z1228,Z2382,Z3211⟩,⟨(R u7 Z707 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z3524⟩,⟨(R u65 Z843 65),(R u101 Z1892 101),(R Z2722 u181 181),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3963 u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,Z906,(R u101 Z1941 101),Z2781⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4083,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1137 7),Z2267,(R u121 Z2942 121)⟩,⟨Z546,(R Z1389 u92 92),Z2434,(R u128 Z3305 128)⟩,⟨Z761,Z1751,Z2642,Z3689⟩⟩,⟨⟨⟨Z87,Z3986,Z87,Z87⟩,Z952,Z2028,Z2807⟩,⟨⟨(R u71 Z369 71),Z4112,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1175 71),(R u101 Z2317 101),(R u121 Z3041 121)⟩,⟨(R Z596 u92 92),(R u29 (R u26 Z1507 26) 29),(R u57 Z2493 57),Z3351⟩,⟨Z782,Z1819,(R u60 Z2658 60),Z3769⟩⟩,⟨⟨⟨Z181,(R Z4007 u22 22),Z181,Z181⟩,Z1000,(R u57 (R u42 Z2067 42) 57),Z2855⟩,⟨⟨(R u65 Z431 65),Z4140,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1213,(R u42 Z2348 42),(R Z3155 u93 93)⟩,⟨(R Z678 u142 142),Z1586,Z2551,Z3446⟩,⟨Z804,Z1868,Z2686,(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z293,(R Z4045 u27 27),Z293,Z293⟩,Z1056,Z2170,(R u128 Z2902 128)⟩,⟨⟨Z477,Z4160,Z477,Z477⟩,(R u121 Z1276 121),Z2388,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z716 7),(R u128 Z1652 128),(R Z2593 u122 122),Z3550⟩,⟨(R u65 Z856 65),(R u101 Z1899 101),(R u101 Z2745 101),(R Z3941 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3949,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u26 Z873 26),(R u37 Z1910 37),Z2758⟩,⟨⟨(R u7 Z315 7),Z4067,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1108,Z2198,(R u57 Z2923 57)⟩,⟨(R (R Z514 u3 3) u27 27),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58) u154 154),Z2404,(R u128 Z3246 128)⟩,⟨(R u71 Z733 71),(R u101 (R u65 Z1704 65) 101),Z2613,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3970,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z916 u90 90),(R u37 (R u7 Z1973 7) 37),Z2790⟩,⟨⟨(R u7 Z342 7),Z4094,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1148 7),(R u37 Z2281 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u29 Z1456 29),Z2450,(R u128 (R Z3315 u124 124) 128)⟩,⟨Z770,(R Z1763 u106 106),Z2647,Z3743⟩⟩,⟨⟨⟨Z141,Z3992,Z141,Z141⟩,Z966,Z2035,Z2815⟩,⟨⟨(R u1 Z392 1),Z4119,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1191,Z2332,(R u57 (R u29 Z3112 29) 57)⟩,⟨(R Z621 u5 5),(R u26 Z1519 26),(R Z2511 u33 33),Z3385⟩,⟨Z791,(R (R Z1843 u44 44) u164 164),(R u60 Z2664 60),Z3817⟩⟩,⟨⟨⟨Z186,(R Z4013 u22 22),Z186,Z186⟩,(R Z1017 u92 92),(R u121 Z2102 121),Z2863⟩,⟨⟨(R u26 Z446 26),Z4146,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1221,Z2365,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z699 u94 94),(R Z1603 u93 93),(R (R Z2567 u58 58) u178 178),Z3475⟩,⟨(R u1 Z817 1),(R u37 Z1876 37),Z2700,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z884 26),(R u101 Z1933 101),Z2770⟩,⟨⟨(R u71 Z321 71),Z4072,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1125,Z2219,(R u121 Z2935 121)⟩,⟨Z525,Z1378,Z2414,(R u128 Z3292 128)⟩,⟨(R u71 Z742 71),(R u42 Z1726 42),(R Z2619 u179 179),Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3975,(R u65 Z65 65),(R u65 Z65 65)⟩,Z924,(R u101 (R u71 Z1999 71) 101),Z2794⟩,⟨⟨(R u71 Z362 71),Z4103,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1163 71),(R u37 Z2291 37),(R u57 Z3011 57)⟩,⟨Z577,(R (R u29 (R Z1470 u25 25) 29) u157 157),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3319⟩,⟨Z774,(R (R Z1788 u3 3) u33 33),Z2651,Z3752⟩⟩,⟨⟨⟨Z161,Z3997,Z161,Z161⟩,Z982,Z2056,Z2829⟩,⟨⟨(R (R Z410 u25 25) u137 137),Z4123,(R (R Z410 u25 25) u137 137),(R (R Z410 u25 25) u137 137)⟩,Z1202,(R u42 Z2340 42),(R u57 (R u29 Z3123 29) 57)⟩,⟨(R (R Z649 u69 69) u93 93),(R u29 Z1557 29),(R u121 Z2525 121),Z3422⟩,⟨Z797,Z1852,Z2674,Z3825⟩⟩,⟨⟨⟨Z247,(R Z4037 u27 27),Z247,Z247⟩,(R Z1021 u92 92),(R u42 Z2126 42),(R Z2882 u184 184)⟩,⟨⟨(R u42 Z453 42),Z4151,(R u42 Z453 42),(R u42 Z453 42)⟩,Z1225,Z2375,Z3192⟩,⟨(R Z703 u94 94),Z1614,Z2583,Z3501⟩,⟨(R u1 Z830 1),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 Z2712 37),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3959,(R u65 Z33 65),(R u65 Z33 65)⟩,Z897,(R u101 Z1938 101),(R Z2778 u22 22)⟩,⟨⟨(R u71 Z330 71),Z4077,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1129,Z2254,(R u121 Z2939 121)⟩,⟨Z535,Z1385,Z2421,(R u128 Z3299 128)⟩,⟨(R u71 Z751 71),(R u42 Z1732 42),Z2630,Z3666⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3980 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,Z947,Z2023,Z2798⟩,⟨⟨(R u71 Z366 71),Z4108,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1171 71),(R u101 Z2311 101),(R u121 Z3038 121)⟩,⟨(R Z593 u92 92),(R u29 Z1503 29),Z2483,Z3325⟩,⟨Z778,Z1814,(R u60 Z2655 60),Z3757⟩⟩,⟨⟨⟨Z178,(R Z4004 u22 22),Z178,Z178⟩,(R (R Z996 u28 28) u148 148),Z2061,Z2847⟩,⟨⟨(R u65 Z424 65),Z4129,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1209,Z2344,(R u121 Z3137 121)⟩,⟨Z664,(R u29 Z1569 29),Z2541,Z3430⟩,⟨Z801,Z1865,Z2680,Z3896⟩⟩,⟨⟨⟨Z288,(R Z4042 u27 27),Z288,Z288⟩,(R (R Z1046 u5 5) u22 22),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u128 Z2894 128)⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z4156,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,Z1231,Z2383,Z3226⟩,⟨(R u7 Z710 7),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2590,Z3525⟩,⟨(R u65 Z845 65),(R u101 Z1895 101),(R u101 Z2729 101),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3965,(R u1 Z38 1),(R u1 Z38 1)⟩,Z909,Z1957,Z2783⟩,⟨⟨Z334,Z4084,Z334,Z334⟩,(R u7 Z1139 7),(R (R Z2270 u106 106) u124 124),(R u121 Z2943 121)⟩,⟨(R (R Z568 u44 44) u140 140),(R Z1390 u92 92),Z2435,(R u128 Z3306 128)⟩,⟨Z762,Z1754,Z2643,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3987,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z954,Z2029,Z2808⟩,⟨⟨(R u71 Z370 71),Z4113,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1177,(R u101 Z2320 101),Z3105⟩,⟨(R Z597 u92 92),(R u29 Z1510 29),(R u57 Z2497 57),Z3353⟩,⟨Z785,Z1822,Z2660,Z3771⟩⟩,⟨⟨⟨Z182,(R Z4009 u22 22),Z182,Z182⟩,Z1002,(R u57 (R u42 Z2070 42) 57),Z2856⟩,⟨⟨Z436,Z4141,Z436,Z436⟩,Z1215,Z2349,Z3158⟩,⟨Z683,Z1588,Z2560,Z3469⟩,⟨Z806,Z1869,Z2689,(R Z3906 u27 27)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4046 u27 27),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1070 u69 69) u93 93),(R (R Z2191 u44 44) u171 171),Z2908⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4161,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u121 Z1277 121),Z2389,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z719 7),(R (R Z1653 u92 92) u94 94),Z2594,Z3613⟩,⟨Z859,(R u101 Z1901 101),Z2748,(R Z3943 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3950,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z878 26),(R u37 Z1911 37),Z2764⟩,⟨⟨(R u7 Z316 7),Z4068,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1115,Z2205,(R u57 Z2924 57)⟩,⟨(R (R Z519 u3 3) u27 27),(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),Z2406,(R u128 Z3247 128)⟩,⟨(R u71 Z736 71),Z1712,(R Z2615 u179 179),Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3972,(R u65 Z62 65),(R u65 Z62 65)⟩,Z917,(R u37 (R u7 Z1974 7) 37),Z2791⟩,⟨⟨(R u7 Z343 7),Z4096,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1149 7),(R u37 Z2284 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z573,(R u29 Z1457 29),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u128 (R Z3316 u124 124) 128)⟩,⟨Z771,Z1765,Z2648,Z3745⟩⟩,⟨⟨⟨Z155,Z3993,Z155,Z155⟩,Z970,Z2050,Z2817⟩,⟨⟨(R u1 Z396 1),Z4120,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1199,Z2333,(R u57 Z3116 57)⟩,⟨Z626,Z1553,(R u121 Z2516 121),Z3386⟩,⟨Z794,(R (R Z1844 u44 44) u164 164),(R u60 Z2665 60),Z3820⟩⟩,⟨⟨⟨Z187,(R Z4015 u22 22),Z187,Z187⟩,(R Z1018 u92 92),(R u121 Z2106 121),Z2875⟩,⟨⟨(R u42 Z447 42),Z4147,(R u42 Z447 42),(R u42 Z447 42)⟩,Z1222,Z2369,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z700,(R Z1605 u93 93),Z2568,Z3488⟩,⟨(R u1 Z821 1),(R u37 Z1879 37),(R u37 Z2703 37),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z887 u22 22),(R u101 Z1934 101),(R Z2775 u22 22)⟩,⟨⟨(R u71 Z322 71),Z4073,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1126 u94 94),Z2220,(R u121 Z2936 121)⟩,⟨Z526,Z1379,Z2415,(R u128 Z3293 128)⟩,⟨(R u71 Z745 71),(R u42 Z1727 42),(R Z2620 u179 179),Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3976,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z938 u3 3) u27 27),(R u101 (R u71 Z2000 71) 101),Z2795⟩,⟨⟨(R u71 Z363 71),Z4104,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1165 71),(R Z2299 u173 173),(R u57 Z3013 57)⟩,⟨Z579,(R (R u29 (R Z1472 u25 25) 29) u157 157),(R u128 Z2473 128),Z3321⟩,⟨Z775,(R (R Z1791 u3 3) u33 33),(R u60 Z2652 60),Z3753⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3998,(R Z162 u3 3),(R Z162 u3 3)⟩,(R (R Z992 u28 28) u148 148),Z2057,Z2830⟩,⟨⟨(R u65 Z415 65),Z4124,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1203 u22 22),(R u42 Z2341 42),(R u57 (R u29 Z3124 29) 57)⟩,⟨(R (R Z651 u69 69) u93 93),Z1562,(R u121 Z2529 121),Z3424⟩,⟨Z798,Z1855,Z2676,Z3854⟩⟩,⟨⟨⟨Z284,(R Z4038 u27 27),Z284,Z284⟩,(R Z1022 u92 92),(R u42 Z2135 42),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u26 Z454 26),Z4152,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1226,(R Z2376 u106 106),(R u128 Z3198 128)⟩,⟨(R Z704 u94 94),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2586,Z3505⟩,⟨(R (R Z833 u25 25) u145 145),(R u101 Z1889 101),(R u37 Z2716 37),Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3960,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z902,(R u101 Z1939 101),(R Z2779 u22 22)⟩,⟨⟨(R u71 Z331 71),Z4078,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1132 7),Z2256,(R u121 Z2940 121)⟩,⟨Z538,Z1387,Z2427,(R u128 Z3300 128)⟩,⟨Z754,(R Z1735 u33 33),Z2639,Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3982 u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,Z948,Z2025,Z2799⟩,⟨⟨(R u71 Z367 71),Z4109,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1172 71),(R u101 Z2313 101),(R u121 Z3039 121)⟩,⟨Z594,(R u29 Z1504 29),Z2488,Z3327⟩,⟨Z779,Z1817,(R u60 Z2656 60),Z3765⟩⟩,⟨⟨⟨Z179,(R Z4005 u22 22),Z179,Z179⟩,Z997,Z2062,Z2850⟩,⟨⟨(R u65 Z428 65),Z4130,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1210,Z2345,(R u121 Z3142 121)⟩,⟨Z665,Z1584,Z2547,Z3443⟩,⟨Z802,Z1866,Z2683,Z3898⟩⟩,⟨⟨⟨Z289,(R Z4043 u27 27),Z289,Z289⟩,Z1050,(R (R (R u42 Z2142 42) u58 58) u170 170),(R u128 Z2900 128)⟩,⟨⟨(R u42 (R u26 Z460 26) 42),Z4157,(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,Z1232,Z2385,Z3231⟩,⟨(R u7 Z713 7),(R u128 Z1641 128),(R Z2591 u122 122),Z3545⟩,⟨(R u65 Z849 65),(R u101 Z1896 101),(R u101 Z2736 101),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3967,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z911 u90 90),Z1958,Z2784⟩,⟨⟨(R u7 Z339 7),Z4088,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1143 7),(R (R Z2275 u106 106) u124 124),(R u121 Z2944 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1391 u92 92),Z2437,(R u128 Z3310 128)⟩,⟨Z764,Z1757,Z2644,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3988,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z958,Z2030,Z2810⟩,⟨⟨Z386,Z4116,Z386,Z386⟩,Z1182,Z2325,(R u57 Z3106 57)⟩,⟨(R Z598 u92 92),(R u26 Z1512 26),(R u57 Z2499 57),Z3359⟩,⟨Z787,Z1831,(R u60 Z2661 60),Z3810⟩⟩,⟨⟨⟨Z183,(R Z4010 u22 22),Z183,Z183⟩,Z1003,(R u57 (R u42 Z2074 42) 57),Z2857⟩,⟨⟨Z440,Z4142,Z440,Z440⟩,Z1217,Z2353,Z3166⟩,⟨Z687,Z1589,(R (R Z2562 u58 58) u178 178),Z3470⟩,⟨Z808,Z1870,Z2692,Z3910⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4048 u27 27),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1073 u69 69) u93 93),(R (R Z2193 u44 44) u171 171),(R u57 Z2919 57)⟩,⟨⟨Z493,Z4163,Z493,Z493⟩,(R (R Z1282 u90 90) u93 93),Z2392,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1692 65) 101),Z2606,Z3632⟩,⟨Z864,(R u101 (R Z1904 u69 69) 101),Z2753,Z3945⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
