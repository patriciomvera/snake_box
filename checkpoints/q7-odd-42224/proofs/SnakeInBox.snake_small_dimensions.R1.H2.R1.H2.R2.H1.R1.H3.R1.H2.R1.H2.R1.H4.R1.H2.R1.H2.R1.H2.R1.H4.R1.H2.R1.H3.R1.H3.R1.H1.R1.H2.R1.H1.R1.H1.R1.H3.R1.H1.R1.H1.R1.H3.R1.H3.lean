import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2477327 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12886278184) (lf 286725) (lf 286725)) (lf 3020201989) (lf 7969930299079227113608) (lf 7181459499)) (node (node (lf 112710479093893) (lf 14362992726) (lf 112710479093893) (lf 112710479093893)) (lf 129205167038635) (lf 6107586579) (lf 1859763)) (node (lf 5838675991) (lf 864788446912512144) (lf 4501428942933745877018) (lf 3178765)) (node (lf 6375858207) (lf 141300197744801) (lf 6913040483) (lf 3211615))) (node (node (node (lf 4630585349) (lf 13892943916) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 1925327) (lf 893005)) (node (node (lf 1433759) (lf 139652339056726) (lf 1433759) (lf 1433759)) (lf 95119232770189) (lf 414377900465750036) (lf 17114816731)) (node (lf 144128933447761928) (lf 12416516248) (lf 53332555702301) (lf 3326235)) (node (lf 53328528744465) (lf 55530505183301) (lf 55531981545509) (lf 3219847))) (node (node (node (lf 1122313) (lf 126456320278586) (lf 1122313) (lf 1122313)) (lf 1035923583015338118) (lf 15906480269) (lf 7449927727)) (node (lf 14026940553) (lf 4228243499) (lf 51682885550102) (lf 69826438225983)) (node (lf 10404369013426501148690) (lf 1126004372998013082) (lf 105785658223678075989245982) (lf 3309867)) (node (lf 106113677861009) (lf 125907840311429) (lf 1892455) (lf 17046757502))) (node (node (node (lf 92919001391241) (lf 14362894422) (lf 92919001391241) (lf 92919001391241)) (lf 6789194545579406164104) (lf 6510223433) (lf 60480387940400)) (node (lf 1677893651) (lf 1450033) (lf 119311441666201) (lf 17248813248)) (node (lf 51131384569877) (lf 69823216705567) (lf 53332690051105) (lf 3211591)) (node (lf 12013838499) (lf 40136939708425) (lf 9076870068535266164902) (lf 92369446043676)))) (node (node (node (node (lf 1204357) (lf 13892911144) (lf 1204357) (lf 1204357)) (lf 95119098552483) (lf 647245) (lf 16846266603)) (node (node (lf 253969) (lf 15302516836) (lf 253969) (lf 253969)) (lf 1053937981860438178) (lf 14295916691) (lf 17114783959)) (node (lf 87421443301523) (lf 4093943829) (lf 14698569883) (lf 3244303)) (node (lf 12819112095) (lf 869299194036617376) (lf 6913024035) (lf 3342687))) (node (node (node (lf 4630814725) (lf 125355869110316) (lf 4630814725) (lf 4630814725)) (lf 6912548903) (lf 1053962173398220994) (lf 7315497005)) (node (node (lf 1187857) (lf 126459138850916) (lf 1187857) (lf 1187857)) (lf 130303739076749) (lf 14497259730) (lf 8255283293)) (node (lf 17593863929864) (lf 549473243426676762) (lf 6241755165) (lf 3277089)) (node (lf 88521357631641) (lf 55531042086981) (lf 55531914428452) (lf 11543830572))) (node (node (node (lf 40134925950981) (lf 1572943) (lf 40134925950981) (lf 40134925950981)) (lf 26940786663433) (lf 647239) (lf 140203773485287)) (node (lf 1204243) (lf 7449600047) (lf 122609976631495) (lf 69826371108926)) (node (lf 102814874558611) (lf 499771) (lf 123710025162911) (lf 3244337)) (node (lf 8264866511433774596240) (lf 8412670172895966150788) (lf 60480052543558) (lf 102264782405656))) (node (node (node (lf 7379382255801213173892) (lf 17047249022) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034123400) (lf 101553310987325458780586000) (lf 1007715)) (node (lf 1946361877) (lf 26941055115281) (lf 123709622395033) (lf 3219847)) (node (lf 10738704538) (lf 106115691405487) (lf 53332622934048) (lf 3195211)) (node (lf 8338730055520019054755) (lf 40136872591368) (lf 128108608430249) (lf 13087506460)))) (node (node (node (node (lf 1335431) (lf 125355600674856) (lf 1335431) (lf 1335431)) (lf 125905692598437) (lf 876623) (lf 7315742821)) (node (node (lf 647215) (lf 17047347326) (lf 647215) (lf 647215)) (lf 59926403964965) (lf 1744981) (lf 1040507)) (node (lf 963853893275631750) (lf 4026826772) (lf 6510321755) (lf 3195157)) (node (lf 14966579351) (lf 9445602264933327044768) (lf 15772459235) (lf 3342691))) (node (node (node (lf 11074117765) (lf 13087752250) (lf 11074117765) (lf 11074117765)) (lf 10847144907794660253730) (lf 6241755205) (lf 130307833233580)) (node (lf 3288604689) (lf 1062946280693907596) (lf 1761367) (lf 8188166236)) (node (lf 972878684850667656) (lf 105015911211163) (lf 69825498701915) (lf 3227941)) (node (lf 123705863954585) (lf 11953940565911115702276) (lf 128108474179749) (lf 13422878792))) (node (node (node (lf 40134926082057) (lf 15033958496) (lf 40134926082057) (lf 40134926082057)) (lf 26391030841352) (lf 1695943) (lf 1076488969238724782)) (node (lf 1812127763) (lf 16040468655) (lf 9076770979996205891734) (lf 9445881521099734106302)) (node (lf 120409073901723) (lf 499757) (lf 140202699612319) (lf 3277119)) (node (lf 2617548835) (lf 1468229558850879559) (lf 131407277777095) (lf 10201194520))) (node (node (node (lf 9887797112474236461060) (lf 117661166649416) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994520702001000833058) (lf 1008921229322191048) (lf 2056439)) (node (lf 5704458261) (lf 11215841098488869093392) (lf 1008925627905540248) (lf 3285391)) (node (lf 1302559) (lf 140200686117023) (lf 141302345441441) (lf 3342667)) (node (lf 55528088969251) (lf 110514274869385) (lf 128108407095464) (lf 116558702215196)))) (node (node (node (node (lf 873787397950718084) (lf 12886310956) (lf 873787397950718084) (lf 873787397950718084)) (lf 1026915284316102818) (lf 1679555) (lf 7315742765)) (node (node (lf 1433745) (lf 126458065109076) (lf 1433745) (lf 1433745)) (lf 3984766962290204688396) (lf 51132995510293) (lf 8523833451)) (node (lf 18143619768341) (lf 311318) (lf 53332555767885) (lf 3227927)) (node (lf 53328528793629) (lf 1728707) (lf 15772442787) (lf 3309935))) (node (node (node (lf 1122439) (lf 116560715481146) (lf 1122439) (lf 1122439)) (lf 127005338427555) (lf 14027432133) (lf 7449960551)) (node (lf 10805715085) (lf 3288719399) (lf 52232641372183) (lf 7248511036)) (node (lf 50031738707987) (lf 138001260044443) (lf 69825364451415) (lf 3227943)) (node (lf 123705863938201) (lf 117111478853765) (lf 8707908163813707907236) (lf 14362402902))) (node (node (node (lf 92918464454789) (lf 13423370312) (lf 92918464454789) (lf 92918464454789)) (lf 101716168335497) (lf 53331750395977) (lf 7449747505)) (node (lf 12013723795) (lf 12819226791) (lf 119311441764553) (lf 9408965512754617893054)) (node (lf 981886983952621714) (lf 4228341807) (lf 9371954918370892693662) (lf 3178821)) (node (lf 6644097059) (lf 8486430125394151096454) (lf 9076870068535266394310) (lf 123155503644696))) (node (node (node (lf 95118293082253) (lf 139651399532616) (lf 95118293082253) (lf 95118293082253)) (lf 102816082665643) (lf 6107603027) (lf 2056419)) (node (lf 83418980732527781374738436) (lf 106114751766697) (lf 6241869907) (lf 3178761)) (node (lf 2080595991) (lf 1144019321196232862) (lf 1153045214564843680) (lf 3277139)) (node (lf 24741763391493) (lf 128107668971721) (lf 7315742763) (lf 126454307012636))))) (node (node (node (node (node (lf 286739) (lf 13087604776) (lf 286739) (lf 286739)) (lf 6778363941) (lf 8560226109437932765320) (lf 4501501009324950700074)) (node (node (lf 112711552966797) (lf 15033172047) (lf 112711552966797) (lf 112711552966797)) (lf 102816082649251) (lf 12470404365078758055954) (lf 1728691)) (node (lf 5838659603) (lf 12550824099) (lf 14967070931) (lf 3244301)) (node (lf 3468267126628559306774) (lf 106115288670369) (lf 7181475939) (lf 3244383))) (node (node (node (lf 2483134469) (lf 116559775957036) (lf 2483134469) (lf 2483134469)) (lf 2751782947) (lf 1794243) (lf 892973)) (node (node (lf 1695903) (lf 125359358771296) (lf 1695903) (lf 1695903)) (lf 130303739125901) (lf 50583239688212) (lf 17114816699)) (node (lf 17593863946260) (lf 1531963) (lf 6510321693) (lf 3178785)) (node (lf 10625473221738958618640) (lf 55531042054213) (lf 59930162274341) (lf 10201653272))) (node (node (node (lf 22541129293829) (lf 139650460008506) (lf 22541129293829) (lf 22541129293829)) (lf 1384489) (lf 1062963875027648652) (lf 8523735087)) (node (lf 11879587985) (lf 7449468971) (lf 423386199232135190) (lf 69827176546398)) (node (lf 87421711769747) (lf 1126002723126591642) (lf 123710025195735) (lf 3326251)) (node (lf 123705863905425) (lf 125908377182341) (lf 61029808365639) (lf 85772107743256))) (node (node (node (lf 110511187435657) (lf 15033983072) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123428) (lf 53331750363153) (lf 60480387940400)) (node (lf 46730922074131) (lf 26941189365801) (lf 123709622493385) (lf 3162371)) (node (lf 3394471143134332141580) (lf 8523341871) (lf 53332689952801) (lf 3227975)) (node (lf 15235063971) (lf 44535120453641) (lf 9076870067985174806694) (lf 94568469331996)))) (node (node (node (node (lf 1335429) (lf 116559507521576) (lf 1335429) (lf 1335429)) (lf 125905424130211) (lf 745549) (lf 16040943787)) (node (node (lf 385041) (lf 15435874383) (lf 385041) (lf 385041)) (lf 1053944579064422562) (lf 14698602707) (lf 16577781975)) (node (lf 118207768879251) (lf 491556) (lf 16846119067) (lf 3260687)) (node (lf 10671579287) (lf 1153027620231119024) (lf 7181459491) (lf 3195235))) (node (node (node (lf 2508919334607006007301) (lf 126455380754476) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 3154436131) (lf 1679437) (lf 130307900350637)) (node (node (lf 2214731785) (lf 139653278580836) (lf 2214731785) (lf 2214731785)) (lf 792728653582860428) (lf 118761551708356) (lf 8255283261)) (node (lf 828750302635278472) (lf 4501284810151336165402) (lf 105180088500219139439820828) (lf 3326241)) (node (lf 106113677910173) (lf 55531042021381) (lf 59380406452260) (lf 12483354682))) (node (node (node (lf 22541666230281) (lf 1695936) (lf 22541666230281) (lf 22541666230281)) (lf 26940786647049) (lf 778319) (lf 140203773485231)) (node (lf 1543675923) (lf 11879702699) (lf 9076798002144061571270) (lf 141304358887647)) (node (lf 120407060603027) (lf 4094124077) (lf 140202833862815) (lf 3326257)) (node (lf 8265006124671624773776) (lf 1630279) (lf 60480052543526) (lf 12886147096))) (node (node (node (lf 7379454313395251101828) (lf 13422420040) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034107016) (lf 123709085556937) (lf 1007699)) (node (lf 46731190542357) (lf 3288703017) (lf 1008925627905638600) (lf 3227907)) (node (lf 87971467575436) (lf 106115691405471) (lf 53332622835744) (lf 3244363)) (node (lf 1351717) (lf 43985364631560) (lf 128108474212521) (lf 109961632350236)))) (node (node (node (node (lf 1335443) (lf 126455112319016) (lf 1335443) (lf 1335443)) (lf 125905424130181) (lf 876635) (lf 893035)) (node (node (lf 1216014783430770704) (lf 117661971955796) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 33538393350181) (lf 51132995625029) (lf 1007723)) (node (lf 963857191877664902) (lf 4228177943) (lf 53332555816989) (lf 3227925)) (node (lf 14966841503) (lf 1153027619828400288) (lf 15369789603) (lf 3211631))) (node (node (node (lf 13221601413) (lf 109963645616186) (lf 13221601413) (lf 13221601413)) (lf 96218610196643) (lf 7315497029) (lf 130307833036972)) (node (lf 5436088337) (lf 1062944631225090188) (lf 52232641470535) (lf 8188166204)) (node (lf 7969822190145161576584) (lf 138001528610987) (lf 69825498701911) (lf 3309861)) (node (lf 123708011454623) (lf 117111747322053) (lf 130307497435301) (lf 1105999))) (node (node (node (lf 9740061028098951421956) (lf 15302393956) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 26391030824968) (lf 1827023) (lf 1144045712696787118)) (node (lf 5570224147) (lf 11745452199) (lf 9076798002144061472918) (lf 9445881521099733975230)) (node (lf 120409073868947) (lf 499741) (lf 140202699579551) (lf 3309887)) (node (lf 2885984291) (lf 1468229559387799623) (lf 131407277777063) (lf 13892780056))) (node (node (node (lf 9887797121271134789636) (lf 123158724870216) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 10994736874783114616866) (lf 941365585509941392) (lf 2023651)) (node (lf 1946329093) (lf 97318524526761) (lf 1008925627771322520) (lf 3293443)) (node (lf 2214846487) (lf 140200551866543) (lf 1153045214564909264) (lf 3211601)) (node (lf 3020202019) (lf 128107668906183) (lf 1925227) (lf 117658213859356)))) (node (node (node (node (lf 1089541) (lf 13087637548) (lf 1089541) (lf 1089541)) (lf 1026913085091496068) (lf 1794253) (lf 893029)) (node (node (lf 1695889) (lf 139652204838996) (lf 1695889) (lf 1695889)) (lf 97318390292645) (lf 50583239802948) (lf 8523833435)) (node (lf 13745439023113) (lf 4161060886) (lf 6510321749) (lf 3277079)) (node (lf 53328528793625) (lf 1859779) (lf 1876069) (lf 3342703))) (node (node (node (lf 1237127) (lf 117660227125306) (lf 1237127) (lf 1237127)) (lf 783718705347707014) (lf 14027432077) (lf 8523735147)) (node (lf 11879456909) (lf 4228259887) (lf 51682885648454) (lf 2089087)) (node (lf 10404224882845128286226) (lf 855786745484361882) (lf 69825364418591) (lf 3309863)) (node (lf 106113677893777) (lf 125907571875973) (lf 1044961022799544484) (lf 15033491552))) (node (node (node (lf 92919001325701) (lf 1597519) (lf 92919001325701) (lf 92919001325701)) (lf 128105521160357) (lf 5436448841) (lf 7315529777)) (node (lf 12013756563) (lf 16040452263) (lf 119311441764505) (lf 141304358772929)) (node (lf 1286173) (lf 4228341791) (lf 9371950412022486253726) (lf 3195205)) (node (lf 441375855776923683) (lf 8486466157489704943750) (lf 9076870068535266394278) (lf 125354526933016))) (node (node (node (lf 112710479126669) (lf 14227767375) (lf 112710479126669) (lf 112710479126669)) (lf 129204361732267) (lf 5704933395) (lf 2056403)) (node (lf 1237015) (lf 97318390276241) (lf 6241869851) (lf 3211529)) (node (lf 4228112411) (lf 106115691389105) (lf 9445746397715736690848) (lf 3342675)) (node (lf 2751766533) (lf 119311039013001) (lf 7449960547) (lf 139648446742556))))) (node (node (node (node (node (lf 141839281831940) (lf 109962437656616) (lf 141839281831940) (lf 141839281831940)) (lf 6778298373) (lf 8560262138234951729288) (lf 16040960235)) (node (node (lf 918820095555379332) (lf 15034081376) (lf 918820095555379332) (lf 918820095555379332)) (lf 129205167055019) (lf 14430150867) (lf 1126035161941164210)) (node (lf 5838725143) (lf 12550824083) (lf 16846151899) (lf 3162383)) (node (lf 10805829787) (lf 141300197695665) (lf 6778806307) (lf 3277151))) (node (node (node (lf 2483200005) (lf 117659287601196) (lf 2483200005) (lf 2483200005)) (lf 3154452519) (lf 1925315) (lf 7315497005)) (node (node (lf 1695919) (lf 126458870415456) (lf 1695919) (lf 1695919)) (lf 97318390243469) (lf 119311307530437) (lf 16846250171)) (node (lf 13745371906056) (lf 34638710399019) (lf 6241820749) (lf 3211553)) (node (lf 10625756950164884652056) (lf 46734143692805) (lf 59380406698052) (lf 10470088732))) (node (node (node (lf 22541666164741) (lf 1597632) (lf 22541666164741) (lf 22541666164741)) (lf 26940786663461) (lf 1695823) (lf 69826438324327)) (node (lf 14027071633) (lf 4228243495) (lf 122610110881991) (lf 69827176546366)) (node (lf 102815008792731) (lf 4094124077) (lf 140202833862875) (lf 3178801)) (node (lf 123708011454617) (lf 7822338331541218279556) (lf 61029808365607) (lf 92369177608216))) (node (node (node (lf 110512261177481) (lf 15302418532) (lf 110512261177481) (lf 110512261177481)) (lf 8560081976655523119240) (lf 5436416017) (lf 7382630448)) (node (lf 1946329107) (lf 3288719405) (lf 123709622493337) (lf 3187075)) (node (lf 88521223397517) (lf 8523341855) (lf 53332555735073) (lf 3342663)) (node (lf 11476983971) (lf 43985364631620) (lf 128108608659657) (lf 102265050841116)))) (node (node (node (node (lf 1597573) (lf 117659019165736) (lf 1597573) (lf 1597573)) (lf 125905692565667) (lf 876621) (lf 9224444023324234498218)) (node (node (lf 647185) (lf 15436734566) (lf 647185) (lf 647185)) (lf 1417261) (lf 14430134419) (lf 139654554501334)) (node (lf 118208171548823) (lf 491540) (lf 1126021967331868826) (lf 3326223)) (node (lf 12819095707) (lf 1153027620231119008) (lf 13060772241828668530722) (lf 3228003))) (node (node (node (lf 11074084997) (lf 139649520484396) (lf 11074084997) (lf 11074084997)) (lf 6912532515) (lf 5436448837) (lf 130307497500845)) (node (node (lf 3288473609) (lf 139653412798566) (lf 3288473609) (lf 3288473609)) (lf 1062946280693907620) (lf 14295908548) (lf 8255152189)) (node (lf 972865490711134344) (lf 549472143847800858) (lf 1826911) (lf 3178789)) (node (lf 123705863954589) (lf 11953868503918762827780) (lf 130307497681093) (lf 1572999))) (node (node (node (lf 40133852274697) (lf 14228652116) (lf 40133852274697) (lf 40133852274697)) (lf 26391030841380) (lf 909391) (lf 140203773452463)) (node (lf 1812111379) (lf 11879702695) (lf 8191327264458147414166) (lf 140203773386943)) (node (lf 120409073885339) (lf 4094124061) (lf 140202699612375) (lf 3211583)) (node (lf 8265006124671624741008) (lf 56630687899719) (lf 56631426072614) (lf 13087473688))) (node (node (node (lf 7379454317793767399558) (lf 13893173320) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1400875) (lf 123709085556881) (lf 811091)) (node (lf 1677893637) (lf 3288702993) (lf 1008925627905638552) (lf 3252619)) (node (lf 10537353356) (lf 140200686117051) (lf 53332488618016) (lf 3260747)) (node (lf 24741763391523) (lf 43985364615176) (lf 128108541542600) (lf 10469629980)))) (node (node (node (node (lf 1597587) (lf 139649252048936) (lf 1597587) (lf 1597587)) (lf 125905692565637) (lf 1486246157188972620) (lf 7315742765)) (node (node (lf 1187975) (lf 123159530176596) (lf 1187975) (lf 1187975)) (lf 59927477723173) (lf 51132995624981) (lf 1007707)) (node (lf 963857191810515078) (lf 507942) (lf 6241869909) (lf 3326229)) (node (lf 8191210140627843104918) (lf 1614019) (lf 15772475619) (lf 3244399))) (node (node (node (lf 13221798021) (lf 12482895930) (lf 13221798021) (lf 13221798021)) (lf 127004935774371) (lf 7315628109) (lf 130307430383788)) (node (lf 5436219409) (lf 1062946280693858444) (lf 52232641470487) (lf 8188035132)) (node (lf 972878685320454280) (lf 138001528610971) (lf 53332690001951) (lf 3326245)) (node (lf 88521223381137) (lf 125907840344261) (lf 1062977070778040516) (lf 1695879))) (node (node (node (lf 9740205143287027277828) (lf 15436611686) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 97318121824421) (lf 1958095) (lf 7449976913)) (node (lf 369309464572100627) (lf 12819226795) (lf 9076798001593970114710) (lf 9445881521099197104318)) (node (lf 837756402579759250) (lf 4094009373) (lf 8265145767599913156766) (lf 3326271)) (node (lf 6644080675) (lf 127008023060679) (lf 128108608413863) (lf 116558433779736))) (node (node (node (lf 86321394720901) (lf 125357748158536) (lf 86321394720901) (lf 86321394720901)) (lf 10994736881380318609451) (lf 1728595) (lf 2023635)) (node (lf 5704491029) (lf 106114751783085) (lf 1794139) (lf 3326211)) (node (lf 4228128799) (lf 140200551866527) (lf 1013431976446263456) (lf 3342673)) (node (lf 6778298403) (lf 114912455598217) (lf 7449976939) (lf 123155772080156)))) (node (node (node (node (lf 1409359877) (lf 109962706092076) (lf 1409359877) (lf 1409359877)) (lf 1026915284114751620) (lf 1925325) (lf 7315693645)) (node (node (lf 1302663) (lf 123159664394326) (lf 1302663) (lf 1302663)) (lf 97318390292621) (lf 50583239802900) (lf 8523833403)) (node (lf 18143619768329) (lf 106115288604825) (lf 53332555767837) (lf 3195163)) (node (lf 53328528777241) (lf 1613893) (lf 59930162520133) (lf 3252619))) (node (node (node (lf 1368199) (lf 123157785346106) (lf 1368199) (lf 1368199)) (lf 1035920284480454790) (lf 15906480325) (lf 7449960495)) (node (lf 14026940557) (lf 7449485359) (lf 51682885648406) (lf 69827243663423)) (node (lf 10404368998033204142098) (lf 1126004372998078634) (lf 105784551419033653416149022) (lf 3326247)) (node (lf 123705863938193) (lf 125908377247941) (lf 1062975421309026468) (lf 15301927012))) (node (node (node (lf 110511187370117) (lf 1695939) (lf 110511187370117) (lf 110511187370117)) (lf 128104984289417) (lf 6510223437) (lf 7382859856)) (node (lf 14161240211) (lf 16040583343) (lf 123709622509769) (lf 17249059040)) (node (lf 51129237069845) (lf 8523341883) (lf 1843297) (lf 3227973)) (node (lf 11208532131) (lf 1646665) (lf 8781695141208057757862) (lf 126454038577176))) (node (node (node (lf 112711552868493) (lf 14228774996) (lf 112711552868493) (lf 112711552868493)) (lf 102815948431523) (lf 6107619411) (lf 2056371)) (node (lf 1677910035) (lf 106114751766673) (lf 6376087635) (lf 3227913)) (node (lf 4228112407) (lf 141300197744825) (lf 1153045214162190496) (lf 3195229)) (node (lf 6778331173) (lf 128107668906121) (lf 8255299691) (lf 94569274638376))))) (node (node (node (node (node (lf 1106053) (lf 11274936360) (lf 1106053) (lf 1106053)) (lf 88255274378863047984037892) (lf 8560262142083443769480) (lf 15906726115)) (node (node (lf 918828891648401540) (lf 15301640271) (lf 918828891648401540) (lf 918828891648401540)) (lf 129205167022243) (lf 14698586323) (lf 17114783975)) (node (lf 10256777031044749778962) (lf 102266595197074) (lf 14967070875) (lf 3211535)) (node (lf 10805829783) (lf 141300197630113) (lf 7181492323) (lf 3318163))) (node (node (node (lf 4630683653) (lf 123156845821996) (lf 4630683653) (lf 4630683653)) (lf 56628003282983) (lf 1925339) (lf 7315693645)) (node (node (lf 927837191354318982) (lf 139653010145376) (lf 927837191354318982) (lf 927837191354318982)) (lf 130304007577741) (lf 118761551708356) (lf 16846119099)) (node (lf 17593863946248) (lf 549473243426676778) (lf 6241820701) (lf 3244321)) (node (lf 10625756950164884652048) (lf 55530236715013) (lf 59380406698020) (lf 11275395112))) (node (node (node (lf 40133852209157) (lf 13423345736) (lf 40133852209157) (lf 40133852209157)) (lf 22542605918217) (lf 663631) (lf 110621361574202983892762670)) (node (lf 7674638256168252833928) (lf 7449468967) (lf 135804653084887) (lf 69827176415294)) (node (lf 120407194837147) (lf 4094124061) (lf 140202833862871) (lf 3211569)) (node (lf 123708011454609) (lf 8412634141899923931268) (lf 61029808136231) (lf 94568200896536))) (node (node (node (lf 110512261243017) (lf 15436636262) (lf 110512261243017) (lf 110512261243017)) (lf 8560118005452542083208) (lf 6510223377) (lf 7248412720)) (node (lf 5704425491) (lf 3288719401) (lf 119311307448473) (lf 3195139)) (node (lf 87971467575436) (lf 11732696719070832476190) (lf 53332622934096) (lf 3162443)) (node (lf 12013887651) (lf 360328107062231048) (lf 128108608659625) (lf 12886179868)))) (node (node (node (node (lf 1204359) (lf 123156577386536) (lf 1204359) (lf 1204359)) (lf 95119098552453) (lf 745551) (lf 1941613)) (node (node (lf 647199) (lf 17046683727) (lf 647199) (lf 647199)) (lf 33538393350187) (lf 14698569875) (lf 2056315)) (node (lf 711652314142883974) (lf 294932) (lf 53332555817045) (lf 3178773)) (node (lf 14966579355) (lf 1153027620231053472) (lf 15504023779) (lf 3309923))) (node (node (node (lf 13221568645) (lf 12886425658) (lf 13221568645) (lf 13221568645)) (lf 6912598055) (lf 6241787981) (lf 130307833233612)) (node (lf 5435957257) (lf 8707655931444491223180) (lf 14497259716) (lf 7315628093)) (node (lf 972878685320454294) (lf 549473243359428634) (lf 53332690034775) (lf 3195173)) (node (lf 106113677910169) (lf 11953940561512800755716) (lf 130307766132933) (lf 1597575))) (node (node (node (lf 40134926016521) (lf 14362869846) (lf 40134926016521) (lf 40134926016521)) (lf 22542538801160) (lf 1712335) (lf 1144045712696983758)) (node (lf 5570207763) (lf 12819243183) (lf 9076798002144061571222) (lf 9445881521099734106334)) (node (lf 102815008776339) (lf 4094009373) (lf 122610245099679) (lf 3244351)) (node (lf 1335331) (lf 1468220762757857351) (lf 60480052314150) (lf 109961363914776))) (node (node (node (lf 1155085) (lf 116561655005256) (lf 1155085) (lf 1155085)) (lf 32438613270563) (lf 123709085524113) (lf 8188084306)) (node (lf 46730922074117) (lf 3288670225) (lf 977398781112287384) (lf 3260675)) (node (lf 10738704524) (lf 140200686117039) (lf 141302345490641) (lf 3293515)) (node (lf 2751766563) (lf 119310502125765) (lf 128108541313192) (lf 13892812828)))) (node (node (node (node (lf 1597603) (lf 102266124582956) (lf 1597603) (lf 1597603)) (lf 774711505958748292) (lf 1695949) (lf 7315742821)) (node (node (lf 1302673) (lf 125358553464916) (lf 1302673) (lf 1302673)) (lf 3984766962290204688420) (lf 46734814781461) (lf 1007675)) (node (lf 1253401) (lf 507926) (lf 6241869853) (lf 3211543)) (node (lf 1318945) (lf 1630403) (lf 15504007331) (lf 3285391))) (node (node (node (lf 882795696314450053) (lf 13893058618) (lf 882795696314450053) (lf 882795696314450053)) (lf 127005338443943) (lf 6241755149) (lf 1957999)) (node (lf 2951695242168969035784) (lf 1433647) (lf 47834326425623) (lf 67077457805372)) (node (lf 1269787) (lf 102816351084699) (lf 69825498701855) (lf 3211559)) (node (lf 106113677893785) (lf 125908377215173) (lf 1062977070778040484) (lf 14228185172))) (node (node (node (lf 9740205152083120300036) (lf 17047224446) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 97318121824393) (lf 1712209) (lf 7449976881)) (node (lf 10403111059) (lf 16040452267) (lf 123709622509781) (lf 9445881518900173848766)) (node (lf 981871590655615122) (lf 1564735) (lf 9371954918371161129118) (lf 3350935)) (node (lf 2886000675) (lf 7896134315035445444742) (lf 131407143297191) (lf 117657945423896))) (node (node (node (lf 95117487743109) (lf 126457259802696) (lf 95117487743109) (lf 95117487743109)) (lf 96218878664867) (lf 5839167571) (lf 2023603)) (node (lf 5704425477) (lf 106114751783081) (lf 6376104027) (lf 3350935)) (node (lf 6375612447) (lf 1144019871287591070) (lf 1153045214564909216) (lf 3227987)) (node (lf 3020234789) (lf 128107668906181) (lf 7315742819) (lf 125354795368476)))) (node (node (node (node (lf 2483101701) (lf 11543371820) (lf 2483101701) (lf 2483101701)) (lf 1026915284316102788) (lf 1794255) (lf 7315693613)) (node (node (lf 1433735) (lf 125358687682646) (lf 1433735) (lf 1433735)) (lf 130304007577771) (lf 46734747664404) (lf 17114816747)) (node (lf 18143619751945) (lf 12886417560) (lf 6510321741) (lf 3244315)) (node (lf 53328528777233) (lf 46734412161093) (lf 59930162520101) (lf 3187075))) (node (node (node (lf 1630343) (lf 125356808634426) (lf 1630343) (lf 1630343)) (lf 1035923583082487942) (lf 13758931085) (lf 8523735143)) (node (lf 11879456905) (lf 3154468903) (lf 47834259308566) (lf 69827243532351)) (node (lf 10404369013426501156891) (lf 1126004372998078618) (lf 105785658228184424664121374) (lf 3195179)) (node (lf 123708011454621) (lf 117111747289221) (lf 1062977070777794724) (lf 15436144742))) (node (node (node (lf 110512261111941) (lf 14228676692) (lf 110512261111941) (lf 110512261111941)) (lf 128105521160329) (lf 5436448785) (lf 7382859824)) (node (lf 945853788618670227) (lf 8781505959783715651750) (lf 123709622509721) (lf 17249059008)) (node (lf 51131384602653) (lf 69823216705583) (lf 53332690051153) (lf 3342661)) (node (lf 11476967587) (lf 44535120453701) (lf 9076843046387410583718) (lf 139648178307096))) (node (node (node (lf 95118293049477) (lf 14362001487) (lf 95118293049477) (lf 95118293049477)) (lf 129204227498147) (lf 5839151123) (lf 1859795)) (node (lf 2080579607) (lf 106114751733905) (lf 6376087579) (lf 3326217)) (node (lf 6375596055) (lf 141300197744817) (lf 1859683) (lf 3277149)) (node (lf 55528088969221) (lf 8560262142083443769540) (lf 7449960491) (lf 102265856147496))))))
set_option maxRecDepth 524288 in
private def p2477327 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe43d289690f452a8618e8392953f251405382f5071d2a7607889ee95370d5c4634a998d4a24fc19e4a9788660ebc3ad87590f421e7c37d86e3000a2a56111824d049e0bbc02a4a9381ce03dc18481ef14ee001421986f5075e1d5c3af4a918d4a10a2545c39d0b7d28fe5458a3f151f0c3c251849d0b462a3633586b095171ae453b85a3061528fe1848497147e126c355859d0cdd125e33684970b512a2608584ce949708845254a878c1e16fa542c2110b1e16ea2dcc2110b1e16e2541c0fb02552a0631b86c494ff0d5c4d44a7d840607dc4084a7b8cf61b3a493c2ff124d29e61e68a728daf018406346d58dae19c436a4a778d6a29d6335849a94e711dc25f4a7192721ffa534c35114d129be230866694db08dc32685da94d70d4446d4a698c461ae2533c6910d6929963d580a694c703ec29684ce94c3182c14449df8746277a52fc20904fa0aaa52ec27d03d1296e104820f14b3006452bc14902d1295623e852f0975294e34886c694a301e40da816e949f1a543498414949b1e7c37180048ebb1e743ae4a4b86ae0c52524c2b90cbd291e07880f5034529160808124948711843324a418a36199c230842d0ecd1bf63ce86fc947f146c50f86b90d620c244d84a3d895a12bc24284f094771a5c51cc5230d6928de3b88414946b07f41294a338cea129a518c48509b212a2517c4e3095d28b623183ea92730d2449c4a2b8cfe178a514c0f10251289e094830f008207ac1304a2581f6048a511c067080928862c385891189287e28d849c943b19ac24e4a1b81fe03f44654a1983fa0c3a50bc349061927961d189e4942b0144509c46107d9284630d89e0941f1a943538428941b040418b4a0b86d6051419d4a09837624b2503c3cd0b99281617e82f5014d280e25c83ea8e8b0bc43a2809294030d1c18649ff8e0e024a4fec5810b9127ee18e885693f310f425649f7831e05624fac083056527ce28e849c93e319b42d349ef88ee12724f6c43f0b7927ae230856c93d31dac20a49e788ee126a4f2c5810b49278e2b0812293c30e8c2d549df8b5219b424f49dd8746128a4edc19d13ad27661ce84a293af014409449d585f20ad24e9c1eb061d27462f385b6939f020c0b749cd81e2127a4e5c347139303d418649c781e20c3a4e2c26d0659270e17083888eff0ef42de476d8efe1bc620a86f10ed9270604182b4937f08941ac8314937b08a42e649bb8cf626e61d984d9094d26de16981e5051526d6028812493670eec2dd49b18cd2169a4d7c34511b5262e2c785e7131526b623083ea9357163c34583d50bca177a4d4c2290629269e2f38262934b1a444a649a3845209324d0c229049d087e078831084330864005821e933f0d44185499d8e161e5c3a8499b8c361aca4ccc0c3014d265e00280f90dc61e7c3874995842a083400c4993890e12b24c8c58f076e17942dd498f84260f0c2dd498d83d60c2a4c5c20b0b6d017602e83b908090b4606182d1014d1d9e358866b0d2a1a4c24e849b082a03dc1d787670f3e1d62372c6e50ece10524c4c66f092616924c3c5810b4d2616233866693070f6c2f483d693030cfc28386d892ff1a44359497d8c0a194c16e82d7067925ee1ca839b0b7925e62fa85fb0b4925de0c785070aad25d623b84bc92e70fa405783e492e30a8413c816f036a06a4053496f81e20c324b6c69d064d25ae1ae831692d313a4203495784f2255a4b3c3b70b69259631f865c92c70f5426a49618ed210521e4c85d0791257e0a2819492bb0dcc1ba80a692b71a8c36e49598a8e1a243694957828a029a4aac51b0945254e13e834292a312142544407837204b21e4c4070bd60f224a7c4150def1bdc3b8492d86d224b24a6c5330d8d24f619f8343031224f24a5c2f3014d252633f84a8928f06dc0dc8850928b0dbc1b880a6928709a40ee826a9283146c2b6493f860a0c0c00c493d85aa029a200c50d08510f2620b844f08a20f24200493b87aa1a2c26849398d2e1ad249bc671067d24d61db85ba92670824179823304c924c600c8395072e1012497c2ab055a1104042492d86d6029a495c2cf0312029a203c44f08a2101a494c3b7123616ea493c2f7014d24961b6833e924716042d44921890e12a248fc01f061d24760e2812c923719fc255471d8f421c7248cc2f9122f08442f582648e7f1e8439f4915863a0be4130485f90be0062489c7b710fa029a488c477093d243e24480de921b20c43d580189217214c0e288a29213063c0ab490786ba1b1a482c6410c72240e04984150e0e24063d0876891ff121447ec39d095523ee33f84a50b7523e624284d091ef01bc15a48f5826e0ca2479c58f0bce176a478c18b01ae043a477c485099d23b611485ca91d7121426548e98c1e1aca473c48909512396020812691c7024c02b87050f3e1be2470c76511bf024c37b870c91bb148c2b448db83ee0c2a46cc35111af080c18548d583ca0902469c39d093d23460fe830a919f11dc33748cd891e1a12465c00501261b9c3d0870691930014376c6ed0dd5231e07d8316918b001420a88c38dd623063ce876a917f1a5c35947458e0a1e7c3a248bd8d3e1a8421448bb837a06b405348b9837e0e3a45bc42500311ba638386e90dce088c00248b5820212fa459c22f0c82172a458c45d0a4215b2289c5130a5e15a2457c3b7094d) (ReplayFast.packedGroup 6 0x1eb4425884506660b3c50780a700f2030c0b7433386ae1f2c199819701e20c54514830f0442091c513880086671f2c1ab80f10f5a212c4248845141a0c5418b830f01fe03f40f58b2d010601e44ae88570d221b14529852d0666146c39c43338d6212743078475055a0cc4199828108011ce616381d10a2a149429e87830f021e743d086eb0e721da4002841503f6191411842cb82b6280c165882f109218061a48697061a24e424a86010cdd0b2e422884b0f5a25c4548884902de065c4a380c30352146c05382cb067605244a08a3f13d611744298767132a183c1594a9181060a7403f8a908c03285c07380f706920c2c0ea80050dd61e7438f86f50eae1dc434b85150a4a2b8c20a835b0c0204f41964971909225c4597882e966303ec1108318965f0d2434b8939061a266c28a852501ee039c24a866f0d660c2c0ea8a210c262abe002858d0dea1d5c3c849718f5a212c4228971128e06d40d4851b014e09e419d816502920aac4ca8a3f10a50a8613e833c821304245288aaf010601fc1508a90955f2abc0b549718f5a212c4228a5112e2255c041810912ae2a6603f82a3152324fc19d833d029a2a424abc16b12ae0aaa084c2b500f204224b8c16902de25c40a6808300fe2a642144b258d4a0cf2084c2b5055a270403f827904fa0a0449f80a7003210a40a28109091e037a501ca0306ae056c5928b29105d2cae13f81e8965324e428a8ae2964f146c49c4b25859e1eb44258845141e2c9a588c62d0c5610a2507c189031a05ac041829d00fe24fc507834295c70d2434b8317064e0ca450b830b03a603440bc80f70ddb04f400286ed0e3d280e5718a0316212bde4f7810301ee0012571c35710920a3428a85251652280e50187ad109629444ae86de94072c945888b2506ae1eb44258a03032e2cbc4a34a03964a2b8c40083570f5a212c4248b2b062a0c5c528895d10ae299c529852d0aee13a426f8847109e280c1248af696572c94571880106ae1eb4425884910a226a418a8a5110aa08844ae88570d22294c36285310a6614dc358884f0bea188432a861b15fe15b442980f70e4a26ac4234b2586ae212414685150a4a2c94594c82f16520c52592c51b128e2144571880106ae1eb44258315062e29444ae885714a614b42bb857909d2137c22b8847109e12e450183e5048e12641874ae396562b8c2ae8b2516212b8e59583570f5a212c4288939105e2b8c0cb8b2f836a15b44ae88570d221b1432a86b095c70d5c428831504422cac49c882f0f5a212c422849114b62cb403c807f12ba215c3488a530d8a14cc358863f109e183c30d885510a6179c4d58ae2965b05ac19882aa96570d5c424828d0a361454292831516522c944174b298d2e0d24193830b0d66074c15f85f904e6105437b8742964b251c42883570f5a212c592852d0326294c42b8373164f29440534b258aee15e42748a5102de020c2394a038a5a15dc2bc84df08ae280c4274b238d26184c3584a65906e2992590c44511221f4c40480f116272c4c58c457b83fa15ea58fcb1910d12c76033813496371a94140833c96331a443584b178c361ac2569cad301e20c341a488350ffe2c5650f866b0d622c4e310861315fd2c4649c882e961f016c0954b0d84fa0062585c5e707b2132a57cc0050dea1d5c3b88791082a163423c866e86831a441ab892d15f20c5c18a86c5015203c4163830f0682128a584c353160f0d243f24b0586da1b52581c0f1142d2c0626f812c95ff0c3c24e81fb03de11ec23c88c495fb2bdc17382ef0cae1b0c57dc53b0a72240a57cc69106ae24b418b86c514a602a4321817f01261c3438487570f3a1dc438c841508f214e424e80e7020d2bde23b89e713de0e94073830904a6093402783e1044a12fc08286e98dd2024a57ac49709352bce1c4839315e30db436e4aef8b2616f2576c3cb135a013c56f47238e46024a4a7c0e701ee07bc18480050d6a29dc37a86950d260e7c4a7472581ce1ac435a8613061210543b587690f3a1e843758725000a291c111804f049d2bae3dc852d09992ba62c7868b0bc52b9e11181da95cb18dc2f14ae393820f142df4ae1844a286a56fc09303461c8e382879f0e452b765528add0f861fb43f080f1061e12740fd81ef0cd611ec23c80050d621bd43098621129d2b7655287c301e20c3c24e84a303d619ac1ce86b10c1e186c56a87f695b71a44187849d09461ac401481ef08f611e431088c495b327bc4404ad792721f2442180f10d220c3c25186b103d60e74307861b107e2b562f585be95a724e43e44ad18c921b42567c6db15452b3607d838915970d5c18b4ac988ae25ee31b86648af725ec43244d388a6113c2bd44cd899a19d42694ac793ce27bc07b80e706122a5a562c35314cd1cbe10387370f421cba561c68b07aa134a560c0f109392afe125830e957b03ec0964abb845226a418c824f020a0d9c02a86fd0e9d2ae617382ef133b0d9c4ce80928e171e5c3854ab7862612fa549c30915261ae2558c46705de1992556c357156224e441e8aab062a28fc5568221135620fa55ac32107110d060e8802914350cee1a0867d06752ace0fe8828956324e43ff89a910812abe4ab82b0955b20f4421853310752aae1ab8a530f8224b44214aa981e21f0a553c357071d2a961a989c895470db41c749698076)) (q (ReplayFast.packedGroup 6 0x1e443c687570f3a1bd43b58af70757149420a437988a6113c11e85750af213a443686db11221a4426f888110ba0c7452d838906ae0c5418b8a530d8a088425c863f04c6098444685e7008222241d183e8847b21742298455110a2bcc18e8809147e222411e838f0dba256c36c867702de05a419e807f02922c3211ec45108aa0d5c1b6831513522244110888d14a62ba42998880821318fc36240dd85960de41c78389063a08f436d81090756056c3b380dd12af0d7459440dd82b61c9452887670af61a4408b8831106a2b8c1878b3b01ee039c2cd816f02d2020c03f8b4112ae029c18582ad056e265438680d701ba1ac4310861315ce2b1c54b88331076126c274893b0cda210431f88ec95cf20d41ee8afd00d62c0441d4ae3906207ac0fe82b513820ab441f89e180fe05a44abcb41166e029a1d5c60f14a20eac55688308757183c0ad83ab01ee039c0b487250ece2c644bf857b06920c2441a8b3b0e1a2c4415b8147014d1d9e447860110851c963ff8807165d0eae3078a17061e1ffc42181fb03de07f458c883f0a2a1494588857b02d2141c0a383ab056e029a2bdc365062e05fc52943ab906a2aec22b857509d2137c41989e11075042614683230ece0424006801710d2200c52883ab02d205140538279055a086c2cd869110061c941b282b7061e039c07b885b022e0c2c38686b10c42184c2bd8a97093619b423c84150ed61dc43ce87570dd61d0c002827515cd15ee401885b001a10641ee8afd08e601ac43084df0aea04b429680fb0d8615ec18c470d8d22145429286af092a2aec386866e8ecf183c5288767163e149428a860f0ece216c43488030d2225fc4ab80f701ce0c2424a816f02d219bc1518145014e0adc392836515761c362c5809305de02bc129458b8e1a1c243ab879d0ee21bac20a858b0009255e3b3886910b6108c1cb83990c1e0c3c0f581fb03de255c151833b028a029c15b872506ca2aec22b8ae30aea14b42ad86c30c6e18fc16f886704421a2c18c80fb09a12b8e42d84e909be216443089e188ee27844884abb8cba199c31d82ef1205278623283df012612fc3848103119122f620a858d0ed61e743c6423d85960de41c4831d02b608f455d8ae313c229445938831147e20fc0b78169010601fc45e8b41014e2cdc1568995029610a42c8864b0c192d060a38143085200644ca8b3f84fe0ab259bc27b04ee10a40a58018947f146c51f4abb8c1e2aec556883c9577183c28d8b35127219ac41888350ffe28fc50f849b107e03dc0738a41162205bc0b482e705de052c03f8019039e001437a86e70eae1e843b88707149e024c22e8941084b05dc2b3423d85960de41c4831d071e045c1918ae30d761a8c212810907360e541cc8017072e218c401851b14a228fc1d58865061e03dc0b48145014e0adc13c833d0cee16d459b83dd0bca08f443382df04521b2c18c824d01f60bbc26a8abb10c11096528876710c6200c28d8419084a18bc00b83950736183c3518b350cd205bc0b482a30552051419e80a70cee16ec59b85e5047a219c16f8b3d845218dc2e54b3790b217bc230864d0ace14b436c4b358a361ac2571c2cb06f2233e36e838e8e4b0c54362857b844218dc16f43ab83d615ea1bcc2cb06ae1c941bc869706922bfa1bccae314a225141bc83ab06ae045c42187ff0d220c5418b89a915561b14111817f0c762cd418780f701ce2cec002859b0dea1b9c3ab87a10f221c5c2c688cf020d2cd60f582ad05aa2cd257fc8f502d10eae2ae837914a2251457183570c1e2ab442188350ffe1a440b7806f163214542928315062e26a455586c5044a088c0bf863b082a1dac3b4879d0f421bac3c687070f02024c29e82ef08ee040c333866f000a02bc2c680f7075607ec0154aad8d2e0d24359472585960de4528894515c6056c39289e19106180441e472586ae0b2c28d8939108620d43ff869116322aac36285310a6e17d455688330c4227ac57f86f781ee1c921bcca51128a2b8c1ab831d0dee27840b48137031a0de416a82ad03d6084459b8b3b908620fc30d8b39963212642d549e195c629444a2831d0dee2cd416a89d305591bde0b783570c1e0aa437b8169026e06341bc82d904c6098403389e1166f1a5c1a4832893c3210c41986910d8a25fc31f8309108227842f3883e8def1bdc59ac0a7031a05a2599c22106291bde1218357056e285c4218835061e0c5434886c51632074431d863f0a2a149411884150dee1cf2596c55d0db92b8e528892c92571a5c56a40c3818624aa12bc25702552b5628d86b49533164c0f44a9192de1f2a546c3490666299a200c4010ecf1d9c0b74a2780f205ba507c0290dc7001410386e30f3e1cb2199c5250a2a0d2418680f701ce12541a486970cde1acc18581d50bee2312165c2cb154a1f9a180c35306190b2e424815b05960c7c1808601105d0c063e587ad109621141998a0f152205bc0618197108a212c3d68a9101e20c3c0f58a27056609e445d830110a2146c50f856d094619ac230839d162e211c56a8852944f030c3d6884b108a0a7c19d8185029a029c58882f310a607f44004a0f8f9603c43d6884b108a0c3c0f584010c1e1d9c155816f04f222ec4288a038a3625c65468a1e8ecf020c54c4401855a270415a827d050201fc00c8429127e0524353833e8667) (ReplayFast.packedGroup 6 0xf6e1cb83da87af0e5c1eb43d9872e0f62088c03b02211ce616b8a608e0f114c4bb46f7807623c2037c453089e01ba165c94505950d0650b883516260c3434886af0e72197a165c6db0a961b545648578805700ac16583408dcf16042e5460189aa22022bdca1d0d69100636d839087571b6c2a3857686832c244e487ed0c021f92165c02b05962a943f742cb80561b9c1658aa50fda1f0c078830f0dee0d0419087e1071207ec0f78357125a0c5418b80a915c10d06552802b0ff615ec34882cb0dce1f0c078830f03d61fb414683ab163212742518b170c1e1884309847708f20e743fb8341082a16fc1c787690bce1b743d087f90aba1e0431f853d0d850eae121857b01e20c3c1868aa50fda146c357840106c6090c34887ed1312256c3fb86370c7618fc36083ab0ff21da42f3858f0f421c1c04989e10fd61c343f9876b8d160f542ec470d88ee040425e46f7954a1f0c078830f03d61fa42488aa306da1b6c1c487f50642146c50f8add094611d4335847709e61fac1ce8b17166a1fcc23087f70c1e1a242b385bf0a5a2c2a373c02b05961b9c37b46eb87aa288a373c691022e0c8c1468aa50fda15ec49987e10dce03dc073870d14ce2c6418486210c26186c41886eb06c619bc24d8a9715fa1dac1148223155d1c3607380f70fda1c34185897f0ee307bc309800511860eaa386c0e701ee0c2438682e7044a0932373c57b154a1fb43b3830d061e1fd458981ef03f61fb434885150a4a1abc46083631576115c37380050ee21ce631d863f0e711dc6361865f0a5a09142ba831909be040c3f946e78dea1b9c3ab87a10ee21c1c1d580930c760bbc32f48c18d221b144d4863b0e731ce446083aa92670c741c48357125a1e6e18b806115051dae18c824d049e041c056871b0e171c2c04946f780561bda3a1caa50fe91bde165811706460a3455287ed0ff62a8c1b686a30db60e243fa831d0a361f8451f876701ee039c37b87430d560c2c4a78a928e87146c335849b14820b9c3a18ab9030205d42b447438d260c544d48223000a1bd43ab87710f36293c323845d0cb91bde55287ed0ece039c07b8a3f0a361fec35a86b10612188430988310dd6126c54b846113d6159c0ba86f70a5a14bc3f98ab90d12199431b86d88dd719b423c84150ed61dc43ce87570dd61d0c002822303b60b0413a4831862a26a41118af88ecf146c58a43ab8a2a0eaa39cc78d0dd60c3c0fd81ef03fa00142c6837988f619ba06ec51b15a500ae01582cb02b60374229844f088a1f4c0788601106e0c3c1bc88850af21b6c44886910af61d9c1908b2107120d5c5068315062e294c36280fd0e711d9e06e802b0fa60b2c078815b088a180441b830f06f22214229844f0af21b6c448857b03d62174121840106ae05bc03f876704fa29623b3c85d127e1f4c228845306760cf40a488f10cf219ec338801909aa07a444082210e4b040418c437983d6217450f866b166a183c15682b504fa01fc52c423d8ce616f206ec0dd06f2157401582cb02b608f4190839307121b6c1ab87670e4a2ca434886c50c76294c225857b062e0c543e480f1141a03f4187873915b508f606e837900560b2c11e82cb071e1b6c0ad876712ae056c165838f0db61d9c2bd82430aba00ac41a87c901e20c3418781eb02de10041b189950c7618fc42088311266186c357883f0946179c545493381e20c3c0f588350af61a4458c85150a4a10543b487a10e0e024c4f088330bd224cc2c785b690631574121857b106a1f24078830f08020d8c03f80790d22183c58c85150a4a10543b487a10e0e024c4f08833106224ce4c4883e906317a441889331621289e11b82de9313262433685a113992786232804d0cce02c45144995906a1a44121855d051a1b0c4ad86210c261abc24e89ef08f2240629e841512021e02499c7c902d220c40a581470032029c4998235008226ac0928101107510060788691062a0c5c3628a53141a074407e82c70c7e08c439c873709461e8401483fb8dce001211ec40106ae056c11e837d02de020c03c83150ece0884529852d0aee15e423983f907f6245c13281eb061e0c2c1a48b3a847b0d5c2ae815b02de01e403f876716521a44362844d0af6294c18a8221062e1f240788a0d01fa0c3c39c81eb15ae01a413040dd86f200ac16580dd071e0e2436d832104860b2c01580dd051a08f442d87cd10d203c42bd816f02d20c3c03c814503d6029c15b8279055a183c4ad86370c7e0b7c11b886692b7197c32e858b816a1d121bcc02b05960de42c588310f9220f4078851b061e287c25181eb0cd62cd430785a313820ad4156883f00f227822c5cb27066724e444183328803289c4a2437981ba0e24190823d10c61f3428d80f102de05a44e3849d00f205140f580a704f219ac156860f166908f652d840081bb289c496402b859600ac06e406f8aea2212015c44502b600ac30088368057111442e844f08a608f42bc85750db613a426f889110da220434884770af619bc1bc880912b60d8c0b7816900de01fc0a4893f003209f4015858b055a07ac4ca8a111111162e2bf860f05522c640f485150a4a088455d831908ca040c2c58092805703dc0fd8049074a00aa4adc80908ee1a44337857f08a2111422a8315062e26a452986c50442088c44685390c7617742f8859b0b1a))) (q (q (ReplayFast.packedGroup 6 0x2c0c43d832f06921a5c4d78a17061624e435980e101da07bc21a800511921d044f484fb065a0ca41608272865f0d2434b86130d6505ee1ae832e827b0cb4193817b02792efe23c849a977b066c07f812696df0b9c5b74bbb83aa19ba5dcc63b0d891db63b6852a976f01441f54bb58a4a2ece31086b0976302cc3334baf888e112c2b34bad8236093a5d5c35d06292ea6223844d0cb92e062c28b80974f183c35789d90b792e962c785e50b6d2e8e40f89029743221c4814b9f86ba1b124b1c68b12c52e76111824c97370c545648316953f03fc0918175062d0b2e1658a9e973301fc01b4b9784a607441284b95833a048a5c9c083088518f631e865e972303fc1ad8316971f1e4c3234b8d8c3a18442d18a370dea11ec071849e971703a4186485b90fa216a5c4c39d0b792e1e170838e970b0bac40c4b8386ca0d8c4ff4b8183e2169a5bfc17d0245067e0cf856c965f199c597846713fd2df6126801f04a12dee028824e96f3143c2b44b77888e11343324b7587320e6c342493392660eba5b9c447089615aa5b8c43309452dbe112825096db117428c856696d32da429e4b6b86ba0ca25a1c68b0bca2d0a5b4c47909ee12725b3c4790a1e14c42804b65812627fc3ac83fb08f6127424f8431075d2d8e0ba81770d8d1c8e39181a696c3113422586c296a31a7429b8b50965f199c32f845d165d2d7e32186c496b720245ad4b5d8c3a27a25adc00d002e00543c74b598a5a2d5e31f86c296ab18442c185a696a711e4287849c96a30d84363485b801a216a5a7c19b02452c064258b00969b178c44649f388ee27ca570c00d15c12ace0fb8ab296772cec3684b4b879618dc2ec49f381d627ca5a4c69d12992d1e34e8108968b17642ef82db0ca52d0e1ea858f1356176416d8653047618140ee85b69683039c07b88c4967718dc32f4b3788c6116458d4b2f8c761df2594c3cb07c92c96379876307a12c8611485810b992b8e0068ae2963f115c3334b1b8a6214dc4814b17809606840944b1580a2094a515ca2b09a92c4e09481230096286a588c045049d2c3623d80fd01a92b9e0068ae6961711ec24e4b01802e005400687b695fb089418a4af988ba240a57bc52d079613322ffc5ff15e700143a0827295cf005400b878c95c7005c00a890c95c3005c00a879c95bb01444d6485b802e216a564c22515912b6e3c2853c95af1c7c09e4ad38202213a564c22314352b1e175866683db088c0f6824e952f112447083d2952716ec2db843d07892a2e34386490bb12a0e0c580d7022929b603c82aa94c319ec2544a5b84420c6407d8259825a09640974a598c92165430648cb8eae232a527c2f9063a0e22520c3c3006a18bc15a4a2384fa2c9400b49e1860a2c6c00a49958d4e14324c4c33106fe0ac24c1c6a702a6150c2864981899a133c34583d892fb16443424977860a0c0c211496193f20ac44adc43f09590ff6353885d067d01b61e185bf0b7a00dc33f806d07fa12aa4abc6a30679253e02c80c6924b1a8c492493f85ea0bf443449378cee24da499c5850cdd23c630d881090d324b405381450675219e35c86b30a2e14a434989e890cb0c0c1a148638cf612aa430c1350256136c08a485f8d0612b22f0c7e103fa1fda2eec5dd0ce6178242ec1530845216e00a87a490b30d5c1b689a511212116341830310630e54256481b84f209f43c380a6900700cc04247e9949a232439689e90c4e081a3ddc84b05020034425827d050200543db40198f7600623e6c7a30f991ede3d687e88f4b1edc42f47a18f721e823cfc7bf0f3d1e763d2879c8f2f1ef43cb47918f821e423c7c7a70f1d1e363d4878c8f171ec43c547af88a220c2214c7b508511d5e3d98756872f00fc1cb4769807a1da21edc45107b50f5e22883d687b311441ec47878f6a1e1a1e9c44907a50f4622483d0879f11241e744298f5e10a200bc017085100360068428802b0054214401990c600623e6c7cd00311fa642280188f43218400c479f90ce00623cec7e900311e5e43280188f2321a400c478f900600623c6c81b00311e2e42c80188f0f217400c475790b60062211c42300310e5e1cb801887330e6400c4419883200621cac39500310e6e1cd80188deb1d5c37a47558eae1d523a5c7570e951cf63ab873c8e6b1d5c39a472b8eae1caa390c7570e411c563ab87148dff1d5c37f44158f0e1052002c78700091bbe3cb86ee8ef31e743bc44838f3a120a398c79d0e611c663ce87188e271e7438947638f3a1d8a3b7c7a10edd1df63d0896087f71e841fd477b8f421df23adc7a10eb51c463d0871081271e7c049458d8f1e16323bcc78d0b191dde3c8858c8edf1e2c2c644838eee120a384c77b09051c163bc8482882b1dbc20a40938e0a024a379c7090125001637980048ddf1bbc00246f58dea001246ac45512f9230e353898091831a1c53645b98bce16e202ec4e700b920c61cb89828c8f113432345418896150229ec44b0a7914fe225853e88d3111c23442d188aa0b421e2c395078901ae01c806a80d300e4034406d807201b2239c44f08e511c62278470822b00ec08a410f8076043a089c03b02251da616988d4847f00f411f465188aa194211dc03d0475090601e82408aaf114c2ab43c7872a0f1a327c4550c9d194e22a86528ab7114c2ad455588a615522acc4530ab1) (ReplayFast.packedGroup 6 0x1ae2688c051024d343e0fd81ef1191343631685bc94bb0c0c2cb820914b9342e0a6816c9a1305344ca4d078cfe16d2682c31d00c204aa62bc04b18ad29061df8a409a0701345164b0d81c62c321fec00f07f93406351869f0d422b8a67fc03d007e17725bbc45108aa177231ac51b14cd18c6318841d0c692d7e5b08b5e95772ea455d490596ee24125f8c66d17e131de5b98c76948300cc5204b3788962cda618c44d18612be62238af89883112c6204afb88962bea58dc44b16352f9e2258be699fb1fb44814a238606288a64cc5e7193133ee1a68a3a99f30b9c6134c698bca31a2422c30510892cfe3158b3e87fb1a9c1fe4cc18bd6330265dc5eb19752d9e34d8b66930712344c14ceb89ca33aa52cc69f14b12a2e2ca8a8a95cf20845734ae3906e2b8a2eac03d0ba9200e21f88028f5f00fc3d743db807e0f6a1ecc03f07b12cfe1068b3e99ef19c433982d505ba183267ac16f02d201fc0a4879099e709e419e4cf18ce62a4a677c28106852e560808b9499db11841f24ceb8cea12a2659c43908e50ff60a983050026002421383fd19660d0a674c3cd181f303c25f4ce78ce616da1f9c4d507e6133a5f3c5330a622f9a672c5eb0b692fde2f38bf699c7183c32e4ce1873a0f92469c57f0cda234c2dd45a383ea168a1ebc03f07ad337e05f806904cd33761c5838d05ee31aa64bc63f192d336e2cb82350bb533661ce85ba99af05240b64cd58b02281a669cb8d1889334623183ec999f0e841d388c4999b1a443614ccb805e0982664c61f0406261a662c3c31989331e107826a998b263c661c67f0959330602f83bb080532fe311897e997b186c32f4cbb80be32e6109826a996f1a440844cb58e721b625a3c35d168d32ce16a82889963186c4c34caf970627fc29b86c6995b1a445ed86570d6132ae30d8b349953176c1f985e2994f139c2574ca581da011c0944ca38a8a1a8436945d58baa0f62650c52713dd327e3ec8895101e2fec45140bf84c602fc1334c9d81ea03a43ea4c9b8d2228e264cc58f0426082c1cb85de95c31fbc5704c97879a14cc2e486690d8526660c28998992b146c50f8a1d0cd62e9c56a4a7b85aa0b640f449ed88a2114c22a868914f61352220c44113d9324e00b8015001a10a41838b7498ab315418c4a1d943a1ac2648c1fd01c20c3a5c6c6930c2e1aca24fc49f0cda16922d1c5a3171a11e424f4c8f84420982646c4610acd2f1e2c18bc69917148c1a9861b0d7132261a98b8a990f1a444cd4c7b8d0e31ea642c83506a631fc0fa8205061a039446488670c4e185c4f48c478a2e311a641ca4d0eb20eb2640c35312fd31fe1a9830a98fb0d4c4684c7b8c9a0dbc3684c79826a061c0984c77857615b42b480b503021bca63ac0e5119131ce15e82b90b9531c6072830c98df07d44644c6d83fa16aa635c1bb0356029a634c58f13562f5c3b54c67815a02bc3334aa1836e2a82632c57f0b79318e01083b098c302bc055856a98bf2f2425d4c5d8d2618643594c5b88c220ca04cc09900d13166080812702ea283262bc1a1024d1ba611286e898ab091c0924c538322043a628c51b0ad107c630b81f1118929e60808a78989f118c5644c4d824a312e07180ef07f52cce59985de98931444623c6950d69311635a86b3086a310e28889e8988314d42978902987f19a42d24c3d93fe0fec61dc0e10619302630d8c089873308c2d24c3783fa093261ac39d095930ce30986930d6530c6321863b120530be23b8c2d81e2287a615c46112c930a623a8a1e983f307c40b4c278c821992612c3cd07d527f631f89fc984719a43584c2180a208a44d0831903f607bc50d4c1f841a08544864c1d88c215aa60dc1090cd2172260cc3cd0b9d301660285b498271a646094b5d88ee12ea308c61116b9305e24284a6982b18fc08486c90d322c6a609c69b1205304607d84cc981f19b42e44c0d8d361b0a605c3b909552be62338af893b703a44ed4c0983fa261a603c3cb09812d0628785191681301601a83c4980719ac5ed4c0183762ffe17f839297fb08a43924bfb81e228625fcc20d042a22da5fbc58f0bbd2fd607d852d13012fce27384aa8ddf0c6418a86ef02fa1c6c0834bf188ee11ec2e68bef87f61d841e74bed840a0c3a150c30305412fae1828149067d2fa632a83e497cf0f3c3b189e891c3172c2e4822711c20f3a5f2c4e517c71a0c2544be18a8a15da500c0e914012f7e23e847f11892f761d6875b0df52f6e29986c2969712ec5a586c297b3128c5a9839f12052f5e16d823a97ab188c3594b4988ce06844a04a8d8bf619ba482c6670cbe119c22e89048f570d745a443f98af20fe42bb434186b60d64379432f810e05ba165ca8d065e20e43e4896f0f9220bc07888370f560d4440b802b05c20bf406e883d05960d025e9c47b093d1dc61e983ea865f1a5c19787d50fa20d2450b830b12721acc07380f70ee12f460b9817f0ad12f3e16382bd04992f3632386649797160c2d24bc98cda173231ec2e70c792f1e4f4858511912a365468839178e20bc3e480f10f56188c5e44bc78f9220bc07887ab178e0d445e4c0dd102e20f401586db05c20d061a0884296bf1df45c18b5f12052f1e4bf86b91086146c36d883c978b0bbc5c14bc384e2180a5e0c07f02dd2a3619787d50fa21f2c49c851b0fb22a3436d87de865f)) (q (ReplayFast.packedGroup 6 0x288c44081010632088c124865f0cce18ec360842f17be12f2124c2e104920e240cb81269abf1a4422282290c7e2d5c2e5865f0cba13dc2c382ef085e240a616c45308aa352c1ab86d90d121a1c4408bfd11192fc63478bf110420d445ea4bf18fa6105c19c83350d1e090c20f842117e20b846af82ad1096183c359835315c2059455a4bf18646105c68083390cfa19e404d8d610566358c30d88890b6e16f40198803029205943c381cf03d208841288b7d00a221b45d283b707ee223443e806f17e230b26b1c323082e3404448868f088a107c21086b30cbe0d4c31f864315c222340a4807f1a6a1e1c11081cf04a22df40258a1b0631358644886710cf2114421084170c1e18bc32f863f111a34d45a282210bca33741284d5f85c20bac15588209447114422984551445357614f833c9ab702945d285e5041a08ec5bb4d59889e114c0e285789aaf06742b44d5597821e1a6a9cd0f13d135462c281da9a9f114405284550d020c0c11d85e29a9b079411d4d4b997a28344404d4990360d0a6a3c0e90621351610a820d0f0d350615a807f103534f602a86fd0de50c6e114831a99370d4c64d4d3b8f6a028c04d8787103608241564b4d8ce219e42288455044208a45a64d3588a2115433c86710bc53376028886c896f12dc2e64cbd88a2114c22a89a9062a0c5c446822101f6288a656c533129a12f425d831307c2093a269c1c509a531d60fe824e980331d44f44b3981960c621ffc3b707fd2c162298455160928ae07e831894471a2c5154a0b883e108420b81c5036e22142918ae092a706fc2bc494b980224b466e486588c219721bbcb3906ed193e44b80f10fb50dde432841d002209f41bb83031296255c3278d4104fa0ddc008893f0556077416f8c6b02dd252e008837712a6282c51180c3195a252c0a2816a995b254c4004a2394be2002505c95304fa0ddc19d81451415254e008800b12a609f41bb8d391a75282e4a5880090cb0ddc13e80110016254c00b8865028a252c69c8a231022200449f8a0b0556204c0f58cb094470044005895304fa0ddc69c8a23167234ea511c0110016254c1bb8d411445327e0fe88a8979f04741284b3994160044005895304fa0ddc69c8c9f1a7a282c4b080110016254c13e83771a720c0c429884d179e0b8459c802b061e215c07886a30f960cf40da895c979f0044005895304fa0ddc69c8a0b10a6327c4b0884d0b82073c30d8b39061e03dc073865f07f62d545e78b8e9673186c59c830e993f282c52e8800944b17c42ef4a0b86ee05bc008800b12a609f449f8a5d06ee34e44b082b10c1e34d41818a0b12ae073c0cb81bf036e31ac2ab836905be0a8451186370cf61a3c2158cad193e0ac43078cbd055607ac158860f144a2cd43ea4a25966a226c44b8b3510f62c642888a2501da038437a8b55146d28964eb886f144a258a656cc9f195a2cd444b4cbd966a202a656cd450fbe1f5c3ea851b195a32f26a2cd4511362f6c4494d4581e2280a6a1cbfb0fb129b635286a30ca5298e53186c69413039c1fd49f9918e04aa3b9c3fb0ee611a24b0c0110016254c13e83771a72282452e8a6d060627e4168859712c207a40f582b10c1e0d5c2e0849102b6350c3488b1914a62d8436286430c76350427b82b10c1e214c6368431061e1df44f4876d004e1d843ae89a516360eb41e98a2c9a87282452e837714da0044181827d0016254c69c82d10b2e25840f481eb13f20ac430783570922073c0ad8d4110ae2574054885310920c3c18b8c6d0196009c5cd89969a8324b469fc1bb02dd27e616883770022030c0b74961941229741bb8a6d0022002c4a9827d1a7208840ee82ab05c224fc61b885285a30ddc008800b12a609f41508a230cf60b440ee89f905650b46008800b12a609f41bb8d391412165c51182a10cf629744b0833b028a05bc338867b05a2176c53084ad07ee17c21bbc0110016254c04183771445297611a8a5c94db004413e8d3f06060044005895304fa34e440888070922073c15882ab0c1e07ac6a0880114da16ac5aa8431061e009c0b781bf036e203c3e2851101c2333c6414d4192ae200269fc93f1001252e0088a5f05f6252a504c27d14120a8433c80110016254c511877f010619ec4fc84ad12c20acc1ce893f03d634dc4294a0986ee28240b74d3d83fa214a536c6b10cd21a442d388aa94130044005895304fa0ddc69c80c314da28244008d3b90aa30244294d39841a3444159477f841a18b43bf4d118c5634e253dc1011a210dde13e80110016254c181808300f2005c496895d0b322194352818d06ee29ec16e82a90c1929b613e80110016254c181820914be29b404180170b32219453d818d014d34e631680169a6f186c2d54d3583ba079411c8a6d10d128b60278a2c9a6708a41e689a90b9a173c33686c1097534c60b4816d0172021a4a9c14d0d4e25dc4a945a381e22fb42d1830e81c7038c5854d2f8caa190c2b6856703422c6a696c69b0a621b0c32a85669a570d2c359495786da255a694c3690675349e23b8533097510e621c84ae9a4b0f0c42f4d2391923112690c351065a0c2c14886b29a3f1b1c16486c29a3b0da4142833c90cb1a944324d1b84f20aaa68cc6a7029a0cfa03ac1bb00ea05ba544c48d1511345e2998bdb0ad215ac31d851115f134563138d138a3e) (ReplayFast.packedGroup 6 0x48c44280ff166a2d245a9861316bd01b6348884b101201b4222887d117222042c5888918020c743e98c6509ae1364442886d08c21e1c446863f12ca2d5c08486650c46188430985370a620d8c3a289e9009a06843ae83ed194a0ec2632c48508a2114c26684cb01f61bdc4b58317106e30b61ab8936980322e44408485095222e4440858b111230b4345888d0d2204241ab863f1096135c26c888510da11846008664985b1214425880908a20294051809b0842114c47584d509b6136407d86f7021e0024009806912d60c5c18c8bc5106e0d5c110833b04c20be41444c0185c20e2a5a6c7871119162e30d88b911021214348884b101201b422286b306a20d4c1a488210fde20dc17c8aa1169a223431f85810212197432f88b306ca162a5a6c4510146114c34584d501f61bdc0878317063203641ab82211a6a0cfa45cc691109620245a6888d0f0e22244cd835106a620843f782f915421f4c080831706ae0d941b1838f1172065c68b88848f0f1a44404845108aa163c2f385d9131e2ddc3388221046a1e1c5e28ce70c1e1acc1a98349062a1fbc41b835717d52f1640481eb0422267c4104b4d968a21b431f8691089e114c5ed888509c615ca5a2c63f0d22288e1e68ce90b9e0c4c084480980da2022505c06904c1180605583ec88bf0f3425d441f8c421ae2036c84b00da20dc34b841e80db288c03687b508a2028c04d845514d62084505860106ae0db44d48315197a0c5c448888d1102041434886c70d8a040c29c84b50c7619bc2bf845f0442178c00d86771a91117e111844511921bd437489e905de1ddc313845f0ccd1806191806d04861144229833f126e1a0c6a78859111a2244114863f0d220c6436185cf01f612e43004a0b80da090c22880a508a6115433c867b0ce21a3c5a686a306320c5444880fb06ae135419d88811a9a178c446863f16ae12e42e7441f869201b4222841f0842105c35986210c26285c185893903de07ec5a28ae102d2282c0df87d3110a03846914b45888a311c6004a23819201b4222841f0842105c511834906a62b8c570884b060a24944488691168a222430d81fd18da2e043588b55086205a418781bf004e22144648c42968b108420f841714460d24571830500da212c492889106a62b840648bc516321884616887d02d206dc3e980f1168930b6210841f082e288c1a48ae3060a01b448780fb062e0c641ab8b4d067d2f16210841f082e288c1a48ae3060a212c1a98ae100da05a40cb8a0b037e1f4c442851b10fa122448784ad01f60edc66e8126968b111458c89c7093a184c687847913d1288e5a286211096288c0368305124a22443488bc501922fc6687830a978b30cc0368445083e108420b89e9188a311c4428ae1037e05a2511cb450c4230cc0648445106e1a5c35a8a23061613ec6a94b4580da107c21084170d6625fc34b889115c60c14492884a847f188429486b880db01b411f48598842107c20b8ae308a61154680836d0db108fe051841f02ae032420b842115c211141a98c33188e0c2c68788670c4227a2036c421083e105c5a28ae300da1ed4228844f08a611545358821047e0d5c4d48315062e32f44468221109622040db836d10b2224444286910d8e12d4337857f0bc633ac43e802b06fe15e211fc84b0842107c20b8b4515c629ac410814900da06dc11f8d010542355211fc89100da06dc3da844f08a608fc170838f00561b7443e84e50ae908fe03681b70842107c20b8b4515c6052411f86671aaa11442228453039e0a8433d8671169a0c645be8251062a03ec05784d517e108fe210841f082e2d14571814900da090c3da8451088a0294051809b08a6183c30d88891a8a2f1440d8787039e0c0c150859303d219ec3388b4d047e0c645be8251062a2e9407d886d09aa013c5f8c8811706040c1fd4bc5836e2f025a2c137083e028c19181590192288e34b83491a42285c196832918660c2c01281d304770b04579406d8fa604dc20f80a300da20dc0ac80c90d2e0d2411d8901865a0b0419442498d2e0d244cd423b8d2e0d246908a17065a0c2c61980ed03a62bca036c7d3088a107c210841700da29ac11d882103d609244488b1912fe0d4c57081491a8a22246488d3717020c3c21880ed01e20fec6418b15178a352a124c323082e3404616406d8fa609245f8806d185a2242124c6231042186c444841f0842105c0f58d4502922b841a98d4680db1a4435d862310422fc4124888d00da04241ab82a080db090c307861b1112188c410806d111a107c210841712020c342f783530d5e16fc570839d0292128c3c383c310f901b63e9841f0136108420b80e901e22b8443e81490f0e01fc036490187ba1a440848b570302186c44486130c42183c20f8421082e0c3c18681ef03f60d4c57081490f0e0eec632863f0d2211142e4866f17ce13f45ef89008493188c410861b1112183c3e9889104861114124823d0d16356c1ce888110da04040288125024e0fb407680e10166352c1b286e90631092630d88890b1e1704309862111221a44228842108aa178c5a282210bca21b4028825105de0b9c32b865b0d8a1b0c1f5818115f62a5a11dcbf1082e107c21087d3185a22444bf835315c205244258b1914d620841218445014a1bdc1908d4b06ae0d941b182a104761e1c00d8d5f111a)))) (q (q (q (ReplayFast.packedGroup 6 0x2bda66ec63f0d913366140860c9983347c2b4856716c632f60598ade99332f6c2e1866e82cf06a40b34c938a6a1302635c3cd0fd5287e01c8a1e827f032c4cb40d5827e0352592c44916492d0603f87a495eb0e8c0fe89df8b5227744ef85830b0a2d024eec3a315ea2772201c4871a1100b60168035080531960a480de9387270c1284b0f801a005c5874c53878612aa568c69f15a13006350854d0db12f163518bea939f273c1e24b7787862d7e10a85bc969b07040d780a680c7018c09a4b4589b62542587c0150f992c160978135021a01840534af7836a029a56cc00d002a005c3cb41e583ca1832555c6a1127929f61ab86370a5a1b52502c0631409287e03180a6940b06d409a43ab89ae06fc1d547af8bc61ebc2ed49ed8c9216542f149e1869220ea4eac349107126e61a4882e9333003c00380110f6d258607d8af68ee31d943b8495d8d3e25f21f7c4a907de12b24a9c43107c907360b4816d030e02e40e6494b890a26e221cc4390af925160068015002e1e8249fc3490615085e0068216927b0f0c1de8429002a005c1ca492d802a005c006879e924f159449c48f7802e1e2a45dc17d024d224606d850c911b29f455987fc911314b460e488587861e72440c305003121f662984ca90db15b427b854090d3183c2db4325890a0c92036c06d12950dde036837690b301b449342d180da0b42425c06d1a2120de0368d38904301b44b0481b80da2662404c06d19251fbe0368c6a801b01b4006401580da00523e9c06d13c11ed60368a048f0f01b449f462f80da21a200bc06d002d030e03680c28c0701b44ae44ef80da2512269c06d15551156036893c88a701b449640a780da029a228c06d1175113e1a8882c888b0d4440c4421877e12ba20bc3530fcd0ffe1ce84ae879332644d3432b85ae194a192c4d9115d09c62a1825d891634220cfc3b7095d058e2b4842f0ad5048647b8162814b0f3467640a3815e199204dc467033d01be0db8a4e80db09c4425880900da1a5c05283490fa6266c35981b71112183c311882105f2084452782ad02d20d5c1368137065501b6138806f10fa01b4448884b1012028c2108417106e2164680836d0cee2fac4ab832502420c740db886101360e24527825d0c66339a090c32500da224441b82711096216433b8957082e34041b68beb0242026e42588090f6a028c04d8421082e222431788d910420be46a0412180da22443448675024201bc43e87b50146026c21084170792206c319823d076e13c425443c980da22443448675024201bc43e880908a2113c66083c309e212aa192c06d1122212c42c8687111a07ac5e28cb11111029609088851096202422280a508420c8c34b834918661ad44cd86b30a3e1444444860f0c4628dc41082f904220ab414581cf142e0a3e07080ed0de909c6090888500de21f403688911096202404d87ef0a4633ec42c867506a60c2c35c81eb0c1e188c256882110062752090c06f10fa01b4448884b0db604843e984e509a50486036889108a6115436a8357141a0c5c44080fb13d901be0368891109609c4037806d1122212c40480a30ce21a244408477024220dc582836d0db6221450f828f0fa60c7419280f50fdd0c960db8beb022a04ba147c06d11221a24440884b024220dc58286db185e2212037c49100da2244425806f024220dc42c8b050d121b6c276427190b204864e587ef127201b4448884b089e114c28d88850db6254a037c06d1122212c09088890c3609c4446868710b21a5c59a806f110909c609088890c3632c44f2886d09d2221428d86b906122872090c121110a146c248806d1122212c404893910b219cc344888109d62f144f385eb19b104860368891109601be36d8d5880db212c4048451089e114c22a86bb00da1b745af806f063a07141ff857509be13a4440886d168a22342c785e70bb22ddc1108bc5063233c407d8b0e80df0ffc43e806f110211dc5af880904e217ac3e98451089e03c44e6839d08060104522406f88a220245af844f04e233043e983ff10fa1aec03686dd1096114c26e84cd079203ec020806f032e06fc09080eb0fdd09c61ff887d16be1aec03686dd0aba1a44222886d176a1e1c2b884ef09622b6428a8b4d111a18fc0848b57030214f43c0873f0efa30cc30985870cbe180c2e582bb064a0a3c0eb8270969b2024228845516992b66348884b10121ed435886230b1620823c3c7d307fe21f435d806d0dba212c03781bf0fde03ac2938ad900de2d7c404845108a6115426680fb0f0e22345a6c68b0b1e179c2ec406f8d7601b403786dc8f0f18fc3e983ff10fa1aec03686dd1096065c0df87ef01d6149c251849d024219b41f085c887ff2d7c5a683ff10da1e1c4468b4512a222021ffc80908a2113c2f583fe80df15740374b4d96be1aec03686dd09ae138c440886d168a2d325afc6bb00da1b7442588090842105c444862f0c3625fc1a88353069220843f7883705f206fc0b7807f14ae34ea2c5c2f9005501b60368aa50fde2d7c2c587d296bf01b4348884b1012113c22981b70af2221459a862310420be4550458b8d2201b455287ef0b16212c40487b512de0d4441082f900560e2c0cb81bf06ae221436288b9966a19544a0458b8d22212c40487b5063a1f4c078830d154a0d443f78821176a0be40158197037e) (ReplayFast.packedGroup 6 0x33ba6dfc07f056535c621f8d70980b30142db4dbd87822b826ddcdb701ee36e610083109b6f23246dac1f3133d2efe28a8bbe9b67003c00387cc9b630c5418b822f045a286a6d7c305072d36b60f986f51b4d36ae26a86f70a1936a627a893c9b4f18a430c8a369b4b1a944be4da38d4e24f26d0c5870b91367e61d8d0e9b3b20842544d9b843600d42564d9989f61db24a6c69d129a25aa6cbc47d097936561e3816e9b2713dc23e84ba9b2304540964d8f8bd624a26c6c3c3095d362e01a83949b13121c49e84ae894f19ec35286a7127a129a5ccc0491731189e31385a496eb003400b8b7482e705cc18b417982f20c5a690c4790a01282607b8a0898231a5c69046eb8bd21baa364c6c918212bf61b18afc99eb0ddc67a42cb84860b2a675c00719d5354e1828d528dd713843754d4d89ce302a542c5e7150934160e08d048eff164c3bf4c018d123002568c68715a127b634389ec878f10fc1e342d385a635326c3c0e706193616307865e9b070bcc0534cd98d4a33626c0c5250c4e1ac247bc015001a23da6bfc05104a135f63c4853c8d7f1afc35280149af7018409a4d798bc60f2c25f4d7788ee117a6bac5150d6907360a481cd19ae037c041867b091e1afa6b9c029094535c601983c49a5f164c3c64bd985a21f2c428884d1ae22f64078851b0d22212459a86130c42186c6978d2d09462d246b989e90052240c3ae82bb14860eba5ecc51b17b135ce29b817518a1355616285ca8eeb1bfc3ba4bd981e22d4c424849d13de11d4335884f0d8e1b14084852d0a6e190c31d885515f215b40d08bd91aaa211c09280fb12c535c616889c70f9535be63081269adb120c3374d698eba0eb26aac01f01e21274251866b08f21b143218c3116ca0e7c47145198a3211742b64d398b2216da5b2c01f01e207f4025805103de2d92660c3fb0df6015a4ecc9d90b7d306e34d85310d8d2f262188d5485a30b4442b4af58cf61a9c3528af49037206c5394b99809e1ba240dc76107a10b461688850863718fc60d4209841208d413242d190360c6c34887ad1092045c5cc8d6f0a66326c3f389a519820d5c1ae851f0a2220bc53084af17920edc1dc88531ada0b445f58394979326941ae882f06ca0d5c34885331a3e2f6c64d87e70962211c1eb8bc910aa34e452e8d689adf2e644a8884e9adb206422288d697331a443d68849022e136c2738c9b109e211c1eb87e70a6633044d28ccd1a3e147c288835706ba0d945e4882f1a720ddc5cc84ad1ad3215431b8849073a35a4429897915f2240c6b5c6010ad535a61e185e70b1e1edc2ec867117d52e6624484a50732016c5cc4d6788ea12a25e4c3cd098212ec1898bc890372134552881a9acb0d344cd481b8a361a443f38849022e2cd46608533109e206c656c61b10a5317e07b8bec97a7039c5e946c9889a112c3644bf585e6346a18dc31b10a12aee1e68c5e94c7298c18b431b863632b24a6cbf50d8d0c6e400831b129a254442784af073a045c42486910a66056c6608abb076e214c0fe88d11ac71abc2d5482190421a0c33d848709120e6419e8421050200326a5c4870be624f2576c33d15da0d0a688c63f1a95319610a87b6982330c460986c488f711dc23d81069617039c5854aed831a055a466c10d0999231e18288cc827f088c09f46bf860a052467780148637326c18d44978452173c18c83cb18210c6e42688011092253408b831b06ca0d8c46388530a36319429886bf092d277611486e6892f07f450c80e701ee125c24d866f07522f1a463c94d10020c6c1ae882f06c60d943f3884d1092045c28d8c650a662bb4427431b909a34444298a530a5a14cc427831b10aa231c4ee88469a231f9c4268a530a66213c40dc691166a183c31a8d11103611126b0c2b906290c6e2c08229063603ec26683cb0b992b0e5be8054918f231c5614d5f8a66148c646494d90a22534656cc9b0fcd2536428894d09ce136c400884f1577211c4d28117109214cc0ad869119820d9468f8ccd1576214c46881fd0d5e16ac2d3866d19592aee288851f108e2124248859b08c230c431d8abb009e1b9435783ed0eb232f6186802707612aee2308aba95eb24f425643c780660f1a4a6c851100225341ae882f06c60d94426884902b6045c57a84e1109e14cc28d8c658ad232f42b34af5909a2124275884715ea214c576c6910c6a2cd4222860f10370ddc3d68aed0f6e085403f82b3056a05bc0b6827910352bb6182810b18c9253608b8849109a26a457683dd09c2213c69383d1129a1d82576c315044a08844d48855062e2134424815b09d6211c57a88530d22146c59a8a530d8a2f442fa8637166e2ba4576856c93bb07f41d18a1913ba16a407380f70a32143c3348b61178d356e3488bb518613566216849a9aab10d42d54d17829a05a20eec5df0bb207745eb4b6d8162345a4a6c533129a1a6434d8b6d0ef91af633786bd0b95354e0a48beb0cf6037a6a7c5c70d9131962468c649a97172c3348b569a93019c202c3b70bd610126a3c0390261351638980f89a8311d425d4d3b82fa12f269cc819088a32fa69acc6104a1059e0a281669a4731c45f84d17816a15aa688c9b90c692de62988b789a0311fc06584be99e307442e64b99841e2e62675c05b19d604ac0d480a690630e644184ceb80c206d40954af78352)) (q (ReplayFast.packedGroup 6 0x1a9c359834910810f061db8ca685a31a0464a425d90962bba10fc61b0b4907361e68a7c837308a41e68abb140e29542e785350b12161c18a83190592040c71440df84ba087c42881b910a6037c4268bd91b7e146c35181cd06ee1eb471a81970ada115c16887b700fe05b40a68e110f760f0422142d1860a11420e6c3770f5a07ac10a89c70f6e1f2c5e28a510c05037e42983f913720ddc23582150f6e0c140a48489039a037c16880fb15962f121fcc85302b60fe44c6846b86ee1eb471a8af51c6e0f0c42287b708a305246f143f990a612444288849105e382434b8a17127207ac0fd81ef0d66147c2888e37076e211c1fc884f08a2265c0678d010cde0f342fb88bc88a30edc08b8c3b09e223146a584a887f3124442484b1090a12a426d87cb18761bd4462870904e317dc337425d94d6206210fc5d314f603c450b882f04ba211c4eb81971c6a2064222821e84bb174c53d80f10372214c50b882f14d620641bb825d073a0ed41dd89110f6e213c4c186be84bb174c53d80f10372214c50b882f14d620641ee82710bca21541fc86a317ca29fc2a38e2113a61a042de825d1c210fe60dc88530bca21542e98a7b01e21eb442488570dbe1a440848b57030214b41fc819708a228a415b8b65061d09c60788a17105e0ddc138884f091e38442df82150f6e1afc2358b92891f0ddc386852d1a1219fc2478c650b7509c650b882f13a616fc1388e1097cb31344274a7b909a174c5f28a7b1b3b07ec076830e97cb174c0dc885303de28bc42380510446093a517c3b7145d29ee0dc8853109a174c2ae8a6b17ca065c0de8e391b3a138c26b884714f6213a71cc819109a056c3d68849047620bc1bb8af5061607ac71b83c3108a1edc0a484549c6f12b433f84871b3738442de4be582b6212440c8e35105e26e411dc9390d2e30cc61d86b30c421db427d832d04760ca22e9c55d0372214c121815b10921f2c4a38ad31b3607ac0fb81fb03de206471a882f0d2e1acc30786210c26285c35a8dc9109a265c3b684e517ca12bc4a480c9019a13d46c68a61076e0ef42db87b7065a2c042f7826d1656174c3064dc99b0e3722569cad31371366e2ae89471c1238d44cf881895a738d422241b983fa2364704881903721f2c5698e3495ef186c6e84ad383fa271c42688d910320ddc3d68ad3108a1edc0a48cd719de374c22a80830d4e2c02569c19703fa186c2d386690d6207f400d89c7109a32444248bc90c362e042d385ab19062f1c1ce80510a2212bc093885109ae2b4a0dcc1fd1c12236440c83770f5a38d40cb81b9128e2bdc168837304f21a8c5e2833b067a1edc0a686771b36213428d85690a5a1b843694d9b8d060ddc2cd824310be366c1ce83bf0f76183c6364e3586ee05bc0b4807f02921eda719c34912de38c634b8939171a1acc21a876d0b3e13e43374dbf905e26e449547bb86ee1afc3dd8dbf0f6d27462c789d080e331740388d7513d127de28389f69c5f0b9c177870a9c5b123408584d09c57148c7014e29945a240c4ff845907f601241f54e2787260e2c0e084528c4f11fc23e8bdf199e189a712c319062a05f408345ff858600942ff4e23858600941ae85ff92d62eac4b686c5019607442ff4e218d12151c19e8dcf0db1387e0148d689c3b1a0c5ba4e1b9b1e17ac6a4898f04160e5a70cc829124620aa70bc2030b5536763d684451372105c25783771b3a12a424487b71b1601fc0178037018605ba113c641044e173a70ac04f1c270bbc128494d86ba25325cfc69d173d3846316862b1601383e0fb824c9c1b1a5c3374e0b862a03fc1b34b9581d22e52704c9b9061531360808477097e1c3418c8a0d044608a41128181164a0f440258c4d0ec1381e055872294fb04045068c0f14fa13025eccbd910ad368e3528da29c0b0bbc17389029c07188c1aa86b89c031a4c30b86b09bff1a8c19e8dcf0da137f629984c09bf70f0c51e4df986ee020c03c807f08a620c44228df79a321f4a6facc5d1b431ae428f89e89b2b18e46d04d298fde09e46944cc3998616f21afc4e3037e3652193c28706790b0e1af832705861b126f9c62d0c5600526f8c657134537be25e84bb020a2c924b0c63f0452351c68889610b9d351e114831893bf0e8c4ef4a258d0e2892555c03b1a8d2576256895d15561a126f6c9ed0bdd37ae5c68c5d105137a60bf8316917705d445d46c988b611943644de7890a135c2544de5819e19ba6f1cdd308a9378627b84bc839b0c140e6403780fe00dc5208281055534e63158d389b07186c44b40bf817e360c1314ddf927a16f26eec6750959376e4f486951889376618680e11b6d375e0e886e298df08146374dd5803e015a6e9c16d017205a26e8cc230b4d016602c820f006d140e281855a994303ac65043f389aa0fcc1ec4dab891615346d54dcf8c160b5c3284b7588522dd26e6c47909392dd600a8b749b87112c6e14b7f82ea2dfa6e5c17d030225d26e4cd75118935466a8866e9b8f21fc4814dc388922d7443f49098a0e242214bc0110506029a038c5251b85008e14c8297004601c26e2c2c90cbd370e31486b89aa3076418c4d218d2a1454690427584ea354220fc525083d35d634a8d749b831a445b0426f84de25b210fc1f7043d08ce11981e88b531264337859d0d6107c65df8bc70b5207c42d24cef8d4a) (ReplayFast.packedGroup 6 0x294422188991c4237ec1b088a50ba621540e2830d061607ac0128401102629ac64f882b091e10e445683f909520df424285030aed10e622188991bf60d8445285d310aa071436d8be1087224b469c819f0bdd0fe64158e21194e0fe4420448f9bf60d8445285d310aa0714566812e880307ac6fd8361114a174c42a81c50f7e090c18e8a5b04c2100409780610c46186c07d80a706320adc0e8872f04610d2e7108dfb06c222942e98855038a38e44568691091e21041a5835d142e17fc185434b891e21041b088a510aa174c0e28dfb1c7222b4348834a891f0d8445288550ba607146fd8e39115a38841b583f9197e20aa1fcc443113238841b088a50ba621540e28a4f1026123c1fc88a90542180a221c88b108222f44158443154a1fe245ec361114a21542e981c51bf622f45288e39115a388465f4e398db6152c2bb4a5190aa1efc42c87b5102629ac41548bd86c222942e98855038a1efc015882b0c4629ac409831d080338841b088a50ba621540e286b312fe22f420088ac91171a5c5288e2106c222942e98855038a222c3df858b1026388e68681fb061537ee6fd8e2186a20d4c1a4882b0ff2110c4204dfb8ba60d8445284e5113238d442a81c511161efc4e487f91bc620ac2c58443102634344204de39b0e3882221c361114a174c42a81c50885343634b893f0d6607bc1384bd5861a03dc0738e208fbb311c6198de28f3f1a8c36886d30f3e1ce419e833b060a24223cfc0130606242419f46038ba60d8445284e51b1a239c3cf45d390aa388c44c8361114a180c3ee830d01d21fe45ea882b1a1a174c4204bd59c4622641b088a50c0637ec409830d0fba03a43fc81bf02d204dc3df862317aa30444bf88bd108222b40a286db10b20e3a714c6970695388e7148e23105538a63ee835112dd388e3ee885506c2229407883010ff206fc50b88410887110c0b74dfb86c22294445860314d630cc4158d0d108221542e987f9188e378e11f8d2313d1174e1b085d3114934363ee8697061a03a4076849106c2222c49f86b30d6a30cc310823b8eda13e433781d5047533ce1a88cbe99af1684249866e93e327c425e4ca78d3a388a547c69d0bfd240623382ef0ccd110e1bb87bf0885123e2cd8813193e0c2a1b0c85506c222a4547861b11b220ac55d89010ff2222c2478309193e08140fa899b18661ae440988bd0a3e01bc4628c3b0fb9123e1b088a9151e186c46c882b157624043fc888b127e34dc6e885a71082009c28f8bc7091e03840db87dc951f0d8448087f910aa22a43df88d9142e0c3c415884103d6327c24788130fde34a40b28bf494fb083c5fa4a3b8a362a3a480c361191622a243bc6f31bc6240a1b0c3610ff20d4c43b8a3b108121de1b087f906a6215471488990f7e2bd443b84ad07860ef44228a391c561a4445e882b115a255c49282a1050229f243bc7f90cfe1a0c24384891c5620ac576827d05021e7c496893d042a34321b0c8551c5222642cd888b06c20edc653885f095a1f7423a867b10ee2104480882b06a2188c5ec8abb1be924063df848f03761fbc2298cf290ef24e41a48697127e147c2888c330cde10540ea858c86c3215471488990b36157444587bf10ee11846fd882b19ae210449c83490d2e147c2888c33188a28dc3be875d0ec61d2c65e83ed07ca0f4c1b082b70fde05a409b890086c31e4c1a48c331c72199432389a506c21b0463089fe9c7302b41788e37849624fa6fdc6230cce19741728351171f2aec619897f0d72147c3be8b8e99af1efc6fc8cd7091e0ddc0db8dfb0f3d35262738d489c5321547148b27108138a67148813154a1fe444587bf14d620ac3b380f10fba06dc0b4802b028a1ed2714caa50ff21efc71487dd01e2215471b8b271082146c50e83510c1e20ac17c8c4d0b1538de714896f0fb938a671488549c6b03dc1864e29954a1fe43df81b7063a38a409580fb062e0d5c0b4838903162162714caa50ff206dc020806710ee11841f683a511161efc28d858b161620ac1a88e219b6e01c2704c067063a09aa6f1cc6f16a9376663789e89b7f30746dcc17502e5359628d8a689a970e4c1c682fd08a532e62738d8e992b0c747134c6580b632e2221c07900fe020c229879f08862faa626c7ef1a5209e40b282b097cb2ef462b8125063203b407086e897b337640768db89727106c685814d006234c2565c67b06792b1e57c856c95771a5428886b094fb21744964a7b8c462b1a483c69d120d2946415834b86962f524facb25044a0c624acc36d0d461b6c4ac49838c36127a45ec6970d2221041b688ac86ab0d544bf47bb8d2e3592301c35106a60d2442a882b0ff221042e9c1bf091f0ddc5e08a570f3d11ae694816a88a3183c4bf44438d4e1a9449643f988861efc228835106a60d2442a882b0ff221041fc86a70d4a24b40418af5113211ac24787ef03d609e44fa448f86a61fe41a8882b0692210435386a5125a020c42a87bf08d606dc4e387dc88d700ac0b583390f0d114618584430d1e1acc30782430cf207ac2db85bd08a2210435386a5125a0ed42f744518cf2110c34786b30c1e07ac2de85b703de07ec121888b04e222641db85ee84e3285c35a84351b92125413844438886186c45444439152327c347867b0d6234dc1ce830f093212b444c43f98c12183c347862d125a))) (q (q (ReplayFast.packedGroup 6 0xc546d8802907da0fa42b18d4e82b304843dc80d509b21ec40088db3023e0464187811d01fa001c0078019033a1e740cd81a1032e131c0ac831506b21e9c18a81d10f660e0c3de8bed1b621bd43b283d313590e0e01f803d0f662fdc1a58db10052284a1acc7b303f62b220acc0d502421ee426384d9090a0044186830f03d61eb4003800f0032027c04e809506ae0c4c0ac82bb06c60d64164879114ca153435183510f1a0e0c4ab868107ee1ef422182510f4d110e01f803d05f22fdc156834b0c1e100655d890487ef0c3c0f5803f007a00e42cd8a190f4e0be41c782650d96178c2f64383861e07ac1408429010605ac19b868507061ef450c87a705f236144e043838afe163c2e5834a82b3110c1c1411f800e003c00880191b661eb40cd81a1032e0c5c18c8357058a05643d883f70f4e100408f830d088613360088007001e0d443c682f9119d110e3d986bb06922672200c011000e003c00c8db3062e0c640ac87b102420b1406a84f30f7212140ce879d033606840cb803f0f6600ec09280ed01c2232c11687bf152e1a2c26a83830d760fac493899c87ef1ecc0288be482b30044003800f003236cc0d0819b058a04843dc80d507ba13643d287b301261be43858729148e04941878b651ba904860088007001e00646d980d5096213c40ac84ed02020fdc25e8121024e068429a8101141a110c18c4121802236cc5068011000e003c00c8db30202035425884f109da0fdc25e852f0a6a14b445a812102b21e4424883dd06ae10043df83d10d0e1d843b186d90eb618dc26687a718ae27d2266c3dd007e00f43d985e917ee177c3de857f0c2213342d2865d085a0eb2200c011000e003c00c8db30202035425884f109da0fdc25e8535116a351c266831907ba1ecc16285c711c602b405143f78022001c007801902b20f74080847508fe283418c84010a6a12cc2af81a10246049c00e80ad015e15b41fb834b045a19b423a87b3181e12b41ce83b70f7a25e42d2843517bd0fde06a897b07ed157e16287b301261be42218123024e0074374805688871ecc162870b0ea2158449c8366880328340808319058a11f423f866d0022001c007801902b21e441ee84c1080208a411684050886232c26680ed0249133600e891e88872dfc45d801d198110160d08d6e88030b141ee8011000e003c00c803f007a1ecc3df83d10d0e1d943b1873d08021e9c1188bf703a21ef430885a688031d8c3b282c50f66315c11186f30dea011445d43f799fe0fdc256415987ba04042998a0d1bfa12f41b183650cd60c645ed85c70c6e1efc5928cff18ae17a43d34121820200f433c86710d1e04840ac87c117b637f431b8ca90696171c18c41598cf61a8421483b3095904860088007001e1a7c35287c10f56243206ac159002204846d98007001e006401f803b01aa1ee4266852d0ad2065c0ce879d08021a241c14401807e0044003803b001e23e426887a508ea2b021c1c70702d1035604a809f013a0e0c4898011024236cc0808159000e003c00c8a0d06320b142008443069608b45ca893901aa11fc2028181033615a2202c7b3133a0d9c0d0874f0246049c00e88c881ab040418c82290f4e08b450682c5007e00e445a84bd079a14d429787b101aa10143de851381da2fb2221c011000e003c00c81211b6605642008a0d02020c6416287b3088619ac25e85350a5e24e4349899d15f206842b644438022001c0078019024236cc0ac84010f22025404f809d0706244c01f803d13da248421486b10c361ef41de84ae880328340808319058a14cc1b28567097a19ac23e8bdb0c762be21c1c011024236cc54e8159802204846d98007001e006420083830a26056433a84a90885144e50687b887070044003800f14c2110a0acc011000e003c00c81591242110a0acc011000e003c00c81211b6610043dc8101013a15541c1815906ae144a0acc09d0022001c007890d02b233ec0b4879c870700440908db308020274003800f00321ee41c18101013e02543d981970392049c00e855f121a056418c816d0a36147c2888697122612bc254843f08ea202433785f303b20384462455f813a15541ab87b90022001c00780190a27027c04e80950022001c007851b122612bc254868308ea0cf425e855f0a661e4436c86370c1624f43de85038c361972200c011000e003c00c84010887146c3d24401807e00ec266852d013e027404a88f90d121f04383890714ca30b42004383813e027404a81010706048c48985611ace12f21c1c70d0202278a0a0c0ff169d048601c803b025a0044007800702421e9400c819708860e0c07a814088870044007800702421e9400c851d02810e0e01f803b13de2bac2b441cb9a6e1ef2090c0390022001c01d800f025a04841a981418a061e72090c039007604b40cb8aab168a1ee40088007001e006404e80950f660c2c0f584430f3a072c6388513063a0e0c3d388db1a461e3438f88dd19f6148c43385350282183c0904443807200ec2214503836e1eda247c0cb0979110e09681b70f5910e60bf803f007a1ecc5748cff0bce17943dc87a70f6214e408184b917321b241f544018d161a241a58cdd0f8103561b3874f0e9a232438e80e101fa03521d5c03f007628343dc84d7075613343e0852d14a50fe600b828a86c30d3445f434b8696) (ReplayFast.packedGroup 6 0x100c3d4808711ae107421f87bd0512217c57a833c8807004400f830d000e003c3d683f30f3a0e7c6d98c3b061600940ac83f709ae1ee4080831903a229343968a0d058a0d5c27187b1037e15743d9828d02421a94140833d10be0e741af859b040e014409388bb07da02cc39143f78022001c00783f30f3a0e7c6d981bf02d205340b78095095e29844a8843f0f7210a40438a0d05020d5c5f1833c873f13941cf43f3813e027404a8039007603d407489130f46139448e41598022001c007890d02b21e943d683f313961e721f9c011000e003c486801f037e0d24008800f000e05643d2890d00721ecc01d896f1c6a1e8c095831d1a1a1e9a0acc011000e003c48683f3000e003c00881590922007c2ae803f007a1ecc27284e309ae36cc3d887b9020228344b587ad06ae1e4436d81cd0d2e24fc1a487bf0d6607ac71889ed0d0e183c3de8ca30b1e377a1f9c01f000e003c008890d02b21e744a887b9073e36cc080896b0f5a1e440df86db0aee27dc0b4439f807200ec2034159803e00e400880070076003c50087a309ca04b40e287b6823f119432e4119807200ec26f891c820f10ec239401f8022003c00381190f4a2a9400f40d58446389200fc011001e001c08c87a5003e045c06a8019013e027404a87b30a362664585893914ca047c1ab836d062e0c543e084d317a226943488b190a621ee408386c509c21c5c38d82c70bea1ec43be870b166e0e7c300856c823f003c0088007003e1e744cc811f06a21e3404e8095013e006408c87a50a3624e453281b701aa00fc3d9803b02b2279c24d84a30f7211d4335830909c21ac40b4816f0f62273c307814d0106277c21487bd0d4a0a042c8860d067a19dc2de84d5054a155c365838e82b3266400f8007001e00443ce809d012a027c00c81190f4a146c49c8a65023e0d443c6806f0f4e06dc01f803d00760e741fb840302b213d434a8abb08f2183c337816902de15fc2ce813701061ef45b38d2108521e44296852f0d4a0a044f687b9067a16d4344868307e5100e4cc801f000e003c008879d013a025404f801902321e9428d893914ca047c1a8878d00de1e9c0db803f007a10ac1d484330f7a2cd458c868f0cd21e440b4814d08520a04315859113da183459e834a87ef003c0088007003204643d283838a362c8a0acc011001e001c08c87a5003e006428d8b0b022e03543d986f113d21c6c687830f01ee23141118e25096213ac1ee8158823f0044007800702321e9400f89990032146c58587b31c6a2b5453b8d750d720c2c6f18693086607ac3c689e9023e343c3d341cb849a02b412741598dfa2a54464411f807a00e448a41199332035400f84db0f72139c3d88011000e003c00c809f013a025401f803d00721ecc08c835306920d443ce8a650f1a06dc430831d0f4e06e43df811f024227b4352859505021f04269833d0d221b0c33b8ae4824305bc0b48083029a10a208fc03f007a0044003800f0a5a14cc3c889ed02de100c04184288233266406a801f09b61ee427387b10922045c0088007001e006404e803d00721ecc186830b004a04643ce81b710c20c743d381b911a207bc3df87bd132e163c06780cb063212f412285330f221a1c6bc863714850466186830b004a07ac4cc80d5003e136c3dc84e70f620044003800f003200f42918c4718e21ae435a866902321e3408f81ef03a207d43d38a070f7a0c7417c89a70f7d047e185830d004a311c63885230d6a1a4c3d9823f118904663d98dac803f04843dc80111b660354003800f0032046408f87a509e603c45148123061e007c0ac8c510a3614b43d9803b0ada2b0405784750cda258c1a58db10d820c4c2e5415981e205642968c5082b31ee40088007001e1e44344803f007630a426a411f823e04640088db302421ee406a84d90f6232942428491000e003c00c87b302b230ec18581cb0706147c28886a9186627a446281d51ad90e0e01f8011000e00ec007856914ce14b43c8868909a90566003800f002200646d98c890f3a04843dc80d509b21ec424287ad06920d443c681590c1e072e01f803b183a14b426a868b0d120d2c61587c082b30044003800f003204843dc80d509b21ec404e8095013e29944f5851f0a221ab435781cb02b21ec41acc2e114dd072e04e8095013e299426c87b1007e00f43d984030a5a131c2a684d30ad61f0468c846314a6333468f868106ca18dc48185e30c8a0d2a0acc9c1055a0a04214411f823200446d981210f72035426c87b1194a003c008800703d636cc4cf878d02421ee406a84d90f6200643d98a3d073a047c1e382110f4e01445f2824f189e0fb208fc1210f72035426c8a3d02b216cc08f4159802236cc0f5830f000e003c074879d013a025404f893f14ca342c4cf878d02421ee406a84d90f6228f408f893d04220a043d382b105c22c5208fc39d03d6072a08ec051134104660088db3023e047408c8007001e00643d681a1032e0354187830d02b21e9427983f7062a0d641c187a687ef0c4c1ab8011061a001c007801907061e9c19089c2870700f401c8011000e003c51d83510f7a24643c64159802236cc08f8119061e0c3408e8007001e00643d681a1032e04843dc80d5007e1ecc01d848509b21ec40ac84d50d161a241a587c107060d5c1b18c21099a1e9a1c1c1a10f66)) (q (ReplayFast.packedGroup 6 0x19a42d285a70d7208fc43380290a4e35a2264c5eb1365130e0e08d7a886f0d445ea403d876e352460b803c87370884090402387361f64413862300460d5c1a8888311b2228c4cf896f18762f640f5820103e6225437a874f086e1acc4bf868d0cd219ac3498695118a22cc35c8431085e0d9c32e817d03020c642e384c3113a0c941f28872886f209c46c88a314d6203c3118351110602541f984cd0696263c2dd843d0c6625fc34686050c12229c41e84030b2a21146d286d909920f5a1cdc82714d6203c311802306ae0d444418851063a1acc37586970fea20f40db82bf871221040b442998b260e6a011c82711060c5c18a88ad00460a641008315045a0c5c1a886230d660c3437586930d2a032c4628de30d7210bc4cb866705da36c214cc99f104d008e4cf824306a208040f9830d0c460d4444180cb000a293439d87010462022c17282bf0dd60a6401184370d7122b64138a6b101d22a61db892911f612b2452c7f508a601e469f446b8e3a1dac14e814508d522661a985270d71222e1ea8e2c91031364231487d80c204ca430c4e71c3521761b1864314920c521a3c34706152166229833e90ab0bac707412b953604aa422c303110121060a287aa906309e4053482b820225aa410c237014d204e5e980f7178d1ed61148319135205f44d18c75057602b469e4283800e1ed40d7876a84670c0c141823285ff0bfc36b429786060e141be833d018e0a5a009c01304fa0ddc5764809890a0fdc3424007800e352a3fcc00719291fbe0038c4c88d7001c23547c1800e34a23dfc0071bf11ef6003894c8f73001c6c547b5800e389a2c5c0070b1502fe00380be8f67001c41047b1800e20c23d7c00716991eb60038b0480db001c03647ab800e21623d4c0070fdd1e9e0038bf88f47001c42e4787800e25da3b5c0070f691da60038844872b001c1ca439b800e0e6a211c00708451cf600389308e5f001c45b4399800e0e6238ec0070f0d106600384188c5f001c3174631800e2602015c0070055030e00380c289df001c2774455800e1152229c00708a5029e00380a6806f001c1e18035005e18c43da80368e0f06fc56746eb933e0c34433820101ca36da364c5230d711aa611a82888d1b0d1434b86b31272304427d8da68d1714dc5b185688d0f1364265465190fa13422e0c5c11b9d0d2e4e8834a8c9b17046ff4649944a0d2a301c5c11c31180666d834a8bff35e41a5420984120d2a0eec1dd069517be479834a8bdb2b441a545e993da0d2a2f3ca8506951796375834a8bc71ebc1a543c987920d2a2efc9630695177652e834a8bb72fdc1a545d998f60d2a2ebcb330695174e3b5834a8ba331a41a545b996960d2a2cecba50695165e52c834a8b2b2a2c1a5458f96860d2a2b0ca270695157e460834a8a5f16e41a544ed93160d2a266c9910695131e4d5834a88c724ec1a5423984720d2a11bc2370695110e2eb834a846b08d41a543d587aa0d2a21fc64d069510e6324834a8853165c1a544078ba20d2a201c68706950fde345834a87e7179c1a543db8bd20d2a1ecc5e506950eae2e08768873f170432842418b8209021afc5e306950a262ee834a82b3176c1a541218bbe0d2a04fc5d9069502762ca834a812b163c1a5403d8b820f6a01cc5c10bd9007e2e083d8802317042f7400f8b821a32003c011000e003c144801f06a61e7200fc00f0022001c144801f02b21eb404a809f013a00e448983510f1a06fc1cf8db307560d5c090838905f21e9c170803b0db61f041b1836502b615746f3803d0f72138c08087b107ee0c2458a4121803e05643d68095013e027401c891300220e7c6d983ab051206fc007800706a21e341ab803b06420e141f981210d4a0a0419e885f06be084431582ac87ef1ecc0918e0702490fce00f81590f5a025404f809d0072244c144800f0022001c1a8878d073e36cc1d58357007b06fc0908a6109520a04341833c80770e3c1c682f9064100e600f87ad037e0a240ac87b30022001c007803901e20c3c0f5803d0db61f041a8869102d205bc3c68bb5026e05340418b0d085217cc140803b055a0be43d38d0f13d2046628a8dcc807b00e4078830f03d6045c00f87ad037e0a240ac83230aba02540088007001e0d440b4816f0f1a04dc0a68083161a10a4140803b055a0be43d3832118aa343c1c6810101fe1e0c1b68b6909a500ee2f987b30c1e18ac50e87bd0a4a14546ec4039851200e41a887a88073056c00f89690f5a06fc01c803b0f4604ac18e87a702321ee43d881590f660fdc3de803d0db61f040b4816f1a662bf4348814d01061efc5da84290b1e17cc35282810c56183431b86c50d86372c29c8afb1c0a00fe2328664807b056c00f89690f621eb43d181190f7206fc01c803b02560c743d383f307ee1ef42488007139e056404e8095007e00f41c7816902de05340418107054e0a9421485790b7e37b42ad43f783fa28421f9c1590f660d5c1b68317062a26a43e08103020a08945cc87bf07e61ef462f83a3146a1ba405a83ec87e7294c3488a8108710a263d6801f00720044003803b001e0c3418583f30f3a06fc14487a512de361c3d1812b063a1e9c6878011001e001c3d287b31aea30cc20f89e8851305643d68007001e004400f830d07e61e740df809f012a05bc1cf8db307ee135c3dc8a0d06ae) (q (ReplayFast.packedGroup 6 0x2343914845811a2e6a41ec08d17051db6046876c903f02344814415811a1052372c08d0dc91bc604686f08efb02343be47e9811a28da3dfc08d11bd1c2e046870a8f6b02344ff4093811a024a3abc08d15911c1e04689e88de702343794687811a2c4a2bdc08d0fd1142e0468ab88a1302345104503811a286a26ec08d11c511363f8896f0f85085e00b8216889314242858684888f153c28644118c820b94332440f8a82102604687830f021d8c3be83cf1b29024628d857a811b1c1c046408f89ba132a046c503011a1ed4435408d8d0e10440468091011e102420784491b8e0f541fb881f10f60f6422684470b2a1efc32e84dd0a8e183c2658d0709160ed43ab4449903e112443d4835838a04ba281c503110d207e5d487b510d61c1c208840f08120244047808d0c1e186c5d0880f87b202544b346879b82223a225c3d50d0d03162bb80c50ae51126225844916b909c61a482708c13186c304480785763712161c69d05851fd60ba8ade89a713bc269403d89ce00f2261c31d09851b86270888a85ff070417f455d86462c22275c55d09d513ce2ae84f2839315740e444f18aba13c22bac55d0dc111c62ae84708aaf15742ab45558aba15522acc55d0ab100662ba80188af315e400c45778aee00622b9c573003115f62be80188387070c00c41c7838e00620d6c1ad003106c60d88018836706cc00c45438a8600620e2c1c50031135e26b80188ae315c400c44df89be006226ec4dd003113a6274801888db11b400c446f88de00622a4c549003115be2b780188a97152c00c45458a8a00622a3c547003106f60de801889cb139400c46db8db600620dfc1bf0031138e27180188c5f028404b862e8eaf005c00a800d0ead1fb61fb83d502411f46108834a8f6b11242238ce10f6a201c38385030fa2221a281c44d088e140a3e8c3f3012a11342238ce30b691ed62238449176e1f441f583e5073a1ed443d8dc30746221c3f68019089611342b38499157e290a3f6cdc1111e1fb449f883512b221223f6c70703d6092c04a844d088e16f430786608f6b0e7422584490f6a21fc25d847509591ed626d8c168e93040426047078896112422387b50cda1c1c00c874910d6117c43f83e5073a112c22385670a3621ec3ecc48509591d263a4887b0e0e00643dfc51b175d1d263da8581110e15fc2268449088e0edc2e7865d0c1e339411488068e0f2124224844d0fb21f442e787bf111e1ed42c088870b12102422382290e0e207c1a8830d12de0a3c43d875f145e32f41f2886a8e0f201c048808d089a111c14682f90cca0bc43a487310fba0d4c1a487ed0e0e20d23eec30d0616009410347d9889a11243ec831d0fb91f660e287bf111e1b6c3ec837107191f7640382290b9d1f661c683571352201c3d583928f7f1ed43348b608f6b112422685c88f672dcc63b851f18851d0e5c68da08e771ecc25446dd88b2147c2b642a98d8a1b0c1b18afa8437086c491423b876e139c48d421b93420f84590402383fa248c18780270f69006642882a90e76008c11d835306921fd441e83770e86229401b88450436006445e88fb14ad00de2358bc103561ea43f7803704f2217c56584ac866707f46488b1507f60bbc5c18b9a8477214439d880f110608ec41e88d111461b7445383330f7d1b7639d880f11061b743dfc7dd0fe91b76154823b107a214436e80228e870aa401187bf15ea05bc456821511f51b764bf860f08d61efc489433380461a8c456807f042a23ec199423b8e76203c44187dd047500fe177803e84771cec407893f03de285c01282a90d2e1244011828d11061acc310861304761ad43ec89970eda13dc06580cf168a12f444e433380461a8c5e088ac8553214444a8743066620f401186dd114e1a8c1b682a1178a006403f82a911f6237238ec71d055523ee0d587a90ed6346a154c333107a1b7445386a300460db41508bc50032225439d880f042a228c47d82a9128e350a47dc02311f601fc489c7ef02dd23ee14d871c91e70a7c38e48bd8046020c45e48dd9782008a154c023055205ba36ec89510a20ccc41e80230dba23743fa846b11e606dc01548f38e760c8246ec8950a4e2b1236ec8950d761b74199883d004621443a188cf800e06ac3d4876b06d20e2a199c3331129232e1a48e22917b008c1bb807f00f200642298df6916f0bec17980a68e7722dc3fa88bd107a0d3434b824300460a3444186b30c36188430986b5188e27a4398834d0d2e24fc50b80f302ba1cec10348c182ba0ca245ec8bd10a2008c17c88c10ff206bc3d781c1070209e419d802304f2214445b87f506a60be44e4830b112a07ac5fa892f100600240ab85090959230645b88c10fe922f64288023116e1fd417c88bd0ff2230664487d8917b22dc3fa835310a2008c45e8a4f17161f6245ecaf110a122de42888b7107a22f401183770f521f040a4816514fa006245ec02306ee295c5e0801884770d2434b86b3061a188430980f101da24fc11d8938916f2ab41a48697116e1f64011885102b60be4441860f142e03c430d88a304220ab4136832d0d6a18843098d98916f008c42882f9128e01bc5508af1107a0d2434b835715fd22b60118377108a00640a488739ba611540b4486798de0c2a420c4311905209e140862b05651cee0e9832c8e031a5c69546098d66) (ReplayFast.packedGroup 6 0xa6c27483d90aee14b42dc429b89620f5c3f5835f04420c6470a824d0206343c379423d85fa1dac17a86770ce224dc150833d139e054414d82810f3a36f411e43df87a2139453583df03d61f8c6c688e70f3a0fbc50b87e5094e0c0c13e82a114962a621f7c1eb0fc60c2465384a90fca362440187e687bf29ac3f183d109ca0c2c5848a611b1a239c490876900261ec21e8c533134a0d941b1802d022e326c1e8851f0a220fbc0cb83df0ad50fbe299802d022e0b342488ccd193626941b2836307a2147c28883ef080a2b4c3f344058a6626941b28363005a045c64d83d1059a1244666851f0a220fbc35783570d762cb41c782e110910fbe185830d12fe00942fa87e90e2a03e4067848e87bf14cc2338521114a2f6a1e8c9e9113a15a2166c02d134a0d742998ccd19360b344ff884d0fe220e40db89591046267c1a88516859b326c2998ccd0d2200b44d2835d08b2147c288851b109a1fc441c81b712b2208c46c899f06a208040f9830d18ba256c43d845e805b26941b28533199a326c01682cd0faa040420284bb097a116423e851f18610b36299851b07be27fa016c9a506c60d942588a11005a0f7427884af073a14cc2308d6b0b8500b62998ccd140214cc50887cf134a333464d84b713d21f2c1ae87c90f8602a4166851106ae0f4407d8d530d220d8c1b285c700590b361e58d4107dd00b631b8289005a15ac0cb8169028a029c1668237156900b622b8af90bea1acc1a887c706ee1f340168bc100fe23ea25bc36306ca14cc25b889d14aa058c61845c7934a0f441898a1106c60d941ed87c513c61af21e8c533199a269418c84bd098211f42e38a1b096e0f444f487630a3e18ec3834a1b8a6612f423a84b1143528462998ccd134a12c408084bb097a0f7423a8a1094370f74508c4f10951037e06f87e6897714cc0808405098212de1b18365164a12ec2e384b687bf2d744f383df0acd11664d2836306ca14cc58c856913d2159c2fa889d08b204046cb881e940314cc4d284bb096e0c4c2e384c093ff1a444d2836306ca14cc23b851b1a4e32645ae89e91649132610984c893d327a42b449f584420c4c603828893cb02542db46bd8a66170c5928def14aa300c290c63b18622be40b185670a4222722e1c5331abe279225bc4b7063112ee299866d0b8612ea25bc4b70d79170e33485c317b527b603384e7026927a6059856693cb227460e49e38a6634d42998b6c8e87048c3a1812493bf1a4452986c5062e18ec0bf89d18de22b6a3b8c6f10f091d5e1ce83a3113613942574661815621aa227c34906a6113c42180370ff505d643c8d9d02ea08a408e8d7f0632272c3b841759b3a21e4028817502023164092831901c203c4374866105de28d20bacd9d10f201443ab8175115603fc07e8a35124e31d23abc87900a205d44e88757049e09443b8c1ef05ce140a0bac051024a049c18b831901c205d411186e9051e02cc3b8466180a2040462c8125024e0c6407680e1044a088c46486f50dd21e543af82ef01660fb41d8840d0866191c33049d18202228407e804b05de272c5cb822104521bd4263876510f20f4c2328bb6939f0c1442c814f014d25c618b80fb1a09209e17e80770569200e140862b0b22209c15685bd05fa200a01bc37719ea06dc3e081bf0f5205943ef814906d223ec3c88215115600dc44d851b01e2186c4b841ff83fe2c424e5c04b1c25270e30d8c7f03ea081444cc3530d6619a43498695061a169435c889901ca10c44478c82926b17ac49a49c1879a26ce6808996935b0f342c083a30b922fa44f249ab838a215a4d3c61b1871268e6c38dba80870bbc021825293431ddc33745738a5a115c2b9499d8c46197a4ccc1bd014d0d5631183549323188c1758a6e9317114c19e4981815222b24bcc3d7013d0ba61a68c4681730ad415680b9031225e2171c1b3038e029a0fcc101112507b61148051023a35fc0f681f905c60ba4281497b837e0e3a4bcc2d5014d25de34485470da525a6032826492cf001c1c581c708a5167e637859f0cde033c186451783d61a4431d863f0c6e299c4bf899b0c1e18843118d831046025428b834b1015145e0f5869103f607bc4b184f70d8e213428b835d1071145e66c851692c70c344adc415117a16346f2451789ea145c42d87f108d627024acc37702d205bc0a48b4090e71a9c0a68872929b1a94353885a9277141c2ab4931890e22ba496cd3112b605b2493c2ef0dd1112e1fb84850895248e1d6891f8eba1c1a02bcbdd00ad24761e68461184a12fc260804708fe14d446486f2923318dc04f474381561c8a046c08d0e8524560468dda804702340114333811a0cca465c08d119518260468608886f023421b4813811a204a489c08d171d1d9e046876684e30234138468d811a1a3243bc08d10ed1bae04686ea837302340dc4627811a189a481c08d1b91238e0468df491c302347174071811a01c2308c08d0c21237e0468e048feb02343fa48dd811a38ca0f8c08d03e123160468da6917b023446248ad811a36c2453c08d173122960468c12914702345e3489d811a2b7a2d1c08d0b451d160468744912b0234669488f811a333a445c08d195d221e0468c149107023462246e9811a1ba243fc08d187921ee0468bde90d702344ce4851811a2382424c08d165d0d0604683408e47)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19bc34b86930d5a128c40b88bd06161c640a481cf03a238943c68319140e016c07d881d09d204b2343c11101ce03dc07883090dc6107c35a81d10946129c38c8e2489471a4c34a870686f3126457b4267803a009412741118946280c186881906f20d241a988170fc606fc1338687105a1b6c351836d071e2fac4bb87ab0222152c4af468784ce1f1c2518a1d0a4a04641bc82430a4e2dfc1b1863d1ab6319c2c78a288c7b197c46a865c8a4f28344ef4267861e0c342518a1d0d5a149408c881906a61f8c0df8349102e0de418e806d0db620b41338cd7093d099e0f5831d048620a4099881d0a4e18f418b835706ca099a31ec1d10626277c4888103141d149e18a831906ae05f4133c38905c2199c32f84651ab504ce2f5806702662cc413343798ffa128c1bc87c70a4e18f46ce89c703de315434385030b1f02c45d8452789462874292811914320c34356858e86f31ff41bc8a1910510de625187fd143a146c29387e3128e149408c88cb061a205c3568a5706f1163e18781ef03f61c1c4b688bd0eba08a44d48bd30632201c0be83af1c2a2e8a1bcc7fd061e07bc0fd81eb102e251c1bc85f3088305bc0b4814d15ce11040408d2e86f3166c383896d117a1d741bc8bd3075e234c1ee80108947184c31084a30ffa0464383830d061e1abc5858d0e89471884309861b0b1e090c4d281190e0e1c64187830d0d5e27bc2518b0b00523894116857a8b1f184c08c858f0ffa25c434886210de21e143be861b134a32dc5ab836306ca20f44ec8b490a79163e4b886910c421bc43c287070ec61df430d8afd105227642c786c513462c5c41e458f904a090c35d863f0caa0f4c2c78bb71039276608b802d194204044e7ca9f0e85273641e884492e3273431089710e0d27363fe861b134a188420a8753061a0c3c50b86af01c61274251866d005222cc2bd822d1c160c624d2c8290c1e0fcc186830f0d5e07ac4ec49a38d861b141b2853c92f314945b8497181e20c3435789c701c6343a4b6c30f03de343c3bc837892b303c44e3830d03d62e9a49ac93f151e285a494cd9f127d23f627184d70be225e247dc65f0cba0aec46ac0b50e8922a636d8976914f0d4c452c23f109116a630d85a890ff0d2441ac6970d66183c41a484986a6311c6918c330e0d20d649f81eb19851cde26b8c168e23084c3c6428989520a24257423187b608c235ec5931269192e298869b16f2347c4f4868b1139185e351833f067a05140ef85551969171e07086e88b870e7454345a9992214842d58b810a26320a290c61b19222e046368b551576223a241c4e51069034e06981010905145e2f584e3125113062a1850c8317062c28644bb89ae254225bc035199512d604e860c8893112428644a7940e33542c486e2891f016c663413380ce13a4099445980c2323a0e1c1c30f6110a634286d9090e1552202c4af1966025c060812d11ce2d1408a43ef8d66185c185859f11050f862f588a88387084c1e18cc28363070c0d880a687bf12241cc4071934601c2148c46f014d062634485470aee031436781890c96029a144c48907720e62118c429046a1fb201fc03f0f8604041ef812707a20c5c1b283630e860384076823105221f8418c822106ae25ac3f284b10d760fbc26e86f307c20f7446487f707ae073c11683f30bb60a2433b867111aa0cf43e8873887df02b4057804d0cca1fac31b86c10c7e0f6c4fa43e18de623240ec861b0b4d0f7e1e8803f0f86040418b836506c61d0c07080ed04620a443f083190e4602c405986670cca18dc360863f13ea0fcc30d87f685231f0c18c86e90096049c0588252846300fc3e183d102020c5c1b283630e8603b414887f1063207ac0e8828f06121d7c43f823111a2012c11487f7024e133405987eb07da1a4414dc6b308660ec2118c3d1007e1f0c080831706320d941b182910e8603b418481d101c20fec39b82310fc207ac3f8829b18d6138c6c78c870fed0a6e26086c1181d0a460808477139a03c4539830f024a048c0148c5507c202ac26e423d8a7212f20a8c4e9163900fe1e8803f0fc21f9c0a881c5047a0d443f18a4f06ae25c4229423d863a07140a8897f0c461f8c2c582f90fe20e2427284c308a505463f28b0906ba24fc50b8aad12da0a44547403f807e11dc0a883d10d2210dc33786c30fc614b43f381c500560b845da86650cbe115c2fb8019055213a423287ea807f05441e887f109ca08f40cf87eb0d221b1401f86c306ca19bc23a847f096612d418c88a711fa0fa201fc3df044619a41e887f109ca08f40a8829b033e1fac2cd86c50d8614e41f7803f10790fbe3bd876f081a184c2958b1887bf0f443f884e5047a067c3f58117062a0c641b283630206385441e86f30e22343c187824f009203e214dc2290b9e172c18c866909721b0a0a8c63f07a205443fb8a19047a1fc423b8c5f01ce0a6a14fc69915190a6e3488d810b5207c211ec7f70486178427283ff1a6d05463f383d107be1fc431b84370fc60fbc0a8869108ee02540e2802b05c20dfc3b58afd119605c43f2823d05360f640ac85b904421b0418a41518d221aec307862b0c5a1acc36f8ae116120714015837f0ed60a7c0a8833a87df0f443f884370fc61a4423b88cb0fce1f940e2828300560dec170876b02e20fbc33b86711aba08f21f7cafd012a) (ReplayFast.packedGroup 6 0xc0c342416182c2003c04387c7095a19fc23a8675105a1a8c191882502020f741eb882d141a0c6425f84bd04420f3429681810bfe176c0f286370ffa142c5214161801e021c3e381610e6e20940808af510be12b423a84bf079a19d423a867f104a040435d8a0d06320d5c110833d065617fa0b0c00f07a21f6441240c1812a18cc2de4047890e135c2a186310dee2652007c0870f8e24f4060882d0d22011c24383c3077a0e741ee863302c2003c31f8b57173e14b440b89951a121bdc3f1863109ae067429189ea82c319dc27a83f7104a04044b5881702c2184c31081d70ffa13b41fe878c83af014457e812707da36e42328ba282c304044b588170d221acc58c83fd0f1a13b43fe89b502c221cc3f1417b8dee18c2023c0870f8e0e741e18487018220b4023869102f6205c6d18685012a164c3d18b59132905ee04387c706ba25ac4838a0d01f614b441284cf09aa0afc26b40478cfa1e1c40b835d141a209434e831717561b1436380fb058e14b428684d5026e0f2c0bd897307d2075c0238502818324840608285080607c408f4285810e1f1c49084d7104a1a842a281e5941a0d5c40c86db0da50306350839d010e0f742788689057e36aa043cb45104a0de42cd80c109ca0f44230882d03ca0a141ce83bd0786129449e83e507da13d41e68095080625743b488170d2e33ec40c87e3125a06dc0b78a8301b6021c682878d0ffa073c1a480490d660c34619862112b50a160f28b45104a030427283d1105a0de442f845f095a19d4244848706920d4c22288170fc60db40db8617088107965a28825018213941e8882d08c20de41ee83d70b221a7c142885f08be12b433a81e50692111440b895706da249439c86d9031e10a2142c39d07ca0f342f48595080616341f982d30b2d07961a48445102e0a1c4ab40c186f20f745a283d7104a36344a484af14c2239c2548921073a0ef43c68675127a03041e88461105a0f941e684390bd216340f240c18f1a160c185830d050a12cc2fb8473012e03046c845f783e215f2259c78d17c629844168ca71032205c2028287003212cc576458397c60d241a98445102e1f8c0e28405050e00644ab84b38c5e156a1bcc3dd168a0f5c41288290c3617dc1bc84e5095e0e7410f8d37179619a44cd84b30c6e197422b845b08ca0aa4416843f03620064365857c896713944a484a90cea1114446835f038a296a1bccb45104a17dc30d811707a211845378abb0cba0af4259861b134e0de45e5851f0bf512ce30d84610cba29bc15e891315760f441d084b30b06191c2fdc4150f3112ce1d083a70c36118432e8a6f057a169c2fd84b3183a159c5b6862702be041444e44b38966192c058856d0d0f1ab4337464b98821a4c337462788c230742b38b6d02be1fd418b45fb88c2197415e83eb18ce092c02986f90126041464945f78b0233541e6821f045a36541ce83a7095e189c27284bf14aa040c44745ad880a15f222fcc33168a209425784ad09ca19fc23a8461131a16f430786b914de197428f82bd1226117c6128c671881163630785af0b5a246432e44958806027a1bcc5a51796160432342bf879633b2142c1c5103107c636d881882230094411811f03e229840e881d512ee04420f8c823023e29844bb8825039a270208fc4d709ca20940e687c68223281c41240f586920206653893e800b044407a87e301e21f1c07380f703e220b43488819176a06dc0b4816f057e0c2c49f8817029a020446483fb000a125428d85150d5e19bc38385fb0be61b0c3628ae70a5a20f421d801909d2047c40e40058222039c07b80810dea1d7c00283fb01e21f1c07a87e303e220b440c81b702d204dc0b78691176a1ac430d8613117a11e45df864b1a4219bc1d7852d0a7216341ee8825196e137c41e80190152041a040c11101ea1f8c07887c703e220b440c81b702d20afc49f8817028a05240a6816f0d222ed40e7878d006201d4019808108a6029c57382850d4a0cf434083790d62183c30d85bd10510de649f8817022203d43f180f10f8e20640db8169029a05bc0a481cf0f1a020457386a500ea114c0a280a7050a0cf434085f3006600c434880e701ee126424a85151a6e19bc3be88290a1207642dd831507e620f40e587fc857f1a445da80e701ee0c246ba8c3314ce22f424a8bba83e3044407b82bf0ffa07c418481ef083e30cc48141f1857e1ff446586bb0d0e08a408880e701ee0afc3fe86bb11961a1c11188c90f2a089407887c701ea1f8c40c81b702d204dc40385f706f207c2403c40d0a4a2ed431086470cd6356432e45f791921d3c465881710320db435186bb094617dc18b8367030225d440345f79192128c1fd8717000a17dc0bf8105100f348441288bd0c262cd445445f78de611ec177866f04a616342fb8c668d0f0c5418c855f849a05f428542bf822203d43f180f10f8e1a1c2af830b127e0afc40b455f81ea1f8c07887c701ce03dc1848d75083e30cc45e8707039e07d40e881d50e3220a418a831907e602541ab817d01f611ec2af866f0d2e205c5e2878d19d60c7440c46878486044407a87e301e21f1c4038939102e0afc18586b90c361a1a15fc445036e0db418e82be8d0f044407b83090d0e29dc6ba841f1866247c1d7480781ea1f8c07887c701ce03dc24a85250a3614544a3850902d2)) (q (ReplayFast.packedGroup 6 0x1a5c1d9c55d0d650e9e1c6839306e21eaa14fc485053d0e8648f83b0816701341f580b3024d0de626b88ea843308643be4339867215b21a2c53118190ce627b856a865f143c24d4327901a1f145a2880a859b0b246aa429f89ae1ef2143c51b061e07ac50e85c312a909be4718db704020c2a11ec1ad133107c638b8e2483cb1a745b541df85da261208fc20b0d7900b601687d681a318fc1e787650ec603444b2865f016a11743df8365110d034630a862517ce30343834087859a224a03dc4610406187c1878b551c2e169c4d8885d0cce0e841d3858505da222c58d83fb0d8e307407087f480eb1a741a2896b065209bc3638b510616034427f82010dd9011e2328666801f36e444e40058672021c40c8005104608f43e38349102e011c03a859b001e0d5c1b68453141a0c5418b882d015203f407f869114a61b1429882c70f7e1c24337829f0b8a07643bb400f80ea011c0438349102e0ce440c807b103a0014411823d001e0a1c1e1811f1b1901d603d881d008e11840028823010e0ce440c823d0f8e20a40f285130c3607c45378abb0cba05ec15e8141025201343a24047867201ec40e80051046021c1a488171032011c03a828706ae0db40ef882c850f1a9419c8beb01ea1e320efc691067220640028823047a1f1c0ef8109141a0a1441240758d4a06fc0b4816f00ea051401980a710be347207ac6a506060c9a03dc07b050e20941e880051046021c40c834906a61f8c11e87c7141a040418c82c501ea20a4289861b1576096e0bd814102461984092417b861203846e885a70a3e228a07ac287104a00144118819010e0d4c3f1823d0f8e040403d83d1105a0d2440b86a301ea1ff46a384cd02f6274a07ac287104a01ec1e8882d010e0d4c3f18349102e20641b68bc5000a208c12d85eb0d7a33143c6407b81ea20b4002882309c60a1c412808710320d4c3f1823d0f8e28341b1807b033e20a207ac0051046138c1bc8817010e206436d836d01ea02841a987e3047a06fc4bd838d0f560c82143c28709b20cba143c287065d0de61a48086850f021c19c8349102e0a1c04388190692205c1ab836d105a1a4465b828486731f8c1a98086850f121419c8d191816252c57386a517d60cf4143878c86730c0c1828c0b0f19078661b8b3904ce0bbc0f04087810e0cbe002882282f3066c1b28178865713a40e28134822b12242428114857f141c148c18f0aa9046e30d858119621ae455d85a50a3e387c0464111876e138c25740f585c615dc2be854b0521021e043830b03d6044435c860f0c3620a41db84cd0b7a16fc48d85eb09b203d2088cc33061a0c2c01281eb010e0f7440c81111052266c304827503ea1a543f18431117a08f407087c6822313340cf832507c203d627388250ffa2ff43e3408781ea20b40888403103a206404387c702361b6c023869f0bda10e41ab86cf141a151c412411b82362072088c81d01ea20b440c81110db6046e04387c702360e740c4c4af023f1f642784111903a0c3418580f5105a021c3e380e9039a20942428111186a046e18680e10616009413a8a13023601446eb83188223021c3e381cd104a1244023811f02221a7c0c440f59032321c414897f061a183c18580f503d6009440b8af519860ef41e183b70ed2207400780870f8e03a407087e31a6234740a28149014e1e3405481cf0dc60a5e1fd89cc850b12141fb8a6284eb186c61f86b284bf135c254421d89c624c210cc5fd1519078e58583fb141235cc18741e186320c540be87b50de61cfc1fd8c6f04e9060e561825082f303fc0bc85370305077e27284d70f8e2834412417b847a07ac3e380ed01c205ec41284d9090a12ac605839d076e087430181e303c220220bdc1eb0f8e28341ab893f102e2fac0f587c7127e205c5c98101141a0d5c25881df09c600b4416817b0ffa08646a383b70806217c30b417b83d6096c414861b1a6e05ec6e885a70862228a12dc20b0e21077e12d87c711ce12a424281de84b708f440c41df904a12bc3dc81df14c22f8c0f5825b127e205a12dc33d06ae28320f2c243111a24fc40b8005104608f43e383211b3a2c540f282e1037e0e241ab84530152211211ec23d04b60c743fe825f010e12bc40e839d076e20a45598d630615097e12d831d0ffa08f404384af103a0edc4148ab315ed096e0db823d010e12bc40e83b907662814197423d89ce021c40e4233831e24ea10fc69706920fba0f8c19b0342166c0f282430c36118453781e98cba0af43a241e590521ff4446852082f71a5423e8de10d61058625e81810a7d011e04387c7001e20a40238deb13360c2c61d86690d2a07d4447821e808f021c3e3800f1052186c556881709220d4c22287e3008e20940808a0d06320d5c162807b105a1a8c36d897b039a0b842018b3a80f704041a9861b16320d943a1830916aa169c5e4876d0cda08f2023c3530fc611140df80870f8e003c414861b155a205c289849107ba121426b804715ce10ac21081610db620b43488b1902f60064296854914a62d5c361835707ee18dc31d876d09f219bc2bf858506661ff43d5838902d205243c683030c0208d412d825f03d208cc19c80a700f60a5a0bdc43b0ade05ec0b54161837e15dc2be852d08ae11b433384d305c225ea007c161102e003c43f4161801e1f640b041d78b26) (ReplayFast.packedGroup 6 0x24cc464424f8c7e0112125c6991771086639d800483db0f0443c40ab8156045c1148175119633ec0f641a7820204ec2b683390f061e0428f851b01a60862055c1a7045205d44d4835b137e011412580ab0d2e093c45c87d4849f12440f640ab913a02ac0588250849705d41148319020226a41ad8bab137e011431c89cb0d2e1ed438584330efa1e1455d86550cae2f3c09d41ff9576147c67e41a799f605d2081c103000905d611488cb02ea045c0d381ed942e24fc0fd81ef0b91069e1a688a482eb232c1148319175601140d387df1136040445081ff11560c940ba41a784520c644d4835b06ae26fc34b8637045218e47148005034e1f2c3ea8183069a0ba411f899b103e1f6c70a81110f9d069e714800501f604044e581a703060d34174823f103d069e426884f090a135c3448547099d060e36d86d50a8e152c3b5897b023b1f0c08087f282071dac1c740af834e028e0f7830a808b011408e805509be12c408b822912c223b424b85890a8e069c049c44f10ad015608e8045022e08a44d485cf063205f4057818311c21c6c02a83cd1c4a032c0814055935208a418c817d0146173c0228117023a060c17380930df2092c02a8267061d060e051865f0cca18841f184690eea060a051c2ef0145040e1f18abf0cc902be022811d015e0714114811713520c640be835704a20b8417588e1000a1c6c0818e2501960c3401589e106a6224c3f984e50e75040e114825105ce26a418c817d05de1bcc12781031a1d02be11489a90b9e0c640be88ed0b1219a42bf89dd023a213c4298c19020612e442386c3015e093c12881eb05de2e1428583411192099c01481ec815f097432f866516fa1884057877284bb38dc28541ed922221341db821d1b35069e185830d03f6170a0b3c06b005e246c5bb415f84ba001209dc86d0ad504764768589135208a418c817d008a045c08e81eb049a238438d813b1c4a032c187413b82fa040c0d3411d82be047447685890afe26a4114831902fa173c022811702ce040c0d3813b0499069e15d82ef0de6232413381fb061d059e121816705760bbc3df8765079e0f74230801110d2197209dc8ed0b0e19a44d48229063205f42e78045022e04ec0818167069210cc285834511bd059e5218665079e119c3b286ff030504ee0fd88ed0b1219b433489a904520c640be85cf008a045c68783fb0e3e1c5c712834908660d4c25c850902761444280415f91da161c3348229061a0c2c59c8d0f110504764768669008a045c08e8a390bd904764ee885313520d5c476866904520c6407d80450486057c08e80a9039607ac1a48353111a20fc3fb83771aa61e5c03f816710621c720afc853056e0aec4df87af049a094441f804110a6090c1a9888d0fee155444b812d09ce290c43a411d91da161c4d48229063205f42e78045022e1efc38587650ea20d241a98367113a0f441a283cf0dba207a022c56f17fa011205ac051016202d44eb83ed04ce1bd43af80f106120a6a022c56f0452272c022824302be23b418c83dd00a235fc08e857f0b0e03fc0f6801105ce07ac002845f003600a41f6845b152616ec69c8da9103d057e11489cb145623b42e783190b12165c1e780ff05ce1082022c56f0452171451588ed0632173c4e58589020203fc2cb82e711c21bcc28187290ec6011413383cf049e275c0148a1307da069c32d815f184517161148a2b11da277418c85cf0cd216242c3810101fe1ad4359889f0b2e10d446f8d750a2212ec44b45979afe2df45f7456f8b2e15bc2e288a50b8a17b61148d47061a032c4768267186619a42c489970d6a149448145c584860c8411487cb06920d441a987c9000a1f0c46781bf0db626a46a387df06ae03ec68883890a5a257c3b5456f84860c8411489a91a8e0d5c07d88ed0afe19a42c485c50faa2154219800510921f0c2f48a170f921f2c6a9856f06ee1f341c488f316ed17a613385c99672265a2e2caa50a3629ac3e189390f9600142aa87c88b872ce4377459793ba1f6a148c8c305221b62068c5810c7e27f44598345079e03443b287630e96184432e865f08ce0bc22cac2ef113911b6236857c8b270bb402343a9875229d46c0458389c622ba2b9cb5714ce13dc3b645338f0e1a1215ec667057a1972108c5eb04223822113c63f08c2119c22e85330a6e21442c38b1b17ce089a2b7c37703761ea43e082790292059438e87b910be12b433d898a8aab2cd4235860f0fde00aa1f5c3eb18c60f922a1c1011896206a106c1bf1a2d005e1068004802b005c0068015072d07fe11481ff1396186c5c0850305ce190432f453584220012120c9430481148629a8d3a89ff0f34334866b156e281a24ec5111a5a2aea24dc6910c861b1415d86648867147c5d9431b88c21df440f876107a625cc1f580ad004202ac2208941074103be08c877116d1038e071863f068a36542e4831b0b9e19a43368589058a1a2c24e849b15f203bc32e84331179134e24288810dee29845f1833e8967347c4f487b4894b2d7c002447d8a5a115e22b857888e71a8c1b686d088bf08a447683190b12140a117c3cd1a061c94080822d045e2472220c61b14dd10ee348865d0ae61b0a214c197128110863b186f285b30b7416c8158874f0c741d387af06de0bdc1c543fd8fd2073c37a43ef8c7e18f21f4c7f70c36))) (q (q (ReplayFast.packedGroup 6 0x1fcc62e897f0d661ae43fd868f0d120c943f58b450f861f9c38087e506da118453782bd0cba0bb431b81ff0db2066c44444299892166c00284290fd6188c35c88e30a3e1d7423082bd0cba0fac6358912885300143f8832f133e236c3e181eb19721f821c2c7bf0f11054e63584be829f000c07c407d860a0cf419f827902a6053c05385870c3e01f415a43139b261db4217895285bf00143f886a30ff600fc530828789b61fca118c4851101084617c821083b311941f641c186da1a8c36d82e30da61284551411986da1b6c301407187b6019c11886e10e7900163f381c103b200143e181c505d500160ec8243038201c43fd86910fce2ed400280f1142e04643f28527061e10dc175835706c60d940f582f905c608dc13c82df055a18dc307863c83b3070403887fb0d222ed43f081d90f8603c408c8afd0a4e367418781ef18aa140c18989ca83b31f8453581c100e21fec3f381c5005600fc2b587f3021b152408684df0aee0e1409741c180e21fec3488bb5000a146c24e8cab166a2c2c34586130e0e07043f0876711be343c07b8b9d12b5070603887fb0d2232ac3fb87e715aa0d445848b2d000a0be41f987f915520a1a038c00500e21f0c07881c10a3625bc3b38955147628741a887e1073a1fdc307852e838301c43e180f1142e1f9435187e706da001420186db0da625dc296870d0fe501c63f381d90fc20c740e081c50db606bc32a807083831f9c0ec87e1000a146c1758939086e07043d787e505f213bc21f844c83b31f9c002840314d6232c3f2836d0d4611ec2c2851b07061d9c5858a3f061203dc28c869b08f21a5455d866f155e076412682e10cb610a401545198c42146422e81970cce0b84015469b8fce00142018a6b11961f941b686a30b0a146c58583830e0e343c00284030fce29ac46587e506da1a8c2c28383061e039c3f3830f01ee00142018a6b11961f941b686a30b0a045c37887e90e521bd434d852d0db210fc3d7802b05c22e7234dc51b0ad227a40cb81a3005605c42b54585838a1b6c01586d30943152c2b5447b9b0e35d420f8c3317e21c1a226c2790ac10fbe13c80a684e32f4437441e188060fdc3fd803f0fe5076e0fe858504460c540ed82c103c1038e54b8add113900163f38437000a06bc0cb844d0f8611ec348827105c6146c2b489eb166a1464071861317cd09c623d8005035e11343e180f1032e048c17c824304e21f9415b8279061e03fc0f582ad0c1e0fba23dc005035e11343e180f1032e048c13887e50ff61a8c1b6847b0db625dc08e447b81e2046428d8c2f0ad227ac28c8409078111360cb800505f209c43f281c50f5e0c743fc851b06d209e41d787fb0d46255c1508305147e27ac3ce87f719761faa1d7c6bb16590016002824f0fc1001613887e114fe1fec22680450452351c4d48637058e05f443583670e9e1d7438c8005022e11ec2858c091c2a09441268b7d18ce0c243578621075e1282002c7c3000a1a660788b16889b09c46c3896f0fc211341858d0f0e9d113602282291a8e26a416380af020a0d9a138c4910aba1a5c2268ad5038a1a6450b80f7127e1a5c55681af04e207bc3f046998aba01c2336c0b10ccd19860228df1130d0ffe1ff8c6c83ab075445186e28cab0d441418b088b5307f42d44625906618943f5415f802e057a1e0c17f0a8109be1378c5d1b6e0f0444143118622285c0fb864b806e210a321c8951a2a128a319c27b014d09a64068c2f0f89090612082688b3307ac15a45558bf20cb2067c0cf0e090b562cc827f0c190b3e16a82cf0535060e2e485b6800b060c002416782ce0012108c2110009123e2aa8004851b123c00240c1851a030201bc037000918be4b380048c5b200c002462b96ee0012313c827000902e605c800488d711ac0024625919e0012141c2830009004e00980048c3f22dc0024217851a085a30bc7d10009179e2f380048a5f14bc0024209841200122eec5dd000900ee01d80048c2b2f040024007800e0012301c28d0f3d17fe70880048bfb37cc002406f80de00121a0c3410009016602c80048bf72fd400240bf817e00122fbcd39000917b667780048b9f1afc0024445851a11121bbc3770009172642580048b8b2cfc00242a1854200122e1c77f0009165e41b80048b171e9c00245878fa600122b7ca4f000915ae3b580048a632904002450193120012015c02b000912ce52f8004892f245c0024469925e001203cc079000901de03b800484f709ec00242a38546001213bc27700090a9e1538004854b0a94002429d853a001217ac2f500090bce179800485030a04002427f84fe001222fc28d0c65113e315800480ff01fc002427d84fa001217cc2f900090ace1598004855f0abc00242b185620012041c083000901f603e8004884318b400242ad855a001215ac2b50009083e1078004842b085400242fb85f6001217ec2fd0009102e2bd889887c70d4c37543c18c5236dc251439f86ae2604229434d85ba0e7a1a0c59916550cbe1a8830b18920c340f980e1051e2314137407586ba01d2175c437035f162c00240a1863a02840d787ac84f309e400242c7858e0ba61648314855706046f4429b8556001202ec3f70dc20f5403383db0462017439e425d88f214c434d840b0d86190c5b3868b09662d4c1978c8d13d21bcc3ad8027019a) (ReplayFast.packedGroup 6 0xee442f411b8d0600143f884a90cfa1f9c17c84d90fd6046c57084710a1a153c29680a7183a01dc0cb894e823700143f883bf10bd01ee3f3805507d21f9419d828104861fdc00287f1124a0cfc3fd867b0d4e00fc57087f30c3610ac11989bb0fd601ec12f8abb02f218f4068c63b063501ee01f87f3000a1fc406884ba80671f9c02a83e90fca1fdc00287f100f60c1418183370f3a236417c820f053600cc42f407b80aa0fa43f287f700f619c40f08cc9067a09e40ba80550fee07842c088b3022e0fa412180050c362aec06887fb0d121fcc08e8a0d045e096c08d40d180aa1fdc01f8c2b01a105d63f3805507d21f9417c87f70b0222cc12182e302ea186c3fd8cb70c7e02361b2863c80f7045c37b80550fee01ec46c87e700aa0fa43f287f7000a1fc417c808d0ff600fc3f9848509ae133c47c850712120f2c2c389fd08c612bc1ce83c7087a166469b408d8fce1b6c32680ce80f701543fb807b0ff6186c46c8abb046609fc0a080e102f6219c046427f8fce01541f487e512ae0a0413c87f70d46186c55d82430c7a18dc14886d91186154c4848ae1014e032421580a910ed08ce163865f05720aec18a407b822e1bdc02a82430fee00143f886bb007e05e411987f3090a135426783cb09b21fac230807b1a06186c0e6c85d0e8a199a0dcc349190d054e272831d10f904661ce8b290b19032e13f8596816b30cc41a893f155a24e41db81eb0c421db400884f50bee24f202ac1b91866046405a87e7000a054c29a82f900aa1f9434b86b50d6610d43b6860f09f6271415640558fce046417c8535037230cc06580b5000a01543078621055a09e417181750ff61a442b941758db62a8a0a9c119019602d43f387e1049e05d43fd87e50db6054c02a41b9960e046406580b50fce015430786ab0372054c29a82f90ff20ab413c82e3154600ec3fd81c386ae32da0a9c60f0fce1f841148045049e18dc32b87fb08e6093433981eb02a600442db41b980aa183c0658119016a1f9c36d87fb196e2d5c1ab852d0fce00143f8824f007e1f843f9853505f2121426b82ad04f20b8c2b78517003e18c41bc86f7126d01560658119016a1f9c02a86db0ff61a4465b863f16ae197c0c082bb049e18f202ac0cb023202d400287f103721fec3488cb70c7e2d5c32f843b03020aec26b80550c7906e60658119016a1f9c00286a306da25dc3f981530fd631ac0e68d950f860c4c0e2856f184626f43f04153800a1fc41db84e3064a12aa08cc3510196188c38087e5016a1f9c00287f118ba1acc35c897f0d1e19ac34a87fb0eda1b6c08c836d12ee10bc33a87f314f6160c0a987e1074e047209cc93f12721a34608820103e61db409c86f4819706e43fd80cb19e6070c00287f1050e1a0c2438489064a004c442428783721fec04a81e1016a00143f881d70d0a0c143ce803f078607fe39b87f2838700143f88af5019506e60f080b50fce033c065c7e51612032a067c6db02321a8c2ec81c0819702d400287f10b361a5c50b893f155a24e401281eb0c1e10d41a584bb0fc21fcc61981ef0eda21ec27b866f097a032c55740b5800a1fc42cd87e703fe10a43f5828f019e18b405a87e105f2070c2108ae1090e1a9c14381b903c2179c04a83c30a650a1e21487eb03fe070c30784610cba18dc537828f000a1f9c067862d08422b8455d80b50fc2166c1b68c010fe60f5c14383f3012a1252143c4610cba0af431c80a5184a008463383a10e8a147c21286dc838707fc3f380cf016a1f8417c828f08521fac00287f10b3611e430b81b90d460db403e81c2837311843f380050ff62cb43488965093a2d5c31f849b0ff210cc309866516361f0c38381a1015a1d7465283b1142502d605a84290fd60a3c0ff87e7019e18b4307842115c2118432e8637050e30ac3fd836d180206e43f9428783fe033c14780050fe21f9c316842115c21a9c24381e1012a1a143c380050fe20f0c25640cf8fca1a5c067860f0765033e05a84290fd607fc2cd87e10c2e1f9434b80051612285c49f8aad12723124012843504e61424371866f03a2129c2e580cf0bea1bc2139c025155a1a5c00180cd040e15543988882816b10a43f581ff0b3602d43f28b09142e1a5c49f8aad1892028c01284330c26118420a88bd12b61d040668cf904e60cb205ac28f08521fac0ff87e7000a1fc405a8479022e00143f882870f3a0f7c0648305089a0b7c0fd81ef037208a43774287800a1fc431583c3012a246c0dc828688f32bbc13e83031b46262c17e82ac816b0c8c14784290fd61f0c05a80e101fa26d205ac0510b3636745de84791a1e07bc3a784a104a20c5418c82bb06ce140c34880b4894308a437480951712334223ccb15124e2dea147c1ff0fce00143f881eb0a6a085400b87e10f3a0f7c064893f0fca0c14147835706da114c53f87fb0152294c16f83150a6e1f0c6ce86e8851f07ac0ff85350fc2005c10a879d127e1f9418280050fe20f7c147844d927e1f9416f82291a8e26a4127855e85bf078404a82df0d090a3e21487eb03d607fc29a87e1002e08543ce87e70192166c00287c3162a2dec02882e1061e03b41908223177a0e2414786e9032e1d7c66886dd076110a60ff80050fe20edc2568325800a1fc433f84870912057c3ce862b0842113c57041ff86a2188c00287f10852)) (q (ReplayFast.packedGroup 6 0xece2a8803686e70dcc01b437586ea00da1b8c371006d0dbe1b780368763153401b43a98aa600da1d3c43f006d0db61b68036873f1b3401b4377880600da1a0c6a1006d0cce34f8036864b1a2401b43118d4600da17bc4d911dd09be1a8826e81c7038c39142eb86c6358201fc445007d0b7e29283a885a72b4c20b4183802e11e202bc017030500860108056822b1a4436240cb8d4e231a061c6a5022902e621380ca80270c0c0094077818602e202cc07700b10a3e2c8828e820f0fdc37040bd817a041a067c23b019d04c618586b903d604c211ec23d00090b3e2a28036857703cc07288bc848b0d2449a422b8b12172a103cc890fa904c630789e4822b0a0425a40938a8e00da02ec4e700b901ee08a831d00f6001455288971936242c4bf862309062a6c2b7407b822a06dc4bf86230ade024c0d78081112e01ec41f4115863a090c08b8037074e1b6c08a815b036e0bac44b89ed10ea0c341858c49004a30cc02a84150dca0e8439987530df21c3c50980f90082014c00180cd13f2022c044820718220d9a08ac3a70db6001408a8cfb107d04561d386db000a148c1b6811510ea27ac1868c4918e2065c079826f0add045600283a70db6272444b84e700ce0c744f684c3026231e41c387af022a0c2c71582791a9a07ac2344093863a024a0dfc8cb10a620fc1228a6b037e2a9400241bf837e08aa122c491154a1d9c002864f036e091215cc69119360ae212ec50f04b90ae624780048523121c0f9416f82de00120b4c16900090a3e227862a850f0b4c30640818692020450b420d86a60d241a88005106606fc10683770c2a173c3c5428384f20b8c01d427f8b1233c2139c3bb0949061e0c384bb0225097e30086a907ee0f5a12dc1b109be1eb2122c437045711ac015421d863a0bdc1c4421986a225fa101ca6b101507fe21b884c83e7139425441ed8c3e083c14d41e1888a235c42941db81be20020e8c20f0bf5073671487fe83830edc10e815e82f30f444064175855636fa0b0c5f915e504ce4a38004823b15ac15a409385f20e4a02dc2cd030218f201fc9b9007e105a02ac6211a2500fe1bb821909520f7c03f8615095e08f401a82ce806f016c3ef803f006e015201fc05b0fbe00fc078811c807f024c099889b006e016c3ef830b061a30ec01280e909762284080831903a200fc3714133913600dc02d87df06a2188c185830d187600940f988c90f0612ec4508a0d02021acc335869502c100de01b811c824b1374092412b8342319c09440378256016c3ef80e901da0384078800502660c241978c491866215c01b88430d2e2ab444184330af607540e881538e4a35b2095c12b023904ce049830a8257016c3ef80e9007d0476049830c816b07bc111830f175a0c6201fc03f10ad01b63ca86f30c8e2ac202dc05b102a024c036847b113501b602d88150126234445581ed00b620542488093061a0c2c0f781fb03d6234445588db022e229c61989970bd203241108245048e01b46248a6f142618841d0406d89ca3634257892117c61e441a0893c80b705d4450806d115604ac44d811d0dbe0c740a980b50126016c18581eb026604bc52d887907ae03ec25484750cea12fc1e685da82eb04ac44d815312a104ae08e86df016a0baa036c09300b601b443c875704e901b6033811d13860014049830b0dbe080c036411d80b602d40a9811d00ce04ac2d6889a82a702d402d84e5113604ae1758856823b02d44fd813482370eec2f240cf876e21842448bf2816b016c4d5407189c20fdc038406f87120d5c3cd845280db06dc18e812b00dd016e02d89c3000a215c10f884311b200da02dc093061a0c2c0128c490486045c5968857063a30cc02d85230a3e0014372806d0e1e210c71482730a3603e202dc0930d7224e431182831085015604989c30616215c00288dd0406192a01fc00501260c441218c3b01e203b444d8a6b11a230cc01b88ab10861a5c556893f125224e431081ef11061c1c37a80b509f22682019c1bf000b00cc3f08a6b00aa1fdc01985e116aa1f843f380051432234433081e1007e1f0c6488d9d0aba34dc5848af703b610c42d48c83019e0ccc3fd403f800a1fc402a87f700661f8402d87fb007e1fcc26d861b07fd016e01987e100aa1fdc50c8005022e17845aa811b03b617a411087e50cc207843f3836d0d46033c02d861b1a6e2bdc55d85d9004e10c449187af170e110208dc0330fc201543fb855d11a1016e01987e100aa1fdc2f08661000a1fc430d8d370b4e0e742bf84af09ca136c2738b2d07ae1922019c0550fee1f9c00287f107d21f9401987c3063a236417c828300f615bc0e287af165a09e4351895706760a8433b830512121e7436c805b041e0b6c130407b86ae0db42298381062e2cb407d8152806701543fb85130fce01541f487e5000a1fc4019835706da04743fd803f073e1fcc0f0848509ae1a445314033823600cc03d411d82361f9c02a83e90fca090c3fb80050fe20d5c1b684530ff602a401f81790496306c1cf8315062e1fcc07d80fd090a22043f58461039a187440f822b1179046e02a88d90fed01ee3f3805507d21f9400287f105f20cec49b8279050209f403d83050f3a046c0e085310ff600fc0ff411b80aa0fa43f2833b04fa01ec182879d050209e43418117000a1fc4254811b09e2) (q (ReplayFast.packedGroup 6 0x29a05ec0bd0f9600d430d81fd15ee261c1bb8c9117f634dc5c085a7179221342bf83ff0a26135c2718c8307ae17c41cd8b7a850b0ddc199843e84fb0c4418141618ab6152c2ab816e827b15dc0968093150502f64008133006a07f4169830a80f70b741ba80a6806b00d403d8c890fb501ee05e8853006a0d4c03d41358c460f8a05ec811114e00d605e8cf3006902f601a80bd0fb60cbc01a813d026904e638086290c3204e209ec85300660efc42980351c5220fc1b68169071e05143d5413594d6204207ac033077e0db41c640bd90a602f401a40c586ae1e6c26e40bd86a229ac03d8810806b031401a83af0179031601a80c5010220fa062c853018a06ec0d580a70ad606dc229827907160cec0a48165064207442598796818b00d434880c5107e0d2409a87db06160c3407080ed058625fc0b4813702c20cb2062c85306f6214c1c780c50ad609f4241403590a600d407a80bd050a06dc1c08387037606ac3ed80a7022620fc34b8349142e24fc2198c49187630cc07688bd0fd2074c390813c82270c4415082790a960cec182816510be1ee414d403590a60a140dd81ab014e15ac26e81b7006a20fc1a480f5061607ac556860f056a0ab40b2808300fe09ec16b827709862b642018797082a0ec433b8113121d0a1601a883f06921a5c14287db06160c3401280e102d204dc5568329065a0b040b0c1d302c10a1601a883f026b0d2434b8853017a01ec408830d0d6602ac30986210616312401281ef12b500d607a885306220db415080c5037606ac2b580a704f2152c19d830502ca1e5c42f8035053503d642980bd112e03d43488ad505720d2441f41078712040e083856a81eb225c42980bd01ea2c9c41f40f5817a225c28d831106da03d43ed864f138e28743b381eb0c1e20440d782f9037606ac1f782ac81eb0a840db80c481af0dc42b540bd81ae20fc05e885301020efa06bc0d710a600cc08180c504fa0a8407a833b0d4e051456c856b01060e24259832082070cd444b8853006613945308be30205035e19a8897017a214c1df803306ae0df41bd883f01ae1f6c3488b470509035e27284af037e04d4097816907ea035c4fb801886f712d4229433590a600cc05e8335005620fc0c7c56b06fe041e0a2829c8207123c062c16902de05242c240bd90a600cc081883f06f6225c083838f0ad60bd40b4816f031e15e406284e3017906fe2728516820f214c0198103107e0dec44b81bf06ae1a5c08481070fb60a16506889f09ae0a12083c4e5095e15dc0b4816f032627dc28383c7020e10a21bdc853066b06bc4658810837f0d5c1a4869709ba23d425e410390a600cc08181bf112e12d4229838f0ad6156434181f3007506fe4298007066a0e3c17c81bf10210cd61bd802a820700cc35386a515b2020c0028335028a040a2e5c417071e0fa42b545a980a6284a2ccc6070c0a174a037c31d036e05a40a287ab00dd0c0e181848e8547053425e800508a60a8c19d4597903e22f407e8c568b1b0c44201833d082e17041bb4589810605ba2c3c74316c6048a2c2c07f0f2d15ce31f899c8abf06ec053455d838e2ffa2adc31106ea15622a5c31106e6152a2acc145067d155e03c80a68aab137c1f488cc8aa70fa43d5435f86ee0eec199828706bd154604a837713ca117c1dd8333013e13ec1eb454d80fe05ba2a5c2790679046e24684c9073101c608d80708657019c18e832a8a9329b4182854782920cfa2a2c14502d114c626d88fe8a4f00cc28bc517095d10b621689228a330f4441d4517878e05ba287c4a1100113ee049832508490de6049832506f113e61bb841489df204440689ad1009138603084dd86e20dbc05344c386820ccc56c44c186ee19e41a08333002a027a0c8c7c5135e1f220c5c191031511d60058306846308c423a844a897f0c740db83928747214c1d1861b13060b7c5df88130b490bde24284d7064a024c17b863088170dd405388d9097e0d4c63f8c7d0602311c5c6820503ea039420544bf80f205b225ec079000912d603c816e894b1f2c4b7884c853b001414e833a803b009c00e8a128943229c06f449b8c6e18f224ac60f0c4614d42db42f18c3610cc55d8aad11b21974233865f0b0208cc37382f1045a1d1c39f8bc30ef9123e13e8013029a0d0a241c145067511e62688475832210d2239c1490f6d11ae31b841488d30c2412644638c6e100a226c1490bd911060a68168887f02741dd842506be024c1eb443d8a06273a032c06508de01e4063405f828a05240a6861f00261edc02f807f03a2029c0de846f018d10ee21d867f091617fc2db443b8bee10ec1da8b010d4e130221dc5bb0b7e19e426085fe869b10941a68416839314b40498d77109d03162bb80c5035a029a0b5c0bd02dd056e0ad81c8810b056c042415782b6055a0aac15b02a900160b5800482db05b400241ad835a00120dec1bd000906a60d48004835706ac002407980f2001203fc07f000906ee0dd8004836b06d400241b7836e0012041c083000905360a68004828f051c0024145828a00120a1c143000905960b280048297052c00241498292001221cc6bb0dbd10d635d855688631aec2ac442f8d76194a214c6bb0ab500de36c8036884b1b3c01b44178da600da20ac6d1006d100e36a803687d3152c01b43bf8db600da1ddc439006d) (ReplayFast.packedGroup 6 0x98601a89c304c10a6e09982d2846308c4417429788f2132a13ac0a704f20cea118c82b053e213a10fc83d14a507862e985990fda0b6c21741a7816a367414b4193846201342254163942a20ca026c50702d100a60cd81a10aca064a010c04d005200d401081fd00b102260b2833a804300d40268029040a008202cc61b15760c3c07680588043186c55d8a3f049208cc289805903ea069c04481410556066c5de830902c630740108274834f18f40f081a108ce319c0d3812683c3140c0f0416185e20bf4198856a80c708a44d4831902fa142c4824029806a00a402681fd147e186c69b8af718122d5455d851f0efa1c1c18787930eba009c1d68a6f08c20b9c323865c804707f40114029809a00d464582050052013401a838702c2018c3ea87c505f2071c12487c8838f0db4089838880c7186c12481b7043e071c3ff836d00c60e241ac8804838f06dc0e3421f901620e41b6856e838f15bc4f684dd0b1211c403c82fe82c301340148205070e00d40b087d50f8a0be410f87c906220db413e861b022616241c98305038e1f340f5807f000a0cdc14d4393867e0cf40a68281161d044e1b681ab0376044a0b0c20500520c740db880b11e22ab43ff816102de01fc3b44387806a28fc026436f89ba0e3219cc4a71c4904ae1558c1c824b04ac0d08503024905661c3803a8257048c07e8503119204ac23383390c2102761bb809d0776056209fc315027e0c5a10dc35706e20dbc18b8a1f1579008e10d8022818b06dc18e80c50add09c61ab84dd062a0c5c054827086e70be425f43618356157a198c4dd03560e32178c38b072606ec26e41e190d60c5a092c141024900a60f08028841f0c9403f820f05660ad4305861f0752109216fc72f03db0c14226400d83da0584006876885070ddc24583b107aa13520d4c1a9028e05a20f6c14d02c205b403f878683d32d1442741b5836a06a405341bf860a058202cc30b02f60c3a01cc2b5055a01e403f83ab141500a60268575006a06fc02c83b9050600e412184910052147c423861b1576322408b831f0466144c0f485810b4a248c349863905e107a608b837707b607a442784d908960f54269839f1292027a0f4c31104862834392835704420b7c20a80bf0c6e05c431e40298c362aec61c8dd11c0200a4491836108ba06840cd819383d2199a01cc04d191209f41888323006a045c30d83b9037e118415e865d0c6e0c7c01c884f064a1054212819306e6102c0538149066201e40f687b68773013442683a3947e00d2141c82f13721a5c141893e80b328fc42685751916186c3e58aad105e01644238a6f074602c4007c233001d016613e84e709521a0c1ef837d077201621d1c31108c2307432e852d0c6e058433b842483670eec0614161836605821b0cabb0ada38042168c388507190c2cf8aac80c709f427380630d060c146a6878e80c706cc031837c838f16ac1ce885e837f02cc0ed41b3836a0df20c3caa503b5055e1d384f881af0efc0c38553071d02f617c838e809b06fc06b804d006a0d840e383bf017a236417c862e817b0d8418e88d906220efc141803b067a06cc33b80bd02ad0d861df838f05c20be43d583e9080618dc4ce432982ba1f220dfc04d06da00d40df81c78f7632120dfc035009a13740e388d90969061e1df8311082e19dc2c64157877e0c44141833d06760c140ab415d86921a5c50b83290d6e04dc0ae816881af08140c380d7009a00d41e3861b022e0efc0df838f07460d843ff43c7806a013430d836d155a1ffa1d1c3bf064218ba0dfc3bf037d035e0c38035022e01340fe8c7d04920c844e380d701ea20e21c7c033071d061e102818687370ddc19983bb0829061e059804d01ae00cc1df80350746061c40587c507360e3c2b583e90aee13a426f84ee830f013406b818700690e8e01983bf06ee061c405839b071e15ac1f4841706ea0c441a487fe873700cc1c3c4b509b9061e01983bf0c36061c1c781bf85c215ac32f83e908c5061e019836d06e215ac01589d511a104f626b809305ee061c2bb40d7809a00cc1df813d064200ec06b8392827b013401983bf09ca06fc257857d02d20fd409e4381877e0db401d437f8c6e00da1bac61b06e90df62ad854b014d0dd66c3830b0d721acc637852509450cd6099855b0a96187c053807908de1b5a16ec8b3103d098609981be80f7024c192831109f601ec20b404d809a081646c8034817b0b3c20b404d809a02ce4e18034809b081401a80bd05ba1f2c248861b155a0c7c289804d108e138c01f830b04ea1ae461d81f5108101364178233062202cc4278a0d0e4a04041ab822105be0cd4020804d04c221ac0b8861e866b049c45d886b08ca19b2059c3dd105e0c44192809306f20bdc1e5801f01f602cc18b831906ae21ac11082df006e05c420380be80730f744178311141a1c941ab822105be00e4170861f0cce05c4232886a85bf0c0c10787690a8e1eda01cc3570486098c130803900820ddc45d849b08290b7610280350266139416982d7895e0e7413a42af936e0aba102c84d040a0d4c01a83a30c1108164268035017a0e8c423861b109a2ab4417831100be0b5c3e580f1138e287416f849f03ea08142d084930d0e2e3448142d7826605a205ec0bd10010b0e62382ba817b229c05e880085830f5c1af41138226))))) (q (q (q (ReplayFast.packedGroup 6 0x125404c8321041209941ce828505fe0e5424d803302d205bc0a5814300f20eb42b580a704f60ab224dc321075e0b6404087c90c4a28543ff42d98112001a132c49504ca12242564265831200cc2a687b0841302541e3844f06120eb41428395029605a40b68921006606ac0dd82a709e20ebc05383f705b20e2a04cc09507e60cdc24982f908de0f1c3078099072a3204034409987e6097c1048099085d01a623783f3078e0eb417c8095066e052c0b481ab037601a4053823704c91256097840b002e08541ef84ac8027125400942998532004a08dc11b002501c60388012851f0a3c009443b8876004a139c273002504c609880128307060c00941198232004a067c0cf002507060e08012817302e4009416782ce004a10ac2150025126629a801284230844009423b8476004a1f5c58b0025008601083ea892f14bc00944938c2e004a247c62b0025120e2e4801280af015c0094017802e004a23cc583002511ce457801288df179c009446792b2004a0ebc1d7002503060608012823f047c00943a180420e82231c8350025117601086e288b300844b143e187c2004a22ac02112b5113e4f28012889b1324009444b98ca004a01ec03d0025112601087dc887f349400943f387e6004a216c5ef00250d2e1a58012812b0254009442989da004a212c59d002510860108cbc882b176c00943d987b2004a205c4cd002510162e88012833f067c00943ff898e004a168c2d10025057e0af801287eb2bd400943ef8bfe004a1edc5fd00250f265778012878f17dc00943c3980a004a1decd8d00250ee66c48012876f2a4c00943b598a6004a1d6c93d00250e8e2e28012873f170c009439399ce004a1c8c8d300250e1e60f801286eb00843b7435980421de219dc97d00250cde4c780128663125c0094327889e004a184c5bb00250bfe2d780128417082c00942138426004a179c42100250ac61de8012853f16cc009429d8b62004a142c3c3002509262da8012840b16dc00941fd8b7a004a0fac5bf002505ee2c8801282770ed4009412f876e004a092c5eb0025044631d86130cb9037e00980950b7a0d7c49e40a180260fdc26d831d036e028409787ad0f56042c11b83c881af004c04a85bd13ca24f41af85d50509035600983f30a6a0be418e826b09c20e42069c1c509ca05a4473829f13ee101400c40d18026025440783d903c102361a082cf090e112201ac013012a00d202ec111002501661e98a970ec606843c1813a806b16ec1de855080470db406b40218b36004e00980211936008c06f80d3006a01742c0802300260084046884d00b21f2c1e8884f0a62169202ec02301be008c0098021011a213402c87cb10020f44427805d01a2211a069c0231959016e0698ad680b3016c02c402381aa016c06a802300b3004c010869107a200d430d899b093a0344119851300b205ec0fa8124811306ac0dd856b08a6029c13c80890561064e0d5856a8047064c02d8193004600d20c9c0d503fa1f14010801307a21f5c04687d5032603443e741b98b1206e40b440d180421a4400980350c36118424e8233086605d4068865c8327004c010819309b20f6c0d581bb129220843f641fd81aa0814046801300420f4419383af06e506e60a68b0e81ab00d40fe80d481fb020c4a640d580421a4400980350c362bf45aa8433093a240458d80fc81671c6406a88c8811b0e8c009c035049202cc046829d109a00cc1028021037220e46c18b1903fa2d545e4876d02de052427a80830026216a0dcc03503720082124c29d011a202c1248205109a02cc019805b0bba05260b7816900fe05243d24129846610f4633858f02510926046829d006a092441c429d804200d414e861b163231b424c8a18853b00d414e837505a600d414e8c5f0166065c099823d0f960adc07889c70b4628a40fa8c6708790a760598033040a00d4179802b04920bf42b587ff028a114c14e42f3816600cc10281ae85af0c7417c856f06ae114c22c8314843f2a9442640fd8efa087a009c6a50025011e1778046811b023401a80210d2207f4121849115ee186c63e8d3718122d545e485a7073a1db42bf84f707fe1b0c31b8ddd11f902360468801011a03f40e284e5040a00d412489c30ffe0a7e5308303053d03f604687c5040a00d44e1803304921ffc248832101fa0a261ab810684c315142b5408d84c20234195803509c600fc16b4151863a0542046c0350c360084046826109c600fc4bf408d85e600d410282f904c2138c24882490f92016c046863705120f6c35482090c020fc451942f3840a00d430d802104c2138c4bf83530066016c2ee829e811b00d4010861b040a08cc04680fc853f05bc257816900fe05241ca40fd806a186c010897f06a62c6418b8a530496283407e80ff09ee14f43b6878318de2f22130c261006a008430d8691040a266c1a9829f0f9626e402d85dd05e208f40de82b705e608dc13c831f05fe135c4278a0d06ae0d9424d856085ff2f8c2578a61096e0e540a4845485e305bc0b4807f08e50a7e0108691006a266c1a9820500660a7c02d85dd02de05a403f81490f61016e01a80210c361a4410285810c7e32dc02d8b56853f0084348803513360d4c124861b040a1f2414f84d713c22834119810106ca161c31e83090d8227c214fc0210d2200d44cd83530a4d) (ReplayFast.packedGroup 6 0xddc1b68351013203a4535809681d300d406bc4e7033d026671583f3006a0c740678095036e02841c483d7082a027c12a80d280c3121c0658099076a108a026c015009a0184287809507e6004e009809d955a20ba030c04d06ee0184287409781d22012030c09507e60cdc24c846f0bba04dc0658394809b0ddc01a8061013a01341df81c50146025c45380d681bf0b3c2bb40d786a600d43ff86970d66183c148834703d6035a04bc3bf06220db42e5404d813a0ddc01a809706920d4c0db858901be20cc2308119009a0f2c1eb853107c90466193811913262b8a026c035036e16240308377012a0d7c571848706820134342850d02de06a40a580790ad6029c183838704ee0ab206fc13d0069025e0aa809d006a045c2488c4901be0c2c18681fb03de30cc02a83a108aa1a5c41988a7012e284a06fc09d006a0254188836d0542037c0b383d7091e060e6d7880881bf018401a831106da0a840b3898d01bd059e30782f3064e1ae4291800c81bf0ddc04a848f01be032c211415580c2027401a880501d20d241a987ff027b06dc2c4800d064e06ca098c09502422f5c04f40e988c200d408b849106160c346248c3300aa00943be83a10df61e4c5098053011602b45e6409d806a139c1ec840b013a121c239406186ee00d404a831d07e60cdc24c82f9026e09ac13184870682018411b82350d0a137405387af0846036c06c83b3032901de10b80c080d30d24231403580d2075c01a4069806a07ac03b8015093201a2070c3bf02c101a6190850f077e31fc0b0403580ee00540348035063e143c2058377012a0fcc19b8cdf061208d415883df072a030c1eb844305ee130406c868481870fcc1bb809501a6027a01ac06900ee005401a8321026a0d4407a808d861607dc0e64035877e102c1f9803480d301dc00a8069063e143c2058377012a0fcc19b8cdf026e08d41a08487011a0b3c448842280d301a41a980c3061a03a4068c8a70f89030e1df8377012a0fcc19b81370682121c04682cf0f0e105c286837101b60552034c3bf08160ddc04a8161027a0c841eb83f3066e11bc0348121046a0e5203bc077018607ac4cf830f0f96126407481da818701dc18f801501860cbc3e540c38f96143c644840b012a0fcc19b8cdf026e08d40684077802a01dc0f5899f0616005c10a83530186034404e829d0311027610a801709320ddc04a81dd072e0f6c12483ad06660eec143809c81a30f7c1a08921084613c40a583b10a19030e10a801707be04bc2564077802a02542058077133e29ac1a8832f040231243e2826f07e60cdc06487cd01a6097a03bc0c306a60d242058377012a0344070813100ee060a0b1c1fd0956218c1938e1c80ef02541bb840b01c201dc2784131881624840b384f081c30c2409b839d050a0d0424386850f0e1f240b187fe81a3102c1bb809507e60cdc249846f00d204dc1ca83410606038441940c38186322429188a702620fcc3e240c38816312461980550dca1cb404a80c301a2248409b8183812a12bc25483ad05fe121416040d1881613c4068816700ef12141bb8095095a0a141d682ff06660eec1af833b05aa13143d8803701b601dc0b44167890a02541a083b1101212b4286843f05fe036c0a383950ad6079c15640d188160254184844f026e0a143078341155a08cc40489130ed2316c32e40c38816025412183f3066e01a42378449039e0e5200ac0d1002a059c272803f03ca060c0618451089d07961f9850e82cf034400a83d103d1034600a87cb01a2059c0c1c50f0306075e0f5899e83070d2c307821882cf1f2c0b384990a1d059e2058231191212ec1fa884f060628341788357047a09e419e843f0ed1034664483d1065e076c427849308de0fdc068884701c3118408c40d387e602541a583090c0a0ac422f40a389ca067c0694097848e17a202bc4331866028c22c801d0619005602b8015012e07ac4cf80c3802e08541ef81f2812f33cc20584e5012a034c1a98265050a0c3407980e50522299c62384a9075a14a41ef85f307f9005602b83af002a07ac4cf81eb18fe06dc1e88017042a1624070830b0692025c4a2883b03da1e8204bc215002e0f7c24c84db07ee034414b84ab072e0a7c04b40159936059c679840b193606dc1e88691012a1624070813701020054438880d128a10cc57e85f3093a05d418d4015890a136c1fb829709560f2c2038015073a0bfc0618ced106504de18483c7075903860db80e1168a05a441d89e1026e07920b3c09507e60dcc0098218812f136c1fb810b151224840968435012e059a070c487029a01344ca405799e6015a04cc6a703ad015e02b81eb18fe015c00b821507be038404c829d0959050e16c8625121a1ffc3e48b1501920bbc0d340e1802e08541ef829f0959026602b84990642005c24a809504920e743dc849b006612ec0b4816f07ae052c0a18079054a07741d680a719ee0e2202bc495012a026424f820900ae038417f8993090503860e781fd03060e7404087ff10661f2457e8d9d142a01441f6846501c1015e24a8099093e08241cf81cf06420254227830900ae183c1ce897f069208cc2518033041a0a8c3ff87c9008e3674070c1a701c210f2251c233075e0f443128461142605d41f28c67152d127e1a98a670a52212413dcc890f89099622881fc8413)) (q (ReplayFast.packedGroup 6 0xc24102839d0c1e146c53a8b3480a30aac1ad8173183900d609d81f48013002400a803500a2146c5528b0b127210dc045838300ae1d9c07b80f104e201644f5806d032e12c4015816902de13ac05d8103150601fc035812d0f9101663e78059106501b623089eb0ace05dc03640578a361ffc402836d13d6065c02b408b954a146c49c843716160f64045876701ee03c41388099013e06dc015816f054e0a94212409f86ee02543e487d7062209f44f38131073a0f2c5ae852d006e0e9c2a487cd042a0c2204ccb0b096210141ff81cf0442078c0f8408b8ffe0db413e840504d201660db8057820600aa028c009002a00d41bb880b114e022c437846100b201443ea81b700ae24e44f58567107236e4296831106da00dc31b8a4305ce1652028c4b11b3a01440fc872518b2291462b85c680b3005423088a700b21f540db805713d6159c0bb8b2300d9015e00a88a714d6144404c80151072275434b8056813309f40a4405988c2014456e8bbd16de0162045c03500120f6400a880b114e29ac1bb808b01321f540db801502d205bc15f808300f2137404f83bb074e216c0d480a6813f0ddc26080368133005444980951b3a07e43928c57044204841e58749116a0aac23f86e88117005440584b1080a0ffc0e7827d044220e44ea8319142e26fc05780551866312407f82670b2d01b604c83d30eca1d8c395806d0116068a04cca2d01c6089417382e9148500d60048035086e010404bc377074e0262042c51b035e28740cb81b701e227ac3e74041954a0d840d74035802a00241bb8035112601041a8899f18920c34012826f1672340411083cb082901061f98377002a0254020886f07ae028404f860f0c6e2192020c2f9002a224c1218377012a08443ea8a0d03f20c6411082c5066210542f1804107960fc431b8c59024e1d2424b81a10ac6183c3a28662806b005401a832f0c461f5471483e300de20e201ac377002a124c30782f3064e216c1a083b1006a21bc2308aad0cba20e431b836d006d00d61ff8b31050500c6018803480eb051c00240098012005442681870d2210dc59a860f0925002e1ca81fc8013002400a80750016002400a83510c6a080c64d806e8017002400a808c8013002400a808501b2002c05c80c3019612c400a804d04ba025a065c01507e6126417c831d092e034c1318d71083a0aba05cc4b10186028400a8691057221bc405849d086605d42308afd02220c6a005c009002a002c042c60f05e60c9c58c851b10b5002e00a80cb00160284026851b12722c2c3e487ff0d32069a026c0811071002e0658009012a0f642e983ff05b6036c0268405083a002c05c83a3075e15ac17e8085035600ec074c18d02d1036e24c82f9092e0ab409d860b07f1032e06180a10642326c1d782d88143005424c82f90142125a061c4930069002620d84270012117c06180098012032c06d801500eb0d4464d863500ea20e206dcc9b036e1102065c01501960366043863506920ae428c40d38422034a065c00909ea109c20d804d01a6032c2588097802a1a4421980970c2602043ff883302ea2bf418d40d3802a0fcc17c831d092e112c1e240cb89160fdc004809519361a9c0db854d0a650026213841b0012117c00480c3802a183c64d809701830534151809d837606ac2298274812f1a444bf8b3513a900c604a83d903c100b600a809507e612640f083b680130024018802c811b10dc19787d4805b0cbc01640318012106c24580310a0a1a9c04b8015012a0fcc1e183ff1662177a018c48b07ee002400a80950d0a023401a84f301a600c404bc32f032100c624583f7012a032c3c3810f099e141c00a84270836025c06081eb00620c2c1a7816c812f35c464d816c811b0fdc04a848b0d0a106c00a83f3069610a412483c304260e542e980db0c6e14342968ccc8013106c00486710d4e124c046802d02f2025c04e408d89260c8420d8035075e030c00a81eb042a0c3c64e808c8187005404a80c303f9034e2a7818b099d030e213841b1ae20f1415a82b300160bd414540a19ae20ad2026c09507b2174c1ff82db012a0f6421785d28013005420d8095092600240168179013a09cc212809703d6005c02686750f4624dc286836b086102762498321002a0ebc64d82d9059602340d5821500fe047204bc015012a0f64212824903d6005c3dc80cb009b0c2c18780f113a900262498321083602541fb848b0d0a00d41d7804d0012326c0464009801211d2046c095002a124c1e281fd03d6005c18583490285018626880d90ca10136245800705b21e1c10a862702b60614223403587ee02541ec83d503ba109200ac0610a1e005404b804d06ee00d44cf808d03d606c40698099846e10b2046c09507e60cdc01a80cf09ca0ddc4cf81eb01a6030c184842d0c020f5c1ca810b04b1018600a809700c2013404c83510119026601a8077838a0efc18e855d06dd018604b804d002a02642878099012a00d41bb84e500c20c441df81c506da0e6c20b8157075a0fa403b846d014d025e0268015012e0284311809c8143143c04cc31106ee02541f983370132034c1dd820b07be1a143c38305075a106422f82488133025404f8035019e0cdc300818307ad025e026801506ee025c1a8808d1c560fcc01a80cf012a02841eb809f03ae034a04bc04d002a) (ReplayFast.packedGroup 6 0xd428d8211036e010401582e108f61d9c1148468808302ec5384017836e005a01ac03514d606dc31180410092033c1a880a6809300043118041024a0c74033808f04820b843d581710091010606b880a806b000410881b7002e202c4d48d47008a02ac12782c902fa20e413e886b015224041be860f0d020c1405c4017825e139c11d847310c628cc2c489210d0612245ba83eb02c5001e00b8437000e005c06e800107ba146c49c81af00821f240cb82b7185e03c42b48a1d16a625e41c18b4905562c6c2074007800e00d400b404781e225bc1878b5305260a540a08904806b1244046402f82fa21aa003c0170a3600bc19080bb000e022430782f3064e28740788b0e800f03040448006805f0be424c80350002049402c86730cf21a04017814d008d01262008000802f005c024404b970e1992024c0010faa0cbc024883913aa0c2c34b8a17127202ac5c88c491876009428f845d0a1208b40e98e0d0632016c19640498faa0cbc19180430062202a023c34310b20eac4b44031806a253401886730d02011c0174035893204941798034808f0534060833f01120dea021c0011b3a02d411480451352351c51582c702fa140c1fd88c9009606843a682510f6619141b34031893204941e38309040a04ec0504017802a005c1978a6b0f89005e0008015025e01a4018801702be0f2427a860f01821ffc1278062806304bc016402f8cf21a040bd8b74805b12b433a84ad10be19fc33d848707be123c14782f316e9005608f812f07c212b410983de802712641f04009991a2012003c00704c20e2422980790a0212f2000c001005a004c000800906a6272409a8015109a025c17183bf01aa0012009c001002600b600a8027954a006e453880a80270054000821f0002004c67982f909320fcc00a8095000a0c7404f401380020d541088015000b32741804001800a143c0008005002a000c0048033077e05841908013003215e4274816a803300cc1df8577002700cc1df83e9096a15ac26e838e800300142878005002a0004001c4370405000600280090026000401980150d2200ac170856b02e2020413088330ffe0b2c23d8afd022e04344f084770cde000c0178019005a0d6200cc22303de0932001c3a501ee2442000c0090066004c0028015101621bc348804d015e0064000800308261034309824b1632011c295877b1079000e00d811715fa009c1b2802f0e2600c400181ef01f20c3a013c01b022e2bf418a831704460414018802e80371a4402481fb04a60c3c021802707da116c32c865b022a1b0c58c883d0a721dec2954001822e2bf43488015012a224c26f83f700e2000400d8365005e00c400180b280631a4400a8359119219bc064848100620e8440f804f03b100be38187270de60694027846505de011c05b862100e5006e08b813f14c60c5c187807501f607ac096802f03f900061fb8afd0036000402481fb04a60c3c021802700ea298c1b2883d152e1efc1ba83e70f1219bc32c86c309fa14f203ac67b091a0c0c1cc40718d22104c309863b0496011c4d18365070900c6215894d060615343d24019901600cc19087d51b3a02d40388106802700142878cf3000a002400983d909d202640188033002a0134015856b05c202043ff883b08f602f400c82f3064e0a9c03a8ae2817b0a940b7401988ee1a4404a81f507260e742dc89e70a5a1abc58f8018813300cc04c80bb84c200aa05cc2730f49026600a80af0066026421240af85e60c9c050c0c110b5026600b8148805b184c31d865e80270024002832100660054009802d00db0b2c3e2806b96061ffa016c3d90131004e0198015000e01ac009818f0055004e01987d511260a245064005801200b403680a1015e0fcc04a8013012e08f400240a1801201b404b823d06ee00b41df80a1063a096c1eb841504420c5418c835701f6095c1c540a7917e20e2050c00900da005405380230141029e00483bf012e08f40ac406d805a0054004806d109a029c0998437000a02044174005802a001442640a7802a01b4426802d07e600243e5831f086e25bc24c89b9000a06b411e8237017d001600a802b0c3e05140028d71054e125a04fc28d076d01b6036802d001200cc00a8691013e028621b808a813f00540d780a113aa23a2047c369043901c61ab8453062e1b1405482c70a0500b600a8009005a027c04780a700e207fc4dc8015109a090c417884f0d2e11dc35a830d0a2a149407b80e71c1a075449f40a793720054252408f87e6025404780a7015f00540ff40a780ce13a413e8335060a113439e408f802a213404784451521023e00a827d011e0fcc3e5809389322134078896f109e0e444f784770d0d023e1bb809501260f5408d808e813f00240168097047a008c0328437002a022e09c883880cb0efc17c80bd00ca1372016c0150012027c016882f06ba07fc122402d802a00b409981ff0bba0bc2016c015109a0f7404a87cb0d2210dc045884f089a00b4249409f801200cc053806d013d029e0198150813f0fcc04c8cf3035d026600a809510721f541ae8a0d11260fdc1ea85d6811711dc080870d141a14ec1b187431aa2150a036c00919e600cc00a849305f20bcc19380c10056216a035c09507b210142e983ff060608e45364009801200544268095030e10dc1f9849900b3))) (q (q (ReplayFast.packedGroup 6 0x93c0048005001e33cc0e280010c7e001c348800b14462012007ccf30002001c002863f001e201400687c4801f000400280090c7e1a445ab8539001e0d4c619823f0e0e1cc400cc001089208b4115400f80021a445ab853b0a720004019863f05f206bc3488499000e005c30786130c420ad415487070eda020c3ae8a67041a0f342328020801b040467440058002002400281c5001a20345a3883b19e6126416b400d99e600341a980010d2218fc08a8b57188e30cc11f800e801b028c0e2800b101600ac086856a801700040e1856e800b0024002800d00021f5c31f8691196e1b0c0c08c89000232dc1ab880d05f2126431f8b47002e20ec30782b5055a002c04182810d4e2512002ccf30032001400484ba8033002401980190976010200cc4bb00020be424c80330d2200ac0848357009a02bc00580fd0569003e0c089d0801b000431186910ae604245ab8b1905ca0bb40c084f70f7e35f2004c0010032001c0078117004e00440218009001a264401b400980020d4c29188a700aa30cc6248a390012026c33482ab05b900360008461005e000408b800d0ffe0d2434b8a1700a201546198c491256220c00e83a10efa1bf450980a50f02014c2a08c60801b06dc1b68311054202ec4058589006a109c00640438002001c4028a6b114e011411480ab1a8e26a4320883302fa21ac28580a9120209341be860f03d61a041024027804e00a406280270486045c01bc3510c46359402a8c331892077c3be89150df61d744cf8421040216a2014c00108c20d4c29180551866312451c809b0ada19a40cc881f18e6309a013c007004e38ac714804a804f001c24c82f9018a33ec1a9852310661ae41b6860f009215ba007c019001e0c840138461006e010c19780288087276c13d403780021f14017ccf9045202ac6a389a91c2a00ba014c00f004e00a41b6804300b61ffa014c00108c2001c1178043101a016c19280570ffe202c18881c705c215ac33283a906fd009e00387cf00862012007c001000e00dc014802708c2104419783510c4601546198c4903be003c095881e806f00041a98523009e015451c8c331892026c4f5866903320b72014c2f9093201640148063056a00dc03c84dc80c70be4003860f064e021455687d50f92044c0dc403785f21264156826d006e1f24188800a806f0d2434b8a17186624ac441832d003a03346a2402988c20be424c8243000e00dc26e80a9037601e415a860f05e6199c15e802908e21d14063819b02fe239201bc00108c20be424c824300b608bc031883b064a019430782f3064e19740148ae30c6e14b41a0803680cb000419282b5055a01e404185c100ca00dc199834115c501961d883a90c662b8a031c46104860c44005860f14de08cc32e8637005214b415580370e8a19dc054837c8053118460e80290acd002e15082f909320ad403e807f0532002a02cc243000e1f3c02d883306da016202dc00106921a5c50b893f12de2ab402a8c33189230ec44180ed0af60754116815280b30be4003831100b20bcc19380c111ed01661508499056a01f403f878a809f32243e74043800202ac021404b80de20ca024c2ad04f21eba00cc001003218fc679804908c21994025824f02ea0bac3a2404b81622502024c007057202044194027865e1f3a00ccc9b004e00640008007036e1a4431f8cb716ae0ebc1ab804b000211841138804806b2d6c14781ed0f1d009e00c8c9b00020ebc1908cf3196e0d5c01d8193071500660138cf30002326c348804d05f2006408483af154d009e64d8027075e06dc18e84bf071a03a43d54031879a0082013cc9b075e33cc000849905f218fc1a2800704861a4465b8ccd08660d5c29b803b032e0d8400c82b70c7a183c30982ad15f22c6c13b86650ada00b405686af073a3344186830b194e20ca00cc49906c202740b285fa802f08cc31e4007803200c401a8007004e005c1954035800e005c27483bf038a00040978353060208fc6198c470576218c519821b045a11ac11540318032001c01883550422009a018c23b025e005c003835503820d4c132821507be11e200cc019000a001a00cc05d002f001c018801707ba006401a805906a60004114804519f6148c35a804f13520c64334866b059214842e6886b097227a201accfb0a4604bc11d8353000208a402286b914ce183c4d4831903fa0b240be81eb039621aa00cc017000e012401a80070032005a02ccaa5010d0126097823b06a61b24307898d03f900c600b8a31000e00c425883dd006a01241a9804f99f6148c35a8669000208a44d483190b9a0b340be83cf06ce1d543b24035954a202a018c0070033148c7018210802f001c00b8c8901a1005e0038019002e081a00cc125000e04bc291835306161ae40f5860f03e9005e1a98c9d0121001e0038031002e29ac0038031002e13a40248018802f00d421b8016806b00d400bc00109d200cc1088017101602ec3ff8b470031012612780008063001c0188a6b0002090c190824f01c100c6003803080831f1440580bb00d500c60188437006b00d402e880a806b0d44311897f0d66008c34b8015107100c6019805d006202ec0d7806c80630174405800100660194348863f196e1b0c0c080310c1e23ea018c4990066019409281f5025e00c40264007800e00d421b80070002) (ReplayFast.packedGroup 5 0x12bc4278489077a0e541e681cf061a0c2c01289b2801b003400184a0801b00140068351186601546248b4500061244005884f0dca1d640008461006100360058029001612440068001000626e4007884f192e029413e839d0059003e5a28004801b0024619805518921fa438a8735061a112400e814e8017000c0028001100200f44234009822e0012003c0011aea1c1c398830b04fe1122002c0030f963224001800b100229ac001800b1002001c3e5800500122134465882f04fa00341be81bd05e100360788681138e119c0fd81ef0251002600180010922017400f884706f2213c1e68d9506260022005c003000e0014005884d086e000c00087cb000a001c005884d01e2285c417800d108e007c0078001000600141be8683109a07243e58a79109e0c9403d80610ae2135437b8168801f06f417d802a801b000c188805f0006049424c843b0125002e00080030922005400f884706f2213c1e68d95062629a4004c003127220bc13e802d05e20a1411e87690a95001e00180010f960014003884d0012067407589f3116214744f58b53024610241e08d568013000c0ed8003000e21343e58009008e0002004c003000e21343e5800501e2000c24c851b0122287416889b90c1e0df403c82fb0569001e00187cb1912000c0ed80030f960cbc00180130aea000c00088470932090c3e58005063e016c117882f109e0c441928007069a0ec41d483ef0c3e00e2003c27d06220c9c10782de800b000c3e58c8919e6000c0008005049e2002002c0010006090c002884d0f9603c431f8691022a1b0c5da8b7f000e03c44b780170d5e184c54e80ee800b001400181da800b000c3e5800900ba0014000863f0006000425d800d109d002600187cb0486001e0008691086618fc3618537093a04241b180170c262be43f4881f0e6a068400c86af0ad9001642380038002002400581c5000a0efc00380770022003c00184e50b59003e0008077038a003c1ab836d06e215ac01589a910161ffc05183490d2e285c4608938801f01dc0e283bf001e0d4c4e4801b0616139406f81eb078e04dc1d6891a801f07141df838f05c215ac1f484030c6e115c332400b8002001c0048005003e002c1a98aa5047e30cc1038379009e32243eb830106160f3413f82c28017001c0048005001e29ac31183511c521acc01085930046002c3e440238012008c19080f4801700044cf8201115a13fc0054021800e20140118832801f00040048033000e00141df801f02c20c841c0803b035e0be424c835709ba01e415a860f0652057441c8a0d06f220ea005c00106a2007c3e4883b12de0de404540058002)) (q (ReplayFast.packedGroup 3 0x46001800f0872001400480010d2218fc552813300560b845ab847d0cc9003e0018009000a146c49c882f001e2a940df80090006001428d8939105e2a9413e87b705e201fc0e881b4801f002400080030706146c31f849d14ce1a4408a82d30d160d8c0cb8ac6801b000c00283530535002e0048003030d00260048003109900260028001001a0a44004824309ca29ac0f9805d077219fc244801107d604da004c003000a003c00684e5007e002c619823f188e1c1c38c8731061600040048013061a112407980e5045a0ce2009c3e3061a18643148db50585003e00280030002002400684e5007e002c2488b4503e6) (q (ReplayFast.packedGroup 1 0x22000c00f001a00440008009000600141218aa51866107c6ba8133000e1df401583cb0f02187c0b885550a7e213c6bb8975108e03ec27480670259) (ReplayFast.packedGroup 0 0x58001086e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477327 : (runProg 6 (evenMask 217) (s2477327,get4 s2477327 0) p2477327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h26 h27 h28 h32 h33 h44 h52 h56 h58 h60 h62 h64 h74 h94 h110 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2477327 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3984 u32 32),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u26 Z881 26),Z1866,(R u37 Z2719 37)⟩,⟨⟨Z291,Z4117,Z291,Z291⟩,Z1058,(R u57 Z2083 57),(R u121 Z2943 121)⟩,⟨(R u27 Z503 27),(R Z1233 u120 120),(R Z2299 u173 173),Z3372⟩,⟨(R u7 Z725 7),Z1642,(R u57 Z2490 57),Z3752⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4007,(R u1 Z39 1),(R u1 Z39 1)⟩,Z917,(R u101 Z1896 101),(R u62 (R u56 Z2767 56) 62)⟩,⟨⟨(R u71 Z330 71),Z4146,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1108,(R (R Z2142 u58 58) u170 170),(R u121 Z3143 121)⟩,⟨(R (R Z568 u44 44) u140 140),(R (R (R Z1444 u90 90) u91 91) u124 124),Z2344,Z3449⟩,⟨Z776,Z1724,Z2551,Z3868⟩⟩,⟨⟨⟨Z141,Z4060,Z141,Z141⟩,(R Z969 u91 91),(R u101 Z1941 101),(R u56 Z2813 56)⟩,⟨(R u71 Z367 71),(R u7 Z1143 7),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3231⟩,⟨(R Z625 u5 5),(R Z1497 u94 94),Z2408,Z3524⟩,⟨Z801,Z1757,Z2594,Z3938⟩⟩,⟨⟨⟨Z184,Z4088,Z184,Z184⟩,Z1017,(R u56 Z2028 56),(R (R u56 (R Z2882 u52 52) 56) u184 184)⟩,⟨(R u26 Z443 26),Z1182,Z2258,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨Z671,Z1569,Z2439,Z3644⟩,⟨(R u65 Z845 65),Z1822,Z2645,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3989,(R u65 Z21 65),(R u65 Z21 65)⟩,Z891,(R u37 Z1873 37),(R u101 Z2734 101)⟩,⟨⟨(R u7 Z304 7),Z4121,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1072 u69 69),(R u121 Z2100 121),(R u121 Z3037 121)⟩,⟨Z520,(R u26 Z1305 26),(R u101 Z2320 101),Z3385⟩,⟨(R u71 Z739 71),(R Z1653 u94 94),(R u57 Z2503 57),Z3757⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4011,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z926 27),(R u101 (R Z1904 u69 69) 101),(R u62 Z2773 62)⟩,⟨⟨Z334,Z4153,Z334,Z334⟩,Z1121,(R (R (R Z2166 u74 74) u110 110) u122 122),(R u62 Z3166 62)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1470 u25 25) u157 157),(R u62 Z2349 62),Z3472⟩,⟨Z785,Z1729,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3902⟩⟩,⟨⟨⟨Z157,(R Z4068 u32 32),Z157,Z157⟩,Z976,(R u37 (R u7 Z1971 7) 37),Z2843⟩,⟨Z387,(R u7 Z1149 7),Z2207,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z631,(R u62 (R u26 Z1507 26) 62),Z2415,Z3547⟩,⟨Z806,Z1763,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3944⟩⟩,⟨⟨⟨Z189,Z4102,Z189,Z189⟩,Z1021,Z2033,(R u57 Z2923 57)⟩,⟨(R u26 Z452 26),Z1194,Z2267,Z3320⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z1581,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3663⟩,⟨Z859,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2683,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3993,(R u65 Z26 65),(R u65 Z26 65)⟩,Z903,(R u37 Z1880 37),(R u56 Z2754 56)⟩,⟨⟨(R u7 Z316 7),Z4131,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1083,Z2117,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R Z543 u91 91),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R u62 Z2332 62),Z3413⟩,⟨(R u71 Z749 71),Z1657,(R u121 Z2519 121),Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4052,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z940 u3 3),(R u37 Z1910 37),(R (R Z2801 u120 120) u126 126)⟩,⟨(R u7 Z342 7),(R Z1126 u94 94),Z2170,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z596 u74 74),Z1487,Z2385,Z3491⟩,⟨Z791,(R Z1737 u33 33),Z2583,Z3916⟩⟩,⟨⟨⟨Z161,(R Z4072 u32 32),Z161,Z161⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 (R u71 Z1997 71) 101),(R Z2855 u120 120)⟩,⟨(R u1 Z398 1),(R u71 Z1165 71),Z2220,Z3259⟩,⟨Z641,(R u62 (R u26 Z1518 26) 62),Z2424,Z3610⟩,⟨(R u1 Z814 1),(R (R Z1788 u3 3) u33 33),Z2626,Z3949⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4106,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1044 u5 5),(R Z2058 u120 120),(R u121 Z2935 121)⟩,⟨(R u26 Z456 26),(R Z1203 u32 32),(R Z2274 u124 124),Z3324⟩,⟨Z705,Z1589,Z2480,Z3670⟩,⟨Z868,Z1848,(R (R Z2699 u120 120) u124 124),Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4002 u32 32),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z912 u90 90),(R u101 Z1890 101),(R u62 Z2762 62)⟩,⟨⟨(R u71 Z321 71),Z4135,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1100 u150 150),Z2135,(R u57 Z3116 57)⟩,⟨Z547,(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2340,Z3425⟩,⟨Z762,(R u101 (R u65 Z1703 65) 101),(R u121 Z2532 121),Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4056,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z956,(R u101 Z1932 101),(R u56 Z2807 56)⟩,⟨(R u71 Z362 71),(R u7 Z1135 7),Z2188,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z618,Z1493,Z2394,Z3501⟩,⟨Z797,Z1753,Z2590,Z3924⟩⟩,⟨⟨⟨Z179,Z4080,Z179,Z179⟩,Z1004,Z2022,(R u56 Z2869 56)⟩,⟨(R u65 Z427 65),(R u71 Z1172 71),Z2251,Z3263⟩,⟨(R Z651 u69 69),(R u27 Z1564 27),Z2433,Z3632⟩,⟨(R u1 Z827 1),Z1814,Z2641,Z3953⟩⟩,⟨⟨⟨Z287,Z4113,Z287,Z287⟩,Z1051,(R u57 Z2070 57),(R u121 Z2939 121)⟩,⟨Z462,Z1219,(R u37 Z2281 37),Z3351⟩,⟨(R u7 Z716 7),(R Z1605 u91 91),(R Z2485 u110 110),Z3703⟩,⟨Z876,Z1861,(R u37 Z2710 37),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3986,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u26 Z882 26),Z1867,(R Z2722 u181 181)⟩,⟨⟨Z293,Z4118,Z293,Z293⟩,Z1060,(R Z2086 u33 33),(R u121 Z2944 121)⟩,⟨(R u27 Z509 27),(R u121 Z1279 121),(R u101 Z2313 101),Z3375⟩,⟨(R Z728 u143 143),Z1649,(R u57 Z2493 57),Z3753⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4008,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u27 Z919 27),(R u101 Z1898 101),(R u62 (R u56 Z2768 56) 62)⟩,⟨⟨(R u71 Z331 71),Z4147,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1112,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1447,(R u62 Z2345 62),Z3469⟩,⟨(R Z779 u32 32),Z1726,Z2560,Z3896⟩⟩,⟨⟨⟨Z153,Z4064,Z153,Z153⟩,Z970,(R Z1957 u110 110),(R u56 Z2815 56)⟩,⟨(R u71 Z368 71),(R u7 Z1145 7),(R (R Z2196 u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z626,(R Z1498 u94 94),Z2409,Z3525⟩,⟨Z802,Z1758,Z2606,Z3939⟩⟩,⟨⟨⟨Z185,Z4090,Z185,Z185⟩,Z1018,Z2029,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨Z444,Z1183,Z2260,Z3317⟩,⟨(R Z676 u142 142),(R u27 Z1571 27),Z2444,Z3645⟩,⟨(R u65 Z847 65),Z1825,Z2646,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,Z894,(R u37 Z1875 37),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z305 7),Z4122,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1075 u69 69),(R u121 Z2102 121),(R u121 Z3039 121)⟩,⟨Z523,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3386⟩,⟨(R u71 Z742 71),(R Z1654 u94 94),(R u57 Z2506 57),Z3767⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4012,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u27 Z928 27),Z1905,Z2786⟩,⟨⟨(R u7 Z339 7),Z4157,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1123 u94 94),(R (R Z2167 u74 74) u122 122),(R u62 Z3167 62)⟩,⟨(R Z593 u74 74),(R Z1471 u157 157),Z2351,Z3475⟩,⟨Z787,Z1732,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3908⟩⟩,⟨⟨⟨Z158,(R Z4069 u32 32),Z158,Z158⟩,Z982,(R u37 (R u7 Z1973 7) 37),Z2847⟩,⟨(R u1 Z389 1),(R u71 Z1158 71),Z2217,Z3245⟩,⟨Z632,(R u62 Z1509 62),Z2418,Z3551⟩,⟨Z808,Z1765,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3945 u32 32)⟩⟩,⟨⟨⟨Z190,Z4103,Z190,Z190⟩,Z1022,Z2048,(R u57 Z2924 57)⟩,⟨Z453,(R u56 Z1195 56),(R Z2270 u124 124),Z3321⟩,⟨(R (R Z702 u94 94) u110 110),Z1582,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3665⟩,⟨Z864,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2689,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,Z906,(R u37 Z1885 37),(R u62 (R u56 Z2755 56) 62)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4132,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1087,Z2122,(R u62 (R u57 Z3110 57) 62)⟩,⟨(R Z544 u91 91),(R u27 Z1358 27),Z2333,Z3415⟩,⟨(R u71 Z751 71),(R Z1658 u94 94),(R u121 Z2523 121),Z3820⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4053,(R u65 Z68 65),(R u65 Z68 65)⟩,Z944,(R u37 Z1911 37),(R (R Z2803 u120 120) u126 126)⟩,⟨(R u7 Z343 7),(R Z1127 u94 94),Z2181,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z597,Z1488,Z2388,Z3495⟩,⟨Z794,Z1749,Z2586,Z3919⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z4073 u32 32),(R Z162 u3 3),(R Z162 u3 3)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 (R u71 Z1999 71) 101),(R Z2856 u120 120)⟩,⟨(R u1 Z402 1),(R u71 Z1167 71),Z2221,Z3260⟩,⟨Z644,(R u62 (R u26 Z1519 26) 62),Z2427,Z3611⟩,⟨(R u1 Z817 1),(R (R Z1791 u3 3) u33 33),Z2627,Z3950⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4107,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1046 u5 5),(R Z2060 u120 120),(R u121 Z2936 121)⟩,⟨(R u26 Z457 26),Z1209,(R Z2275 u124 124),Z3325⟩,⟨(R u7 Z710 7),Z1594,(R Z2482 u110 110),Z3690⟩,⟨(R u26 Z869 26),Z1852,Z2700,Z3972⟩⟩⟩,⟨⟨⟨⟨Z35,Z4004,Z35,Z35⟩,(R Z914 u90 90),(R u101 Z1891 101),(R u62 (R u56 Z2764 56) 62)⟩,⟨⟨(R u71 Z322 71),Z4139,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1103,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨Z548,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u62 Z2341 62),Z3427⟩,⟨Z765,(R u101 (R u65 Z1704 65) 101),Z2541,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4057,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z964 u91 91),(R u101 Z1935 101),(R u56 Z2808 56)⟩,⟨(R u71 Z363 71),(R u7 Z1137 7),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3211⟩,⟨(R Z620 u5 5),(R Z1494 u94 94),Z2401,Z3505⟩,⟨Z798,Z1754,(R Z2591 u122 122),Z3926⟩⟩,⟨⟨⟨Z181,Z4083,Z181,Z181⟩,Z1011,(R u56 Z2023 56),(R u56 Z2875 56)⟩,⟨(R u65 Z430 65),(R u71 Z1174 71),Z2253,Z3300⟩,⟨Z652,(R u27 Z1565 27),Z2434,Z3633⟩,⟨(R (R Z833 u25 25) u145 145),Z1817,Z2642,Z3954⟩⟩,⟨⟨⟨Z288,Z4114,Z288,Z288⟩,Z1053,(R u57 Z2074 57),(R u121 Z2940 121)⟩,⟨Z493,Z1220,(R u37 Z2285 37),Z3352⟩,⟨(R u7 Z719 7),Z1637,Z2486,Z3706⟩,⟨(R u26 Z878 26),Z1862,(R u37 Z2712 37),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3987,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u26 Z884 26),Z1868,(R u101 Z2729 101)⟩,⟨⟨(R Z295 u69 69),Z4119,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1064,(R u121 Z2093 121),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u27 Z512 27),(R u121 Z1280 121),(R u101 Z2316 101),Z3382⟩,⟨(R u71 Z733 71),Z1650,(R u57 Z2497 57),Z3754⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4009,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z922 27),(R u101 Z1899 101),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z332 71),Z4148,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1114,Z2145,(R u121 Z3149 121)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1449,(R u62 Z2346 62),Z3470⟩,⟨(R Z781 u32 32),Z1727,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3898⟩⟩,⟨⟨⟨Z155,(R Z4066 u32 32),Z155,Z155⟩,Z971,Z1958,Z2817⟩,⟨(R u71 Z369 71),(R u7 Z1146 7),Z2201,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z628,(R u26 Z1505 26),Z2411,Z3545⟩,⟨Z803,Z1760,Z2607,Z3940⟩⟩,⟨⟨⟨Z186,Z4092,Z186,Z186⟩,Z1019,(R u56 Z2030 56),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R u26 Z446 26),(R u56 Z1186 56),Z2262,Z3318⟩,⟨Z680,(R u27 Z1572 27),Z2450,Z3651⟩,⟨(R u65 Z849 65),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2676,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3991,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,(R u37 Z1876 37),Z2748⟩,⟨⟨(R u7 Z306 7),Z4123,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1076,(R u121 Z2106 121),(R (R Z3050 u91 91) u124 124)⟩,⟨Z526,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58) u154 154),(R Z2325 u110 110),Z3390⟩,⟨(R u71 Z745 71),(R Z1655 u94 94),(R Z2511 u33 33),Z3769⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4016,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u27 Z932 27),(R u37 Z1906 37),Z2798⟩,⟨⟨(R u7 Z340 7),Z4161,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1124 u94 94),(R (R (R Z2168 u74 74) u110 110) u122 122),(R u62 Z3168 62)⟩,⟨(R Z594 u74 74),(R (R Z1472 u25 25) u157 157),Z2382,Z3488⟩,⟨Z788,(R Z1734 u33 33),Z2573,(R Z3910 u32 32)⟩⟩,⟨⟨⟨Z159,(R Z4070 u32 32),Z159,Z159⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 (R u7 Z1974 7) 37),Z2850⟩,⟨(R u1 Z392 1),(R u71 Z1161 71),Z2218,Z3257⟩,⟨Z635,(R u62 Z1510 62),Z2420,Z3608⟩,⟨Z809,Z1773,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3947⟩⟩,⟨⟨⟨Z192,Z4104,Z192,Z192⟩,Z1023,Z2052,(R u57 Z2926 57)⟩,⟨(R u26 Z454 26),(R u56 Z1198 56),(R Z2272 u124 124),Z3322⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z1583,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3666⟩,⟨Z865,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R Z2694 u120 120) u124 124),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3998,(R u65 Z32 65),(R u65 Z32 65)⟩,Z909,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u56 Z2757 56)⟩,⟨⟨(R u71 Z319 71),Z4133,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1094,Z2124,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R Z545 u91 91),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),(R u62 Z2335 62),Z3420⟩,⟨Z754,(R u101 (R u65 Z1692 65) 101),(R u121 Z2525 121),Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4054,(R u65 Z71 65),(R u65 Z71 65)⟩,Z947,(R u37 Z1913 37),(R (R Z2805 u120 120) u126 126)⟩,⟨(R u7 Z344 7),(R Z1128 u94 94),Z2183,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z598 u74 74),Z1489,Z2389,Z3496⟩,⟨Z795,Z1750,(R Z2588 u122 122),Z3920⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4074 u32 32),(R Z163 u3 3),(R Z163 u3 3)⟩,Z997,(R u101 (R u71 Z2000 71) 101),(R u56 Z2862 56)⟩,⟨(R (R Z410 u25 25) u137 137),(R u71 Z1169 71),Z2222,Z3261⟩,⟨(R Z646 u69 69),(R u62 Z1520 62),Z2430,Z3612⟩,⟨(R u1 Z821 1),Z1799,Z2630,Z3951⟩⟩,⟨⟨⟨Z284,Z4108,Z284,Z284⟩,(R Z1047 u5 5),Z2064,(R u121 Z2937 121)⟩,⟨(R u26 Z459 26),Z1210,Z2276,Z3327⟩,⟨(R u7 Z713 7),Z1595,(R Z2483 u110 110),Z3696⟩,⟨(R u26 Z873 26),Z1857,(R u37 Z2703 37),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4005,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z915 u90 90),(R u101 Z1892 101),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z327 71),Z4140,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1105,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨Z551,Z1437,Z2342,Z3443⟩,⟨Z771,Z1712,Z2547,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4058,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z967 u91 91),(R u101 Z1937 101),(R u56 Z2810 56)⟩,⟨(R u71 Z364 71),(R u7 Z1139 7),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3226⟩,⟨(R Z621 u5 5),(R Z1495 u94 94),Z2404,Z3506⟩,⟨Z799,Z1755,(R Z2592 u122 122),Z3928⟩⟩,⟨⟨⟨Z182,Z4084,Z182,Z182⟩,Z1015,(R u56 Z2025 56),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨(R u65 Z431 65),(R u71 Z1175 71),Z2254,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨Z659,(R u27 Z1566 27),Z2435,Z3635⟩,⟨(R u65 Z840 65),Z1818,Z2643,Z3955⟩⟩,⟨⟨⟨Z289,Z4115,Z289,Z289⟩,Z1054,(R u57 Z2076 57),(R u121 Z2941 121)⟩,⟨(R u27 Z496 27),Z1222,(R u37 Z2287 37),Z3353⟩,⟨(R u7 Z722 7),Z1639,(R Z2487 u110 110),Z3743⟩,⟨(R u26 Z879 26),Z1864,(R u37 Z2714 37),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3988,(R u65 Z19 65),(R u65 Z19 65)⟩,Z887,Z1869,(R u101 Z2732 101)⟩,⟨⟨(R Z296 u69 69),Z4120,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1067,(R u121 Z2096 121),(R u121 Z3036 121)⟩,⟨(R Z515 u3 3),(R (R Z1282 u90 90) u91 91),(R u101 Z2317 101),Z3384⟩,⟨(R u71 Z736 71),Z1652,(R u57 Z2499 57),Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4010,(R u1 Z44 1),(R u1 Z44 1)⟩,Z924,(R u101 Z1901 101),(R u62 Z2770 62)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4152,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1118,(R (R Z2164 u110 110) u122 122),(R u121 Z3150 121)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1469 u25 25) u157 157),(R u62 Z2348 62),Z3471⟩,⟨(R Z782 u32 32),Z1728,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3900⟩⟩,⟨⟨⟨Z156,(R Z4067 u32 32),Z156,Z156⟩,Z973,(R u37 (R u7 Z1962 7) 37),Z2832⟩,⟨Z386,(R u7 Z1148 7),Z2202,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z629,(R u26 Z1506 26),Z2414,Z3546⟩,⟨Z804,Z1761,Z2613,Z3941⟩⟩,⟨⟨⟨Z187,Z4094,Z187,Z187⟩,Z1020,(R u56 Z2031 56),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨(R u26 Z450 26),(R u56 Z1189 56),Z2264,Z3319⟩,⟨(R (R Z699 u74 74) u94 94),(R Z1577 u32 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3661⟩,⟨(R u65 Z854 65),(R (R Z1841 u52 52) u164 164),Z2677,(R Z3965 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3992,(R u65 Z25 65),(R u65 Z25 65)⟩,Z902,(R u37 Z1879 37),Z2753⟩,⟨⟨(R u7 Z315 7),Z4130,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1078,(R u121 Z2109 121),Z3105⟩,⟨(R Z540 u91 91),(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),Z2330,Z3412⟩,⟨(R u71 Z746 71),(R Z1656 u94 94),(R u121 Z2516 121),Z3773⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4050 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z935 27),(R u37 Z1907 37),(R (R Z2800 u120 120) u126 126)⟩,⟨(R u7 Z341 7),Z1125,(R (R (R Z2169 u74 74) u110 110) u122 122),(R u62 Z3178 62)⟩,⟨(R Z595 u74 74),(R (R Z1473 u25 25) u157 157),Z2383,Z3489⟩,⟨Z790,(R Z1735 u33 33),Z2579,Z3914⟩⟩,⟨⟨⟨Z160,(R Z4071 u32 32),Z160,Z160⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 (R u71 Z1988 71) 101),(R Z2853 u120 120)⟩,⟨(R u1 Z396 1),(R u71 Z1163 71),Z2219,Z3258⟩,⟨Z637,(R u26 Z1517 26),Z2421,Z3609⟩,⟨Z811,(R (R Z1787 u3 3) u33 33),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3948⟩⟩,⟨⟨⟨Z247,Z4105,Z247,Z247⟩,Z1028,Z2055,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185)⟩,⟨Z455,(R u56 Z1201 56),(R Z2273 u124 124),Z3323⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z1588,Z2469,Z3668⟩,⟨(R u26 Z866 26),Z1846,(R (R Z2698 u120 120) u124 124),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4001,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z911 u90 90),(R u101 Z1889 101),(R u62 Z2758 62)⟩,⟨⟨(R u71 Z320 71),Z4134,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1098 u150 150),Z2126,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z546,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),(R u62 Z2339 62),Z3424⟩,⟨Z758,(R u101 (R u65 Z1698 65) 101),(R u121 Z2529 121),Z3823⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4055,(R Z87 u74 74),(R Z87 u74 74)⟩,Z950,(R u37 Z1914 37),Z2806⟩,⟨(R Z360 u136 136),Z1129,Z2185,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z599,Z1490,Z2392,Z3500⟩,⟨Z796,Z1752,(R Z2589 u122 122),Z3922⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4078 u32 32),(R Z164 u3 3),(R Z164 u3 3)⟩,Z1002,Z2011,(R u56 Z2863 56)⟩,⟨(R u65 Z424 65),(R u71 Z1171 71),Z2250,Z3262⟩,⟨(R Z647 u69 69),Z1553,Z2432,Z3613⟩,⟨(R u1 Z823 1),Z1813,Z2639,Z3952⟩⟩,⟨⟨⟨Z285,Z4109,Z285,Z285⟩,Z1050,(R u57 Z2067 57),(R u121 Z2938 121)⟩,⟨(R u26 Z460 26),Z1213,(R u37 Z2278 37),Z3328⟩,⟨(R u7 Z714 7),(R Z1604 u91 91),(R Z2484 u110 110),Z3701⟩,⟨(R u26 Z875 26),Z1858,(R u37 Z2706 37),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4006,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z916 u90 90),(R u101 Z1895 101),(R u56 Z2766 56)⟩,⟨⟨(R u71 Z328 71),Z4141,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1106,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3142 121)⟩,⟨Z557,(R (R (R Z1443 u90 90) u91 91) u124 124),(R u62 Z2343 62),Z3445⟩,⟨Z773,Z1723,Z2548,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4059,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z968 u91 91),(R u101 Z1938 101),(R u56 Z2811 56)⟩,⟨(R u71 Z366 71),(R u7 Z1141 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3227⟩,⟨(R Z623 u5 5),(R Z1496 u94 94),Z2406,Z3519⟩,⟨Z800,Z1756,(R Z2593 u122 122),Z3930⟩⟩,⟨⟨⟨Z183,Z4086,Z183,Z183⟩,Z1016,(R u56 Z2027 56),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨(R Z436 u74 74),Z1177,Z2256,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨Z668,Z1568,Z2437,Z3641⟩,⟨(R u65 Z843 65),Z1819,Z2644,Z3959⟩⟩,⟨⟨⟨Z290,Z4116,Z290,Z290⟩,Z1056,(R u57 Z2080 57),(R u121 Z2942 121)⟩,⟨(R u27 Z499 27),Z1225,(R u37 Z2291 37),Z3359⟩,⟨(R u7 Z723 7),Z1641,Z2488,Z3746⟩,⟨Z880,Z1865,(R u37 Z2716 37),Z3983⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477327 ok2477327)
