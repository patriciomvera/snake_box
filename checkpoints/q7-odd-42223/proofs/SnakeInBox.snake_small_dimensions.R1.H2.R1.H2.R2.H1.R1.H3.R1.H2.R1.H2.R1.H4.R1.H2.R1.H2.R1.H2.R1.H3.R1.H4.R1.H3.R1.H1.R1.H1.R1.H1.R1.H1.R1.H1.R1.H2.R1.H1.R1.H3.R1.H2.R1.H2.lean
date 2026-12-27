import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2475552 : Store4 := (node (node (node (node (node (lf 286739) (lf 11879702701) (lf 105784551419033653416149022) (lf 3178833)) (node (lf 10805715085) (lf 1613893) (lf 468430992672604198) (lf 139648446742556)) (node (lf 121506840682651) (lf 7315628109) (lf 9372022478413690945710) (lf 123159530176596)) (node (lf 1017911383730471075) (lf 122610110881991) (lf 1153061708850118878) (lf 1017911383730471075))) (node (node (lf 1122439) (lf 12550824099) (lf 53332555735073) (lf 3244399)) (node (lf 945853788618670227) (lf 8412634141899923931268) (lf 15638257893) (lf 12482895930)) (node (lf 6375858207) (lf 1712335) (lf 1153052362061512880) (lf 6375858207)) (node (lf 15570698406) (lf 119311307448473) (lf 3326211) (lf 15570698406))) (node (node (lf 1207006484530167821) (lf 1126002723126591642) (lf 9445746396616225063072) (lf 14228185172)) (node (lf 118207768879251) (lf 468418346611146760) (lf 7181459499) (lf 126456722931776)) (node (lf 53328528744465) (lf 5839167571) (lf 1126035161941164210) (lf 53328528744465)) (node (lf 1417261) (lf 14698569883) (lf 3244315) (lf 1417261))) (node (node (lf 1433745) (lf 96114251527134608856825886) (lf 7315693637) (lf 123155503644696)) (node (lf 10404368998033204142098) (lf 1486246157188972620) (lf 15906676909) (lf 125357748158536)) (node (lf 123708011454621) (lf 121510330785989) (lf 8255283293) (lf 123708011454621)) (node (lf 3288719399) (lf 123709890928845) (lf 3326257) (lf 3288719399)))) (node (node (node (lf 1335429) (lf 1450159) (lf 140202833862875) (lf 3244381)) (node (lf 11879587985) (lf 1459221260487163973) (lf 9076870068535266394278) (lf 109962706092076)) (node (lf 990879889489084556) (lf 14832738501) (lf 17248936169) (lf 123159664394326)) (node (lf 160535408902178) (lf 9076798002144061571222) (lf 141304358772929) (lf 160535408902178))) (node (node (lf 1122313) (lf 507942) (lf 53332622835744) (lf 3252619)) (node (lf 237593) (lf 1468229558850879559) (lf 15638241481) (lf 123157785346106)) (node (lf 14966579355) (lf 1712209) (lf 811091) (lf 14966579355)) (node (lf 1400875) (lf 1008925627905540248) (lf 3178765) (lf 1400875))) (node (node (lf 95118293049477) (lf 69823350956091) (lf 6778806307) (lf 15436144742)) (node (lf 963857191810515078) (lf 128107668906181) (lf 9224444023324234498218) (lf 1695939)) (node (lf 87046200935750735069642768) (lf 12470404365078758055954) (lf 139654554501334) (lf 87046200935750735069642768)) (node (lf 7315267629) (lf 6241869909) (lf 3277089) (lf 7315267629))) (node (node (lf 1433759) (lf 4362584096) (lf 127558718603460) (lf 94568469331996)) (node (lf 102814874558611) (lf 1925325) (lf 1957999) (lf 14228774996)) (node (lf 123708011454609) (lf 118761551708356) (lf 884828) (lf 123708011454609)) (node (lf 7449468971) (lf 1008927827197329612) (lf 3178821) (lf 7449468971)))) (node (node (node (lf 1335443) (lf 1450157) (lf 140202699612375) (lf 3244383)) (node (lf 188435) (lf 112713432342661) (lf 9076870067985174806694) (lf 117659287601196)) (node (lf 120957017759884) (lf 14832738445) (lf 17248919785) (lf 125359358771296)) (node (lf 1324114368627269666) (lf 123709622509781) (lf 3187075) (lf 1324114368627269666))) (node (node (lf 9731907717) (lf 67074370527258) (lf 141302345490593) (lf 10470088732)) (node (lf 1237015) (lf 8486430125394151096454) (lf 1925227) (lf 13087801408)) (node (lf 35736342749209) (lf 12396576851988690042896) (lf 2023635) (lf 35736342749209)) (node (lf 129204361732267) (lf 6241869907) (lf 3244303) (lf 129204361732267))) (node (node (lf 918828891648401540) (lf 69823350956079) (lf 15504023779) (lf 102264782405656)) (node (lf 17593863946248) (lf 8560262142083443769480) (lf 7315693645) (lf 15302418532)) (node (lf 106113677910169) (lf 14698602707) (lf 1007707) (lf 106113677910169)) (node (lf 96768634470540) (lf 6510321693) (lf 3211559) (lf 96768634470540))) (node (node (lf 2214731785) (lf 17181450400) (lf 61029942616135) (lf 109961632350236)) (node (lf 120409073901723) (lf 1925339) (lf 13503584176538449985582) (lf 15034081376)) (node (lf 1335331) (lf 52232641470535) (lf 69827176546398) (lf 1335331)) (node (lf 11745452199) (lf 1008927826794610844) (lf 3227975) (lf 11745452199)))) (node (node (node (lf 9463472261) (lf 12953460881) (lf 9371954918371161129118) (lf 3309923)) (node (lf 5570224147) (lf 125908377247941) (lf 7047274569) (lf 139649520484396)) (node (lf 6375612447) (lf 663631) (lf 1153052362330144976) (lf 139653278580836)) (node (lf 1035923583015338118) (lf 123709622509721) (lf 3252619) (lf 1035923583015338118))) (node (node (lf 13490069641) (lf 102816283967642) (lf 8302034753247350751392) (lf 1597575)) (node (lf 5838659603) (lf 468418346611163204) (lf 7315742763) (lf 116561118134336)) (node (lf 53328528777241) (lf 14027399313) (lf 2056371) (lf 53328528777241)) (node (lf 102816082649251) (lf 16846135515) (lf 3195157) (lf 102816082649251))) (node (node (lf 647215) (lf 69823216705583) (lf 15504007331) (lf 10201194520)) (node (lf 118757524684936) (lf 876621) (lf 15906726117) (lf 13893173320)) (node (lf 106113677893785) (lf 6241820755) (lf 17114816731) (lf 106113677893785)) (node (lf 129753983303820) (lf 105180088500219139439820828) (lf 3178801) (lf 129753983303820))) (node (node (lf 5436088337) (lf 1614019) (lf 61029808365607) (lf 117658213859356)) (node (lf 1286173) (lf 7315529805) (lf 16040911023) (lf 15436734566)) (node (lf 2886000675) (lf 51682885648454) (lf 9445881521099734106334) (lf 2886000675)) (node (lf 35737416622125) (lf 53332690001951) (lf 3244363) (lf 35737416622125))))) (node (node (node (node (lf 17314365458) (lf 106114751783085) (lf 105785658228184424664121374) (lf 3227987)) (node (lf 14026940557) (lf 55530505183301) (lf 495452590436827174) (lf 102266124582956)) (node (lf 121506572230797) (lf 14027432133) (lf 16040960233) (lf 125358553464916)) (node (lf 368675) (lf 122610110881943) (lf 1148555360443678942) (lf 368675))) (node (node (lf 1237127) (lf 12550824083) (lf 53332622934096) (lf 3285391)) (node (lf 204819) (lf 1630279) (lf 15638257865) (lf 13893058618)) (node (lf 10805829783) (lf 1695943) (lf 1153051262549885104) (lf 10805829783)) (node (lf 127555161342088) (lf 123709622395033) (lf 3350935) (lf 127555161342088))) (node (node (lf 95117487743109) (lf 1126002723126591642) (lf 1859683) (lf 14362402902)) (node (lf 118208171548823) (lf 119310502125765) (lf 16040960235) (lf 139650862661696)) (node (lf 53330676293657) (lf 6107603027) (lf 17114783975) (lf 53330676293657)) (node (lf 59926672416811) (lf 9224371956933029675162) (lf 3277083) (lf 59926672416811))) (node (node (lf 1695889) (lf 1581121) (lf 486445941139456068) (lf 125354526933016)) (node (lf 10404369013426501148690) (lf 1695949) (lf 15906480301) (lf 126457259802696)) (node (lf 106113677861009) (lf 121510599237829) (lf 8188166236) (lf 106113677861009)) (node (lf 4228259887) (lf 123709890928797) (lf 3244351) (lf 4228259887)))) (node (node (node (lf 1597573) (lf 12953460911) (lf 123710025195679) (lf 3277149)) (node (lf 14027071633) (lf 1459221260487196741) (lf 8781695141208057757862) (lf 11543371820)) (node (lf 120957017759898) (lf 15906480325) (lf 16040927441) (lf 125358687682646)) (node (lf 1368103) (lf 9076770979996205891734) (lf 17248821441) (lf 1368103))) (node (node (lf 40133852274697) (lf 507926) (lf 53332488618016) (lf 3187075)) (node (lf 696345) (lf 1468229559387799623) (lf 1908965) (lf 125356808634426)) (node (lf 14966579351) (lf 53331750395977) (lf 8188084306) (lf 14966579351)) (node (lf 10994736874783114616866) (lf 1008925627771322520) (lf 3244301) (lf 10994736874783114616866))) (node (node (lf 112711552835717) (lf 4362592303) (lf 7181492323) (lf 17046757502)) (node (lf 1253401) (lf 8560262142083443769540) (lf 1941613) (lf 14228676692)) (node (lf 88521357631641) (lf 14430150867) (lf 2056315) (lf 88521357631641)) (node (lf 97318390292621) (lf 6241869853) (lf 3178789) (lf 97318390292621))) (node (node (lf 1695903) (lf 4362469408) (lf 129757741859012) (lf 102265050841116)) (node (lf 120407060603027) (lf 1794255) (lf 69826438324327) (lf 14362001487)) (node (lf 7084274890716363292816) (lf 120960574963908) (lf 2089087) (lf 7084274890716363292816)) (node (lf 4228243495) (lf 1008927827197329564) (lf 3227973) (lf 4228243495)))) (node (node (node (lf 1597587) (lf 106114751766673) (lf 140202699612319) (lf 3277151)) (node (lf 221203) (lf 125908377215173) (lf 1908841) (lf 123156845821996)) (node (lf 2214846491) (lf 15906480269) (lf 17248919761) (lf 126458870415456)) (node (lf 11745419427) (lf 119311441764553) (lf 3195139) (lf 11745419427))) (node (node (lf 10268778629) (lf 67074169061402) (lf 123709890896033) (lf 11543830572)) (node (lf 1677910035) (lf 8486466157489704943750) (lf 7449976939) (lf 109964048269376)) (node (lf 53328528793625) (lf 14027432137) (lf 2023603) (lf 53328528793625)) (node (lf 102815948431523) (lf 6241869851) (lf 3260687) (lf 102815948431523))) (node (node (lf 253969) (lf 69823350956063) (lf 15772459235) (lf 105563317338136)) (node (lf 87971199107208) (lf 8560262142083443753096) (lf 7315693613) (lf 15436636262)) (node (lf 123705863954585) (lf 14430134419) (lf 1007675) (lf 123705863954585)) (node (lf 129754184655018) (lf 6241820749) (lf 3227943) (lf 129754184655018))) (node (node (lf 3288473609) (lf 140750441808032) (lf 61029942616103) (lf 10469629980)) (node (lf 120409073868947) (lf 1053962173398220994) (lf 16040943847) (lf 15301640271)) (node (lf 319523) (lf 52232641470487) (lf 69827176546366) (lf 319523)) (node (lf 16040452267) (lf 1826911) (lf 3342663) (lf 16040452267)))) (node (node (node (lf 13221568645) (lf 1581233) (lf 1843297) (lf 3178861)) (node (lf 10403111059) (lf 117111747289221) (lf 7047258185) (lf 105565599039546)) (node (lf 2080595991) (lf 647239) (lf 1153052362330144944) (lf 139653412798566)) (node (lf 11879637129) (lf 119311441666201) (lf 3260675) (lf 11879637129))) (node (node (lf 13490135177) (lf 137451504287914) (lf 9445746397716005191840) (lf 13422878792)) (node (lf 5838725143) (lf 360328107062231048) (lf 7449960547) (lf 117660629778496)) (node (lf 35736342732817) (lf 15101206673) (lf 1859795) (lf 35736342732817)) (node (lf 129205167022243) (lf 14832853147) (lf 3227925) (lf 129205167022243))) (node (node (lf 1216014783430770704) (lf 69823216705567) (lf 15772442787) (lf 13892780056)) (node (lf 972865490711134344) (lf 745551) (lf 15906726061) (lf 116561655005256)) (node (lf 123705863938201) (lf 6241820741) (lf 17114816699) (lf 123705863938201)) (node (lf 129754184654988) (lf 123709890978005) (lf 3244337) (lf 129754184654988))) (node (node (lf 5436219409) (lf 1630403) (lf 61029808136231) (lf 123155772080156)) (node (lf 6241394717) (lf 5436448781) (lf 17114718383) (lf 17046683727)) (node (lf 11476983971) (lf 51682885648406) (lf 1153061709118619886) (lf 11476983971)) (node (lf 35737416605713) (lf 69825498701855) (lf 3260747) (lf 35737416605713))))) (node (node (node (node (lf 1106053) (lf 11879702701) (lf 105785658223678075989245982) (lf 3277139)) (node (lf 11879456905) (lf 55531042054213) (lf 128108608413863) (lf 105564659515436)) (node (lf 121506840682637) (lf 14832771277) (lf 16040960209) (lf 126458065109076)) (node (lf 827427) (lf 9076798002144061571270) (lf 17249067233) (lf 827427))) (node (node (lf 1368199) (lf 102266595197074) (lf 53332622934048) (lf 3309935)) (node (lf 237587) (lf 56630687899719) (lf 1908967) (lf 116560715481146)) (node (lf 14966595743) (lf 1827023) (lf 1007715) (lf 14966595743)) (node (lf 15570616456) (lf 1008925627905638552) (lf 3178761) (lf 15570616456))) (node (node (lf 95118293082253) (lf 4362592315) (lf 6913040483) (lf 15033491552)) (node (lf 711652314142883974) (lf 110514274869385) (lf 15906726059) (lf 13423370312)) (node (lf 53330676293649) (lf 6107619411) (lf 17114783959) (lf 53330676293649)) (node (lf 7315234859) (lf 1810525) (lf 3326235) (lf 7315234859))) (node (node (lf 1302663) (lf 35738356162593) (lf 1062977070778040516) (lf 126454038577176)) (node (lf 102815008792731) (lf 1679555) (lf 130307497500845) (lf 139651399532616)) (node (lf 123705863905425) (lf 990910679573217476) (lf 999532) (lf 123705863905425)) (node (lf 7449485359) (lf 123709890863261) (lf 3277119) (lf 7449485359)))) (node (node (node (lf 1204359) (lf 12953460909) (lf 140202833862871) (lf 3342685)) (node (lf 7674638256168252833928) (lf 117111747322053) (lf 9076843046387410583718) (lf 13892943916)) (node (lf 990879889489084556) (lf 13758931085) (lf 16040927409) (lf 126458199326806)) (node (lf 6912532515) (lf 9076798002144061472918) (lf 141304291655872) (lf 6912532515))) (node (node (lf 145137145610249) (lf 311318) (lf 123710025212065) (lf 3219847)) (node (lf 696349) (lf 127008023060679) (lf 15638241481) (lf 126456320278586)) (node (lf 1318945) (lf 53331750395921) (lf 2056439) (lf 1318945)) (node (lf 96218878664867) (lf 1794139) (lf 3162383) (lf 96218878664867))) (node (node (lf 112711552966797) (lf 4362592287) (lf 6913024035) (lf 85772107743256)) (node (lf 2214797335) (lf 8560226109437932765320) (lf 7315742821) (lf 14362894422)) (node (lf 106113677910173) (lf 14698586323) (lf 1040507) (lf 106113677910173)) (node (lf 130304007577771) (lf 6510321749) (lf 3195173) (lf 130304007577771))) (node (node (lf 927837191354318982) (lf 12953452704) (lf 129757943210180) (lf 105563585773596)) (node (lf 120409073885339) (lf 1925327) (lf 69826438291503) (lf 14362992726)) (node (lf 8265006124671624773776) (lf 120960776315076) (lf 69827243663423) (lf 8265006124671624773776)) (node (lf 7449468967) (lf 1008927827197264028) (lf 3342661) (lf 7449468967)))) (node (node (node (lf 1597603) (lf 12953460909) (lf 140202699579551) (lf 3318163)) (node (lf 679955) (lf 117111478853765) (lf 7047274597) (lf 125355869110316)) (node (lf 2214846487) (lf 8707854109071898083468) (lf 17248886993) (lf 139653010145376)) (node (lf 15503515811) (lf 119311441764505) (lf 3219847) (lf 15503515811))) (node (node (lf 13490004101) (lf 549473243359428634) (lf 141302345441441) (lf 12483354682)) (node (lf 2080579607) (lf 1646665) (lf 7315742819) (lf 12885549120)) (node (lf 53330676293663) (lf 15101206733) (lf 2056419) (lf 53330676293663)) (node (lf 129204227498147) (lf 14967087323) (lf 3326223) (lf 129204227498147))) (node (node (lf 647185) (lf 4228341791) (lf 15369789603) (lf 13087473688)) (node (lf 972865490711134344) (lf 647245) (lf 7315497005) (lf 17047249022)) (node (lf 123708011454623) (lf 14698569875) (lf 8523833403) (lf 123708011454623)) (node (lf 1062946280693907596) (lf 6241820701) (lf 3326247) (lf 1062946280693907596))) (node (node (lf 5435957257) (lf 140750441808032) (lf 57731273252903) (lf 13892812828)) (node (lf 981871590655615122) (lf 1679437) (lf 17114718443) (lf 15302516836)) (node (lf 352291) (lf 47834326425623) (lf 69827176415294) (lf 352291)) (node (lf 16040452263) (lf 53332690034775) (lf 3162443) (lf 16040452263)))) (node (node (node (lf 13221601413) (lf 1450129) (lf 53332690051153) (lf 3244397)) (node (lf 14161207443) (lf 125908377182341) (lf 15638257893) (lf 13087752250)) (node (lf 4228112407) (lf 778319) (lf 1071986469257216176) (lf 4228112407)) (node (lf 15637733513) (lf 123709622493385) (lf 3285391) (lf 15637733513))) (node (node (lf 7379382255801213173892) (lf 137451504287898) (lf 9445746397716005126304) (lf 1105999)) (node (lf 10256777031044749778962) (lf 468414498119122952) (lf 8255299691) (lf 123158187999296)) (node (lf 53330676293661) (lf 8265082710607389065360) (lf 1859763) (lf 53330676293661)) (node (lf 1053937981860438178) (lf 14967070931) (lf 3326229) (lf 1053937981860438178))) (node (node (lf 1187975) (lf 8523341871) (lf 1876069) (lf 116558433779736)) (node (lf 118757994471560) (lf 876623) (lf 130307900350637) (lf 117661166649416)) (node (lf 106113677893777) (lf 50583239802948) (lf 16846250171) (lf 106113677893777)) (node (lf 1433647) (lf 123709890977949) (lf 3260721) (lf 1433647))) (node (node (lf 2951695242168969035784) (lf 1728707) (lf 495453140528414790) (lf 125354795368476)) (node (lf 414348759850500108) (lf 6241755205) (lf 140203773485287) (lf 17047347326)) (node (lf 12013854883) (lf 47834259308566) (lf 1153061709118619870) (lf 12013854883)) (node (lf 1369129474381430828) (lf 69825364451415) (lf 3293515) (lf 1369129474381430828))))) (node (node (node (node (lf 1204357) (lf 12953460911) (lf 123710025195735) (lf 3178845)) (node (lf 14026940553) (lf 1459212463857270853) (lf 9076870068535266394310) (lf 13087637548)) (node (lf 87971467575436) (lf 15906513101) (lf 16040960177) (lf 139652204838996)) (node (lf 827437) (lf 8191327264458147414166) (lf 17249067201) (lf 827437))) (node (node (lf 1630343) (lf 4228177943) (lf 436900847076114464) (lf 3342703)) (node (lf 696339) (lf 1468220762757857351) (lf 15638257865) (lf 117660227125306)) (node (lf 10671579287) (lf 1958095) (lf 1007699) (lf 10671579287)) (node (lf 15570698376) (lf 977398781112287384) (lf 3211529) (lf 15570698376))) (node (node (lf 112711552868493) (lf 35738356244511) (lf 7181475939) (lf 15301927012)) (node (lf 963857191877664902) (lf 128107668906183) (lf 16040943787) (lf 1597519)) (node (lf 87045020344130017658339344) (lf 5839151123) (lf 16577781975) (lf 87045020344130017658339344)) (node (lf 3288702989) (lf 6510321755) (lf 3178785) (lf 3288702989))) (node (node (lf 1433735) (lf 4362584112) (lf 129757943210210) (lf 139648178307096)) (node (lf 120407194837147) (lf 1794253) (lf 1067481769849749676) (lf 14227767375)) (node (lf 123708011454617) (lf 120960776315090) (lf 999516) (lf 123708011454617)) (node (lf 4228243499) (lf 121510330736797) (lf 3350935) (lf 4228243499)))) (node (node (node (lf 1335431) (lf 11879686289) (lf 140202833862815) (lf 3211615)) (node (lf 1204243) (lf 125907840344261) (lf 9076870068535266164902) (lf 116559775957036)) (node (lf 120956816408716) (lf 15906611405) (lf 17248936145) (lf 139652339056726)) (node (lf 6912598055) (lf 9076798001593970114710) (lf 3162371) (lf 6912598055))) (node (node (lf 145140366835721) (lf 67074370527274) (lf 123710025179297) (lf 10201653272)) (node (lf 1243039678521868306) (lf 7896134315035445444742) (lf 1908937) (lf 139650460008506)) (node (lf 35736342749213) (lf 53331750363153) (lf 2023651) (lf 35736342749213)) (node (lf 102816082665643) (lf 6376104027) (lf 3211535) (lf 102816082665643))) (node (node (lf 918820095555379332) (lf 8523358271) (lf 13060772241828668530722) (lf 94568200896536)) (node (lf 2214797321) (lf 8560262138234951729288) (lf 7315742765) (lf 15033983072)) (node (lf 123705863954589) (lf 14295916691) (lf 1007723) (lf 123705863954589)) (node (lf 130303739125901) (lf 6510321741) (lf 3227941) (lf 130303739125901))) (node (node (lf 1187857) (lf 17181450416) (lf 1892455) (lf 13087506460)) (node (lf 102815008776339) (lf 1794243) (lf 13503516619794991923246) (lf 15033172047)) (node (lf 8265006124671624741008) (lf 1761367) (lf 69826438225983) (lf 8265006124671624741008)) (node (lf 7449600047) (lf 995415378645057692) (lf 3211591) (lf 7449600047)))) (node (node (node (lf 873787397950718084) (lf 11879686289) (lf 8265145767599913156766) (lf 3342687)) (node (lf 1812127763) (lf 125907571875973) (lf 57731273498697) (lf 126455380754476)) (node (lf 4228128799) (lf 1695823) (lf 15638077617) (lf 126459138850916)) (node (lf 15503581351) (lf 123709622509769) (lf 3227907) (lf 15503581351))) (node (node (lf 10268844169) (lf 102816351084699) (lf 9445746397716005191888) (lf 12886007872)) (node (lf 5838675991) (lf 44535120453701) (lf 8255283307) (lf 13893107776)) (node (lf 35736342732825) (lf 15101206729) (lf 2056403) (lf 35736342732825)) (node (lf 129205167038635) (lf 14832853203) (lf 3178773) (lf 129205167038635))) (node (node (lf 647199) (lf 8523341883) (lf 15772475619) (lf 109961363914776)) (node (lf 118757994471574) (lf 745549) (lf 13429720636300764741676) (lf 13422420040)) (node (lf 88521223381137) (lf 1744981) (lf 17114816747) (lf 88521223381137)) (node (lf 1062946280693907596) (lf 6241755165) (lf 3309867) (lf 1062946280693907596))) (node (node (lf 3288604689) (lf 140750441808032) (lf 61029808365639) (lf 116558702215196)) (node (lf 981886983952621714) (lf 6241787981) (lf 17114718439) (lf 15435874383)) (node (lf 811043) (lf 52232641372183) (lf 140204310388959) (lf 811043)) (node (lf 1450033) (lf 69825498701911) (lf 3195211) (lf 1450033)))) (node (node (node (lf 107761535877253) (lf 12953460881) (lf 53332690051105) (lf 3211631)) (node (lf 12013756563) (lf 7822338331541218279556) (lf 128108608659657) (lf 109963645616186)) (node (lf 6375596055) (lf 909391) (lf 1153052362329948336) (lf 6375596055)) (node (lf 11812520072) (lf 123709622493337) (lf 3293443) (lf 11812520072))) (node (node (lf 1207006484530069517) (lf 137451504222362) (lf 9445746397715736690848) (lf 1695879)) (node (lf 87421443301523) (lf 468418346611163144) (lf 7449960491) (lf 125357211287616)) (node (lf 35736342700049) (lf 1728595) (lf 1728691) (lf 35736342700049)) (node (lf 1053944579064422562) (lf 14967070875) (lf 3227927) (lf 1053944579064422562))) (node (node (lf 1302673) (lf 8523341855) (lf 7315693667) (lf 117657945423896)) (node (lf 1269787) (lf 876635) (lf 15906676941) (lf 123158724870216)) (node (lf 123705863938193) (lf 119311307530437) (lf 16846119099) (lf 123705863938193)) (node (lf 3288719403) (lf 121510733455517) (lf 3309873) (lf 3288719403))) (node (node (lf 9731940489) (lf 1859779) (lf 495453140528414758) (lf 126454307012636)) (node (lf 88521223397517) (lf 7315497029) (lf 140203773452463) (lf 117661971955796)) (node (lf 15235113123) (lf 51682885550102) (lf 1153061709118554334) (lf 15235113123)) (node (lf 1369121227842879504) (lf 69825364418591) (lf 3342667) (lf 1369121227842879504))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8aa38ec29306c9 0xdf238fc0bb049a 0x53c0364721816e 0xf141b5472382be) (w 0x16b431585d88e4b 0x1dc393c05b03fe 0x99c134818f0e53 0x154c2b2472b8452)) (q (w 0x1cbe04381a28e5b 0x1cc600185a30b41 0x17e2399c4cb0ac9 0xc17085970c52) (w 0x1cde0c386e08e6b 0xc2ccc5990b2d 0x164c31685ae8e73 0x9a239dc00300b6))) (q (q (w 0x21c291473d827a 0x1cfe255821d034e 0x76a3a0c3550a81 0x50c1344743808a) (w 0x5540b4806c8e8b 0x1d2610881a08e8f 0x61c23f86890316 0x132c23386e1088a)) (q (w 0x1cda3a5c4e90aca 0x844283868908ce 0x62c0d085078a5e 0x13a43a5852508fe) (w 0x85413947378a5e 0x1d360c581a28e97 0x1b8a3a7c17b0331 0x15f42bf84f70e6e)))) (q (q (q (w 0x1fe03f81da8e6f 0x18ec01e801903b5 0x60407780168033 0x3bc11e47518486) (w 0xcc3a881b3002e 0x1b1403f806d0032 0x14cc297863b0db2 0x1b840ce81870d12)) (q (w 0x11404640198956 0x640c5819e80ff 0x12ac370844508fe 0xf4421240198dc6) (w 0x53436f8671033b 0x16c037806d02aa 0x164c12a85950b5e 0xdd41b880030456))) (q (q (w 0x11fc295818f068e 0x1b5c222818508fa 0x4b42a9863b0db2 0x16560b1806c82ab) (w 0x5543a8c4ab0dc1 0x1caa0aac6dd04e6 0x8bc1348115038a 0x1acc12285650456)) (q (w 0x6434f855302aa 0x13a436b857d0a8a 0x143427b86e309f6 0x662bf87370a06) (w 0x8ac13481150e55 0x16c2d185b482ab 0x15a2286c5f30a07 0x16d626585a3878a))))) (q (q (q (q (w 0xbc2d6862b0b49 0x54413a472b80b6 0x165413a47378436 0x18ec36c821b0e6e) (w 0x6340fd873a8b2b 0x9a40488115031e 0x554115822904ce 0x63e0b2806c82ab)) (q (w 0xbcc03680f10485 0x68418580370e9e 0x141c2348467034e 0x14bc31d86d90d8a) (w 0x554122869f0a66 0x1b8c27a84fb0dae 0x1acc249857d09ee 0x125437084fb0b2a))) (q (q (w 0x642bf84f70dc6 0x5561a783668033 0xbca283c34b0709 0x148a2cac3e507ba) (w 0x138410b81db0106 0x1d561a583888ea7 0x3123abc3f70849 0x1222062c1270136)) (q (w 0xe2a3acc4510942 0x93c133475b8696 0x1d7e1f183668ebb 0x1d8629d835f08d1) (w 0x17da3b1c28106d1 0x16c17085af0c5a 0x1d9e12b85748ecb 0x36a3b4c12901e9)))) (q (q (q (w 0x59c388476b82ce 0x18d400b476d8d7e 0xd3c050469d8d3a 0x1904374806c8edf) (w 0x1dce29d83648ee3 0xf0a365c6cb002d 0x12b40d147758816 0x84410d86848eef)) (q (w 0x1dee2a283888ef3 0xd9a3bec53b06d1 0x81c036477f869a 0x74c189804e8f03) (w 0x1de40d3431383a2 0x1e1614984688f07 0x159a3c3c52d0479 0x134c2b247898aa6))) (q (q (w 0x151c1c5478b8a9a 0x88400b478d855a 0x56c06d478f8446 0x69a3c9c3a30f23) (w 0xe8c22047958422 0x14ec1b34797866e 0x1e6e100806c8f33 0xd9a3cec3f70ae9)) (q (w 0x6cc120479f8696 0x1e8e039826a8f43 0x15f23d2c0e500d9 0x4323d3c40d0a8a) (w 0x17dc170410d839e 0x1eae0d7806c8f53 0x8aa3d2c1af0f49 0x56c35e47ad84ae)))))) (q (q (q (q (q (w 0x82429047af82b2 0x155411747b189f6 0xaf403a82b88f67 0x4a41df84188f6b) (w 0x12cc25d84628f6f 0x1eee2a685648f73 0x1ef615984a7055d 0x16462c885f505c1)) (q (w 0x15ea10fc21f0f01 0x114c23247818a6a 0x1b23e0c4d90f7f 0x115c24347c38412) (w 0xa7423447c589e6 0xa4c24f84688f8f 0xa641b247c988a2 0x163c31585b68f97))) (q (q (w 0x17922dbc003015e 0x9d23e6c5b30c46 0x1f3e0b182198432 0x15923e8c3bb01e9) (w 0x127c24647d38a4a 0x1f562288547055a 0x11a20c7c153031d 0x5ec0df47d7852e)) (q (w 0x1340ed417b83e2 0xb842ce85fa8fb3 0x119a2fdc60b0b3b 0xd041ae460b8942) (w 0x1f7609b82688fb7 0x9aa2fcc5f905c1 0x30405047df827a 0x3de09480f68fc3)))) (q (q (q (w 0x16a3f1c44508f9 0x80c03645af8b5e 0xa9424047e58426 0x1fa605b822a8fcf) (w 0x1fae05a80b30e75 0x1fb6225844d0e69 0x15a23f7c24504d1 0x130c29047f18996)) (q (w 0x1fd62ff82e08fe7 0x154c3fbc3d10acd 0xdb41a583a88ff3 0x83413747fb86d6) (w 0x150c27b84868ffb 0x17ae31485ea8fff 0x2006315858f0005 0xde2401c54d0ae9))) (q (q (w 0x602402c34507ea 0x6cc0e848078366 0x202e26381bc9013 0x203622884530a01) (w 0x9d231ac63500d9 0x11443ff480f8436 0x204e2a685669023 0xfae1f882e707d5)) (q (w 0x12221f8c4a908c9 0xfa240ac19709fe 0xdf2172c2e505de 0x149c1ae48178682) (w 0x1afa40dc5671033 0x564407481d830e 0x161c1ab83eb103f 0x20840c386629043))))) (q (q (q (q (w 0x148240ec0ab103a 0x11b2410c3270642 0x12ac40d82810fe2 0x119a40ec3c5103a) (w 0x209626c882388a6 0x61c35f88278956 0x1ac41f283dd05e6 0x19b2414c81d0d6e)) (q (w 0x20a6414882b815a 0x161427d874704e5 0x14b42bf47478436 0x16143a3857f8b02) (w 0x160421682748b03 0x18bc10d8585085b 0x59c13b45818cb6 0x1614414821b0b02))) (q (q (w 0x203a2c0c81d0156 0x103c2bf465b82ce 0x9ec1654747843e 0xed41c2481d84f2) (w 0x59c1f54829876e 0x130c179482d82b2 0x130e2908523061e 0x20b4417c21b04d9)) (q (w 0x20ce333883186ae 0x20cc41ac3c51025 0x20de40986c29067 0xf1405585811066) (w 0x20ce06083888b03 0x6cc1cd8545002e 0x1e3c1a082410d76 0x11b4140829706ba)))) (q (q (q (w 0xed42ad86370d62 0xd741f4833f0776 0xf1423682810612 0x118440d429786ae) (w 0x149c2b1439b8ad2 0x20ee05586529073 0x1a141cd86bf052e 0x1e2434d85b50b02)) (q (w 0x6dc11d4297878a 0x19b41ee82f3107b 0x20fe35b86b1015a 0x124081878f0481) (w 0x1e3c02481d89083 0xf74179883f036e 0xa5c056866d07ca 0x18dc35b86b10ab6))) (q (q (w 0x1a6c2da85810d0a 0xf1441b83c50f12 0x13ec2bf4297895e 0x20fe25784c2906f) (w 0x210e10a84af1041 0x20fa422c12d04e5 0x13d43a3868d0d0e 0x18cc34383dd0b2a)) (q (w 0x14823a3c3370d1a 0x18ba41fc4a309ee 0x8c01086310f26 0x2b4055842d0f27) (w 0x162c421858b042a 0x1d1c0568668885b 0x1a62216c58b085a 0x1932216c42d106a))))))) (q (q (q (q (q (q (w 0x211e05687478156 0x212610a84af034d 0x2ac32a85950c99 0x136c424803b015a) (w 0x85419b84af0a46 0xfba421c58b1086 0x2360468311008a 0x10b21f7c81d0985)) (q (w 0xce403f442d9086 0xb8c17583e880ff 0xee41dd823c8987 0x41c024878e8773) (w 0x75a1dcc3bb0772 0xfa418881070f4a 0x130c17283eb0772 0xc4418783e88623))) (q (q (w 0xc4617283eb0772 0x1fe10a815d00fd 0x8e611f85390471 0x534036823f835e) (w 0xfac26183110202 0x1e9605586508203 0xd5c1e287890202 0x13dc3c087fe903b)) (q (w 0x207401281a29087 0xfac03f8215095e 0x1fe216883106ae 0x2072424c0ab0c9d) (w 0x1fc0108039042a 0x1fe21688311092 0x16ca216c22706f9 0x1f3402d45b38c46)))) (q (q (q (w 0x72c08347cd84c2 0x35a0e5c0e50472 0x18b42e6481d8162 0xe1c298838c8b9b) (w 0xe3627e857a870f 0x1fe2c0807f052d 0xa5e255839b0d7d 0xdc1f483050119)) (q (w 0x18dc17283110772 0x1eac0eb408d87d6 0x23408281570296 0x130c1e285630996) (w 0x11b2046c3eb0c6e 0xa1435f810589c2 0x234293835d0502 0xf143c4869b052e))) (q (q (w 0x2362c0877906ae 0xa5e2d6862b0b8d 0x20ea0a3c05b028e 0x1fe03f86b3011a) (w 0xd5c046c82d04d9 0xc3c3ec430580fe 0x4040ae83b907d2 0x4061ab83eb05ca)) (q (w 0xc1408080ab0c5d 0x40603f820d00fe 0xde2172c4ab0341 0x16a188c423056e) (w 0x1e243d24297852e 0x4041e283050737 0x146a03fc07f041a 0x1a12080c58709ee))))) (q (q (q (q (w 0x86c2c08357011a 0x15ea046c5810d0a 0x8f429982211016 0x161c10f80e50472) (w 0x2122105c55b0416 0x160403f808d811a 0x210426d81d880ff 0x1e2434d81b70aba)) (q (w 0x18dc056866d0b2a 0x1fc1e286b10d6e 0x8542c5827683b3 0x1fc1ab882d04ef) (w 0x58413b430583b2 0xfae25586f484ef 0x1fc0ec8277108d 0x12ac291407f860a))) (q (q (w 0xc16299823a83b3 0x9d2261c17d0a81 0x1fc04645958416 0x13d42bd407f8b02) (w 0x16062ae883c811b 0x171e29d85370991 0x18d23d2c03b01b9 0x188c2e446358d46)) (q (w 0x18b430f45c98bba 0x177617084ef0bee 0x38400185990b81 0x8c40ba80970236) (w 0x25e2a9822b045e 0x25a08dc3cd0f11 0x2822ccc7890792 0xbcc07280bf06aa)))) (q (q (q (w 0x6dc3c7806d002e 0x1f6402481af0366 0x8ea2fbc1db03a6 0x1142fb461f8aba) (w 0x43411c45f783b6 0x138c26d82f301da 0x1adc358807f0bee 0x6cc11d410d8c6e)) (q (w 0x8e407f81d08bef 0x55c0a5806d035e 0x43631b86b7021a 0x15940d484cb03a9) (w 0x154c08480df0466 0x1b0424e846c8353 0x1fb4265829f0d7e 0x14ac2b2879708be))) (q (q (w 0x13402486c30b0a 0xf4c12b80a706b2 0x1e242cc81a90792 0x1ad4358807f06ae) (w 0x1ebc35e855301f2 0x436086869b0236 0x95426080e10465 0xf241e9809705c2)) (q (w 0x16842f385ff0aa6 0xc2cb86290b82 0x1e6a04bc0a702ee 0x4340e581a9842e) (w 0x1e6a0e5c6b70c6e 0x4340e580890296 0x14aa044c6b70c6e 0x154c3c48359012e)))))) (q (q (q (q (q (w 0x3e4044869b0d6a 0xcdc1cb84368113 0x22441d4097881a 0x186c26b40899056) (w 0x43617085f50c56 0x6242c7862b0b95 0x15342b141cb8006 0x130627181d6842f)) (q (w 0xae22c7c5350911 0xf342b14597850a 0x16861f985828b33 0xa044c26d0111) (w 0x156c2c145938b26 0x17fe2c382748beb 0x19ea2d9c5b300b5 0x2dc1bd478f8b16))) (q (q (w 0x151c15684868f2f 0x1eae206843a8f37 0x1eda062c0230189 0x7cc40547af864a) (w 0xac613d82b08f6f 0xaba280c3270a01 0x9ec15942af84f6 0x105e19284168567)) (q (w 0x1062150c2790541 0x940cc4419864a 0x7c60f8874e8333 0x322063c023018d) (w 0xc8419e40c98046 0xf6010803c867b 0x203214fc279053d 0xc74201474f864e)))) (q (q (q (w 0x100618e84008807 0x13ba202c31d0809 0xc6419844ef863e 0x13c618f84f08663) (w 0x1ef23cac4ab0f29 0x150c40a47bd84f6 0x17fe10a85fe9017 0x82a2eec31f0bb9)) (q (w 0x20841f7420b842a 0x16562ff859487df 0xa1dcc2ef0771 0x167c001459b8b36) (w 0x167e2d8805a8007 0xb8202dc5ad00b5 0x18141a442e18bfa 0xd2630183488b5b))) (q (q (w 0x16a227c619089d 0x18b42dc405b8c56 0x164e31685928b63 0x17c22dcc62d0f51) (w 0x18a42dd45f18c52 0x16fe31485be8b77 0x174a2e7c6290b9d 0x18a41a445d38c52)) (q (w 0x166e311859a8693 0xb82001c6150005 0x179c2de42e18c2a 0x17162f385c48b7b) (w 0x17822eac5e70ba9 0x9fc00b45e18bce 0x9e613c801684ff 0x5a13ec27d002d))))) (q (q (q (q (w 0xbbc00b427b84f6 0x179e363801685df 0x5a2fec6c9002d 0x1a1c00b45ff8d8a) (w 0x181636a80168c07 0x5a30ac6d1002d 0x1b4c00b46198cde 0x18a636680168c47)) (q (w 0x5a315c6b1002d 0x1b3c00b462d8caa 0x4e00982f2802f 0xbca005c00b05e5) (w 0x18e41794015802a 0xa9e18d82a685e7 0xaaa154c31b0551 0x18fc2fe42ab8636))) (q (q (w 0xac619182b08bfb 0xaca157c323055d 0x940f842b38646 0x9ee013827a83e3) (w 0xbca2f3c63d0bcd 0xc8c3de42f38c7e 0x17fe31d85fe8c73 0x1812301c6330c05)) (q (w 0x191c30a46058c96 0x186631886188c2b 0x18a2311c6490c45 0x190436546298c86) (w 0x18ae31b862a8c63 0x5a316c62f0c59 0x161c2ca40178c8a 0x6dc009862a8b2b)))) (q (q (q (w 0x6dc00586b70366 0x13440c446418d6e 0x200439c85cb0bf2 0x19be00e804e8cab) (w 0x6bc0d985fd00d9 0x1a1e13c836a8bfb 0x18c2358c53f0442 0x3cc17746c58026)) (q (w 0x122c297848e8d8f 0x123e29f836a8917 0xf2c1eb854f0bf1 0x8e2364c5690aca) (w 0x282365c06d01ca 0x88c1a780bf01de 0x1b36111876e817f 0x1b2a367c5330f0d))) (q (q (w 0x1dd2101c2030426 0xd342af80f107b6 0x157c363823c8d97 0xc3c185836a8da3) (w 0x88c11082ee8617 0x1b5622985408da7 0xe1c1c485470561 0x1dd62af83c28713)) (q (w 0x1e1e11185810025 0x187e0d9861f0029 0x1dd23d4c20d04d9 0x1cea3dec34d0812) (w 0x140c30b480d8bce 0x4641d7840100ee 0x200c13482670ace 0x207411644018a9a)))))))) (q (q (q (q (q (q (q (w 0x161429146178316 0x1bbc39d48158676 0x20ae29b8366903b 0x20b6093809b0191) (w 0x20c62a184fd090d 0xaae18d850d0555 0x15f2286c5c101c1 0x54362483d87e6)) (q (w 0x5400986188d8b 0x54009869c9083 0x4c00a8602908f 0xc2eb81aa9097) (w 0x18aa0d5c4bf0007 0x175e00a80130016 0x211a425c00b1095 0x17c415448478016))) (q (q (w 0x15543ce45f18b3e 0xcc42c88600909b 0x944129859e8b23 0x21060058840909f) (w 0x1b122ebc6b70bad 0x127c23246c58016 0xa3c1f84851851e 0x96e12d857487e3)) (q (w 0x96a429c4e90911 0x15c212dc55507f6 0x15d242ac31f063a 0x9a242bc1170232) (w 0x10a242cc131048e 0x150242dc319063a 0x9aa42ec27d04fe 0x62c23f485f8286)))) (q (q (q (w 0x1b1637486c490c3 0x9a212ac2550455 0x12400f48638262 0x219e09f859e90cb) (w 0x1d92434c3510a81 0xc74211486b8d16 0x17ec1ec486d8632 0x21be0bb852a8bf7)) (q (w 0x21c638885850e31 0x8d21a1c34306b9 0x12cc3dd423584ae 0x21d610a808890e7) (w 0x11262fc84490e71 0x21de27a85570af1 0x95243cc5290901 0x7942ee40b5816a))) (q (q (w 0x9a4089823084ab 0x84c3a14113848e 0x91e1e685668427 0x21323a1c3d51025) (w 0xf242b3484d84ae 0x21f61fb857090f7 0x141a43fc24f0ae9 0x1df42344881881a)) (q (w 0xd1c39a48838526 0x14fc3af4885868a 0x93c1154887873e 0x87610e87c29113) (w 0x1f0e11180e90479 0x9a22fbc2210bed 0x2236126888b826a 0xe22447c53f06cd))))) (q (q (q (q (w 0x1232448c0b107e6 0xa9423e448d88a2 0x225622b85409127 0x67a44bc52908f9) (w 0xa415f489983ee 0x22761a083789137 0x13dc2c287810921 0x14942b147818a86)) (q (w 0x22861f98506913f 0x6fa451c1390339 0x1240ed81d1098a 0x2296149846c837f) (w 0x118a430c4e910c1 0x28c2c9489f913e 0xf141b348a78b5e 0x22ae29284629153))) (q (q (w 0x22b61fc83f50ec9 0x9aa064c12b0191 0x5143b248af828a 0x99c135888d0496) (w 0x22ce1e385f89163 0x22d62b385650602 0xf1c45bc5510acd 0x22ee29883689173)) (q (w 0x159a45ec8b71161 0x183c20148bf9152 0x230e152837e9183 0x7fa462c3cf0ec9) (w 0x153c2a8876509aa 0x16c2ec85670ad2 0x153c2678564918f 0xf3c3fa81ff1193)))) (q (q (q (w 0x16c2ec88c7078e 0x1766125824d0a06 0x14821aec83906b9 0x1c42144839895e) (w 0x150c2bd48c780ea 0xf3c45848cb89ee 0x135445e48cd878e 0x23342b385690a9e)) (q (w 0x16142bc48bd9192 0x127440848cd881a 0x114427084669023 0x23460a6806c919f) (w 0x1222469c2110fb1 0x1e6a46ac4f308ae 0x234246bc4f308ae 0x61c0ff48d182ba))) (q (q (w 0x236e0c2873891b3 0x1ffa46ec03b034d 0x78423f48df894a 0x174c2cf48e183ca) (w 0x1ec090859e91c7 0x23960f1842b084a 0x239e40085e9050d 0x17e445bc3cb116d)) (q (w 0x1ce436484d1099a 0x1122474c185014a 0x13342b24447888e 0x161c13744498a9e) (w 0x15642a2886891d7 0x19d633a884090d3 0x1972420c54d0fed 0x692476c0ad0152)))))) (q (q (q (q (q (w 0xac2042c1a1010a 0x15642be4485890a 0xb1c24848ef8812 0x77c39d42c78912) (w 0x514132822f02ea 0x23ce27d857a91e3 0x15ca47ac2ad059d 0x1ce2276c25109da)) (q (w 0x14ec1b548f78306 0x10aa47dc7c711f3 0xc2415048fd87a2 0x2a184c36906ce) (w 0x114c47fc3e707be 0x23ee3e3829d11f6 0x1cd2480c54d0ae1 0xcbc16049038506))) (q (q (w 0x241e22488b4920b 0x125e24b84450fcd 0x10aa3f3c0e9021d 0x1222484c32f028a) (w 0x2342485c459032a 0x81e1378271040e 0x216042803d0349 0x1232157c027055d)) (q (w 0x12b43df448d8942 0x243629784668f7f 0x1b4244bc89706f9 0x1b461118011000e) (w 0x1812487c5310ebd 0x244637e80150026 0x244e1ed83e10029 0x90248ac2110a39)))) (q (q (q (w 0x12f42784241836e 0x244225ec52b08fe 0x1812488c6fd0016 0x444085804901d2) (w 0xac601382b0922f 0x18e2159c0270565 0xc343374639804e 0x121601284848cdf)) (q (w 0x212a423c6a3108d 0x115c418484b8d1a 0x235e25188d69063 0x1f82487c39f121d) (w 0xf6c3de47e186a6 0xfc626f83f08f7b 0x182a428c45110a1 0x1514466460b88a2))) (q (q (w 0x23ce2c388f2919b 0x21ea358c2230d61 0x150c421487b8aa2 0x234e27188d29087) (w 0x6fa30fc2210c3d 0x127446741bf8012 0x22b618e88ac919f 0x204a472c85b11c9)) (q (w 0xc9c2454919879a 0x9c24543238646 0x34368491b804a 0x24763be84648da3) (w 0x1dd248fc53b08c9 0x13cc264492181da 0x43a491c1b709b6 0x62c429492581da))))) (q (q (q (q (w 0x249e27d851a90a7 0xc261b388ff0611 0x201e1108459100d 0x15a214bc2970291) (w 0x24a626888ff879e 0x8f2419c3531065 0x24b62af892b81da 0x159a497c1af03a1)) (q (w 0x155c0464931878a 0x15d40f78570811b 0x24d602481da9267 0x68a49bc4f50afd) (w 0x7142b249398956 0x12a448f41c58466 0x146a3fdc36b0ff6 0x23ca183c521060e))) (q (q (w 0x74247491f8ab6 0x24f6265872c9277 0x3b42af86d30f41 0x24fe12b82288f43) (w 0x42c087808100a1 0x250e2a6879c9283 0x39400781a91011 0x1e8430f8239009a)) (q (w 0x187e0d9800f0012 0x16923d0c195100d 0x103415748079002 0x13060d484c09013) (w 0x251638180ab0cc5 0x1a8a4a3c7bb0df9 0x129419146a3927a 0x156c2a185828647)))) (q (q (q (w 0x132c4a38325064e 0x8b2351c6f90d46 0xc9c2bf40b38166 0x14444a4c947064a) (w 0x7c40d045118996 0x7360e6894b88de 0x7324a6c587128d 0x25320e6c6a30a22)) (q (w 0x86c41045118996 0x1bc2288c5110956 0xc9c2bf8585117a 0x1d7437e8317064a) (w 0x1bc444688c48d47 0x232437e85510b0a 0x14843dd85690aca 0x1a8c0fb81f903f6))) (q (q (w 0x12ac18b8321064e 0x139c28886b70d47 0xbb417181cd0d1a 0x132c35141cd8996) (w 0xb8c27385110d6e 0x8a2273c68d05da 0x9141334511849e 0x20860fd87648d47)) (q (w 0x1cc4462c0910459 0x15441e787f5030a 0x1bc42b285690892 0x132c4a383170b0a) (w 0x62c27384e10dea 0x8ea4a3c4cb1292 0xa041ad86e9091e 0x211c2318569078a))))))) (q (q (q (q (q (q (w 0xb8c2b2854b0aa6 0x111426582eb05da 0x1bd419186f9092a 0x139c0e6894709c2) (w 0xc8e1ba8480839b 0x14ac0c280950ca9 0xc5c0c384490aca 0x204c1adc3c7088a)) (q (w 0x162c37e86f10a9a 0x1bd437c851f0b0e 0x1adc25584a50436 0xdd60e68321064e) (w 0x140a273c2851035 0x189c21286e9828a 0x8b424084bd06ee 0xc5c2b385250a4e))) (q (q (w 0xc9c2c2857e897b 0x1dc3b24947864a 0x79418083af10ae 0x1eec40982690966) (w 0x93c3ae85750ae6 0x251c37e89498a9a 0x204c37e494d862e 0x24432a4947928e)) (q (w 0xc5c114822b02e6 0xa9425786d8929f 0x1bb425e822706fa 0x160c2a185450df2) (w 0x1bf4446894f0496 0x152c29385510a9e 0xc9c2b485671026 0x124c4a386f1064a)))) (q (q (q (w 0x1bd41ad86f8864b 0x1bc419284ab094a 0x1f0c2fe435b86ea 0x7dc0e981db0092) (w 0x154c2a788471162 0xf4433a835b0a96 0xb8c37883c7079e 0xbac035806305da)) (q (w 0xc940e6863f062e 0x1cd2031c3750382 0x2534031406b830a 0x61c1f5406386ea) (w 0x22ba031c0630d1a 0x24c47842e383f6 0x1554118826704d2 0x1d9212dc25b0492))) (q (q (w 0x91439e42eb80f6 0xc84193891485db 0x22f2192c063039a 0x1a3437881f7062e) (w 0xc5c10d86b6862f 0x734031851d064a 0x1d7218bc3270642 0xc840e6851d03ee)) (q (w 0x161435b86fd064e 0x18c28c83170b16 0x18e1938321039a 0x4420e6c0b106fd) (w 0x56413643178092 0xc861eb856884db 0x1cea192c1730459 0xa941bc432782e6))))) (q (q (q (q (w 0xdd603882c086b7 0x1cc21f5c03d033d 0x5643d444bd8146 0x109417b84288bfb) (w 0x1a361c9871c8c7f 0x1ade22b855d1245 0xdb236cc1850ca9 0xa4447a429b8536)) (q (w 0x18c3914291806a 0x1b6031806c8ddb 0x87a0c7c063031d 0x18c0d4421f80c6) (w 0x165603185948353 0x52105c0630415 0x18c101401580c6 0x1bc603187e48407))) (q (q (w 0x4a37ac0630f0d 0x18c005401380c6 0x876031821c8017 0x81a37cc06311a1) (w 0x18c47d420780c6 0x187e031861e8dfb 0xc22391c0631225 0x18c260430980c6)) (q (w 0x13061a5868c80c7 0x1222346c223002d 0x474068473b89ee 0x1f9627d806c8f0f) (w 0x211e01180270715 0x1462457c0150bfd 0xa6a45ec4f70946 0x139423648d187ce)))) (q (q (q (w 0x10843c444e58532 0x23c605486688843 0x4c00a800b0c45 0x4c00a827891eb) (w 0xa7414c82f311f7 0x2c00a80169227 0x5431449158026 0x10fa491c00b0026)) (q (w 0x9ec2834947872e 0xe44391800b0026 0x2040b7472387c2 0x2536085810f0246) (w 0x15644a7c91308d1 0x254e17e82b892a3 0xdaa4aac0ed1229 0x1b524abc3670586))) (q (q (w 0x115c24849598aae 0x163c466495b89fa 0x1c8e1ed87228b1f 0x18e624886390911) (w 0x163e27b84a50b1d 0x15fa12ac4b304a9 0x244a466c4e907e6 0x156448946d58daa)) (q (w 0x257e1ef891292bb 0x18521dcc3b91241 0x25860058013002a 0x1b24b1c15700d9) (w 0x35c06e80c3006e 0x35e009862c8187 0x15e24b2c19700d9 0x1b24b3c5590822)))))) (q (q (q (q (q (w 0x1f0a4b4c16302a2 0x10442c1496b8ab6 0xe324b7c55912db 0x10542be438d8aae) (w 0x25ce14e836892e3 0x35a4bac3290571 0xb206bc00b002a 0x2824bbc2bd0f6a)) (q (w 0xd34490497981d2 0x24cc2ee857092f7 0x25fe024863092fb 0x22722f8c31b0be1) (w 0x94c445498187ee 0x4bc09d859e9117 0x260e0fd826a8277 0xa5a4c2c2a50ce1))) (q (q (w 0x52c083407180e2 0x21f423b852a820f 0x215c03c8146930f 0x262649984250846) (w 0x258a4c5c41f04d1 0x1a1a4b1c0d30296 0xa9415e468784fa 0x258e0198962931b)) (q (w 0xa5a40ec1731039 0x9a4133807703f2 0x26460b98480931f 0x264e1a3809106f9) (w 0x10a24cac3290855 0x12a4165499780f6 0x39408349998526 0xd0418887da820f)))) (q (q (q (w 0x1a14464897c8623 0xce416847db8a9a 0x25f619f83788673 0x1b6a19cc4af0671) (w 0x8406c499b854a 0xa4c25682ce81b3 0x20d41b342cf8076 0x18e62748638933b)) (q (w 0x25e24cfc1730b6d 0x15b423f497986a6 0x1dc4cb49a18a56 0x268e03c8296932f) (w 0x25e611180c112f1 0xdaa4d2c01d0541 0x4d437449a79226 0x3a412080128dd3))) (q (q (w 0x88c3a042418446 0x204c4c5887e8e83 0x26a62a6898b849e 0x224611588911005) (w 0x1774313832d0a05 0x6dc005432d89de 0xd3c13e823b11a2 0x187c29f8537069a)) (q (w 0x26ae111862a91a3 0xb8e2c982e30b5d 0x16da100c201125d 0x1de40ed49ad8306) (w 0x26c603d842a935f 0x26ba3f1c4950fc5 0x26a435c49af8092 0x71c01f49a99232))))) (q (q (q (q (w 0x16a407180fd05f6 0x1ec2d9805b0b86 0x2444cf403f8856 0x93c28888890e7a) (w 0x2672071c3570196 0x38c4d440fd8696 0x71e0c3868481c7 0xdfc1bc822710f1)) (q (w 0x1ee217dc499054a 0xcc43245a98936 0xd7e1a7835f04fa 0x18ac243852d0f85) (w 0x128614e84a108a2 0xcb43b283750851 0x128435f849b0b52 0x1b0427486b50502))) (q (q (w 0x187c1af836b06eb 0x97c17d869b0fb6 0xf141e783c704ae 0x26244a189011266) (w 0x1acc157866d07ee 0xe541d088410d76 0x153431b86b50196 0xd7c07e86ba86bf)) (q (w 0x1f6c3d0837481fb 0x1acc15782fb0d82 0x21f4420866d06de 0x97c2a683f71266) (w 0xbee4a182570d36 0x71c30f87c304f1 0xbec14982950d7e 0xf1c34d882b06da)))) (q (q (q (w 0x262412b83c5079e 0xfdc420866d1286 0x1ad4065835f01fa 0x26a407ec54d0c6e) (w 0x2b414b40e381c6 0x9a40f08077022a 0x32c115851104ce 0x1c0435e824f0dde)) (q (w 0x1dc40e41c781c6 0x2ec133826903c2 0x1c2411585110172 0xa5a05cc24f072a) (w 0x11e42b940bb90ae 0xbee127852b0a22 0x14442b9818b0c71 0xdcc200435f849e))) (q (q (w 0xbec115880309da 0xbee377854d049e 0xdd61a5878d1121 0x110c1af8531117d) (w 0xdd438483730a56 0x191411588030162 0xbec389854d049e 0x71c07186bd0172)) (q (w 0x1dc0f083268173 0x38e13382690452 0x16ba0e3c18305c5 0x22c412582651362) (w 0xbfc07182e38b72 0x22342b4854f0aa2 0x1bec05382471036 0x1c5438386c3079a))))))))) (q (q (q (q (q (q (q (q (w 0x135445842fb8172 0x24407141c98392 0xa7443240e38456 0x187c3e186050066) (w 0x29401f826a864f 0x92c1938681027a 0x15440e4869901c6 0x15a4357854b0a9e)) (q (w 0x1bec44687890ace 0x232441088b08393 0x15744d3435f911a 0xc9c1b9c5370abe) (w 0x914357835f0d32 0x1a0444680e30496 0xf141e883cf078e 0x72638a86fb0392))) (q (q (w 0x38c2a884d105c5 0x22342b385690892 0x72438c87150df6 0x68c25786e485c7) (w 0x18141be8033054a 0x187c202818b0322 0x2443578997045a 0x1744307808f012a)) (q (w 0x92c12281f70bb2 0x1a6445885b90b6e 0x61c224818501c6 0x1a0437d80cb111a) (w 0xb8c1e883cf078e 0xd5c38a81c90e32 0x2e617d80b90d86 0x7262c985a7005d)))) (q (q (q (w 0x2e448c80ab0cc1 0xbee1a4852a85c7 0x2082193c8c701a1 0x7ac23f43759192) (w 0x118417f810c88f3 0x194c05586b88943 0x3b4369823c8a23 0x7cc28045c38abe)) (q (w 0x18e626685628c1f 0xa7a322c4e10a45 0x12ec2ee401d803a 0x1e3625781a28977) (w 0x13429b83550481 0x3a44a687e70142 0x24fc42985728143 0x1e8609f85ae86ab))) (q (q (w 0xb8e2b5826305c5 0x4a3edc34106b5 0x1f0a120c2410aba 0x5e40c8481d8abe) (w 0x219a429c22f1043 0x46414b48658262 0x1f9c026824090cf 0x4c00588ae90f3)) (q (w 0x1e8609887a09123 0x1bb2457c3dd1241 0xdd439448bf8402 0x99c13483ff03ca) (w 0xf4c2a688030ae6 0x10021ffc8130792 0x106c1ff826703ca 0xffe2a6857305c6))))) (q (q (q (q (w 0x256a200c30d1349 0x150c1c647298a86 0x231e2a28966871b 0xce24a6c54512dd) (w 0x129c14843398072 0x163e2a2858e8523 0x245a4adc00512c5 0xc644d149178c3e)) (q (w 0xcb618f832c92c7 0x71201fc1e3007d 0x7e41ba41c58aa6 0x99c03b886686eb) (w 0x214c49f486784d2 0x1f0c31148538aaa 0x2c00a885c92cf 0x25be074862290bb))) (q (q (w 0x189a4c4c4d108c5 0x12fc42984ef0baa 0x24fc3d9857303da 0x126424a86e0897f) (w 0xf9c1ef824089df 0x244a050c0a10bab 0x214e1b3836d069a 0x220a4cec29d06d9)) (q (w 0xd141bc499f895a 0xd141bd49a3875e 0x12cc225847c934b 0x26a62af8912934f) (w 0x1fd24d9c4df08c9 0x17ea267c4d5099e 0x1eec40988c90602 0x26de1e384ce936b)))) (q (q (q (w 0x9524dcc3e706d5 0x1eec4098301075e 0xe3c06283c284ab 0x26f6111827a9377) (w 0x1a5c30f82410c45 0x2e4171865c937f 0x18b2171c56b04c6 0xffa4e0c00d000a)) (q (w 0x17240a443ff849e 0x79403b885703fe 0x5262b9826704d2 0xb8c20d854d0f16) (w 0xffa0f2c743049e 0xd0a0f2c1e50de6 0x1e2c38143438792 0x9a407d88128b93))) (q (q (w 0x7942e44857849e 0x93c171841b0292 0xffa0f2c54d10ae 0x7e405d43ff8cb2) (w 0x1d0c133826903f6 0x2154171841b0a9a 0x52205dc24f0a9a 0xb8c20d854d0e86)) (q (w 0x7205dc0bb049e 0x64c0c0401d861a 0x64e2a688548293 0x15a2171c4d10ad1) (w 0x1d0e1e985c989aa 0x215e00781b900d9 0x216a3b4c3bf0ed1 0x103c3f249c38286)))))) (q (q (q (q (q (w 0x27162c2857d0af6 0x1cd24e3c6eb0ec9 0x13dc2c149c990f6 0x4a41df84169397) (w 0xbcc009885c939b 0x2746039872a939f 0x1e9a4e9c54b0acd 0x10344a347a78ab6)) (q (w 0x25a4a3c585066e 0x1bb421e40978b0a 0x26ea282c4fb0a0a 0x7a376c3510822) (w 0xf74179401f8062 0x1024457403187ca 0x22061c88880915f 0x72a4ddc183114d))) (q (q (w 0x28c47b49d582e6 0x15a41e785f913af 0x154445a49d99192 0xf7c48a49db8bf2) (w 0x14d44a849dd87ce 0x277e298836a92a3 0xdfa4d9c9131365 0x11aa4f0c0b107e6)) (q (w 0xa7401e49e39226 0x12ac3ca873f08da 0xa4c082473f89c2 0xe443d549e5895e) (w 0x279e3cc84668f57 0x5bc030820f037d 0x83e26e8822837f 0x13761b4895f06cd)))) (q (q (q (w 0x265a411c3df1249 0x88c050492587e6 0x257e076810a8143 0x9ac0fd85d90e89) (w 0x126444b49e98286 0x62c3c08705054a 0xad411684f1055e 0x93428189d10c4e)) (q (w 0x9a406881fb03f2 0x2dc373856b04d6 0x9a2313c0ab0dfe 0x1a94122822b019a) (w 0x189a3c0c0ab0f4e 0x1fa4464824b10ca 0x1c043c086ff13ae 0x2ac34786e713d2))) (q (q (w 0x1e0626f85228c4f 0x1b9c4f485850e01 0x189e31380ab0d1e 0xac419d89650b1d) (w 0x1eac04b84370246 0x211c44088770e46 0x10341a5877b0a8a 0x7e413340978722)) (q (w 0x100c1bd41238496 0xdea2c7c5270aa2 0x15942678345075e 0x140c309858f0ace) (w 0x934393458f8b66 0x9ac13480730496 0x9143f4472381a2 0x9a412689ba8f4f))))) (q (q (q (q (w 0x1eae13581fb03f2 0xc741bf48478dd6 0x9342c7c58f0636 0x9ac0fd81f904d2) (w 0x106c2b58847016e 0x1bac09189ba908f 0x2dc091858e92cb 0x211c098813f12ca)) (q (w 0x1c8a423c41b0ad6 0x9340b988a7027e 0x2dc3f4822d0496 0x25c423868b0d22) (w 0x1da412148478c4e 0x14aa0bfc01102fe 0x156c41e4243812a 0x9142ec8683132e))) (q (q (w 0x1a4c345874510be 0x1eae37787aa907b 0x7ec3d5885b0bb1 0x1bbc4dd47ab84d6) (w 0x9343d5813f0286 0x275c43247ab8246 0x48c3a282690dde 0x151441e87ab8f56)) (q (w 0x4fc4c1483d908e 0x1c2405b858e92cb 0x50c42d89e88b1f 0x218e12688629307) (w 0x48c4b289830b1d 0x50c391458f90c6 0x1a2c3488693016e 0x15ac41e858f8b1e)))) (q (q (q (w 0x272c158483d908e 0x1eaa423c5450702 0x211a3d5c83d0b0a 0xfcc3bd838f0726) (w 0x2c434189970ab6 0x1d1439182450bb2 0x1614349814304d6 0x151441e87ab0d16)) (q (w 0x163a345c6270696 0x20f4345856b0b0a 0xd2c1c8875e8b1f 0x1c8e08b87868d17) (w 0x1d7e15284990901 0x99c0ef81c30e4d 0x154c2b2822f0226 0x1dee2ab88948387))) (q (q (w 0x18523c3c3b506d5 0x1a523d5c623092a 0x150241ec4491192 0x22561b5895912ba) (w 0x10c62c184310af5 0xbaa06cc02301b1 0x216c17c854f0242 0x15a42b388a30856)) (q (w 0xf4442f81e3116e 0x153c3b242eb8286 0x10ac2b4856705f2 0x50c212812110b6) (w 0x191625586449147 0x1cea4acc8c91169 0x2576252873b8a86 0x96411781e90ae5))))))) (q (q (q (q (q (q (w 0x9660dd823a83d3 0x1be247cc8f908d5 0xf3c2fc4965847e 0x274646489bb8ad2) (w 0x159c18089a70219 0x45c03849a78aca 0x45e1ff865c80e3 0x99a1ffc3f706fd)) (q (w 0x1534401857304aa 0x27a62ae854084ab 0x26a231cc54f0c71 0x7044d749a98aba) (w 0x225c466837e935f 0x12a445248cd816e 0x1e0e0c38782914b 0x230a1c0c381055d))) (q (q (w 0x154c29549eb87e6 0x27be3b4823893db 0x23ee14a828d11f5 0x15cc04881730355) (w 0x95c3d6893f0f66 0x47405e41ab83d2 0x262205ec22d0452 0xd1c1a288851206)) (q (w 0xe2a3d9c52b03d3 0x3da060c3530182 0x21ec2fc40f7877e 0x14aa1c5c8c90e86) (w 0x17ec22f87438762 0x1e2422485650602 0x27c605589898aa6 0x14aa4e4c0a71391)))) (q (q (q (w 0x150c3bd49f3896a 0x126415288cc8ef7 0x27d646d8906919b 0xc924fbc24f04a9) (w 0x15924fcc8a7019a 0x1c6a4dbc567136e 0xd644f949fb8a9a 0x27262b383011392)) (q (w 0x27f62af855d11e9 0xd5c4ffc0ab0175 0x119c2a587329403 0xdaa501c4ab0a6a) (w 0x152c2b383c50a6e 0x281418681da940b 0x132c26986970422 0x280c38b854b0aca))) (q (q (w 0x156c38d8a010e0a 0x238c4104a018d82 0x8bc08981e100ee 0x91435182690452) (w 0x208637b81138aa6 0x1cf2471c88d01c5 0x2ec38242eb85d6 0x28162c587128177)) (q (w 0x12fa503c5450af5 0x26543d844bf84ae 0x1f3c13a806d025a 0x265610d85870e6e) (w 0x282619b839d1331 0xca428b88450851 0x146c28f857f07e6 0x145e13986f909f6))))) (q (q (q (q (w 0x158a3b3c5550ecd 0x15a2422c551078e 0x12842b44a0b879a 0xf3443d854f1036) (w 0x38c12581c7048e 0x128644686f7014e 0x76c27184db11e9 0x208c08381a9141b)) (q (w 0x170c4df41078c92 0x1a5c3248049009a 0x41e34b81070b87 0x244c26583ad13a1) (w 0x64423484670ba6 0x244311822d08aa 0x209437e81c7011e 0x26fe37b81830956))) (q (q (w 0x26fc507c1870e2d 0x1c1444681070246 0x41e41086ad0942 0x1a5c2e188231419) (w 0x92c0fb80a3038e 0x41c332874510be 0x1284382888d0dee 0xfa083c8210d5a)) (q (w 0x1cf41e880a5116e 0x41c33f87df027a 0xfe44686f71042 0x1b042c388410e35) (w 0x26543324107807e 0x21041e880a90e36 0x12ac01f86c10c92 0x12861d08882838f)))) (q (q (q (w 0x145a0e3c1c70e2d 0x1ab426585870416 0x204c3c485690e36 0x82e01f86c10c92) (w 0x1b04324821b0a2d 0x256228bc67f007e 0x7f403e495993ae 0x176c2cf80410056)) (q (w 0x130437182fb0b56 0x7741fd841d0e1a 0x4b437c890110fa 0x4343a584b3096a) (w 0x15343dd89590d2e 0x1bdc32485170e36 0xf3c1e280a306ae 0x19fc332820b078e))) (q (q (w 0xfc3608717038e 0x248448987fa8083 0x170407082330d5a 0xfec386834b05f6) (w 0x12e4480887d07e6 0x43425884b3096a 0x1c6c2a687bb12b2 0x106c37b80410b0e)) (q (w 0xf3c1e280a306ae 0x1c5c332820b078e 0xfc36081c70cfe 0x13844ec86968083) (w 0x82c1e380410996 0x1c5c0e3867f0dee 0x207c36040418cca 0x21cc2ee407d807e)))))) (q (q (q (q (q (w 0x204c0f783cf078e 0x7762a6879d10fa 0xd2c1ca882509b9 0x161c38d81dd0e1a) (w 0xfc36084ab00fa 0x7761ca836680fb 0x1f402041fd8696 0x1060e3867f0e2e)) (q (w 0x1c6c2ca811b0d59 0x1b0432481591232 0x2ac332407d807e 0x104382807d0417) (w 0x75a020c1c70cfe 0x1be44b281af01fe 0x71e01981a680fb 0x23aa136c21b04d9))) (q (q (w 0x86c13742fb8436 0x107601f86c107f7 0x23d226ec0a313e9 0xc5c27184db07be) (w 0x17540854517935e 0x145c31185ab81d2 0x3b447a45178c3e 0x1f44b284e309b6)) (q (w 0x1b0410d86490a2e 0x12fc35681070cfe 0x24640c387050d2e 0x1b042c3871b0a9a) (w 0xfe20e8041007e 0x187c085831712dd 0x41e1d0899e8083 0x250220ec8f70715)))) (q (q (q (w 0xe8416744bf81da 0x145e30f8966859f 0x19fa0d5c5550355 0xfc5024207840e) (w 0x82e10587048b83 0x199432480a9040d 0x208436042078b82 0x22fc02045c1840e)) (q (w 0x61c1f185c30d2e 0x199432480a90cfe 0x1ab4105803f0e26 0x1cfc2c745c18b82) (w 0x161404b82b31412 0x170438b89f70e36 0x1c4c10386c10cca 0x249a04bc20b007e))) (q (q (w 0x2b43824205840a 0x82e12a871a840f 0x6bc37a87d10471 0x10dc0c7815307b6) (w 0x8ea2e0c39f087e 0x63c21981af111e 0xfc389839f0c92 0x24dc4fd4433812e)) (q (w 0xf141ed856711ea 0x19242e084330876 0x25c01f8713073e 0x10ce33f89fd040e) (w 0x23d437a81b713dd 0xefc11f806c8b83 0x1c4c32485c10d96 0x1c4c19d823f807e))))) (q (q (q (q (w 0x10cc33f8207007e 0xf6c0b284408bbb 0x10cc2ee85c1047e 0xfc3898207073e) (w 0x1c4a11fc67f012e 0x82a219c03f0b0a 0x8fc219871b049e 0x26740aa86228417)) (q (w 0x25c01f8713073e 0x1b401b80d4847f 0x8f40d7809b031e 0x188c05f82230476) (w 0xf8450085f70536 0xfc3898649073e 0x82c1038263012e 0x209c38b409b8cfe))) (q (q (w 0xf841ed88f5030e 0x119a105c03f0e26 0x10ec21c85150a26 0x8f40dc8769031e) (w 0x55411084550476 0xe7c3248a03047e 0x82c04b803f0e26 0x1a5c507809b0d2e)) (q (w 0x1da411e409b8136 0x1da2008c0110442 0x1edc11d82390446 0x156c2bd857d0022) (w 0x19fc04d82068023 0xf143f889348137 0x170c10881110a2e 0x26c0ad81870d2e)))) (q (q (q (w 0x25c01f87130ab6 0x20543f2851a840f 0x15e2105c585043a 0xf7420485310a0a) (w 0x136426f88f5115e 0x1c4c2c2855b0c92 0x24344e2429b807e 0x12ac14d820b00be)) (q (w 0x19242ad82070e2e 0x17e01f87130136 0x13a42b883fd1369 0x217426c81bb0b8e) (w 0xd9c0aa870d069a 0x192411f82990d16 0xd5c2a680f90dee 0x20ac1b68887121e))) (q (q (w 0xf8c0208697073e 0x32c02f871b0176 0xfc389809702b6 0x1e2c38b42078136) (w 0xf8c0208697040e 0x56c02f871b0176 0x32c01f87130136 0x29c20e4041812e)) (q (w 0x15940c289c880bf 0x2084356409b8aa6 0x196c04b40418082 0x1c4c02086c10b16) (w 0x28c39c403f807e 0xbca020c2610bc6 0x236c3234097869a 0x81e048837a8177)))))))) (q (q (q (q (q (q (q (w 0x1ebc3b386cf0c69 0x1743ad85450c96 0xe1c1f9806700ca 0x18c2105c0270046) (w 0x5c105823f879a 0x82e0078005001a 0x181414dc5870af9 0xd9c19f837b07ee)) (q (w 0x1400683cd0ee2 0x19c032805d001e 0x3400b83fd878a 0x105c321800f000a) (w 0x2dc02e816f00ca 0x270410580650c86 0xbca0b7c00f01b2 0x160c27a8111061a))) (q (q (w 0x18ac1b6824f0c0a 0xf341fe86190ee2 0x5bc033805d07a2 0x190c05b8065082e) (w 0x3644e083c50416 0x3c002800d002e 0x5bc3bf823e82df 0x140068017078a)) (q (w 0x20ac11f416f801e 0xf140078005001a 0x10763f4864287fb 0x5bc2988367047d) (w 0xf1410583fd083a 0x2704002800d002e 0x27020b7c00f01b2 0x82e00780d90156)))) (q (q (q (w 0x8fe07a87d10efd 0x191a1fec2a5007d 0x246c15b85a9093a 0x11ec324832d0be2) (w 0x149c1a2887d09d2 0x1d5c211837b0282 0x7ac1fb83ff04be 0xade3f480b7045a)) (q (w 0x124420b83b50f31 0x19401380250b06 0x1dc41b784f70a86 0x17403380650416) (w 0x27040b782b70c0a 0x14006801701b2 0xfe4020420b801e 0x6343f481eb06f6))) (q (q (w 0x178a020c0b7045a 0x10921a2c2610e72 0xd1c1a281210266 0xfc0c687890082) (w 0x8b40f582b70416 0x1400680170fd2 0x3644e080b702de 0x92c4514041801e)) (q (w 0x10ac1fa80750456 0x1040a180d1084a 0x140068017016e 0x5bc00780d91382) (w 0x10641da810a8083 0x2ac318420b8f5e 0x8c006875b056f 0xd16013800f000a))))) (q (q (q (q (w 0x18641a285450415 0xfcc212812d0272 0x8c0208643070e 0x3400b8065004e) (w 0x3c06c89c1000a 0x213434e404182de 0x342ab855d0c96 0x10206cc00f000a)) (q (w 0x1862020c16f13a6 0xbcc3fc828d1372 0x342ad85590d3a 0x5be29b800f000a) (w 0xb1c01f847b0459 0x192c43e83ff09d2 0x14b42a580d902de 0x36605b80250a6a))) (q (q (w 0x13a432484a71235 0x149c116887d08f6 0x2dc1fb83ff06f6 0x105c164878682df) (w 0x150c03285831236 0x10432482c789ee 0xc9e0a083268593 0xc9c40681c90e45)) (q (w 0xad41b782c9031a 0x10406c816f0c0a 0x3c002800d002e 0x8b40f58347067e) (w 0x9820e4c7e9016e 0x17940a1841f0f12 0x98631e81eb0b66 0x1694130802f01a1)))) (q (q (q (w 0xbe0f5863d00b6 0x2212163c2c70081 0x191c3dc84630602 0x225c1b582810526) (w 0xf14294833f0c7a 0xd16149836a8593 0xfc0c682c90f56 0x1d421583c5058e)) (q (w 0xdc4017814101a2 0x1fa411681c907f2 0xad405b836f067e 0x10406c816f0c0a) (w 0x3c002800d002e 0x72623a822c805f 0xdac26c8333012d 0x1d421583c50ff6))) (q (q (w 0x12b439582cd0282 0x18f4149822d03d6 0xfe415a80270042 0x3400b802f06f6) (w 0xdbc1d483a5000a 0x3c4e080b70082 0x15f42878582812f 0x9c01082cd13be)) (q (w 0xa042b08462858f 0x10ac1e284af058e 0x1cac295814100ea 0x111415a863d03d6) (w 0x72404b8647045a 0x1c8406c816f0c0a 0xbc1bd83f907e6 0x1041b783a9074a)))))) (q (q (q (q (q (w 0x3400b89c1016e 0x272a03ac00f000a 0x181403a86490a86 0xdec1f980d902de) (w 0xdbc1d483a5005e 0x5c4e080b70082 0x1fa40078005001a 0x8b203ac00f1382)) (q (w 0xfe405b87e904c2 0xdec03a80d10282 0x5bc1d280b7005e 0x2704020836f0752) (w 0x3c002800d002e 0x50c48c87cc805f 0x4cc31e814103d6 0x1041c986310236))) (q (q (w 0x5c4e0802f0c86 0x1d60078005001a 0x15ac15f84210f99 0xe3c323820b0936) (w 0x19241558547091a 0x8c051880d031a 0x19401380250c7a 0x50c0998141025a)) (q (w 0x190c1a581390c32 0xbc0f580410756 0x8ac11680750c76 0x1400680171382) (w 0x3c4e080cf001e 0x1d600789c1019a 0x2ea04bc21b033d 0xf3c30185f909c2)))) (q (q (q (w 0x15942b489d90a9e 0x1400684cb108a 0x2ee051863d001e 0x236c32382111271) (w 0x153c1e786030bf2 0x21142b2856913b2 0x18f40078005001a 0x36605180250042)) (q (w 0x16b423f818d0b35 0x12cc01f852b0932 0x191c086860b096a 0xf3c1e3856109ba) (w 0x46e05183570c7a 0xfcc3028545071d 0x8c00684251026 0x4ce013800f000a))) (q (q (w 0x4cc2b089590235 0x5c31e80bb01b2 0x18ec1a58005001a 0xbc32180410726) (w 0xadc03a800f1382 0x3c4e08005001a 0xafc25283fc805f 0x68c19780730926)) (q (w 0x8431e81f70bb2 0xa940c84075804a 0x40488993045a 0x167c2d885d3015e) (w 0x9ac3ef81450b5e 0x18f4071824b00ea 0xe8431d83570196 0xe54321862b0e3e))))) (q (q (q (q (w 0x3400b8041005e 0xbca020c00f000a 0x444085804d01da 0x94010809680eb) (w 0x8c06940418082 0x238a04bc1590042 0x34002862b0c7a 0xf3440d40bb801e)) (q (w 0x3400b80410c62 0x5a06cc00f000a 0x3c002800d0176 0x1d9413289b08177) (w 0x15a42a782ff1162 0x93406c824710f6 0x18f431580bb0496 0x5c0208631079a))) (q (q (w 0x25c0078005001a 0x34002802f0c32 0x10431880ad001e 0xbe007800d000a) (w 0x106032800d047d 0x4b40b387ef0c55 0x2a4317839f01aa 0x3c0028023001a)) (q (w 0x1e4204bc02f0042 0x42a05dc0210046 0x5842c4843b01ee 0x1e9c3d686370c0a) (w 0x190c05d89c1016e 0x25c30c83e30f3e 0x14006800f0d3a 0x11444f140d9805e)))) (q (q (q (w 0x150c265864711de 0x19242b289890e52 0x18142c488cd0aa6 0x2dc3d387ad0c6e) (w 0xe444e0863b0c86 0x9431e839f073a 0xd5c017841b004e 0x14006800f012e)) (q (w 0x14006869d01b2 0x34c3174097801e 0x8401180d98156 0x3400280970c62) (w 0x3de0178161001e 0x8ac08dc11504d1 0x18f4122813381c6 0x3c002800d0d3a))) (q (q (w 0x3dc05686188283 0x25c31881410c6e 0x25e0078005001a 0x1dc4317839f0ed5) (w 0x8401180ad0152 0x3de033806500ba 0x186205dc39f0175 0x3431b80f704ee)) (q (w 0x506007802f000a 0x6f424783730475 0x61c174830d0c8e 0x4440a0863300a2) (w 0x584033805d07c6 0x3c01780f70c32 0x25c31b8005001a 0x14406c863080a3))))))) (q (q (q (q (q (q (w 0x3407b861902c2 0x8400780050046 0xbca028c637005e 0xd9c1f08239098e) (w 0x1b3c11e84310a7e 0x35402087bd0ab6 0x18143b8862f073e 0x18644a480ad0152)) (q (w 0x3c0028023001a 0x19402e80210c7a 0x14404b802f00ce 0x94010819e8083) (w 0x366028826b03ee 0x92c0388963057d 0xa9424c811901c6 0x2ac3c9863b0fb6))) (q (q (w 0x144017841b0c7a 0x27e2038c04101f2 0x1fa4431813f0496 0x1c43b880bb1382) (w 0x17431e800f01b2 0x144017806700ca 0x151432180718082 0x1ca4038803e81b3)) (q (w 0x18ba038c027004a 0x18c41c380ab0732 0x1c43218881081a 0x34394803f01b2) (w 0x9400780050046 0x192a011c02f004e 0x14431e80231292 0x4b444c826a8047)))) (q (q (q (w 0x8602880250042 0x17c31780bb0ee1 0x19402e863d0b1e 0x8403a863300ce) (w 0x8c01889490c0a 0xbc04b80510082 0x18f40078005001a 0x3610d81d8800b)) (q (w 0x1522007c55b140d 0x127401f402188de 0x9623782b08047 0xaca013c46f0a01) (w 0x114401f402f88de 0x10622b803e8063 0xfa028c4f7007d 0x122401f405d890e))) (q (q (w 0x19e245803e80cb 0x7c2038c46f0331 0x128c01f407588de 0x2ee24f803e812f) (w 0xfa06cc4a5007d 0x150c01f40f78a8e 0x50622c803e8233 0xfa0b7c4f3007d)) (q (w 0x13fc01f419989fa 0x72627c803e837b 0xfa0ecc2ad007d 0x65c01f4195832a) (w 0x7ae3ea803e832f 0xfa0f8c7c9007d 0x20fc01f420b8ffe 0x91e405803e847f))))) (q (q (q (q (w 0xfa130c831007d 0x214401f41018202 0xaae408803e84ef 0xfa156c8cb007d) (w 0x235401f42b18c16 0xade46b803e8567 0xfa163c843007d 0x233c01f42c98f36)) (q (w 0xbce246803e859b 0xfa186c6b7007d 0x22f401f42918522 0xdc61c6803e8667) (w 0xfa1c3c759007d 0x1f1401f438d9216 0xd561aa803e874b 0xfa1d5c73b007d))) (q (q (w 0x1dec01f43f592ba 0xfe46f803e87f3 0x25621fec46f0c1d 0x134c36c44198a9a) (w 0x1544265846b0c2a 0x28c2b385690a9e 0x179c13c8687078a 0x14055863104fe)) (q (w 0x15a42a886d8883b 0x112405181870ace 0x10861c98384883f 0x12407286f103b5) (w 0x133a218c005061e 0x15943c481c50766 0x65403344338aa6 0x115e1e8856888a3)))) (q (q (q (w 0x87a22cc3d50ad1 0x14036421f800a 0x63e002818e80db 0x16520d4c0050351) (w 0x141c4446f800a 0x80e00282028713 0xbba13ec00504f9 0x1413f42ef800a)) (q (w 0x9e6002827884ff 0x1bc223ac0050d61 0x143694487800a 0x122e00286c68913) (w 0x1be210ec0050439 0x14031448d800a 0x30e00280c280c7 0xee2248c00512d1))) (q (q (w 0x1446843b9800a 0x127e00288fa893b 0x1f2251c00512c9 0x3dc2a04005800a) (w 0x6e40a4407d8696 0x29c22341498442 0x129e0cb806c894b 0x1a32071c11b01c5)) (q (w 0x364033411b8442 0x15e226ec47b098f 0x1d841b544f380a2 0x1fea27bc2931106) (w 0x245448984df07ce 0xb9c1ef84be89f3 0x12ac41286fd09f2 0x12fc0558700897f)))))) (q (q (q (q (q (w 0x12fe33080a90cf6 0x13f601180310755 0xb9227fc1870e21 0x61c388818b0436) (w 0x38c35e42e58452 0x1a4c377822b05ca 0xb9622a827e81c7 0x244a27fc4ff0d25)) (q (w 0x46c157850190d2 0x7c4354882508d2 0x1cc438084330f8e 0x8b4048818300be) (w 0x1bbc15584fd0316 0xac208dc0310956 0x15342b285058996 0x13fc349811b0e2a))) (q (q (w 0xbc1a583688237 0x144e14982cf0a1f 0x244a28ac6ef00bd 0x1c542a283691052) (w 0x7f41e288251026 0xd2c1ca8513004a 0x7bc27845178956 0x110c409847d0a87)) (q (w 0xa2c23482d907ae 0x169c2f489770502 0x164c2db88010c42 0xa940c1899311ee) (w 0xbc16786df0932 0x117406585170e12 0xa2e28a87010956 0x13dc33d83df09f1)))) (q (q (q (w 0x233436f80a9104a 0x163c35e85870cc2 0x145438084ab0e2a 0x13fc08d828b0cc2) (w 0x1aa2167c69301c6 0x46c1458257097e 0xb6634980e309fe 0x19ec14d841109f1)) (q (w 0x1984054882512a2 0x163c38486bd0a8a 0x198416c8715059e 0x46c28a87010516) (w 0x1a4c07184ff0956 0x46e246846e81c7 0x1f5a145c3d70b91 0x12a427b429b895a))) (q (q (w 0x15fc0128050859f 0x6541fa42d9870a 0x12a43c244bf8282 0x247c08d801089ef) (w 0x2a433d40118b0e 0x1dbc1c183c28237 0x9e41b380eb0752 0x14d429d853d08aa)) (q (w 0x119c37e89dd1226 0x20944f284e1020a 0x32c27cc0e30956 0x13fe08d80ab0e02) (w 0x43c41180e7037d 0x13144ee8915062e 0x38c024893503a2 0x187c050801681cf))))) (q (q (q (q (w 0x27c435440a181c6 0x1bbc46980e70142 0x84427f871101f2 0x2ac380811b01c6) (w 0x236a050c2630196 0x11242fc867b014a 0x159c2b283010dde 0x39e33d88b70aa6)) (q (w 0x5ec0ea411b8d52 0x4140d0866f037f 0x1e542558825006e 0x46c38844ff8422) (w 0x159426580e309fe 0x1aa42a980a10cc2 0x145625788dc8237 0x1c204dc09b1311))) (q (q (w 0xcf422a851d03ea 0x84427282b108ce 0x1340df45178956 0x145c14f41bf85d2) (w 0xdc08281a1037e 0x1c443ca84ab0066 0x46c07c85150136 0x132c07186ef0422)) (q (w 0x154c05086610aca 0x124100409b8d52 0x187c4b5801712b6 0xcc00b411b81c6) (w 0x8b40c5896b033e 0x19ec30f811b0162 0x26c07186ef11d2 0x98c05086610172)))) (w 0x26e38880e30422 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3910916933401425756178),(2,71333744642745472147267741),(5,128657491853445),(6,1153051262348558529),(7,1153061708313059515),(8,1148553157863235756),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(12,77380661420835825108852808),(14,116561655931021),(15,107761871454341),(16,139654554370151),(17,15638241382),(18,13423403111),(19,1144045712696524903),(23,14362927207),(24,15369789542),(30,900803498022609028),(31,140202900766822),(32,15772442726),(40,17114718310),(45,1751943139087859728),(46,9076870068534930620518),(47,5704892461),(49,923333042776555660),(50,9076870068534930358374),(51,1071984267951915110),(53,3911164656672047726610),(54,11678236816),(56,95668720124007),(58,11476983911),(62,9224389968582357172326),(63,14831755328),(66,1044945075854049412),(68,792728652911124544),(70,140754603131115),(75,15638012006),(77,125359358738497),(89,2550341651),(90,3959676953),(93,128108474212454),(94,1252047977959325714),(95,959369535638675603),(96,9076770979995400216723),(97,972895728690266265),(98,10403119255),(99,117658348617879),(100,122609909031058),(107,1053962173263577112),(108,1908838),(113,15033794656),(115,1008892085216739387),(123,16577650790),(126,7859177750649887268928),(128,9408902454660233035878),(130,127558718357677),(131,125908377215129),(134,32947139744651717431099436),(137,56080328040507),(139,954846692409614360),(140,17114783846),(145,4362461229),(153,5235023934),(157,14610172622886114959389),(160,15235047526),(163,193137990638882247014594314256),(164,124257364730019),(170,120960776315027),(183,16040943718),(189,128655344099495),(191,75566239552129320743100572),(199,123706736386201),(201,1040463),(202,11208515686),(203,11745419366),(204,140203773485158),(206,53332622442525),(212,11879686302),(213,8523309100),(222,140203772993638),(225,351316509224034320),(226,3959791642),(227,127555161235589),(228,16040452198),(229,54978534457362),(230,83019436843078),(236,118210990497894),(238,990910129817403545),(242,1026937271796375576),(244,2150192940044241323002223936479266),(245,1031442525658071142),(248,125908377215078),(254,120960709206169),(256,102816082665612),(257,7121285482900595490973),(258,9445881513402212671661),(259,51682885648403),(261,1148545463496523878),(263,129208187396269),(265,1062955626542637201),(267,8523710556),(268,140750441676945),(270,1450142),(271,12953460894),(282,572024226845114394),(284,12550750362),(287,9445881498006969516134),(288,8043699253277296402579),(289,8188084243),(291,1148545463496335462),(298,69825834000446),(300,1126029112009703587),(301,572010484225024059),(304,1148547113166618726),(310,12953297049),(315,1062975419899781222),(316,108312768168068),(317,109412279795844),(318,116009349562500),(319,124805442584708),(325,5167751197),(328,7969961826475842773094),(331,237708063293524588113074257936),(333,125909249630341),(335,954875284611965060),(336,1026932878649892996),(339,179226167279687),(340,179227241021511),(341,140203102093414),(342,140754603163750),(343,14362935495),(344,15839567974),(345,1108014716520022118),(347,129207046316134),(355,1153061707910266982),(356,8781695138458540515430),(358,15369347174),(359,125908847075529),(364,633902378211913135502300692680),(368,1824016129241759820),(369,6778749005),(370,125909316288644),(373,53330676260889),(374,53330676506653),(375,120407396073604),(377,1108011415703437414),(381,2089153),(386,137455530893482),(387,1153052362061488304),(388,70730573135648049870733469),(389,130306423800013),(390,129205167038566),(392,3579091739247999885385),(393,6494033130150255788164),(395,990887036516016261),(400,7248388125),(401,31435871780660140518457367),(402,286742),(403,436900842579345425),(406,274854729019146898384798203934),(408,1513254010118275088),(409,9445881513400602271846),(412,118760746303633),(414,1008921229187940496),(417,6107603012),(418,1031445275242807497),(420,14647120165776485146642),(426,609136625364445089288950366267),(429,463922444504809545),(430,59379802611780),(431,29319771890910581945122861),(440,140754603040870),(441,1130529415317070011),(442,27203708975713964217704478),(448,122610110759111),(451,1108016365586137190),(452,8191327264458147430550),(453,217709007192109),(454,1108016365787439206),(461,102264782684245),(466,1108014716520284262),(469,1148545463496261734),(476,67103463608374941675946141),(501,7379490354287904686212),(503,633895425966095133300089233584),(504,125909249663177),(506,140202900504678),(508,1148547111690059878),(509,2097345),(510,1144045712696500327),(511,572010484829044758),(512,125357748953229),(513,12913288357932669026334),(514,12913288357382577635358),(523,1008928926708973726),(524,572010484224860185),(526,89070240825369),(527,55531511857177),(528,74357129229059453252870342),(534,391858252256108583),(536,547231461933678811951114969221),(537,224305607041069),(547,3726688208735697469458),(548,876645),(551,14905446649199623692322),(552,1071984267951890534),(555,7248551965),(556,7248453661),(567,1148524020402225309),(570,990909028560691332),(572,4058752127208773902383),(578,128106528039079),(579,106114751766686),(580,120409074065540),(581,986391133604241540),(582,106114550341789),(583,120960574849203),(584,106114550341785),(587,463926292795432998),(590,7969952822574183719069),(591,1053962173867958469),(592,1044961021927170201),(593,7121285480700766822554),(594,3726688208736167247948),(595,91819825299558),(605,4095636605957378244654),(606,27447803929),(607,17114095718),(608,1031445275377049801),(609,9224480046622017118371),(611,130855172620390),(615,1837528577391312941),(622,8781541983078880698407),(626,1044961021927202989),(627,55531511914569),(630,572024229798092847),(631,125357748199527),(632,1648386740300103726),(633,9445881521099733975142),(635,125909249728713),(636,8449617709184031326304),(638,140203101831270),(639,8707894629371768701081),(640,631420150645618113491829825714),(641,1842015131635269648),(642,15368822886),(643,9076798002144061595846),(646,14610226646838981910546),(647,972894630856654951),(648,116561118691392),(649,8449581680389965160551),(650,13490323609),(673,1648386740300103743),(703,140754603065566),(704,129205167079597),(711,140199275798553),(712,32039854998555396720361488),(713,26374062098),(715,3837377677628564643910),(716,67077457846357),(718,1806001730732277836),(719,1783468336479453200),(720,1148555360443678815),(721,1810540),(725,7859155243649081778323),(726,14757800630218742456338),(727,1765453937969971216),(728,3219733),(730,1941725),(731,378321062276038674),(732,1769972933713313868),(733,3252501),(734,3350805),(735,3252503),(738,3350811),(740,6174646317),(742,3219749),(743,3252517),(745,3252519),(746,8154420250116200046739),(747,1053962173263904832),(748,3579019666808944074768),(752,3350833),(755,89070240825423),(757,3252549),(760,3763460089245669244944),(762,1148553160883421371),(763,137451504246947),(764,1783483732595425356),(765,262472305979671137239970709532),(766,106114483200153),(767,900808995714924616),(769,774708206148550700),(770,1144003375592931454),(778,1026909785281298532),(779,118758464290969),(780,729668911339962396),(783,102815948365981),(787,1148534464755277849),(788,963859390498111574),(789,864780198695960640),(790,729666712316706840),(792,954852191243370580),(796,7181475932),(799,53332622811168),(800,65893984305373307922112576),(802,1153047412648313005),(810,32947139699609121805582354),(823,108312365498509),(826,1053962173263609884),(849,4362559536),(866,1053962173800874068),(868,217710550695965),(870,959369535303106707),(871,16577421466),(872,14698373267),(874,619044377030187124733630783666),(884,15089873544343584096289),(886,631424986976058851116046663832),(890,981896881503576211),(894,1044961021926809733),(910,8449599696438547857609),(914,117112082825309),(915,2877912777172151681040),(918,884795),(919,1044950024327577745),(920,27447803922),(921,1941626),(922,3911115110478942322706),(923,140750441668761),(924,26642497554),(926,53330676531229),(928,9224480046622621261971),(929,67076786724955),(930,53330676531225),(931,85772108210204),(932,15570673830),(933,140750441783456),(934,127555161096231),(935,1144045712361414830),(936,128106527227976),(937,1153049063325016209),(938,9076798002144061595798),(941,9076770979996407218326),(942,8523358256),(943,463924643527991334),(945,118761551708229),(946,32039854985043496313012240),(947,8523595835),(950,8412440461270913384512),(951,959364587500781715),(953,1022438076189417668),(954,8191345281055680061594),(955,1031434827398955144),(956,11878793260),(958,124809067012292),(959,120960977666261),(960,9445777926760882086064),(961,127552476454976),(962,1044961022799683785),(964,753723),(966,110512731111560),(967,1157531217576067100),(970,15369347208),(971,51682885648409),(972,124809335472341),(975,120960776331477),(976,14462598670296438546457),(977,35736275525641),(978,118760745992345),(979,47833118367769),(980,12953428128),(982,8523309078),(984,1153061707910348975),(985,2474716446369630286023688616222754),(986,468414498119122961),(987,131403183644834),(989,1040492),(991,1062978720045277380),(992,129208187396292),(993,137451504115859),(995,1044961022799683717),(997,8449599696438547857613),(999,140750441619601),(1000,995382389537726610),(1001,884835),(1004,1062962223813861533),(1005,463922444504834121),(1006,35738288889881),(1007,53330676416541),(1008,968371786755547283),(1009,60480052568134),(1011,990894732896002188),(1012,5838979097),(1013,2877899259774924677136),(1014,3800475185030535675922),(1015,4362559520),(1017,9445800448059164459184),(1018,1837526928123871308),(1019,8188076061),(1020,6510043165),(1021,71335072974976157388144792),(1022,17181450413),(1024,26105626642),(1025,8523595838),(1026,53332421566534),(1027,17784127506),(1028,1148541615004516551),(1031,17181450400),(1033,1040476),(1035,47834460635158),(1036,67626139820100),(1037,6174711876),(1038,120409073885331),(1041,986405428933140620),(1042,15772483813),(1043,1925349),(1044,9076793500193768792262),(1045,138003475005653),(1046,14362566807),(1047,1581216),(1049,9076798002144061104275),(1050,1810559),(1051,140754602934447),(1052,1153052360450842800),(1053,105563317510208),(1054,15302230123),(1056,8523620381),(1058,7248552027),(1059,9408965496810155606215),(1060,94568201232428),(1061,1053962173263740972),(1063,14610393306415957008400),(1065,1053968221651796181),(1066,8523825231),(1067,842267149502496912),(1068,35738087579673),(1069,6510207008),(1071,53330676416537),(1072,1076452127142633570),(1073,4362330137),(1074,14610172622886114959385),(1075,237713202408993703785947955224),(1077,425883413369146834369548369936),(1078,6510313551),(1079,8187953187),(1080,1157550457016320096),(1082,869289846576422976),(1083,1153061708850094302),(1084,8117549279966917795987),(1085,745557),(1086,572024230268117079),(1087,69827176415297),(1088,9408947486809692741830),(1089,1044961022128595145),(1090,3911101602428973842466),(1092,8523358230),(1093,69825498456095),(1094,6510092319),(1095,120960776315059),(1096,1053962173263970376),(1097,4058752127208774099017),(1098,631423777423076960128133120178),(1099,4058752127208035762198),(1101,617050328923709510),(1102,51682885673030),(1103,486445941139406916),(1104,9076770979996407218271),(1106,129757741752521),(1107,2877899259775260237840),(1108,118761551708253),(1109,554002134774620228),(1110,32040113316027771239383056),(1112,32040113293504825300361264),(1113,14610298741271021862988),(1114,1783492529762345038),(1115,745501),(1116,794715),(1117,135804183290052),(1120,14462814860124271362078),(1121,463922444504735766),(1122,311315),(1123,1153061708313092311),(1124,876589),(1126,9445881440274957803545),(1129,13758734493),(1132,1369149815346544656),(1133,26643046418),(1134,127556839145625),(1136,468430992672432175),(1138,14610258206123582955552),(1139,3099395317541934219282),(1141,17114341552),(1142,14228324381),(1144,94568469331993),(1145,1148555360443310255),(1147,26642587666),(1148,1062975420906512580),(1150,53331682918429),(1151,7248552013),(1152,8523726942),(1153,262473817026211141840735059986),(1154,3837359656632179630088),(1155,1783492529426800718),(1156,436899746289295377),(1158,135805525623013),(1160,1144042962843959422),(1161,1053968221517553861),(1162,1053965472738410592),(1163,76774906955189633609343102),(1164,8523620437),(1166,8707908163813036957892),(1169,1053962173935091798),(1170,122602056458257),(1172,6778789965),(1173,1126020315916681373),(1174,120409074057373),(1175,842269899086995596),(1176,1810554),(1177,69827176415279),(1178,1062946280693801093),(1181,990909028023509125),(1182,1941563),(1183,8523309094),(1184,8117486221324723634308),(1185,69825498636350),(1186,125358553890916),(1187,1148541614467653792),(1189,127555161383015),(1190,140203706245335),(1191,8634121187518869881045),(1192,9408970009756772901077),(1193,3837341646082565283910),(1194,70730425507637967457575008),(1195,990909030104375495),(1199,990912327095419037),(1200,1053967671761666148),(1205,140200283185299),(1206,9408965512754617868503),(1208,9445881521099733917855),(1209,1031443076219551877),(1210,941309501624598596),(1211,9740349285416762376216),(1212,968376734759198867),(1213,8191345281055881388189),(1214,116004785676358),(1215,64079451742694310860136532),(1216,572010484829167686),(1217,53330676391961),(1218,7379400247656378327068),(1219,38387896242242555199766599),(1221,69827176439873),(1222,3837386685926861209608),(1223,237708063994631475549702422552),(1224,468430992672604195),(1225,5839044627),(1227,53332622581777),(1228,8449581680390435315910),(1229,7822320263809011974215),(1230,1031445275444158597),(1231,125908578640073),(1232,38387232159456451076022310),(1233,51133398310982),(1234,51683154124822),(1235,302088805457422456064091668524),(1236,1130529414847176891),(1237,7084391995851949506624),(1238,378327109589991442),(1240,436899744678412305),(1241,70730720768154582065520845),(1243,1837535724686655533),(1245,14610307753418347462734),(1246,896319142197739652),(1249,53331616079897),(1251,529870376669163829950157144080),(1254,123160269340827),(1255,9224480051020600803506),(1256,14610307748470075277357),(1258,54978534498322),(1259,26642587673),(1261,1783483733065187404),(1262,8634085154322931490912),(1264,122605680648262),(1266,125908377215149),(1267,8707908163813305417941),(1268,9076856554436439793842),(1269,1004359347591520278),(1270,6577340475),(1272,3726674691338470129689),(1273,67077525037138),(1275,8523661377),(1279,116556756066369),(1283,1153061709118554327),(1284,1031448024021803206),(1285,7248552021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475552,get4 s2475552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38c04d84ab0e91 0xb3403a81d28143 0x38c04d84e10422 0x17f435e409b8142) (w 0x27c2050c0e30136 0x28433080f90dde 0x2e427c87108173 0x28433080ab0e02)) (q (w 0x138c26d89548143 0x1607180050946 0x136c48a89dd12bd 0x5a05cc0e309c6) (w 0x1c0405c89350b56 0x1af410680050112 0x28435480e30c3e 0x2a433040058136))) (q (q (w 0x1af43d480e2802f 0x5c33d40898136 0xf041b54017800a 0x19bc00380f50fa2) (w 0x2b438082010626 0x1af4002867b041a 0x8e407181af0136 0x5442488163035e)) (q (w 0x26c35e80e3002e 0x1407340078112 0x198200bc0070d52 0x1c4427080a909fe) (w 0x19ec00380e3002e 0x5ec0d14005800a 0x1e041808703aa 0x5342468487125d)))) (q (q (q (w 0x22610181d0802f 0xdd2035c06b0219 0x204c1e383cf1116 0x28612b83548137) (w 0x234c49a84db1221 0xf3c21540b98422 0x12741b340e38656 0x3d622489ba81cf)) (q (w 0x10ac212807b1159 0x546035872c8237 0x120c06883770809 0x13c40298073132e) (w 0x177c312817303fe 0x1cd43f689d70c26 0xf1c4ed859d05c2 0x9ac3a281e3079e))) (q (q (w 0x14e0a1885b0146 0x154417c89d70219 0x159c21588e5083e 0x9ac3a280530ad2) (w 0x22ca029c14310b6 0x58e42d88e5079e 0x5ee18d831f08f9 0xa4c504839d0a1d)) (q (w 0x1ec40c78946837f 0x1b9a0c7c3370b0a 0x86c46e41d593fe 0x63c37d81d50d6a) (w 0xec19b82d1005e 0x63e25583a30a26 0x696255803b0349 0x1cb414984cb0ff5))))) (q (q (q (q (w 0x11bc1e686a10dce 0xf1409681390ce6 0xc7418c886d0852 0x1ad437d8659000a) (w 0x140d286591386 0x6fc05586e6834b 0x6940c7c18f0cb2 0x12640c586d70326)) (q (w 0xc7c18d817b0906 0x1bcc24a817a834b 0x149442a41a5834a 0x169c01641bf834a) (w 0x2ac05382bf0b26 0x1bac2a288810dce 0x9436b849906b6 0x15418e831b0632))) (q (q (w 0x6fc37d844d0a52 0xe84289402d834a 0x1bcc0c7802c837f 0x13da016c1a5088a) (w 0x69422286f30886 0x1b9c1e68422831f 0x1418e8319031e 0xd2c1b5418f805a)) (q (w 0xf141e686e703ab 0xa0418e83190846 0x12641ad86eb0572 0xb4002818f0dae) (w 0xc6c18c81a50a52 0x14a40bd402d863a 0x108c1e2836c831f 0x69618e8319072a)))) (q (q (q (w 0xc7418c87250845 0xafe1e6886c8407 0x1a82189c49b0b2d 0x86c2378101127a) (w 0x80a080c02d01b2 0x6943758379067e 0x40435a89c30cb2 0x1b9c18d80fb0ce6)) (q (w 0xc6421186fb057e 0x3ee42d812d063a 0xafc373894d1225 0xad415584d9055e) (w 0x1bec016805101f6 0xc6c18c82b88203 0xac207dc0fb0502 0x3ec24d86f30202))) (q (q (w 0x15fa07dc193005a 0x161402882c71012 0xb406c81930df6 0x3ee07d8005056a) (w 0x179a080c89d0dcd 0x69600a80130016 0x2732101c3c510d9 0x14cc11e84fb001e)) (q (w 0x123441b855b11e6 0x3e23781610b0e 0x121aac39d0009 0x1624002416182c2) (w 0xe761cf800486ef 0x121cfc58b0009 0x56c002415f82be 0xf061f1800482b7)))))) (q (q (q (q (q (w 0x121f1c5850009 0xf8400243e587ca 0xcd619a800487c3 0x12206c40d0009) (w 0x102c00244098812 0x103e20780048817 0x1219bc3370009 0xe8c002433b8676)) (q (w 0xe5e1cb80048747 0x121ccc3990009 0xe44002441f886a 0x10be21780048723) (w 0x120b3c1670009 0xf7400243db87b6 0x101e203800487bb 0x120a9c1530009))) (q (q (w 0x5a4002414f829e 0x5960b2800482d3 0x1221ac4410009 0x10ec0024437886e) (w 0x10f621e80048877 0x1221cc4390009 0x106c20b4005887e 0xcf620d833c882f)) (q (w 0xfa21d4c41b0751 0x106c1f643e98836 0x5b620d816c87db 0x41220dc41b0b19) (w 0xf7c4bd443f8956 0xb9e17389b28883 0xc4a221c26310e9 0xd6a237c31b0632)))) (q (q (q (w 0x1264375831d031e 0x11f619b8522831f 0x120e2a2840d10ed 0x22e21d808b086d) (w 0xdfa246c1930df5 0x1bac24ec659016e 0xc7418d8391073a 0xae419f876289ef)) (q (w 0xc7418d831906f2 0x13fe27b849b09f3 0x143e19a83e1086d 0xf6c0d288770919) (w 0x13fc4e380f70f3e 0xb5402c805700aa 0x13dc28782dd05b6 0x123227fc6d70de6))) (q (q (w 0xf6c0d2816f0afe 0x143c27f8337086e 0x11140bd44ff89ee 0x13fc289c49502f7) (w 0xf6c0d244ff8de6 0xa4c25484370f82 0x13fc27b850f066e 0x145e1ed836689ff)) (q (w 0x15140c74547869a 0x151c0d288770232 0x13dc28781930df6 0xd920c7c4ff0dae) (w 0xfc227bc3b5077a 0x13dc0d283e10ee6 0xd5414984a90f82 0x151e07d86d689ff))))) (q (q (q (q (w 0x8fa27fc18f09fe 0x1bec207817b043a 0x13fc37983370326 0x13e436b417b831e) (w 0x12720bdc6eb02f6 0xc6c375817b073a 0x1034246417b863a 0xb2a0bdc18f02f6)) (q (w 0x101c0ec82b7093e 0x19a11fc33706aa 0x6920cdc5210336 0x7240b7806d0816) (w 0xb2c168828d0336 0xcdc1aa818f0672 0x6941f084348337 0xb1403684f7024a))) (q (q (w 0xa361aa818f0072 0x127c1da83bd06cd 0x63c0e4828d05a6 0x7260cd833706aa) (w 0x102c146849f05a5 0x724290821d0412 0x66c19b8355031e 0x874207848c8337)) (q (w 0xcdc0cd816f0a42 0x124c24d84950dae 0x63c27f86f302f6 0xfe4018850082f7) (w 0xf8c37d418f8696 0x5ee0bd819b8326 0xcfc1a583790dd5 0xc6421183c506d6)))) (q (q (q (w 0x7260bd831d0636 0x3ec36b802d03e1 0x127c0b7838c8413 0x14c41a7834d04fa) (w 0x185c32c416f852a 0x62c11686eb016e 0x82c1d582c90586 0x216c37d812d00a2)) (q (w 0x5ec18e831f1202 0xb407d86d7012e 0x20a424f40fb8392 0x1e6407b81d9056e) (w 0x82437985130726 0x552105c1c901f6 0x5ee0bd83a10406 0x19cc07581cd0edd))) (q (q (w 0x127c0bd86590152 0xb40a080410bce 0x3ec29e831d0636 0x72414a820b0dd6) (w 0x72414082b881f7 0x1bcc07d86d70936 0x3ee18d83190412 0x5ee07d82bf0dcd)) (q (w 0x3ec080419b8336 0x692080c31b063a 0xd441a9827d0522 0x1bec130840d070a) (w 0x6540bd83970326 0x271c07b81d903d6 0x16402b80550202 0x2ec16e82db05aa))))))) (q (q (q (q (q (q (w 0xe5c1c240558a8e 0x3ec23786e680af 0x159202cc0550de6 0xccc26582ad0a96) (w 0x16436b848d0336 0x1640bd833680b3 0x16418986d680b3 0x3ec373831b0632)) (q (w 0xb601680550de6 0x19da02ac4fb00d9 0x10d202cc8ed0e8e 0xb43f540fb866a) (w 0x5ee01687ec8203 0x19520c9c02d0d91 0xb42cf4195805a 0x69601685f88337))) (q (q (w 0x16ba02dc02d00b5 0xb428141c9805a 0x7ae01687f4839b 0x1672101c02d0b71) (w 0xb41704209805a 0x98601685fa8417 0x1d92086c02d0219 0xb4427428d805a)) (q (w 0xa5601688848523 0x22c215bc02d0bb1 0xb445342bf805a 0xb1601688b48587) (w 0x241a164c02d1205 0xb414b42cb805a 0x4ee016813a852f 0x51a12dc02d04b5)))) (q (q (q (w 0xb43744147805a 0xb6e016844685ab 0xd7a16ec02d131d 0xb439342e1805a) (w 0xc6601683748627 0x219218dc02d10cd 0xb43d0431d805a 0xcce0168734863f)) (q (w 0x70a19cc02d099d 0xb42c841c3805a 0xd7e01689f086a3 0x1eca1bac02d134d) (w 0xb41c54397805a 0xeae01689d08717 0x10620f4c02d03d1 0xb421943bd805a))) (q (q (w 0x44e01681128817 0x129220cc02d136d 0xb402f4433805a 0x4ce016813280bf) (w 0x26a035c02d00d5 0xb44ed409b805a 0x3d601680f4888f 0x15fa016c02d02a1)) (q (w 0xf8c0d48151881e 0xa1c2f581a488df 0x127608c84f2891b 0x8fa0b4c1690431) (w 0x3dc0ec8421012e 0xf6c48842198696 0x13043e0823f87c2 0xf6c38e44218526))))) (q (q (q (q (w 0x20944a744a5869a 0x15742af86c4899f 0xc04259810c89e7 0x444074897e89ef) (w 0x90a27cc61f0216 0x113e1058333089e 0x90e46d845f0485 0x13fe2a2840d0af9)) (q (w 0x67a23ec4af08f9 0xa9424b818b1136 0x9a403b81c28a03 0x1b120e1c2450d46) (w 0xcf2122c4e309b6 0xb42281c02700c2 0x50c3f74513866e 0x1526125828c8a8f))) (q (q (w 0x6822c2c1a90a3d 0x102424e45898316 0x146c0fa874e8b17 0x70c352458d88ce) (w 0x165619c88fe8b23 0x119623283030a31 0x4ca2cbc15f00d9 0x1264449459b8492)) (q (w 0x5d439c831c8b3b 0x99c13480a303be 0x17c03541df845e 0x206c2b4854f05fe) (w 0x8be053887b0ace 0xb22cfc9170d31 0x1abc2a9872d13e6 0xe2a016c699122e)))) (q (q (q (w 0x56c1ac802d11ee 0xf141ea83d30d02 0x199c43d80a7045e 0x8bc1e6802d8156) (w 0xf561e6822e8717 0xb4e257833705a5 0x16da2d2c3c10d01 0x46a2d3c2a51326)) (q (w 0x167208dc5670a9e 0x153c2b284b50966 0x16ae10885148b53 0x2a433345af8d32) (w 0xb222d7c1c10b5e 0x153c2a88463014a 0x16ce24d85650a4a 0x6142d985af0dc9))) (q (q (w 0x22dc052806a8b5f 0x16bc2d9c4d1099a 0x239a2d7c1870d32 0x116405282fd0592) (w 0x153c2a884630ad2 0x10d2164c5650a4a 0x116619b815b0746 0x24422dcc03100c9)) (q (w 0x1240db8605103a 0x187c3ec81db03a6 0x3a421886048b83 0x10c607689110c3e) (w 0xee22e0c20d0b81 0xc3c48883b7076a 0xc3e21884a30b82 0x245c25180ff002d)))))) (q (q (q (q (q (w 0x1240444017861e 0xbc40db82410c0a 0x5e30f801705d2 0x22610d839f04dd) (w 0x9d2120c24f0265 0x108a187c39f02ce 0xe8406e43b780f2 0x11dc43e43b98076)) (q (w 0xc8c4d044318a4a 0x14a421883788647 0xc8c116437987ee 0xede1db84248647) (w 0x26044c3889d0be2 0x97c1fb8341079a 0xd062a6894304ba 0x10a41ff80b7028d))) (q (q (w 0x17cc27583310552 0x16c0e6828d0c02 0x11ec1bf42a987ee 0xde424a8323044e) (w 0xa32113c3f71286 0x51c19580b7134a 0x10941db84230966 0x97c12783f7042e)) (q (w 0x14aa198c94304ba 0xd9c19f835b0976 0xcc41e283c7079e 0xfdc4a1856d04ba) (w 0x11c423d832287ff 0x97412f85f106f2 0x2dc193837f0647 0x12cc2b2432787ee)))) (q (q (q (w 0xcfc1d488a88863 0xc9c1bd82b50662 0x21044a1836f016e 0xaa2193c3f71202) (w 0xc8c0a388050c7e 0x97412f824f07ee 0xc8e218832c8553 0x4b408580e5094d)) (q (w 0x13a403383230852 0xa8c4be89568647 0x97c04b8322865b 0xcb41e3854d04ba) (w 0x95c328864d00de 0x210415483b7078a 0xc9c32b89431202 0xcfc1a2432387ee))) (q (q (w 0xde4113852b0cc6 0xaa41db83c50646 0xfdc480854d0cae 0x89e42083271286) (w 0x89c15a83a907fd 0x21041fb890106de 0xf341888340844f 0xa8c26e42a987ee)) (q (w 0x2dc116837f0316 0x13a411382a90cba 0xd6a113c3f71202 0x60c464844f052a) (w 0x56427c868f030e 0xf3435c86770d4a 0xcc41e283cf078e 0x89c4a18257049e))))) (q (q (q (q (w 0x21041fb89010a9a 0x1ae41368676852b 0x93c42082950682 0x109214ac2271286) (w 0x81a0a3c3b7028e 0x16f40578207812a 0xf1c3dd84b303d6 0x97c12e8147079e)) (q (w 0x24044208943049e 0x89c065829506ae 0x16340d0414787ee 0x19f4255839f0436) (w 0x19a214ac4cb030e 0x15ac3dd82950f52 0x904336429582ce 0x1e9214ac147052a))) (q (q (w 0xbfc3dd42a98746 0xa22143c2a5050e 0x14a444b859d092a 0xa1c1bf837d0ade) (w 0x1254441867c850f 0x19c444b83550926 0xa261bf82bb0ade 0x61c334878f0e95)) (q (w 0x26141aa899f0cfa 0x4b406780790512 0xa1c16186770cda 0x28c2c985d10322) (w 0x22240b984bd0bda 0x8b412f825d0156 0xa5432680b70456 0x8343c64079828e)))) (q (q (q (w 0x267c33e81870cd2 0xa4015867106aa 0x62c336807901a2 0x222416180ab0cee) (w 0x8ac12f825d028e 0x193405b822d02e6 0xe7c407402b852a 0x10d2106c16100f3)) (q (w 0x4ea12ec355066e 0x454189413b8e72 0xa26058822c850f 0x13a423980f70b71) (w 0x8b214ac18b0926 0x78418942bb8316 0xc8e2d982c88623 0xd9c0aa899d04f9))) (q (q (w 0xf4439c839d02e2 0x64e2b48193078a 0xc9e0fd81f90335 0xc8a196c34f04f9) (w 0x54c0364323830a 0xbe415c416582ca 0x90c162433185fe 0x77a1a0c565099a)) (q (w 0x36a0efc5550492 0x7b427840db8746 0x125c22681ca8493 0xe8c28943458ebe) (w 0x80c460434f8076 0xede140897486f3 0x1e7a1a7c4af069d 0x49c1e143f78722)))))))) (q (q (q (q (q (q (q (w 0xffe268806a824f 0xe443ad4431899a 0x26405b8348889f 0xe741e0843a8133) (w 0x1044f4434982b6 0x11c61f182ac8083 0x11c2239c3e309fd 0xb9c42544778ab6)) (q (w 0x1c743e0877d069a 0x11ee25482930742 0x1aa251c2a50661 0x14ac04a87890762) (w 0x129e2a98565099a 0x12ee3c483c511f1 0x2a405281930c9d 0x212c26f846a89bb))) (q (q (w 0xb020ddc1bb1226 0x97217fc2ff05f2 0x11ae1cf81610782 0x1f3c39b80550a35) (w 0x1a0a02ac5870436 0x15440d244f18aa6 0x36c34444f98a9e 0x8b43af80330162)) (q (w 0x5c40b980bd0c06 0x1a0c19985bf01d2 0x14ac2a9854f09f2 0xf240ad817b0216) (w 0xf141ac83d3079a 0x19a4055864f014e 0x12d42b240db815a 0xd641e4852b034a)))) (q (q (q (w 0x29c39c84f9045e 0x12d41e9822e896b 0x144e1ac852a896b 0x12d42a6881302ee) (w 0x16e62a582ac8adb 0xf8c0bb852b01b6 0x1a641178359079a 0x1a4206dc4b50ada)) (q (w 0x7f42db83f3040e 0xf0407c80cb0692 0x151422743498d1e 0x113e3af869086b3) (w 0x20ac01f83550701 0x144156857f0a6a 0x193a1c0c3e30d1e 0xe441ce8691119a))) (q (q (w 0x1a4446685a6896b 0x1a3c25a882b09fe 0x169e2c7864e8adb 0xf0423584590d0a) (w 0x13fc227446b87c6 0x15b4415817302ee 0x1a42227c68f096a 0x113c344456d919a)) (q (w 0xf041f1838108d6 0xe0607c80db0d1e 0x264c2db81730689 0x16f6466844f854a) (w 0x13a441289510af5 0x5dc34a847f0956 0x11fa0bbc18502e6 0x111c2b2844b0966))))) (q (q (q (q (w 0x1ce406680e309f2 0x1264462822d0b6e 0xd0400784f08b83 0x28c2c781cb0d0a) (w 0x7ac16a84248b87 0x154423184d10ac2 0x7f432744258a56 0x1a442a281770b86)) (q (w 0x36c34784990b7a 0x16f6344838101f2 0x152c44a83410d29 0xab429a85390a6e) (w 0x36c34785bd0232 0x25b415745bd8702 0xaac4128951099e 0x14408c80230062))) (q (q (w 0x3e42e185b68b8f 0x65407a45d181b6 0x6141a088db0aa2 0x23142e38695107a) (w 0x3d615a80db0d1e 0x15fc163840d055d 0xb1e1f1805101b2 0x9424b83590d21)) (q (w 0xad411680b1058e 0x6560528194858f 0x17042a785510592 0x126c16380f50682) (w 0xd0207ac1850d1e 0x15fc503840d0a96 0x212c17a84a6858f 0xb262ad85590d06)))) (q (q (q (w 0x104442583e70b79 0xb1c27a82c90afa 0xb1e2a28445056a 0xa0423085a306d9) (w 0xe5428383f3084a 0x170c04a854f0c9e 0xf8c1a086850ba2 0x126c2a282c70b0e)) (q (w 0x111415a8025030a 0xd1c2e88380858f 0xb1c34882a506fa 0x211c18442c7830a) (w 0xacc29a853b055e 0x14406c83f500ce 0x117415a82c70232 0x143c463884a80cf))) (q (q (w 0x10341f1887700a2 0xf6c42542b38a8a 0x19a42de8698858f 0xb2634283230482) (w 0x22dc2d483310219 0x1a4424c82a509ba 0x212a184c45d03fa 0x1dfc2988299074a)) (q (w 0x21041ce836706da 0xc2401182ab0d32 0xc260fe82b5055e 0xe7c30181710691) (w 0xe74342899d02aa 0xd1e1ab81470482 0xd1c34c844f0555 0x32c1ab83090cd2)))))) (q (q (q (q (q (w 0xad40fe82af0d22 0x112422f83968613 0x61424d854d0f76 0x2944038976868f) (w 0x16f401f8669054a 0x1e641b6828107c6 0xad415780cb073a 0x126c1a38699030a)) (q (w 0x7f434883090d2a 0x6560ca8456807f 0x1a14115824b00cd 0x19a42db800f0122) (w 0x154c2a88683032a 0x62c01f83410892 0x6141a3869901ea 0x32c1ab83090d2a))) (q (q (w 0x13f201fc1fd0d22 0x63c04f860302fa 0x15141e186ed004a 0xfc15a83a90822) (w 0x19e2ac834d053a 0x1e9c34283770af9 0x225423a809f8d06 0x3d601f864f08aa)) (q (w 0xf0c07a848b013d 0x1a442ac834d0812 0xfc327877f0722 0xddc2c78684813f) (w 0x19c04f8119096a 0xa7401f864f0efe 0x27e05b88c280cf 0x8d43da81790201)))) (q (q (q (w 0xf0c1c780df0546 0x2c414a81ed07e6 0x8ac49f85730aea 0x95c3f486910aaa) (w 0x3d629c84890d06 0x9401880230141 0x2c41f98691071e 0x95c3d687670fd2)) (q (w 0xfc327854d056a 0x115436886028143 0x28434189a90a82 0xd34033869901ea) (w 0xfc3278281053a 0xe2406287748143 0x2c61a68391080e 0x21aa062c8410d31))) (q (q (w 0x10a412f84eb065e 0xfcc40189330ae2 0x38c06286690882 0x31634c854d075a) (w 0x31409c892d0cd1 0xfc32782b50162 0x14cc01081ab0d06 0x3c442b40218d32)) (q (w 0x8f411d81690c06 0x1a0c342839f0da2 0x1fa41138257049e 0x14b401080f70d22) (w 0x19c34c80a10a66 0xfc327829d1226 0x62c15282f28043 0xad4157822d06fa))))) (q (q (q (q (w 0xcfc2988691016e 0x8401f864f06d6 0x12ea010c02103aa 0x982033c5530e66) (w 0x15942b480a90aa2 0x22aa050c357107a 0x2842b2856905fa 0x159a050c6950c9e)) (q (w 0x13e4058c52b0762 0x28c46d845f00d6 0x126c05084d1099a 0xfc32780210d2a) (w 0x3162c786988143 0x1a3a078c5530681 0x2ac0f240f581b6 0x5a648483128203))) (q (q (w 0x1a240bcc3550949 0x36c34783db0042 0x38c086417d85e2 0x15a4334854f027a) (w 0x841e283df0ace 0xbc422e88a50d12 0x1a420c7c17d075a 0x13041f9864f0f2e)) (q (w 0x19a4344844108f6 0x149c1e283d10042 0x63c26585650ad2 0xbc40be80db0d1e) (w 0x169a010c1c30d06 0x1a440a3869908f6 0x5f606d868f0982 0x1fdc2b4854f0219)))) (q (q (q (w 0xbd41f38669116e 0xf1425487c11096 0x8422e829302fa 0x1f020bec0db0d1e) (w 0x1264251418f8956 0x25e41fc8691032b 0xa741b086030446 0x132432781bb031e)) (q (w 0xfb40a184f508a6 0x43417a80e31096 0x12dc34c854b0aa2 0x15a440985670996) (w 0x8422e81c30d06 0x5f434480db0d1e 0x93c062418f878a 0x63c01f864f0e8a))) (q (q (w 0x36c347817d0d12 0xf8426c884a818b 0x212c3df8021018a 0xa4c062802107c2) (w 0xabc0ca82aa82fb 0x4341f184830d22 0x153c2a886990ad2 0xf842b388131096)) (q (w 0x41c344803f078a 0x86062802108ba 0x3d20c7c3e30905 0x5f41b640218042) (w 0x1a3c14980c506aa 0x8b20bec0211092 0x2dc22e80a313aa 0xfdc010864f0d22))))))) (q (q (q (q (q (q (w 0x212434780c50782 0x15b415641958042 0x1a642ad83e309fe 0x65433487dd049e) (w 0x84327817d0d12 0x860e18683018a 0x8434a849b0645 0x1344125811a818b)) (q (w 0x4f422b873d04d6 0xbc1a7864e8237 0x1a641f182ad0b1e 0xee4327417d849e) (w 0x5f413487dd025a 0x1a2401086950236 0x1a6208dc691018a 0x10e41f183f31006))) (q (q (w 0xf14134812d04ba 0x5f61e8833706aa 0xf8c15684950645 0xf440be824f0d32) (w 0x1a2401086950236 0x1a62062c669018a 0x97208dc24f08e2 0xcdc1f187b102ca)) (q (w 0x127c1aa836482fb 0x51c1f080a10d12 0x156c2af86991096 0x1a0c06285370aba) (w 0x28607a86910386 0x63c28782c7086d 0xe4c19b83e3081a 0xbe403d8350818b)))) (q (q (q (w 0x4f4215856904d6 0x28415a80c507a2 0x8441e88b701ea 0x5a43ef40c58cd2) (w 0x934125847307a2 0x10340128506828f 0x51c39e83910566 0x156c2a280c50d12)) (q (w 0x28433481c30d06 0x4bc14640a181ea 0x9a427683d700ee 0x15343ae881304aa) (w 0x20f40508699049e 0x2860108669116e 0x9a40f08077050d 0x316114822b04ce))) (q (q (w 0x314125824d0625 0x236c3a688c4828f 0x12bc0be803b02c6 0x20f434a803f0d12) (w 0x193c13281f70042 0x31412786990b1e 0xf020b4c0db0d1e 0x1ec0b483c50856)) (q (w 0x1a3c0508265028e 0x1a220a3c0c501b6 0xf043278459007e 0x80c15f831f07c6) (w 0x159c2b4855109a2 0x36c34780a10d2a 0x31412786990496 0x51c1358021107a))))) (q (q (q (q (w 0x97424a82c88143 0x1a5413183e30236 0x156c06d868f0042 0x1a0c062824f0d32) (w 0x51c135812d0386 0xafa062c0a1078a 0x28406283cf078e 0x86010883d028e)) (q (w 0x90c22f87430349 0x1eec26684d11026 0x5c40e540a18a9a 0x19a44a080e90c06) (w 0xfc32780a90146 0xa6414e82930d12 0x204c34183c511f2 0x1a543dd84cb0356))) (q (q (w 0xcac28040c58142 0x20143bc81cb0666 0x841a282a502e6 0xe5420882d881b7) (w 0x1a441f685450696 0x193c03580db05ea 0x3c33480a9014a 0x15a4341854f0aa2)) (q (w 0x1a2424c87890ace 0x1a1406286990b0e 0x7a206dc3c50042 0x172c1ad81890a52) (w 0x5dc2bc880107e6 0x8434285870932 0x144f080d48237 0xae415e83290052)))) (q (q (q (w 0xa0445d811a828f 0x59c15281470aae 0x120c27a864f0d22 0x212c05480a50962) (w 0xe041f083db0cd2 0x1a2424c80db096a 0x1a1406286990b0e 0x23c432740db8042)) (q (w 0x36c01fc03f0b7a 0x1a6401086850b0e 0x16e206dc689018a 0x24c401086850b0e) (w 0xfc062869901b6 0x8434286890b0e 0xb1201fc0c50d32 0x236c007846b09e2))) (q (q (w 0x193c05480a30cd2 0x20f43bc84af11ba 0x1a6401086850d2a 0x11b2007c03f018a) (w 0xa4c25482cf0b6a 0x105a007c03f001e 0x3d2010c3bf0252 0x88412c400f801e)) (q (w 0xd2c1d4403f8aba 0x197a062c36b06da 0x53c2cb40db844e 0x46e47b83aa81eb) (w 0x722094c1ef08f1 0x197a09ac135028a 0x11ca0a3c65d0722 0x151420683850a6e)))))) (q (q (q (q (q (w 0xe4428341698732 0x5f610a800e82ef 0xd6a082c105001d 0x17220c7c59d0a52) (w 0x65609182e1079e 0x59400241bb9172 0x149c216875e83ab 0x7aa0f2c2a50a4a)) (q (w 0x73445b83390642 0x99c0fd88c905ba 0x7b615286ba83d3 0x7be19e8087034d) (w 0xafa10ac521060e 0x232420c85510b2a 0x2c009827a844f 0x12ac4864235802a))) (q (q (w 0x75619b81d484af 0x150212cc753001d 0x1384007425f8912 0x7a4097831a84f7) (w 0x93c43f812304d2 0x16a432b42878a9a 0x228214ac9e50562 0x15c4012865f028e)) (q (w 0x279412b82b1052a 0xd5c331810d09ee 0xc04265800f0a9a 0x1eec08b85b30f76) (w 0xa1c2a685670796 0x13b41288254822f 0xc6c2ba42518a9a 0x15341288117049e)))) (q (q (q (w 0x106416a826a822f 0x26e128854d0136 0x45e2a6898b022d 0x93e1f1840d0939) (w 0x1f8a12ac4df08c9 0x45c3294287854a 0x19b422c86b2822f 0xf04073407f80fe)) (q (w 0x74400740e7801e 0x6be0d7800e83a3 0x46a14ac443001d 0x60c05184bd0672) (w 0x23dc27c42b39172 0x84400742b989aa 0xaf6271800e8423 0x3a163c4db001d))) (q (q (w 0x74c00741db83b6 0x11e023800e83a7 0x3a025c04b001d 0x75c007404d809a) (w 0x6ce0d9800e83af 0x3a024c049001d 0x6dc00741b5836a 0x6b60d6800e836f)) (q (w 0x3a0e7c1cf001d 0x10c00741b18362 0x116022800e8087 0x3a164c795001d) (w 0x7043db41a98352 0xb76243800e85b3 0x3a170c6f5001d 0x84c00742f18c82))))) (q (q (q (q (w 0xbce3a5800e8427 0x3a17ac8d3001d 0x17dc00742f98ffa 0xc6e30f800e8613) (w 0x3a031c063001d 0x139400742cd859a 0xc8649a800e863f 0x3a197c9e5001d)) (q (w 0x83c0074339887e 0xcfe2ea800e841f 0x163a100c201001d 0x191400743478382) (w 0xc5e18b800e8693 0x3a186c30d001d 0x16040074205840a 0x1e003800e86a3))) (q (q (w 0x4205cc0b9001d 0x70431340118382 0xd66237800e8383 0x3a1adc879001d) (w 0x16140074245848a 0x5e00b800e86c3 0xd6a007c5ab001d 0x1074316435b925a)) (q (w 0xe06009800b06cb 0x1322027c04f03ad 0x1b20dac45b036a 0x14bc26481b102a2) (w 0xd6428f833b011a 0x5462ab84f5058e 0x1dc18981150455 0x1114133826911c2)))) (q (q (q (w 0xe5a08ac187092a 0x796222849503ca 0x68219dc6710cf2 0xcdc257852110c2) (w 0x141e083a686b3 0xc8c19d80f5087a 0x112424a857709f6 0xe021c2c54507c6)) (q (w 0x102415e8381802a 0xf8c1c2857f0a3e 0x2c0f285fe870b 0x4e00a80131246) (w 0x15fc28f8409057a 0x139c36241e587c6 0xf141e083dd07ca 0x594191843d0676))) (q (q (w 0x7942bb84fb0032 0xf8c2248495070a 0x11fa00cc5450a5a 0x64274850b0b12) (w 0x454108818506b2 0x61c22283e302a2 0x102400941e5892a 0x6419a81e50afe)) (q (w 0x4542a2818506b2 0xf8c0a884490422 0x4e0c38495088a 0x9a4470807711b1) (w 0x6624a844504ce 0x8ca04ac0950b59 0x104c03641158972 0x15ec2be838109f6))))))))) (q (q (q (q (q (q (q (q (w 0x1c19e408d811a 0x84418f827b0692 0x54616a8226800f 0x1b520f2c27b1239) (w 0x26a411186cd01e6 0xd663a7851c844f 0xb2e165892909f1 0x9da1c2c0a311b6)) (q (w 0x1f04488802f09be 0xa4c4cc81790842 0x9de1aa83370952 0xe3e05485a506d9) (w 0x16941b3439786aa 0xd541cb80a902de 0xa405b80d082df 0xd5419b802f05a2))) (q (q (w 0x12020b7c16f0e1e 0x8442f782a70b12 0x28c0c281870b26 0xdbc10c8495088a) (w 0x9dc38c84af02de 0xa041c7416f856a 0x7fc03d80730582 0x126c135826903c6)) (q (w 0x28c46d85db030e 0x7fc04486c283ff 0x9e20ffc16f0dca 0xc6c3f388230172) (w 0x2a4340835f0d5e 0x11742008363030e 0x6bc02680628433 0x24b40a780f50702)))) (q (q (q (w 0xd7c357859f06a2 0x2a434083c1091e 0x7fc10c81870196 0xe7c179406382de) (w 0x2a4340416f82c2 0x1240eb416f82de 0x3d43e181af06ca 0xf0418d859f06e6)) (q (w 0xfdc38787a70d5e 0x7dc05486810782 0x9ec0b786c304d6 0x18e03187190196) (w 0x218c0b7c1830585 0x18c13581fb03f2 0x2a4106868080c7 0x18e03186c303ff))) (q (q (w 0x1c1a106c3350f01 0xb12031c0630156 0x46c46488f70572 0x232447b81628237) (w 0x1634397833c82c7 0xce41a4827b0532 0x1c642558163065e 0x1d141c2841b03ee)) (q (w 0x2ac383826304d6 0x14720b1c0630146 0x84c0e9833d07fa 0x9ec1668299104e) (w 0x84e255821b0672 0x84c46488f7088d 0x1c6419786e501c6 0x1e241e7806b099a))))) (q (q (q (q (w 0x46c00b86af0e5a 0x28c0b186c31172 0x2a405586810e0e 0x1694383406380c6) (w 0x212035c0ab026e 0x12ac37e80cd0576 0x7fc36181370d02 0x2ac383827700c6)) (q (w 0x61c2cf40858196 0x1ac340835f0d5e 0x4b40ff86c3026e 0x1ae042871900c6) (w 0xcbc1094085870a 0x1b0c05587070566 0x1ac09c86810286 0x18e042871900c6))) (q (q (w 0x59c48c88eb0d01 0x17c14a874702fa 0x29c0bd851280d7 0x8bc2b083c907a6) (w 0xf4c2a78378810b 0x15a42b2887b023e 0x19c44c287db102e 0x19b41ab89ff010a)) (q (w 0xdbc017834f00d6 0x282c055864d017a 0x173c0c481730b7e 0x15a41e984f911b6) (w 0x2142b2805f014e 0x2f6108847c810b 0x103c15e833506c1 0xdc42bf85590cea)))) (q (q (q (w 0x38e1f18051055a 0x27fc1ea805f0d02 0x2141ab806b0cda 0x12fc120868080d7) (w 0x46412f40858cda 0x1cb4340854b0cd6 0x19d419687bb0aca 0x83c3e3831f0996)) (q (w 0x19dc01880230562 0x231208fc08500d6 0xb2c2e988db0322 0x19f4125818501c6) (w 0x27dc08f81330d02 0x1b4433540e38cda 0x23c39884cf0816 0x19dc01187c70c32))) (q (q (w 0x61c33e803100d6 0x21607180850306 0x154426a81290519 0x23242b385690a4a) (w 0xc9c4eb81e881c7 0x1dfc00a411f83f2 0x186422a803f05ce 0x19ac1ce899d02aa)) (q (w 0x275c20583c50c9a 0x12ac19381cd01c6 0x9ac12681f903f6 0x19b433b808504d2) (w 0x5bc14b401580d6 0x11543bf84ce807f 0x19dc4ce81550c32 0x19d2071c4ab00d6)))))) (q (q (q (q (q (w 0x38c1f083db104e 0x1ac33b864d073a 0x4b6091831c81c7 0x19b400a80e313ae) (w 0x19d41f084c0802b 0xcdc4cc87c1005e 0x19c4149817906aa 0x21400a84930932)) (q (w 0x19b200ac06b0cee 0x254a00ac0150376 0x38e4d1826105ee 0xb840d4804703b5) (w 0x6bc07980ef00da 0x11e111823b047a 0xa22077c001015d 0x19ac0e58227031a))) (q (q (w 0x115413f81c3011e 0x95c233829d0a76 0x21413d84ab0672 0x19b4035867708ba) (w 0x26141be4015802a 0x200c1d784f681e7 0x4e63dd854d0ae6 0x21422285510161)) (q (w 0xcea058c0150cfa 0xf8c0c284ff017a 0x1784340854b0032 0x9840f588130ace) (w 0x21403584cb09a2 0x5433e866d0892 0xbf413041558162 0x2c40aa84630ad2)))) (q (q (q (w 0x214222849500d6 0x2c600a867d0892 0xad41ca80f30cf1 0x1234293809106da) (w 0x118c2b288db0502 0x111424a806b0cee 0x5433e8449010a 0x2442b082428123)) (q (w 0x24a445c82cb078a 0x5433e83850c9a 0x10ac03d82b68123 0x6409482d5057e) (w 0x24a40f585e10122 0x19b422480b11172 0x19f40428445092a 0x61c33e4019802a))) (q (q (w 0x193200ac019002a 0x1ac33b82b3020e 0x193425580548033 0x1a042c382ab119a) (w 0x32015c0150056 0x132c015400d8652 0xdbc00c82af0ce2 0x1d7c124859c8057)) (q (w 0xf3c10586250556 0x15942b486810a4a 0x19c4157802b0f76 0x232445c836f0032) (w 0x1a042a280108033 0x5439687bb0cd6 0x108a008c0190cf2 0x15842be83f3001a))))) (q (q (q (q (w 0x542c384cb0a96 0x7f4159864c801b 0x159c1e2806b0cee 0x6433c8545001a) (w 0x774326400d8022 0x1ac33b834b077a 0x343408813078a 0xcbc006c0190cf2)) (q (w 0xb12008c06b0cee 0x24c0c481150b9e 0x639685530002 0x11fc04a84b30411) (w 0x72c2958173068a 0x22e4180800102f6 0x154c035872d0f12 0x117415884990cd6))) (q (q (w 0x9ec0088671001a 0x161c1ac4001801a 0x19bc12c84670106 0x5f40ed83390956) (w 0x40be81d3035e 0x3413d800d002a 0x36282872c8003 0x541cf83fb0029)) (q (w 0xbec00a40018002 0x4405086808023 0x584000c0010cfa 0x5605480008023) (w 0x200cc0630ccd 0x56c154402b8782 0x13a02ac5af0002 0x84c13d831f00ea)))) (q (q (q (w 0x62c462811b059a 0x71c0d381a1006e 0x12ac25088b90436 0x13e38c83d50e0e) (w 0xc7c1a485030a35 0x12ac166821104f6 0x1b0c20d8195104e 0x12ac38384a1009e)) (q (w 0x13e38c88b907aa 0x181402488230171 0x1abc2a5831b0f86 0x16bc00080f10682) (w 0x5a031c1bb009e 0x1b0c07886af030e 0x41ea870700c6 0x244200bc04f0b5e))) (q (q (w 0x209c11f804f8efe 0x12ac1c5820d0e0e 0xf04273870680c7 0x4357859f078a) (w 0x1ae2d781870386 0x209c11f80fb009d 0x1ac38c838b0e0e 0x1b9400b880f0d86)) (q (w 0xb60168706809f 0x13e00b804f073a 0xfbc10e812b01a9 0xcdc0028435076a) (w 0x13c01d84af0746 0xe740314005802e 0x16bc38c838b0e0e 0x56c0a98001043a))))))) (q (q (q (q (q (q (w 0x152002c017000a 0x1ac361404f802e 0x56c02786e5073e 0x1400b85af0002) (w 0xf044138852800b 0x1438c802d073a 0x8fc4f3402d802e 0xe740c988270996)) (q (w 0x405680a50e0e 0x1c642558017005a 0x2002c019000a 0x12e4001401782b6) (w 0x662c580048007 0x9a43ee812f03d1 0xa2c18c402d8246 0x934135804f916e))) (q (q (w 0x1234231402d805a 0x18e19f835a80ab 0x322035c1a903a1 0x20e06e80d30706) (w 0x1c0a042c5910d71 0x30a048c6bf0202 0xaba04ac1650732 0x2c61c6845101ee)) (q (w 0x2e6054802b07ed 0x1f2a061c44d1321 0xf7c00040c987c2 0x376088800081a7) (w 0x145a079c82d01a9 0xc3a07bc34d073a 0xbec00241018436 0x442081008223)))) (q (q (q (w 0x12080c11104da 0x1e8c0684111881a 0x28c46d82c3063a 0x8ac125818510c6) (w 0xf8c009808c822b 0x156c03782f508e2 0x236c0f186a70336 0x334135826906be)) (q (w 0x28c4318115016e 0x15f2009c0cb01f2 0x107c21781af060a 0x25ac1b2831701ea) (w 0xf0418d80e70ab6 0x117c3a18260811b 0x11242b3856509a2 0x1254127801281cf))) (q (q (w 0x15a413082fd08c6 0x15342a8800507fe 0x2ac073854b0a4a 0x11240c380a301f2) (w 0x322009c385002a 0x1f0411a82e70a76 0xa4c19b84a91332 0xc4a00ac17906aa)) (q (w 0xf416440c982de 0x1bc0fd8339053a 0x9ac0f1811d0192 0x39e13480cb002a) (w 0x34403988630191 0x9ac13481e301ce 0x2a4125803e81a3 0x99a073c131027e))))) (q (q (q (q (w 0x34409880e7023e 0xb5c16f84d681cf 0x1b7424c82fe822b 0xc042b3852706f6) (w 0x13e41ec8566823b 0x182408a8403023a 0xb0208ec61d0c22 0xbdc1bd86dd0932)) (q (w 0x154427c840305fa 0x4742b285690a4e 0x2ac308831d04a2 0x1ce208ec1310026) (w 0x39c166811d064a 0x2e406880cf019a 0x33605480a3002a 0x159c39c83b110dd))) (q (q (w 0x43426b85510c3a 0x3461f18004819f 0x4e43ee8131007d 0xfe2a6856704d2) (w 0x9ac08a813707b1 0x3244eb86070c36 0xfc129829100b6 0x15342b285670602)) (q (w 0x16e0098702807f 0x39e10880d9034d 0x1a9446d82cb08ed 0x23c12080050386) (w 0x47625f8630822b 0x140738033022a 0x16c32e87030482 0x25ac191800081cf)))) (q (q (q (w 0x90400281c30d4a 0x155c2c14115892a 0x12c0b686c50106 0x253412281d70092) (w 0x125c37f854502d2 0x1b6c030806903ea 0x12140c5807500e2 0xcc0e3819f001e)) (q (w 0x17d2025c2110c62 0x47e2a2806d082a 0x1044040824503ad 0x156c08f85830106) (w 0x84404a82ed0d4a 0x412080050a8a 0x20e18d85908103 0x140408037023d))) (q (q (w 0x1b2040c1b30482 0x68401b850912e2 0x13a423f818b033e 0x156c10885450102) (w 0x17d201bc241000a 0x604297808182fe 0x125c2ce818b09d2 0x256110855b088a)) (q (w 0xdc0a484fb0101 0x88404a86ff0a8a 0x20c2c8855b0366 0x1114025800f0db6) (w 0x12541208005022a 0x16c32e80e704c6 0x61c381400f8e06 0x156c042400f801e)))))) (q (q (q (q (q (w 0xde120800504c6 0x12e091815104d5 0x12c0fd82b70451 0x1427e82cd0316) (w 0xaba025c00f0482 0x3c02582ab049e 0x12e01b8241000a 0x88c020809d01a9)) (q (w 0x5941d186a50076 0x7040dd81130cba 0x6641c68631048e 0x2ec12080050232) (w 0x12c00780310536 0xc414d811c8083 0x46402086c50e82 0x12c01883f1006e))) (q (q (w 0xb341208005001e 0x343524037801e 0x4ea006c00f006e 0xd3c4cd4037814a) (w 0x13fc37f802f1326 0x16442ad81830b6e 0x341f181c10cba 0xda017c241000a)) (q (w 0xb401bc1830496 0x68a016c133005e 0xa7c004801b00e2 0xce405e8205041a) (w 0x12ac1f1827b0422 0x3c1208005005a 0x95c2d04009801a 0x15a403d84cb084e)))) (q (q (q (w 0x90400283d1056e 0x13a4004813d001e 0x72c226818d08fe 0x142ad800f08ba) (w 0x1cf43ef800d0482 0x6e0048001014a 0x75a016c8f7064d 0xec337877700ea)) (q (w 0x1b6c13d833900de 0xb400d84990626 0x7dc1258059014a 0x3c3ef873d111a) (w 0x3600680090002 0x18c2004c1bb0011 0x84418d896b0642 0x904002800904f6))) (q (q (w 0x262c8800d001e 0x3611481e10269 0xb9a007c3d50011 0x294199401b85d2) (w 0xbe1118062805b 0x12418b820101e9 0x1aac18d802f0c2a 0x1040ef80048083)) (q (w 0x405580090782 0xc8430a40418152 0xc6c3dd802f0996 0x96c13586ab03ee) (w 0x2ac00480410286 0x4c00280a90002 0x208c49d8614805f 0xf7c18d896b1256))))) (q (q (q (q (w 0xaf44b040418ab2 0x1240e881db098a 0xc6c4b580410c2a 0x9ac0fb85470d56) (w 0x405580090286 0x10601780130152 0x2ac00480cb0119 0x3842e2860c8097)) (q (w 0x5d411983b307b2 0x1e2439681cb0602 0x12c355855310b2 0xbc00980410146) (w 0xbe05480010156 0xbc4eb812d04d5 0x7ec055803e8083 0xfe017804103f2))) (q (q (w 0xbc01f83470009 0x4e009802f1306 0x4a017c4090009 0xfe0558009019a) (w 0x1d140f1824d0191 0x14a020c03f10be 0x13dc2b785650a9e 0x72c215817308fe)) (q (w 0x1174020807b132e 0x4c166885f0e8a 0x28c0a188b90236 0x1ce41624041807e) (w 0x104292844d0896 0x22e408d8013059a 0x106a020c03f0146 0x1c1d483c30822)))) (q (q (q (w 0xf7c3bf892b01d6 0x14d429d853d04f2 0x5c4149829d1226 0x72c236882508ce) (w 0x98c13d80410926 0x24009845d0196 0x46c05480010156 0x1e01f80a31172)) (q (w 0x8e2009c5a10009 0x2435c403f836e 0x7e021801e8083 0x752021c2110691) (w 0xe4c3aa404b8746 0x1662ad800480a7 0x1202dc5450009 0x156400240638aae))) (q (q (w 0x20608c800480e3 0x12041c5870009 0x13d4002405180a2 0x23627d8004810b) (w 0x1204ac1bd0009 0x1044002409d882a 0x3261bb80048177 0x12066c40f0009)) (q (w 0x15ec00240d58afe 0x39e2be800481c3 0x1207ac5790009 0x15ac01340058b06) (w 0x44e2b5841a804f 0x2074c0e90001 0x3fc00040eb81d6 0x396072800081ff)))))))) (q (q (q (q (q (q (w 0x2081c1030001 0xf9c00040ed81da 0x1360268000822b 0x208cc1590001) (w 0x574000411d82ae 0x1260248000823f 0x2022c0450001 0x52c0004123829a)) (q (w 0x4b61ee80008253 0x2097c3e50001 0x53c000413182be 0x42e0858000826b) (w 0x2087c10f0001 0x3e40b540018212 0x8743f9849e81f3 0x12bc21b8125005e))) (q (q (w 0x142084c33704ba 0x38209bc4e9050e 0xb1c1b04139811a 0x4fe10e88388277) (w 0x42a0a1c0590479 0x13a406a414981da 0x536015836c8297 0x6a20a7c0d30efd)) (q (w 0x546291843d026a 0x16c08880530711 0x130a029c34b0722 0x4ac09341418282) (w 0x4ae11a805c824f 0x20429a807100c6 0x1c4031896082a7 0x64040812a82ab)))) (q (q (q (w 0x5da00cc0d102a6 0x3d2095c11100b6 0x2207ac11100b6 0x100406e40098156) (w 0xa6c13e4157829a 0x6bc11d415986a6 0x14404180e082b7 0x17407a82ae82bb)) (q (w 0x58600386ba82bf 0x8dc00580d3021d 0x76c0e8830b058e 0x2e024853f0422) (w 0x43e13589970625 0x204028815302b9 0x58e022806c82bb 0x99a0b2c05901c1))) (q (q (w 0x3ba0b3c2290622 0x1c15b81890fbe 0x92c0e485cd0b62 0x249400240ef911a) (w 0x1b820b4c0510102 0xa041d084ef120a 0x10ac1e2836b06ce 0x39411e416b8a62)) (q (w 0xc24005861482db 0x1b405f88fd02da 0x24940b58005011a 0x9ac03d807302d2) (w 0x198c077806f028a 0x1641ea800f000e 0x1be12081c30d56 0x99c134807702cd))))) (q (q (q (q (w 0x75a037c88d00de 0x258430a81b70092 0x56a039c0ed01d2 0x1640b6407780b2) (w 0x3be08f806c817f 0xdfc44b83f30295 0x52e183815c828b 0x1b20adc0b70459)) (q (w 0x1afa0aec23d01ca 0x12430a4169873e 0x45402680dc82d7 0x38402d802082db) (w 0x8e2010c05901aa 0x5be0768001039e 0xde13580370265 0x13e099824d009d))) (q (q (w 0x55a0b8c2710d7d 0xbca0abc02b073a 0x1aa0b9c6bf0022 0x185411c804901ca) (w 0x4bc4b082e1036e 0x3a40b54177825a 0x5dc074c10b01ba 0x5ae00b80590612)) (q (w 0x5ac0bbc1c30d55 0x1c33182630122 0xc24074417982e6 0xe74415817702ff) (w 0x198c00b81790056 0x5a40b9c173000e 0xe74415817e82d3 0x98c048816a82ef)))) (q (q (q (w 0x2460b480070cc6 0x5c048802b02ed 0x2460b480070cc6 0x1aac2cd887102e5) (w 0x2512048c1690122 0x20c35f81710232 0x24438189190d7e 0x2584072803e82d3)) (q (w 0x3a4069811505ba 0xfe0b486bf04e6 0x6bc11c80ff03a1 0x47c09182dd00da) (w 0x164184803f02d7 0x40435f403f8d7e 0x79c0ba800282e3 0x37c39682310466))) (q (q (w 0x159c1e280a30216 0x1aac2a981710cc6 0x31c3b74003807e 0x185407080bb0a66) (w 0x6b40aa896101aa 0x13402481b103e6 0x132c0ed81d301fe 0xfc35581690e5a)) (q (w 0x48c03682dd0232 0x20c35f8003023e 0x3fc10040038d7e 0x8e201fc1af0472) (w 0x6dc163830900e6 0x1360be89610aba 0x5b402680d30291 0x1b2026c1690d7e)))))) (q (q (q (q (q (w 0x5ac026403f807e 0x6ac355404d8d7e 0x1aa001c003009a 0x6dc11c80e50206) (w 0x3a4069816d12c2 0x24400780590612 0x4a401f404d8006 0x1c331804d023a)) (q (w 0x70c001403f8006 0xc120803f0d56 0xfe381805f0007 0x464026c083101d) (w 0x401980f280d7 0x10ec20082a10222 0x534438825d01f6 0xfc00b839d0056))) (q (q (w 0xc03586bf0376 0x1afc00880788003 0xacc008c663000e 0x600180010cc6) (w 0xce08082410d7d 0x4600880018002 0xc00082b30cc5 0x33402540018022)) (q (w 0x4605680008007 0x13a4028818f0e15 0x39c07083f30222 0x29406181ca807f) (w 0x20438584ef054a 0x4370803f00b6 0xfe0e186ab00b2 0xec2da810905a5)))) (q (q (q (w 0x1c0c1ce803f017a 0x4600386630022 0x4008804f006d 0x1db413a401190e2) (w 0x32400080a90cc6 0x4435f821b0d7e 0x2a433140118066 0x692008c0010022)) (q (w 0x25c0a5403391ee 0x33c2b440378106 0x10ac2a7832b0236 0xf4445c80a50ace) (w 0x16409c403b827a 0x1afc0378010807f 0x1cf40fd82b68097 0x44000804b0fbe))) (q (q (w 0x40433140118d7e 0x600880010152 0x2fc03b816301b9 0x12e05f806c8023) (w 0x118a027c0590611 0x1ae142849b0866 0x5c068825d02ad 0xaf42eb40178056)) (q (w 0xbc046813b06c2 0x4d4098843700da 0x34412e833706aa 0x4c406e406f8056) (w 0xe034800280e7 0x1a6031808501e9 0x49c21d808b01f1 0x1a41c0807107b6))))) (q (q (q (q (w 0x14c1a583910a1e 0xaf418a40538222 0x22e1eb82e280f3 0x61445b84490059) (w 0xf4c1ae402d8116 0x10c4142834300d6 0x1fc14280a70686 0x34400080411076)) (q (w 0x5c035c041015a 0x7c100804a80ff 0x23c3158049091e 0xa0414185510666) (w 0x227c2b18639030a 0x1cb434d80590612 0x3544f584c6803f 0x4dc0ad80b70316))) (q (q (w 0x1acc1fb86bb055e 0x1fc32980d100de 0xb4035802b0002 0x62c462404b8002) (w 0x1be0c3800080d7 0xc09f404b8096 0x1b2001c33700a2 0xcca03bc0bf00ee)) (q (w 0xf4c0538449030a 0x4020822f0792 0xe068800280ff 0x223c200807300ed) (w 0x5a039c02b06da 0x5e03f8001005a 0x16dc06a83f3040d 0x1cc0a38137030a)))) (q (q (q (w 0x34403f83570cae 0x12c00081c30ca2 0x4241b64017802e 0xac00b8355017a) (w 0x401680d100fe 0xae0e18650802f 0x12c003806f002d 0x47403b40178112)) (q (w 0x1ce076823c8097 0x11d2008c04b0021 0x1a6a005c0110016 0x14f403b404b81e2) (w 0x2140eb84c9008a 0x34c2eb82f1058e 0x1de402c800b022a 0xf54020804b0017))) (w 0x16c02d0ca6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1867876),(1,905307646197547104),(2,1126035162746568830),(3,532505),(4,14227611673),(5,527420492074684902891300683804),(6,14462684238690432458785),(7,14227873857),(8,66497819962813026748694556),(9,1126035162745782367),(10,125908377215072),(11,15301853280),(12,589330189420595642534363709536),(13,1044961022799683789),(14,116561655931021),(15,2453371924319012935014325148930432360834760732),(16,9445804925265344708705),(17,15638241382),(18,13423403111),(19,1076488965479981159),(21,102264782463000),(22,58033088375925668166598680),(23,122610244370528),(24,15369789542),(25,477431043625164818),(27,8781555508725532311654),(29,450413293950476317),(30,900803498022609028),(31,1153056757087854718),(32,14228652116),(33,140752857989164),(34,79724055724060),(35,1126029661765263404),(36,77524495597596),(37,864793389815308352),(38,12953321598),(39,102815276974124),(40,16040050790),(41,633890287736096737166556397597),(42,2190762711918506900090076768337992),(43,74357129229057803381424224),(44,16845856894),(45,16577650814),(46,9076870068534930620518),(47,696365),(49,16846250110),(50,9076870068534930358374),(51,125908377174075),(52,1153050711652548704),(53,1368083),(54,11678236816),(55,1867821),(56,16846119038),(57,1126020315916681244),(58,11476983911),(59,6899884003474337529884),(60,8117504253867792105516),(62,9224389968582357172326),(64,16576921702),(65,17248559230),(66,16040943742),(68,1581152),(70,16040452222),(74,131403384602726),(76,14647120164676905934871),(77,69825498456109),(78,122609976205438),(79,463922444504735769),(80,1040485),(88,1071984268086108262),(89,2550341651),(90,3959676953),(92,118211794960409),(93,122610245099646),(96,9076770979995400216723),(98,8117526769117149986913),(102,122606217838688),(104,17248010336),(105,121510733455388),(107,1053962173263577112),(108,1908838),(109,963853891664617496),(113,2150192938532899581043749792825372),(115,1153058960070918270),(117,120406926319644),(118,120409073868828),(119,869290396399943708),(123,120410818682976),(126,7859177750649887268928),(130,127558718357548),(131,125908377215129),(134,4021867644610805334060),(135,29319919406299882381901854),(136,122609975935072),(137,141300130111585),(138,121510330736668),(139,105563317854232),(140,106113677860892),(141,53332354113554),(143,106113677795356),(145,106113677910044),(149,968391031161602144),(150,121510732496924),(151,121509792972828),(153,532542),(160,9224480037823038382182),(161,102816283836542),(162,77375901503273833922609174),(167,120411020501020),(168,5192881236359259210943741563338780),(169,9261337509270549151846),(172,8449626717486421975202),(173,5838782489),(174,9224214307853307084828),(175,42540367076656659825509152104693678176),(176,117660629778457),(178,1153056760510505086),(179,292768063592579088),(183,71636972365950344273166364),(189,463925193485156370),(190,12953460780),(203,11745419366),(206,53332622442525),(210,217710416576588),(212,11879563308),(215,102816082649132),(218,9224444023324233981996),(221,6510092333),(223,1031441426146336871),(225,532539),(226,3959791642),(229,54978534457362),(233,129754184630316),(236,118210990497894),(237,129754184384556),(242,8560320693277451386924),(246,7896071211305891586112),(247,8560230614686961631329),(248,125908377215078),(254,120960709206169),(257,216061149134924),(260,220459195646028),(261,222658218901580),(263,129208187396140),(264,1450028),(266,9445804950007376642145),(267,8523710556),(271,12953460894),(284,12550750362),(298,9445804950009323208909),(316,108312768168068),(317,15906676780),(330,106113610194988),(333,125909249630341),(343,14362935495),(344,15839567974),(345,6509928473),(347,436884902211100688),(348,67627280343058),(350,15906480172),(351,3911146642273403936816),(355,15906725932),(356,15369044012),(357,26575937633),(358,15368765484),(359,125908847075529),(364,131403116462125),(365,454917994230415378),(370,125909316288644),(373,53330676260889),(375,120407396073604),(376,65893984305373307787018284),(380,17181450284),(390,129205166456876),(393,220701673461628944),(399,1044961021927202860),(406,117112149655684),(407,125908377215020),(408,490949539156009030),(411,14027399264),(412,15369535532),(414,941364485729419361),(416,8188108897),(442,36876074884939264656195628),(448,128657491853464),(451,1108016365586137190),(454,1108016365787439206),(461,102264782684245),(462,119311307055200),(466,1108014716520284262),(468,977398780306587745),(475,941360630995689542),(478,69825498292249),(500,995415378645057633),(501,7379490354287904686212),(514,12913288357382577635358),(548,876645),(555,7248551965),(574,1153051260469248096),(580,120409074065540),(581,986391133604241540),(584,106114550341785),(608,1031445275377049801),(615,1044961022799724757),(633,1130520068394278996),(646,14610226646838981910546),(648,116561118691392),(650,13490323609),(673,1648386740300103743),(676,32039854976030250885169168),(716,67077457846357),(718,495452590436966473),(731,378321062276038674),(733,3252501),(745,3252519),(747,1053962173263904832),(788,963859390498111574),(789,864780198695960640),(790,729666712316706840),(866,1053962173800874068),(871,16577421466),(926,53330676531229),(936,128106527227976),(956,11878793260),(958,124809067012292),(961,127552476454976),(962,1044961022799683785),(964,753723),(989,1040492),(995,1044961022799683717),(1001,884835),(1008,968371786755547283),(1019,8188076061),(1020,6510043165),(1033,1040476),(1036,67626139820100),(1043,1925349),(1047,1581216),(1049,9076798002144061104275),(1050,1810559),(1056,8523620381),(1058,7248552027),(1094,6510092319),(1096,1053962173263970376),(1102,51682885673030),(1115,745501),(1116,794715),(1122,311315),(1124,876589),(1133,26643046418),(1142,14228324381),(1156,436899746289295377),(1161,1053968221517553861),(1164,8523620437),(1182,1941563),(1189,127555161383015),(1209,1031443076219551877),(1222,3837386685926861209608),(1225,5839044627),(1237,7084391995851949506624),(1238,378327109589991442),(1240,436899744678412305),(1246,896319142197739652),(1255,9224480051020600803506),(1270,6577340475)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475552 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x74a03fc0ab0081 0x34c2eb82f1058e 0x108a00fc01f022a 0x14428e83290026) (w 0x22e02c808101b2 0x114024807507d5 0x22c024c1db03a6 0x2a400f84cb0196)) (q (w 0x21c03c401f856a 0xa0403685d7008a 0x14231809d0176 0x56c05986bb05b6) (w 0x69c0d0818b032e 0xc3402880d90102 0x27c35d400580b2 0x3b41e183f30176))) (q (q (w 0xaf41638381069a 0x2a402c80050092 0xd02002c0cb056a 0xf1400240498ac2) (w 0x7c02483c7079e 0xd44d58076800b 0x1e0a00fc04f0072 0x14359801f095e)) (q (w 0x69a002c0a90ef2 0x124c24d86b3003e 0xb4054804b000a 0x4016807f0ef2) (w 0x9940064005802e 0x6442ce8404801b 0x23140f18543021e 0x1f4c0578133001a)))) (q (q (q (w 0x80c0c282bf111a 0x184c0d285d30b76 0x211410586250412 0xd5c2b48449079e) (w 0x15240b3401f88ae 0x134426688b9111a 0x7e00f80491212 0x152016c1210625)) (q (w 0xf3c1e385250a9e 0xd61ab85690aca 0xafc15b800d1361 0x133445c82030266) (w 0xd4024803509a2 0x682006c00f003e 0x84416588db00d6 0x5c000800d0926))) (q (q (w 0x1bc0028007000a 0x362698456800b 0x9cc073812501dd 0x7e0418059007e) (w 0x840ae81b905b1 0x14cc367811f0476 0x20c02c801f04e6 0x48c138401f8436)) (q (w 0x20c006826f043e 0x360008005002e 0x5e028821b006d 0xbe2010c12301dd) (w 0x3400280358106 0x1b40d78238800b 0x140508000801b 0x1604c850c8003))))) (q (q (q (q (w 0x201bc45d0001 0xe9400c4039859a 0xc4011801b00a2 0x2011c0010102) (w 0xa4c000403f895a 0x12e14780008093 0x202ac4ab0001 0x114c000406b84f6)) (q (w 0x1be22a800080db 0x203bc46d0001 0xa74000407988ce 0x22e14c8000810f) (w 0x1d42048c4690001 0xb240004097806e 0x2763e380008133 0x43204fc1050001))) (q (q (w 0x1e1400040a1806e 0x2be2608000814f 0x2059c9130001 0xcbc00040bd92e6) (w 0x30e19c8000817f 0x2063c20f0001 0xdc1ba40438086 0x32e15880008193)) (q (w 0x2067c1f10001 0xe1c00040318062 0x3760df800081ab 0x206fc29b0001) (w 0xdc0e540e1859e 0x39e267800081cb 0x2074c2550001 0xc7c000406780ce)))) (q (q (q (w 0x3c60f2800081df 0x2079c1070001 0x5400040f5904e 0x6e00d8000802b) (w 0x201bc0370075 0xb94000403b82b2 0x1eec26580ca8003 0x18b402880b08197)) (q (w 0x46c06c809d011e 0x33c01c82b31172 0xf0a01cc0cb0062 0xbbc1d480eb0176) (w 0xcb403880d3029e 0x6403482ae80e3 0x6c02880d10046 0xe406c80150062))) (q (q (w 0x21c06240198196 0xabc4de807c8047 0x64079809d071a 0x14406c803100ba) (w 0x39a01cc0590102 0x50411288330176 0xabc1ca834b00fa 0x6c02e806502a6)) (q (w 0x64018805101b2 0x6401c80f30102 0x65c06a40198196 0x27c00e81da8037) (w 0xe615980da803b 0x19602f82b30cb9 0x5bc08f81230019 0x24f4352400d81da)))))) (q (q (q (q (q (w 0x20c10d81650a36 0x364040801900a2 0x8414a40698196 0x25400d4021815a) (w 0x1a402f80210102 0x12c03b401b8196 0xf3440c85988043 0x24403c82810996)) (q (w 0x10401880d900d3 0x227200dc01b0032 0x14402e82a30026 0x5a009c0810062) (w 0xec02b40178196 0x204018811103b2 0x1fc009865e8077 0x13c01d805901b2))) (q (q (w 0x10402f80190082 0x194a009c0030032 0x6402080ab0056 0x32c00b80130006) (w 0x3440af40038036 0x4e040803100a2 0x14406880e902a5 0xc06580130062)) (q (w 0x72001c01b01b2 0x34c070401380d6 0x14bc29a853d139e 0xfc05380ef018e) (w 0xe441a80ae802f 0xacc00f86508033 0x5c024801900ce 0x14f403689ce802f)))) (q (q (q (w 0x3436240198a6a 0x31c04880790096 0xaf4010400d807e 0x1cc00c401b807e) (w 0x3429780198a7a 0x50a006c01b09e6 0x1e424484cb042e 0x8f200ec03f01be)) (q (w 0xfa41dd801d0a7a 0x6c279800d078a 0x8ca006c65d0566 0x5d44f6822d000a) (w 0xf3c072817b031a 0x1e2405a88b90146 0xacc00686a50aa6 0x1600b80030cba))) (q (q (w 0x1a429785350031 0x36002801b007e 0x34002835700c9 0x141e6839a801b) (w 0x4644174005801a 0x160448005001b 0xf442b484cb00ed 0x23b401f80050092)) (q (w 0x86c28a4005800a 0xfc0784005800a 0x22200bc3a10092 0xf40d14005800a) (w 0x21c0e9804500ea 0x1403580c303b6 0xacc00cc0030436 0x8c000401b80aa))))) (q (q (q (q (w 0x16dc1e28079011e 0x1eec0c188130996 0x15400c801b000a 0x252c0e940199082) (w 0x6200dc00300d6 0x4a00cc841001a 0x140be801380aa 0x740068064803b)) (q (w 0x1e2006c0191082 0x2464006401980de 0x71200ec035001b 0xacc08d86510126) (w 0x74006801f1172 0x22e4052811a803f 0x7600e801f0043 0x13410a808d0921))) (q (q (w 0x20c00280550436 0x16044801d001a 0x126415280b70289 0xc0c0f7400d8006) (w 0x2fc02180c30422 0x1c359401d80aa 0xef400e401f800a 0x7600281170226)) (q (w 0x8e00281170172 0x26414080291319 0x38a014c0030186 0xa440988c90152) (w 0xd5c0118161054a 0x7400a801f0932 0x760018005022e 0x6e02a82110035)))) (q (q (q (w 0x1400e804100be 0xcf40308026803b 0x2fc04580f50a36 0x1ac02180c30422) (w 0xf0a00fc00300aa 0x34c03880eb005e 0x2cc29a853b0002 0x31c00c8079010e)) (q (w 0x7402a80c3017e 0x194c03f802380d6 0x3340d44027800a 0xfc19b847d02a2) (w 0x194a015c0d100d6 0x9e00280270152 0x9c00282b30ca5 0x4ac00686ba804f))) (q (q (w 0x34400a80250d66 0x14329801d004e 0x14288400d8006 0x1264014400d801a) (w 0xedc02140278006 0x2fc32b40298186 0x8c00682eb006e 0xc6003800c805f)) (q (w 0x126432f82a50051 0x54068865700a6 0xc4011802f003a 0x6ec011c0050006) (w 0x264c4d64029801a 0x195c095865f054a 0x740038015004a 0xa40118357001a))))))) (q (q (q (q (w 0xae42b440078006 0xca00ac0a50ace 0x22dc464801507ae 0x1e0118007014a) (w 0x4b4097808501ad 0xcdc015803f0a32 0x5600e80d100d6 0x17c00a82110025)) (q (w 0x1c00780090082 0x1040568005001a 0x3f4003c005000e 0x26c00f4009800a) (w 0x2600281130012 0x7f42a981ed0191 0x1acc00580d30d36 0x3bc2eb83ad01ba))) (q (q (w 0x140018055018e 0x7b4198400b800e 0x153c24580a10fc2 0x1fe43fb85690d36) (w 0x14f41d6800b07a2 0x21c03c85d70c56 0x30c07780c70032 0x1acc24c805500d6)) (q (w 0x1c002800301ba 0x53c00080e68017 0xd2c1ca80bd0182 0x1c06e802500b6) (w 0x264c08d40018006 0x1acc00086bb054a 0xc002800701ba 0x15400588b90042)))) (q (q (q (w 0x18c0da40018012 0xda413c80b3010a 0xe5405e80c1029e 0x94035805b0696) (w 0xe0018007002e 0x1a9c3148535008d 0x70c00c808700f2 0x2e03580550186)) (q (w 0x14f434f80d30021 0x3d403c81c31122 0x5c04b80c30116 0x2c013800700d6) (w 0xe00080090006 0x1ec0f1802d0339 0x4f439e826b0856 0x6ec000800307a2))) (q (w 0x2cc3be40018002 0x3dc1ce80f501ce 0x602a80070002 0x17c00080050081) (w 0x36 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h26 h27 h28 h30 h33 h44 h56 h58 h59 h60 h62 h64 h74 h84 h92 h94 h95 h120 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2475552 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u84 Z1209 84),Z2404,Z3689⟩,⟨(R u71 Z362 71),Z1712,(R (R Z2618 u59 59) u179 179),Z3979⟩,⟨Z682,(R u37 Z1913 37),Z2858,Z4133⟩,⟨(R Z859 u82 82),Z2201,(R Z3262 u95 95),(R Z859 u82 82)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1279 121),Z2450,Z3821⟩,⟨(R Z436 u74 74),Z1761,(R u84 Z2677 84),Z4054⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z1988 71) 101),(R u120 Z2910 120),(R u7 Z725 7)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u92 92),Z2264,Z3327,(R (R u84 (R Z1018 u82 82) 84) u92 92)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),(R Z1498 u94 94),Z2487,Z3922⟩,⟨Z523,(R (R Z1844 u44 44) u164 164),(R u37 Z2719 37),Z4074⟩,⟨Z776,(R u57 Z2067 57),(R (R u121 Z2945 121) u122 122),Z776⟩,⟨Z1076,(R u101 Z2320 101),Z3445,Z1076⟩⟩,⟨⟨(R u71 Z321 71),Z1577,(R u18 Z2560 18),Z3953⟩,⟨(R Z621 u5 5),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2792 120),Z4108⟩,⟨Z800,Z2148,(R u62 Z3166 62),Z800⟩,⟨(R u7 Z1135 7),Z2366,Z3551,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u120 (R u84 Z1215 84) 120),Z2411,Z3745⟩,⟨(R u71 Z368 71),(R (R Z1736 u2 2) u33 33),Z2642,Z4005⟩,⟨(R Z700 u74 74),(R u101 Z1936 101),(R u120 Z2890 120),Z4140⟩,⟨(R (R u18 (R Z887 u2 2) 18) u20 20),Z2219,Z3300,(R (R u18 (R Z887 u2 2) 18) u20 20)⟩⟩,⟨⟨Z141,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u26 (R u10 Z452 10) 26),(R (R Z1788 u3 3) u33 33),(R u120 Z2685 120),Z4058⟩,⟨(R u71 Z746 71),Z2011,(R u57 Z2926 57),(R u71 Z746 71)⟩,⟨Z1023,(R Z2274 u124 124),Z3372,Z1023⟩⟩,⟨⟨Z290,Z1557,(R u57 Z2497 57),Z3930⟩,⟨(R Z545 u91 91),Z1858,Z2748,Z4084⟩,⟨Z780,(R Z2086 u33 33),(R (R Z3050 u91 91) u124 124),Z780⟩,⟨(R u18 Z1089 18),(R u62 Z2335 62),Z3472,(R u18 Z1089 18)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2591 u82 82) u122 122),Z3961⟩,⟨Z631,(R u101 Z1892 101),Z2806,Z4115⟩,⟨Z804,(R (R Z2167 u74 74) u122 122),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z804⟩,⟨(R u7 Z1145 7),(R Z2376 u126 126),Z3632,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 (R u84 Z1221 84) 120),Z2420,Z3753⟩,⟨(R u10 (R u1 Z389 1) 10),Z1751,Z2646,Z4009⟩,⟨(R (R Z704 u74 74) u94 94),(R u101 Z1940 101),(R u120 Z2896 120),Z4147⟩,⟨(R (R Z940 u3 3) u20 20),Z2250,Z3318,(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨(R u84 Z179 84),(R (R (R Z1470 u25 25) u30 30) u157 157),Z2471,Z3898⟩,⟨Z493,Z1814,Z2700,Z4066⟩,⟨Z764,(R Z2034 u56 56),(R u121 Z2937 121),Z764⟩,⟨Z1053,(R u37 Z2281 37),Z3385,Z1053⟩⟩,⟨⟨(R Z296 u69 69),Z1562,(R u121 Z2516 121),Z3944⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1869,(R u62 Z2770 62),Z4092⟩,⟨Z790,(R u121 Z2102 121),(R u62 (R u57 Z3111 57) 62),Z790⟩,⟨(R (R Z1123 u82 82) u94 94),(R u62 Z2345 62),Z3500,(R (R Z1123 u82 82) u94 94)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1655 u92 92) u94 94) u95 95),Z2600,Z3968⟩,⟨Z641,(R u101 Z1901 101),(R Z2830 u56 56),Z4119⟩,⟨Z811,Z2181,(R (R (R Z3232 u59 59) u64 64) u191 191),Z811⟩,⟨(R u71 Z1167 71),(R Z2381 u126 126),Z3645,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u84 Z1225 84),Z2432,Z3773⟩,⟨(R u1 Z402 1),Z1755,(R u60 Z2655 60),Z4016⟩,⟨(R u7 Z714 7),(R u37 (R u7 Z1962 7) 37),(R u120 Z2906 120),Z4157⟩,⟨(R Z969 u91 91),Z2256,Z3322,(R Z969 u91 91)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1494 u94 94) u95 95),Z2483,Z3914⟩,⟨(R u27 Z509 27),(R (R Z1839 u44 44) u164 164),(R u37 Z2710 37),Z4070⟩,⟨Z771,(R u120 Z2056 120),(R u121 Z2941 121),Z771⟩,⟨Z1060,(R u101 Z2310 101),Z3413,Z1060⟩⟩,⟨⟨(R u7 Z316 7),Z1568,(R u121 Z2529 121),Z3949⟩,⟨(R (R Z596 u74 74) u92 92),(R u37 Z1876 37),(R u120 Z2780 120),Z4104⟩,⟨Z796,(R u10 Z2124 10),(R u121 Z3143 121),Z796⟩,⟨(R (R Z1127 u82 82) u94 94),Z2351,Z3545,(R (R Z1127 u82 82) u94 94)⟩⟩,⟨⟨(R u7 Z343 7),(R u101 (R u65 Z1692 65) 101),Z2607,Z3972⟩,⟨Z652,(R u37 Z1908 37),(R u120 Z2839 120),Z4123⟩,⟨(R u1 Z823 1),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3258,(R u1 Z823 1)⟩,⟨Z1184,Z2389,Z3665,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z1210,Z2406,Z3701⟩,⟨(R u71 Z364 71),Z1724,(R (R Z2620 u59 59) u179 179),Z4001⟩,⟨Z687,(R u101 Z1932 101),(R u120 Z2886 120),Z4134⟩,⟨(R u26 (R u18 Z869 18) 26),Z2203,(R Z3263 u95 95),(R u26 (R u18 Z869 18) 26)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1280 121),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3823⟩,⟨(R u26 (R u10 Z443 10) 26),Z1765,(R u120 Z2679 120),Z4055⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z1997 71) 101),(R u120 Z2911 120),(R u71 Z736 71)⟩,⟨(R u84 (R Z1019 u82 82) 84),Z2267,Z3328,(R u84 (R Z1019 u82 82) 84)⟩⟩,⟨⟨Z285,(R Z1499 u95 95),Z2488,Z3924⟩,⟨Z526,Z1846,(R u101 Z2729 101),Z4078⟩,⟨Z777,(R u57 Z2070 57),(R u121 Z3036 121),Z777⟩,⟨Z1080,Z2325,Z3446,Z1080⟩⟩,⟨⟨(R u71 Z322 71),Z1606,(R (R Z2562 u58 58) u178 178),Z3954⟩,⟨(R Z625 u5 5),(R u101 Z1889 101),(R u120 Z2795 120),Z4109⟩,⟨Z801,Z2154,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z801⟩,⟨(R u7 Z1137 7),Z2368,Z3609,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z1217 120),Z2412,Z3746⟩,⟨(R u71 Z369 71),(R (R Z1737 u2 2) u33 33),Z2643,Z4006⟩,⟨(R (R Z701 u74 74) u94 94),(R u101 Z1937 101),(R u120 Z2891 120),Z4141⟩,⟨Z917,Z2220,(R u120 Z3310 120),Z917⟩⟩,⟨⟨Z159,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3866⟩,⟨(R u26 (R u10 Z456 10) 26),(R (R Z1791 u3 3) u33 33),(R u120 (R u84 Z2686 84) 120),Z4059⟩,⟨(R u71 Z749 71),Z2022,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),(R u71 Z749 71)⟩,⟨(R Z1046 u5 5),(R Z2275 u124 124),Z3375,(R Z1046 u5 5)⟩⟩,⟨⟨Z292,(R u27 Z1558 27),(R u57 Z2499 57),Z3938⟩,⟨Z546,Z1865,Z2753,Z4086⟩,⟨Z785,(R u121 Z2093 121),Z3105,Z785⟩,⟨Z1105,(R u62 Z2339 62),Z3488,Z1105⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2592 u82 82) u122 122),Z3964⟩,⟨Z632,(R u101 Z1895 101),Z2817,Z4116⟩,⟨Z805,(R (R Z2168 u74 74) u122 122),Z3211,Z805⟩,⟨(R u7 Z1146 7),(R Z2378 u126 126),Z3635,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1222,Z2424,Z3754⟩,⟨(R u10 (R u1 Z392 1) 10),Z1752,Z2647,Z4010⟩,⟨(R u7 Z707 7),(R u101 Z1941 101),(R u120 Z2899 120),Z4148⟩,⟨(R u84 Z944 84),Z2251,Z3319,(R u84 Z944 84)⟩⟩,⟨⟨(R u84 Z181 84),(R (R (R Z1472 u25 25) u30 30) u157 157),Z2476,Z3902⟩,⟨(R u27 Z496 27),Z1817,(R u37 Z2703 37),Z4067⟩,⟨Z765,(R u120 Z2049 120),(R u121 Z2938 121),Z765⟩,⟨Z1054,(R u37 Z2285 37),Z3386,Z1054⟩⟩,⟨⟨(R u7 Z304 7),Z1563,(R u121 Z2519 121),Z3945⟩,⟨(R (R Z593 u74 74) u92 92),Z1870,(R u62 Z2771 62),Z4094⟩,⟨Z791,(R u121 Z2106 121),(R u62 (R u57 Z3112 57) 62),Z791⟩,⟨(R (R Z1124 u82 82) u94 94),(R u62 Z2346 62),Z3501,(R (R Z1124 u82 82) u94 94)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1656 u94 94) u95 95),Z2601,Z3969⟩,⟨Z644,(R u101 (R Z1904 u69 69) 101),(R u120 Z2833 120),Z4120⟩,⟨(R u18 (R u1 Z814 1) 18),Z2183,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u18 (R u1 Z814 1) 18)⟩,⟨(R u71 Z1171 71),Z2382,Z3651,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u120 (R u84 Z1226 84) 120),Z2435,Z3810⟩,⟨(R u65 Z424 65),Z1756,(R u60 Z2661 60),Z4050⟩,⟨(R u7 Z716 7),(R u37 (R u7 Z1971 7) 37),(R u120 Z2907 120),Z4161⟩,⟨(R u84 Z1002 84),Z2258,Z3323,(R u84 Z1002 84)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z1495 u94 94) u95 95),Z2484,Z3916⟩,⟨(R u27 Z512 27),(R (R Z1840 u44 44) u164 164),(R u37 Z2712 37),Z4071⟩,⟨Z772,(R u120 Z2057 120),(R u121 Z2942 121),Z772⟩,⟨Z1067,(R u101 Z2311 101),Z3415,Z1067⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1569,(R u121 Z2532 121),Z3950⟩,⟨(R Z597 u92 92),(R u37 Z1879 37),(R u120 Z2783 120),Z4105⟩,⟨Z797,(R u10 Z2135 10),(R u121 Z3144 121),Z797⟩,⟨(R (R Z1128 u82 82) u94 94),Z2356,Z3547,(R (R Z1128 u82 82) u94 94)⟩⟩,⟨⟨(R u7 Z344 7),(R u101 (R u65 Z1698 65) 101),Z2613,Z3973⟩,⟨(R u10 Z665 10),(R u37 Z1909 37),(R u120 Z2841 120),Z4130⟩,⟨(R u65 Z849 65),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3259 u95 95),(R u65 Z849 65)⟩,⟨Z1196,Z2392,Z3666,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z1212 120),Z2408,Z3703⟩,⟨(R u71 Z366 71),Z1726,Z2630,Z4002⟩,⟨Z693,(R u101 Z1933 101),(R u120 Z2888 120),Z4135⟩,⟨(R u26 (R u18 Z873 18) 26),Z2217,(R u120 Z3298 120),(R u26 (R u18 Z873 18) 26)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1282 u90 90) u91 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3824⟩,⟨(R u26 (R u10 Z446 10) 26),Z1773,(R u120 (R u84 Z2680 84) 120),Z4056⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z1999 71) 101),(R u57 Z2923 57),(R u71 Z740 71)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z2272 u124 124),Z3351,(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩⟩,⟨⟨Z287,(R u27 Z1554 27),(R u57 Z2490 57),Z3926⟩,⟨(R Z540 u91 91),Z1848,(R u101 Z2736 101),Z4080⟩,⟨Z778,(R u57 Z2076 57),(R u121 Z3037 121),Z778⟩,⟨(R u18 Z1083 18),Z2329,Z3449,(R u18 Z1083 18)⟩⟩,⟨⟨(R u71 Z327 71),Z1614,(R Z2588 u122 122),Z3955⟩,⟨Z628,(R u101 Z1890 101),Z2798,Z4113⟩,⟨Z802,(R Z2164 u122 122),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z802⟩,⟨(R u7 Z1139 7),Z2370,Z3610,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u84 Z1219 84),Z2414,Z3749⟩,⟨Z386,Z1749,Z2644,Z4007⟩,⟨(R Z702 u94 94),(R u101 Z1938 101),(R u120 Z2892 120),Z4142⟩,⟨(R u27 Z932 27),Z2221,(R (R Z3313 u124 124) u126 126),(R u27 Z932 27)⟩⟩,⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2465,Z3868⟩,⟨(R u26 (R u10 Z459 10) 26),Z1799,(R u84 Z2689 84),Z4060⟩,⟨Z758,Z2026,(R u121 Z2935 121),Z758⟩,⟨Z1050,Z2276,Z3382,Z1050⟩⟩,⟨⟨Z293,(R u27 Z1559 27),(R u57 Z2503 57),Z3939⟩,⟨(R u10 Z547 10),Z1867,(R u62 Z2758 62),Z4088⟩,⟨Z787,(R u121 Z2096 121),(R u62 (R u57 Z3106 57) 62),Z787⟩,⟨Z1106,(R u62 Z2341 62),Z3489,Z1106⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R Z2593 u82 82) u122 122),Z3965⟩,⟨Z635,(R u101 Z1896 101),Z2824,Z4117⟩,⟨Z808,(R (R Z2169 u74 74) u122 122),Z3226,Z808⟩,⟨(R u7 Z1148 7),(R Z2379 u126 126),Z3641,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z1223 120),Z2427,Z3756⟩,⟨(R u10 (R u1 Z396 1) 10),Z1753,(R u60 Z2649 60),Z4011⟩,⟨(R u7 Z710 7),Z1957,(R u120 Z2902 120),Z4152⟩,⟨(R u84 Z947 84),Z2253,Z3320,(R u84 Z947 84)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z1473 u25 25) u157 157),Z2480,Z3908⟩,⟨(R u27 Z499 27),Z1818,(R u37 Z2706 37),Z4068⟩,⟨Z768,(R u120 Z2051 120),(R u121 Z2939 121),Z768⟩,⟨Z1056,(R u101 Z2304 101),Z3390,Z1056⟩⟩,⟨⟨(R u7 Z306 7),(R u27 Z1565 27),(R u121 Z2523 121),Z3947⟩,⟨(R Z594 u74 74),(R u37 Z1873 37),(R u62 Z2773 62),Z4102⟩,⟨Z794,(R u121 Z2109 121),(R u57 Z3118 57),Z794⟩,⟨(R Z1125 u82 82),(R u62 Z2348 62),Z3506,(R Z1125 u82 82)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1657 u92 92) u95 95),Z2604,Z3970⟩,⟨(R Z647 u69 69),Z1905,(R u120 Z2834 120),Z4121⟩,⟨(R u18 (R u1 Z817 1) 18),Z2185,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u18 (R u1 Z817 1) 18)⟩,⟨(R u71 Z1174 71),Z2383,Z3661,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u120 (R u84 Z1227 84) 120),Z2437,Z3813⟩,⟨(R u65 Z428 65),Z1758,(R u120 Z2674 120),Z4052⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1973 7) 37),(R u120 Z2908 120),(R u7 Z722 7)⟩,⟨(R u84 Z1006 84),Z2260,Z3324,(R u84 Z1006 84)⟩⟩,⟨⟨Z189,(R (R Z1496 u94 94) u95 95),Z2485,Z3919⟩,⟨(R Z515 u3 3),(R (R Z1842 u44 44) u164 164),(R u37 Z2714 37),Z4072⟩,⟨Z774,Z2059,(R u121 Z2943 121),Z774⟩,⟨(R Z1072 u69 69),(R u101 Z2313 101),Z3420,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z319 71),(R u27 Z1571 27),Z2541,Z3951⟩,⟨(R (R Z598 u74 74) u92 92),(R u37 Z1880 37),Z2786,Z4106⟩,⟨Z798,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3149 121),Z798⟩,⟨Z1129,Z2359,Z3548,Z1129⟩⟩,⟨⟨(R Z360 u136 136),(R u101 (R u65 Z1703 65) 101),(R (R Z2615 u59 59) u179 179),Z3974⟩,⟨(R (R Z676 u30 30) u142 142),(R u37 Z1910 37),Z2843,Z4131⟩,⟨(R u65 Z851 65),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3260 u95 95),(R u65 Z851 65)⟩,⟨(R (R Z1204 u20 20) u56 56),Z2394,Z3668,(R (R Z1204 u20 20) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u84 Z1213 84),Z2409,Z3742⟩,⟨(R u71 Z367 71),(R (R Z1734 u2 2) u33 33),Z2641,Z4004⟩,⟨(R (R Z699 u74 74) u94 94),(R u101 Z1934 101),(R u120 Z2889 120),Z4139⟩,⟨(R u26 (R u18 Z882 18) 26),Z2218,(R u120 Z3299 120),(R u26 (R u18 Z882 18) 26)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u27 Z1358 27),(R (R Z2459 u64 64) u176 176),Z3825⟩,⟨(R u26 (R u10 Z450 10) 26),(R (R Z1787 u3 3) u33 33),(R u84 Z2683 84),Z4057⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57),(R u71 Z742 71)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u92 92),(R Z2273 u124 124),Z3352,(R (R u84 (R Z1022 u82 82) 84) u92 92)⟩⟩,⟨⟨Z289,Z1556,(R u57 Z2493 57),Z3928⟩,⟨(R Z544 u91 91),Z1852,(R u101 Z2742 101),Z4083⟩,⟨Z779,(R u57 Z2080 57),(R u121 Z3039 121),Z779⟩,⟨(R u18 Z1088 18),(R u62 Z2332 62),Z3469,(R u18 Z1088 18)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2589 u82 82) u122 122),Z3959⟩,⟨Z629,(R u101 Z1891 101),(R Z2804 u126 126),Z4114⟩,⟨Z803,(R (R Z2166 u74 74) u122 122),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z803⟩,⟨(R u7 Z1143 7),Z2373,Z3613,(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u84 Z1220 84),Z2418,Z3752⟩,⟨Z387,Z1750,Z2645,Z4008⟩,⟨(R (R Z703 u74 74) u94 94),(R u101 Z1939 101),(R u120 Z2893 120),Z4146⟩,⟨(R u27 Z935 27),Z2222,Z3317,(R u27 Z935 27)⟩⟩,⟨⟨(R (R (R Z164 u2 2) u3 3) u20 20),(R (R (R Z1469 u25 25) u30 30) u157 157),Z2468,Z3896⟩,⟨(R u10 (R Z462 u2 2) 10),Z1813,(R u120 (R u84 Z2692 84) 120),Z4064⟩,⟨Z761,Z2029,(R u121 Z2936 121),Z761⟩,⟨Z1051,(R u37 Z2278 37),Z3384,Z1051⟩⟩,⟨⟨(R Z295 u69 69),(R u27 Z1560 27),(R Z2511 u33 33),Z3941⟩,⟨(R u10 Z557 10),Z1868,(R u62 Z2762 62),Z4090⟩,⟨Z788,(R u121 Z2100 121),(R u62 (R u57 Z3110 57) 62),Z788⟩,⟨Z1112,(R u62 Z2343 62),Z3491,Z1112⟩⟩,⟨⟨Z334,(R (R (R Z1654 u92 92) u94 94) u95 95),Z2594,Z3967⟩,⟨Z637,(R u101 Z1898 101),(R Z2829 u56 56),Z4118⟩,⟨Z809,Z2170,Z3231,Z809⟩,⟨(R u7 Z1149 7),(R Z2380 u126 126),Z3644,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z1224 120),Z2430,Z3757⟩,⟨(R u1 Z398 1),Z1754,Z2650,Z4012⟩,⟨(R u7 Z713 7),Z1958,(R u120 Z2904 120),Z4153⟩,⟨(R u84 Z950 84),Z2254,Z3321,(R u84 Z950 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1490,Z2482,Z3910⟩,⟨(R u27 Z503 27),Z1819,(R u37 Z2708 37),Z4069⟩,⟨Z770,(R u120 Z2054 120),(R u121 Z2940 121),Z770⟩,⟨Z1058,(R u101 Z2307 101),Z3412,Z1058⟩⟩,⟨⟨(R u7 Z315 7),(R u27 Z1566 27),(R u121 Z2525 121),Z3948⟩,⟨(R (R Z595 u74 74) u92 92),(R u37 Z1875 37),(R Z2776 u56 56),Z4103⟩,⟨Z795,Z2117,(R u121 Z3142 121),Z795⟩,⟨(R Z1126 u94 94),(R u62 Z2349 62),Z3524,(R Z1126 u94 94)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1658 u92 92) u94 94),Z2606,Z3971⟩,⟨(R Z651 u69 69),(R u37 Z1907 37),(R u120 Z2837 120),Z4122⟩,⟨(R u18 (R u1 Z821 1) 18),Z2188,Z3254,(R u18 (R u1 Z821 1) 18)⟩,⟨Z1182,Z2388,Z3663,Z1182⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R u120 Z1228 120),Z2439,Z3820⟩,⟨(R u65 Z430 65),Z1760,Z2676,Z4053⟩,⟨(R u7 Z723 7),(R u37 (R u7 Z1974 7) 37),(R u120 Z2909 120),(R u7 Z723 7)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u92 92),Z2262,Z3325,(R (R u84 (R Z1017 u82 82) 84) u92 92)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z1497 u94 94) u95 95),Z2486,Z3920⟩,⟨Z520,(R (R Z1843 u44 44) u164 164),(R u37 Z2716 37),Z4073⟩,⟨Z775,Z2064,(R u121 Z2944 121),Z775⟩,⟨(R Z1075 u69 69),(R u101 Z2317 101),Z3425,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z320 71),(R u27 Z1572 27),(R u18 Z2548 18),Z3952⟩,⟨Z599,(R u37 Z1885 37),(R u120 Z2791 120),Z4107⟩,⟨Z799,Z2145,(R u121 Z3150 121),Z799⟩,⟨(R u7 Z1132 7),Z2362,Z3550,(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 Z361 71),(R u101 (R u65 Z1704 65) 101),(R (R Z2616 u59 59) u179 179),Z3975⟩,⟨Z680,(R u37 Z1911 37),Z2850,Z4132⟩,⟨(R u65 Z856 65),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3261 u95 95),(R u65 Z856 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z2401,Z3670,(R (R Z1205 u20 20) u56 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
