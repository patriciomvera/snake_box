import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2478341 : Store4 := (node (node (node (node (node (node (lf 1161964990027055108) (lf 117659958689846) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 12819226791) (lf 136903762043033) (lf 141304358969569)) (node (node (lf 46730922074117) (lf 17047347326) (lf 46730922074117) (lf 46730922074117)) (lf 12685107357) (lf 140202833862815) (lf 3391789)) (node (lf 10478164982626875768844) (lf 55531042021381) (lf 15638257893) (lf 3277151)) (node (lf 1351717) (lf 15906480269) (lf 62129856946257) (lf 12885426183))) (node (node (node (lf 9739988966106397196292) (lf 126456320278586) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12953460909) (lf 9150593986187708924056) (lf 3260675)) (node (node (lf 47832447049751) (lf 131956428636256) (lf 47832447049751) (lf 47832447049751)) (lf 34638576148511) (lf 123709890961617) (lf 3391803)) (node (lf 6375858207) (lf 126457663258823) (lf 1925227) (lf 3408231)) (node (lf 126456052433063) (lf 62128917192721) (lf 141303419347177) (lf 109961363914776))) (node (node (node (lf 9961593105864873607174) (lf 13422362691) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1343636) (lf 53332555767837) (lf 3162383)) (node (lf 18143619751945) (lf 1581121) (lf 106993846205060452603936802) (lf 3408201)) (node (lf 35736342732825) (lf 128106595131529) (lf 7584194637) (lf 3457393)) (node (lf 58827831877675) (lf 6107619411) (lf 2089209) (lf 109961632350236))) (node (node (node (lf 82209907429036952849055752) (lf 139651399532616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 104465886920854) (lf 53332690034775) (lf 3277083)) (node (lf 32437673631771) (lf 1153027620231151776) (lf 61029808136231) (lf 3277139)) (node (lf 106113677893777) (lf 1925327) (lf 69826572574823) (lf 3441021)) (node (lf 8707709976289488486564) (lf 990910679573102740) (lf 3113068) (lf 13892943916)))) (node (node (node (node (lf 4630618117) (lf 131953610063926) (lf 4630618117) (lf 4630618117)) (lf 35737416622125) (lf 136903762026697) (lf 141304358772929)) (node (node (lf 14295441557) (lf 126458065109076) (lf 14295441557) (lf 14295441557)) (lf 12684992669) (lf 53332690051153) (lf 3178801)) (node (lf 6936696433977169445004) (lf 125907840344261) (lf 15638257865) (lf 3408225)) (node (lf 1417381) (lf 909391) (lf 62129856716849) (lf 15033171975))) (node (node (node (lf 13490135177) (lf 12885450816) (lf 13490135177) (lf 13490135177)) (lf 12953460881) (lf 6241869851) (lf 3350935)) (node (node (lf 12282175639) (lf 131956697071716) (lf 12282175639) (lf 12282175639)) (lf 69823216672815) (lf 141302345474209) (lf 3375425)) (node (lf 12819112095) (lf 40136939708425) (lf 7449960491) (lf 3539303)) (node (lf 11879620745) (lf 123709085556937) (lf 132507057660081) (lf 117657945423896))) (node (node (node (lf 1695903) (lf 15435874371) (lf 1695903) (lf 1695903)) (lf 31339772796967) (lf 6241820749) (lf 3293455)) (node (lf 10330428896601853558792) (lf 11806208975238511067168) (lf 107598382910851810972958756) (lf 3162443)) (node (lf 35736342700049) (lf 8560226109437932765320) (lf 59930162339885) (lf 3359091)) (node (lf 1417261) (lf 1531274456545771540) (lf 2089191) (lf 117658213859356))) (node (node (node (lf 14026940553) (lf 14362992726) (lf 14026940553) (lf 14026940553)) (lf 1414164371814629418) (lf 69825498701855) (lf 3473693)) (node (lf 12550643867) (lf 565315) (lf 13208364209916567142438) (lf 3473749)) (node (lf 123708011454617) (lf 5436448837) (lf 69826438291503) (lf 3359103)) (node (lf 7449485359) (lf 1540278906820018198) (lf 25502253148) (lf 125355869110316)))) (node (node (node (node (lf 73735) (lf 12482797626) (lf 73735) (lf 73735)) (lf 62126769446957) (lf 123709622395033) (lf 141303419248833)) (node (node (lf 10537345173) (lf 123159664394326) (lf 10537345173) (lf 10537345173)) (lf 35738356244511) (lf 12986944728738600452128) (lf 3424567)) (node (lf 2214846491) (lf 125358017413317) (lf 136904835899593) (lf 3309923)) (node (lf 1368103) (lf 1958095) (lf 111225344864161882050265136) (lf 2031623))) (node (node (node (lf 24740957888517) (lf 116561118134336) (lf 24740957888517) (lf 24740957888517)) (lf 8855301943827497320592) (lf 14967087323) (lf 3514795)) (node (node (lf 12282224791) (lf 16644882534) (lf 12282224791) (lf 12282224791)) (lf 140200686117051) (lf 8302034753247350751392) (lf 3506497)) (node (lf 14966579351) (lf 57729796874249) (lf 130857723322538) (lf 3309933)) (node (lf 1044931881714614408) (lf 123709085524113) (lf 8892402629997261095088) (lf 131951596797976))) (node (node (node (lf 3288473613) (lf 13422420040) (lf 3288473613) (lf 3288473613)) (lf 31339772698647) (lf 123709890978005) (lf 3277079)) (node (lf 119307280490633) (lf 11806208975238511067168) (lf 128108474179749) (lf 3293515)) (node (lf 87046200935750735069642768) (lf 647245) (lf 132507057873069) (lf 3539315)) (node (lf 26941055082509) (lf 121510599237829) (lf 1892535) (lf 131951865233436))) (node (node (node (lf 7674638256168252833928) (lf 15302516836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11584834533905444192282) (lf 69825364418591) (lf 3391779)) (node (lf 981886983952629915) (lf 1613893) (lf 15503777959) (lf 3408215)) (node (lf 8265006124671624773776) (lf 7315628109) (lf 132507192058031) (lf 3473791)) (node (lf 4228243495) (lf 119311441764553) (lf 210015244632126) (lf 139649520484396)))) (node (node (node (node (lf 1122313) (lf 116560715481146) (lf 1122313) (lf 1122313)) (lf 106114751783085) (lf 8265118743802991411352) (lf 3187075)) (node (node (lf 1237015) (lf 16644751446) (lf 1237015) (lf 1237015)) (lf 69823350956087) (lf 123710025212121) (lf 3211577)) (node (lf 4228112411) (lf 98530627489893313900199942) (lf 16712081641) (lf 3457381)) (node (lf 10846928735012479320070) (lf 62128917192781) (lf 132507192107241) (lf 100065759117336))) (node (node (node (lf 112161730035853) (lf 126456722931776) (lf 112161730035853) (lf 112161730035853)) (lf 12684927125) (lf 6510321755) (lf 3227913)) (node (node (lf 31337759301653) (lf 17047683198) (lf 31337759301653) (lf 31337759301653)) (lf 140200686117023) (lf 9445746396616225063072) (lf 3227973)) (node (lf 35736342749209) (lf 12101532530700077023240) (lf 59930565189677) (lf 3342703)) (node (lf 1400875) (lf 8855378520966094717072) (lf 811091) (lf 100066027552796))) (node (node (node (lf 5435957257) (lf 125357748158536) (lf 5435957257) (lf 5435957257)) (lf 11437260579666835947542) (lf 1008927827197329612) (lf 3490073)) (node (lf 972861642219094152) (lf 141300197728433) (lf 127558718357668) (lf 3211601)) (node (lf 123705863954585) (lf 12175328519692063703106) (lf 1067481769849749676) (lf 3219847)) (node (lf 11068532857727317475340) (lf 120960776315076) (lf 17249018073) (lf 102266124582956))) (node (node (node (lf 10335994004) (lf 16107823216) (lf 10335994004) (lf 10335994004)) (lf 104466155389082) (lf 140202833862875) (lf 3227943)) (node (lf 51129237020685) (lf 55530236715013) (lf 57731273498697) (lf 3539287)) (node (lf 2886000675) (lf 15906513101) (lf 8855513644349823500462) (lf 10469212167)) (node (lf 12819243183) (lf 136904298930391) (lf 17114718399) (lf 109963377180726))))) (node (node (node (node (node (lf 872488965) (lf 123157516910646) (lf 872488965) (lf 872488965)) (lf 16040452263) (lf 123709622493385) (lf 141304358969537)) (node (node (lf 46731190509573) (lf 117661971955796) (lf 46731190509573) (lf 46731190509573)) (lf 12953559213) (lf 8265145767599913156766) (lf 3440941)) (node (lf 103914654638235) (lf 97926090784102505085681668) (lf 132506789404873) (lf 3318163)) (node (lf 55528357404707) (lf 663631) (lf 62129856946225) (lf 13422362631))) (node (node (node (lf 9740205138888510980100) (lf 131953878499386) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16174686381) (lf 1794139) (lf 3285391)) (node (node (lf 10256777031044749778950) (lf 16644833376) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 69823216705591) (lf 141302345474265) (lf 3440955)) (node (lf 86441664369572614550798358) (lf 126458200178887) (lf 7449976939) (lf 3424615)) (node (lf 11879637157) (lf 101553310987325458780586000) (lf 132507057856721) (lf 10201194520))) (node (node (node (lf 1302673) (lf 14362001475) (lf 1302673) (lf 1302673)) (lf 12617810068) (lf 6510321741) (lf 3211535)) (node (lf 31338296188949) (lf 35738356228145) (lf 1876069) (lf 3424585)) (node (lf 53328528777241) (lf 119311039013001) (lf 7584194605) (lf 3482023)) (node (lf 10994736874783114616866) (lf 12470404365078758056002) (lf 2040039) (lf 10469629980))) (node (node (node (lf 10805715085) (lf 14227767375) (lf 10805715085) (lf 10805715085)) (lf 35737953558553) (lf 69825498701915) (lf 3326235)) (node (lf 50031738724379) (lf 9445602264933595480224) (lf 13208364209916567371846) (lf 3375445)) (node (lf 123708011454621) (lf 1925339) (lf 62129856897071) (lf 3473789)) (node (lf 8707709976289488437388) (lf 1761367) (lf 3113052) (lf 116559775957036)))) (node (node (node (node (lf 2483200005) (lf 16644489270) (lf 2483200005) (lf 2483200005)) (lf 62125695688749) (lf 119311307448473) (lf 141303956250849)) (node (node (lf 1286293) (lf 131955623329876) (lf 1286293) (lf 1286293)) (lf 864795044787617948) (lf 53332689952801) (lf 3309873)) (node (lf 8117414157133615939732) (lf 125908377215173) (lf 136905372803301) (lf 3440993)) (node (lf 15369347237) (lf 1712335) (lf 62129722499121) (lf 15301640199))) (node (node (node (lf 109961364504713) (lf 109964048269376) (lf 109961364504713) (lf 109961364504713)) (lf 16174817457) (lf 6376087635) (lf 3416479)) (node (node (lf 14429659287) (lf 16644866148) (lf 14429659287) (lf 14429659287)) (lf 69823216672799) (lf 123709622460577) (lf 3408193)) (node (lf 14966595743) (lf 44535120453641) (lf 13355938164705535475754) (lf 3359083)) (node (lf 15637717129) (lf 132506252353741) (lf 141303419117745) (lf 123155503644696))) (node (node (node (lf 1695919) (lf 16107044931) (lf 1695919) (lf 1695919)) (lf 31339772796951) (lf 6241820701) (lf 3326223)) (node (lf 10330428900450345598984) (lf 1441187619047669808) (lf 13134550210374361710628) (lf 3195211)) (node (lf 53328528744465) (lf 8560262138234951729288) (lf 7315497005) (lf 3391859)) (node (lf 26941055131685) (lf 1531270608053633044) (lf 2089175) (lf 123155772080156))) (node (node (node (lf 11879587985) (lf 15033172047) (lf 11879587985) (lf 11879587985)) (lf 1414164371814629402) (lf 69825364451415) (lf 3522845)) (node (lf 14698127515) (lf 581699) (lf 13208364209366475784230) (lf 3490133)) (node (lf 123708011454609) (lf 7315529805) (lf 110620845065368920025317422) (lf 3383707)) (node (lf 3154468903) (lf 1540282755446259734) (lf 2089087) (lf 126455380754476)))) (node (node (node (node (lf 188423) (lf 109963645616186) (lf 188423) (lf 188423)) (lf 62125695672337) (lf 136904298930329) (lf 1157564758855909568)) (node (node (lf 117108525703317) (lf 125358687682646) (lf 117108525703317) (lf 117108525703317)) (lf 69823350956091) (lf 1585320401457348640) (lf 3473719)) (node (lf 4228128799) (lf 125358554316997) (lf 16712016101) (lf 3375461)) (node (lf 30239724199971) (lf 1712209) (lf 13577312605488510795824) (lf 17046683655))) (node (node (node (lf 42334217805837) (lf 117660629778496) (lf 42334217805837) (lf 42334217805837)) (lf 3959873587) (lf 122060556427418) (lf 3522821)) (node (node (lf 963870386419859607) (lf 139653412798566) (lf 963870386419859607) (lf 963870386419859607)) (lf 106115691372719) (lf 9445746397716005191840) (lf 3522881)) (node (lf 1318945) (lf 12101532530700077023300) (lf 1941613) (lf 3211631)) (node (lf 127554490237064) (lf 132505178546321) (lf 9445818464107209818288) (lf 16644243480))) (node (node (node (lf 5435957261) (lf 116561655005256) (lf 5435957261) (lf 5435957261)) (lf 30239992635415) (lf 123709890977949) (lf 3375385)) (node (lf 119307817394313) (lf 1441187618644951072) (lf 130307497435301) (lf 3342667)) (node (lf 88521357631641) (lf 745551) (lf 132507057823949) (lf 3252619)) (node (lf 59926672416781) (lf 121510599237781) (lf 1761463) (lf 16644276252))) (node (node (node (lf 1237141) (lf 15435874383) (lf 1237141) (lf 1237141)) (lf 104466222637226) (lf 105784551419033653416149022) (lf 3457315)) (node (lf 1286173) (lf 46734412161093) (lf 1071984270166769830) (lf 3424599)) (node (lf 8265006124671624741008) (lf 100344827939109294114897932) (lf 140203907735727) (lf 3506559)) (node (lf 7449468967) (lf 136903762043093) (lf 210015244501054) (lf 102266795671606)))) (node (node (node (node (lf 40133315338245) (lf 117660227125306) (lf 40133315338245) (lf 40133315338245)) (lf 12953460911) (lf 9150593986187843240088) (lf 3195139)) (node (node (lf 30238650343447) (lf 139652339056726) (lf 30238650343447) (lf 30238650343447)) (lf 69823350956079) (lf 123710025212113) (lf 3277113)) (node (lf 6375596059) (lf 98531217785703672605851654) (lf 16175145161) (lf 3506533)) (node (lf 10847144907794593103878) (lf 62128917192777) (lf 141303419363565) (lf 102264782405656))) (node (node (node (lf 647185) (lf 131954281152576) (lf 647185) (lf 647185)) (lf 12617810068) (lf 6241869909) (lf 3293449)) (node (lf 18143619768329) (lf 140200551866543) (lf 6913040483) (lf 3227975)) (node (lf 53328528793625) (lf 12101532530700077006856) (lf 7315742765) (lf 3375473)) (node (lf 32438747504683) (lf 8855446076609906966672) (lf 811059) (lf 102265050841116))) (node (node (node (lf 3288604689) (lf 126457259802696) (lf 3288604689) (lf 3288604689)) (lf 11437233557518980268054) (lf 1008927827197264028) (lf 3522841)) (node (lf 972865490711134344) (lf 141300197630113) (lf 1062977070777794724) (lf 3244369)) (node (lf 123708011454623) (lf 1695949) (lf 1957999) (lf 3375485)) (node (lf 11068532859376786243596) (lf 120960776315028) (lf 16712016089) (lf 105564659515436))) (node (node (node (lf 1220629) (lf 2031695) (lf 1220629) (lf 1220629)) (lf 12953559227) (lf 123710025195679) (lf 3309863)) (node (lf 10478164982626875818004) (lf 55531042086981) (lf 62129454243913) (lf 3277149)) (node (lf 6644097059) (lf 14832738501) (lf 9372022478413690945710) (lf 11543085063)) (node (lf 16040468655) (lf 123709622509721) (lf 140203773386943) (lf 12214460470))))) (node (node (node (node (node (lf 1409392645) (lf 125356540198966) (lf 1409392645) (lf 1409392645)) (lf 16040583343) (lf 136904298930389) (lf 141304358904033)) (node (node (lf 10537345173) (lf 123159530176596) (lf 10537345173) (lf 10537345173)) (lf 12953559197) (lf 9371950412022486253726) (lf 3457325)) (node (lf 121508719763613) (lf 97926681079912863791333380) (lf 16175145191) (lf 3342687)) (node (lf 55528357404677) (lf 647239) (lf 62129856913489) (lf 14227767303))) (node (node (node (lf 10268844169) (lf 16644522042) (lf 10268844169) (lf 10268844169)) (lf 106114751766673) (lf 6376104027) (lf 3293443)) (node (node (lf 10256777044239291965446) (lf 139653010145376) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 69823216705583) (lf 123709890961569) (lf 3522875)) (node (lf 10805829787) (lf 1646665) (lf 7315742763) (lf 3457383)) (node (lf 11208532105) (lf 101553901283135817486237712) (lf 141303419347153) (lf 13892780056))) (node (node (node (lf 1433745) (lf 15033172035) (lf 1433745) (lf 1433745)) (lf 1499191) (lf 53332555702301) (lf 3244303)) (node (lf 10330320810210796666888) (lf 35738356228129) (lf 13134568226422340206660) (lf 3457353)) (node (lf 35736342732817) (lf 8560262142083443769540) (lf 7315693645) (lf 3506545)) (node (lf 128654538801323) (lf 1744981) (lf 2040023) (lf 13892812828))) (node (node (node (lf 10805715081) (lf 14228774996) (lf 10805715081) (lf 10805715081)) (lf 171527639580696) (lf 69825498701911) (lf 3375389)) (node (lf 1270064574955225115) (lf 1153027620231053472) (lf 13208364209916567371814) (lf 3391829)) (node (lf 106113677861009) (lf 128657491869900) (lf 69826572574767) (lf 3506557)) (node (lf 3288719399) (lf 1540282755446358086) (lf 25502253148) (lf 117659287601196)))) (node (node (node (node (lf 4630683653) (lf 139650191573046) (lf 4630683653) (lf 4630683653)) (lf 62126769446959) (lf 136903762026649) (lf 141303956250817)) (node (node (lf 14295474325) (lf 16644735060) (lf 14295474325) (lf 14295474325)) (lf 1564735) (lf 53332555735073) (lf 3359031)) (node (lf 8117414155484147122316) (lf 125908377247941) (lf 132506789388489) (lf 3490145)) (node (lf 1876133) (lf 1695943) (lf 13577312605488510992464) (lf 15435874311))) (node (node (node (lf 1155085) (lf 12885549120) (lf 1155085) (lf 1155085)) (lf 16174686353) (lf 6376087579) (lf 3449251)) (node (node (lf 118208171548823) (lf 139653278580836) (lf 118208171548823) (lf 118208171548823)) (lf 106115691405487) (lf 141302345375905) (lf 3440961)) (node (lf 12819095707) (lf 57729796874309) (lf 16040960235) (lf 3457387)) (node (lf 96768164659336) (lf 123709085556881) (lf 9445818464107210014928) (lf 125354526933016))) (node (node (node (lf 113261375897744) (lf 2031683) (lf 113261375897744) (lf 113261375897744)) (lf 34638441930791) (lf 6241755165) (lf 3490065)) (node (lf 10330428900450345582600) (lf 1441187619047669792) (lf 13134568224772871192612) (lf 3244363)) (node (lf 53330676293657) (lf 8560262142083443769480) (lf 110016382146554406048989228) (lf 3424627)) (node (lf 26941055131661) (lf 12544200348022960848916) (lf 2089143) (lf 125354795368476))) (node (node (node (lf 14027071633) (lf 15034081376) (lf 14027071633) (lf 14027071633)) (lf 1414164371814563866) (lf 52232909938719) (lf 3522847)) (node (lf 120409073901723) (lf 680003) (lf 16040911015) (lf 3539285)) (node (lf 7084274890716363292816) (lf 5436448781) (lf 140203907735787) (lf 3408255)) (node (lf 4228243499) (lf 999917878962077846) (lf 69826438225983) (lf 131952938975276)))) (node (node (node (node (lf 319495) (lf 12482895930) (lf 319495) (lf 319495)) (lf 62126769446929) (lf 136903761928345) (lf 1157564758855778496)) (node (node (lf 14295441557) (lf 126458199326806) (lf 14295441557) (lf 14295441557)) (lf 35738356211759) (lf 1585320401457250336) (lf 3506487)) (node (lf 6375612447) (lf 1630279) (lf 15638241481) (lf 3391845)) (node (lf 56628540137507) (lf 53331750395977) (lf 13577312605488242360368) (lf 85772107743256))) (node (node (node (lf 9887797112474236461060) (lf 123158187999296) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3691405347) (lf 1810525) (lf 3547567)) (node (node (lf 1253401) (lf 16644964464) (lf 1253401) (lf 1253401)) (lf 106115691372703) (lf 9445746397716005126304) (lf 3547567)) (node (lf 18144022470681) (lf 99135754491495030974873608) (lf 7584194667) (lf 3285391)) (node (lf 127555161342088) (lf 132506252353681) (lf 9445818464106941382832) (lf 139648178307096))) (node (node (node (lf 2214731785) (lf 117661166649416) (lf 2214731785) (lf 2214731785)) (lf 34638307581975) (lf 123709890928845) (lf 3408153)) (node (lf 720660063086346376) (lf 106115691421857) (lf 129757943210180) (lf 3457357)) (node (lf 106113677910173) (lf 876623) (lf 132507057823917) (lf 3449251)) (node (lf 11068532859376786292772) (lf 119311307415701) (lf 1144050660230742198) (lf 139648446742556))) (node (node (node (lf 1269909) (lf 15436734566) (lf 1269909) (lf 1269909)) (lf 104466222637210) (lf 105785658228184424664121374) (lf 3309861)) (node (lf 51129237069845) (lf 55530505183301) (lf 1908841) (lf 3473751)) (node (lf 2617548835) (lf 14027432133) (lf 140203773485231) (lf 3539327)) (node (lf 7449600047) (lf 119311441764505) (lf 1720444884026638398) (lf 105565330604086)))) (node (node (node (node (lf 40133852209157) (lf 123157785346106) (lf 40133852209157) (lf 40133852209157)) (lf 16174686383) (lf 9150562459341049888920) (lf 3227907)) (node (node (lf 47830836387863) (lf 125359358771296) (lf 47830836387863) (lf 47830836387863)) (lf 69823350956063) (lf 123710025212065) (lf 3309881)) (node (lf 4228112407) (lf 98531217821735768159698950) (lf 16712016073) (lf 3539301)) (node (lf 12282355879) (lf 53331750363153) (lf 132507192107217) (lf 105563317338136))) (node (node (node (lf 647199) (lf 16644571200) (lf 647199) (lf 647199)) (lf 1540260) (lf 53332555767885) (lf 3178765)) (node (lf 31338296188951) (lf 140200551866527) (lf 7181475939) (lf 3342663)) (node (lf 53330676293663) (lf 114912455598217) (lf 7584194661) (lf 3408241)) (node (lf 32438613270563) (lf 5839167571) (lf 679987) (lf 105563585773596))) (node (node (node (lf 5436088337) (lf 131954818023496) (lf 5436088337) (lf 5436088337)) (lf 11437260579666835849238) (lf 995415378645057692) (lf 3195163)) (node (lf 972865490711117960) (lf 869299194305052832) (lf 1892455) (lf 3342673)) (node (lf 106113677893785) (lf 1794253) (lf 62129856929895) (lf 3391869)) (node (lf 130304812916909) (lf 118761551593620) (lf 140754200363224) (lf 11543273516))) (node (node (node (lf 15944596496389) (lf 2031823) (lf 15944596496389) (lf 15944596496389)) (lf 106115557187757) (lf 140202833862871) (lf 3326247)) (node (lf 10478164982626875817996) (lf 46734412128261) (lf 62129454227529) (lf 3162463)) (node (lf 3422904355) (lf 15906480325) (lf 1974385) (lf 12214255623)) (node (lf 11745452199) (lf 136903762043081) (lf 1153061708313116862) (lf 13893025846))))) (node (node (node (node (node (lf 2483134469) (lf 126456051843126) (lf 2483134469) (lf 2483134469)) (lf 1450033) (lf 123709622493337) (lf 141304358904001)) (node (node (lf 1253525) (lf 125358553464916) (lf 1253525) (lf 1253525)) (lf 106115557073053) (lf 1843297) (lf 3522861)) (node (lf 121508719730837) (lf 117111747322053) (lf 16712016103) (lf 3375457)) (node (lf 1315075282931302404) (lf 778319) (lf 62129856913457) (lf 14362001415))) (node (node (node (lf 13490069641) (lf 139650460008506) (lf 13490069641) (lf 13490069641)) (lf 132504104607917) (lf 6241869907) (lf 3326211)) (node (node (lf 10671562903) (lf 126459138850916) (lf 10671562903) (lf 10671562903)) (lf 69823216705567) (lf 123709890896033) (lf 3350935)) (node (lf 10805829783) (lf 44535120453701) (lf 7449960547) (lf 3506535)) (node (lf 15637733541) (lf 101553901350691461298487312) (lf 141303419347121) (lf 116558433779736))) (node (node (node (lf 1433759) (lf 15301640259) (lf 1433759) (lf 1433759)) (lf 34638441930803) (lf 6510321693) (lf 3260687)) (node (lf 10330428900450345598996) (lf 35737953509409) (lf 13134568226422340206628) (lf 3490121)) (node (lf 53330676293661) (lf 7969930299079227113608) (lf 7315693613) (lf 3539313)) (node (lf 128655344124075) (lf 1531274456545771588) (lf 2039991) (lf 116558702215196))) (node (node (node (lf 11879456905) (lf 14362001487) (lf 11879456905) (lf 11879456905)) (lf 1531963) (lf 53332690001951) (lf 3391773)) (node (lf 1270064576834289691) (lf 1153027620096835744) (lf 13208337187768711561254) (lf 3424597)) (node (lf 123705863905425) (lf 1679437) (lf 69826438324327) (lf 3539325)) (node (lf 4228259887) (lf 1540282755446358038) (lf 25502253148) (lf 123156845821996)))) (node (node (node (node (lf 78582687194285503361908741) (lf 105565599039546) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 35737416605713) (lf 136904298930377) (lf 141303956119745)) (node (node (lf 1745045) (lf 139652204838996) (lf 1745045) (lf 1745045)) (lf 35738356244535) (lf 1585320401457348688) (lf 3408183)) (node (lf 1302559) (lf 116561924391109) (lf 16175145189) (lf 3514795)) (node (lf 15369347237) (lf 1827023) (lf 13577312605488510992432) (lf 16107044871))) (node (node (node (lf 24740957921293) (lf 13893107776) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607889) (lf 6107586587) (lf 3457285)) (node (node (lf 118209782161559) (lf 131956831289446) (lf 118209782161559) (lf 118209782161559)) (lf 106115691405471) (lf 9445746397716005191888) (lf 3473729)) (node (lf 12819095703) (lf 44535120437257) (lf 15906726059) (lf 3539307)) (node (lf 127555161342116) (lf 132506252353737) (lf 9445818464107210014896) (lf 126454038577176))) (node (node (node (lf 1187857) (lf 17046683715) (lf 1187857) (lf 1187857)) (lf 34638441930775) (lf 105180088500219139439820828) (lf 3227927)) (node (lf 88520954912905) (lf 1441187619047604256) (lf 13134568226422339960868) (lf 3260747)) (node (lf 53330676293649) (lf 8560262142083443753096) (lf 132507057873125) (lf 3506547)) (node (lf 59926672416811) (lf 1531274456545656852) (lf 1892567) (lf 126454307012636))) (node (node (node (lf 14027202705) (lf 15301640271) (lf 14027202705) (lf 14027202705)) (lf 1414162721943142426) (lf 69825364451359) (lf 3178785)) (node (lf 14698373275) (lf 811075) (lf 131407143297191) (lf 3359063)) (node (lf 8264866511433774596240) (lf 6241755205) (lf 140203907735783) (lf 3441023)) (node (lf 7449468971) (lf 123709622509781) (lf 210015244632158) (lf 16644407340)))) (node (node (node (node (lf 581639) (lf 13893058618) (lf 581639) (lf 581639)) (lf 11216124826914795126800) (lf 9150593986187843240136) (lf 1157564758318907584)) (node (node (lf 14295474325) (lf 131955757547606) (lf 14295474325) (lf 14295474325)) (lf 35738356211743) (lf 1585320401323032608) (lf 3522871)) (node (lf 2080595991) (lf 56630687899719) (lf 136905372803273) (lf 3424613)) (node (lf 56628540203047) (lf 62127843418185) (lf 13577312604388730732592) (lf 94568200896536))) (node (node (node (lf 9887797121271134789636) (lf 125357211287616) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3959840803) (lf 53332555817045) (lf 3178761)) (node (node (lf 18143619768341) (lf 139654083887216) (lf 18143619768341) (lf 18143619768341)) (lf 140200686117039) (lf 9445746397715736690848) (lf 3178821)) (node (lf 35736342749213) (lf 12101532526851584983048) (lf 7315742821) (lf 3309935)) (node (lf 127555161325704) (lf 8265082710607389065360) (lf 9445818463007429755056) (lf 94568469331996))) (node (node (node (lf 3288473609) (lf 123158724870216) (lf 3288473609) (lf 3288473609)) (lf 11437260579666835947558) (lf 123709890928797) (lf 3424537)) (node (lf 972865490711134356) (lf 141300197744829) (lf 129757943210148) (lf 3178833)) (node (lf 106113677910169) (lf 876635) (lf 132507057627309) (lf 3187075)) (node (lf 11068532859376786292748) (lf 121510330671253) (lf 17249018089) (lf 100067101294636))) (node (node (node (lf 1269911) (lf 16107044943) (lf 1269911) (lf 1269911)) (lf 103366643761306) (lf 105785658223678075989245982) (lf 3211559)) (node (lf 18143888187405) (lf 55531042054213) (lf 62129454243941) (lf 3490135)) (node (lf 2885984291) (lf 14832771277) (lf 140203773452463) (lf 10200743943)) (node (lf 11879702695) (lf 123709622509769) (lf 1720444884026638398) (lf 12214362166)))) (node (node (node (node (lf 40133852274697) (lf 125356808634426) (lf 40133852274697) (lf 40133852274697)) (lf 132504104607919) (lf 9150593986187843141784) (lf 3252619)) (node (node (lf 47832447000599) (lf 126458870415456) (lf 47832447000599) (lf 47832447000599)) (lf 34638576148527) (lf 123710025179345) (lf 3359035)) (node (lf 6375596055) (lf 117661570236615) (lf 9150666052579048063176) (lf 3359079)) (node (lf 15503581351) (lf 62127843385361) (lf 132507192107185) (lf 10201096216))) (node (node (node (lf 647215) (lf 139650862661696) (lf 647215) (lf 647215)) (lf 1540244) (lf 6510321749) (lf 3195149)) (node (lf 31337759301641) (lf 9371806279240076607646) (lf 6778806307) (lf 3375433)) (node (lf 18143888220177) (lf 119310502109321) (lf 62129722662957) (lf 3441009)) (node (lf 58826892337187) (lf 6107603027) (lf 203416228479026) (lf 10469531676))) (node (node (node (lf 5436219409) (lf 16644636744) (lf 5436219409) (lf 5436219409)) (lf 11437260579116744491030) (lf 1826911) (lf 3244315)) (node (lf 1269787) (lf 1153027620231151792) (lf 61029808365607) (lf 3227987)) (node (lf 123705863938201) (lf 1925325) (lf 69826572574827) (lf 3416479)) (node (lf 6936768500368374268044) (lf 120960574849172) (lf 25502253148) (lf 109962706092076))) (node (node (node (lf 46731190542357) (lf 17046683727) (lf 46731190542357) (lf 46731190542357)) (lf 12685107373) (lf 123710025162911) (lf 3244331)) (node (lf 10478164980977407000588) (lf 55530505150469) (lf 132506789404901) (lf 3211615)) (node (lf 87650737709102135901454371) (lf 15906611405) (lf 62129856946281) (lf 12482723847)) (node (lf 12819226795) (lf 119311441666201) (lf 141304358969585) (lf 116560447045686))))))
set_option maxRecDepth 524288 in
private def p2478341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2be05783ec94eb00a406e4a7386ee0dfc2d94a7188e211ac4a0466f8cde0102537c48f064e0f92337c6410eae19ba536c55b0b5d0afe0228043057d191e39a864694d706040d84a6986fe1162533c81d104e119440d445d81e61172042c085014e035a532c2f100f60f32531c3bd079129860c881ae94bf16d42db837f0a5a0d9252ec37b06ee0d12159c2b5056601324bcc22912f125fe1c8838b0b691bae375897f0bd1296e1de83e894b3151c2a188a894af03a40854a55845a009c0da4a53878211841f24a518ec2177a35cc7530d711d7601481b48c731d4c31c46f387ca1bbc35f462d892618b4379462b8c561d72067c065019e00aa527c8e70eb5293622385e28da71b4c1ac48e5943e23941664a4b850226a2524c27f0485291e06588e305a5291604b83da948709840d28240948328cc51fc9c90bc528f62f387198e32131a51dc3bd05ee0f2c4c184c494730a0411e4a37882a147451ac029069528ce21f83c89463098c14782330592239450f4a2f8a2e103c2ee4a2d8136237a515c18f0fe1281617b8a0494530a2411e4a278bce28964e483c894471784510c9330b2d287e04f8258943b0c5c2734219844a08640264a1b8e32131250cc143092d26262ef871993121c6232cc97f0cb1285e29e85e08caf1d5432b465b811e0f6a31ac6350cb5190e3218040942b0c5c509c4bb09c5284614682e4941f025c11f4a0d83022442505c95d115913fe27f84d69413060412046cd8d9a0d6248cc14105991b9648c86e4940f0ef41e34a0589761312501c333078e12241f24a0185ee13f426749ff829a031a4fec44113ed27ee22f849093f30bdc4b949f785ee0f3a37dc22b0b6d1b3e37d862386b2188c36741c783fa071a4fac4d7115927ce387865891c7238c32b490d82b224324f8c2110a8627b24f7c2a3134f269c2f049ed851e17844f5c8f1059527a6232843f13cf17cc4f2c9a50bc5278e0a689390bc11bbe3b586ee93c3059411482e493bf09ec11e49dd80d601324edc2990595245e48b869e93b31a343ad49d7843a013210fc22f043e0132364c06b03f6013230cc6190d920d624eac257032e065446f49d38742165a02ac05700aa0b424e8c3bd07cd016619b80590665273e25d84e4939b080c0fd81b493970a3c2f188f1059d27263b086e78eaa1b9a256c1270959271e1518258938b08ac0db49c3886a0f7a4e0c201036926fe2b0858c937b06343d649bb81d201e24dcc5470d0926de3658358936b26a43ca49b385760af402649b1854620fa157c2ad055d26be23285f28ccf049413a82770252199a4d6c091047d26ae28e899c9353022c11f49a78be62696494875a93470adc15c804c928f10fc24b471f928e1c7a4d0c21d0369267e0c581b6933b10542ee466783fe0132298c75f0ccd05b60dc8530825712bc25c812b02d9266e0c48223036d26660db81f70341265e0c48910932b151c2f0499388160c2c4c8c08907b9263e04380d4931b23a4265498b8b86171419144ad895a05c2342c1db0d0a17824c4c7430ec5261e18584d8930b0a0c11e42af855e01324c1c7190e861ba24c0c221031206da4bdc19d12f525fe387876492fb07e4094804c92f70acc130466b8c6a19aa342c7630e861a124bcc21b009925de39e87158ebe1c52334c547089619a40ed462b8c561c2424b4975869a0d2c1ba83128c5b18b43854973877a0f2a334c1010d0a1d0c334465d8eb21972340c75f0d0125c6047807892df0624120496d92da0884111883a92db1f6c11587ec92d708840c481ac88f711ec2194969811e090a4b3c4bb099925961d7834c92c71054205888c92c30c2c26a495f812a01e238bc7550e2d25760c6823c92b720dc0b4889c92b318b437383ce92af22ac4aac5c51125254e20a83ff1131254628a818d0365253e11585b4929b144c2ee494b8bde25264948706928f1dac39d4945854617ca4a1c5630aba250602083590c861d64365493f85e20f7249ec4051277115c1ed493991e20b4a386c70f0e1924de24989358eba1d7c384493391de1cf2498c9290e7524be0c6892d811e090248dc23f00ea09d23b4c91b0ed11c8e3aa87228d2f18d434b492b8882051c24949298ed61da2493c08f047d249639187550edd248e232849292431dbc348c7550d21247e3b7891d8eaa1bca48dc76b0d5124663af86548e9316fc2f18749122f1dac3ad491581120f6a489c18d1223021c120490f8896178a486c1670099242e3a485be92130ef422583c88c6f010401186410eae18da483c0970485192e21a85de8c530104314864a920b111c249490382b605ac026490184d217840e782ca91ff0bc41e548fd831e135a47dc40110a918c631886ea91f3053447a48f791e20b3247ac2cd11e7178c478c6ab11df1d7c3ae48ed831a0902475c191030206ba474c71311cf1dac38f48e58d521a363b5868c91c71d5435648e1820203ec01880e111bf0004020861b0eb2190a30fc0010c3b187c30e48dd8e861c62359c6350d65236e04c825891b31d7c37248d7861e135246ac31107b1234e03481a1036923461da822d0b69233e1ac86d30c4f00043148626919b088c2d748cb8082085c32087570d11232614188c7831208f2462c813103e206417b83c6918716ec12b48c1832e158c27248bf8732111424b48bd86160f6245dc087047d) (q (ReplayFast.packedGroup 6 0x2ce64c183c6966f144c40f4b3582820f2437280c6918b0ef41e288c48e8b11041cd81470e892cce0a180c696631b7c3934b2f95162bf23a2c4970e8a165a596c3db06f60c42595c09908be1bda594c81d07e6299c2494b27831a207a592c40b07b92c8e338876096430a5c09e82cc963f04cc06e4a2580fe112c512890e963b08442a182cf163723c42f04ae5943e2b9453c49d7845a275a58cc2f709760c5c51d89730dc61ba447386c509c61604199497792ee131258bc18904fe08f258ac61b15452c4e22f84b696230c6435d86cc961f0ebc1a74b0d81260f6a349c6d10d252c2e1e088ce88db0fac30f86cd08da18ba584c2350c3518b63168a78927324e42f44b07850a1eea582c5ef12621632581c5e11266163a580c55b09c52bfe46e87630bc12bf623285ee95f71784499858c95f3063c5144af7879e2a34179894092b301fc2258959121d2bd62e2841895e7089c14182e695e31d9438687610dce1d6c377843f077a02dc531898b0faa01ec577c285047d2bb637280c895d713142dc83c68cc72ad411f452584d209ac29280e50cc61b4a574c3bf08762b9e56685e28e830ef418b809f0e82096a572c6df0d29252e4a5848e95c726a43db4ae1887e2b7e4ac85de95bb0a244d44ad9921e24d456c49478742052c4a34adb81c204d407d4ad987362b5e0a189469287165c2c783a10732250a05bc43f077a119451983e7016e124a56ac2a3046626bc4908a1e95a710fc2ef87610dce1c5c11e823f030201ec26385b914652b463738717099e13140c085b9047601ec1e548f9887e23e2567c9210ead0a86150829f0c5d25664ac8760959b1d8437383c69597022c3e741118522044416647338e6615aa564c237097e19b2088c11104d52b1e0f48636954f08cc04d8aa6958b1b3425f861e95271b845518a9312812b0e29d87d8930b063c4c24731854617c22a6c54d06b21cc2560c65d01c92afe3c9884f12812af63e882890fd92aee3e582890fcd2ae609d809b01951b3e2af85f0889f1b3c2274ab7850a0a0c3db4117822e09aa55ac08b0f952ace22485410bbd2ac61c18387091d2abe17682e9078d2ab643788470f162502555c55d09c52aa614282e08d6f0524317436f86de1b4a35ac1390599070e29481c288ef1adc35a8476954f0a8412c4aa5829a0b32551c2ab0552190a550c147059910de21b84928023004c00880ca8b2b0e0c1c48594953f0e0c1c38494953b1b841b7c3c906de0f2a54dc13905220b3254cc113022a17ca54bc389070e17ba54ac2a5152715942f84a9185261d5a547c5610bdd2a361df843707912a2e498858e95130a4c48c4a87839e09a2541c89f15062252542c5c70fad2a0e1de898a950317042e3880c94ff0a6c14e862e94fb0e9430c86d68d831c543604a5f8e3a132a52ac293135d28b60a681410f9528061f389b78dde194a4bbc9770b1d1d163868744931701fc22083c88ed717bc48f83e4890b07ec242475f85260b2c3b487568eb30e741ca87528eaf15842f847558976139a3a9c46308d225023a8c53f14011d3e29480410e6e15aa3a6c39912811d2e49485f08e8706ec46f47418d2a1b7c1f447358422165a397c5c30e5b171444a472b89b2135c392c37d061d1c46422886b0f12237a387c20d0a6a2502381c6290e091bf607482748def0fb42e783208d4f0dfc1be83de88f703bc13a40ed81da114423d438d871a262a191c38d06450c7e1c6831e86430e34190431d870a0c7218dc38506350c661c28318863b0bac18e431b85d60c6a18cc2eb063119f6353867c8cc71a9c33143598e060d62020c7030081000638180008c771c0c31d46218e6a18821e1c753078519e63a986788c9f1d4c32746bb8ea61aea370c759136d186e3ac861a8c7f1d6431f46338eae18ca35ac7570df9048e35a8122801f1ad400746878d6a1a1a338c7550ce11b0e3aa86c28cdb1d7c33646418ebe1902350c75f0d41018638780608dbf1c3c37b46c78e1e1b1a324c7430c910dce3a1837282ff1d0c0bf46258e86189236ac7430e811b463a187248d8b1d0c362452b8ed614aa2dfc74f0b7d19ce3a885be8ce31d342df466d8e9616fa295c72b0a551936397852a8c931cb429544c18e2213021e1c6df0785191637083c286e71b541b943598da20d620bfc67302fd1906338817e824719b409140618c9a0182020c649008118ce32080408c5f1914020400f8c66003a312c62f001d000631280008c43188400046cb92fe297a333c013145918de1c486ca809301243334153802218da042c153010928be28d8a54895b01b425649c78466271a4a8c02912a1066600a8198833700540cd43c385da0f0a260c2ef09810e961c183a4860b0ba4182456b871215aa23bc38708ed11ce1c3847288eb0e1c23a430385d20c0a011c011004500860088020863b005c18e431b802e0c6a18cc01706310e8e1c183a2874f0e0c1d340a580260292051c01301451b263058a2e8af30e4436443b987160ee21dbc38b076d0eee1c583ba83fb07f40d04485872215e21c7c38f0909120e1c784828af70e442bd4a7b8ac2273a53cc3bd013e0f9a323c647008125f604f881a8c37186c000490b8d421d7c3b646a58d6a1a9234fc76b0d3d01ae035897c8cbf1dac485461d81ca000430e865e8d970d642b586cb0eb21cca53bca250bc5) (ReplayFast.packedGroup 6 0x2ea25dec207090e204c5ee8bbc97bf01140154bdd8b8e1fcc357881b013e17042e185d9104e299c4108b55062e0a341f582e50df204cc5edc63501952ef6357881b0b8e1fcc04f84870b82170c5338821062e0fac378891d11de1dbc5de85e097b3121c500cb530d5d1da63b48aa48e1f15043874135840e2ed4089c5c70fe6044c2de86af0136280409a881c940304ec2338a01019504d62e387f3022616f4357809b026a032c32986ef07ce11c458641358d5e04cc09c8135101e1eec3078b4b850a0b9a089c5c70fe61abc04d8b4b0ca6044c06480cb00f604ec09a8115103a1eec572893d927a20625ebc60f0bb9044e2e387f30d5e026c08980ca9697171c3f986af01361a343778a1f052e0aac090880f104e180c5a588130b8620845eac31707d52e863078ba097a70a144d44bd1813e0c5c5e883e90b7a16e412d869309cd2f4637c86f50d2e1b4412d85bb09cd2f160a6843f09252d562f585c70fe61abc04f83e3103a299c4d787750ee61a5c36f8b54978716f41f449498be625242494bb98be2248412e4bb1813e0c5c52d493b812e24ea545ca8b0be12de63b68715098925de29e897696e7020430d4b47887625024c8c289120d23163ab856115151abe3cd86af1026105428e89ab118a20744c885c10b861714413882110362d1c5e7860d0bbe208c3ad856112522bf25a3c81b104e20742e387f3101e185c14c8bc313d220624c8c8c5103a1abc409879b082a2ee2462c6af10261e6c4d58601104e171c3f9860f101e0a6436488230a3a2642357c79b0d5e2ed4462881d08262d1c289881f0a32208c283882109ea17045bd8826968f171c3f985dd0c02183c3058827101e208c14c89918b862f4441085e1129726943ab48c5971217144628513090e264440c840d1786208c2e0839b16e6209c533894a9323121c2e08b78918b171c3f98325103e13e44c88b470a7a208c2e2881b062e2f0c40c843f118a2ec437182510dde296a5e1c4870b8e2f143f94b47903e171c3f98487168e208c2e2881b178620645e2c40d0bba17043068b73104e299c407829913cd2f0e40f84f9064a10fc502898311892d1e5a38bb58b8a206a5a3c39b09f212ec18b8b471619264627c84bb0a322dbc411839b0b8a206c18b86c105e20bdc40c840d13212c362e088268d5f1e6c3578b0c8d83131436083329717294c5da85e2943717a42dc8a1a961b17045864b7596de1782586c5c70fe6209c5ba8b0d0bc21d6c5e28929101e0a642f985f1178e17742e185c517162082586c82716ea171c3f98bcf101e0a641668bc316de171440d8bd11046182c40e89af13ca10d421f8b0d10312f4629985430a7a1f6447e881e97872f0c2ee881f0a3214f44114bcf9722208c5e5c5190c1a17725e2c75b0ec6239c36a8bce977b209c5de85ef179617745b7c5190a262dbc4114bbd978e177430688230ac22e262e1882096eb1004209840d17791abe3cd86a90d561abc35886ef11ce24a446c86d50e1a2e2440785c1104e2f3c2008413081a2f1440d881d103210fc1de8b74979f170c2e2882110360c5c5e785dd129a146440f8a1310452f3e306860f104620741cd84fb172226fa5e6c8270be617c45e385dd1797183c5e4c5c514cd2e262e387f30b82209c14c85f30be22f145e385dd0b8617144108a670ac22e225e3c5070a3220842b08822978b10042098a669787144c2ee8401082610342e08bbc9783178c2f0837108721b325dfc6ab11de1aa449485f30be217842f184250a460dc43694bbd96f22062499c5df126626fa5ddc2cb05a62c8414a814f12812ee621f8b7310312ede305850b0bb92df62b08b7c976b23bc3784bb388ce11844a04bb1898612ec46284e7175f1b443744bad888e288651085e8975725cc1e7881b087e0fe440e4b3789ea141c59b4ba98bc214cc29e8961103d2e9e03d807f15de1eea5d2c5350bc12e8e38785e09743180c4138a67151d2e7e2b28b9d8abe2502520c3bd087e290249bc9370bc52e6e49485f297330b3447180ca972f144c0c581ae972b0e6c27d89be9727050c4824b918a8614f43ec8985103d2e3e2258b8d947e298a5c5c75714ce2e263058822970f1aac5c2c8ef0bd12e0e29e84fd14452e0647785e296ff26942f04b3790422dec59b4b7d8eae13a649284e896f714f450a8a4f949e17825bcc81b077a207421f8a670bc61d6c3b087650dde1b9c5bbc70d16eb29bc1e349358bbe24d42474b73886a111c1ed80930f75284e27b8561142529ee27b8a7a96e302540c78240942b158450a4b6f8a7a207a51ec241030228f25b6c18112592dae2f0829911ed2da604a8240868f0d1c17884c496cf1d842f04b3196620faa5b2c07b07b90c4e1bd831296c716242f84b618d221dbc4d74b5f8c6618f401a4b5d81b601cc06e49cf9042273c40f46bf8666138c47386be96b70bd42624b598b72138a3a6c3a10e992d5e04f8b55943e16f41f34b538b8a206c40e85c10b8e209c3f98b5185322d325a7c5b909990dd638984bb11ce138a0fdc50b09aa0dd42db85ad03f615ea5a6caa50d5224a44d74b4b8a3a26ac2ee879b081229e440c4b498a7e163a586c14d028e1e6c3dd840d16192d1e2b089bf0e3f1c7c271494b8ac2252a5a2c4e30e461dbc57e4b4382c22d0611482e6967f0ef41e483e5167b23643784b3b898a))) (q (q (ReplayFast.packedGroup 6 0x2e445e78315091b208c30685b705ca0d0c0678240822712343bf8112891b171c3f986af00aa098c40782210456164c3ec88230a861784477876d0b8e1fcc357805504c6203c2f585d91799044e246873b02251dfe5e38b75134a17c239dc5c70fe61abc02a8263101e02d424685e10a662e445e788230c1a16dc0348343005512362e387f30bd61abc02a8263101e1d6c3b089290dce17cc5e6873b103a1714246473b8bd6121c5e4432b91de2dd4089c5e10177171c3f986af00aa098c4078b91062a271441140558656175c1958113003202ec02a880f0c1a208c2a1853d0fb2207c110899e80ab02ec1958b0d0bd6044c35785c70fe61dfc408881505321cec354875b13b62a9402a82cd0bc620745ec813906e210ec3058ba310451cee58685c70fe60a6405d811300321a3439d8191062a06ca39dc5c70fe61abc12e809f17690c560c68189175102ee2e387f3161a044c00c86af0bc21d6c346873b040e06d40c88315101e0a645b580bb04b90c5619585e10eb6183c2e2881d161a17ac35785c70fe6206c533809f06291cee1958b0d0bc21d9c359875b1252171c3f989db0d13203c306849510450cae2e387f3161a044c00c86af0656203c14c86890d1a24a42f88bc70e762dac2f080bb0ece0974359819113b61d1e10381b48e772c342e387f30656203c14c8689125217c45e3855b0a661cec40f85470a7a1f6446688228e772c342e387f30656203c14c8689125217c45e385dd0bd61abc2e1882116a61d5c26a8405081e208c187835f03f51a2658685c70fe60cac40782990bd6044c00c86af0d521b8c3ad89db154a0b345ba8207103a2f6406085dd036e103c5d5881305ee2c9a195cb0d022600642c9832b0eb62dd44c081b70fb206344ca881e8657170c4108b0d0226239c34484f50a32144c5b7851d178e208c40f881314260cac57d46898dde1a3458685930b8620842e387f30226006435780b50bba06d42e281910342206c02280470402027c17282df04b60a142de816f07d2103c18b88128b27170c41085eb040e08ac4118b910ac21784581875b09ea13ec49485dd102617bc2e2840f14cd0b7614a82970c5218cc34485e30872110c5d186d3042e0a1e29d85e0826b05341694113976a171c3f986af013e0a1c089880f026a291c0a087bb05ba032403d893d0b8e1fcc089880f026a1abc3bf8811102a02042e0882705320b2c5df86a90c4e1a3411a8a1e85bb044c40781350b8e1fcc32b86ad17c60b2a143c1131402203a089cb0d0b8a0b745b78593103a17ac08986af0b8e1fcc3bf8811102a206c533809f16aa0aac15483150ca61c1c3ad80cb1726178c0a587bb0872110c1438ac312810c5634686ef12520f9c1f58afd0b7a0c542ad825b0322138427988208b271abc2e387f317ae0fe4202840f10362064409809f174e170c06488210ca61bbc5d842dd976a0b7440e860f0bc21d9c31a86af0b8e1fcc04f8b370bba10140648ba710311236202881b1696206216ec5e10ece18d435785c70fe6121c55c82dd1046183411585c51036027c5aa80cb051a04cc17242dd822617842f586af05ba12340a18b06891b121c3b2870d1792124a16ec5e10ec61b543b38635026a1abc2e387f30efe204440a8439088612342e2897d0195044e35785c70fe6205c3bf8811102a044c1158221043608a441187d9009a150c08785c1104e0b74307881d0b8a206c533809f0b261cec3a3873d0dde24a431a88ef07ce2bf406585df0782157c0a584431525164e2e387f30d5e0b7430785c51036027c40e81130456208c40b85c1104e08a410d804d021e08843ec8543026a1dfc4088815092a1dd43b688ef0bbe10e42218bdb091b052c2468b9f0b2512562e28ba117110b7616e81130456208c2e088270b8e1fcc11087d90a8604d435782e1051a2fa42ee8495103a2f9c1fc88191036027c2f086af0ece18d45d380c8892b121c5f542dd8226205c2e0822904360134099815b02aa20743dd8447179224da089cb0d0b8e1abc5f285c51036044c3f9809f103a1dfc408881508ca2d5414682a905be0b7430681331046032c32986570dde24a438583e715fa12541e0855f0e992fae5aa8bb4918b13dc4624be989ea14645b78bc71516208a5f2c1350d5e205c3078be505be0b9c3dd828d026605ac4d1882717ce206403f844b019a195446c8a6317692f9e20285c317ae208427a851916de23144114be58c1e058c1734ba98fb2151c40f4135826a2ed2576c8ef17c104d65d482070d5e171c3f9809f026a203c5d38aed16972e9c1de8a631466112c40e87bb0c1e058c5a54ba7974e1aba09acbe510462ea435785c70fe6027c09a877f102220542e0882705322d5436488130b8620845d886f90d6618d434b82cd0192096412e8149010208d40f288de97cb1abc2e387f3013e08443ec8be5031228a43dd814117312f962e387f317c70a645864be1887e178a5d4c819175217045eccbd9104d2f764928a1497b3206440e85c51036101459b8bd717b2203a59bc5190a3a208c59b881297b3171c3f986af103220742e2881b013e1014103829917b21a34494825d0be206445e381af0bba062430587d90422208a5ecc6af0d521d6c16685e3028210d452287ba977b1d6c2f04ba997b2203c2e28bbd081214742ee85c30c1a20844118ba1134a) (ReplayFast.packedGroup 6 0x151c2ef83cf0ece1d843b1876505f619ac38b870d02022f6c24b8051039a225c1c983a50b6a1b642ad86490dc12fa644788830f8e2f9e2328ba2969710fc5f387cd0f921edc2a38b4a97cf2f644c54be18a8e179a5ecc6e70ec22f825e7c833106a20c43de818d03120ef421f807f106e1f6c5d0c547144d1c3e38785c10f691c3e04e851d0e1e2e843d384090b8617143d787a9179e1db45f387ab17ae182c5ec4be7935e2bf416185610f3a18343d84bcf813a23bc5e74bdb8a7a2f8a5e7c18d03121eb45e6c9950f2d2e863878ba10f621b2430687ab0f3a0b0c4f48a66974302745e6809d0e1e171c3cc8bcf0f3a183c3d5843f1742150c2ef875b12522f6a5f2caa30c8611a42f94be3897613dc2634bdb8bd614740c685c30b8a1ebc593824d0ead2f663ce87b1179f08445e6c1890f2d2e8620783fd0f561ea421f89350f6218345d0879c8e1f171c3874b0d85be0b9c15f8129009a080410281b5068616d2387c51d0f32177420487a7081e1eac1fe870f0f5129162328a448e1f1194103843f126a1ec43878a458dde24a44e8824f135d1c3e383875b091e177c1c985330b6d0276103851d035e06dc0c8809d148a1ec438785dd067e103c1fe87ab0f5217043da85c30f5e136458687ac97430b0c4f4493588ca2e8457e85890b0624d25d0c76d0ee623bc38685df0b16123a387c09d0e1e103c3d584090f4e17142f287a88e1f02742e287a9148a1ec43cf87770f46081c28e81af03222e843ce82c704221e5c2e38b170b82170c3cc8055047a09043da87af051201ec54885610f2a1dd43b687710d2e19ac47786d1166e2b1405087ad0e1e261c22587a697430b04301860f0f56170c3d487b50a3a1ebc593856115fa1db44c384d911b21e9c1788ba0965314f45944a45813a147410381b7035e1b243d58bcd0bfe18343da879d05860b1c533846513d225243d38435088e10245228794979b14742ee83430b82170c5d44bc98c06183445b4bc7906a18344504bbf906218344454bb5910a1f1c232844712912eae55a824097232d8c24b4b53813e0a8c5b08b3696532d4c2ef4a41850a28943ea499f851208ea2f2c241018b01ec520409d8a3a081c0db8019035e267c2e085c70b86171404e8a811136098c04f883f047a0904141828500f61fc43ea8b290a862e4430788a5088e050c2f2865901892ca62e08a8104c620fc45b860d176902762e3851d040e06dc00c81af03222ca416182c704c6299c11e824100f602745d58808813b170c2e388070fee1df43fd851d042215843eb8b17051201543dc8a910eea1db43b886350cd623bc36880c5158a0274402870f130e112c3ff4bab8b8e1b24401846513d225243ff8447012e1ee2594c5c50b8e147410381af133e2ca45d58bb50c1e183440488971142119411e828504f61f4402a844702860a8c4a44bb58b86171c5c8c5dd081e2e425d5cba710752ea62db85b5040614b42bd4ba78b8a20cc364883508ca090403d8a411062025c3de8ba3888e2dbe0a18936965317142e182070a3a06bc0c88b6f1066090403d8b29106e136426b898705e214cc41889c9877a27225b7c5c30b8e147410381af0322267c5b7840f0bb22e4611e82850342011c100816f05c92dd6477899496df17142e185c70b8214745eb895709b2135c4c382f10a662dbc5ba8891110a09041de807b139317844e483ca96eb2dd4441824100f62b825bac46516ea1b8c3838b9317222e861de843f078d2e463e38b89850a08f25bac4650dde24a453c8afd0ac222225b7c80110061ffc5aac43f16972bc42ef49578b8a170c2e38957100e20044018b0d1009255e2e285c312ae2d545a58a4f113d2d56527872e96a715843ad88e715892d2e232823d0a7a09ec4f7805492af255c453889d0ac208f457e8283050a2d1646687cc966f08cc151825e965320e4527c53d0ac2293c5624b278bba1e743da87a90f5e1eb45eb860d0f561ec4586c56115fa2494562c4bb09ee1392561cbd70c1a0eea387c21501f61794071870e95731f5c108880894cf171c2e2880104c61ea2500c8ef121d277628e89cf805206da4e2c2ed05d20f324cfc51d004e06da3a6c74d0b1214aa4c0c6470cc20394135497d8b9a174c45c8465113124f62b085e116061d6c161874a80cf06bc03381b2920b111c49b48cd8eda1dcc477870d119a26542f184470fcd23363d6889d1126050c2328904904714f427e8a8b0abe15942f08b830eb60e5c1cf892914e217ca40dc7230ede17ba40ac31708ca2d142dc876a902304944ee477f80ea10ca39dc5370bc11c661e585b909891abe25e8ac48d131c644ca462b81ba049c06c459383ce125c249805f024218ba24ac6790c5d12360f481e509c90c560b08314865708ac0d7431582aa0132089c51b0b69015602a8b0c817718ac2f440558b8e1fcc357805504c6203c05d82210456164c3ec88230a8617843ad8929092902ee2e387f300aa044c126832b0e4202ec27a85070a262f1c4e740bb8bd6044c146832b0e1202ec2f087610dce0c543b685c70fe61abc02a82630d110c562e387f30d5e0154131880f0bba0b7c17285c5050a04cc40d87bb169620642028b29088e207205dc5c70fe61abc02a8263101e14cc5c88bcf062a123405d432b82260a342e387f30d5e0154131880f11de0cac5ba85e10a66)) (q (ReplayFast.packedGroup 6 0x8f402a828905461d5c5e487da8cd314742e282ad00a22d543348891077a289455a4669887e02f4421878710ce2f4c3e4807f028622fc02a827b162e277c4ae87e50302224c2a186690bc2289c49b88cd006600bc018875b0b720efc2348b9f152617c429581bf162922fe0a1843f0546243c51289490eb61d941df846912521c3454a85f1128e22fc5ce40bd88ca02f25aac40f17ad298615189ae88cf0ab4028851d04c6119c2e385c315021ffc403856114c2261c4028a6789ee23f629e8b0288cf23f4533446188ce118436a8942961b0a0411f4ab980fe2faa47ec263055a2a04131851d0b8e170c4038ab90a66150c29e87d711fa201255cc2630bc224f43b084f70dce20140c6824109b201ec178897294c306040c68ba1100926f604587cc855b147453085dd0b8e102420785c1055a0b0453389bd04c62e444018bfb0ffd26f628e8a61055a299c2e085dd081230043da87a70bca2f344de42ad94c20ab43d88ab90f390ab6530851d0bba103c20485c5161a2ae44198835055a20c255cc51d0b82177420785c30b8e2ae2586c51d0bba103c20485c5112e2284156888a958714742e085dd081e170c2e3883f116e2ae61158ac3036a28bc1a185b50b6e14b42bd8047040a2ae2561cba903420ecc023820115730b9416f828502dd0ab628e85c10bba170c2e383bd017a119441f88b71102290411582df161a0abc15681a1145d29865fb8bf915e22b845e3846514c218343ce80bd177e10242e18ba7157206040c6818915861f6c04784bb0a8e0f742f082f10e1f1d8438b84cc817b0ef45fa80c3017a1c3c5194a6197f22b845e38af10bd62fdc3d8861716aa277c02a851d0b8e202411e8b5305b229825aacae115e217ac30b8bc708ca06340c488a90fda151c5aa8bbf0812023c49383db050a10d45b787d097f32fe416085c10f6a171c5c84bf997ee2fe45e68c0104c63014603c5c7100530163058c038b8e2022600c7b10d921eaa5e6c465179a10fc4f48bff858a24da5e6c465179a098c0a68bff0b8e1ffc1208097126e111c3dc4bff829a11942f585c503122ffc3f18be90a8e022c2f0823f0eb60a044948a5500a92ffe204865b17fb10d449b4bcd8f4e171c3cc8299135e1db44778bfd03122f325fec241012e178c223879497f32fdc28e8bf90f621eb4364818d0f5617944c387a697f3098c5fc818d0b8e20125fdc14d08ca2fd25fcc26317ee14742e38809100a1b24401814d08ca2fd44c387fe97eb10fc5fa4bf78b8a299c05b40518b8e01425fac4930e0e1c2437788d913a202e45314bf396ea1db25f8c83304221f9255ac7cb156a2bba5f7c83904221faa5f6c83704221fa25e4c54316fd2e8629e8aff17b52bc65e4883f0bfe20ea570c60b0c1e20ea561c8370c1a22a255cc8af0c1a20e2387cb3d13a102de419860d112d027628e830b12c222f41a5834506fe009c56140518e1e02740c480b700a20b0416182c704c62ae43ff86c90b8210244018b9114ce196c23283e7886a2522028c0b7013a06240c680510e1e06041f3860b0c1e103c41b87db106220ec2a385c30cb620e421a8a8c87cf0f9c20483fd106222143018ae087cf17042e185c504920f9c44188010e5e224c419889b0cb6249c3068435050a225c59487c9049a23343ab43e787ce20c4570cbd317d10f9e32d843507ce2e4445687f111662f242a38a8d93122f6a1f3c3e7100a229c41b89270c1a0a1413d88a90f9a01544668a4585461d5a1f3c465011e0f7417885e3126e1d6c3b0813b00b602f437789290e2e0f9c1f589af152e0bb42dc83c1002e079c26686290a6e151436942498b861f9c44e8bc7113e2f6c38b8761132902de04e8189031a014438781810a3a0f1454685c10b8617145708ac5148a183457880b70492200a578c5c50e5e224444987e5112e10fc5ed8a59131109260c68181077a02dc5e3889f113a09244524a45906a20cc3fa88370fb62e4421f85470bbe29143ad4ac597ae182c41987f5106e2e4441c883b077a092625d8bdb0ac21c4c473865f04922b12570cab90d922e82546c09d00a21c3c20783fd031206345468ae1077a02dc4018263106a0a1451287ca816f10fc57885e30eb61d843b286ef0dce1c3405b85c117212f6652580549573098c55c4b91907e098c4064af1887e180c57885e295c3200444888930fca098c21f8547106617a4301860d050a09ec3ad87651136225c3e4805512521c340a182a317212a365f688430f0e219c400889111261f94131843f0a8e20cc11f86030c1a01ec045889b112e1f245ec82130416050c2f18ae113162a3449b88cd0eb60c0417d85b908d22f944a08b9f0c3606fc2954bed877a03143f3889d0a8e08fc03d8ab517d7112c51341c583fe07125e7c08b0f790316062823e80a3147438785dd0812103c1fe80510b8e2f4c52580550b822e843fa8833106a20c441f82a313d12e862e082c304c6299c3ff880313d220325a5c7070dde2742028c5c70a3a17741fe840f08121c3c04e80510ffe200440187b9087e0ef403f818d031220145d087d680a314742ee83fd081e1024387809d04c62f3c28e85dd07fa103c2048181064a06340c48051112222143e5889d0db31f9c0e6c3bd00fe112c5d040518b82081c5f4843f16960bb42dc83bd077e219c39787c911261f945ec807f0286) (ReplayFast.packedGroup 6 0xe762e18806861f121c30b40c39012098c41d40b98b82014460280b90c160c3c2e38a4117222ed46048ba7073a030c536439d8a3206342e183e70d05030e21f85e30eca1c3455887610dce1d9c359875b0d3e0bdc4fb8ae9078e030c03f85bd126e125c50e8469073a26a450e8289050201544ab87810fea1f6c1518269130306ec4c0495784c60a4c4ab877d0fae08244c04c098b8a2f242328ba3143a2b140c6818914da249c14080551812098c52a8bf30fad30263fa87db17fb0a8c5cec99516eb26944d74a1d8f72098c3de475589f21d52391c1c10a55019e0338c0a8e3b0e740a784968de713e425d8a1c861f171c18786bf8b861eba264c289141d0c3e028851909ba0c3c3d6818d0d0613742644683836e1afc0d944c9831a0f9e28c802b008a0684033430f80a217043da8799180a1e7405c860b0f561e84187836d8b8a1ea2187c4bb09f20a6423289af062e1dcc3b886df0da20fac087c25109cd02e660285190b8201442ee830f040e08b411185c70b86171419c89d7021e02e400a8191181606040c6836d0f421ed43d487af0f3a1e643cb87ad062e0a640cb8251032a13e425d83e7099210143d3872314b513263d487ab08ca0fac5ba86f087cf1e7c3d182f105ee0be43d3861b080a023c32187ab07be11940a783e686db14642e285c30bba29045e48b9117ee29b460487f50fae0db417882f7174e10140478bb507be11940a68bfc86db170c5fb8a6d097613e42e28bc9062e263427185670d061524264871d0e361a1c36381db06da0cca341c7f70ff6170c5fb8a6d09f217145e48317002a15a43798199173a05e4341854703a92e76361891d00b20cdc5388b9c8de719dc33d86e1008211ac1e086f300b1302618b809f049a1c9c5d38405176a11941f58a53923a1dbc2f947a585ea0be44674727897613e417b8bb10e472e242654339905e1e9413187fc8173146460285c70b8a170c1878223045a17742e08051021e30246058181031a02e43d687a10f6a1ea43d7879d0f3213e425d83170532139c39087230e2a1dbc4d787ab080a1e9c05fc2f7099502e65208bc917222fdc18b8a6d09f212ec05c84e7174e1c843938723080a1c5436386df0ede2ed4529846507ca0fac1768013017e027c26584c706721fec3fa87d705ea14e41ce82ad128102e618b82f709f212ec05c4c0b805606ca604c5c70b860c3c35fc21d034102e627387210e4e236436f89730172296a187c5c30a3217742e0805118161014604839307561afc0c6830f09b130262db8c090b691afe28c85dd18160fe42028c0500a2171c6068a4117922e9c5fb86bf14db20dc13188048d7f0bdc18b84f909761b0435f853314d930363d087a70f5a1ea43d78c0d05ee0c5c27c84bb0ab61b0429985ae981f13e425d86c0981b1e843d387ad0f521ebc17b831709f212ec35f4c0b8a32170402885c711a5301628c85c100a2183411585dd0b86171c5d488d3980a16bc2da8379076e01144694c05981216dc602857b06be234c1db4c098a5a15ec602c04500562732600c5af0b6a0de403683b6975308ac5d481b50056011446883b50af614b42db4ba984562ea425582e517f708040d04bf985ee2baa5fbc83904c6201a5fac7170dce0bdc03f87188c8308cc25d8195037a060c27386410e412fa61f485bf8dbe16fa5e6c3bd15712f26419826310012ed6401826310692e9e3ff826310612e7605f83ea97131b7c38d4b31862e027c59884e295d7179c3b086e70e2e2baa38fc71f0b192dbe21f898914092d5658b87968177111c0a380ba968b0f741ed82f1086a26242624b2d965a0f7255ac39b15692cbe2e287c8964f025c1204b1595da1c22562c08b04812ad60a1844701752a2e0c08ba094cf292c3de4a419056098c3fc49e9835e019c11849578526053416748cd8a861782462c39300320d2245fc4f70ac22cba156c29b0ad217c204ec37d0b6d014606285c10f6a0ab4028851d013a1eac2078bd70b8e1e743cc85c305321ebc3ab876d11de093c3d6818d09ae19a629985e0849f14f4462409d818a17043da85c50f520ab42be80510a3a121c12787a7081217742e3838d0b86185c3cc809d0f5e0b043d6856109ee2c9c29e824d1515093e2328461123a27444f4824f08cf171c3cc4461887e11943b0870b0ede177c247858115f903162e380c484930ef451240c58492119c156805108c203142e0883e818b17142e08a931136223c45283bd14820312230c5c50a3a10242ee85c10b86226c4598b9106462a4c04e88a5115a14f427b89270f26213c43f82850faa050c2238a4d126e11843b1424988ce0ab42e280510a3a09243fa88011526200c05e87ff081217741c685c3013a201c40282d98ac2299a124c467055a1714028851d0cd222fc12489df00aa0a8c54988cd081217744c3823d05b206bc0c88956919b220c5c488cc952714745aa48cd8f8e22140a18bb4849306340c085c3049208fc04788891742221a124c5eb0b8a1474142827b00aa0a8c1248409081e2fa444242498b8606240c681810bba2f5c1248a930e5e1f3c46689ae95272e845a28756917f147441885c3107222fc0c0818d174220da45fc561130e299c41b46698bd6119c15685c50a3a19a441983bd017a170c41a840f152622fc51287bc952717740c0818d158922fe2e188391472)))) (q (q (ReplayFast.packedGroup 6 0x2c2a3aac87f157d09c611b82708e9b13dc50a474189f22812061c0b50185012602180488ddb171c4be46bd95c22f1a2edc87d06c9175e02a882484e306f4138453188222c3a062c3bf0c4e1af43698319155502363aa85c10bb620fc2eb808d111e171444d874d016a0ef42e188b3150214c406280b910c222dc39388ff141514c62e085db107e175c046888f0b8a226c3a68a81013e02d41de85c31166171c376819517a61d043ea828311fe1fc445b8af111a614c428c8ac3175222923a0c3bd17a625743ea88ad0e4e218454988a5109e1b944c546ed8b82176c41f85d7011a223c2e2889b0e9a2a041de85c311662f4c3ea874112ba22b439388610a3a2a4c47188a50bb21bb44c54741907e02d41de827b11fe209c578823315861d0443048ff85060a143f887d50a862faa3aac5c10bb620fc3a6808d111e01ec03f823f050a1f52376c09f0dc61bb4346863504ba213c063828d0faa04cc55445db95021d3413185c1011a223c2e2889b013e0ef42e188b30eaa063445684bb11fe1f5403f85da91ff098c4d48281104e08cc1478673943e1a5c339475595021d3413185c1011a223c2e2889b013e0ef42e188b3048208f403d85db0faa28e414488270fe208cc14789f1143e22dc34785190ea9175e3a680b50b8e17042eb883f018623fa2ebc5c10b8a226c046888f030208f4120807b0bae0ef414182850fe227d43ea48ff8b8202344478a810b8a226c3a68181048201ec2eb809f077a170c45985db0faa28e44138233051e287c347875591b219b425d88ff1159176e2258b348baf17040c0808d111e171444d85c31166175c2ed875493fb01cc06d474d8b821ed4046888f0b8a226c2e188b313fa1d342eb8a8d0302253428e88ad14062182546c74d0bae27f42e085c51136023444785c311661d56120807b0ea90f2e25d83bd062e0bdc2738baf07951d5627a894d0a3a14644568861163222da3a6c9fd0b821ed4046838d0e9a2a34120807b01221f543aa85c10b8a226c046888f077a136426b82f10a66112c37583cc951b1d342e087b513fa02341c6818d0eab00a44ba474d8b821ed44fe85c51136023444785c3116621843aa818114061d32518c13301ad280e18b83bd097613e417b84cb0e261c6c37786c70c620fa419b83cb0132006403d80d88eab17042e2889b011a223c43085c311660c5c1de824100f61cac45684f905ee0f2c37186e911ce1b143aa8337032200640d949fd8b821ed4046888f0b8a226c2e188b30bb6176420a841310c2229418b8a03048201ec04880d10faa1cac45689fd0dc6239c4308725036622b40c88754940717042e188b30b8a226c3da841510c20c5c20988a5011a223c1de8181031a22b425d84f905ee132c389871b0dde1b1c3188a0293eb112c51385330a8e27d2471c5c1011a223c41f85c311661774578860f114a14f421f88e303022a32471c5c1011a223c2e285e51135234e45b8af109a714642ee416d8a22261a046c16d149617040b68827164e17040b688d311c60c9451887b5011a2cb420288a51352062414287f1107e05342694a31881a024c59648e382da025c12085c111a622b4430840907b610d40c081890fe2151c471498986160f72469c18d0482025c0b644ad805203741a684ad01b1213e04f8b3289a717042e2889b1502170c2e385db0bb2102420687b51462081c10888d3116d05b649385c10faa05b445284d30fe2023c120884f0b821f540b688a5011e09040c084470e9a238e2e085c31166238c17883dd0812218457f827691c712ec4c484cc909f151c3a6c18d115914c60a1844710fe1e4c42780c70ca6195432b868d0a6223bc3568101005e1d3441f827b104e08cc470829f04b11d3609a81d30bd1134e2e085c511362a04141827f107e209c0a3828f0312090403d80950f6a027c131891911c6031a1f3c5190c1617720b6c16d0b82170c45988ad097610140478241165a062436487f1116e14fc27b8b4482db1704202851317ae20fc2e188b31102177430583e7116e1fc45b8874d04221ed404483dd07b60c2c186843508a221842f4836509f61d9c3b186870daa163c2ad82410302134c0b681d496e3144c2e084050bba182c45b8bd70b8e02d4061818d016a144c2e085c51136170c4598a81130e218427d8bd11457064403343e78a2617042e2889b0b8622cc54085c70316135c2998555116e261411e8241107e0a240ee807b0faa2e5c0c88a2b130e2dc443087b507ce2d6627d8bd09457223c1de8bea8e9b14cc2a18a2b09ad162e42c8957112511ee2c5874c84ef12ec27c84c6838b03bc1b1847b038a09da588c4fb062e2ac637788e716b20fa2536c5d11161247e48f8afc948311942318b10943b14fc105858e93ef086c5a182b291ff16e447f84d884370b7c170821b0629255e27d856110291c96289894d031a23b426c84d707aa1c92341c07f13f9030e05c80c30b822e440288a4107ce1fd43418a6d12ae015415184fd0b8617145fb8bc917ba1d5a4abc68314da02e4061805114822c5c3ed853d09fa26543b0895703022e842e18bf692af0904562808f143a2fd45d34683831a2b1450e8241011e2e9c51283bd0b8a2f221f3c0c317220f9c520868314da144c2e184d717ee14cc27d893c8d07098c27e853d127a0e721f3c263018606040c68a6d1742) (q (ReplayFast.packedGroup 6 0x2ddc3b086e7155e0a643ad89290be217d43b386b30d1a30744ed82d103d2028c32185bd161228cc00683c6969f1c5c3738b4f078d2c363e981891619309e1dd8045034201ba39ac4fd0a7e0e6c39a4c25840e08440db851b1169308e11c8bb29843173c0d988b10a361d5c45a40a384ae028c12c4b7788d22dda535c49703d2085a168c14f05a2017c24b465183821d62051c5f50146194432381f30be117d61c483870be91bde1038a6a81b3021c05580d900521bda595cb2b0be5307e0a3844711e92ffe0c08be296c723fc2f849e7877a028a490caab124217ca345cbff13cd085e02f804116c61a2c10b4c1d8026005412e452588ca10fc29289ae983719e40cd4c198ab606442794c178fd20bdc3ef47f385320a4c3f94c159722304e0148c11812a0cde120818d1659040e6088025066e021c054807901ae08fc092810302e1304619b8b90981b13e442f4c0b831a143c3954b91810e2e42602c519126606d24bcc51b180921a6377886912f130263e787d112ae1f02602c3b306992fd63f287df12ae1fb221bc463086d0cde2e388b90b8e0cda4c6c181031a227425d84f905ee26343794bf38a26146444e874d1141162e2c588a8866f0cdc4514b8b859a0b2c02d820902a125e64948978866f20f42e88336882f244c4554337866e258c02e8952866f22c43c8884d10f6217c2e98899082e0c5c1e280950482063445584f9102a159c2b4833717ea111c5c54337812a09040c688ab03121fbc5f9833697ef017444449798dde239c1f285b90be625e427343378126295419b85d6967317c415685670ea5132e25d82f71672132a5c5c4650bc624dc5c58765027a053c3868941072a123a5fac7d3081a1f1a5f5c899081a220a482c465028e24125eec137028a18ba5eac013002e296c3c34b77827a124a292c3bd0eda1dcc46c86df16ed04260748108866f02a44dd4117822e1492010c33700b200825e4c16502ae01322abc7ef0aae15442ed4bc78aa6153c2ed4bb3815603625d4c4010bb92e9e06b80dd015a00940264b97852a08341654b0b8bfe180445049f788aa176a4f4c28d13af156c22f85fc936728bc0264173886a111c1ed80930fa50436085810d024e018c0b9430d861a0d924d1c60f0c0622924bcc191051a0982025c04b12f1204602588108437012c10d4985809627da18ac04b062924ce02589d686cb012c1b2421980960862159c04b056501ae025806a921b012c4d949038096268a10fc04b043d2206025890c90fb012c48142af80960aba026c04b009921d62a2844e80df01a403781b490e3145c2ee486591621464457482f8cf229fa40bc55f0c911ff60a7821505a51f8613d89268f8b09ec45d404b809621f233ac3bd07210cfe0c68ac48317062c11e4339873613ec21f89328097012c417833f067221c42e1808d0b8e21d43fe87c50cea277c40b47c583020ce44388ba1067d19d629e85e10546252a19cc04b105e0cfc2e1818d0b8221d444083390eae1db447785e10a8626143f04339809620bc4ef881705462ea2025c33f06721f84108887d009621c433a887509ee2c2c04646758b8621f219cc87d174e1ff40258871067e14f458b8817051e17843ad89290671061e0008675030d0ce619f85c3011a1d5c43a404b90fa06345d387fd067e0b0428985c30482023426b887505321d5c025823d0eea1db458b828903ba1a5c47788170f8a2e5c48782330322219412b80950671012e2e18513067e15f402581a113d12ebe2b08b02974f171c43e48798ac221b6108854316051bae18b83e48b6305d412d45ad8a8211342f4439185ee14f41c5c6eb078d0cfe43c887d07220e2c19f85b1105e183428c85ac90d302641f545b190fa21e428c887d10f20e441c5833f0b5a17fc440860b10da16c45d3887104461f844ca875b125221a44d782991753171c3fe4ba790f221f419f850b173f063426b4b9b812a23b25c8c0a901b106a60d48240949306245244b7188ca2f525b7c18904752aae1198aaa95df025c577497f81222bba19fc53310f20cfc43e85e10eb624a4111851912fe183441785ff1102182c4368b17102e2954434c5c510d12cd626e81a0966723bc334433f867e21f21b0c20f12810cfe19f85c300960d6e2e381a0867f21e41b0835b067e1562195c50f031a0caa2d3c6e10412083c321433f90fa143c0c684d90a1606bc0d985a70e4a0cfc4a64b1b9636276a593c14d16d52c66350868e8b17229c2c5889c961f0b2c4788994961b024411d4b0b8ac223f257bc8ab0a7a22d2258c45709612b0e29e84ce957f22e4451860511692aae151825686f316d41bc85ae94e318345384aa9887e0f3a546c4130bb92a062a38bf894e308ac1734a6f8a9e135a520c6470ca2029250ac8ad05322012505caa517361aa2502c447028e11944a4466f81222c320a8c66f02a127d620983e693e3009406a41fb8aa607ea413caf113e10c6e175882680bb10fc2f1875b12522bf437783bd08ca0f943b086e7078e1d943868a6f135e07d44e8811d0712004c249848f00ba18bc35d831b06d218cc36b8561074911ee1c1847a938b271457b49438c222ea22cac5951285164e54f859293e326ac56147a585d21e923acc3870eb125f627c8b6e91ff0e245cf48e3870e2eca469c38714e11d4e1c38752904f0e1c520482585da) (ReplayFast.packedGroup 6 0x2ba45a784cd08e6112429388d283b31e24435830105f61c445af81bd03b1119e1498299103a200c14087cb089601fc2f187610dce298c2e98890822f09fc08b829310390db63d582c106da2ed21b5c46706d6000c2f582c1000a1eac31c89a9121518e63d588a30172198c45081411639119e001829910060db62e388a286d7000c46387e6826b052432141178512242a011c6a90d1a1a7c08b89c6802708cc2eb40038006008c00981348317022c3e940138302004a011c023026a10fc345826313a904d601182c10bd629aa011c0030302008c0c5801391f2053421f829905360a7458a8241153e2f1424b807b08ca2bb43558655026a27fc02f80128047008c0c5c2c10bd6001405240038bd60b041b580050006029602e836c814709fc0c54003800617ac160802306d5004e0098a4080470b04008c5c70185000e2f582c106d60014051829908ce17ac160836b014610fc0a68b15092e000c02f899e80072f14232843f029a125c54f829d05360a644db85e30ece1d8431a86870dce00445578a7f0c8618e432780a513fe032c03f808116e6008c1ca8759000614ec0df81d8936f0a4c2eb8299162e2a124cfc5e311e204d2051c5eb0582001447c805d0f52028c2e987988dbb07940f48bb88c2b16d42db855b0a661b742f8436b933e0dac14c82c514a10dae30a8a2914d6053443d884d0f2210fc4a48b1d0bc611a445a875b0ece1d9449486b30e1a17c416784970ab6081c104820f07260dac4db85b494d700143d94a299452053443d8791087e25242348a6a95832c5c3f74a29800a1e5c21f868b08d20624560814714521e52560c43f0eee1e8c535c5e30eb61d9c3b289290d661c342f88a6b059d267e002899f05321ecc0a68a51887e24dc4eac6ed101526de28788aa933f23e43d946dd934a177a1b5c6290dba10fc21b849706d625041d28537131b0bdc56085de86d715141b58a508193296c4db80c88e071c0c239400380062d7a1b5c36906d62d3a47fc54111fd07c60f884e486c30a1c1b0490b8f9628b42d3c44b11e9169617d83ce89bf118c2f94005800a12b604688b882e72c840b942f3851222ea0e7c091133d05ce2d38bba814309fc45d4005800a028404a85a5095a228a087c54716d5028600288350206200c14c8885114622ec2e28891077a073c3ad87670ec21a3449486b30dce17cc2f8846b08e202842e1889f06461d5c15688a10a320bcc0b987cb089622141de83c7021e0bc451a4173812219bc120881d031a08cc0b942f38ace0ef414c8789108a21ac4ed82cd05e6016c22586431282092c17ec2fd01060f32125cb0913a902864018885039e1d6c20a80a1021e137a0e7c8bb0bc6112c3e58abb01222654476889c821f215c18b8885077a200c37788e714b62fcc1258251021e2634395889c814322ec0e780a109bf170c44f41cf85321e2443580b50d521d6c4ed82cd0bc6178422587cb157619bc5c581cf103a2a64119890b04d1028620a8857062e0ef414c8789108a21ac34686ef1252296c2f882ad01420bcc2258b8f11ea020c0a289d5046a1c42179c2990f1221ac05a87cb157619bc5c5881d0d5608cc55584df0cd9043e18b84f9097619b45f48721021d05ce44e84bb0cbd00160028173012a16944198b1f07b610d42328095126e04cc1794b1f881a20f20b9c005020602542d28173095b10342e18323087308fc19b83db135600a428e84ad020a03720b9c80b08720a6444c89af02e6279221cc3c5081610e2221c3170a0222c221cc299163e21ec4268beb1176217c2328a05135e1a2c3e987750eda1dcc22184390cde0a2434b86a511de1b7c2eb87ef0bc208cc08b828704d2097c1f58bc103d605e418b8c1a963f0a6460f8beb11761f4c4d7866f05121dd43b685d70fde1acc35288ef04662402543ca870bc1169604a83f507ba0f6c2d2837b047e041422d843101b1271660487c88b4b0254179cc1301b9085e014851d146e0d341838c26800b001441881030ffe0a6444685c5110626bc3b688ef117628143e3809105121f8c4ca88ed110d001610b800500ba0b462e28832800b085c00289ab0c2e1474014841513560e341a689750b4a2e7a002c217117602d416882990b8a10fc02e80a30bc61e1c421886710aa1a2c3ad87610ec61d94234869f12521b9c38685f10e3a2c7c3e482890502170c3f28055112a08cc1568567167209a45f28759138a152c1798373037a001430d4b1f887e178c3ad89290be21d9438687670d6601744218787028e0b3c24b81e90eb2159c39742d1820601742e28800842f22ec0818615107a017461582d11016226421f85e30eb624a414c85f100521d943868b77152e1d9c3598b1f028e0b3c24b81e90f22308c6128216963f0a64014843f0bc61d9c3598c2918461fbc3e98c2501222c7c1674c2b80ba254c168c43f0bc61d943868b770eb624a454b87670d66202c14c85f105a207246148147059e125c0f48791042d30a614487d285a310fc2f1875b12520a642f8855b0be61d843738aaf0eca1c343b386b305a2051c16784970f22217c3f7820700be08441c98395116a2ce42da850511610b4621f85e30eb624a414c85f308c61d943868b77152e1a7c3c8885f0fde1f4c38e82810bae08cc134826b03760b42560cb4f0ec10b465608be4814710fc2f187650e1a))) (q (q (ReplayFast.packedGroup 6 0x184e0a0807f0c26243a381c8050ff2200438187b88e0b104c5db470385ee207235bc1390d6d1a6e134817982f2066a084c7cd0512042208ac75b0ece24a435985f10be60b2c1668565022a08540a8465995660a644ed8b97059a178c5d2821502722d1a313c7cf031e0a24565823a8c27196406345418292007c52345318282169a25fc7cd050204264de823e814723c4487402d905e0662007c031030a00740078a5e802300b413180111016028c45a8109031a143c120807b0ba6135c26c88990a660bc44e442c5831a090403d808b0fa62e3c128c5d311310426008802d04c6202c2e88011115604244b78011021209443f7429d85021bf2128c02d002222c44ca875b12521d8438b85470976098c405887b0f22213411f82410302133417d83010ba622641de8a250ce21f4c14085d7052608dc2f885f30c4e159c23586d2821300b400882631016174c44c83bd144a062a051c02d0022098c4058003090e0944536818d048201ec11e887b0f22028c2f0875b0ece1d84494866b0dce2a443ab8a8f055a175c14e82c5162e0a043f787d3089603ec0808a63085a00bc38140a38a861fbc04580a302110946008802d04c6202c455854114d904262eb81090fa500461608011005907e627e869a83ef14f417b85e10ec21b9c38b87188213243c149894a815f07e42da408581721ec2016c02d015e07dc128870500060f14042871112a200a42088108810b000c042885f08221424014893d0fa6243c3b386b316ba04cc44082cf033e1d1a042c80b1156137400182f7097e14c43e9815f01221e7c06b80ab0006202c45582f7097e22d429887d309ba1e7c49e80250a0a0c9418f8899077a184c0d2808509e615c4026479f9156213400183fb11320ef4309818103121fbc4ca85470eb61d9c3b08ae912521a1c38b8b4f0be2133422484bd0c6e2b1c0f781d48c270244455884d039e08ec3f78281132a2ba42eb875b0ec208cc34f89290dce197c13485f1078e12f40f784490c6d14c640e85cf113112fe455887b0f22213416080030bd615f429e86130a6215944cc879f030e1f4c0af8091039e08ec3f782810422175c5c189ef07262c4a0c3c4fd0a7a0bdc487844b0ec21a6c3738717098a16e425f83cd0106061c30f8bdd16391e7e4cc82f707f61e7c44c88230fa5266627e81810d35208e43d8791109a073c3f78211104524f60af809101b904260cf888102120372388c18d0a021caa382c5c303ed14c65bf85f084a3170c3d941f7815e00b412887051162244c49e885f0052000c2088711115622d425d851b0d32266c29883230fde0bc44ca85470eb61d844948717099a060461081b703ee24cc44080ad01b524f600188ab05ee25943f78189039e1f4c487875b125217cc22f879f103a036444c481d877a1a723cfc3fb0d3a0ef444c47118e22217c014881d12a2063428a89988e2320740c684fb127a1d5c2a1876d11de243c3e981cf0fdd1c16128802d000627d420983c505821c140ee823110b6207442e42318a3a00a41c6897483bb27d4209818d0a261b7c4ee84d7071a00a44a881f712ba0d340ee83b104611c1600189f5078a0c942e2879f0dbe1c1445788a705ee2124439878d077a0b0434e87110f9e208c5f78997851208fa382c3c5064a1b7c4cb800313ea22a417b83bd0d3a25943828abd1359265e19283c50dbe20724b2c9950a8e242e3b087170e8120763ab876d11de1504179c90f119a0bca3cfc32513ea0f1444a879f0dbf0634289872a84a302bc01687990f5e1ecc05c80510f621e8427d85c50f520c5c3ab8b7d0ee6094436f8a5a8fef009406e47d984222d223cfc8930a82225a3cdc44911a502be05787588efb171c45847598b8e29b2388c07b01222e3c3e7470591521f4417b869d88962b34487469b85ee14f457f8ac28587051410782ce815f171c1618003015e099234cc51b12c9099642f841100522e42057c2c31226171c1618245005a000c45582650d3a02bc48789950d171f4c3f7835985122c32057c87b109a137419283210eb61d8449487170be617c43a0845f0ace1514057835908d62262057c3fb015d150627b854085e71f3417987e885d70bac17784e28cc70ef437545418a7a24f2233c04d040a16d2161c2c30f650f2e3cb8add0f290b0e122802d0172014413287b10f421a642e187af0f461e7c27d8757127a1db42a0853511de1b840ecc43b0bc505f627c83ca8213067c44089fc805b076416182990006119c33187f30efa1fec3fb8911030206344028087132a151c3b386850d0e00b40ea817d0f720a040af810882fb0a7414d844b006200cc0178a7f0c3e12fc0df817d12820efc3a4466388ce0764161829d05360a6414986630b8e06042eb82650cde1e4443d87d3031a1a6c4558647005e26e2331c91108cd18e621780e688cf0a643cc836b8b8e1eca0ecc299052607641b584670fe609fc3eb44678526119c4cb87d888cf09fc1b6c5c70fdd0dae3cd827f0f2d076645d829316aa1e6a08bc6a111de2a1a001c0030bd60b0400287ab06d60db4233890b01e6045c3f381d90d5623bc4ca889d031a2eaa0ecc5eb0582000c1b580050f560db4233890b0502207407981170fce21143c4886b05962a6c104820f0c521c145d58181031a22744ca85470eb61d9c3b089290d0e1c5c2f985f103b2) (ReplayFast.packedGroup 6 0x35a088c1850c3d03fe119868d0d3e24a455582690be207cc294855f0ad619f439c40f781fe175c0608265101608cc43d87910f66000c24380110c4e03dc09b868b122622ac2a38b0f132a2dac1078209022e1d6c0a886ab0d3e044209bc233002200342d3890f026e05143ad87670d1a1a7c49486b3155609a42f889db03ca1d3a07bc0c104ca202c3d980030c4e092c3e9868b01ee0bf207fc0c104ca202c3138267018221ec42687910f66105c26e81770006121c008800d0b4e112c4878137028a1d6c3b3876112521acc33586e70be217cc4ed81e90c8e010432187010cc21cdc2b583570a4e11cc1de87491612039c04183cd001203fa20bc0c10f6622c40bb824b818221ec42687910f66000c00885a70896243c09b81450eb61d8434689290dce17c42f982ad0ace117c125889907f6036217ec41710bd092e32183bd04960bf446942658ba2030412880c111621ecc00185f504ca1a2c20bc965082d17d606085f50f6518de2a284c48c4f0a4c2eb80c10f6605dc060829910161ecc2e988990beb000c1de82650d3a0bdc20b455f84661a6c555446f925208d608d85f282eb17d4237811f04b2097411a85f10eae157c0ba40c5877a03121b0c20906c1063e0c78b2c801f01f400744cb89f2132a125cc1d0495003e17c800e8b1313ec5bd4231882a08c22c3c2a312410bbe17786ae89c3009c4bc43cb82ca27c21cec28316dd0d663078a8c81ef104407b40a1818222d4006c011001a0284298829b01821fbc56e87d286771d5c25d8b788143003414c8293018200442eb880b01421f4c14085d1116200b44ae88aa822b1f4c14087ef03162dba050c141121e1d9c35982d304222b02006c0c10022000c243800d0142045214dc21113d6233208ac79110f61ecc08a829b119a1fba14dc3590fa505de33787d281430304008844b121e23d43ad8767028a04dc34689290d662a5c3ab85f10596159410887910f661fbc317864f0cf21d6440580a10bae271c555823313ce066c0bd874881ef00a449e400d85360a6414980c1002221343c8887b0f66175c40585d311320ef445d827f05021fbc3e98211119a150c225876712721a1c5ee844b0d3a29dc00680f70c3e1a140bb81d6830f11242a285de8183000c06082f30676061c06080110b8e0e7414c82c10b8622bc29886270fd62fbc2a1879a86770f1400180c1030e0b040ee86be830f0304001818705e7182c3648724830f171400180c10b8e00441798187077a0f2c06085130022063419d88090a62027c3e884d7149614cc02a85e1097f27644e3433b81820634289833a8797171c14c87f3031a289451c87b885e7171c1e282c105e60a6428983c5058206340ee87b106771d5c26b8b330ed90bce0ee8798842b144c0c68066839f13ec18b8b7c830f1e1c44b88671086200414c87570eea1db435988ef0cb1030600180c113ea061c3d688470f16170c2e385c50d92229c402889300b621620c3c0c1039e171c0c3420d8532004410686a90d561a3449488ef170209742f8873b089218da106c29913b60b3436e8710830f061c00885c30e5e21cc3c68807077a28943e781f715ba1faa0fbc5470cfe04e45b541cf8182171c2e284bb030e146400189f500221b240e7853103ee08343e08855077a19cc1198bd8841b13e44b2820d0e4e2f440c08a2a841b1f9456e87c883ef1fe4381896515ba1f5a0e7c2990fe61fe458b89650fad061e00189f50b86171436487af0f521e841de82f712ca1a741e541758dc219dc0cd4135827204d2016c4f70ac214f42f08ba105b22bec3ad8215041a0e0c473892914f617c400a8175053200b2084c679033103060088187018222a40e78055052614c408487d1157a26a20e7c8a9162e1fb4084c9950eb61a3437789290212170c4574109802217142e388971012027c14c825d14b613842f840c1830e00440e7805501822074149853105821d7c0848bec81830bcc02a8293002214c450b875b0ece1d8434689290d661b0c2f882cb059a161c2c48207097e062406081f70a3a170c0d785c703222aac40341f783122b143e040c185ee07dc060833a897f0b042e18bee85e71e7c02a41cf85822c5c0e787e917da23343b386b305a6050425f41cf962e0b040e785c30b8e2fbc403853d1635073e58b8a4b0b8a13dc2b082c105b221b45f882490f6d061e0088003078a1c6402a8293030e1e3c43b88a90f62104c11885c310ba22bc4b287ed0312073c3e8890f08961d6c3b388f512521acc0a28137055a232c165418785e6061c40ec5c3114d061e17982930022000c24383c50d7e104c11885c310b621cc3c688490eb214f43cd85e1041a061c08a42f395221db4477879f05e61eb23cfca910eda1d1e4778a168e330f1458b8719081e08c42e187b10f5a1e5c3cf87ae8e332c5c38c866f0b861d1c42e88a9115e25943f6474785821d1c4538bef0a7a1d643cd47478e8e21643ef879f84220b623a3c7470f9a25943db479b9636201a3a3c56109f61d1c43687e88e8f243c29e890a8e331e843d6879712ca1afa0fdc35f03f51c460a488ca8cff027c14c8b0f132a1b74107875b0c5e1a3433c8a1f04ba08d40cd405b853200445d886f90de2247435988ef0ede0b2c16685e10bc617cc2f882ad00b6148c3cd41c38c3e187433f826d03de070a31bc1f30c6d)) (q (ReplayFast.packedGroup 6 0x1a3449488ef0be61784143854b0c461c04045847304862a9c1b5413991f20b3416581390292082432386290e0203dc23989a6830f108c57485db05e2154c26d41458fa60fbc49d405b80ce04244058299010a098c001885f11320c7c0c6805b111a061c3f781450d520b340a089910fa5051612584430289061e446808510f6213414c8263169a063414d88b50a1e29bc0a286a90eb60b342f085e3050e0504299854b089e136c211830c828b092c0ee83171161016e042884d0532098c0c687910142016c28788b103ba13fc3ad8668822b063451c410980ce000c162888d125e000a081c067183e178c451843507de196a07bc54b0a761b4a011c43b077e29da001c067010a22ac01188a3029a03dc40582630532043c60f80030fde1f4c264888c81ef174c03380f70bae0a4c042885f0046228c05a8899083e241429287d3111a025c19b402380ce22ac43d884d010a121c08485d70526008c44681870206202c11981c3143e22641f781450229070e149868f0d1a1a4435088ef0d521dbc135873b0bc2178c54485f3085a21d2081c5d300ce22640c388ab090e04242eb8023111a0a4c42f884d058203fc49387ef0516151c4ca829b161e115c04b875b0ec20904494871707be06042f981030be1061e03388ab0582021408485d70526121c011888d04c6202c2e980ff0fde151c4ca87610e2e249c1458457012e0f7c1788241030213342dd87670d0e1d6c494869f113221ec3c88187028204e40a482c70be607542358980830f019c45584870212175c011888d124e0a4c42f884d0582226407f87ef0516151c4ca8b1d08ae025c3ad87670ec2090449486b30e2e0f7c0c085f30be20b3c081c2f10622133413b846b06ce12f456340ff831224b2011c0670526217c43d8791109a021400682f712b22ba4081880b04c6070c01181390292061c58d89db0a8a14dc354894112520ab407f4187801a0a4c1ab80ff0eb626540c3873b1196188c0f2870108e6161a011c23305262dac16685450045070e13182f715d225640068293013e016c0e181f715360832081c5d302050d5e00684bb09f2259446582ad124a1232081c0670022217c04282f712b22ba4149887b0f22213444c81c315360b3416581490eb2003427c8965062e232c2b481e50205070e1de86a90d561a7c49488d911de2b242f985f112e6265423880810385045649d86a915121f4a084c06710be03dc4058487115604243f7818904fe04544b4888c822b202c14c808504c60452084c299010a098c43d8791132a043c14d8b0f0eb6050409c8149041224a43e980410c8e17cc2f882810e6e1c0408481f70ad60d5c2394109932a1d8438b854712ca09dc4468181120d03de03388ab0212174c07b41158a62045207bc24500ce217c43d884d11322c5c3f78547132a1d6c3b088e712521c5c2f985f108d61d6425d84f9055a1bcc13b8567098a060c17a80f68213019c42f82510ba222c427c84bb062e2c5c3f789950eb6239c0848868874f0a0448342658c661b5c1d3406784ca24bc033424b813e1a34377824a88730b0406142658dbe019a0c7c5c701821ffa0a2c9290d1a2cac4e34067828a1714449808500ce063c44e8465016a24143e68a0f0502175c1498a0b0172170c2c5424b9786287a0c7c4050b86229c42c83e7115213ec0c788790fd105162e285c700ce02140a2824b0582021406181e90a7a170c4038b27113d092e16080c3080a0f9c2e188af0f1a21cc44a88070a7a07dc5b587eb028206244c887ce828b0214016814503d30b0404280c303d2092c516814d1352224440182811576027c2eb84bf1329092e21c82c10186092c5a6826488730a643f987b9082f0a04507426590061f2c0878abb1351092e40087c9021e025c4cb87e483d30b04061814104ca14640f4890510060a64087809f17321f9c00c899a83d320044488299183d05160168405028a0f9c42e4145880a00b40a28141080a0f9c1254145805a0b0406183e7097613e40a281e9112e2024425878f003a007c04f831705322dac5e882cd0a8a14dc0ca81970d521bbc236436b8502175a0c7c08f031d0bf605a80b884cb2284482889684bb023c19b424b92761f420f4c809112e0a6404f8b98828b0e241c3886716621fea033c085028a030428c80b50172214c44385c30b8e171444487ff110612ec27c8bd10322019c0c081890fc6151c34441458182051209bc5c3026d077604f868d0e96306412e415188a227da084c5ed09c5040e27485f081ef04243664085810a03dc0a8888d0206202c14c809511da17ac1608005080e02541ed84351156073c06e85e3026612a4253875b0ece24a435985f1059e156c10381dd116a18542d984f50a0a219429984bb1689077658e896f0fdd054604282c102a2103404a838d0871073e0148b2c831f063c12041778e0a1b24596415181ee02142f582c1000a27d40ee81458b86222c4438137805a2222042c10301ee1e9c3d981450f320a640a887b1010a0f9c2e287ab0f5226bc3ba876d0d6623bc55081370f2905462e187af005a1eb40c685130b8a05b43d480670f4206440e741458f320a6420287ab07e61ea44d78a050eda1e544778137812e08fc1448797132a04da081c0f70bd60b041b585c7111a30542038102826f23b43d64017802e00542734117810e) (ReplayFast.packedGroup 6 0x5ea0e9c8f70bc105ee051800310f621343c887d310160a0414485d70fde08cc47c81c3077a2b9450f868f0d422364134826b038206f4216811b02f5063e4d487d282f711d437f8b731539015e02b815282eb0efc1e4413993f204de59e8662823b2dcc58481750cd900d643380348147028c087c0030959028e05185d7051e043c08cc0030119043e2e6880a80b724cc02d40a3851a028c001887f070e0e142e58867053a1f0c03f844b167d00d642187871281001e0eb81d5000e00d2051c28d0146000c0a0817a8147000c14680a3018205ec12485cd0271030613184391015028e0c7807f08962e340c780a3021e079c107818f0896099c00180c1023204dc08e86128233079c225807f0ece19ac07d81010232074c321865d0c722ae20e1c5cb113105ee0bd891a831f000c0bd828d04ea01d40bd823e830f1bf43e9413783b204dc2a585e882f70a043ea85c10fa505d60bd825a8273226c2e288b8826f083c1438755026e0d842e08790826f1704426410f80062c5c3f885c10fdd028e05182d281831e4c2e58786810b08dc0de826880b7009c038402d84ae09640cb81950ccd000e02d8003022a00244558009010a00b4451814d00b6030440582630532043c60f87ef09921f4a060c1370012030209bc009005a228c4ca875b125204dc4d78250826f002401688a300b60a4c2eb84170fa62414128402d805a000c08a805a826b100c2868961117a153c0a841158a2a06344c340e784fe249a016c009115600b4060c7ef01fe016a016c02d0012000c02d8403010a26543ad89290182202c14c810f053617cc0998141116a117c3e983af0961030600489950ec21c5c2a3805b0006100c49385d1116212ec4968181047224fc266402d80b6002401680ff0fdd00b602d8003080624ec49382c103920a2c004808500b6249c4ca87610e2e1d9c33586b30eb624a42a3802d0006100c13384170fa6050416182cf041224b40c0823907b60f7421a815105e2148426680c10b9e12ec45840c190f61e4442688990be611ac23886290c86197407380fd00661b4a016c009010a098c405805b124e000c20182930ba2174c2eb88b1064609fc25d802d0fde22d42a38995075e146c3b083450e2e0bc45b684cc80b7016c004888d0012030404280110a620cfc3e940c18012003445a8003010a0a4c14c85d7101614340c681150fa6174c26b88990a662f3202dc009111a22ac02d80c082071a94134405b82060f8c004888d115602142e788b10976004429887d31496175c02d8add0fdd016e008800910f61e444268085132a2c3c10487670d660b3409c813508760efc02d410380120a642e9880a818300240088899077a021443d8791109a28943e989a905020a242eb87ef0526265458782090eb61d9c3b0820f0d3e24a435986e70be60b3454d846b026a18a432e80e5077a09b413881c116e60dba02dca770e9208dc5b940098b8a170c004805b124d00260608009111100de23281028013171c06087ff1106000c04280b500a200245a880368013030402d80030d92002411e802d031a221a030c30706c9016e2e2800300c2042400180610b8e0f1404280b500a204dc02d817503d2061a0bac003010a02d4028805b11222114435889d1006027c0ba8b1705021f9c516810e80c3000c04280b500a2171402d80850182220c44280610bae0a0448287c6830f17ac50a8b4d112505d62eb82330386271a09bc0030bd6016c160857d0c2e04dc2e28085016a0144006894d0812063c4428b51110504de001851d0bd6016c160857d0c2e04dc20485dc826f003409b888682570ebc270812a828b13dc19d405b828a000c207805b061605b411c83dc821306340b6405b810a000c364810902ea175c149818703ca2af454486a90d1a171c2e2880900b6225a0f2c1750bae0424001840f010a170c49d81e515121f3401687ce83cb1aa4355892911de2a4450b88a6830f05d4001840f0582072449d828a82eb000c36481090502061c0ba87cd0fa2151c1088b1b03bb171c3dc418784fe021400186c9021205040c387e90fda14f45b58a84830f000c3648109030e22a40878c02830f042410882d30d521aac49488ef0b8e170c2f58995142a1d5c4534145810a000c36481450bae0a4c08480c11116171c3ff82330b8a170c4418889159e287a0a4c7470d5505160a2814902eb0a0413f87b682930514084808504fe1f8c0c782990a6105160a2828101821f1a0a2c145021202140a085c701821ffc14c82cd0d5224a417987ff0532222c3ab85c3111105160848085031e03044438281021e05043e341098006021405a805080c30a4c030410396c2294c5ab40a1924e2232033c09714ad01863b48a5480b708cc50f403781822212004c0c11115000e033810910160a64001808504c6016c05087ef029222341f181450d5224a42f885f30d5a1b0c35588ef0d1a1ac4261885f10f61e4442685e10bc6148c1b884250a9a186436686e10aca05d43ab858311fe15fc2c0863d0d7604d400f8061063a040c19a8009006d0526042853115f21f4a050c0670212202c14c8003010a098c02d83e3014222340a286ab11de063414d85e1116a14cc28784d6828b021455282cd114605040a240a18142143c0428263053214c43e988f910f61e44426818d14de061c09c86a90d56))))) (q (q (q (ReplayFast.packedGroup 6 0x85e20685c307c60c8c60885c3081a171c10b42a7878220943d28636854b0b045df888b135608ac28c89f5054a0de42da83b7008a0a9c03742a98de623a413b42a78b860d6a152c9ab0a3227d44428ba90ab61704441888f0be21db4477888f0a32214c2e18889102a13e444385e103f614cc46b429d86f230042da82e5057e0eda14dc9ab02971034608405780ae12b2073c0e702950a4e22585df0eca01fc31883ce829717144198293105620ec28c85dd029605dc39285c70b861e7405c808d048220dc3fa88390302027c18b87271062101441a8465046a1be437786970e0e271c4078a4b17261ef2149c83b0a3217743c0882d10521b244ce8409106a1e7405c8831104e171c04087f48297039c41d814b1056145c14985dc85331c2c4914293829620ac1fe8833082a1e742e387f5081220c4207883500f60a4c37186ef14f211944134293877a28ca0a5c14b0b8e07960bb80c30f39052e04781e5052607940a58837064a039c41d850b15ea17720a5c5c703ca20d403d87f502ee1e742e288330296027c41880970f7a213c32986ef0b8602345b8883884db027c377824b156227a41f541e585a209b441881e5106e01ec2e3814a84db20ec20283e683cb0bcc41d414b82ee1e743fa89f90dc61bbc5d885c3107104360f281c281cf0434073814b02ee20c43ce823f051204720a5c17701ce20c43ce808b023b09b43de40e782ee1e742e3810d15e21af40738299101d020621f8465077a00dc04f862d14f20aac154814b0df21bc4321869711b228cc040811c838b0a043de410d85361f6c57886bd021a20dc53389950eca1c340bb879d088e050c49182d0821b24bc41d850b15c205dc3ce829b106209b43de8281011607144dd80e9021a1164534837b09a90a6e40785c70d7a2bc40bb879d05330b443fa80c315a90a1e35e805d15e109fe59185e682ef0a1c4188095081a0a4c13f8177107509fe14c827f106d0a661438b9b106109fe1498287106214f413f428792260a1c149c5c100090a1e1e285c51066170c41c85c1107e20dc4fa883b0b1208c4415427f8b8620e420985e10ec21c5c04a824107ba06041788b9b12ce20da138c5430bd109b62258a3f03ae0b4441e425b8d721b6a124c3b30b6908d623283ea841b0a9c11a826a83df151c4c641e7828e0b4a0e1c07f109d06c6001888f01461ed20d4c2a504d207bc2f8418786ba0d8c2ac417b814e263a0b9c98313f1054603b80d48293025420380dc826b063428781b682570e5c1cf8b6282370a5c35a40f9852a08241654057841a015a07ac8ef1499015e02b80a301fe2232076c08f1479015e2e685eb011a015a033c88507e6224202bc0670fde1f4c07688ab00ae0504108814905a5015e07c880b00ce1fbc07688ab01ea1f4c2a384470bd21d9c35981411272082443d8b210c6a213408d81c3013e213c065807d00ad046e25d8547088e17a43b087170ece18d40a089390412083c27c8277001e02ec2628183065e199c06540f5901603d407cc5c9116103d63e980f50bd62afc45188b50146223416080b509ba03e442f83af0806172c191812b0d320d1422883d703521b2a07cc4bb03ce151c0a084f9001e070c07c84f917a2064418b824b0ca61aa438980cb059209dc00c86f681eb22d4282851b1162217c0e184f517a206540cb83170976003c07c80a303ce22342a38141109a21ec3c8824b0ca6199435487130eb6031c06582c904ee131403d801f03a20bc430d864301ea046c4e180fc81eb0c5c1f586f9024603d42f340f983ce17ac55f8141109a21ec3c8828d052a0a5c0e1831717a2065446f801f0196194c3778ab113ae0faa076c067014622343f787d31016213443d8791031a03e429985430a76152c45a80ed0a1e29bc22384db061a108c479817281f31fbc0a0880b01462234426887b0f2204d410882d30d5623bc2f481e703a60a5414b811510be050416986ad0cae1aac34086a90d1a291c0638541003a03e43218b090c3616c40ed4135831a0504405887b116a143c07684470bd21d9c359863515420b4c5908295040e02ec2e585c9113222c404f884f019601f400c81b10322015c1988bd081db22d42f588a3157e028c446813510be06342878a6f02a2202c0f385c91162172c26b84d911320c3418b84790866037c07685d7051e08cc1358b19143d03b623c80ed02f6234448685fc82f724cc2ad85730b3a013425a8065036206440c383e90b7a16e40bd825a830f1be437a86970da2096c2dd84ea80cf17342e080670fde202c051888d029a121c05a81870bae0a3c119814d059a1aa4346869f04d6037c051888d012e236c03c4187812e03cc1608281074e06340c380e900f222ac146810d0a8e0b3421a8b8680cf083403341f78a8e08cc27c84bb04b21a3c350871511de19b413484c50bce109c0e081bd0f49019e40587ef00ce175c119828f03ce0964347868d0d4223bc354890080cf028c451888d08ae07dc099828100cd07de52585d703ee08362f5808c83ef028c446880b11460a3c1198457059a1aa43468097143e22641f783da83d308442a1858e83cf027c0e140a38006028c08c88b883cb195446c81d780fe2422051c1d7014507662998a2682f71a4c27540a382f6050405185a682f705ec0ebc5cd0181075621e85a482f7000c046818f0b9a) (q (ReplayFast.packedGroup 6 0x12239c49b000911c623f800488db1204002446b88f20012233c47d00090eae1d5800488ab115400243a98752001222cc6050009115e22b800482bf057c002444f89320012221c611000910f625180048877182c0024407880e0012209c413000910e63078004885b182400243f987f20012202c4050009058e0b18004884b1804002440388060012207c40f00090e0e1c3838907062c1220bc417000a1bbc48e87070ede2a7c54b814d10fe180c416441790f6180430783f390fe000c41643cd897613e41e5c3850712138a1d1c4970926017c47142a585ee0f342dc82c6800b0014451429d84420a0c16f426d8506249a12dc51b139d082e178895883ef0da4181825b074504fe119865e815305943fb406784f60a9202ac22b05490036054808712f60f2c5e482b314860352002c00d0f5622ec00687ab12220bf40c6889d1516063444e80050a8e06243f34005801a1eac02a85c51122228417e821710ae0c5c27c84bb0302131c38988e709c6156c603800d0f56228402a8217048a170428c800504f608ac14e40558d7a2c2c20b400d85fa003444e8055110a028c41a8bd30f960634442851309ae14cc2e28bcd1121003602a8885014620d45e987cb0b8a22440eb86e911ba003414186d8801b20d411e818117b6228435e85c70019015605a83c5125e227417e84250812019c42b83f3124e20d413d8285050601543e587e70416301c25d84f9001e0c5c3c4884510d6027c320861f03ee0a8c15088a51346007c09f826d0ca6032a105c0b90b82228410588a4884b0bf4497889d0b822294212820b8ac214f400188350f1221ac493827b05060b642f08ba100aa1f9c109820b0eb6060c473892914f61d5c3988a8f0332048424a44258b82229400188a10d7a134a20bc00311490f561ea824087e7000c2e088a487cf0d7419d429b810a0a6a1e8c2b305c90f2618b8a5b17121d021e0c08f0d4d0efe45a80b70f610e9e2348a9909250e5e2de8a2685a310fc27e82f70a7a286c16841c389ba070a00dc4dd0035003626e800c8723137424241fb89ba27120cfc4dd03f500060cf800086f713bc00043718ae200021b7c57700010dae278800086cf172400043618b9e00021aec50500010d6e280800086b3141c00043578a1200021a0c503000107f626e81fc867713cc00043358ade0002191c4ed00010c8626e8322863b13742bd431589ba147a17fc4dd06410bf62e1800085b713742ea42d1887e0e42166c22b0a1e16da0bac43b02e9089611482ae838708142bd41a187a20f5c06e416f85ce0b8411282ae82930b84173822f055d006e28d822b05be0b9c00d8bfb0369006e09480650686119a006c22b0a32177453882df001a04a448182af009a08041028c050b6a0d0c14e400d808a010c03281a11809002620685dc800300041668838800300040e188b2800305bc00488af001a0a0c3f582850f9e09ec410877d100e0a8c000889f16ea0ab2000c77d100e003413d8821003605bc14187eb001222bc14287cf10e621243c680011112101c0a488b080030a8c2a1823308960ef4487874915ce27bc513875b08d6020c34f8269010a070400088cf05f613020a4c169029202541ac804184820f7426883411659006e00687af038622cc3be880704f62084151816f050a1f3c00d889f088e11940a189488037003414287cf04f6208414187eb001222bc2a1816f0f5e2f3444481c3116622c430784050bba1df440382a30a861ebc458809f046621cc424878d0bc227bc3ad876308d611c4346869f1252287c59b8269010a06a40cd81c10cee19ec2898051066e1b8430d8041114e216c03d8033030a0bfc00d862483871704458416f912a1714458400982de227c30880090f5e15f4006827b10420a0c3f582850f9e1df440388b10e0a085c2e08359114e216c45984f5054602dc0b9c44b150105be00487af001a09ec41082830fd61df440388b10c1a1cbc0b7840d11120174046416f8bba023428582a3173a229a004c8b1001a0a143e7877d100e0bf430685190bba17140048a930812227c0e18888801b0cec0b788af11620034397889f11921fac11e823f030201ec49388891526216c0b9875082df05bc458800d113e1b2442d872f11921fac3be82f70a8e170411e823f030201ec4fc86e911ba133c27a82d0801b23243f588b1001a0a3416d85c111650b6e5ce872c82df249c444400d924e222419a88bb0f5e003416d804b0436056c3e788b10b8205ba006c8bb0f5e249c444833505be003418a887d0f9e22c4301816f9166171418e400d85be22ec4938889066a26a4023804502de003445841c3890e225454186e503850cfe070826a866b249c19a433b92ba229a19ac88905c222c40068603113e22cc02e872c86630b9c17082b500950c7644a889f1506050c22082998dce0a62006c6010c1e182c4598839001a22ba179c26b122e1782168c2d117ad0b3608c88b0801315f42ec808d0b82171c3978009100e039c168889f05e60b342068bf6859b15f400482cd01cd0bce11581b5034227341008c0105c90b461ac8942859b08ac3d780b9005600dc0328a10858f14f427e84c4858b13f4161c0e710790afe0e08816855b111c13842a585ce0b7c0b282ae853709ac13480e10e85085e28b899c816f0b04152829b0c1a2b8410b85c5016d) (ReplayFast.packedGroup 6 0x2bbc5d187d285af106c4ba42618886105c17240438766010a11ec43d090a0b920c5c94b119902c62da85b70a5a070a039c443016101b627881a30eb213cc3d98073030206240c687ef1156174c25d889903162234577808f0fa6151c5d088b500da179c3b087650e2e1c34266827705e2217c1ee84030dda2e4a036c8ab15de1f4c21a844707b60f7c2218311080601b41be885f09f20dd20c5c4f100e6174c44c818d115606243f784f30f662f4c0e687d281632e8445a407389e2068c3ac84f3035a0904496888d0b9a22e43d9818b0ba602c4039889912f609841de81d7009a0a34371823d004e019403486ef12520b5c42f841d0dd626bc22f8004834713c411588b5009608843f784f30f66174c44c80b1034613fc4468543048214065e6818a89ff068c49640db8a36036a279c00d09e320f400185cd11710f46471892a81b700a420883d08107187c04180da89df038c070838289db174c2e6800d1066000c44d44eb82d2101c06e40bf897613e405f41fb83f61f52274c95311f6217a0bec85d111605f445444dd888e17a226ac089111913460b3815900990ec60b383b10009133e107820904a5125620183af092913262088a74898309ec4ae41c5898209ec0e244c1960e203a249ca31092512fe014840b01b912d611584b508860b7a25ac443096912c65e987b8870301c42db8381007105be21c816e8623023c32d83df08060c42036c44300d90dd62db85b306ba156c18b837504ed129e147823311c90d1e1c98581068d0afe28d83af069d099600089a0823f047c0f98264856b2234253888d056a1ffc15f818d0a261c942e289df06362674441808d0962206215ac5c7111902c615a80b104c111c60ad8471000912be027802c8953126c1bb8004857f223425482be895726fc49887568637147420785dc857f223444384af0fc6222c29f84ab111e12fc40c88cd0eb61d843b188e712521c5c17e84bb09ee15845d08baf14262a3c26282bf15f60614109832706d20c6c0fb44bf911622342518831110e277c0c084bd97420bf2024c2df05c2012402544b98052021c5d944b780960b9225ac2b302d60cc2259c0e3079507fe16f82e102b6012a0f1c2e703c3078c0f08063025207fa258c7a700a22b52257c4a3119220c2251c4a30957170444644a98036129e2e088310947000c4474479819e0b9a20bc15b02d601321e8c3af069908be1da800480db0ed423c83d08037146430684170946006c40c827b055e0524117806d0b69006e30685c51106171c3ff857d09460a3405b87a7013e105c2ee82fd0b82223c119822b017216bc2da89c70a660e4c34786910d421dbc2538a710036106423c44a78f0a0a0c142826b04d21f8c3e380e3037a07044d7840f10a61c9418b8887097613e41c386c08947105c30685c5110617742e387ff0b82223c2be84a510320a8c05b87a7013e08ac05c82e50b6a271c5b08478882f171444184170945129613d814905be012410f44a38c1a171c3ff85c1111e15f411582df05ca09ec0998819054602dc3d380b9013e271c34a869113e61dbc06589af0032056c0b589cd0099105e2ad860d0b8a220c2e387ff0bba170444782fd0afa0a340e180b70a5a1e9c04f822b017216dc20b88530e4a106418b8887076a12ec27c82af09c620643948697138d105e2be80b7017208ac3d3860d0b8a220c2e387ff0b82223c01b811a87e7110c57941ff83fe013208dc51b023509f649985b482df09f40b782df02d60aba1f5c09516590a6e30f8252806b00d414d4081806a0202153c035054d0f3601a8a7c81ef00d407b43cb806a233a132c03504c900b601a802c871300d435b42ef806a0bba062c03501890e1e01a87a485bb00d416e42a1806a0a821c2c03515450e0e01a894086ab00d43144353806a190a1a8c0350c65094e01a862e82a700d43334109806a054a06dc03511c102b62328a8e807f16ec12984e6806b00d443d403d87ee00a40b480db05ca02b4025403b876205ac002403586aa0d4c1a8803f007a00ec08485c5006904260848863077a0e1c1c483850ed60232084c87b07060d541a98351007e00f401d838707120424428808d05fa17140018867105a206c4ab83cd10ee2ab43068724821321ec08487a3012a10241c38389011a0f6c2f7843513c9042643d835506a60d4401f803d0076042443d82fd07e6219c43d8409070e0e1425287fb013e0fac37a84170da2128c27a83ca894b171c43d43f38b8a21ea1c1c38310f610e421283f2870724bc437887b080a128c26984f510ee14f41c1808c8947177443d43cb89760f2a250c18d14dd127e2288364890f126c036849882130424556411b875e16da05ec41102d21252040c0bd0101016e131811a8087010c02d42178c1a085a210c4870841106e243841a82e3121c0b8445b890e116a20fc487083d10662438418876f121c1db43bb890e0eea241c4870905001625b8004893b12d4002449b8966001224cc4af0009125625c800482cf059c002416b82d600120acc1590009056e0ad800488a7114c002448d89520012228c45100091216252800482d305a400243ef87de00121fdc3fb00090fde1fb8004882310440024481893e001223fc4a7000911f6250800488f312ac00243ad875a00121dac3b500090ec61d88004875f0ebc0024475893a))) (q (q (ReplayFast.packedGroup 6 0xa26087843905120a2e2e387f4851310e40bb828905160a74047816e853b243c5e7428b8872145c41f843b096a1d6c494875705f90a2608f824082df06c4418400982de00220f0c1e1001109b6136800883930a7400441878392061a143cb6f00110a0e4638008844b0e74004421984320022111c96b001100e60e48038844307242ac41e3844200220ebc1c9051506262a8800882fb088c004411f8312002205bc2890011019e1418008809309ec0338225009101664648008807f22d401f85c1096900fe01f80b7058217141438896807f02dc02c8bd30fa2112c3d8800d10120bf44d585c510ba1c9444b88a9077a0c5c25d82f709f20f1c37186ef11ce0fa401f865e80b302dc05a8bd30fa2075c02c88a90e4a0efc18d4059816e02d45e987d103ae0bf403f83c50f1e130c25d844b03c6171418d889710ba0ef4531817d02720c5c17b84f90dc61ba451d86ef11ce1b142a283e909c6016408f833283c7130c05b80b517a61f440eb82fd05820efc42e86830dd2237405f8741030214cc52c800912da0a7414181e2877f02dc160884b0f1e209c2e285c7112e020440440b789ce02dc3f085d6816f300c0468bd30fa208cc27385c5112e0a8c1df80b70a4a287c0288be7080a0972292c2a30b8a225c348876f135e10e4202831b04b9148e209800506ef126c1bb83b883af22d43d880a3107610e40eb86e70ec2293228fcb170011075e3d881d70b8a225a0efc1df001109be259826e8a2f0a3c4d8450982d20fce1f980088a0f2f24172450580061e721f2c5bf07c90d6610983588a07023c524800881ff03fc00445018aaa0022215c3af085513fe0e2823e89e30a8c2fb44e78036222a25ac8b70006039a1a6c8ad0613000c41b40bd875e02f2183c7a90146220a0b2c5c5011a000c41940a98a3a105451b802906120d341dd816513fa02a2044c4090a3a28dc0148307069a0eec04480a8826f14f409b44a5814a1e9c306851904560bf42e384d30b8a10243d487a10e4a1eb427c88150ab6123e2da837900df0edc0378045166911be02e87a8885f05dc3ce442b89a20012214c233054609a2213c43f1709106e21f85de844f089c0044123972e048c35443c3888e051c49c43858c360e121d9c60d10e1086e21c821a833309440cc41dd8f9a1f4c0ee84390b8a1f2418d87c105fa162404641dd8f9a1f4c0ee85c10fa9077650b875b12520ecc15181dc876726bc59740c589760bdc17d80c480431b143688020873f10ac213848e83eb118c2f741f1827a053c1a9403783ea07c2010c037004218ec33d438184d60214259437d8426274a1b6c06d10150d661cf8596866305a415542d780021d72155c087099104ee244858c813704ec155809a8553111c50c42a784f6012214ac5b9054d048e473868d1182065c14a88c28137026c237846902450a6e04a84be84ff02ac06b42518cf2094a00ec01d0535086e0b182e683e7110c17082df02b6087a0d1c443023504361f783d8806f138c27381f3033100263f780370012180c1284009806e0aa40d1830f05ae043400482a90286111c3f787f10eca1c3449185c50fc9043652682a8806f04343f682a9001202d43f7821b0fca09fc2e380b90fb61f5c0468ad5006e175c14684a4843717143f74137926a22fa086c1370fbe09fc3ed8009016a1fbc28e80510bba10241fe87e30fca04343db8ab7055200243ee877b130a086c5a187d7120602043f8410d855200243f7810d150904de3f783250afa0aa417e813701190aa63f7825108720cc42ee82a90a3a1f7a154c7ef04a210e419885dd09ea0aa4004851306b21fa429e84bb0b8e171404687d70fca15843a683170e3e2cc4390839308be23bc325849886631fbc207825108721c943f783f90fca10143f1840f0fbe0aa400487e90a7a0db43eb809f07920bf216bcab715c50aa63f7825108721fb415487e505670fe426942a98fda1fbc12884390a320c6c3ef82a905fa1fbc12884390bba10143f1800917622a12154c7ef0a32094421c85dd080a1f8c00486f111b2075c3db8163156e29c2128c27f0fb5069e2ae8b02801300243cb41a3834e1fba004c7ef04a20aa43f780090a261fa425d851d0a321fb427a80030ac21f6c09b81690872068c3f18c170a7a25dc0a282071421068e2098c10826f17145fa40098fde068c15482d704fe1f6c2e087f1026e1f8c004840d0b8a0e3430687e505661fb423280290a7a158427b8b0507260d3209bc5c10fe2130c21f83310fda085c30687df182e2ea43f283bd08ca04dc1e34331887e0b4429e8b290fbe177c0c880290ec206cc38b8bfe85af244c3f442b38c1a180c5fa87f085530bf43f741a38fde104c2ee84250872068a13fc7ef000609462e087f0834f17fc30681a38fe2000c3ed419d813e0f0a01ac031005e08cc01a4103820609ac214842f04fd040e351869f0ce21d6c21385e680e7159c0e081030c9901b63ac81a309e201b40ce82a9082e09440c08189034a069c0c688ab00e62e841728331116a0acc14283b50701094627882a909e61ecc16b825086eb13e40b942d7925a22341de82d7050a28943e942d7925a22344ae84b504762bdc28042a98b9a22e403684f10eb213cc2e9889908ca0aa449685e511190aa63d98899064206440c08189034a069c0c687ef1156151c154885f05ae) (ReplayFast.packedGroup 6 0x2c056838d015102b61e2823080d3002c01f82fd095a02b400a8561023217140018837001610e44ad885911260ef418b876b08be01a2012c02516b904662568003023205da034c523000a01a45ae40ad85fa12b400a85c5001600fc00580ad026e0ce2056c43f10ba215423083bd08ca02b4373891d14661dcc4e8807b0e1a02642494139895a000c0bb41198872253200ac4ad0016005420a840d0802104c429888b17d6255c17e404192fe002200ac4ad000605dc00a84390bba0ad404a804109d50226005803e802b002c08c8139007e12b400182fd0112177400a8513106d04e615a811980160c3c08c87c50bad0466256800302322efc005830f005a22ec00682fd050a1ffc2b080090e62111c4d282708233002c1878089801612b401f8119011204de2a1802c811317a417e800b007e1d6c3b189290daa02b45ca85c505fa002c190808910a9046621a8914802b158429e84bb09ee005426287130e2e24a43b0873f0bde04ec2ef4015827213dc25d853d0ac20bc417481190bbe2ca43ad87630eca005447389290daa1c3409b83a709c617bc3ab81f50b1a165418c848b0d76164a09cc4bb0a7a2e5439e871511de0b1c2ef82f1023310d422383e10127024c004410f88ae002207bc163001103962a18ab4801300243e940bf8a36092202ac44300aa07ca05ec3fb010e09fa05cc443017902961008b34801302e417e80bf0f9a002c3e881dd0f760294004853f011a10e418d87c1058217143e4874d0e421c543a080e48013078c00440a5858202fc00587d103ba02943e087cd05a203963e380d3838a249a052c2fd00161f4405f87cd0a7a147459785c10faa15840528afd040e1db43b887150da22f8c4758a7a817f063405c80bf0193144c21c831b129a101439540bf819202fc3e340c98b82063400585c505fa05b40fd40bf8b821f5402e8b2e817304643de40a58a7a22fa040c19302fd014e072865d06a5006e1aa80f68017002c00d808d0afa0464073822b094a014c040879480bf0bdc2a38c0e80a715f408c80e70036002c04684a50c1a134c20284e700a60c9401682fd0e4a0dd43d6401b8afa04640738bd300360294223857d0232039c30685c500a6017c17e84f9011a0c943e488150ab602e428c85c7091d02e62be81190456039a052c05f005a151c2be811901ce18342e282fd0976014c27c808d0036177c3ad87610eca239c38b870d098a0294099814304560b9c1728285051a2e743e440a58afa0464073860d00be0bf425d805309f2006c1928497064e146411585c71602123a02fc2fd0b8e023400d8053064a15f408c80e70c1a002c28c85dd0b8a1064577805f0e4a2f9c449405f864a1f243dc8317013e08ac24782350ab6247a010c3d509b1006e2be811901ce008400d860d080a134a010c0530afa0464073860d0a3217741fc8021005a151c2e382fd09f21d040b9871309621bbc5d8805f0f910206142821a80df00ac0da40218042014c192857d0232039c306872500be1f32010c57d0232039c3068053064a1c940104055855e05ac0a44053811a15f408c80e700de0ecc20484e700aa06b4005802d0b8e0bf4052846f00a6020425840a58afa04645e980e681031f243bc87bf0101014e21f814300fe0294526893714ee2804011878710861d6c3b3876108d216e4384876d0cd61b9c1548101079e0da402983a5079a1b5c2b3853b0a560d440f685f080df15f408c80e700161e842e0886100de02e45e987c081732f9c058c5c510a901be2be811901ce1834159857d0232039c02f87c110aa170400587a10afa0464073860d05fa01bc20284e7077a01fc22580b110b2142c0cf81d911ad02c60e6802c80df15f408c8bcb01cd017e0b1828514e101562be811900be039a010c57d0232039c17e800b0f5a183428c80b909a608ac2e3831b0b8a101440288591126139c04f8bb1062e01fc37c80c90c6a006406381b5036204cc10082e4801715f4005811901cd002e005850b0b82183410b82fd0b8e1774209819f045601bc05885b51792034c4e6400b8b8215f400582450a3212b400180e70c1a085c269822b00420bf42098507179208ac0d880b1004a0edc1af81c306f1008630684d3082608ac10b85190016091401082e501a609944e6848e8043183426984130456085c28c800b048a081424782fc8017002c21d841309a5002e17e80b50b8215f402a85d7021e183410b800d101a20143fc84bb09f2134c206840109ce200417b83bd08ca0c5c05f866302720f9400586f5046e0082087c5c10afa043a02ac5c10afa0154087c10f01cd0156306827b00a90a0e3d3843f049f0ef41c541ff8f42028c42941e58c3e0a8205fc0bf0e361b1c38986ef05ee0c5c50183bd0cc6104c1998489099506c659a81b4835b0ff41d940b181620b920b7c50f14dd04761eb8312805b03fc0a285c1036200b402c816f023a0a0a052c29914c500b60a280ff0b8200b43d380a50f69031618080c4828b047c488411d816e0472016c5c10059017e20783b2805b016408c828b0512046407381ad107e14f4414842f048a079418d882b058a0bf428f85610bae1cc428b82330eea093c0a284ab0d2e017c17c802c835b0a240d6834d06361c920d6c067047e0a2418d828900ce047c0ff81e305ce105c067820103590a26144851f0bad)) (q (ReplayFast.packedGroup 6 0x42cc859f06fe14b408381af040608940528b350669029629685990b3e041c0d7801184060c7419140018016070c1bf8011019e0004052850880030dfc008800b000204ec1bc84310bb500061bf8011019e00040be80a592260882000c0d100020dfc0088107044a02940d74107831a088408f40d1819e00441bf850f04420512067c011044a0dfc0058159088608ac068841708fe16d428780cf044208040e440d183b208ac22183f3044201c6287818d0055017e221800b06f20adc08e8319082e0ed420e800480230004112837f00160d8c0c4801102b2110c11580ab0072117402f848508fa08f41f783d30b6a09040d582db00e20472055c0f7050a0b9a02fc2250a9e02ac12e40118a9e0dfc11280ab06c6004408c848500bd00461bf83630a9e0894055801101a2041c203845d012208fa083c3eb08ba024406e81ab047503461bf83630a9e08940558001002216842d1812d0016041c002837f0a6604ec42f88ab04ca0344608889901ae0b1404c83c8820f0dfc299840707f60b1422e8107048206ac06a809910be22ac1e48898825b09241428117080e117208ec2b9056e0132008c2250a9e02ac1b1837f0022110c11582490b6a11f408bc28500bf0fac22e4011838a08942a780b5015600040058011072611cc23e825d01b20b1402f889881a3304422e8090802300441b1837f001616d44998117089e101c09d845d06f204bc09680d101220352068c0d100f1045e0028131022d02ae005851b03b20564055811c83b3146c1d78443129d047620880290992047415f415981861eca008c159002102ae0ac848d002311fc13e4001844a0d7400880ab08860a2421e848d018614140008029099204741114001818614140128000815707641b1835d044a0dfc05483650b5211fc1da847d075e0004173828504ba1172000c0c30a0a021c06b80a70156013418f800106750d961ae800b0b6a08ac09d41d9815200441bf822102fa0d74005811f035e000409d841707e500460c6837f0a9e02a411281d90756110c061836508a20b1400889110f390eae1ae81af000202a42da81b708fe0ed41d782e5009a04bc096802b12be1caa0ecc22b03b106de005813a805716d40db83b500550d061a38378844b002c0364223875e0d041a740cf8a360cac1108225019e088a1bdc899179a0a721b9c5d711322d4c14e437186e20dec4d9434b8a92111401982f506e50d16151869f125206a421480850e62070430d8732842b0d7437d40e781ce20f2087c3ff0641024e2038093021e0f6a0bbc45107b505961a58345004e0eea073c5c702ca0b140bb85c5106610bc06187f505fa039c1d58837022a0854415819116b10eae04682fd01ce162416c8a4f174220ac1038191030214740d7416585fa10bc01680e7011a171c0b287f50a862f340c583a9811613fa0c5c2a30315075e1ba804c822724cc08940f381e6075a0b8c0f302e1042e079845a807303cc01c40f181e603c2004c10b001102de05b8008873b114c004415582aa0022082c1050011041e083800882c30584004415d82ba0022142c2850011022e04580088123024400440eb81d60022074c0e900110b6e2f582da863b17ac18e438f8bd60e3a1bcc5fd09590dd623684ac86df10b42564367884a12b21aac57509590aee15d84ac857b0af425642b9857212b215bc2b709590d361b784ac85630ac425643478ae612b219fc56d09590cd619a84ac867317e425643338bf612b2193c60709590c6e30184ac8633172c25643138b9a12b2187c585068d069e29a81a685f3098c253429388820a4a12bc23304ad08b6208842a80af000c02b41df823e077a05fc22d017d068e11581a285d310441d841e18a1e1282035c06b03c10b1e005855683d7002c5e3417983d605e2061c0c101850b1625188308187030c41e405f801622ac42f87b3062e017c0a242b390be002c42e429185220cfa157c79100161e3a150c46b09590a763d9800b0f610a66426800b109502761d5809c82c708cc15187610d46019c1428be1085200242268162852701fc0a1810084af0a3c12b428185020022145c9a900110a2622c84ac84ff2c8c2f0426588ce12b2124c22b0886064a11bc4ad0b8222aa029c1a900a609aa0efc06703c6077a11ac5bd020209a401781bd0376054a10dc3611131085e2eb841512c60ef410b84f31015085e1198670840b10d45f041fb828601fc1498b8505e2195438480cd118a0aa20f9c5390e45015613d8054838f088c0f181c703bd07be228845506c907b624c83a906c9077613d82e083b3002c09d80a8838b002c0e1c57d088604ec55f415f9156226442f831702bd06b60de81c10795067e26883fb174d064e0b482e682db09a413581bb09dd058e0e0838082bf12ec27c82f70d81052618388328277000c41e4097812e002209cc2a303160bf209bc3f11311006e351876104d209ac2f381bb01c6038400d40158b820052054c367095901a621f81ee802b002c01f8069002a02a4256411982be0022054c003016a10bc054841302d20bf42b084390bba13d401688fd040e28440c540a989860f1411880a88163072c234847a8153017416880b080d3005400584ad00d2104c016803f05fa15840548afd0a86109c3b640a989d2150c19c4069827201a405480ad88720c6a054c01500d2) (ReplayFast.packedGroup 6 0x2ae03f844b05ee2b7a027c01b00120dbc07b828505c100f6115811a804b006c045800901e202341b6836f0f6605a417082e5096e078c2a3802511320a1408c85d7007a22342038095053612a424d8177022d00f61de844b0bce1d6c09f803b897602a2012c16905ca08ac4f083fb08e200f41bb401b81160024078808d06da1e44426836f051a0ac415c811d0bae012c027816b0466009418c8899031202ac0338547039a22340cf843508aa006c2f3849f0e2e1d6c290869f02da0694201803a834b217c05484bb09f22d6a0cfc49d075a0c420c9c26904d606ec0bc80e104a1059e2a3823300fe112c00d85e70dce1d6c34f8269038216940b64025801204740b582b90096022c078808d06de1ecc0c982e910be059c44c8025080e22341de82f7033e112c1c5854700cd067e0d2800882cf022c00480f1011a04741b782e910be0adc1fd819f02ce121c03d803f15ee10d42f387610dce1c5c15284d4834b0dbc15c804b015503c6189808b001206940e1808d04ca0dd40e781dd113207a40e6888d0542099c07880b5016625c20f4c00906ea012c1b780f7050a0b8a0eec36f054e175a0e7c00903860dbc0e441c5868e07620e1c1a5016a0dd413280b30012012c150808b06de0ac40e181c5011a02ac07881cd12e222320e2c08d1131070e004811d06de019c0c441a586ea00241b781a5096e05a406b41a5801209941ba811d01b60dbc06b816b0116151c0258193055600942038413111a226442f83bd05ee0e2c2258284834311540f6415f80ce0dbc0b481c280270a341588013143d051604f83191131046615881dc81b700b411240098012015e046836c801300240738245011a1ecc0ac8056816f0be428185d6812702dc04b8286801300242038145012a22ec1ed83dd0126073c0f781a101e6134424681c48013039c16280090146035e04687b2801308041628319001200540364009811607a401f80890432202c004844b01ae036c15940d7834a2262004c899077a022c2a381190122132442f831f01ae00240d28435093a0e4c0af80a8834b0bdc1de81a48013117c1ba8481089e24cc00485d7046607e425d831707c907e619a835d0b6906965668be081af037406b809907920cd41f381a5122107a6073808b002a226440581f9089619d442f8411005207a427b80a883d3022c5f087630daa1d8438b82110a8e28840f480a909760c8418741f9877a00543c8857d0116151c08c80910992217c06882f715022ba421a84490012175c11981f904fe0614177400985020022100c22301cd059e0b3822e82370ebc100811a844b05143d94223828a0b14051802d0f65071623a82bb06aa0de206dc3af01b60c840e28371022508661b38abe838b011c0e241e78d5a1d840f38aa1041e0b72100c001093107161ba822c83870b9c17082b9043106be11580aa8357025414d840716590676193828502ba0b8417382b9043d065e199849c8117022c455418982d62d020bec2290239022e005802d115205f441b808b04f6207c2e3808d02722012045c00b11761eb40168a59124e08fc443808b15720ef44aa417d85820c2411b412d82d2110c0024107872a0d2a081c4b304d5034601f88ab09fa217a057c0e904e9029616b8bc8801303a40044075854605b202fc0a30945000600580d110be07141bf805f0bb614b405280af0626202c0f588ab0a5e000429984350afa02a418c84f90976226403a828d0206223417b83bd1675040e18b8435020e101c0814107862e3044081c29d04961d6c2f3407586f209e4139844f00ea0a04596845c81a3002c0e2837f00be176c29680a5015e0ebc08180d106f1040e15e811281a30dd408940af8bae03441d78533086a002c02f81eb115602bc41e85e70ece1acc3ad868d014a0dfc2ed852d038a1e44000857d00da146c0548113101616d425d804706ea08cc1478257040e04fc116810304b2065c164829d019e06741c440d18a6610d4005805f03d622ac16380af107a179c3b08717014a0dfc2ed85210f22213442f806d0152202c27c84bb04ee08cc14784c50306061408182f5079502be09880a50016017c0f588ab058e07141bf822b00aa02ac2eb845d020e249c16a812c814b002c052405f8016017c052c13b026201c202fc431038a02941bc800b08a222342188339015e0344098850900bd03460a280ce815f0714005836306fe0884068813b08a222340678431014a0de460583af045a143405740d1826207ac2188451014a01c4068805e820f002c083885f109a110c0008533086a15f425d84f90bce01b43ad822b01a2202c34682e5053a08cc146811d001e12ba096c44308ea0d0420b407180e20346221837f045602ac068845d025a153c24f40d186c60342038c10708860dfc2998435001601c415a84510f2207ac455885f0bb601b41638927097613e4290880b04f6179c2eb875b0ec20a8c119869f0e2e02140818387098901c6052817d088608ac038417d820e002c0be8c0d115505f62998435001622ac5fc885e820f0d740834131814a0762083c131088602941bf822b03b202ac22e8363020e2444015413188860294047835d0456076419b847d0b690296005859b06fe14b42ed8451056a0e7405287b301a3041c48840a58a66002c5e68899014a0c62067c00b0afa0a74051883c8003)))) (q (q (ReplayFast.packedGroup 6 0xf627c88e70d3e08cc25d81f309ca138c081832904aa032a01dc3d907be107c03d83e301f6038c3224019800a001c193822b004a050c00c83c10441006628d85af0b6e0d1c0d8801906860cf45b280cc8067111c2a385e70ec21b9c3b3866b0c6a1d6c34f814300fe02ac5548293019a031c180802f046a0a7c0844025850a0b7c1738161023900360458005000e0034019803f09ee14fc25d802500760e6c022831b0f220b4444688bb012a233413d8b450eb61d843b187650bae0fd4473813f0e2e1b5438688990de613142c6839f032a00f2022c39b09ee14fc25d80490bae08cc02282ad088e2e845118afb0e921d6c3b1808d030606140e5855d05da1a7c083879104dd01160ae828505c205f4173403b811a217a019c57d064e067415984470a8e179c3b0871704ee1d040c08b690569009600a836c801b022c006803f0a7e00140038041055a1d8438b8a0d17c500360038029001a08ac28d802500d206c40ab8007064e0d1c1bc822b0a3616bc00281870632120a012c22b064e146c03482e4800f001c0734009818a262a003c007004a00140458009006614fc108803b008a025c16284dd088e0f0c3b186d50e6a1e840608759097613dc0764045808a052c162404585fa1104108853f028e13dc3a28783108213741e181a714421d6c3b387610ec61d941d0839911ce1acc38b86d50e1a0b3c3ec8563008a1fe41e884ec808b091c022403b8afa034442f839b175900ce0a3808905320acc1b6806d0a8e137422387670ec21d9435986350e2e1c34019829d02b202ec38e80f9015212ec27c8277098a003c0c1832f02a6032a019c54709ba1d8438b82b300660b1404a82410076060405d84c7065a1332019c54709ba1d8438b8741015100260038005004a022c00480330a7e0844046836d0f66098c1e14033864a051c01f808905320abc14e80cf06da01b4061854709ba111c1e1805703ce1d9c3b18209041e175c38b86b30cd6246402d828d04a60d4c05486b9097600cc07e810101be01f413c8b090c3e06e40c1819502fd00ce018803303a20c0c2664009800e0094002808b001214fc02382c5012a2c941788241007613740c0870e808f00940048211000a022c29f8007028e0f14118836d109a1e4426e83c30eb61d9c3b088e70d661c5c16782470152011629f84bb09ee2f6c2628183018a09fa004c029000e0094002803f00120b144b1809511760a6c31580f302e224cc51784e1008a0daa004c005011600940448547000e13743b086e70ece19ac3ad869f088e0db41578299028e021c04185d7001202a401f851b0052011449985ab0c5601e44a982f1140d0116044806d007e146c01481b5036201a40fe8045008e09e40b88150801302a445d8025000e00140a38299055e02241b6808b088e151c26e875b0d3e1d9c33580830bae00a401f808700da01bc10e8933001202440fe827900ee204406a406f811201b401f851b005201a40374083939608cc14782690522082410781bd0106133a04bc3c503fe13f43a24091825e04a406a4079869e043c1a44009814e0022037c4410a3600a4036825b036208e40228047068e05c4089837916ba03541c9845f12a602645a5849080d327040d840098052146c0da81b3126608e40bd812500f1001e01280050116039c003803f01120db403685470012033c14e8159058a053404b80570bae0a04074807904ea0c6415e80b280af0a3c0e940098116001401280070122002445d80570536102c08283da80af0094073808906da022c0028299055e22ec14085d7051e08cc2a385e10eb61a7c13487610e2e0acc03481cb00ad01a61b688bb0502175c14782330a8e17843ad869f04d206f40dd87610e2e1d9c35982cf029e04f4129811100af09dc054400981ce022414c82af06da0244162843f17c21d6c3b087650d1a1a7c373870d11760a042eb828f046609a40dd81c100120acc0148057139601a444c84e9176501a650382fb0745015e2eb8233051e04cc0a7813d01ba035412984e9042e026433c84bb02f2097a004c43f17c21d6c34f8233051e09a40de854705e60bdc0348ae9030a072c30e813d1395001e02b80e7004a0844045853f000a0914003808d0f6605644f14007800e025c012808b0a7e039c00288bb0502175c147808d0bc21d8c58e86d502661cd425f885e800f039c0128211011614fc00282c5014601bc3d9877708360b443b381ff0b8a1acc3438051060e2e5c3fe82cb05a627b414181f1051a175c17d863f001206e4003406f81160b140738025042214fc002809111760a042eb828f046601bc3c885e1087e0b443ad87611396217c346869f0266053c09e802904d2037406a81bb037a13a404c8253042e097c33c84bb033501be0458a090979013e20f88d4807b15741c3402581ce036c05180ff0589006e405800b101100261408272800b00241b7808b01e2023400d8379004a013c18c88990392151c0e6888d00de100c01e803f000a105c1aa80f70342176a07bc4510efe05da002c36f06f2156c172849b000a081c21a83930bce1d8c05486d509ee1642037c08b00120dbc0e4854706da226404f80b506f203dc0ad841702d615e41a68203068e0c5403740f786de0de4172822b045200fc07b835f072202a207bc85f06f2156c1dc849d086a179c3ad8b110151) (q (ReplayFast.packedGroup 6 0x3c17e40278012001404580270026217c2be80d10f22213400180e70a7e0db4493800d04f617842eb875b0ec20a8c119869f12521c5c1798269010a1b3c10680e302560e1c5c181cb1585009e04580090026217c446857d01a205cc04580090026217c446800505ee15f4068800301ce14fc1428ad116cd004e00982fd000a00240458a170ec61b543b087170eb624a447380130006039c29f8561097613dc5d082d9151e005c57d82eb143a131410981cb06d219243a980ac802700a41e280050012022c0138a170ece1a1c3ad89290d3e1a343c8884d064a000c073853f06da00cc01d8927066209ec3d985d705462a5401a808506c2226404f8013166e084c0cd81db0cee061430d403b800a00240458a170ec21c5c29f8561097613dc5d082d915f613140c2821303ed00ce1b68029000a00240458a170f22213400180e7001e249c13d85d717fa086a014c027111a00140458791109a000c073836d005200cc19887b3039a086a019c0050012022c50b875b12522e8416c875703060614109838480530db444680050012022c50b8791109a0174007821a804f001400180e7005202b4013402f8116002429f8bbc8053001400180e7007a009c00480050116000c073853f050a00542e28051136a00a43ac84b1005e220c56a83a8805f000c20d875b0ece1d94377870d17aa251c1d489290d3e026c4f782a30466118c029402980120014045853f0ac200a44418b7f15f900a6045800909ee14fc5694027800a000c00680e6801f00143b186d50ec21c5c3ad892911ce0024045853f0ac212ec27b8bdb151e23042c7858d03ea02c2004c03f004e0024014800b007622340078443000a08ac1ae808f165a00bc038847d042900be04783df013a0c42007c0330116009c15984bb005e13e40078005001600ec44682af053200a42a3800906da249c02a85d704660a8c0b180730e2e19c413b84c503060bc417a82950702226434f810d0eb6081201ec285124d00ee01382b3005e022c2a380ab0065009e014800b0076009c446403b80120ebc0148443005e02d400580050116151c019844b06f6179c1fb84710eb6087c494836d0236076422f80550ab613c42eb4033801200a422181ae805f00a400587b3001205a4005802f03562232017c009005e0acc1248285001605a4045854705ee112c05e824f113100be05c8131034500a60db8004804f00242218005075e07640d181310806061c2968495093201840ad810d071d009611982a3085200943984009807e022c0028027132a1d9c335875b12521a7c004829d17ce111c0a1800b055e0a6400182c306da00bc446892704f6175c15184df006a0214080807d0052188425d8645027d00be002808b004e26543b2870d0ec21b9c3b3866b0eb624a43b1844700120a740a18547055e0a6403f8ab901560a4c56b8437074e0e5c0ea85b9006200bc1d283cd0db61b5c30f8351030606fc0404029855e0a642eb82330689009e002800305860a14005818e80330a141454009807e002c1b68027000a111c2f1875b1252002c00182c30052021c019888d124e0024596827b00322fac53085d68067002c00280030586009c22385e30eb624a4014805d043500a6002808b0a8e002c014888d124e09ec2eb8bfd128a226422f83f501b100a6002800b011601744be889909d212e442f4027800a000c02082c2804b14a41c04007823e078c03381c905ce0ac408e806b00c601940ef852f038d00160028059000d00661fa8b2c802708cc0c9825e801b0a140c74005800a02a2004c02906ae258c25f862b00960292002c00d000e00140458013097600fc29f84f7004a006418d884d0f221ecc156875b0ec2009c47386e70e2e175c5ed84c504f6060c00480a080330064012808d004f13dc29f84bb109a1e441b682ad04661d6c3b18ba111ce1b540c1818511820df40f2861b05e603841a94025850a009418d884d0f220db4493888d087e009c2eb82b1015d009e27b853f097623341198aeb0eb62e8432f88e703060312012c285004a08a4025811d02aa0b82009c007064e004c00cc5d705620a9a009c00b0116001400384bb001a15f414e836d064e08ac0128033111a004c22381430a8e179c3b3866b0eb604fc3b2870d0ec21c5c3b182af0532006442f84f9001e09dc08384c503060bc4310803b004e156c539803d06c6042a01ec08b0afa0a6415784470a8e179c3ad84f90976003c3b181070ec21c5c13b8183004e156c3b2870d044216cc1c982a8804f239c34f8233097607cc272824d020500660028007064e08ac0128143001601b428d8019068e06c4013811d009a0b94093812512e100ce22381430a8e179c3b3866b0eca1c343b086e70eb615f4157829900fe02ac0ba8aa90526075456d82b3060200bc00c81ad02ce156c295829f0705004e005808b000a15f414c800d053a0db400383270456009425d84470a8e179c3ad813f0d1a2a9c019888d02861d94386801306be0d8c19f810b00320c64027401984560c9c28d80bf0b6a04741c989fb06f1004e005808b000a15f414c800d053a0db400383270456009425d84470a8e179c3ad813f0d1a2a9c019888d02861d9c33587610e2e18d43b1806d055e006442f84f9001e09dc08384c503060bc4310803b007a156c53985db084610c4322801306f1) (ReplayFast.packedGroup 5 0x110c019803500ca012c115801100550036004800d08720122002c013008e005400c8447002e016413885430009005e00c8015011200fc02c801b053a011c42687910286111c00482ff0066018c01a804b0322175c1b982a31292117c00b8b3701320fb40108420802f050c22382a3129208cc34786950d221a84386876f085206a432882a8802b00243fc80090566006400480631026015c07a876c800b1d8c36a8b94800308ac1b7811d076a00142da8001032d002e02e804d0075002600480ad008e002400c800b02d2005c00a815f06de0c6415a83210896008c01f854311320ef42f387610dce10442648a65005228d2011c0090822006405c83af008a2974096843108b9002e0048019001e00541b782b50f6601fc005802311320ef422580070a86289a011c0150631002e00a803f0012068c000800a802b005402c804706da018c0c585d6802b002401f804700b6012c0ec82030639002e00483af006e0dbc00c81c50346105c0208039093a010c0eb4009801200540238009004e002c00c8447005a17141c6808d004600fc2b082ad0a861d6c4948afd11061ea402881fa8047102401780270016059452e83d88013004c0048019005200cc00787b3111a22645e68533007900262e9806107c6006419280630f2221343d9880b111a175c03f8143088e243c4ac8937004628043ad87670e121db434f866b00b22b5c1498adb06d200c4012847700110186047806080af29140234037808a00da023c2fd015200cc02389110f65011e09d80570066011c006800f0416223201bc443075e089c01b85b6806b00d401f4005859a0012033c0c9000901960b7800480c71304002402180420012030c137000901760f5800480b70784002405786b6001202ac8ed0009014e09a8004809f0454002404d861a0012025c32b000901263928004808f136400240458a1a0012004c009060901062a98004807b135c002403b89b6001201bc501000900d6287800480670634002402f86160012014c5150009009e2888004802f264c002401392260012007c92f0009002626180048007000c0734005800a000c0738059004e001400180e70012022c007843905fa12ec27b802f11ce24a400b8a7b0eae2a3c146803702420a9c2eb8ba105b2062c0c182130331003e00480050116009c009853f119a1d8c36a800f006a00a2007c08b00120014013800f119a1d8c36a80130a7e17140198035972a0bf2019c003002a1e8442a813917ce034a007c0270012022c00784fd07360bf40048005011614fc2b08afa801f009c0098853001e00a62e387f8801f022c004853f0836004c4208783004e))) (q (q (ReplayFast.packedGroup 3 0x407340038006000600085c700da00060098005011a000445a87b3001a0014004836f000e150c0088899179a003c446401588a210ca008c0050631000600280090afa0002006c00d0013011c00280090032005402480070f66217c0728011007d0056002800906360c9c3d988b510be2b6455a888d0a8609b2008c035009608ac24783471669000600480350456014c0008bdf04c10006193822b00a6004416a80008023002423c823e800b004c0238019000a0024008803300c6019c2eb885f10161e44426823300ae13ec3ba876d0ee21a9447786d50852243c2d6888d04da150c0e0835900e900460028009007e) (ReplayFast.packedGroup 2 0x60478001006600d445a805b0016003400182a1002a001c121800f01de03ca007c033006a22d402d800b001a000c15080eb00290036000800f058a001402f829d000e150c20d87610dce1ecc02a807b14660ef42e28148801300040368158800f036c016800500be024c0a0836d00060c6405b8898800b)) (q (ReplayFast.packedGroup 1 0x13ec00280070422000c18c8899062e0024426879106da00cc0a28bd10246090c0ca800b052e0a3c2eb82810282291c00f801c8017001412586a90595) (ReplayFast.packedGroup 0 0x4c00180050002017c06b40018006035c001808d011e011c027885f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478341 : (runProg 6 (evenMask 217) (s2478341,get4 s2478341 0) p2478341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h30 h44 h58 h59 h60 h61 h62 h64 h73 h84 h90 h92 h122 h123
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478341 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4042,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R u71 Z1172 71),Z2259,Z3296⟩,⟨⟨Z455,Z4131,Z455,Z455⟩,(R u90 Z1532 90),Z2418,Z3528⟩,⟨(R Z678 u30 30),Z1732,(R u84 Z2677 84),Z3754⟩,⟨Z864,(R u101 Z1941 101),Z2862,Z3909⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4060,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1219 84),Z2275,Z3323⟩,⟨⟨Z512,Z4149,Z512,Z512⟩,Z1565,Z2472,Z3591⟩,⟨(R u7 Z725 7),(R (R Z1814 u67 67) u97 97),Z2700,Z3786⟩,⟨(R (R Z969 u67 67) u81 81),Z2031,Z2896,Z3948⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4079,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2342,Z3382⟩,⟨Z557,Z1606,Z2511,Z3653⟩,⟨Z770,Z1860,(R u62 Z2767 62),Z3829⟩,⟨Z1032,(R u57 Z2076 57),(R u123 (R u121 Z3026 121) 123),Z3968⟩⟩,⟨⟨⟨Z360,Z4113,Z360,Z360⟩,(R (R Z1388 u89 89) u92 92),Z2383,Z3446⟩,⟨Z602,(R Z1655 u92 92),Z2613,Z3703⟩,⟨Z798,(R u101 Z1896 101),Z2811,Z3876⟩,⟨Z1124,(R Z2169 u122 122),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4046,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1184,Z2263,Z3300⟩,⟨⟨(R u73 Z470 73),Z4135,(R u73 Z470 73),(R u73 Z470 73)⟩,(R u90 Z1543 90),Z2437,Z3545⟩,⟨Z699,Z1750,(R u84 Z2683 84),Z3759⟩,⟨(R u90 (R u84 Z901 84) 90),(R u37 (R u7 Z1974 7) 37),Z2869,Z3925⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4065,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1225 84),(R u37 Z2285 37),Z3328⟩,⟨⟨(R u73 Z522 73),Z4154,(R u73 Z522 73),(R u73 Z522 73)⟩,Z1571,Z2477,Z3614⟩,⟨(R u71 Z739 71),Z1822,(R u37 Z2716 37),Z3792⟩,⟨(R u84 Z1008 84),Z2048,Z2901,Z3952⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4093,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1343,(R u62 Z2346 62),Z3388⟩,⟨(R Z570 u44 44),(R Z1627 u30 30),Z2564,Z3661⟩,⟨Z775,Z1867,Z2772,Z3833⟩,⟨Z1076,(R (R Z2140 u44 44) u58 58),(R u123 (R u121 Z3036 121) 123),Z3972⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4117,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1469 u30 30) u61 61),Z2392,Z3455⟩,⟨(R u73 Z631 73),(R u37 (R u1 Z1666 1) 37),(R Z2619 u59 59),Z3712⟩,⟨Z803,(R u37 Z1906 37),Z2824,Z3880⟩,⟨(R u7 Z1139 7),(R (R Z2194 u44 44) u59 59),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4051,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1197,Z2267,Z3310⟩,⟨⟨(R u90 Z478 90),Z4140,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1556,(R Z2457 u44 44),Z3575⟩,⟨(R u7 Z707 7),(R (R Z1761 u66 66) u97 97),Z2687,Z3773⟩,⟨Z917,(R u101 (R u71 Z2000 71) 101),Z2882,(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z264,Z4070,Z264,Z264⟩,Z1232,(R u101 Z2304 101),Z3337⟩,⟨⟨(R u73 Z531 73),(R Z4159 u60 60),(R u73 Z531 73),(R u73 Z531 73)⟩,Z1583,Z2483,Z3618⟩,⟨(R u71 Z749 71),Z1837,(R (R Z2748 u113 113) u125 125),Z3816⟩,⟨(R u84 Z1019 84),Z2055,Z2908,Z3956⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4103,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1349,Z2356,Z3427⟩,⟨Z587,(R Z1631 u64 64),Z2583,Z3668⟩,⟨Z780,(R u37 Z1873 37),Z2783,Z3841⟩,⟨Z1088,Z2154,(R u123 (R u121 Z3040 121) 123),Z3976⟩⟩,⟨⟨⟨Z386,Z4121,Z386,Z386⟩,(R Z1473 u61 61),Z2401,Z3479⟩,⟨(R Z649 u69 69),Z1712,(R u123 Z2640 123),Z3718⟩,⟨Z808,(R u37 Z1913 37),Z2839,Z3884⟩,⟨(R u7 Z1146 7),Z2251,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4016⟩⟩⟩,⟨⟨⟨⟨Z141,Z4056,Z141,Z141⟩,Z1210,Z2271,Z3318⟩,⟨⟨Z493,(R Z4144 u60 60),Z493,Z493⟩,Z1560,Z2462,Z3582⟩,⟨(R u7 Z719 7),Z1787,(R u84 Z2691 84),Z3780⟩,⟨(R Z938 u20 20),Z2025,Z2886,Z3943⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4074,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u90 Z1331 90),(R u62 Z2332 62),Z3353⟩,⟨⟨Z549,(R Z4166 u60 60),Z549,Z549⟩,Z1589,Z2487,Z3635⟩,⟨Z764,(R Z1843 u44 44),Z2760,Z3825⟩,⟨Z1023,Z2060,(R u57 Z2926 57),Z3963⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4108,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1364 u59 59),(R Z2376 u126 126),Z3437⟩,⟨(R Z596 u92 92),Z1647,(R (R Z2591 u113 113) u122 122),Z3690⟩,⟨Z791,(R u37 (R Z1888 u5 5) 37),(R Z2804 u126 126),Z3868⟩,⟨(R Z1101 u30 30),(R (R Z2164 u105 105) u122 122),(R u123 Z3084 123),Z4001⟩⟩,⟨⟨⟨(R (R (R u73 Z436 73) u89 89) u105 105),Z4125,(R (R (R u73 Z436 73) u89 89) u105 105),(R (R (R u73 Z436 73) u89 89) u105 105)⟩,(R (R Z1499 u89 89) u125 125),Z2411,Z3501⟩,⟨Z670,Z1728,Z2650,Z3724⟩,⟨(R u1 Z823 1),(R u101 Z1934 101),Z2855,Z3897⟩,⟨(R u71 Z1163 71),Z2255,(R u123 Z3255 123),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4043,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1174 71),Z2260,Z3297⟩,⟨⟨Z458,Z4132,Z458,Z458⟩,(R u90 Z1537 90),Z2430,Z3530⟩,⟨Z681,Z1734,Z2679,Z3756⟩,⟨Z871,(R u37 (R u7 Z1962 7) 37),Z2863,Z3915⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4061,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1221 84),Z2276,Z3324⟩,⟨⟨(R Z515 u9 9),(R Z4150 u60 60),(R Z515 u9 9),(R Z515 u9 9)⟩,Z1566,Z2473,Z3593⟩,⟨Z728,(R (R Z1817 u67 67) u97 97),(R u37 Z2703 37),Z3787⟩,⟨(R u84 Z997 84),Z2033,Z2897,Z3949⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4087,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u62 Z2343 62),Z3384⟩,⟨Z558,Z1611,Z2541,Z3654⟩,⟨Z771,Z1862,(R u62 Z2768 62),Z3830⟩,⟨(R Z1046 u5 5),(R Z2086 u9 9),(R u123 (R u121 Z3027 121) 123),Z3969⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4114,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1400,Z2385,Z3449⟩,⟨Z609,Z1656,(R Z2615 u59 59),Z3707⟩,⟨Z800,(R u101 Z1901 101),Z2813,Z3877⟩,⟨Z1128,Z2170,(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4047 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1186,Z2264,Z3307⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z4136,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,(R Z1550 u126 126),Z2444,Z3550⟩,⟨Z701,Z1752,Z2684,Z3760⟩,⟨(R u84 Z903 84),(R u101 (R u71 Z1988 71) 101),Z2875,Z3927⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4067,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u84 Z1226 84),(R u37 Z2287 37),Z3331⟩,⟨⟨(R u73 Z523 73),(R Z4155 u60 60),(R u73 Z523 73),(R u73 Z523 73)⟩,Z1572,Z2479,Z3615⟩,⟨(R u71 Z740 71),Z1825,(R Z2722 u61 61),Z3801⟩,⟨(R u84 Z1012 84),Z2051,Z2905,Z3953⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4095,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1344,(R u62 Z2348 62),Z3390⟩,⟨(R Z571 u44 44),(R (R Z1628 u30 30) u64 64),(R Z2565 u58 58),Z3663⟩,⟨Z776,Z1868,(R u62 Z2773 62),Z3835⟩,⟨Z1077,(R (R Z2141 u44 44) u58 58),(R u123 (R u121 Z3037 121) 123),Z3973⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4118,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1470 u30 30) u61 61),Z2394,Z3458⟩,⟨(R u73 Z632 73),(R u37 (R u1 Z1672 1) 37),(R Z2620 u59 59),Z3713⟩,⟨Z804,(R u37 Z1908 37),Z2829,Z3881⟩,⟨(R u7 Z1141 7),(R (R Z2195 u44 44) u59 59),Z3211,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4053,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1198,Z2268,(R Z3312 u126 126)⟩,⟨⟨Z479,Z4141,Z479,Z479⟩,Z1557,(R (R Z2458 u44 44) u64 64),Z3577⟩,⟨(R u7 Z713 7),(R (R Z1763 u66 66) u97 97),(R u84 Z2688 84),Z3775⟩,⟨Z928,Z2011,(R Z2883 u64 64),Z3937⟩⟩,⟨⟨⟨Z267,Z4071,Z267,Z267⟩,(R u57 Z1248 57),(R (R Z2325 u105 105) u125 125),Z3338⟩,⟨⟨(R Z544 u67 67),Z4161,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1584,Z2484,Z3619⟩,⟨Z758,(R Z1839 u44 44),Z2753,Z3820⟩,⟨(R (R u84 Z1020 84) u92 92),Z2056,Z2909,(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4105,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1355,Z2359,Z3432⟩,⟨Z590,(R (R Z1632 u30 30) u64 64),Z2586,Z3670⟩,⟨Z785,(R u37 Z1879 37),Z2791,Z3854⟩,⟨Z1092,Z2156,(R u123 (R u121 Z3041 121) 123),(R Z3977 u60 60)⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),Z4122,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,(R (R Z1495 u89 89) u125 125),Z2404,Z3483⟩,⟨Z652,Z1723,(R Z2643 u113 113),Z3719⟩,⟨Z809,Z1931,Z2841,Z3885⟩,⟨(R u7 Z1148 7),Z2252,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4034⟩⟩⟩,⟨⟨⟨⟨Z154,Z4057,Z154,Z154⟩,(R u84 Z1213 84),Z2272,Z3319⟩,⟨⟨Z499,Z4146,Z499,Z499⟩,Z1562,Z2463,Z3585⟩,⟨(R u7 Z720 7),Z1788,(R u84 Z2692 84),Z3782⟩,⟨(R Z940 u20 20),Z2028,Z2887,Z3944⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4075,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),(R u62 Z2335 62),Z3357⟩,⟨Z551,Z1594,(R u57 Z2490 57),Z3645⟩,⟨Z765,(R Z1844 u44 44),(R u62 Z2762 62),Z3826⟩,⟨Z1025,Z2061,(R u57 Z2927 57),Z3964⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4109,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1365 u59 59),(R Z2379 u126 126),Z3439⟩,⟨(R Z597 u92 92),Z1652,(R Z2593 u122 122),Z3691⟩,⟨Z794,(R u101 Z1889 101),Z2806,Z3873⟩,⟨(R Z1102 u30 30),(R (R Z2166 u105 105) u122 122),(R u123 Z3086 123),Z4002⟩⟩,⟨⟨⟨Z440,(R Z4126 u60 60),Z440,Z440⟩,(R u90 Z1527 90),Z2412,Z3505⟩,⟨(R Z675 u30 30),Z1729,Z2653,Z3746⟩,⟨(R u1 Z827 1),(R u101 Z1936 101),Z2858,Z3901⟩,⟨(R u71 Z1165 71),Z2256,Z3257,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z40 1),Z4044,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1175 71),Z2261,Z3298⟩,⟨⟨(R u73 Z467 73),Z4133,(R u73 Z467 73),(R u73 Z467 73)⟩,(R u90 Z1538 90),Z2434,Z3531⟩,⟨Z694,Z1735,(R u84 Z2680 84),Z3757⟩,⟨Z883,(R u37 (R u7 Z1971 7) 37),Z2865,Z3921⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4062 u60 60),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1222,(R u37 Z2278 37),Z3325⟩,⟨⟨(R Z519 u9 9),Z4152,(R Z519 u9 9),(R Z519 u9 9)⟩,Z1568,Z2474,Z3596⟩,⟨(R u71 Z733 71),Z1818,(R u37 Z2710 37),Z3789⟩,⟨(R u84 Z999 84),Z2034,Z2899,Z3950⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4089,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1341,Z2344,Z3385⟩,⟨(R Z568 u44 44),Z1612,(R Z2562 u58 58),Z3656⟩,⟨Z772,Z1865,(R u62 Z2770 62),Z3831⟩,⟨(R (R Z1072 u69 69) u81 81),Z2117,(R u123 (R u121 Z3028 121) 123),Z3970⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4115,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R Z1418 u20 20) u26 26) u60 60),Z2388,Z3451⟩,⟨(R (R Z621 u5 5) u9 9),(R Z1657 u92 92),(R Z2616 u59 59),Z3708⟩,⟨Z801,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2815,Z3878⟩,⟨(R u7 Z1135 7),(R (R Z2191 u44 44) u59 59),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4049,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1191,Z2265,Z3308⟩,⟨⟨(R u73 Z473 73),(R Z4137 u60 60),(R u73 Z473 73),(R u73 Z473 73)⟩,Z1553,Z2450,Z3572⟩,⟨Z703,Z1755,Z2685,Z3762⟩,⟨(R u90 (R u84 Z905 84) 90),(R u101 (R u71 Z1997 71) 101),(R Z2880 u64 64),Z3929⟩⟩,⟨⟨⟨Z247,Z4068,Z247,Z247⟩,(R u84 Z1227 84),(R u37 Z2291 37),Z3333⟩,⟨⟨Z526,Z4157,Z526,Z526⟩,Z1581,Z2481,Z3616⟩,⟨(R u71 Z745 71),Z1830,(R u101 Z2729 101),Z3806⟩,⟨(R (R u84 Z1017 84) u92 92),Z2052,Z2906,Z3954⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4097 u60 60),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1346,(R u62 Z2349 62),Z3397⟩,⟨(R Z572 u44 44),(R (R Z1629 u30 30) u64 64),(R Z2566 u58 58),Z3665⟩,⟨Z777,Z1869,Z2776,Z3837⟩,⟨Z1079,(R Z2142 u58 58),(R u123 (R u121 Z3038 121) 123),Z3974⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4119,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1471 u30 30) u61 61),Z2395,Z3467⟩,⟨Z641,(R u37 (R u1 Z1677 1) 37),(R u123 Z2638 123),Z3715⟩,⟨Z805,(R u37 Z1909 37),Z2834,Z3882⟩,⟨(R u7 Z1143 7),(R Z2218 u105 105),Z3231,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4054,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1202,Z2269,(R Z3313 u126 126)⟩,⟨⟨(R u90 Z482 90),Z4142,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1558,(R (R Z2460 u44 44) u64 64),Z3578⟩,⟨(R u7 Z714 7),Z1765,(R u84 Z2689 84),Z3776⟩,⟨Z932,Z2022,(R Z2884 u64 64),Z3939⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4072,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u57 Z1250 57),Z2329,Z3339⟩,⟨⟨Z546,(R Z4162 u60 60),Z546,Z546⟩,Z1585,Z2485,Z3620⟩,⟨Z759,Z1841,(R u62 Z2755 62),Z3823⟩,⟨(R (R u84 Z1021 84) u92 92),Z2057,Z2910,Z3959⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4106,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1358,Z2366,Z3433⟩,⟨(R Z593 u92 92),Z1635,(R (R Z2588 u113 113) u122 122),Z3675⟩,⟨Z787,(R u37 Z1880 37),Z2792,Z3861⟩,⟨(R Z1098 u30 30),Z2158,(R u123 Z3050 123),Z3979⟩⟩,⟨⟨⟨(R u73 (R u65 Z418 65) 73),Z4123,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,(R (R Z1496 u89 89) u125 125),Z2406,Z3495⟩,⟨Z659,Z1724,Z2647,Z3721⟩,⟨(R u1 Z814 1),(R u101 Z1932 101),Z2847,Z3886⟩,⟨(R u7 Z1149 7),Z2253,(R (R Z3236 u59 59) u64 64),Z4035⟩⟩⟩,⟨⟨⟨⟨Z156,Z4058,Z156,Z156⟩,(R u84 Z1215 84),Z2273,Z3321⟩,⟨⟨Z500,Z4147,Z500,Z500⟩,Z1563,Z2465,Z3586⟩,⟨(R u7 Z722 7),Z1791,(R u84 Z2693 84),Z3783⟩,⟨(R u84 Z948 84),Z2029,Z2888,Z3945⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4076 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2340,Z3372⟩,⟨Z552,Z1595,(R u57 Z2493 57),Z3651⟩,⟨Z768,Z1857,(R u62 Z2764 62),Z3827⟩,⟨Z1028,(R u57 Z2067 57),(R u57 Z2928 57),Z3965⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4110,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1366 u59 59),(R Z2380 u126 126),Z3443⟩,⟨(R Z598 u92 92),(R Z1653 u92 92),Z2594,Z3696⟩,⟨Z796,(R u101 Z1891 101),Z2807,Z3874⟩,⟨Z1117,(R (R Z2167 u105 105) u122 122),(R (R Z3104 u92 92) u122 122),Z4003⟩⟩,⟨⟨⟨Z451,(R Z4127 u60 60),Z451,Z451⟩,Z1528,Z2414,Z3506⟩,⟨(R Z676 u30 30),Z1730,Z2659,Z3750⟩,⟨(R u1 Z828 1),(R u101 Z1937 101),Z2859,Z3905⟩,⟨(R u71 Z1167 71),Z2257,(R Z3261 u125 125),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),Z4045,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1182,Z2262,Z3299⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z4134,(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,Z1540,Z2435,Z3534⟩,⟨Z697,Z1749,(R u84 Z2682 84),Z3758⟩,⟨(R (R Z885 u20 20) u26 26),(R u37 (R u7 Z1973 7) 37),Z2866,Z3923⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4064,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1223,(R u37 Z2281 37),Z3327⟩,⟨⟨(R u73 Z520 73),Z4153,(R u73 Z520 73),(R u73 Z520 73)⟩,Z1569,Z2476,Z3613⟩,⟨(R u71 Z736 71),Z1819,(R u37 Z2712 37),Z3791⟩,⟨(R u84 Z1000 84),Z2035,Z2900,Z3951⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4091,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1342,(R u62 Z2345 62),Z3386⟩,⟨(R Z569 u44 44),Z1623,(R Z2563 u58 58),Z3658⟩,⟨Z774,Z1866,(R u62 Z2771 62),Z3832⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z2138 u44 44) u58 58),(R u123 (R u121 Z3029 121) 123),Z3971⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4116,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1447,Z2389,Z3452⟩,⟨(R (R Z625 u5 5) u9 9),(R Z1658 u92 92),(R Z2618 u59 59),Z3710⟩,⟨Z802,Z1905,Z2817,Z3879⟩,⟨(R u7 Z1137 7),(R (R Z2193 u44 44) u59 59),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),Z4010⟩⟩⟩,⟨⟨⟨⟨Z61,Z4050,Z61,Z61⟩,Z1196,Z2266,Z3309⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z4139,(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,Z1554,(R (R Z2456 u44 44) u64 64),Z3574⟩,⟨Z705,(R (R Z1760 u66 66) u97 97),(R u84 Z2686 84),Z3763⟩,⟨(R u90 Z908 90),(R u101 (R u71 Z1999 71) 101),(R Z2881 u64 64),Z3931⟩⟩,⟨⟨⟨Z261,Z4069,Z261,Z261⟩,Z1228,(R u37 Z2294 37),Z3334⟩,⟨⟨Z529,Z4158,Z529,Z529⟩,Z1582,Z2482,Z3617⟩,⟨(R u71 Z748 71),Z1831,(R u101 Z2736 101),Z3809⟩,⟨(R (R u84 Z1018 84) u92 92),Z2054,Z2907,Z3955⟩⟩,⟨⟨⟨Z334,Z4101,Z334,Z334⟩,Z1347,Z2351,Z3425⟩,⟨Z583,(R (R Z1630 u30 30) u64 64),(R Z2567 u58 58),Z3666⟩,⟨Z778,Z1870,Z2780,Z3840⟩,⟨Z1080,(R (R Z2143 u44 44) u58 58),(R u123 (R u121 Z3039 121) 123),Z3975⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4120,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1472 u30 30) u61 61),Z2398,Z3469⟩,⟨(R u73 Z644 73),(R u37 (R u1 Z1678 1) 37),Z2639,Z3716⟩,⟨Z806,(R u37 Z1910 37),Z2837,Z3883⟩,⟨(R u7 Z1145 7),Z2250,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4014 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4055,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1205 u20 20),Z2270,(R Z3314 u126 126)⟩,⟨⟨(R u90 Z485 90),Z4143,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1559,(R (R Z2461 u44 44) u64 64),Z3579⟩,⟨(R u7 Z716 7),Z1773,Z2690,Z3778⟩,⟨Z935,Z2023,(R Z2885 u64 64),Z3941⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4073,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u57 Z1253 57),Z2330,Z3351⟩,⟨⟨Z547,Z4164,Z547,Z547⟩,Z1588,Z2486,Z3632⟩,⟨Z761,(R Z1842 u44 44),(R u62 Z2758 62),Z3824⟩,⟨(R (R u84 Z1022 84) u92 92),Z2059,Z2911,Z3961⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4107,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1363 u59 59),Z2368,Z3434⟩,⟨(R Z595 u92 92),Z1636,(R (R Z2589 u113 113) u122 122),Z3689⟩,⟨Z790,(R u37 Z1885 37),Z2795,Z3866⟩,⟨(R Z1100 u30 30),Z2161,(R u123 Z3083 123),Z4000⟩⟩,⟨⟨⟨(R u73 (R u65 Z424 65) 73),Z4124,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,(R (R Z1498 u89 89) u125 125),Z2408,Z3500⟩,⟨Z663,Z1726,Z2648,Z3722⟩,⟨(R u1 Z817 1),(R u101 Z1933 101),Z2850,Z3895⟩,⟨(R u71 Z1161 71),Z2254,(R (R Z3237 u59 59) u61 61),Z4036⟩⟩⟩,⟨⟨⟨⟨Z159,Z4059,Z159,Z159⟩,Z1217,Z2274,Z3322⟩,⟨⟨Z503,Z4148,Z503,Z503⟩,Z1564,Z2466,Z3589⟩,⟨(R u7 Z723 7),(R (R Z1813 u67 67) u97 97),Z2694,Z3784⟩,⟨(R u84 Z950 84),Z2030,Z2889,Z3946⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4078,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u62 Z2341 62),Z3373⟩,⟨Z554,Z1605,(R u57 Z2497 57),Z3652⟩,⟨Z769,Z1859,Z2766,Z3828⟩,⟨Z1030,(R u57 Z2070 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3966⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4111 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1367 u59 59),Z2382,Z3445⟩,⟨Z599,(R Z1654 u92 92),Z2607,Z3701⟩,⟨Z797,(R u101 Z1892 101),Z2808,Z3875⟩,⟨Z1123,(R (R Z2168 u105 105) u122 122),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4005⟩⟩,⟨⟨⟨Z453,Z4130,Z453,Z453⟩,(R u90 Z1531 90),Z2415,Z3521⟩,⟨(R Z677 u30 30),Z1731,Z2674,Z3752⟩,⟨Z833,(R u101 Z1939 101),Z2860,Z3907⟩,⟨(R u71 Z1169 71),Z2258,Z3295,Z4041⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478341 ok2478341)
