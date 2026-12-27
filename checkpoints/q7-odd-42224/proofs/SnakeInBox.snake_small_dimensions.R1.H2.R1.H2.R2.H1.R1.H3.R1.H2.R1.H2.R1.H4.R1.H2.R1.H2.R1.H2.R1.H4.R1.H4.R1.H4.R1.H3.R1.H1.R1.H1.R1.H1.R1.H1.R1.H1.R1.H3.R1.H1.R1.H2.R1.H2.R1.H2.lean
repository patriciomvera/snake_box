import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2261710 : Store4 := (node (node (node (node (node (lf 155653) (lf 12282388643) (lf 202317522370608) (lf 139648446742556)) (node (lf 7674638256168252833928) (lf 69823216705583) (lf 3178765) (lf 14362001475)) (node (lf 50031738724379) (lf 909391) (lf 3195211) (lf 50031738724379)) (node (lf 10846928735012479320070) (lf 140202833862871) (lf 3408255) (lf 10846928735012479320070))) (node (node (lf 2483200005) (lf 1396149973036711958) (lf 8389615675) (lf 105565196386356)) (node (lf 46732801122323) (lf 175926223028272) (lf 3162395) (lf 1695844)) (node (lf 6375596055) (lf 8043744303020015894674) (lf 3539287) (lf 6375596055)) (node (lf 1417261) (lf 1603340847750594628) (lf 1105987) (lf 1417261))) (node (node (lf 1677860873) (lf 16980123835) (lf 208915598884972) (lf 13893025846)) (node (lf 117110136316053) (lf 55531042021381) (lf 3522861) (lf 139652339056726)) (node (lf 88521223381137) (lf 1843413) (lf 3408231) (lf 88521223381137)) (node (lf 7449600047) (lf 15906726115) (lf 17046757502) (lf 7449600047))) (node (node (lf 1302673) (lf 16979959965) (lf 1148555359906676926) (lf 12483067962)) (node (lf 100615985488019) (lf 1794255) (lf 3440955) (lf 100615985488019)) (node (lf 1351717) (lf 68725718556749) (lf 3473779) (lf 1351717)) (node (lf 12953460881) (lf 139104127393965) (lf 138548666662936) (lf 12953460881)))) (node (node (node (lf 1597573) (lf 169328347856932) (lf 1007667) (lf 105564659515436)) (node (lf 5570256915) (lf 106115691372719) (lf 3211535) (lf 819267)) (node (lf 51129237069845) (lf 1712209) (lf 3440973) (lf 51129237069845)) (node (lf 1368229) (lf 8265145767599913156766) (lf 3539327) (lf 1368229))) (node (node (lf 10000375941) (lf 104465887019158) (lf 8255266875) (lf 13893009460)) (node (lf 29138736029701) (lf 106115624206496) (lf 3490077) (lf 17046683727)) (node (lf 12819095703) (lf 1531270608053633044) (lf 3244383) (lf 12819095703)) (node (lf 11068532859376786243596) (lf 1603340847750348836) (lf 1695879) (lf 11068532859376786243596))) (node (node (lf 24740957921293) (lf 12550774941) (lf 16980599021) (lf 12214632502)) (node (lf 7822122132367603810436) (lf 180324605132808) (lf 3424565) (lf 17047486590)) (node (lf 8265006124671624773784) (lf 123159665344664) (lf 3539303) (lf 8265006124671624773784)) (node (lf 16040452263) (lf 1941613) (lf 100065759117336) (lf 16040452263))) (node (node (lf 1433735) (lf 35738356244535) (lf 3252619) (lf 13893107776)) (node (lf 1253401) (lf 1679437) (lf 3350935) (lf 1253401)) (node (lf 29140078338053) (lf 139103322218715) (lf 3449251) (lf 29140078338053)) (node (lf 3557187619) (lf 8523735147) (lf 100066027552796) (lf 3557187619)))) (node (node (node (lf 1597587) (lf 169328347742228) (lf 1666398938913718322) (lf 117659287601196)) (node (lf 14161207443) (lf 140200551866551) (lf 3326223) (lf 17047249022)) (node (lf 1302559) (lf 114912791199888) (lf 3473749) (lf 1302559)) (node (lf 32438613270563) (lf 1859683) (lf 11543830572) (lf 32438613270563))) (node (node (lf 319495) (lf 11585104751532957909034) (lf 16980599003) (lf 12080414772)) (node (lf 46731190509573) (lf 811075) (lf 3178789) (lf 14227898452)) (node (lf 35736342749209) (lf 1540282755446358086) (lf 3514795) (lf 35736342749209)) (node (lf 1433647) (lf 1612345298024710182) (lf 14362402902) (lf 1433647))) (node (node (lf 9887797121270329483268) (lf 12953493661) (lf 69826438225983) (lf 105565599039546)) (node (lf 30238650343447) (lf 745549) (lf 3359031) (lf 16912449638)) (node (lf 2885984291) (lf 6241869851) (lf 3285391) (lf 2885984291)) (node (lf 4362477615) (lf 68726792478765) (lf 13087473688) (lf 4362477615))) (node (node (lf 927837191354318982) (lf 35738356211759) (lf 3350935) (lf 12885721152)) (node (lf 18143619751945) (lf 6241755149) (lf 3473729) (lf 18143619751945)) (node (lf 10773132750418740527108) (lf 139103322218653) (lf 3391869) (lf 10773132750418740527108)) (node (lf 3691405331) (lf 8523735087) (lf 10469629980) (lf 3691405331)))) (node (node (node (lf 872488965) (lf 1499191) (lf 2056315) (lf 138550008840236)) (node (lf 29138736029715) (lf 9371810785588751483038) (lf 3408153) (lf 14362992726)) (node (lf 6375612447) (lf 6107619411) (lf 3408215) (lf 6375612447)) (node (lf 10994736881380318601250) (lf 7181492323) (lf 12214919222) (lf 10994736881380318601250))) (node (node (lf 1368199) (lf 9224227823600260169882) (lf 17114816699) (lf 102266795671606)) (node (lf 99516339626131) (lf 6778626117) (lf 3195179) (lf 15034138710)) (node (lf 35736342700049) (lf 14967038103) (lf 3457381) (lf 35736342700049)) (node (lf 3154468903) (lf 8255299691) (lf 1106020) (lf 3154468903))) (node (node (lf 647199) (lf 16980123805) (lf 140204511707358) (lf 13893058618)) (node (lf 47832447049751) (lf 12175328519692063703106) (lf 3506487) (lf 47832447049751)) (node (lf 6644097059) (lf 14698569883) (lf 3482023) (lf 6644097059)) (node (lf 11215908654132681342992) (lf 8389500973) (lf 117657945423896) (lf 11215908654132681342992))) (node (node (lf 3288473609) (lf 69823350956063) (lf 3490053) (lf 1695811)) (node (lf 1261025489527668744) (lf 1695823) (lf 3408201) (lf 1261025489527668744)) (node (lf 12148056197) (lf 69825364451415) (lf 3506557) (lf 12148056197)) (node (lf 12550840499) (lf 131407344681134) (lf 15033663516) (lf 12550840499))))) (node (node (node (node (lf 9518817198302440767492) (lf 12282388627) (lf 202317387923504) (lf 98967589650476)) (node (lf 1812111379) (lf 69823216705567) (lf 3195149) (lf 14362894422)) (node (lf 10404368998033204142098) (lf 1712335) (lf 3244363) (lf 10404368998033204142098)) (node (lf 10847144907794593103878) (lf 140202833862815) (lf 3441023) (lf 10847144907794593103878))) (node (node (lf 4630814725) (lf 1396146124410372118) (lf 8523833451) (lf 12080144436)) (node (lf 15944596496389) (lf 175926223028256) (lf 3195163) (lf 835663)) (node (lf 6375858207) (lf 1744981) (lf 3359067) (lf 6375858207)) (node (lf 59926672416811) (lf 1603340847750594596) (lf 1597575) (lf 59926672416811))) (node (node (lf 9731907717) (lf 12550840493) (lf 208915598884956) (lf 116560447045686)) (node (lf 99516339626117) (lf 6912925767) (lf 3178801) (lf 1835108)) (node (lf 123708011454621) (lf 15101239449) (lf 3424615) (lf 123708011454621)) (node (lf 16040468655) (lf 16040943843) (lf 85772107743256) (lf 16040468655))) (node (node (lf 1433745) (lf 864793395117523100) (lf 3162371) (lf 12483084346)) (node (lf 118209782145171) (lf 1925327) (lf 3522875) (lf 118209782145171)) (node (lf 29140078338083) (lf 51132995575837) (lf 3506547) (lf 29140078338083)) (node (lf 1466419) (lf 138554371817676) (lf 139648178307096) (lf 1466419)))) (node (node (node (lf 1204359) (lf 169328347856916) (lf 811091) (lf 13087637548)) (node (lf 82814444134824463330082835) (lf 140200686117047) (lf 3244303) (lf 1597540)) (node (lf 10478164982626875818004) (lf 663629) (lf 3375445) (lf 10478164982626875818004)) (node (lf 96768164659336) (lf 15101321425) (lf 10200743943) (lf 96768164659336))) (node (node (lf 1105927) (lf 100617260679318) (lf 8255135803) (lf 116560312827956)) (node (lf 46730922074117) (lf 565315) (lf 3522845) (lf 17047347326)) (node (lf 14966579351) (lf 12544200348022960848916) (lf 3277151) (lf 14966579351)) (node (lf 11879686315) (lf 61029808365607) (lf 14227767303) (lf 11879686315))) (node (node (lf 24740957888517) (lf 16980074669) (lf 139105000063196) (lf 12214648886)) (node (lf 1237015) (lf 180325276237832) (lf 3473717) (lf 835684)) (node (lf 8265006124671490523280) (lf 6376104027) (lf 3359083) (lf 8265006124671490523280)) (node (lf 16040583343) (lf 8389501035) (lf 102264782405656) (lf 16040583343))) (node (node (lf 1433759) (lf 35738356244527) (lf 3285391) (lf 116561118134336)) (node (lf 18143619768341) (lf 6241787981) (lf 3375425) (lf 18143619768341)) (node (lf 55528894341157) (lf 139103053766869) (lf 3187075) (lf 55528894341157)) (node (lf 3557187603) (lf 7449960495) (lf 102265050841116) (lf 3557187603)))) (node (node (node (lf 1597603) (lf 12148170917) (lf 2056371) (lf 15033794604)) (node (lf 14161240211) (lf 140200551833775) (lf 3522835) (lf 14227767375)) (node (lf 2214846491) (lf 5839167571) (lf 3490133) (lf 2214846491)) (node (lf 58827831877675) (lf 6913040483) (lf 12080021511) (lf 58827831877675))) (node (node (lf 581639) (lf 11585104751532957909018) (lf 16980598971) (lf 12080431156)) (node (lf 46732801187861) (lf 1728707) (lf 3309861) (lf 14227914836)) (node (lf 18143888220177) (lf 1540282755446358038) (lf 3375461) (lf 18143888220177)) (node (lf 3288719399) (lf 1612349146650951718) (lf 1835015) (lf 3288719399))) (node (node (lf 95118293082253) (lf 16980123829) (lf 1720444884832075870) (lf 12482797626)) (node (lf 47830836387863) (lf 745551) (lf 3408183) (lf 17046683750)) (node (lf 6644080675) (lf 6376087579) (lf 3375473) (lf 6644080675)) (node (lf 4362477613) (lf 8389501029) (lf 10201194520) (lf 4362477613))) (node (node (lf 1187857) (lf 35738356211743) (lf 3416479) (lf 12885737536)) (node (lf 1261025489527685140) (lf 7315496973) (lf 3522881) (lf 1261025489527685140)) (node (lf 10773348923200854310916) (lf 139103053652125) (lf 3416479) (lf 10773348923200854310916)) (node (lf 3959840803) (lf 69826438324327) (lf 13892812828) (lf 3959840803)))) (node (node (node (lf 2483101701) (lf 30239992635415) (lf 8523849851) (lf 139649520484396)) (node (lf 46730922074131) (lf 1581121) (lf 3424537) (lf 1835087)) (node (lf 4228112411) (lf 5839151123) (lf 3424599) (lf 4228112411)) (node (lf 129205167038635) (lf 6913024035) (lf 12482723847) (lf 129205167038635))) (node (node (lf 1122313) (lf 12953542837) (lf 2072701) (lf 12214362166)) (node (lf 117110136283283) (lf 6778691653) (lf 3309867) (lf 14362116182)) (node (lf 10625473221738958618640) (lf 1761493) (lf 3506533) (lf 10625473221738958618640)) (node (lf 4228243499) (lf 7181459499) (lf 835591) (lf 4228243499))) (node (node (lf 647215) (lf 12148121757) (lf 140204511707326) (lf 116560715481146)) (node (lf 84023517546408279781031942) (lf 1695949) (lf 3522871) (lf 84023517546408279781031942)) (node (lf 6644129827) (lf 1810525) (lf 3359091) (lf 6644129827)) (node (lf 12953460911) (lf 68726792429645) (lf 15033630744) (lf 12953460911))) (node (node (lf 5435957257) (lf 34638576148527) (lf 3514795) (lf 1695939)) (node (lf 720660063086346376) (lf 663631) (lf 3424585) (lf 720660063086346376)) (node (lf 1368103) (lf 69825364418591) (lf 3539325) (lf 1368103)) (node (lf 12148170915) (lf 7449976913) (lf 10469802012) (lf 12148170915))))) (node (node (node (node (lf 1106053) (lf 6863008549520194945170) (lf 1007715) (lf 100067101294636)) (node (lf 1812127763) (lf 96114251522628260181950494) (lf 3326221) (lf 1835075)) (node (lf 1286173) (lf 1827023) (lf 3260747) (lf 1286173)) (node (lf 12282290339) (lf 140202699612375) (lf 3473791) (lf 12282290339))) (node (node (lf 78582687194285503361908741) (lf 855784546461073558) (lf 8523833435) (lf 13087703092)) (node (lf 29139004497941) (lf 1441187619047604256) (lf 3244315) (lf 1695846)) (node (lf 12819112095) (lf 1531274456545771588) (lf 3277149) (lf 12819112095)) (node (lf 11068532859376786292772) (lf 1603336999258325028) (lf 1695751) (lf 11068532859376786292772))) (node (node (lf 10268844169) (lf 12550840477) (lf 1711436586065690716) (lf 117659958689846)) (node (lf 117110136348821) (lf 5436399685) (lf 3375413) (lf 1835110)) (node (lf 123708011454617) (lf 1745049) (lf 3457383) (lf 123708011454617)) (node (lf 16040452267) (lf 16846282987) (lf 94568200896536) (lf 16040452267))) (node (node (lf 1695889) (lf 1135012671697289372) (lf 3195139) (lf 138550948364346)) (node (lf 118209782210711) (lf 1925339) (lf 3277119) (lf 118209782210711)) (node (lf 55528357404707) (lf 68725718556701) (lf 3539315) (lf 55528357404707)) (node (lf 3691421747) (lf 1957999) (lf 94568469331996) (lf 3691421747)))) (node (node (node (lf 1335431) (lf 1387137825643986964) (lf 811059) (lf 13892943916)) (node (lf 10134659219) (lf 105015911309487) (lf 3260687) (lf 835651)) (node (lf 10478164982626875768844) (lf 663569) (lf 3391829) (lf 10478164982626875768844)) (node (lf 1400875) (lf 15101321377) (lf 10201653272) (lf 1400875))) (node (node (lf 73735) (lf 104465886920854) (lf 17114833147) (lf 117659824472116)) (node (lf 46732801155093) (lf 581699) (lf 3178785) (lf 117661971955796)) (node (lf 1318945) (lf 1531274456545656852) (lf 3318163) (lf 1318945)) (node (lf 11611234445) (lf 1612349146651181126) (lf 14228185172) (lf 11611234445))) (node (node (lf 42334217805837) (lf 16980074653) (lf 2089087) (lf 138550679928886)) (node (lf 30238247673875) (lf 180325276221448) (lf 3506485) (lf 16912449636)) (node (lf 1335331) (lf 6241869907) (lf 3441003) (lf 1335331)) (node (lf 1450033) (lf 7315742765) (lf 105563317338136) (lf 1450033))) (node (node (lf 1695903) (lf 35738356244511) (lf 3293443) (lf 117660629778496)) (node (lf 13745439023113) (lf 6241755205) (lf 3408193) (lf 13745439023113)) (node (lf 55528357404677) (lf 139103322218709) (lf 3219847) (lf 55528357404677)) (node (lf 3959873587) (lf 8523735143) (lf 105563585773596) (lf 3959873587)))) (node (node (node (lf 873787397950718084) (lf 12148056213) (lf 1728691) (lf 11543543852)) (node (lf 1220629) (lf 140200551833759) (lf 3277079) (lf 14228774996)) (node (lf 2214846487) (lf 6107603027) (lf 3539285) (lf 2214846487)) (node (lf 10994520702001000833058) (lf 7181475939) (lf 12080701492) (lf 10994520702001000833058))) (node (node (lf 1122439) (lf 11585104751532957843482) (lf 17114816747) (lf 138550545711156)) (node (lf 46732801122309) (lf 1859779) (lf 3227943) (lf 138552693194836)) (node (lf 35736342732825) (lf 1540278906820018198) (lf 3391845) (lf 35736342732825)) (node (lf 4228259887) (lf 7449976939) (lf 1835143) (lf 4228259887))) (node (node (lf 95118293049477) (lf 12953428125) (lf 1720444884832075838) (lf 13087752250)) (node (lf 47832447000599) (lf 876623) (lf 3424567) (lf 139654889193596)) (node (lf 2886000675) (lf 6107586587) (lf 3408241) (lf 2886000675)) (node (lf 3288702993) (lf 7315693613) (lf 13892780056) (lf 3288702993))) (node (node (lf 1140957193) (lf 69823350956087) (lf 3449251) (lf 138551351017536)) (node (lf 1261021641035644936) (lf 100344827939109294114897932) (lf 3547567) (lf 1261021641035644936)) (node (lf 12148056227) (lf 8265136760400524181660) (lf 3441021) (lf 12148056227)) (node (lf 3959840787) (lf 69826438291503) (lf 116558702215196) (lf 3959840787)))) (node (node (node (lf 4630585349) (lf 34638307581975) (lf 8389615723) (lf 100067638165556)) (node (lf 29139004465171) (lf 35738356162593) (lf 3490073) (lf 1835215)) (node (lf 6375596059) (lf 14698586323) (lf 3473751) (lf 6375596059)) (node (lf 1053937981860438178) (lf 128658095751330) (lf 12483354682) (lf 1053937981860438178))) (node (node (lf 1140924421) (lf 12953542829) (lf 68727732019293) (lf 13087719478)) (node (lf 99516339658901) (lf 5704818693) (lf 3391789) (lf 14362132566)) (node (lf 10625612834976808796176) (lf 1843415) (lf 3539301) (lf 10625612834976808796176)) (node (lf 4228243495) (lf 109412288176133265261609002) (lf 16912449543) (lf 4228243495))) (node (node (lf 9961593105864873607174) (lf 16980025517) (lf 140204511576254) (lf 117660227125306)) (node (lf 100615582834835) (lf 1794253) (lf 3359035) (lf 100615582834835)) (node (lf 87650737709102135901454371) (lf 68725718605909) (lf 3391859) (lf 87650737709102135901454371)) (node (lf 12953460909) (lf 68726792429613) (lf 10201366552) (lf 12953460909))) (node (node (lf 3288604689) (lf 34638576148511) (lf 3522821) (lf 14227767363)) (node (lf 32437673631771) (lf 647239) (lf 3457353) (lf 32437673631771)) (node (lf 56628540137507) (lf 12913288357382577569822) (lf 3359103) (lf 56628540137507)) (node (lf 12148170899) (lf 7449747505) (lf 10469818396) (lf 12148170899))))) (node (node (node (node (lf 1335429) (lf 1482805) (lf 1007699) (lf 102266124582956)) (node (lf 5570224147) (lf 140200686117051) (lf 3162383) (lf 1835203)) (node (lf 51129505521691) (lf 1958095) (lf 3342667) (lf 51129505521691)) (node (lf 12282355879) (lf 140202699579551) (lf 3506559) (lf 12282355879))) (node (node (lf 9463472261) (lf 104465887019174) (lf 8523833403) (lf 12080242740)) (node (lf 46731190542357) (lf 175926222913568) (lf 3277083) (lf 16913129596)) (node (lf 10671579287) (lf 1531274456545771540) (lf 3211615) (lf 10671579287)) (node (lf 11068532859376786292748) (lf 13134568224772871192612) (lf 1105999) (lf 11068532859376786292748))) (node (node (lf 684626317392527492) (lf 16980074677) (lf 208915598770268) (lf 15033876534)) (node (lf 117110136283269) (lf 180325276237892) (lf 3391797) (lf 16913268860)) (node (lf 123708011454609) (lf 1843353) (lf 3506535) (lf 123708011454609)) (node (lf 12819226791) (lf 16040943787) (lf 98966247473176) (lf 12819226791))) (node (node (lf 1302663) (lf 1564735) (lf 3227907) (lf 139650460008506)) (node (lf 7895918115861830975622) (lf 1053962173398220994) (lf 3309887) (lf 7895918115861830975622)) (node (lf 55528894275619) (lf 12839492372788972978204) (lf 3252619) (lf 55528894275619)) (node (lf 3959857203) (lf 7449960551) (lf 98966515908636) (lf 3959857203)))) (node (node (node (lf 1335443) (lf 1387137825643986964) (lf 679987) (lf 116559775957036)) (node (lf 10403111059) (lf 105015911309471) (lf 3293455) (lf 17046683715)) (node (lf 8117288054694580748428) (lf 123159329751244) (lf 3424597) (lf 8117288054694580748428)) (node (lf 32438747504683) (lf 1013431976714698912) (lf 10469212167) (lf 32438747504683))) (node (node (lf 188423) (lf 1531963) (lf 16980599019) (lf 15033860148)) (node (lf 29139004465157) (lf 680003) (lf 3391779) (lf 15034122324)) (node (lf 35736342749213) (lf 1761367) (lf 3342687) (lf 35736342749213)) (node (lf 8707655931444491223180) (lf 1612349146651181094) (lf 14362001415) (lf 8707655931444491223180))) (node (node (lf 9887797112474236461060) (lf 12953493677) (lf 69827243663455) (lf 139650191573046)) (node (lf 47830433718291) (lf 647245) (lf 3522869) (lf 17046683748)) (node (lf 2617548835) (lf 8255152219) (lf 3457387) (lf 2617548835)) (node (lf 35737416622125) (lf 68726792478821) (lf 10201096216) (lf 35737416622125))) (node (node (lf 1695919) (lf 69823350956091) (lf 3326211) (lf 15033958464)) (node (lf 18143619768329) (lf 5167947789) (lf 3440961) (lf 18143619768329)) (node (lf 55528894275589) (lf 139103322218701) (lf 3375485) (lf 55528894275589)) (node (lf 3691405347) (lf 7449927727) (lf 10469531676) (lf 3691405347)))) (node (node (node (lf 1089541) (lf 99517749035156) (lf 137454121795762) (lf 11543560236)) (node (lf 15944596496403) (lf 7084410014100092207262) (lf 3375385) (lf 14362001487)) (node (lf 4228128799) (lf 5704933395) (lf 3359063) (lf 4228128799)) (node (lf 10994736874783114616866) (lf 6778806307) (lf 12214255623) (lf 10994736874783114616866))) (node (node (lf 1237127) (lf 11585104749883086422042) (lf 17114816731) (lf 139650057355316)) (node (lf 99516071190675) (lf 5704884293) (lf 3309863) (lf 139652204838996)) (node (lf 35736342732817) (lf 1540282755446259734) (lf 3424613) (lf 35736342732817)) (node (lf 7449485359) (lf 7315742763) (lf 819207) (lf 7449485359))) (node (node (lf 647185) (lf 16980123821) (lf 1720444884831944766) (lf 12482895930)) (node (lf 47832446984211) (lf 876635) (lf 3473719) (lf 47832446984211)) (node (lf 3422871587) (lf 104576584825608357357961242) (lf 3457393) (lf 3422871587)) (node (lf 4362477585) (lf 8389501005) (lf 116558433779736) (lf 4362477585))) (node (node (lf 2214731785) (lf 69823350956079) (lf 3482023) (lf 139650862661696)) (node (lf 1261025489527685128) (lf 15906513101) (lf 3375433) (lf 1261025489527685128)) (node (lf 12148121765) (lf 1826911) (lf 3473789) (lf 12148121765)) (node (lf 12282405043) (lf 140203773485231) (lf 117658213859356) (lf 12282405043)))) (node (node (node (lf 2483134469) (lf 1396149973036711974) (lf 8389615707) (lf 102266661453876)) (node (lf 46731190509587) (lf 1441187619047604256) (lf 3522841) (lf 819279)) (node (lf 4228112407) (lf 14295916691) (lf 3490135) (lf 4228112407)) (node (lf 1053944579064422562) (lf 59930162520101) (lf 12886007872) (lf 1053944579064422562))) (node (node (lf 1677795333) (lf 12953542813) (lf 1711436586065690716) (lf 12214460470)) (node (lf 99516071190661) (lf 6778560517) (lf 3457325) (lf 138552827412566)) (node (lf 123708011454623) (lf 1761433) (lf 3359079) (lf 123708011454623)) (node (lf 7449468967) (lf 16040960235) (lf 17046683655) (lf 7449468967))) (node (node (lf 1187975) (lf 16980025501) (lf 140203706269886) (lf 15033909306)) (node (lf 100615985504407) (lf 1925325) (lf 3391803) (lf 100615985504407)) (node (lf 15235063971) (lf 51133398294557) (lf 3424627) (lf 15235063971)) (node (lf 11879686289) (lf 68726792233005) (lf 10201382936) (lf 11879686289))) (node (node (lf 5436219409) (lf 69823216705591) (lf 3547567) (lf 14228676692)) (node (lf 32437539397651) (lf 778319) (lf 3490121) (lf 32437539397651)) (node (lf 56628540203047) (lf 140202833862875) (lf 3383707) (lf 56628540203047)) (node (lf 12550856883) (lf 202317522370640) (lf 138548935098396) (lf 12550856883))))))
set_option maxRecDepth 524288 in
private def p2261710 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c428f44ff8a6213fa243c559090d15162ac85568a4715642a244fd8ab213f2245c57f09150d5e2bf83568823158420845098ac61042257c5650821124e2af8410891f157420843bd8a9a0ef2245c54b0779121e2a783bc86af148c1ab42f58a120bd20aec4af02b9022e249808a80bb123c02e447d890e017223cc48b00b9009623e802488db11e4012400388da000a066c02f01991eee15887ba8ebb0a543ae47e383fe08a23b3c1ff0ecd1dd60f68774830300c40c041838062060a1bec2ff06f9036e01780da87f30a443f14047806a011a188c30306210c3e181830e81cf00dc073439d860e0fe2190c2b30641057e15a815e87130ad41ce41c5860a0e220cec1c503391f9e1f6877c8fcb0c4c06a8332891b123402e414986ca05223f1c43908c11196232800289c713d427147e18466131426ec57f09b91c462bf8710894b040c11b44678206000c23384a48ebb0e0c3ae841308b91ece3d9820a8fbf110c38582108fbb0f1422e81870fb7104c11347d9899201c40ff8224899319642644225806e00e4112437b86f60de4397455180ba121c2b584ac829302cc0a4448d8aa212323ebc41b08851d8e189832681bf08a411380df0ec5078605985c283b707840ed43c588be117418383c507f11f56149829500e1167618983348293052410544c98b3a01c20a4c4c90292110a0cec3c703391f4e20d845688c715ac23180028fa3032c19a47cf8a2e13da3e6c53f0add1f2e18987c98416141e38a832685b3141c16c47c381f212763e1849c8f8f07943e2c0ad04151f0e29884cd04151f060fb82168f7f14e41d147bd86260aec194874707411eee1cc839b0dc51ee613481ed053e1bf43d647b7880e0c9a066c0d1019a1bda3dac17b04551e4615d87908af30c4c289c3270a2614c42bc84428f67103c19347b1888a1ddc19347af88821c7c20147ad81aa0882396c3d30d9d130e16183b0830b061439641d983b2130c02e474f88820e8429cc74f0a711d163a2849c893f0f4c220449b8ad2126a23fc47f093d1eae21686c908660d0435b47a989da0a8a244c48900b91cae06a872a8f4f13ac15147a385861e861c983ac89a304d405384d08e3313bc36b4433885a10cc36745038a060b62286c135054511de38c850c886710cc21687a30a7211dc28887a104be180405387a58bc60d1c36447a3857610cc216825d0c361b4c1ea879187260e8223dc2bb075110ce21684330cce18dc36781e708f602cc30082610c3605ac10484cb08ee14e415d861b07aa1e4223dc42d0866199c31b81e70416133423d85130d9e1e86364833d0d821e7e15d873e8f3b03cc3cdc0cb04511e6605683288a0b0614113446b85b211ac28247978a6212723cac22b044e032c13380f3053e1be637c849a8f2707dc115478f83a60f643c7479187420ea41c9816b0c2d1e3e210826908821c04150478d805e00c4111478b874610142204789815a084228bc57f0a2d139602e8285091a15442724787825a0a8a3c2c27505411c5e38b84dc8f07088410f80d702fe05f437b414b883611020a4c5690ae901860a4806102951e06189833280f70b2403d82c68eff02b4105840f06511df61c983ae8ef7109c11847798de608223bbc5750a1f15a4287477584fe08823b9c40908851dc618a835d06551dbe1e481a88a03140416c44a988f612a2239c4730a1a0ca23b6c1e7041d1dae1c0845c8ed30a441144767830e0a3411247658b0615ba3b1c18700e11d8638a83288ebf1c54107475d852a08a23adc42d08951c9e10884c78e4e131a3acc0b7042d08e621c82388e4f11cc393475788360f7422046ff8dfe0ec23aac3650ea7108422147518dfe0e923a7c5590aed1d360c2820104551d0e3a185388e9708343a4c6f307491d1e29c85590a210a260c3828904591d1629885788e87083c23b84ca895711fc25544bf8ab212fa0edc1db00e11d062aa85358ae614d239fc31306511cf61b284468e770d9422244a38ada128a25ec57309791c0e38185348e7314d423984ed053d1cde0ee817703151cd636e84ec897315b425c467f8cfe0052399c5ad0d2a01c229bc5690a6d195632a859d00291cc61d5845489a3088407984d10afe125a397c05d05b212242b685008e5b089c115812901cd1cae15186fd04411ca638082a68e4f13b4153471f8ae215522a9c5830aa515f638f857c8e4b037411444db88fe136a2c1c57f0af9150e2a185690b051c8e0fb82288e43160c26ac56909a9146e2c185690a350c7618e84168e3f15fc27544cf88fe133a38ec0f50e37131c38cc5730931156e20884430ab61c5e2bf856e8e2b1c24266471386ca110a388c55b082112461898365064d11c602e847109211c3e0b582088e1b079c222820b0e1711d42ba470988f6144a383c1e704151c1638082a28e0715cc276470189da15c62b985708dff14cc29fc57f0a7d1bf627586fb8afe13420afc15f07391be62b484ee8def000c02e84650ada1222234c00308cf11a423346f587461bce26586f18ab214e2377c1e704111bb60f282088dd7079410546e98a2a0a7c279c47f09e51b9e2b9850c8dcb018403182968dc7000c16c84670ace140a370c4ef03ca082423ac475099111be001847108dd1b7e21084408dbb15cc26344c3890e15ac26146db81aa0cd236cc17f07de0eba36bc1d30541) (ReplayFast.packedGroup 6 0xca420583a0872b0e5440f488b82d60f741048889881211020dbc1b703660eba443c2bb065102760b3816f0aba119404e820a910b059c234467f81da03bc33f820a87a310741e884408a7314e40a5471d81aa0794056871d0f8914be2b7814a87af075c1eb852e91070b0c19b488181aa11fc26d80f7022e1eb226bc0d50586220419a840f0816088c26b83b09103148428e84db0a46088c20683b090ff103c19a487d81aa0b0c2ce487b813602ac232487986ba1cba2a9c57f07da154a32ac3a10caa0b1a43bc3d7088d21d6291851090e714fc41bc377106d21c61088209015215721dac48908f211942ae809904150dee1bd865b0682197a1bdc66110e20dec33283d30cba0ed432f4507815a141c2bd8575099e143c3d94507815a1dcc22187c5080e141a438c33d0cbd0ed61da86628a370c641bc83ed0586146a437c27704f21cba435c3cb10d521b60e8852f0e5e21ae20e844090d30fc41f4872e8f5f0f4c3d748678afe0f4c3b2814a90cb0f4c3d187cd8f9a052a431c2c305951e861f687a08f470fb43d14861908a0cda240c57f080a0eb223ec47d0902013a42fc1d7054d216627982a08f6b078c3da44238846216242ec3130661216e16383ad09ef14fc27b4859884a1cba42bc40b07592156052849d893a03ca429c6fd08c521461ea8400909f14f4267821086f70dec32f47bd86260c9c32bc3310ca71b9c28c45a38a3e13322cdc0ad0abd13f63a3832486f7198c1bd83410cb60cf432e83c90cc20ed6161831307260aec3de83a10a6614ec28b84ff066a0b2407683470b950dee1bd83410cb50dee2d186610cb20cf432e8313068e172c15d884f0896104c2188433085e15a4174837b06521e6404a82170c3d0dee15d833d0cba0c4c2cd86530cae198c28886f109fa142c29f851707260b0c1d08331075a01ec1da83f506f5213e19e865d0cc20dc42f580a70236198a426c135064e11de23b80f28d171c4426245a382c2198419e865d068e0c4c2e582bb0b4617ac12f868b0c3d168e19e865d0626168c05383288b47198c28886f10726168a345c68b0f11212e19985d101e5212636c80cc908f07ec0c248458a3e151a41bc83708b1158e2498574854b1c5410541c983a60f6415287010881071e0e381c908b5006e0548727054e006c2b1484380461e62420c16f041920be3d6882f0fc9120e0598482907f029c363883d8da21b3408d883b867a1afa241c2750abd0fee0f282750441046e15d839305861ef439f850b0a2214fc27e83ad07f60b1a085c6dd0dce1dfa028c10b021a046c02884830911135e29184d68def0c6418d86e281a7034c06786f683e307bc0f884648e531ca4223483982961c7e38f8400906f0f941d648358de215dc220483388821c7c1ff48318742102c1924827862a0d744138442905f147c26c482d8bce0954301482b8d8a0cf435e454f8bd2030c2a7482989f615d213ec27d04f611e2413c5750a1e0c9240cc69b1031209618b8328904709b41518113046520160f680d11009208620583b0903f140c1cb8468903b163c2f7872e894b103c18b84a490370c5419248198b661a14397481782720a9a40ac5f904b6184a409c28b04512046128824f0bc902e62fc80b901860052407c36107ae10fa406c1fd0a9d1e363c685968fef1a1c3fb872e90171a7c34485b70e5d202609c8682900f04e423c480584fa0882401c0cb0f6920062ae85028fff0bb423543eb88ca11a424483eb0a051ff6129825f0bd91fee12e825f0bc90ad615982b5082d1fe627a82ed864e0bb4194446b88d614941b34357862a04041af834b06ad1fde15782ab06511fd6098826d05451fce098812101e50d2e18a834b064d1fc605687068fdf045c08c8456827b154409e445386020bfc22947ed855e0ac43884281884e0a041f884548d2302b434847eb84de16a23f4c155046d1d061f684528aa7154c20046f984de1432348c70704de19fa345c4cd0e121e62343c02f005a03d2341c4c70e0d19fe39a82a28cf709dc13c84788cab14d427c463d8a7a0e92046c08d01cd189609a85f88c17190400980090022153a2e8c517092d17063a084008b5b097c2fe45a9884e15fa28dc4530a360cc20e1c1c30739168e15d83a48afb109c13782a10afa15fe1f684548ae70e4c1d84569801215a22b6c3d508f515ae00184bb032d15a600980110ca9159e3d687e504ce0ddc22e4565831e1bda2b1c6f901f11586342869b0b661bda297c1d107961cba238c4710a5d157e0f2846304161b74269423983fe0a4411c455d83d207ac23444b180860202231c1e5044105ce23184690962140c1ed8172802b16d400a45578b1a155a2a7c5990a9d15362ca854c8ab316b433f454b8b62152a298c5b90a6114b62e0852c8a03164428042e78b520b9a274c5a909d10b9e2d182e68027004c173400980120b9a008c01105cd005634380148aaf174400a454f8c7a00522a6c6250029152e34180148a631a2c00a452d8d220052280c60b002913a633d801485670acc00a42b5856a0052242c4e909090176296805c800714b400144b58ace12d227ac56d0a0111962b68464890715b4241447d8ad611f2250c56b0941022e27a808a804b13d401244c189ea1302249c569092513ee2b484fa891f15cc247415d8ae6057226fc57309bd11b6298846c8a3f)) (q (ReplayFast.packedGroup 6 0x196638f84408c8310b422c46298de60e9a306c18700e1152e00480110026152a2f9c0110012004c00a45d583fe1da2184c78b04110b2e18482ca8b4b10e40ff8416896700dc01c822c890f1e443a38886886f1b0c3c886c487d31abc1b885f487c7032c0edc17b04ce08b20dcc891037208c2013c02703b5081601382048013009c0044011804e0042009c02700250c1e01387d481bf009c06f4305804e1f62038c02700e10c0e37a820885f3074415042e38e2a221a170c6f107410b6e0e984c70f89077638a87c4835f08cc1bd418d90761b1a060c1ff0455009e34e802706821a52013c6a5060a1a741a385d5004e1a9c35088b9023617cc056825f0c51021e29a88cc80db12d433d406587d2121a013c6a5004e1a82023c0d50b35009e0368669060618a417c86ab11e219041708267018210840f382e305b610ec1f183d300ca0804220808702c215bc2ba860d0df6137429b81dd043e08c43c8817b031a1a540c581af068a009c02342f987260f4c03685a505f2106c0a583ed0a7222ac2b7883302d614fc2c1807f036e1d042bf812303b10c0e350806d0cd208ec32c86a506061aac43283058d320cf434e430380da19a4127860d0d420b8447882670c82021e0f6839308420f4c2d282f9088208042b7857502ca1bec26e87110a6e088411982310742021c1aa8193108d0b86182830708bd030617086aa80db0304181841b00d90c0e181860d03a6030432086a107a611042bd84f3086d0c0e35280c10c820c0c121865904d210840f686a107a611042b784dd046208cc2ba85370342081c33c85a5072622541d08711004605440448171800612cc0b844378f0a10dc35544e983a60f6441c40c18d4223cc1e984410aea14dc18187870d4a0e4c1d080c105761a52060c33b018202ec063882d09d11e1e35288f3116e0c0e18186a08eef0b0c198456986a20f5a181c6290ad2196421083d3088215ec2798777060a0c1c34e845f0606099c3c347778ad21964355826f0eed15a62b486ab1126099c13a864103fe1aac35283ed0d420f4c0a588af0add224e2b487778d561ddc20d814b0ade160c2bf86a48eef0f4c350430386060c141c7834706820d6c2ea85070d2915a6183830507f21134036c29b00d910de47682a085c30b8c17082db0ad20c141838437050e11822b5c1510ad510fe1ec8440815f02bc108406f85760f4c1928777087d01b6355806f00da0c14183845f112610e414b48f981960cda476c30505b60c1c47648c583da231247bc571088123c6182830711e123d629a87908dff0e4c16186ff0f2123ce17082e3060a0b6c1838421083615a41fc86aa91e30a2c22f479b80761e6c07b48ef83ca09d410f48ed84ce09a421b846091d7053c42348e98de61bba473c1d30b811de60f288cd02d61de242cc8590a7917061ea85c11199239608f80f291c71ac405685dc8e6b1cd4375478b899611d437885750f1523862c084548e371c6c07948df83ca1eb21d4c3d30751237605281350e4d231613f821e8ee71b742b88773041502be057855c864f02b4193480d83f6203224ac3dd1189036e246849501b5232636782750c9115e61b285788aa3154409d486d84ce09a422e843906f50dae3d5836b08952136053884c894b0c54252482d801a20b221bc439086a10dc2b4486983ae21b21f5c30107d5129620384a4908f0aac464451b860221a2069c02f01a50d5e2158356884b109428d482d801e211a37bc2af0ded20762f8881c830b00340c24827883e209a408c811105915a632c856891b71eb426d84ae909b0d9442648d987260c4c16182bb076221d643a832891af0794262820a858f0b0c299853b0a2e234c27f833507ce0b1c18586f68abf09a42af46db880e1b6a46ac2bf02de0e92469c2c310af145c29f8857066923462c484e30ef5221e0568886919f095c307419f833e06ba146c1ff030e0a3411348cd82d60f541d147658eca16a20c2c00f0309232e1c984c291930ae415f86e2918f0e4c15d887d11760e92094c22b0252089a462c2bb082922de45b87c0915b091445648c385760d9420a415d83da0e4c0be819102ca0ec40ae854091830cd4284c51f0a110ef61f3819307791ec61898365014e1ec21bac42d08ba11640e5839d05be0b941df844b04be0dd245fc38d0716020245ec3c50256023245dc51f0a751d0e1ea816b0e860e8a45cc0a70235218616180d510c20eb2418c20301cd105622285750a1e14dc418431f82d6083a159c31f0566105410b42b382ea05e415948b782c20802456c8ad088122d601b8039045522ce0c38293044d22c642283348a8f0f4c1c983b10a82151c2b8851f0882101c19a420187a620d444a418584020612282c2010a0920864108334824f0f640a5408f811e049a457c2270a7e1df60bd877c87eb09dc1fa8454915b10841bd48ab87da0f4c41c48a982c20e8c36148a7814e0d9428948a584be17a2451c66d03a61842450c66b03a6183a44fc67303a6185a44ec67103a6185229cc3d30a72225244dc7630d71226628b8780912f0c4c053836507ba1ec244ac3d307470e4c1d14893860e0c1422c47cd87da1f343be4891891a129c3978103085208ca093c12701cd223e054803f01f10dfe1bf843708b90b9e05980a50bad0816009801100120b9c10282b4911b10741e78440903f) (ReplayFast.packedGroup 6 0xe6424584cf032a07a43e24443815a0d7422187de83df07bc3a4c3610a0d07be05681ef02721d1615384ed00360a920f7c27904ee07bc1f6841b0cf6110c43783cb1071110e056835d088615ec2ba84cf0a1e1f143b8873180461572393c50706c202b408582bd05491a663a280f2854b15c443582a4834704d40d1463d8e021c4a057c1e704de02ba036c06d03010096025816d007e009431e4397842e02540b84329844e032c0bd832882e30f4c15d84410aea143c29b881e8163046c366409f87a60aec38983650aea0ea428785370742102c1cb832b0162027c0b884690d320722390c16107511c661d0881f081a102c3a682328b0f0d5c37145238eae0f74271c5750a6e1e42227c1af07aa23d42aa41af83a6214207dc4050a7e113c07d408587da15fc2c485870b0a138c28f85230b3a0eb41d980cb081a1eec0bd8085018206ba37ac53f072615cc3da871087530aec1e988350751113e22783ac8d4f17ec12d86148d430c4c3bb455386ba110a194c3ed065114061e9879086530b0c2ce8845076505d60bb817502f21402155c44d05360c8c15583290d8d0aae226829b064604bc317807d0bb60aac309855309da15c43ab86c28aa7113414d8323025e18bc03e85db0aa60aac350455384ce09bc13a865f0c8e07e412382450d8e17e4312841b06ca029c221857b08fe1e72155c243055609bc32f451b82721222155c25d04b60aac363448183da0dea06dc02f01b50ca62408328895f0974309448184ba184c36281d30afa0fca1fac26f07e7091c1bd43af8ffe1eda1d5c6e70f6d0d9e00c847c865318bc097c12f0cdd0abe0de83ae825f04bc35742ab8bf218940d1c3650de904be097807d03460dec213826f0bb61a443f881390262131423a869b0d0a16cc36385830aea1d4c140880f06ba146a0d1c12f0346099c13a86c70c8e07fc36182270d8a0f4c0bd87cc854b1b743b9820b06ba20020f7c41b015a1e243938475027215d43eb880f10d621e20d1c12f0d8e106c36188670d8904be357807d025e176a0a4c315062e040a097c1490496098432f826f025d052630981d302920dec12685f9084623720a4c7f104de11d438c413785da0d441b3412f8c4a0a8c27584ed0b061b743e284090afe1b1208ac1eb0ecd041e15782ab0cfa1e642e7407d80fa1b2206cc0a1054a1e4a05bc7490dd901f61a281070d8e19bc05b81150c5e0cfc35c864700fa1aba06bc3650bf101f603e80d70d8901f620d82750b661a6c07484eb0ade1e1415187d702960d942fc8815048a01f40d1865f0fde07b446840d785860c4c20d82750b661a1434d86fb0a2e160c2ce845507ea036406b812f06ca15e437a80b1026e1e0c0f78560825f09d42d9869b01d217e440a824500fa197c27681ed118a0eac2474115816e191c33781070d8e1abc2d986850d3603a419f86b906261b1420d81e5029209d41f9812f098a13ac2b786ed0dd604540a587d7004202841ae836102e61eec0a784af09b623ba097c1e504ea1bec2c187110e6223ba08ac275054601f408a87ef0e420fea083c345020d0276097809c83670fb429f8583090102be21387eb0afa16240eb81d109e6133c27182a30416208c0574107816e191c19f86b9020e18bc12381b30cbd07f60fe8758836707b421386af06261b0c35386c4820f02dc33781070366197a083c64703ca1abc19f86b9062609d421383290bf202cc3a887c90416041c3f04329820a0ca4241c2610c250ca6213864703ca09d42d9869b01d20ca4376842382d61b0a194c4c508ea1374277882300f906ce05b86470cde0794357833f0d720c4c13a85b30d0a1a6c12685f90166120c3a887c90416035c06c813706c6131426684750df61c2427788ef06520a840d982bd0ac2108c0ac8710815f02cc2a8409d891211e404e80ae85830f542a94183829e060a05ac0b505821d843d9476781421d9a3d9c0b510811e4e05088248f0f1b74376451b8a36108c22a476984be09843014767862e1f223a8c0b30e6a0a8a3a6c10906491c1605986ea8deb1c143eb469d8836203c28d43a582c20e92170c511080a0b8228ec5710ea50d661f688e6853300dc01c806700d212cc060829886071024202830281f7145c47c80fa86430d6419044f78d3a13b205bc0b70d9111ce27b82c8851f233430d40b7867e0d1436286b90d5e14743a6828f0f2605ec23980b70f8111ce0b086c307260aec3a888ca851f1b1419f86b9068a1abc317828f012a11ca147c3450d5e1b1428e833f0d720a3c2fc80b308e51aae18982bb10ea1e8a239c3130d561b0c2a082bb08e5147619f86b905860d1435780cb0b3a147429186ab8f461b0a147c3450d5e0cfc35c83130d8a0a3c32f842703ce1b0c353c3930f46148c208428f808a07fc3b387e3051e22d403846a582ea05e400a40b7816e02fc00a407d85460a8403e81cf0aa11a8636b861281f7160c07d41db82f6232a0a0c0bf042d03ee28b853f0662101c205845703b60ec2022c045028203ea306c4b30c1a08b227ec393057613f41d243f387320fcc24788e08d3b1b7437387b28d3304bc09b84788d2b00bc019859d0b5d02be05782088cf302ec06382b48a6305ac30940138f7e1102008c27105f100260048011002614c2183c42d08b5037e45a830701bd19a613383e506ee117a230c1c508c1))) (q (q (ReplayFast.packedGroup 6 0xb0621386b90d86150c362409d813a09342fc409d8d861ae42d986850d3618bc362809d0a921e8a137c34100f9034e036807d0036091c1bd834104ba109c361861303a60b04362407d80fa034c03e801b00da021431586ad0d6209bc2fa824d06f6109c2a186b284df19f434985ab013a15243d186b280fb01f404286ae80fb006c036833d010a1ab435886b3048e0dec2138542803701b403e826f06f60fd400d833b01a509de0e9816b11b9034e226829b06420cf4097401b849a0fd41ac836704ee0d0431285f90036092c309401b83a60a9c00d84ef0936029446e80f901e605ac0b180410d121a7c06986ba86cf0d04317435987ea0214356862b0d6216ac349867d049a1acc2fa839305860d9c09a835886cf029409a82c3007e01041f881e90736082c262853f06cd0ae61ae83150a25031e15c83db059220a422040bb818e02ec00a43a587320eb2194c0d50df6145c1d2406d80da0ca43634359814a0d62194c34106510d6607c87c3092e103c28b853f06b20cc21f8c27701a619ec2ae849c8783075c18687ae80db01b419483bd86821b0a1d7c5170eed0e9643f87ac80db0ca4036839586821b12194c0850d62021419486b486cf0fb41d6435988a20eb2166c6e10dad01f6166829b089a0d1c03e432980da1aca190c0850c550b3604282bf8bae00ce1a085da806300cc01883b081470f6c1d0409381260c82012c0a3004900b601682cc83d70f340f54025857e0092166c07506cd0aae158839483d710a41de40d983d603620d7c1f71019028605081eb0415039601b80e500e1053e09a80a701e502de3f9834b0fed02be20383ae813f0ddc3504085816e1b2c05b814f0c620214324844d11920aac04f8047067a1aea04fc44d016e021446486490556027c0a786310d3e16dc057837b067a093435d85fb058602cc0d988d6810b0aac05b814f0c620c8c34f85b7068e0cf42ee88e30d76109418982c3035e06cc262850b0f8a1e243bf82ed0812008c04241af84ce09bc1bd81ff065208a20a7c0b7013e0a6c12e8247113a15f41bd414b8dd603ee38a879e816f052c04f80b705560aec1038347067a177c35185bb0d1a1af4056810b0f3e13b428a84cf0fe20dec12681af013a17f205bc2ab013e052c15d814f021613b426985410a3203ec166887d067a02da166c2bb021616043f5837b06b2092c30240b787261a5c34086450f0a1f9c05b83fb03ae05f40b7884881f7052c15d82ab013e053c0858581015a0cf416682c301f61e7a166c3590fd61844125837a829f053c1554275849a17da0a7c347067a162c2e985d9015e1aac1bd80b30e99052e04f814b029d07be09a80a708ee1e7a0a7c63305760a6c12e83f5113e185c1ea824706f6109c15084eb09da137437385350e3216b20a5c09f02960aac19e814e832b0f041c4414f832a053c0f7827501aa21f429084db048e1dd41bd4275914a029c3554195829e06540f7c2c306260aec23987a30d5603b445841958276109c1f9413b86260aec1c9813b0232025429983a50f81052e04f814b0555053e31683ed04ba113c308414b868e171c1f6825d089e171207dc13b01f6142a09dc3130f3e142c08cc2c30a2e1f4437a409f813e053c1bd842704de046436685b70d1218c40f3813b0d221fc40988139098a11d426e85830aea08cc22a87d306a61a7209dc69f0b6e02bc36541198232052c31a87f1098a160c3f586d082330aac08c83470bc10466137842707a601b4220856f0af613742c184f3099e1f4c15082a30232075c319870703ce0284059823302760d4c08184a10959053e04f822f029e1b342db86890d3e18c413a81ef0d9602b420d83ed0afe16242c084f30ae21dcc1508195054507be34f86890b6e07bc365427585560d1c2ee414f829e09d431a86d1015a046c0c642798262146a13ac14f029701b41e9841b029615bc2bd85750b0613cc26784fb08a60b340d7c27704f216ec34686330f121f140b781670aba0ed42a8885e829f053c0d785e0813b13cc26782a10546075c0e8809c835f0d1c155414f80da0aac1a385de80db0fb41e9841b029614e445588330ade075c0e882fb0a7e160c3f384550062053c13a806c834712d40c0409f813e0fc41bd81af0d9a1b2c13781a3053615f4221889c835f06bc368837b04de109c24f856f0af615d42c184f309f60b3622a82a105460ff415d817101e20b320d7c37b084e0fb43f585890b02161427985710a8a1be40d7849f0c32096c2ff43f18536090c1f886cd0c2a2274093857b09e60a9c09a82450bf50fc61f886d103f21c821f8c243048a138a04fc2ab09d20dec35386cb05560d1c1378427040e17842c585cf0ba6148c2b783f10b060a0404f46a78fd616042b887510d9a049c3aa86a68ea30aac21387eb0b0215c41a38523893e1782274c1f90ea1138e27185ff0bf6148c2f244e387da138c36684e90c29138e1f6844f0c32106c38983d309c51d461a385e10bba1c8620d83978e420e5a2a1c57f0a861e8a239c62d0f460b0c239474d849a170a3a4c24d0bcd1a6609a80a70d321c4a2a8c131100d110e12d85fa87e3106c2b7857b0b0613cc22a87d305420a8c1f8811903ae15420cac80f06ba0744098819483df0fb420d826f04ee09e40f781d70cf6110c3a4819587ae075c24484b903a621a427a856f0af6) (ReplayFast.packedGroup 6 0xf0c11c80930b49045e05686bb07a6034e243840702e1018e03188b310621832064c17d0fe1015627785750191014608b88e4809f1e7c32986a08033001c01482670032104c19e862d044e18c4319817b07a61bfa00cc0070c46164c31380290432021400c8135026204e414e804f083a107c210837b09ca034c0ac83d907ea007a027c01904ce116c1f2829d000e18c41e986588033001c133876b0c5a00a422e8377009e10841bd8019054e13ac28b809d0f0100660038627036a074c00c8054809f001c133876b0c5a0c4c014845b07ca117407488a70bce047c02781b500a1047e00382670ed618b418988a708ba0ddc136811f06f60154153889909d501560e980d2809f0e0c0278051854e13b42b8849f0c61013e0e681d303ae180c282804f0c6215bc29f805104061534073838d07160154258860c80a3089c3be86328053001c014826b04da09a430e87f108ea15d405685970c7618fc3a983f106c221ac43488090e5d00a6014864704e609c402887c70d361a142d9847509de15d443583f507e221a440b881880a3001c317802986f610e4028841f080e102400382670052187431f863b0b2e02b43e2876b08ba131426684cb08ea19141bb85170f2e1c242a285750ec60fd40f8843d02f221a41774029883e1074204800704ce09c413980290f8e131426684750df6145c3cb87090aea1e341fa8178816f107c20e80b682f305e417f876b01c505e60748323020e02b420f841d033e1fda014c6270b26188c3b5862d08ba03541bb8781005214841fa886909e613d40bc405186f610e40038267010a014430e863f0c76165c056876b08ba116c322837707ca0c4c4538507057217a41b0819f03e213940dd82d70a060b7c22083d90492181216fc0ad0af615d4267850f0f8a0e9c39f42d790d60f2c2b7857b0916133c20687c4856b141c1b080ad0e8907c608b811f1095067e2838361015a04e40eb874480a3001c133827104e601420bec47501c313bc2ba80e080a310e43b5845d06ee00a443583f507e2110402887e50a4213cc26787c70c4e164c31184f507ae05e613c82a680a302141fd84430c5a1a5c02883d70f8e04e426340518d2e01420bac0ad0f8e039606a871a809f189c2c98623089e18c2014c57b099e15bc28b87e50f8e18b2003c007082610640278028817322cc046404f800e104c133804f0a0a089c11480cb01ca114405c8189042d0396133804f000e104c1148227067a22cc074808d878a06241c1808d0f81013e027837b000e09a420c8413072e1922071c2fd10ba1a5a070c3f1019321ac1fa80b78e5e21a440b4007809e0dec1348007010a193c0fb837b084200a604283970d9d001e027837b04d2099c0f8872301960dec0be80b7000e024422885f8800f068439181f706460a6c07480e302ea1f0412d80c900c200a400388b301ca077c258830f05ee0b7c0cf40b786f605f421d829b02f20994048c72303ee141405b809101c2105c1c482e507861182112c1f7044e1c8c22e845b038e04ac0e282e5073905e621d829b04ca1c8c07180b7820a07dc1128505056a02dc0bc87c085a31c8c19c845c83e3099c134864702fb03a43b5845d06ee0e0c0be81f70e46023411381890f8105f621086450c92192c24f856f0a2e1a82061c4210326064443d8424809f099c027869b010a1aa421c82ff05fa1dac34b82450be2029c1b287bc816f030c2a782250569027606585d480a31a042d7872e809f014409a809d00a20a7409c8131026a08bc04280b707b2013c272815907e20f441fa801f048a17ba00fc1bb03820b64242801f097a1554200415983820f6438f404f848a163a00fc1a7034a007c02740b780a204d409c813104ce09c40be80b707e20f441fa8245103902de06a832f04e204e409880850ade145c3f286950b3a1234156852b06fa0b4416b80d506260cbc13881390ade15ec2ba86fb0a2e11fc28787e50d2a115405b8279083e0d74055887b03e205642ad417d810a04d40be8439048a1802177c1c1080101461778365014e0bcc02842ef85de099c04282f3054e13ac27685170ae20fc41e883df07b2110420c845308aa091430085e90e46032c22e83770f01115604282730fca03541be859d0a4e0ab427a4453810a114a221c68508861a3a229c26702fb08bc122817d0c021dac2fc43df86c20f7c394415982b2088a179c1d305df099c04e82ef09da0bcc0da82a685df0d9405380850dce1d8c17742f380320272177c5710e261064121861b00f3184c3b5861080330d94053801900a30a9c27686e70ae21edc389401988a200bc1b280a705e615ec2ba847f0956143c07c810d065a01e400c82ef00a10bce228802f06ca029c38984470f6e145423f84ab01f2043403c801905e60142228c699080e2132227c3f1111a1cbc1b083db088d110e3b58680884b0ae4176872e87fb0fc41fa886887f716fc2d985af08721daa1fac36110ed0fc620f8552874f1cc43c441f383e606443bd435983ce1a2c38342e386ba206a10fc00b000a155a0bec65d048a17da066c21f044205fc0be80cc859b05ac16642c1881a0e9a137c5130ab607cc43d40d3813a179c1248602813b091412185e480fb0c4c17187f0803701f419d801a80db1b1432382c30651006e069801b00da09bc04e82c106f50c86269816b0f0d)) (q (ReplayFast.packedGroup 6 0x185c09d861480eb0004122837b084201d440a809d83a60f641508701115901d60fb833d072e1aea02ac075048a096c1bd800108420c4c04280070c76165c31f86050c920f640b8809b00a9001e189832f01aa07b4110882f11b6134c26c82ff0562137c373851f046208cc34a800680f3074c1ec82a109d613b437d857111121eb203ac24504b60dec03a833d0c8a1e3c3084075902a1e3c323405588420004220856f0af615d426e84f30a1e0a8c15087f50272073c13c84a3018608c411a840d02060d74137402d83ee22d2003c353023a0eec0ad837d0a4e21ec3fc400385460a8409883fc8003001c042800100ea18dc01680850002015403a863700061b54333824b0c3609dc367407580aa0214003800300021b5413382470cce09a43278723019607bc36740558002021430080030daa097c31b824d010a00043338007005b01f4367401f815a00760f387c8800f000404286c90002021419e86c080030004189832f010a099c00f843308ba0ddc1838007015a0c8c074801d001e0dec3f881e7098a1f2428b835b0f021d6c06583bf06921d74071400f88ba0c1c2ea808f0256092c11c80e7001e067200ec085000e007c2198001005a015414e8139026a02b4189826708ba0ddc0f88179040e191c31f85e906fe0074126837104c208141bd875b0c0a0ba413587f103ce0f2432484cb016a05ac25f80c8805b03a4191800700020214133801f086611741bb8313015a0cbc42580cb005a17541bd81e70f920d6c3ad8349060e0efc074838301c500b60008007015a0c4c0428267003e10cc22e837710960354323837f003a182c08686490c0a05ac07d878880531c243cf401d86ee0c1c1df864b08960d6c16187bc80030214133801f08661174183800701d200a404e837b04d609b403a8135053a000435c85f707060dc408f875a800304e409a87f1099612fc26687090f2e131426e8219060e0214219845d0ed60e141c385b30d36189413c8261094601e421185b50d3616cc0f380ad000217cc1df80b1089603d41ad81150f920cb4252801d03221582000c2e9005a0dcc07a875b01b60f2400080c988fa06a203ac007013a0dec136826b0052099c00f837b0fe2132c37884cd0f2e086418380850866117403a86b906fe0e0c2d88697015a03cc058854b01921844086c36f07c21d6a03ac08508660c1c3b5845d070a16d434d838706f61fc426584bf099a12a43cb8219015a03cc07c80b10be6053c03c826107c217e4225835b022a043403a80da829f1a6c103829b0342108c0e9802d04c502c61df83f7089601c41ad8073022a036a016c10505d20dcc016876f0eb502760428267003e10cc19180290162092c03c801f000e108c3c484cd0f2e09342fc809d029d02c622e830701d21dac049c3830126038a014c01f010a099c219802906f609a4322876b003100a600f808504ce10cc0ac80b1005219120acc13502b2093431241598ed609d2064c6bb017305ac2b640b1800e0794133801f010a10cc16d824b00f1007e00380ad0006007c35f80b10da101563e384c50a2e1bec0f285668033197c1348646800f0064197832301d20d2400c80070172032430e8267010a10cc22e837706260cbc0ac85e7026a029c4258019000e02e4133832f019218740ac85e7014e032c319822d00aa18c20acc085086611741c1830701d20dc4225811f877e038e031839c8193006400380b904ce09a430f80d5010a10cc22e83770fca148423f814f0e9102e605c80e904ce0cbc0428433011902e6123837b04d2097c32485e9014e046c3254007800618d400c80070006099c19781f7044e03a436380238e4607dc05c40078006193400182690cca001c06a826708ba0ddc3f2852108fe053c12285fe803300641348267010a03a40118433019218b4322808d83ee1c8c1128227038e0232064c267010a008c219876b003218bc1338269010a10cc1688085086600a63b586468047000c35f801f80060cf436340198006001c00c862d04ce1dac317401986f6091c00c80030d8d00660018019048e1afa00cc003000e099c3b54007885a10e43324003810a001c00185bf0d5218dc3478029010a000c00386370cce02b434786a90b7e006418981cd0046067c283815906ba0d841b28601003e092430d401f836a007a02ac17b11b1008e0038085000618dc0568313039a1aa42df827103ca1f1c06a87c9098a13341ae85170f2e1f94079837d027211c200cc003010a1b040428003067a1b22001c00300321a6c34285b3004600a6135826d0191008e00180190a0e0d942fc837b0046000c2d986850d36067c0148219010a074c15a813109ca070436285c10d85008e12486128033001c3178003803202b401482190046106421c837b04d609b43f881e7098a11d43f6833d00aa05e400182ff02b101562ba83f10b5e1a5c02a40a185fe038a011c01900520864133832301d2047c197831308ba116c1bb8023000606c4135837b01d20e741e38239011e1752011c2ad0cae041a001c0ad02f20c4c0e6832f010a056407185210a32133c37380a10f121f143f8873f03d20a14011800309cd05e619786950ba21a1a0acc50706ba067c0bc401f87b20564435801e839b048c0f8417d8e4e14643504179810a139402a84750fe1047e133876b0032045c35e4093878e) (ReplayFast.packedGroup 6 0x16cc34d8685027204c4138829d091212e406484cb08ea12fc277857507a20f642238441016e0bc40d381a902a20662064c6ed02c60322057c0db067a01e4057862c81b704e4098800104ce09c414e876b06821a4c2d5862b0d5a12240f280d509721ac41ee816b0e1e131426584750df612fc2ba8223034a0f440aa819881130f7421081ed0726088426984df0a6a15c4247823104660e842228089069a064c0c8884681931bb40b483b48187214c36b40af859a1aea03ec07d010f0dec04383410d8e191c049c78f0c25021e000829b0c861abc450833d0f721ab203ec24500fa181430e81d3054e13b432580870c9101f604983410d8e18bc342869b0b66184c1ec81d300f90286133886d08b60ddc1f288608127000414d86930b5619f430786b50c5622841ec807d854e1ca427684f10dba15c42a286eb0dda21ac22080990152058c20f86e305d6100a02ac6ad008f0394375403f90a60a8a014c16f1109000e15e846c8003021401486c9010a00a419e86c1000218dc05686d302361b3a000c029010a0cf436080010daa097c30086cf11721b4a000c029010a1a3c35485bf00021b4c28086ce8003000429e853709e615d40014029808e00fc317803f005204d400080a10d85011e01f86c5007e00a405381350002015441f86c3095e074c049403f815e0cbc01f8047010a00a407480c3107e10cc007837b014e04d4000808501921fc403e8179098a133423a86cb0d3e145c3cb84ef0d420a7c3f980da819318cc08d8630818700fc01480a706ca03ec27b80e2816b029c24840af807e00a409a8001067a1aec31680a18576042c3d4403f808e021419e802901d20284057883f0866003c1bd81f704ba029c09a8001053600fc08d879f113e1ba201fc313014e04d4000829b0b6e1a2444e86cb0d3e0a7c3ca82c309d613b4277817b0a2e14fc373849b0762167407c839b0732033c01f82ed0b0d02be01480a7026a000402a40a1867a00a4053813500021af402a883f0536097435d86111146024e1ea829f0e061e42023c09300520cf40538001026a02d406480470185024e050833d0052029c04980af0c96030e08d8648815f02bc1f940938052029c09a80010c8a1a5c34086bd0d760e4c15d824706f607b4061835b065a142c049851481870a6c3ad83c904ba0e844518738808f000406a804703de18c205ac0a70c8a1a5c340862d0d7a030c38240af800207b406a84d0814300a40538135000220fc02ac365054601541d584ec81271bec23f80b501f1015631e82a2805300a42fc80290126015421d824d06f6120c00087f108ea13bc2d9869b0d0a133438484c509ba02b40e980ae805303bc0498055014202b4042843301d20cf42fb800f0bd61fc426680290bf5003e148800e8143024c05680550876000419180e9049a09841bd87f103ce131426684dd0a2e1c2419e811506261d8c17681070141045604987f108ea13bc2668709098a137405680550876000414d85af0d2e1a0430888a3015f0a7c098813903ce02bc1188233031e12342538525029204dc3e440a1814202bc388823104660eec1a8846a815f10a421580ae81df024c02a800101de17a4023807481df03bc1ad8115015a191c3e384cd0e120cb415d86c281df045412680e10f8a132c378875b0792098430980ef0d850456042843300020a6c1b8824d04c21d6c07083c901621f1426684cb0e121bc40568115008e1cfc15d8648822b184435d80ef82d611ea058c76b070202c4092864103960a5a070c1e503ce18e2058c76b070202c2049c0930c5e024c2f380550ed2074c00082a106e21d6c1e484ed0a6a18cc3c8863081630e3c37282f70621024e02a800104be1fec0e985fb016217f202ac05501261b1c31a80ad1079024e02a80930c5e02b4342869b0b66038427686dd0dce15c43c487c507ea103c42182a481c316cc34d868500020a8c150813103a203842a884750a1e1f1420783a70f31033621083588127015406680fb064603a407784ed0dba1fc41bd843905221dac22d809308b903be02a80fb01c70cf400082a30542141c1ae836101de04c434686a30b761af40e880e310d103be283836106b602b419180e9022e05e407786e70216041c3cf82bd0d3e0a92077c2c3062604b428c84f90d420cd41bb80ef05960e3a07dc63301f613b4086c5350a0218c207dc6230b26189c00082a3054204c41fe85750c6214dc28040e385be1542066c05500020334323862f0d0a1a6c2d9859b0f8e1c9c068847509da03ea066c001010a0cf4066861d0c76165c31f864b0c8a02b4393817d0a0e13b424c87f306ba0d84150837d10d20b7c29440cd80020334071859b0f8e011c01780d108ea1a5c34080fb80220382071c0cd0002189c2c986230c6618b443e82a305421464098857107f9036e1618313015a131426685170a7e1e5c38486a10b3a223c07c82ed0696033c02087bb06fa06dc23840cd89da1b7427585170f8e18cc43e862c819318cc023864a8187079426287c30df602d6020803f0199015602a85ff04b618640e980010da21b34058c3d510b21e4202ac055016201d42fe81f70bf604ec1e984210dfe0dec0bd8291044d02c602a8001010a17a405880790bca090c1bd80078842001a058c05500eb17dc19e85f880ab015403a8001048a0dec210825b013a)))) (q (q (q (ReplayFast.packedGroup 6 0x79c383849d098a032c29f81db045900be1a0837b0842079c342869b0b661b0c1e983c1093e0c242bd816f02ce13cc26787f5076a09ac17c4011804600441a0800f053603a4117843903fe0a4414685d5044e05ec19d8249011e01843128239033606ac0d6839d07f204ac18281c505ba0c74187839101021e6c24b853f0d8a130c35c4011805a003c0d0804300aa0dec070803f0c8e09a43638421005e018c09881390152026407586850d3616cc35c84630122134c37d82310dba15c4275820910d600442b5403f8682008a017c269007e00bc06a86970d0201f2031c2690abe00bc06a80d10d7e1a5c340808680ab00b403c80430046014e1a085f9014a189432380470d71010e19d8022805b008c00780e9005a0d0419d81850c5e02ec02a402d8046003c01683410c5e096c312800101b6006403687a6805b008c007824306cd008e00086b5004600b4000809501d2003c02a862b05ce02a404c8043052a0a4c399807304ce17d4124837b01861ab40f384210cfa16ac34981a100fa04c407580f10d661ac41c982c31182031c18c80910372151a021c0e90002003c02a862b0bea09241bd80c3030a1ab433e85ab0d260684046807d025a1abc04e86b300c61ac40ef80530142104c101845d0ab2010c45f40a18452089c047817b021e232c1ad851d0a810236074800106f6030c210826b04da0234357406380c61cca046c08d013b01ac1c183c4811b018c399867d0b561a4c039848908ca1acc3588167040101560bb87c0805b008c04a80010d6a19f42d58693001e0684074864301861ab406a805505ce02a404c81e50bea09241bd842104d2237c26984d90dba137c28f86ed046208cc0a8808d026200b4233408d84d201f202ac0010c5605dc121821706f6096c0f182690bea1eb437e850c8047000435a80550002030c356800f004619f42d586930d661ac41618393011a04d409881390bea09241bd842103ce1c1c06684c509960c6c18c84dd0a7e1bc446583ad11aa06fc24484a308ca040c3f4408d8002030c356800f004619f42d58693034202741bd808d00f9027621c82910baa11740658377013a127202ac00f00021ad4011864301861ab406a855f06f601540008135049217d202ac00100a9008e00080e90c56090c1bd80a10c86096c2fa81350186008c062c3d30d610286210800104d207b406486ad0f5a134c2b8849f0d610276207884a8123021c05481e70842138426e847509d615bc37782a1088207441eb83b50632054c249408783ce10843838087098a11d426e84ef0aea08cc150856908810236135826d03ce108438380870d06131423a81d709ba15d402e886b088212ec1eb831906a2033411b815b032d01f60f38421054613ac27684dd0dba15c411882330e0e1bbc3a9844102a20edc0418351015205ca03cc249001d00b61aa83530665003e046800f00f201f40748341030a024401686130bf21b14361862f014a108c42788cc805b10b41a0844d03ee00b433c87c10566062420b8129032a057c1b583c3038a1162048c07d001e01e41a08625011a17e430983410d86024413b862e812307dc45981d306821b1c35c86c507b20b0c153809d09d61c8c1e285170141023619d800f800201f403c80c30d5a1acc2fa81350c1e03a43588393012210b4007837b03a6031416181f7011a099c14f84eb0a2e14fc46583ad02f60f9411586410143032c1bb83368123000403c86b1018601f435985f5026a183c07486b50122008c31580a502d6084426586f10745008e0fb8349013a008a043c7530e161c1a03cc079014204d406480ef010e038c302861d04ee1922071c0c901c604d41a080e50c5d021e1a082470c8e0dec13481ed010e1cac30840878002074c04380da81df032409a80010536190c45086ad010e091c072862a81930cec061c001067a1aba050c07d000203ba043c7b906f501e603e800101de032400080c3000202dc09a8079026a074c15384ed0ae213ac28b83410d860cec362849f0d720b0c36d407980021abc043833d08721acc35686b10726028403c40ef8bea0d042fc40e581aa079442a40db8d5e0cec35c407d80fa097c126837b000202dc00080c506821b0c31780b10d890316358862b0d6602c60b588e9119901f603e80af800202da04ec26705220a8c1bd84ed084223da03ec07d07b20f5436640918d6a0f74358407d816201f4209841906821b1c36186850d3616cc0e984410af615d42678537015e18bc36280c51152085a03ec07d01620d0436386c30d0a1a6c2d981d3012218bc0b5878b015d02461a08219013a0cec13380908163000435a807d000203a435786b10d6602c40b58303040102c619e862b03ee027413380238046089a057c16b07ba222c438857b09e6130415382a1034a06ec2a8407d800202dc00080c300fa02c4126837b01b609a419d80e311be134c36e80af0779038e1a086b881b7097c1b340b180fa097c000862b085a041414d83e90d5e112c12680b106f61ab413488df09a61b7435880af82d61bb2049c421087d01f603e8001015e0dec06180db01261b1a06dc00101b60d0430740db80021e3c1a086b4815f000405780c98d6a0d0436340af800202bc061c6430682191a057c001015e02de30783410c2502be1228439045e02bc31780b701861b5c0758734816f) (ReplayFast.packedGroup 6 0x5c32f80210bf200b400586b906761abc1b280b305760cb438a87068017005c32f80150c5e079c01686c3004217e434d85b300161abc1a285db00fa02941c982c30e0e033426284cb06320c6c29f86f1119600fc44a88eb00c9005e00c866f047a005a010c017003209543374019803200dc1a285da8033005431780370bb600b43578025004217e405983650e7a15d42878018804300841248016804b00b41e986c28043008401680150c5e197c210870708ea15d401286c2804300dc2ed807d0cbe005431781e7005a108434d85b30d860cfc012820107261ae42b785750042059c161853f0e2214dc01f8062804b127c0164017802e005431740178c261b0c0b5802d07b2004a00ac0250bb600541a286ae802b1b0c01680250bb600540fd83d30576005c2ba850f0a6e11ec1d081610816085c04a80bd01ae0caa00cc33f1135005e0168069088d0056361802d07a600942ed804503fa00540a081f906f610840f180bf0f82005c2d98685068a1abc15d841506ba0d941b085f9102a094433781d300320f041d4865902e2072404381650226020c1f54045808a01f2034c8ad01ad0116361802d02c214e436480690c8e084c10a80250bb600b421d81770d4a03740398045012101a601686c302c2225429b85750a7613fc299853f0a2e0e4c1e980250bb61b6419f86b9068a1abc16182bb0d4200fc413807b005604841fa881880cf108411d837a804b009436140558de20192012c0250d5e0004337824f0c26009435780010cde00b411d825106f617e42108098804b00b419186c300fa036c01b866f04760944127837b0bf2184c2108067004a22dc3234025805a0e4c0128421058616cc342869b01aa07b40ae88c1063611a4044827f04fa1b24020813300aa125c07b4067805a1b0c01b866f04a217e403e8393049e184c012823b06f6108419180db05860cec07485b30d0a1a6c04a80bb029a20b432380d503da230418d846900ce09fc044406781aa0b0c01685b30d361b2402a8089092e09f402080f4806f006c00786c8805b019c337801b0d9200dc36180690c260f54033866f00361b24363802d0c5e1abc00085db067e1ae4189807d06ea10dc1bb83af0a6501a6363802d04ba18ba033c6c7005a094c317404f83e601b201cc3ef055d00b601c86af0d8e019c14d8085000200b436485db00d2120c2fc80b3067e01f436186b907260b0c3cf804f10e6142a034c0390d5e019c00085db0d0a1a6c361816b067e01f435c839305860f540e98779119a004415d83130caa191c29980b3023213f42e0830b069e0ee4235406780721b1c357866f00ce176c05686c30cde01f41c982bb04820dec0f382570a621d2a033c6c3067e1ae4120837b03ce095c12c86130bf205ac059875f0f3d00e636380390d86006c337807d04ae184c12080b106f500e636386c9068a176c01c8257001e19ba01cc6c700720dec30981e70d86017e38784cb0de2233403e4039848219bc3648037868a003c2ed402b8586167445d8790804f145c29f8820800b0014038400d800a009a005c0b306ca1f2a002c00d000a002c0158014806b0b84192402b867a16c41a080370b4e00ac0068005001615641a3821f006a165405680510f3e16e201ac0010b3e00dc06a8039006a16842d3802b0e6e01f42dc8591118e0aec1ea816d02ca0b1c3c840378b320034002800b00be00dc296828b096500de04780370b1a0034002800b068e005201bc599006e00e404685950102003400580050ab208b413387f1098a160c04e405f8b32017c226829880bf0034002800b0a5a1664034806700be16d405083410e65028601c800d006e0d1c10f80010b3e0a2c116409d8b5201f2047c00d000a002c1a08014811b166400281af116902062cc806900ce017c01c80370182132203ec6c5068e177c03e8633011a1b4404085fd072a1acc1b2809d0a2a143c26785750f8a102422283d30d9502062ef80810ce61b1411f8663011e023436885df00fa18cc3f884cd09961c2437886cb0576221c2058064813b01f431980ad065a0aec365408d8bbe0234362808f1056177c03e8633015a090436586630f3e079c0ee407d81420274339801b00fa1b4a050c3470d89027636283470bbe094c368823b0cc61084127861707b220ac12885fd0d8a0d043d886b281330d9424a4011802215b2048c5d504c9023e1a086b2811b0204339404581ba080c02280de810f08cc38b84408103006c00786d280fb003c2ef406587a60e8202ec42703260192028c0d5015a079428585150df6145c267847f11be088c2ce820d01ea03cc02881bd00ee017416184b7030501e60f384270e2101ce145872480db109c119877b01fa03fc2b2406386360c6437b884701450186379802e80270c24181840d0025015606a85170652215c334833680a71f1c2d1887c808f0d1c3374043850608cc08e8456807f0f9c1d2402f83ce1c3a016c7ab085a04ba011c01b0d6e00042f140118e8e1e7a007c011001e00b4130802f007e0d0419d824b06f61ae40f386250bf21b0c36280a5004500fe008800f005a0984017833b00a500be016825d06cd00b6000826104960dec12e86af000218ac0f380e90bea0b9c09a833d0d5a011c32186b10d66008e01f87c300861272008c023005a0d04008802f0d8d010e133867e807f)) (q (ReplayFast.packedGroup 6 0x8a04fc435004501de00080768117033c045405d879a0172047c8cf0017002c335400f8036003c011408d8ac61102038c07100450226052808f0029020e05380a50c5501d604184310895019e0538356805f08c4119818f0111009e1618026803f007c00a402380ce008c26586f1011a02dc03e40238d9e01d40338637011a008c01786770482199a046c075004602f433b40758f4a1b540338637006e1b3c35b807d07a602b4069402d805a005600a85ed0036180400780250b85005603e85fb002a17ac02c808d07aa00dc2fa87910a6614fc3d18074811b17ec00a85eb0c0210e4143807d011a00dc2fb85f500b20f5404f404b815a0d94025832c81930f7415d80ad02d60324443840f081618a418f40c982d60f7428a8511099e1bc4160831e80ef02b403b40ab8bc21afc32680a70f3e142c28b80aa812f0aec05980968187032435840af806e02bc06b804700760344061837b019a19d4210803f01aa0f4c33840d7804a034406680af01ad036e161831305760e4c192850b0a2e14fc08c87110b3a232c10d85c881af00ec00085e10b860d9401f85d9007600042f080170193032433840d5800219b43d885ec804700dc0128022816f068405b401f84aa007a068c25b003d02be127801e812f10841b2832d0a2a143c2678575015e1db2045c1f501fe025c18d808b0a420cd2061c243003d02be057839f0e7502be28785750a16059c0b7842103ce1cec38883cf07b602ba034c03b0c55007628483308023007400885c6803b034406640118bba00dc2eb803f0bb20c4c15d80d50b96034400f80110b9a006c3d5801d08960f2413085c305ce030c383401d86b601a40f0801c81ab0344125801e81a30afc00885cd00361eac2f185dd07aa00fc2ec807d013f0e4c04f406180c202e2008c5dd017a00dc01f85d90bae094c2e3825902d6170c1738010813f1e4404f8532819b097400f40c98002177204dc5d900021ab2023c0470b9901be1cc81ea80cb01f404d86370b2600942e3863100de00fc01b862d0c561e8c0328540815721f403e409f8586145c29f88370d41026e04d80250b8d026e064809b0c3a0a2c01f862d006e18ac2c9863100de019428c807d013e1f7204dc631019a01ba032c2bb06261b9c29a879f064a0b8c03280ab01360d8404840cd807e18b401b862b00fa21f408685188193003c310406f80de188400d8637004a003c2e3406f806e18ac01f862d004a171c31a806f018f046c03e406f814e09642f34059847a007a00bc31305760c9400b806e809f01640c040158bde17ec02780c70bfe0f4c210803f00fa17dc1c982c3006e17d437f82bb0f220c4c2998655005601bc388853f06160d7410d81570029031e14d87fc809f17ec2f3804f00f902f612b801e809f00dc012803f0bea170c2fb80ad0235010e0218281009e0fb403e409384fe024a05bc0bd0d9d02be18b83150129023e12c825f049a1944310867100bf079c02f4059896a016202dc41d083e016a027c401009e0ffa03fc2bd0129013e03f808e8097145426787c6803f01f40638619015e013c01f80370c22183c18980b70482181c025844b04a60d6c00f86028097031c30c80af006e183c02784330c2a096412985e50096180a05bc3c9007e184401b860f062602bc02780b70c29031e30a83d3007e184401b860f062602bc027807d016f046c24380a7102102be02780af0c11013e01285c48097029401f86110d5602da024c04b009207b402740938eca024a061c4cd09961c24378881e81830f540154089820203f404440bf87260f4c210874e817b0a3c31b40bb83ce1d0a058c49303d502a630e82510bd102861ee816b0025019e05080250bc6000403340a18cee094433b80a90daa08ec05040a984a619da050c6670c0200942f18421007e00dc01d86c10e5a1ec2033c0370d6d0116022844a80c70fb429f885703660f8c1d9404180da112a01dc00b0cd600ec12986b480771ac4050860f07aa00ec35b841b0082196c049856f0aea14fc29b807d07260fb43d083a1058a20ca020c00b047619aa01dc00b0cd600ec11d865a8077002c335803f0d5a00942eb8067089a1ac4050860f00fa08040b0816d02ca00ec32181f71166204c14588bd0f8100ee16183930b5619f40f684d701aa05fc0bd88c106320c6c23485290076010402c837d061a220c3e78862808307b41c988051102135429e81eb00c500ee01d804103160164088800c814703fc08080948143002c127866a8017002c00d86b68017009400785d6800b02140058004813b1084386408d80e2117203bc1e70416131437d88050f5a05d438e827b00ee0232010c2c3082614fc4698803076500560108014809f008402740638042018a028c02100a1025601086e281230084155408f80420762046c02102790226010872e810f008416c405b8042140a02cc02108f1015e3dd802180fa0b5416982cf00b6016402b80370d2600844054043884e010a005c1470015021609f800a81070da40054081828a002a03dc38d001501ce1c1800a80e30e04005406d86de002a034c371001501561a1800a808b0db4005403f867a002a01bc341001500b60a1800a804b0d1c005402186020bf417d83930576216a00cc00d0551005e288840500a900561c9803f0ae60eb428181bf0345002e36180150c5e) (ReplayFast.packedGroup 5 0x11c005800300260094000801d07ba01f40e9803f0f22026c29e80170dfe00ac27985c9043a0a82009c047000600fc00580250136004c00bc001003a0f4c03e82bb0f2202fc299802706f5004e04d800b000217242c585cf003a02bc1e9806503ca005c009402186ca026420383dd057600d424a401d8022178200bc16f05760f4c189801701b2209c1b080910052016c0464003803a02d431880250bba029400186cd0042106c01b86b10af200ba002c0b7004a021400281870512089c3ed8203015a01c40734021807a007405a863100061b3401b86b100fa0d940598045016e00fc35d87630586142c3de8377015a033c1f28020807b192400e80b50c62000c36685b7006e1ac41b2803f0d76014401285dc803b00f405a8631003a006c3388041004a15ec2ee8037099e1ac400a87f10cc1009e0ff80a701ae089c065817b004d00f601e80dd009b00b405b82a9001a01cc01180cf0093027c0e14045804a030a020c003024e1b3201ec649004a00dc2ee80b50c621ac400786710b6e00543308077005f00fc35d401d803e0372001c0dd017a00942ee807d00060f2414d80b50c621a242db803f0d76022416180370d62014c189864904821984069844903ce022c0178427007a083c0b4816308de00741bc8041010e015c02e841080830d8c02682b705da0c2c28782f4803b0c4c3de801d06be0d8c02b403d8586022c18984c5099a11d403c870900de0e6c033873f05da01fa017c0ad016e002603d80d48007009405a8631000610bc225835b01a6177405280090d6201f401f86bb00a61d8c16187bd0c92142c1bb806301590026001842f0089000e00180370d61000e03a8009000600bc1208661084e192405a863101a6079c05982e90d1216dc0368025007e02f422585dd0d760c4c03e83ed0586008404584c50a16083c3b1816302d20d7c04a8057016100be03a802f0011000e03a8009000600be3d58040800702f4120866104fe109c05a863101a6079c05982e90d1216dc38284c5099a13743bd8233009207cc0c980a3005e05a401e8002816b00dc07186cd01be19c411d86610842034405783d90d620d9422285750a1e038c366803f004a1aec05a85dc81c7037c129867081bf0a6c06ec025006e030a06bc0a70451035615480730019031e05b82a880a30c4c0288326815b02dc0114047808e00dc0054047808e19c406a8621015a00fc063866c81ab01f402380af0ce2030401f866c81830f543c8853b09fe0aec161811b018203b41644015847e0052069c2590029034612880148047117401140cf88be008a039c073004503361438022816f0a2c01140a78522))) (q (q (ReplayFast.packedGroup 4 0x1c026802500fa22e42f04007807e00dc35a864d000e00940554007807e1afc01b86b50b7a00541bd80d1004a019403b85e0800b00040018009000e02dc00280ad019e01241544007807e0f4c01b8007019e008c20c809f00fa00940e1839d055201ac096802d001a003c3d8864301ca01a2007c8c30d59003600985d706ca036a003c0cd06f6108401f8037001a003c008800701321ab2008c00d007e0042007c00d007e00dc00f80d1000e019406486ac801b03341bd8421007e00dc006800f00ca01a404c80ae801f009417385d90bae052c2e4400d803e034402f806480130004039800d0012001406340098002002400080cd06f6006400180170042001e066837b04ce00dc003864300d20c8400740078842225c003806101510086038803700421ab200cc001002e01c40018011803203341bd842104ce00dc05783d300ca007c07080110f62134c3d686428033191401b80af0d5a019415d804b003d005e039800100320004066837b002e000c01280370bae008603080650042034200bc003002e000200cc07b0031005e057806500b20dec00f80250b9e162c01b80970bad004e2ec80810031004621086dd09be15c43838233088a042400f400f84ce033424087ac800300440008047001e00ca008c0550001002e01280108003) (ReplayFast.packedGroup 3 0x2c03280b307a60272005c005015d0026000801b008e001400e80bd107d001e02c80058002006c0238003000e002420d807d0726001429f858300621f9c2bf87410072048c11d837b040222ac049816503aa013a004c0370006001c000801b008e01f4012801d007e00ec06082530d7d001e001800701420192003c03700ca000c00386b5017201f4299853f0011001e003802505ce01f400180010036011c05d824106f5002600080030f460632003c0010036034c0234005800600041ea852e800300dc0008005000e000c12980d3010609041bd80bd00ca02ec03e4007801600160018001000a00dc35a803f0d7e)) (q (ReplayFast.packedGroup 1 0x400d80470b56031402c865b03ce1b7c2b7857709ba160c2a280428007009400280010036011c00f80030002006c003804680070dec001800906ca) (ReplayFast.packedGroup 0 0x1401b80030002023c35a4001800600dc00280af00ca)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2261710 : (runProg 6 (evenMask 217) (s2261710,get4 s2261710 0) p2261710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h30 h36 h44 h48 h56 h58 h59 h60 h64 h84 h92 h94 h100 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have good : Claims4 f s2261710 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z1276 121),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3979⟩,⟨Z386,Z1568,Z3372,Z4087⟩,⟨Z609,(R u37 (R u7 Z1974 7) 37),Z3663,Z609⟩,⟨(R Z938 u20 20),Z2414,Z3882,(R Z938 u20 20)⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1364 u28 28) u59 59),(R u57 Z3112 57),Z4019⟩,⟨Z450,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3441,(R Z4121 u114 114)⟩,⟨(R u7 Z723 7),Z2112,Z3724,(R u7 Z723 7)⟩,⟨Z1076,(R (R Z2562 u52 52) u58 58),Z3913,Z1076⟩⟩,⟨⟨(R u36 Z159 36),(R u94 Z1530 94),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4040⟩,⟨Z482,Z1732,Z3534,Z4146⟩,⟨Z795,(R u124 (R u108 Z2261 108) 124),Z3786,Z795⟩,⟨(R u7 Z1149 7),(R u101 Z2732 101),Z3938,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z320 71),(R u94 Z1546 94),(R Z3263 u123 123),(R Z4059 u114 114)⟩,⟨Z531,(R u101 Z1895 101),Z3593,Z531⟩,⟨Z864,Z2346,Z3839,Z864⟩,⟨(R u84 Z1225 84),Z2799,Z3958,(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u57 Z2925 57),Z4002⟩,⟨(R u1 Z405 1),Z1584,Z3384,(R Z4091 u114 114)⟩,⟨Z659,Z2011,Z3674,Z659⟩,⟨(R u116 (R u84 Z1000 84) 116),Z2430,Z3886,(R u116 (R u84 Z1000 84) 116)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1390 u92 92) u123 123),(R u57 Z3123 57),Z4024⟩,⟨Z454,(R (R Z1657 u92 92) u128 128),Z3456,Z4130⟩,⟨(R u71 Z748 71),(R (R Z2141 u44 44) u58 58),Z3753,(R u71 Z748 71)⟩,⟨(R Z1102 u30 30),(R (R Z2567 u52 52) u58 58),Z3920,(R Z1102 u30 30)⟩⟩,⟨⟨Z261,(R u94 Z1534 94),(R u94 Z3193 94),(R Z4044 u114 114)⟩,⟨Z488,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3566,(R Z4152 u48 48)⟩,⟨Z807,(R u108 (R Z2271 u100 100) 108),Z3792,Z807⟩,⟨(R u71 Z1174 71),Z2753,Z3943,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z328 71),Z1554,Z3322,Z4069⟩,⟨Z546,Z1905,Z3613,Z546⟩,⟨Z881,Z2358,Z3861,Z881⟩,⟨(R u57 Z1244 57),(R u56 Z2808 56),Z3963,(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4009⟩,⟨(R u65 Z428 65),Z1592,Z3390,Z4102⟩,⟨Z705,(R (R Z2060 u100 100) u120 120),Z3712,Z705⟩,⟨Z1028,Z2488,Z3902,Z1028⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1469 u30 30),(R u121 Z3137 121),(R Z4028 u114 114)⟩,⟨Z458,(R u37 (R u1 Z1678 1) 37),Z3488,(R Z4134 u114 114)⟩,⟨Z764,(R (R Z2191 u44 44) u59 59),Z3763,Z764⟩,⟨Z1129,(R (R Z2618 u52 52) u59 59),Z3924,Z1129⟩⟩,⟨⟨(R Z270 u5 5),(R u94 Z1538 94),Z3231,Z4050⟩,⟨Z499,(R u37 Z1875 37),Z3572,(R Z4160 u115 115)⟩,⟨(R u1 Z817 1),(R u37 Z2285 37),Z3823,(R u1 Z817 1)⟩,⟨(R u56 Z1191 56),Z2762,Z3947,(R u56 Z1191 56)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1558,Z3328,(R Z4073 u114 114)⟩,⟨Z557,(R u37 Z1914 37),Z3617,Z557⟩,⟨(R Z885 u20 20),Z2371,Z3874,(R Z885 u20 20)⟩,⟨(R u57 Z1251 57),(R u56 Z2815 56),Z3969,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1341,Z3105,Z4015⟩,⟨Z443,Z1603,Z3433,Z4117⟩,⟨(R u7 Z714 7),(R u57 Z2076 57),Z3718,(R u7 Z714 7)⟩,⟨(R Z1049 u5 5),(R u57 Z2499 57),Z3906,(R Z1049 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1499,(R u121 Z3144 121),Z4034⟩,⟨Z472,(R u36 Z1724 36),Z3519,(R Z4140 u48 48)⟩,⟨Z775,(R u108 Z2203 108),Z3780,Z775⟩,⟨(R u7 Z1141 7),(R u37 Z2714 37),(R Z3928 u114 114),(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z315 7),(R u94 Z1542 94),(R (R Z3258 u123 123) u128 128),Z4055⟩,⟨Z512,(R u37 (R Z1888 u5 5) 37),Z3578,Z512⟩,⟨(R u1 Z827 1),(R u101 Z2320 101),Z3830,(R u1 Z827 1)⟩,⟨(R Z1203 u20 20),(R u56 Z2768 56),Z3952,(R Z1203 u20 20)⟩⟩,⟨⟨(R u7 Z340 7),Z1563,Z3336,Z4082⟩,⟨(R (R Z572 u28 28) u44 44),Z1958,Z3653,(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z904 84),Z2394,Z3878,(R u84 Z904 84)⟩,⟨(R u121 Z1268 121),(R (R Z2855 u115 115) u120 120),(R Z3973 u48 48),(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1277 121),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3999⟩,⟨(R u1 Z392 1),Z1569,Z3373,Z4088⟩,⟨(R Z621 u5 5),(R u101 (R u71 Z1988 71) 101),Z3665,(R Z621 u5 5)⟩,⟨(R Z940 u20 20),Z2418,Z3883,(R Z940 u20 20)⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1365 u28 28) u59 59),(R u57 Z3116 57),Z4020⟩,⟨Z451,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3443,(R Z4122 u115 115)⟩,⟨(R u7 Z725 7),Z2117,Z3733,(R u7 Z725 7)⟩,⟨Z1080,(R (R Z2563 u52 52) u58 58),Z3914,Z1080⟩⟩,⟨⟨(R u84 Z179 84),(R u94 Z1531 94),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4041⟩,⟨Z483,(R u36 Z1773 36),Z3545,(R (R Z4147 u48 48) u114 114)⟩,⟨Z800,(R u108 Z2262 108),Z3787,Z800⟩,⟨(R u71 Z1165 71),(R u101 Z2738 101),Z3939,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u94 Z1547 94),Z3317,(R Z4060 u115 115)⟩,⟨Z535,(R u101 Z1896 101),Z3596,Z535⟩,⟨Z869,Z2347,Z3840,Z869⟩,⟨Z1235,(R (R Z2800 u114 114) u120 120),Z3959,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z2926 57),Z4004⟩,⟨Z410,Z1586,Z3385,(R Z4092 u114 114)⟩,⟨(R Z675 u30 30),(R u56 (R u36 Z2023 36) 56),Z3707,(R Z675 u30 30)⟩,⟨(R (R u84 Z1017 84) u92 92),(R u108 Z2466 108),Z3895,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨Z88,(R (R Z1391 u92 92) u123 123),(R u57 Z3124 57),Z4025⟩,⟨Z455,(R u37 (R u1 Z1666 1) 37),Z3458,Z4131⟩,⟨(R u71 Z749 71),(R Z2142 u58 58),Z3754,(R u71 Z749 71)⟩,⟨(R u94 Z1104 94),Z2607,Z3921,(R u94 Z1104 94)⟩⟩,⟨⟨Z264,(R u94 Z1535 94),(R (R Z3205 u122 122) u128 128),(R Z4045 u115 115)⟩,⟨Z493,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3568,(R (R Z4153 u114 114) u115 115)⟩,⟨Z810,(R u37 Z2278 37),Z3801,Z810⟩,⟨(R u71 Z1175 71),(R u56 Z2755 56),Z3944,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1555,Z3324,Z4070⟩,⟨Z547,(R u37 Z1907 37),Z3614,Z547⟩,⟨Z882,Z2361,Z3866,Z882⟩,⟨(R u57 Z1245 57),(R u56 Z2810 56),Z3964,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u94 Z1319 94),(R u121 Z2941 121),(R Z4010 u48 48)⟩,⟨(R u65 Z431 65),Z1597,Z3410,Z4114⟩,⟨(R u7 Z707 7),(R u57 Z2067 57),Z3713,(R u7 Z707 7)⟩,⟨Z1032,(R u57 Z2490 57),Z3903,Z1032⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1470 u30 30),(R u121 Z3138 121),(R Z4029 u115 115)⟩,⟨Z459,(R u101 (R u65 Z1703 65) 101),Z3495,(R Z4135 u115 115)⟩,⟨Z769,(R (R Z2193 u44 44) u59 59),Z3775,Z769⟩,⟨(R u7 Z1135 7),(R (R Z2619 u52 52) u59 59),(R Z3925 u48 48),(R u7 Z1135 7)⟩⟩,⟨⟨Z287,(R u94 Z1539 94),(R (R Z3232 u59 59) u64 64),Z4051⟩,⟨Z500,(R u37 Z1879 37),Z3574,(R Z4161 u115 115)⟩,⟨(R u1 Z821 1),(R u37 Z2291 37),Z3826,(R u1 Z821 1)⟩,⟨(R u56 Z1197 56),(R u56 Z2764 56),Z3949,(R u56 Z1197 56)⟩⟩,⟨⟨Z334,Z1559,Z3331,(R Z4074 u115 115)⟩,⟨(R (R Z569 u28 28) u44 44),(R u37 Z1915 37),Z3619,(R (R Z569 u28 28) u44 44)⟩,⟨(R Z887 u20 20),Z2375,Z3875,(R Z887 u20 20)⟩,⟨(R u57 Z1253 57),Z2817,Z3970,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1355,(R u57 Z3106 57),Z4016⟩,⟨Z444,Z1606,Z3434,(R Z4118 u48 48)⟩,⟨(R u7 Z719 7),(R u57 Z2080 57),Z3719,(R u7 Z719 7)⟩,⟨Z1058,(R u57 Z2503 57),Z3907,Z1058⟩⟩,⟨⟨Z141,(R u94 Z1527 94),Z3158,Z4036⟩,⟨Z476,(R u36 Z1726 36),Z3524,(R Z4141 u114 114)⟩,⟨(R Z780 u48 48),(R u124 (R u108 Z2252 108) 124),Z3782,(R Z780 u48 48)⟩,⟨(R u7 Z1143 7),(R u37 Z2719 37),(R Z3929 u115 115),(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 Z316 7),(R u94 Z1543 94),(R (R Z3259 u123 123) u128 128),Z4056⟩,⟨Z519,(R u101 Z1889 101),Z3579,Z519⟩,⟨(R u1 Z830 1),Z2329,Z3833,(R u1 Z830 1)⟩,⟨(R u84 Z1213 84),Z2770,(R Z3953 u48 48),(R u84 Z1213 84)⟩⟩,⟨⟨(R u7 Z341 7),Z1564,Z3337,Z4084⟩,⟨(R Z593 u92 92),(R u37 (R u7 Z1962 7) 37),Z3654,(R Z593 u92 92)⟩,⟨Z917,Z2401,Z3879,Z917⟩,⟨(R u121 Z1270 121),(R u56 Z2862 56),(R Z3974 u114 114),(R u121 Z1270 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1282,(R u57 Z2923 57),Z4000⟩,⟨(R u1 Z398 1),Z1579,Z3380,(R Z4089 u48 48)⟩,⟨Z652,(R u101 (R u71 Z1999 71) 101),Z3666,Z652⟩,⟨(R u84 Z945 84),Z2420,Z3884,(R u84 Z945 84)⟩⟩,⟨⟨Z61,(R Z1388 u92 92),(R u57 Z3117 57),Z4021⟩,⟨Z452,(R (R Z1630 u30 30) u64 64),Z3445,(R Z4123 u115 115)⟩,⟨(R u71 Z739 71),(R (R Z2138 u44 44) u58 58),Z3746,(R u71 Z739 71)⟩,⟨(R Z1098 u30 30),(R (R Z2565 u52 52) u58 58),Z3918,(R Z1098 u30 30)⟩⟩,⟨⟨(R u84 Z184 84),(R u94 Z1532 94),(R (R Z3183 u30 30) u58 58),Z4042⟩,⟨Z485,(R u36 Z1819 36),Z3563,(R (R Z4148 u48 48) u115 115)⟩,⟨Z803,(R u124 (R u108 Z2265 108) 124),Z3789,Z803⟩,⟨(R u71 Z1171 71),(R u101 Z2740 101),Z3941,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z322 71),(R u94 Z1550 94),Z3319,Z4063⟩,⟨Z538,(R u101 Z1901 101),Z3610,Z538⟩,⟨Z871,Z2348,Z3841,Z871⟩,⟨(R u57 Z1239 57),Z2806,Z3961,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1312 u28 28) u58 58),(R u57 Z2927 57),Z4007⟩,⟨(R u65 Z415 65),Z1590,Z3386,(R Z4093 u115 115)⟩,⟨(R Z678 u30 30),(R u56 (R u36 Z2030 36) 56),Z3708,(R Z678 u30 30)⟩,⟨Z1023,(R u108 Z2468 108),Z3896,Z1023⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1392 u92 92) u123 123),(R u121 Z3132 121),Z4026⟩,⟨Z456,(R u37 (R u1 Z1672 1) 37),Z3469,Z4132⟩,⟨Z758,(R (R Z2143 u44 44) u58 58),Z3756,Z758⟩,⟨(R u94 Z1110 94),(R (R Z2615 u52 52) u59 59),Z3922,(R u94 Z1110 94)⟩⟩,⟨⟨Z267,(R u94 Z1536 94),Z3211,Z4048⟩,⟨Z496,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3569,(R Z4156 u114 114)⟩,⟨Z811,(R u37 Z2281 37),Z3805,Z811⟩,⟨Z1182,(R u56 Z2757 56),Z3945,Z1182⟩⟩,⟨⟨(R u71 Z331 71),Z1556,Z3325,Z4071⟩,⟨Z548,(R u37 Z1910 37),Z3615,Z548⟩,⟨Z883,Z2367,Z3868,Z883⟩,⟨(R u57 Z1248 57),(R u56 Z2811 56),Z3965,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u94 Z1331 94),(R u121 Z2944 121),(R Z4011 u114 114)⟩,⟨Z440,Z1598,Z3427,Z4115⟩,⟨(R u7 Z710 7),(R u57 Z2070 57),Z3715,(R u7 Z710 7)⟩,⟨(R Z1044 u5 5),(R u57 Z2493 57),Z3904,(R Z1044 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1471 u30 30),(R u121 Z3142 121),Z4032⟩,⟨Z460,(R u101 (R u65 Z1704 65) 101),Z3501,Z4138⟩,⟨Z770,(R (R Z2194 u44 44) u59 59),Z3776,Z770⟩,⟨(R u7 Z1137 7),(R u37 Z2703 37),(R Z3926 u48 48),(R u7 Z1137 7)⟩⟩,⟨⟨Z290,(R u94 Z1540 94),(R (R Z3233 u59 59) u64 64),Z4052⟩,⟨Z503,(R u37 Z1880 37),Z3575,Z4167⟩,⟨(R u1 Z823 1),(R u37 Z2294 37),Z3827,(R u1 Z823 1)⟩,⟨(R u56 Z1198 56),(R u56 Z2766 56),Z3950,(R u56 Z1198 56)⟩⟩,⟨⟨(R u7 Z335 7),Z1560,Z3333,Z4077⟩,⟨(R (R Z570 u28 28) u44 44),Z1931,Z3620,(R (R Z570 u28 28) u44 44)⟩,⟨(R u84 Z892 84),Z2377,Z3876,(R u84 Z892 84)⟩,⟨(R u57 Z1254 57),Z2824,Z3971,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1358,(R u57 Z3110 57),Z4017⟩,⟨Z446,Z1614,Z3437,(R Z4119 u48 48)⟩,⟨(R u7 Z720 7),(R u121 Z2096 121),Z3721,(R u7 Z720 7)⟩,⟨(R Z1072 u69 69),(R (R Z2537 u114 114) u115 115),Z3908,(R Z1072 u69 69)⟩⟩,⟨⟨(R u36 Z154 36),(R u94 Z1528 94),Z3166,Z4037⟩,⟨Z478,(R u36 Z1727 36),Z3528,(R Z4142 u115 115)⟩,⟨(R Z782 u48 48),(R u124 (R u108 Z2255 108) 124),Z3783,(R Z782 u48 48)⟩,⟨(R u7 Z1146 7),Z2722,Z3935,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u94 Z1544 94),(R (R Z3260 u123 123) u128 128),Z4057⟩,⟨Z522,(R u101 Z1891 101),Z3589,Z522⟩,⟨Z833,Z2335,Z3835,Z833⟩,⟨(R u84 Z1219 84),Z2771,(R Z3954 u114 114),(R u84 Z1219 84)⟩⟩,⟨⟨(R u7 Z342 7),Z1565,Z3338,Z4085⟩,⟨Z602,(R u37 (R u7 Z1971 7) 37),Z3656,Z602⟩,⟨Z932,(R Z2406 u48 48),Z3880,Z932⟩,⟨(R u121 Z1271 121),(R u56 Z2869 56),(R Z3975 u115 115),(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1288,(R u57 Z2924 57),Z4001⟩,⟨(R u1 Z402 1),Z1583,Z3382,(R Z4090 u48 48)⟩,⟨Z656,(R u101 (R u71 Z2000 71) 101),Z3670,Z656⟩,⟨(R u84 Z948 84),Z2427,Z3885,(R u84 Z948 84)⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1389 u92 92) u123 123),(R u57 Z3118 57),Z4023⟩,⟨Z453,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3446,Z4129⟩,⟨(R u71 Z742 71),(R (R Z2140 u44 44) u58 58),Z3752,(R u71 Z742 71)⟩,⟨(R Z1100 u30 30),(R Z2566 u58 58),Z3919,(R Z1100 u30 30)⟩⟩,⟨⟨(R Z189 u100 100),(R u94 Z1533 94),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4043 u48 48)⟩,⟨Z486,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3564,(R Z4151 u48 48)⟩,⟨Z804,(R u124 (R u108 Z2268 108) 124),Z3791,Z804⟩,⟨(R u71 Z1172 71),(R u101 Z2742 101),Z3942,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z327 71),Z1553,Z3321,Z4064⟩,⟨Z541,(R u101 (R Z1904 u69 69) 101),Z3611,Z541⟩,⟨Z873,(R Z2353 u48 48),Z3854,Z873⟩,⟨(R u57 Z1242 57),(R u56 Z2807 56),Z3962,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1313 u30 30) u58 58),(R u57 Z2928 57),Z4008⟩,⟨(R u65 Z424 65),Z1591,Z3388,Z4101⟩,⟨Z700,(R (R Z2058 u100 100) u120 120),Z3710,Z700⟩,⟨Z1025,(R Z2485 u128 128),Z3897,Z1025⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1447,(R u121 Z3136 121),(R Z4027 u48 48)⟩,⟨Z457,(R u37 (R u1 Z1677 1) 37),Z3479,(R Z4133 u48 48)⟩,⟨Z761,Z2170,Z3757,Z761⟩,⟨Z1125,(R (R Z2616 u52 52) u59 59),Z3923,Z1125⟩⟩,⟨⟨(R Z269 u5 5),(R u94 Z1537 94),Z3225,Z4049⟩,⟨Z497,(R u37 Z1873 37),Z3570,(R Z4157 u114 114)⟩,⟨(R u1 Z814 1),(R u37 Z2284 37),Z3806,(R u1 Z814 1)⟩,⟨Z1184,Z2758,Z3946,Z1184⟩⟩,⟨⟨(R u71 Z332 71),Z1557,Z3327,(R Z4072 u48 48)⟩,⟨Z551,(R u37 Z1912 37),Z3616,Z551⟩,⟨Z884,Z2369,Z3873,Z884⟩,⟨(R u57 Z1250 57),(R u56 Z2813 56),Z3966,(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1338 u92 92) u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4012 u115 115)⟩,⟨Z441,Z1600,Z3432,Z4116⟩,⟨(R u7 Z713 7),(R u57 Z2074 57),Z3716,(R u7 Z713 7)⟩,⟨(R Z1046 u5 5),(R u57 Z2497 57),Z3905,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1472 u30 30),(R u121 Z3143 121),Z4033⟩,⟨Z469,(R u36 Z1723 36),Z3505,Z4139⟩,⟨Z772,(R (R Z2195 u44 44) u59 59),Z3778,Z772⟩,⟨(R u7 Z1139 7),(R u37 Z2710 37),(R Z3927 u114 114),(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z306 7),(R u94 Z1541 94),(R (R Z3234 u59 59) u64 64),Z4054⟩,⟨Z509,(R u37 Z1885 37),Z3577,Z509⟩,⟨(R u1 Z825 1),Z2299,Z3829,(R u1 Z825 1)⟩,⟨(R u56 Z1202 56),(R u56 Z2767 56),Z3951,(R u56 Z1202 56)⟩⟩,⟨⟨(R u7 Z339 7),Z1562,Z3335,Z4078⟩,⟨(R (R Z571 u28 28) u44 44),(R u101 Z1934 101),Z3652,(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z901 84),Z2382,Z3877,(R u84 Z901 84)⟩,⟨(R u121 Z1265 121),Z2847,Z3972,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1363 u28 28) u59 59),(R u57 Z3111 57),Z4018⟩,⟨Z447,(R (R Z1627 u28 28) u30 30),Z3439,(R Z4120 u114 114)⟩,⟨(R u7 Z722 7),(R u121 Z2100 121),Z3722,(R u7 Z722 7)⟩,⟨(R Z1075 u69 69),Z2548,Z3910,(R Z1075 u69 69)⟩⟩,⟨⟨(R u36 Z156 36),(R u94 Z1529 94),(R (R Z3179 u58 58) u64 64),Z4039⟩,⟨Z480,(R u36 Z1728 36),Z3531,Z4145⟩,⟨Z794,(R u124 (R u108 Z2259 108) 124),Z3784,Z794⟩,⟨(R u7 Z1148 7),(R u101 Z2729 101),Z3937,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z319 71),(R u94 Z1545 94),(R (R Z3262 u123 123) u128 128),(R Z4058 u48 48)⟩,⟨Z525,(R u101 Z1892 101),Z3591,Z525⟩,⟨(R u65 Z847 65),Z2336,Z3837,(R u65 Z847 65)⟩,⟨(R u84 Z1220 84),Z2773,(R Z3955 u115 115),(R u84 Z1220 84)⟩⟩,⟨⟨(R u7 Z344 7),Z1566,Z3339,Z4086⟩,⟨Z605,(R u37 (R u7 Z1973 7) 37),Z3658,Z605⟩,⟨Z935,Z2411,Z3881,Z935⟩,⟨(R u121 Z1274 121),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3978,(R u121 Z1274 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2261710 ok2261710)
