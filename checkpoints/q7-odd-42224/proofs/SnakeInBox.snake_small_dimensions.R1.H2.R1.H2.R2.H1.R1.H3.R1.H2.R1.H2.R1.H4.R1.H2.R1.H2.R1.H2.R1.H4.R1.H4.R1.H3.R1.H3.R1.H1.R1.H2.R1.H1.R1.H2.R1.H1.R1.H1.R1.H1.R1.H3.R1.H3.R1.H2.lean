import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 125357211287616) (lf 286739) (lf 286739)) (lf 15839084708) (lf 1728595) (lf 1153051262549885104)) (node (lf 1220629) (lf 99517749035156) (lf 12839492372788973043788) (lf 572024230268092478)) (node (lf 14765260948) (lf 140200686117039) (lf 128658297356515) (lf 3309863)) (node (lf 12148088997) (lf 468418346611163204) (lf 7315742819) (lf 3252619))) (node (node (node (lf 1188989885655154697) (lf 13422461000) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 12819226791) (lf 414377900465750036) (lf 1859763)) (node (lf 47832447000599) (lf 9076653869361651925158) (lf 69825364451415) (lf 17249050817)) (node (lf 10671579287) (lf 35738289143840) (lf 1062977070778040484) (lf 3244351)) (node (lf 56628540153895) (lf 876621) (lf 1941739) (lf 138548666662936))) (node (node (node (lf 385055) (lf 15436734566) (lf 385055) (lf 385055)) (lf 11879653521) (lf 9076770979996205891734) (lf 17114783927)) (node (lf 18143619751945) (lf 864792845495992472) (lf 1843297) (lf 3211529)) (node (lf 10625756950164884619280) (lf 581699) (lf 131407277777063) (lf 3260747)) (node (lf 1384489) (lf 7315628109) (lf 69826438291503) (lf 100067638165556))) (node (node (node (lf 5436088337) (lf 125359358771296) (lf 5436088337) (lf 5436088337)) (lf 12282405043) (lf 14832853203) (lf 68727664771132)) (node (lf 7969822186296669536392) (lf 35738356211743) (lf 8302034753247350751392) (lf 3277079)) (node (lf 123708011454617) (lf 1630279) (lf 7047258153) (lf 3211615)) (node (lf 8560118005452542083208) (lf 1958095) (lf 16040960177) (lf 12214460470)))) (node (node (node (node (lf 1351817) (lf 13422362691) (lf 1351817) (lf 1351817)) (lf 3288719399) (lf 6107619411) (lf 974899)) (node (lf 46732801155093) (lf 30239992635415) (lf 139103322218701) (lf 1153061708850118878)) (node (lf 4228128799) (lf 17114325175) (lf 59930162520101) (lf 3178801)) (node (lf 125906229469349) (lf 114912455614661) (lf 16040960235) (lf 98966247473176))) (node (node (node (lf 13490069641) (lf 126457259802696) (lf 13490069641) (lf 13490069641)) (lf 1450033) (lf 52232641372183) (lf 1040503)) (node (lf 10256777031044749778962) (lf 9076653868811560468630) (lf 105785658228184424664121374) (lf 3162371)) (node (lf 14966579351) (lf 141300197744825) (lf 1062977070777794724) (lf 3178821)) (node (lf 10846928735012546469922) (lf 12175328519692063703106) (lf 16980484325) (lf 105564391079976))) (node (node (node (lf 1302673) (lf 17047347326) (lf 1302673) (lf 1302673)) (lf 1450129) (lf 123709622509721) (lf 1144050110474928310)) (node (lf 17593863929864) (lf 12819194011) (lf 53332622934096) (lf 3211535)) (node (lf 15100813471) (lf 46734412161093) (lf 8781695141208057757862) (lf 3211601)) (node (lf 26940786647049) (lf 14832738501) (lf 17114718443) (lf 12080242740))) (node (node (node (lf 14026940553) (lf 126459138850916) (lf 14026940553) (lf 14026940553)) (lf 33538661834789) (lf 14698569883) (lf 17181941996)) (node (lf 155037179559963) (lf 69823216672815) (lf 9445746396616225063072) (lf 3211553)) (node (lf 3422855203) (lf 12027736550504854511682) (lf 128108608659657) (lf 3342687)) (node (lf 1433771) (lf 53331750363153) (lf 17248919785) (lf 123157516910646)))) (node (node (node (node (lf 1613989) (lf 14362001475) (lf 1613989) (lf 1613989)) (lf 7449468967) (lf 14631485651) (lf 811091)) (node (lf 12147957909) (lf 531458844581576726) (lf 1135030266232520908) (lf 1148553160883421374)) (node (lf 4228112407) (lf 140200551833759) (lf 59930162274341) (lf 3309873)) (node (lf 1876133) (lf 8560262142083443769540) (lf 1071986469458690218) (lf 109961363914776))) (node (node (node (lf 92919001391241) (lf 1695828) (lf 92919001391241) (lf 92919001391241)) (lf 1369129474381430800) (lf 531476438915268630) (lf 8523800679)) (node (lf 118209782161559) (lf 106115288719529) (lf 140202833862871) (lf 3227907)) (node (lf 35736342749209) (lf 141300197695649) (lf 61029808365607) (lf 3211591)) (node (lf 100617059377319) (lf 1925339) (lf 2072813) (lf 13892911144))) (node (node (node (lf 1695903) (lf 15435874388) (lf 1695903) (lf 1695903)) (lf 12953460881) (lf 123159866687640) (lf 8523833451)) (node (lf 119309428007063) (lf 12752076954) (lf 123710025212113) (lf 3326223)) (node (lf 10805780625) (lf 11953868503918762827842) (lf 1908841) (lf 3227987)) (node (lf 468400752277372936) (lf 1695823) (lf 17114718383) (lf 123157382692916))) (node (node (node (lf 936845490254913672) (lf 139653412798566) (lf 936845490254913672) (lf 936845490254913672)) (lf 32988906012708) (lf 68725987057755) (lf 2089087)) (node (lf 10805797013) (lf 11732696719070564040734) (lf 6778806307) (lf 3326241)) (node (lf 1351717) (lf 126458200178887) (lf 128108608430249) (lf 3309933)) (node (lf 11879669925) (lf 15101206733) (lf 17248886993) (lf 139650191573046)))) (node (node (node (node (lf 40133852274697) (lf 16912449603) (lf 40133852274697) (lf 40133852274697)) (lf 16040468655) (lf 51132995510293) (lf 2023651)) (node (lf 30238247673875) (lf 135802102669463) (lf 53332690034719) (lf 17249067233)) (node (lf 10805829787) (lf 35738356260897) (lf 486444291670442020) (lf 3244349)) (node (lf 30239321546787) (lf 8560262142083443769480) (lf 1639370194860933196) (lf 117657945423896))) (node (node (node (lf 900812294652559497) (lf 15034081376) (lf 900812294652559497) (lf 900812294652559497)) (lf 106114751783081) (lf 122609976533143) (lf 7986798647)) (node (lf 1253401) (lf 106115288703129) (lf 140202699612319) (lf 3293443)) (node (lf 53328528744465) (lf 1153027620231053472) (lf 4353900032388126785574) (lf 3342663)) (node (lf 100067236446375) (lf 6241787981) (lf 16980484301) (lf 125355600674856))) (node (node (node (lf 2214731785) (lf 125358687682646) (lf 2214731785) (lf 2214731785)) (lf 3557187603) (lf 6376104027) (lf 68727732019261)) (node (lf 119309428007049) (lf 173731159212093) (lf 141302345474265) (lf 3277077)) (node (lf 15100813457) (lf 13758963909) (lf 7047274569) (lf 3244381)) (node (lf 128105521160329) (lf 909391) (lf 9372022478413690945710) (lf 139650057355316))) (node (node (lf 1812127763) (lf 101716973625493) (lf 68725987057741) (lf 69826438225983)) (node (lf 10738679956) (lf 17114341567) (lf 106993846205060452603936802) (lf 3309861)) (node (lf 55528894308389) (lf 44535120453641) (lf 15638012073) (lf 3260783)) (node (lf 11812552868) (lf 123709085524113) (lf 1153052362330144944) (lf 13893107776))))) (node (node (node (node (node (lf 548883) (lf 126456722931776) (lf 548883) (lf 548883)) (lf 15839133860) (lf 5839167571) (lf 1007735)) (node (lf 29138736029715) (lf 101167217803412) (lf 139103322218715) (lf 572022031244836926)) (node (lf 1302559) (lf 140200686117023) (lf 1876069) (lf 3326247)) (node (lf 1384613) (lf 468414498119122952) (lf 7315742763) (lf 3187075))) (node (node (node (lf 1188989886728896521) (lf 117661166649416) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 16040452263) (lf 50583239688212) (lf 1728691)) (node (lf 47832446984211) (lf 9076653869361651925142) (lf 69825364451359) (lf 141304224555201)) (node (lf 12819095707) (lf 35738289045536) (lf 8707908163813707907236) (lf 3277119)) (node (lf 30239724199971) (lf 745551) (lf 139104127639781) (lf 139648178307096))) (node (node (node (lf 647199) (lf 16912449615) (lf 647199) (lf 647199)) (lf 1450153) (lf 9076798002144061472918) (lf 16577781975)) (node (lf 17593863946260) (lf 833265998702641304) (lf 53332690051153) (lf 3227913)) (node (lf 10625756967207516225552) (lf 680003) (lf 131407143297191) (lf 3293515)) (node (lf 26940786663461) (lf 14027432133) (lf 13503516619794991923246) (lf 105565196386356))) (node (node (node (lf 5436219409) (lf 126458870415456) (lf 5436219409) (lf 5436219409)) (lf 1482931) (lf 14832853147) (lf 68726725247036)) (node (lf 7969822190145161576584) (lf 69823350956087) (lf 9445746397716005191840) (lf 3326231)) (node (lf 123708011454609) (lf 56630687899719) (lf 57731139051561) (lf 3244383)) (node (lf 8560118009301034123400) (lf 1712209) (lf 17248936169) (lf 13893025846)))) (node (node (node (node (lf 1613961) (lf 647235) (lf 1613961) (lf 1613961)) (lf 4228259887) (lf 5839151123) (lf 1007715)) (node (lf 1243022086067363858) (lf 34638307581975) (lf 15101305037) (lf 1153061708850118846)) (node (lf 6375612447) (lf 17114325167) (lf 55531981545509) (lf 3211569)) (node (lf 15369314469) (lf 128107668906183) (lf 15906726059) (lf 100065759117336))) (node (node (node (lf 11342651529) (lf 138551887888456) (lf 11342651529) (lf 11342651529)) (lf 35737416622121) (lf 531476438915366982) (lf 974951)) (node (lf 10256777044239291965458) (lf 106115288719541) (lf 105785658223678075989245982) (lf 3187075)) (node (lf 14966841503) (lf 141300197744817) (lf 1892455) (lf 3195205)) (node (lf 10847144907794660253730) (lf 1695949) (lf 15906676941) (lf 11274838056))) (node (node (node (lf 1433745) (lf 14362001492) (lf 1433745) (lf 1433745)) (lf 106114751733905) (lf 119311441666201) (lf 8523849851)) (node (lf 119307817394327) (lf 12013887643) (lf 53332622934048) (lf 3244303)) (node (lf 106113677910169) (lf 55530505183301) (lf 9076843046387410583718) (lf 3244369)) (node (lf 216195324652584968) (lf 15906480325) (lf 16040943791) (lf 13893009460))) (node (node (node (lf 11879587985) (lf 138553766936676) (lf 11879587985) (lf 11879587985)) (lf 33538661834773) (lf 999920078253867162) (lf 17181941980)) (node (lf 1302683) (lf 69823216672799) (lf 1859683) (lf 3244321)) (node (lf 6644080675) (lf 127008023060679) (lf 128108608659625) (lf 3195235)) (node (lf 15772016811) (lf 12396576851988690042896) (lf 15906709713) (lf 125356540198966)))) (node (node (node (node (lf 107763146588296) (lf 15033172035) (lf 107763146588296) (lf 107763146588296)) (lf 7449600047) (lf 51132995625029) (lf 811059)) (node (lf 12147957909) (lf 531454995955236886) (lf 1826911) (lf 17249067261)) (node (lf 6375596055) (lf 9371810785588483047582) (lf 486445941139456068) (lf 3195187)) (node (lf 15369412773) (lf 7969930299079227113608) (lf 1941613) (lf 10201194520))) (node (node (node (lf 110511187435657) (lf 14362001487) (lf 110511187435657) (lf 110511187435657)) (lf 11879702697) (lf 119311441748167) (lf 8523800663)) (node (lf 118209782210711) (lf 106115288719513) (lf 123710025162911) (lf 3252619)) (node (lf 53328528793625) (lf 869299194036617376) (lf 61029808136231) (lf 3227975)) (node (lf 127005338443943) (lf 128657491869900) (lf 1941709) (lf 11274977320))) (node (node (node (lf 1695919) (lf 16912449620) (lf 1695919) (lf 1695919)) (lf 1466419) (lf 119311374549144) (lf 8523833435)) (node (lf 119309428007061) (lf 11946770586) (lf 141302345490653) (lf 3178773)) (node (lf 12953329817) (lf 11953940561512800755778) (lf 7047274597) (lf 3277139)) (node (lf 468400752277356552) (lf 663631) (lf 140203773485287) (lf 125356405981236))) (node (node (node (lf 1543675923) (lf 139654889193596) (lf 1543675923) (lf 1543675923)) (lf 32988906012692) (lf 68725718605909) (lf 69827243663455)) (node (lf 14832378011) (lf 12953575607) (lf 7181492323) (lf 3178789)) (node (lf 29139809902627) (lf 1646665) (lf 15638241481) (lf 3162479)) (node (lf 15906250923) (lf 123709085556881) (lf 17248886961) (lf 12885450816)))) (node (node (node (node (lf 40134926016521) (lf 17046683715) (lf 40134926016521) (lf 40134926016521)) (lf 11745452199) (lf 50583239802948) (lf 2023635)) (node (lf 47830433718291) (lf 105015642841255) (lf 69825498701911) (lf 17249067201)) (node (lf 10805829783) (lf 35738356162593) (lf 486445941139210276) (lf 3277117)) (node (lf 56627600613411) (lf 8560262142083443753096) (lf 1639378441399517260) (lf 123155503644696))) (node (node (node (lf 253969) (lf 15301640271) (lf 253969) (lf 253969)) (lf 11879702697) (lf 9076798002144061571270) (lf 7986667575)) (node (lf 18143619768341) (lf 101716973658265) (lf 140202699579551) (lf 3326211)) (node (lf 53330676293657) (lf 9445602264933327044768) (lf 4353927054535982366758) (lf 3162443)) (node (lf 126455515512999) (lf 7315529805) (lf 1957999) (lf 126455112319016))) (node (node (node (lf 3288473609) (lf 126458199326806) (lf 3288473609) (lf 3288473609)) (lf 3691405347) (lf 6241869907) (lf 68726792364093)) (node (lf 6789122479188201341064) (lf 173731159187508) (lf 123709890961569) (lf 3162391)) (node (lf 15101075617) (lf 15369576645) (lf 7047274537) (lf 3277149)) (node (lf 6789194545579406164104) (lf 1712335) (lf 16040960233) (lf 105565330604086))) (node (node (lf 3422740499) (lf 101167217918116) (lf 68725718556749) (lf 572024230805094494)) (node (lf 120957017735316) (lf 106115691372719) (lf 15504023779) (lf 3211559)) (node (lf 1315079681179164706) (lf 57729259986953) (lf 1049465172316979368) (lf 3285391)) (node (lf 129754184630436) (lf 14027399313) (lf 1071986469257216176) (lf 12885590080))))) (node (node (node (node (node (lf 141841429446674) (lf 138551351017536) (lf 141841429446674) (lf 141841429446674)) (lf 1433647) (lf 6107603027) (lf 974947)) (node (lf 46730922074131) (lf 1499191) (lf 15101305051) (lf 140204310388959)) (node (lf 2214846491) (lf 12819292335) (lf 57731139264549) (lf 3195179)) (node (lf 15369314469) (lf 468418346611163144) (lf 7449960547) (lf 3219847))) (node (node (node (lf 10268844169) (lf 123158724870216) (lf 10268844169) (lf 10268844169)) (lf 16040583343) (lf 1761367) (lf 135255098540210)) (node (lf 47832447049751) (lf 9076626847213796245654) (lf 69825364418591) (lf 17248821441)) (node (lf 14966579355) (lf 35738154827808) (lf 1044961022799544484) (lf 3326271)) (node (lf 56628540137507) (lf 876623) (lf 15906726117) (lf 98967321215016))) (node (node (node (lf 647215) (lf 16913129596) (lf 647215) (lf 647215)) (lf 12953460881) (lf 9076798001593970114710) (lf 16577781943)) (node (lf 13745371906056) (lf 864792845495894168) (lf 53332690051105) (lf 3326217)) (node (lf 10805829785) (lf 811075) (lf 9076870068535266394310) (lf 3342667)) (node (lf 22542605918217) (lf 14832771277) (lf 13503584176538449985582) (lf 12080144436))) (node (node (node (lf 10805715081) (lf 138553498501216) (lf 10805715081) (lf 10805715081)) (lf 1499315) (lf 14967070931) (lf 141304224653533)) (node (lf 7969822190145161560200) (lf 69823350956079) (lf 9445746397716005126304) (lf 3326235)) (node (lf 8265006124671624741008) (lf 12027664488512367419458) (lf 7047028777) (lf 3277151)) (node (lf 8560118009301034107016) (lf 53331750395977) (lf 16040927409) (lf 12214501430)))) (node (node (node (node (lf 1351829) (lf 1695811) (lf 1351829) (lf 1351829)) (lf 7449485359) (lf 102157552558725185994768402) (lf 1007699)) (node (lf 1243039678253408274) (lf 279253416822489110) (lf 16980386013) (lf 1153061708849987774)) (node (lf 2080595991) (lf 17114325151) (lf 59930430971973) (lf 3244337)) (node (lf 1482917) (lf 128107668906181) (lf 16040943787) (lf 105563317338136))) (node (node (node (lf 13490135177) (lf 139651399532616) (lf 13490135177) (lf 13490135177)) (lf 35737416572945) (lf 531476438915366934) (lf 974935)) (node (lf 100615985504407) (lf 101717107974313) (lf 123710025195735) (lf 3195139)) (node (lf 8191210140627843104918) (lf 141300197744801) (lf 61029942616135) (lf 3227973)) (node (lf 10847144912193109426215) (lf 1925325) (lf 1941733) (lf 109962437656616))) (node (node (node (lf 1695889) (lf 15033172052) (lf 1695889) (lf 1695889)) (lf 12953460905) (lf 123709622395033) (lf 8389615723)) (node (lf 101715094462601) (lf 12752142506) (lf 53332622835744) (lf 3260687)) (node (lf 123705863954585) (lf 55531042054213) (lf 9076870068535266164902) (lf 3293521)) (node (lf 468400752277372964) (lf 15906611405) (lf 17114718439) (lf 12080283700))) (node (node (node (lf 14027071633) (lf 139653278580836) (lf 14027071633) (lf 14027071633)) (lf 29140480991253) (lf 1810525) (lf 16980476124)) (node (lf 1794203) (lf 11732417495893667069982) (lf 6913040483) (lf 3277089)) (node (lf 3422871587) (lf 117661570236615) (lf 15638257865) (lf 3178861)) (node (lf 1925291) (lf 12396644407632502292496) (lf 17248919761) (lf 126456051843126)))) (node (node (node (node (lf 1122313) (lf 15301640259) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 51132995624981) (lf 679987)) (node (lf 1482901) (lf 531458844581478422) (lf 53332690034775) (lf 141304359002337)) (node (lf 6375858207) (lf 1581121) (lf 486445941139456036) (lf 3178813)) (node (lf 1368103) (lf 8560226109437932765320) (lf 68726792478821) (lf 13892780056))) (node (node (node (lf 110512261177481) (lf 14362992726) (lf 110512261177481) (lf 110512261177481)) (lf 12953460911) (lf 122610110881991) (lf 8523800631)) (node (lf 100066162573463) (lf 101717107875993) (lf 140202833862815) (lf 3260675)) (node (lf 53330676293663) (lf 1153027620231119024) (lf 4353927054535982596166) (lf 3260743)) (node (lf 127005875314855) (lf 1679437) (lf 16980484325) (lf 117659019165736))) (node (node (node (lf 113261375897744) (lf 17046683732) (lf 113261375897744) (lf 113261375897744)) (lf 3691421747) (lf 123159866572952) (lf 2072701)) (node (lf 101715631349897) (lf 68723839311925) (lf 123710025212065) (lf 3195157)) (node (lf 15100813465) (lf 11953940565911115702338) (lf 57731273498697) (lf 3178845)) (node (lf 101716705222823) (lf 647239) (lf 131407411994799) (lf 126455917625396))) (node (node (lf 3422724115) (lf 29140413874196) (lf 53332555767885) (lf 69827243663423)) (node (lf 14832328853) (lf 12953575599) (lf 6913024035) (lf 3195173)) (node (lf 55528088969251) (lf 44535120453701) (lf 15638241449) (lf 3211631)) (node (lf 15906201765) (lf 14027432081) (lf 15638077617) (lf 109964048269376)))) (node (node (node (node (lf 40134926082057) (lf 13422420040) (lf 40134926082057) (lf 40134926082057)) (lf 12819226795) (lf 50583239802900) (lf 2023603)) (node (lf 30238650343447) (lf 105015642742935) (lf 53332690001951) (lf 141304358772929)) (node (lf 12819112095) (lf 35738221944865) (lf 130307497435301) (lf 3309885)) (node (lf 30239724216359) (lf 647245) (lf 15906726117) (lf 125354526933016))) (node (node (node (lf 385041) (lf 15302516836) (lf 385041) (lf 385041)) (lf 12953460911) (lf 8191327264458147414166) (lf 17114783975)) (node (lf 13745439023113) (lf 106115288604825) (lf 8265145767599913156766) (lf 3350935)) (node (lf 53330676293649) (lf 1153027619828400288) (lf 4353927053985891008550) (lf 3195211)) (node (lf 126456052383911) (lf 6241755205) (lf 69826438324327) (lf 138549740404776))) (node (node (node (lf 5435957257) (lf 138552827412566) (lf 5435957257) (lf 5435957257)) (lf 3691405331) (lf 6376087635) (lf 68727664902236)) (node (lf 7969714099905612644488) (lf 1564735) (lf 141302345441441) (lf 3211543)) (node (lf 106113677861009) (lf 15369609413) (lf 57731273269289) (lf 3342685)) (node (lf 8560118009301034123428) (lf 1695943) (lf 17248936173) (lf 12214362166))) (node (node (lf 5570224147) (lf 101167217918100) (lf 12839366271999406669900) (lf 572024230805094462)) (node (lf 14765260954) (lf 106115691372703) (lf 15772459235) (lf 3227943)) (node (lf 1315106069458231330) (lf 44535120437257) (lf 1925227) (lf 3309935)) (node (lf 129754184630436) (lf 15101206673) (lf 1153052362329948336) (lf 117660629778496))))) (node (node (node (node (node (lf 1220745) (lf 139650862661696) (lf 1220745) (lf 1220745)) (lf 3288719403) (lf 5704933395) (lf 974931)) (node (lf 46732801122323) (lf 34638307680279) (lf 16980353243) (lf 140204310388927)) (node (lf 2214846487) (lf 12819292319) (lf 59930162520133) (lf 3309867)) (node (lf 12148088997) (lf 468418346611146760) (lf 8255299691) (lf 92369177608216))) (node (node (node (lf 11342585993) (lf 125357748158536) (lf 11342585993) (lf 11342585993)) (lf 8781505959783715651750) (lf 47834326425623) (lf 2023543)) (node (lf 10256632915856673923090) (lf 9076653869361651826838) (lf 105784551419033653416149022) (lf 1157564759124213952)) (node (lf 12819095703) (lf 106115691389105) (lf 1062975421309026468) (lf 3350935)) (node (lf 56628540203047) (lf 876635) (lf 16980484331) (lf 100066832859176))) (node (node (node (lf 1216014783430770704) (lf 17046683727) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1581233) (lf 123709622509769) (lf 16577650871)) (node (lf 17593863946248) (lf 864792845361676440) (lf 53332689952801) (lf 3162383)) (node (lf 12953329823) (lf 1613893) (lf 9076870068535266394278) (lf 3178833)) (node (lf 26940786663433) (lf 15906513101) (lf 16040943847) (lf 109963242962996))) (node (node (node (lf 11879456905) (lf 139653010145376) (lf 11879456905) (lf 11879456905)) (lf 1482805) (lf 14967070875) (lf 140754468831452)) (node (lf 1269787) (lf 69823350956063) (lf 9445746397715736690848) (lf 3178785)) (node (lf 2617548835) (lf 12027736546106405347394) (lf 15638257893) (lf 3318163)) (node (lf 163834346455083) (lf 53331750395921) (lf 17248936113) (lf 117659958689846)))) (node (node (node (node (lf 1613973) (lf 688195) (lf 1613973) (lf 1613973)) (lf 4228243495) (lf 14698602707) (lf 1007667)) (node (lf 1253525) (lf 531458844581576742) (lf 16980353229) (lf 1153061708313116862)) (node (lf 6375596059) (lf 140200551833775) (lf 57731139018789) (lf 3260721)) (node (lf 15369412773) (lf 128107668971721) (lf 15772442795) (lf 10201096216))) (node (node (node (lf 13490266249) (lf 688207) (lf 13490266249) (lf 13490266249)) (lf 1369121227842846736) (lf 531472590289027094) (lf 974903)) (node (lf 118208171548823) (lf 101717107974297) (lf 140202833862875) (lf 3219847)) (node (lf 1318945) (lf 141300197695665) (lf 61029808365639) (lf 3342661)) (node (lf 10847144912193109418018) (lf 1794255) (lf 16980484301) (lf 11274936360))) (node (node (node (lf 1433759) (lf 15301640276) (lf 1433759) (lf 1433759)) (lf 11879653521) (lf 123159866687688) (lf 8389615707)) (node (lf 119307280507017) (lf 12752142490) (lf 53332488618016) (lf 3293455)) (node (lf 123708011454623) (lf 55531042086981) (lf 9076870067985174806694) (lf 3342673)) (node (lf 468396903785332744) (lf 1062970472298815684) (lf 16040911023) (lf 117659824472116))) (node (node (node (lf 14027202705) (lf 138553901154406) (lf 14027202705) (lf 14027202705)) (lf 33538661720085) (lf 53332555817045) (lf 140754468831452)) (node (lf 14698143899) (lf 11732696719620923834398) (lf 7181475939) (lf 3293473)) (node (lf 3615787041520735256611) (lf 126457663258823) (lf 15638257833) (lf 3244397)) (node (lf 15772016811) (lf 14027432137) (lf 17248919729) (lf 138550679928886)))) (node (node (node (node (lf 22541666230281) (lf 15435874371) (lf 22541666230281) (lf 22541666230281)) (lf 12819243183) (lf 46734814781461) (lf 549504032302579762)) (node (lf 1237015) (lf 105015777091735) (lf 69825498701915) (lf 141304359002305)) (node (lf 3468267126628559306774) (lf 35738356260913) (lf 468429893160960036) (lf 3195197)) (node (lf 25841275035683) (lf 8560262138234951729288) (lf 68726792429645) (lf 10201235480))) (node (node (node (lf 110512261243017) (lf 15033172047) (lf 110512261243017) (lf 110512261243017)) (lf 1450159) (lf 122610110881943) (lf 7986798679)) (node (lf 117658348617879) (lf 106115288703145) (lf 140202699612375) (lf 3285391)) (node (lf 35736342700049) (lf 1153027620231119008) (lf 4353927054535982596134) (lf 3293511)) (node (lf 127005875364007) (lf 5436448837) (lf 15906676941) (lf 123156577386536))) (node (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 3557187619) (lf 1794139) (lf 68727732019293)) (node (lf 119309428072601) (lf 173727132655668) (lf 141302345490593) (lf 3227925)) (node (lf 12953329809) (lf 125907840344261) (lf 57731273498665) (lf 3195229)) (node (lf 101716168335497) (lf 778319) (lf 140203773452463) (lf 138550545711156))) (node (node (lf 5570207763) (lf 32988905898004) (lf 68725987057749) (lf 69827243532351)) (node (lf 14832378005) (lf 12953575583) (lf 7181459491) (lf 3227941)) (node (lf 55528894275619) (lf 40136939708425) (lf 128108474212521) (lf 3244399)) (node (lf 15906250917) (lf 15101206729) (lf 1153052362330144976) (lf 12885549120)))) (node (node (node (node (lf 1188972293469110281) (lf 13893173320) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 16040452267) (lf 46734747664404) (lf 1859795)) (node (lf 47830836387863) (lf 7010591510958326464662) (lf 69825498701855) (lf 17249050849)) (node (lf 14966595743) (lf 35738289143856) (lf 1062977070778040516) (lf 3326269)) (node (lf 56628003282983) (lf 745549) (lf 16980484331) (lf 126454038577176))) (node (node (node (lf 647185) (lf 15435874383) (lf 647185) (lf 647185)) (lf 12953460905) (lf 9076798002144061571222) (lf 17114783959)) (node (lf 18143619768329) (lf 864792845495992488) (lf 9371954918371161129118) (lf 3178761)) (node (lf 10625612834976808763408) (lf 565315) (lf 131407277777095) (lf 3244363)) (node (lf 126456052433063) (lf 7315497029) (lf 69826438324271) (lf 139649252048936))) (node (node (node (lf 3288604689) (lf 139652339056726) (lf 3288604689) (lf 3288604689)) (lf 11289650596080848748562) (lf 14967087323) (lf 68727664902204)) (node (lf 7969822190145161576596) (lf 35738356211759) (lf 9445746397716005191888) (lf 3227927)) (node (lf 123705863905425) (lf 125358017413317) (lf 7047258185) (lf 3162463)) (node (lf 8560081976655523119240) (lf 1827023) (lf 16040960209) (lf 109963377180726))) (node (node (lf 3025491222364862709779) (lf 828761849185206420) (lf 12839492374438441861196) (lf 572024230804963390)) (node (lf 14765211796) (lf 140200686117047) (lf 15772475619) (lf 3260711)) (node (lf 1315106070263537698) (lf 57729796874249) (lf 7449976939) (lf 3342703)) (node (lf 15839133866) (lf 8265082710607389065360) (lf 1153052362061512880) (lf 123158187999296))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152484c5a90a41241e2c9890588da199a481c1811203090c0f248ff80b60c9247ec3cb0792199a47dc1b503c123e62e6868a91ef1b8439ac77b0e6923d61b58643088123ce2a1869091e323b440048ef85fe190434548ed89da154c28b48eb85ee0152153c61d054d23a610b88e7823a0152472c3db07ba0e62471c23900a92386201841e91bf16b412388dd87ee1a9430048db8c7e10fa46cc36b0a95235e2da866891ab06142bb81de8e0b1e1438248d385760af43e148d187ee0e62467c83100a9233634a87fe919715cc3e948c585720aec3d448b78aee0aec0c481e08dff1dec37f4899808e0ea436487850e7909fe0d0855b0399093e249867a83b3068429b40ef8916035624283b280d301a40ec85cd1052154c41388a71056174412787f501de22643d6855104fe1a3406a87c7031222a6131827a81ab0b7440e82d501aa22a213fc5cd0ba219043ef827f0f8e095445b427f8c3a0624049827e916f0b541388171048606fc0ee40ef91321eb40ec85d10b9a01a412787f50aa2229c41588290b92207c15a82bb0fbe1f1c2a9825505aa209c45b86190c3609c40b882430a4a14841e585930766198c236846b01de015401881bf03bd22de453882b03b217442e68069049e1fd444c87ad05761f1c16a82b50fbe20a440e868d05ba035245ac15f00a9035612a80d4913307642e680690bb7156c414424f8aa220a440f824f0ab61eb2127c24d057a093c46288b70675093e17f889880d301a4453882b03b2173441488b50fbe18e42e885bb0bb61a3430e863f1046093c3d681a10a6e230c27680a1104e1e44464c0910bcb063c14045e1845217942f081cd02e21482127c61d103e093c3578054918b09340a5833a912b011c01186c70f061afa357c0eb059d093e41487df1046093c45587f5112a1e4405088c31046028402b81c10c72207440481a7034a231430a825d085a001435486ad0d561abc35f86c90046011c08580c6912b093c01882bb1129231602b8823103a028414882e1008e1b1c35586bf0382008c0628081030e0a02461c6390a6e184c1494895837e078c44481da8bb717442e688290c720b742dd881f10f61eb42ed8895051e065418681810486015401381de912b18e440f860f0c2614dc0ca830d00aa093c0c081df03f2080c03282c90b2603f4236865c8bb716ec2e6882905ba21ec3d685e50bb62252368c7390d7b011c35e86d0912b060410140d58c722252034c8a7105607642e68829116a17442dd87c700d2035416e87df04aa207c18682f900aa1fd402b82d504e618e440e880905220a3c03981a1034e069400287ad0d5a15d435788270d921cc427680470a6a02941b240d583b201a42ed85e5116a229c41585d101aa1a3244ac2910642041c44a48b782ba015206ac61d0fbe1f1c12a820302e209c416a87f511860ce2034c7c7116a1f7c453882b03b2173441485d10b760354034868c81ab095431c881f05ba0c3417c80550fea0b5443d828f05221eb413882730642065412781710176077c018879080d31f1c45a87df04aa229c41581d90b9a20a42e886190d0e01a409788c50fea0b54138832502e208a445b87ad037e077c0ee80d5058122de0b88179116e209a462c61d1187207c167811902ae0152034c7c700d20b543fa80cd848e0ce2034c7df0f8e095413881710c3218e42dd88c50c1614dc0ca81a10f5a090c0ee81df06721f7c3e3825504e201a433188c308da138c4108477104901a60b8881f0b26090c30081dd03be01a416080cd00aa231e075812c918b1f7c3e3825504e609c40b886390cbe19842c98521104e13b430b84151041230e06c82c09183053c0b18054917f068414748bd82e209c244cc2bd0606093402a8031113122ee1a3841e917316b40c7852090f718e443d48b78b5a148245ac64106121a32459c17904e122c62018616915f04ec19048ad812209f23b6c3fd09c9166e355876d0b3522ae15b833491530c243ef46b3800a1acc35848a78b6219a2452c25504e5228e04b82909143095413a489f890612241d9489d869e226e00283a90d621e0439f4899837e078a445c3fd049e17fa0ecc6890c3a207c44585a10b660ecc0ec81f31131076634786890c4e1874320888b0b6220ac2d688270c7a207c2d085b3076618fc411889b0bfe07642bd4891857a0cf20ecc6270c3a19043ef85930c7a20a42a9830b09da18fc411861b0a2a05c40ec82f90fe907662c982dd103e207444882d50f8e0c34076827b0502015423581d901ee01c244dc7df0b2616c441588290616207c2d085b307660b7440e85eb113207d417c87f511220b543e3830d04f60a0402a81bf012201a40ef82c4913303b416948918cbe183c448488b8d1e0c2c4454891912a0294148488b8d1218f441486410fbe1a3c31f8627103e222c4488897861a015244ac28f063e0c840d081a700be224e023822f0d8e1e0c38448918fbe208c16e881d1012015c12485fd07fa209417c87f5051e0a4443b81a7034a028c447c0470d92223635786ad0009222e40f82550f8e0c3402a82490bf2080c444c181031e15ea443c2c903fd22160ac814900a9220e0ad8338910315bc0da81e290ff0d3420d487d8d921b2c35786b30d5a1b7c0028199014d21ee0d085370c260a3a43cc0a1085d21de052849d05c221d621686150521) (ReplayFast.packedGroup 6 0xafc06a8561100216b42ad88030aa20ed60c884fb0a41035623680d5010202243c683b5132e1ffc4a5844d082d0ed606a80890f1a02041da844d02aa105e01680e4876b035404087f70fe60dcc23686550ffe105c4b5865d076a1834248841b08c60edc267812f01f1105e40080d501121e3404082550c5e1fcc1b9846d0a4628b432c84170836100c3fe844b0e5a06540d0898f10051cb614981cf012e00540704417882e0efc30b83530b021cb43c0876f0b31148e043826f02e6148c51b40d58fe60dcc23680d50ffe265c45081730846107430684070cba148e00283bf0d760d4c393872e81ab095451e8523079a1fe42d280d48a472004268c17904e911862bc87db08da118426885230ff2122c24283b3149f07b40c18200947b1fe44508171091612144ca83b28a471ffc4cb85231001265e3178255147a265c4508423083a1444526c60d0cb928f63318a370a2209c24cbc26f0bda265c20d86590a0e185a2f6c611082e145a291c18506b614a2268c4d10a1b16b440044d18b2611b4331865d0c16183428a826f083911863ed855108da11843c680891142107421181710a1e18341a388010cba164c29444618fb6095401b8461100e13444018553100216b452644d18caa13441e6863d0ff2090c2e685a10766117c348868906160c342f6805502a228f2268c63d0aa21fe412185cd0bf60fdc1e283fb0922117c44b869088c300dc3ed862f0aa21fe423686550c9619742c98a4d08c21ff4201841b0c2e0d1c28684eb10020614291446189a21182526c8030aa6090c400818511aa07ec51fc1e9037d245615182a1015a24524f1c5ff0c020f342c483b288c3112c321836b149a1244230845f0875269e31489a68bab025c21644d1889a190c1b58979149a0e644f183b309a20fe42ea8a3f088529361e483c50721292e17e82fb00a929261a38390948f0f841ef87e30f6221043478a4585ba22fa521c62f0fd9176e2ed85650ab21eea2edc5db0f59238e12588e294830c3c1888054947f02bc02a4a3d806201c251dc3e107b617fa51cc265059d28de3308a358c1a106a519c403085d28c61d88490945f06cc2eb8546945b250c1384a2b8c1209ca514c64b0cc1289e04b843e944b13ec5044a23812e124c21f4a218316148250fc027030601c40fc83f3143b07b41d94a1b928609ca50cc409092a10aa50bc64b0cfd28560a881008d531e0c354800494271e043964a1185ba0a3a507c03703c528361a3841a9417026406246c38f021b0a4cbc47713ca198c32e826f132d282631e85cd0a89281e2d78666940b1104221840f097d280e384822e93af275c1394a01856e0a0a4ffc2d5100d1d163a283a893fb065415449fb84aa0a4a4fcc3e90709239e15282a30442239a4fbc58d0bf527d6131828093e7187c2a749f190aa27be04480c893db0d3420f49eb8c3a09ea4f4c037072d279e27984f51135279623b841c93c70dac4bc854509fe0eca4edc9db13c3183420e49df813a026444749dd82f222824dcc34d1371276e211865d068e164c29349d984ea275e30a841c93ab066c29c49d3832a07424e8c0a10c760a424e7c3630a71273621483848d931b2402349cb89da14d24e4c5b90405271e0da82a0938b100c20e49c383120adc13d49c18ace14824dfc3610a891cfe31787f08e771cfc1d4459b8752166c39d49bd88da26b24ddc403083526e62768512936f02c422049b5898a030a4d9c13b018526c628b8611083d26be1a688e0935b0d3421149ab81620a8a4d4c01d0191269e3158870934b02c415a82a2934705c413a49a18112107a4cfc08904e926762bc86008e831d6c35bc3a90d6e1d024cdc01d0189227e27e889f0ccd266604b80c2932f182c28a499583da08024c9c18b03c2002c29248b5829a22d24c8c0df000e038a4c7c4fb0c860dac2b4854a917f18e445f498d8c66192c490498b8aae06840e64989834215740e74987811209da4c2c26505e60b3a4c1c3cd0b160eca4c0c04705e225fe366877b0e4525f608f86d380d60152046c005011a1aa43c186d292f7167c2fb4979895a25de207843a92eb0b8c18f497385aa198211dc23b00a925c627e851e92df094411e805492db01ac10c805492d71974306864f0c9a106c1d483530e761e0c39446ab8d561cec1d449698c2e104c289496789da1452356c7850d5925961b8857106d9258e325865e92c30dac47a861f0a95257e1ed83e10bf5257602d80590645256e2bf85850a2525660928467097d255e201842c92ab0e0c02e838092a702244a8c2730d07185420f46818d06180c340494f8c12183c33f494d8ba208ec2ff494b82a605543ff49498466076a494c44d1251251e34f88a6928b100421f49438c1e19824a0c92700aa24d60f48934927f07a4495493d8442078a49dc6970cd124e60f48054926f1cf41d44935860a0b32499c571100524c615d88a9830222a244bc30b112d24be2d48800925b1a54491c4b10c7e1a3238ac0eb1246015236dc6db0d561c5416d492b81d60152494c15501b9249e132892581d60c1c1674923846607e2475c2f511d5248624d867e92170b3c169811d1215247e18482a2923b06c4182829e923712340aa83f7089a13a248cc3010606015248bc2f3054524560d8805492270b543d049118486243e0c281e4921b0b74167490b843a)) (q (ReplayFast.packedGroup 6 0x2a4623b894b0ffe287c3d482dd04aa18bc3fc806d051e0a445388897100e285c24984e309ca113422483e30fea1ff42b28429139a0e040e28419114129c650a8acb010229c250fc06d15222abc2608a1e955f2b243fc87ff159a04bc0a8811d099e225c02a83e3100e08943258aaf0cb92b360368183159703f4561c2c903f12a4656482dd15860954317828f0306065454881dc8e1f1c3c3bd86ec959301b423b8ac3143f252c3ff82dd0c5e1fe456484930256285c403830b095e287c02a4ac989c62b1e0698100958b16841d94ac380da252c3ff82dd04aa18bc3fc828f0522060c0ca81db03ba005401880370aa21fd44e68a17112e201a4e6c49309c6139422483e3139a1ff2560c49308752af632380b305452a661e681fe81ab0acc179833280db03540368a99048e2af255fc0b108792af617986a511052a6606a806d0ff203bc55c8a99042e09243fc80d5060e015255dc03701c92a6603687f901de035454c8ab984ca2ad60f682cc956317243454a9980da03542368a990b262aa418488069553192c32e4a998ff22ad254ac26512812a3e3c381790f3903de044827280db01b407b80d494ef0f141e685fc94eb022450d4a5d8112030a4c1c08913b103de32a826514ba03dc122894081ef1954179826514be12441e6846d040605c407b821f8102276207bc0f709220f341e28a77151e080a036c0d504ca260c403864b0caa1a9c52e846d0cba164c54a87f500da09244a0406d84ca18a4325865514ba29d40368a5f09220eb41e289e30bfa07fc2b6821f0bb12a563ff8983100e18a406a82650caa29742368267154a1ff43238a950486092411b805501660c1c1518a99058d2a562368983100e192c32e85931552080a036c2dd060a0c1c33e80550b7617f40368a94930719544c180d4955b16b4294498394ba09941848941059a0b3c52f8249130603cc2488aab84060f14547c00900e129ee12883fd0bf924e604488a48a470be434740d5955a035449c85231555276e161833c8a4711b4291881f0f22022454780ef03da29ec0fc452388da148c1ef83dd0f2a02244ec841d084605c4200860d08060d1c1a6865d106a20f42c985291562025c222861913b52ac61a6883d133615d43d84523951e03bc55a8ab10d3a148a556caab155a24e255bc9d9083a05cc2038405113521f6317840313762714043826f03a6073400d8377033a10bc052887d008d2ad60778ab383da07fa558c46d0b261974306864b08360d3407785a510d92abe2c985fc955b054c12386a506720be42368a75155e164c32e8aad0c962122557c247152a0ce2556c2470d4a0ce447583fd153d2aae49c80d508da1fe43fa80ef03da2aa42d08200955305c44ec81911002157c1a68aa78bda106a28fc4fb0ace147a552c4031376126c53040f782ae03dc53b4a9b9536011a542c9d9083a05cc2038405000a12ac35d87270ed129862648375085524e649c824714c129ae27d86430a9d298649c8a6b0caa29d41338a8514ee055c1998a61058612441e68aa38306080a535ca6b12712a862dd854e94d7195453a815314d6298424883c5153f00940384a858caa297454288ea9273035423687f30fee1f6c3fa87ff12721e3404489ad11422794211880102e218341a3865d0b2614a42a882030452090c3d4801d133605cc4f781d1027206744ef4a9d808e04fc54dc6c70f061b9a49cc65514ba24e4124823700aa2a660a28a7c952f190c2a349398ffe11b449c87a90aca265c40085ad0322080a49cc7ff08da29d454889390c1a106c1a3834d100229962d681850a5124e632a8a5d08da19742c98a6502a2051449c81fe94cb2994530803109220f140384a95910e03e2549c8070d4e19f42dd85f8952315442ba84db932e200206ac4db01a92a3e122823500aa23ac07582d103da03ba221c3df07b6139a21ec43d0c36110a546c1a110811bd63c286f49517190c1b584429513025c00a80dc950f15a428f4a7d81d6023c07c4a7985de25fe4bf80468d9b1dec3664a6d885214e226dc26709b629b41238a7d150e29e40ab803505860cca543c4db0caa297447584db150b1954123815714ea03e42318a69110d29f626d865514ba29bc4758a7c95071974540c17114ff164c1014a7d94de29e61238a7894f705c44ec4a798caa29d453bca5d14ca03cc0a3805503d20b4253ac46d0102276420e81710c1a080c539c5930cb929c60b888a094df091c0ab8a568e7f18a439f4a6d805a136c32a8153048e295c535c08f14cb29845328a69879a1242533c255117d299652e80f914c724fc0ff4a6188c603e252fc463059d29761d583af09212966316862f0fcd295e1fd807094ab060c0f2492b84aa0a3a26dc2670d4a091c49584db14b2054c52a803314ad296612386a504ce0b0c52c88eb0669296e2d985fc94b3058c19e4a55848e0fdc352815300e2295a26dc2670d4a24ac12383f70af229541fb86a50bfe136c4f1846308be139c4608225043e0b4226dc4db14af23ac19c4a5582c6294e01a807094a30b7419c4a3d85f20ce2516c56d0b9a17fa4b5c12f067124ae1fb824707be28ec2bc815b067a139c22682c28edf17242d085fc89ab13540b188c112321744347472d84aa22ca291c2f903da220c1688235048a24aa230c0890839105e04489c481ab11843d487db04ce) (ReplayFast.packedGroup 6 0x1c9e1ee896486e30f741b8436d87ba0db21b7c3dd06dd0da61ea836886cf0f541b3436587aa0d921b4c34106d10d9e1a0836686cb0d041b246bb8e4e1aea392c7270e491c7e393871e8e071c9c38146f18e4e1bc2372c7270dc91b8e39386e28d8b1c9c36243a98ece0ea2023c767008d00163b380048ddf1d9c377474d8ece1d3239bc7670e6d1ad63bd86b48ea71dec3bc440d8f02103237ec7810df91bde3c086f68dbf1e0436f46d78f021b5a399c7810e65097e3c2825e89f31e1427c47518f0a24da3a1c7850ead1cae3c2872a8e2f1e1438b46d58f0a1b52363c7830d8d1c4e3c187728d9f1e0c3af44f98ed613e2206c75108191b2e3a9840c87531d0c1d4425f8e26097a023c6cf008d1b1e36380468d731b2c02340058d72001235ac6b500091aee35d8004922b0ad448a49e39476278a43bc63b10ed135635284d48e7b0f6439e49e7868a279a4b0c64312c1048e123812281df1ec40774a2f8c7a28ba56dc5a71329259e2a98966926b099449a491d84ca2472488c5751221237e2b988de916f00dc45b440d8686103227cc34509f117161ec85c487d70f4c1f54353867e0d4a2e1c3d90b8512ae1eb84aa894f0f5c25344a987ae12a21aac33f06a90d4619f835087db0f4c1f64ad586122b524b6c3e112d925f61ef897c87ff0f6c1ff44bf87be12fa25ec3df097917661f085d892b30f7c4ac4ad989da14da56bc6030cc12b1e321836b0a892abe20180a1085927a61b589e8947b1b84366c6cd008d1ab605484db800a1ab436e41238d3628f206ac0d5155e1e5404484db02460bcc19c8ac70d4a20e2563cac710f92b56320869095a7096412b86b2959b101c30b497f92fe0bb24cbc0891455136e06a812300da136c1ef83db0fc61e5404488a1158e265c41c4ac782e227943068a7f15952a9630c8526952f06cc113495f8d4a0ce226dc0d5024601b426d493f804e076a26dc267152e0ccc1618183127d0356091806d09b6257c06a87e292bf0f6c1ef895f132f1a94272495f907218bc23b825507ba0f6c1ef83e1132e1ec4566883d0b5a257c2fe85730ace1a6c40f884110922a9445f81a1106a0b741498333012e2b1c21e49978c5e11dc12a82bd03060ccc16e828f032a07742a88575132e20f2568c1a1039d2b3e1a28616959b11dc2b08996959711dc32e4ac98ace15124a0c34d070123a61a6851a90fb11dc4ec406b80d623a2091c87d128201ac09187f915292ade23b86609283048c4a08ab90ff201b443e80fd01da0ecc0808265001e2a5403783cf03e60b324a0c87d02461fe41838a5690fb2adc09187f904ca21f423b87ff02b22502541c6130a2921f6091887d0f1a2a0c55c8265156e1fe44c1817104060b3c07680f107660f2c009806512812a0e55b887d0f1a048c3fc8309060a201c442864b0ffe11dc5418982956f1fe4557c06d152624fe49f8202952f2b2c549c00d020123ce47982a890fb21f409182650ff205444a04a858a2a2936309827490fb1fe426dc06d10f9048e3ed812309b51c5625883f7088e137a26dc78d011201b452684db025e022431789ef0186228404e80a1025e022412a87f90fee1fcc12182370f52221400b8173038a1ffc4ef828f08ee132c1748a8489b71fe408080fd01d603b4006800f1142136c10081e903da01541d9806f079d136e07687f903e6136c40081790f52090438a4a4d8f1a02243fc806d114205c4101859303f224fc0f488850ffe287e23b8a4d13c924fe49f810101fa07e4076858b0766001c1e3807082471f6c09187f9143e2a440a28a56952301b4538c08f0201295e124823700a921f643e8a5694c7021c4474a1f8ff2287c4a58151028a11dc02a81e903fe07e42c981910cba20043258997059a201c2a885610aa6188430e87a9145e200a52bc9cd14c603f250fc2550ff201b450f893f02e20e7c13a4a1f80da273249fc0fd127e07e24e6c08f142921f62d985a107661ac607680fc873f020408042178066295a091c39f0fb601b410b87f9024601540358241142a03f43d4808101da0b24450817102f2080440084db8b6e16941d94123823a048c07e439f8fb6136c3fc8655073e05540a888970d4d0e7e43e87db09b61fe40368a1f139a0b741cf87da8a63124c33f439f900e192c26080b904aa18bc3fb87f300da0a3c1488a170cfa197404b8493022608442bf85f10a621ea445f81990b861ddc3bc87810ef61ac436f876514e2129c054839f010e2ada538c0a30009287e3fc806d0caa1a9c4e6ca71112d21f643e87da92d30fe4270487d88ee252c3ff847b08e6136c16e82550c5e1fe43fb87f300da0a3c1488a71032a025c44b88070c96285c33e84930b7608442f887f50a621ea445f856510061cf42bf858512d2185c400840309f6159c54b87fc8e7b0ea42e1873d0f0a1dd22f8c44d07ee1382298c5bb032a1fe42988449087a13841b785f10c8610fc30f85468a6316ec0ca87f90ffa0db4201861709d614c4401856f0a91136e5488a1f0f520b7412a87f910fa05540a88897117e136c401487d9522287c3d482dd0172095431787f90fee1fcc0368a93051e0a445388897100e28a450b849309c6113422487f50ffa15944e681c710f92a4e5488a1f0f520b7412a87f900da22fc5388803112e136e3ff88070c9619742c9862f0caa2a4c2a8856709b5))) (q (q (ReplayFast.packedGroup 6 0x10ba64ac59502ea226a649c639014232461b18a32991f02144464bd397a6031a646cc190525322e1db889899130b8c31a892a838709540e1831e990f11c43278660990b198432f83c1190711c439d41c3851e070c1384c81863e0c9461782df027a226263fc22d027a0c9263ecad304e131ee36486b9111a31e6569808304e52a0e541827098ef047c3464c7598ba144a639cad30c2d31c61a68a4c972316ec5c84c6f82f2146a636c179039931ae17282e7113131a62018c6781122792632c007001a0782631c1950a75318603980a698bf0d8c1c24c5d8c16197262dc61f0c3226da62cc66b0bd219b2094c171050102d6220843b025202d262bc4930999315621e8441140a188c0958abc98a70d8c29d4c4b8ca2312a628c4030855313e4a7828e989b01ec0534c4b8ca622625bacb750d91312604b843c988f005411481da988b13fc3124c438ca619ea620c0a113a218542164c3f8c0217dc10c85d8964f05e45934c3d86c210c261dc6150c0e2bc258dc46f08ea2c6a61cc3630a6930de09d8322986b055c125833c986702244ee4a4d81122932618c4fb0a9524262ba8908985f0b84616c135064130ae149828f0d6a044437080a8985322343988364984718d412a82e30521245e1328916949b05e45268c22984f0d94612c7330e75308e0bc851687370fdc1cd4c218c1e19f260fc4090816226a60ec3e30bf5306e04f809b111d306612d825d1119305e050829494b709241fa8a5a982b1a64609c3090c822ac2608c1a103a1303e17186350cfd3036319849b0cf5302e2118a8706922262604c2470679301e11181b8980b063c5564c038a26184420d4c0188e619825ffc5850c2d2ff623b84030c66126c4f2842d0176132a5fdc4e5071e138a5fccad316520c7a5fbc2dd0d1d2fd627d88b897e709141014bf1880e107a5f7cb8111392fb60838113099509e613c820297d7084410681cc97d305fc0e74be7841a1cf25f2c4ef0a252f8e279861697c3266c08389a897bf184429c4bdd839a06541504bdb870220725ecc73b09e21aca5dac4b117692f5e12380d497ab11dc5144bd3851607425e8c3bf07512f3e11582e5063d1dc60b9888c8b331b24023888d0e2208c45d543a98b320ea43b84bcd846207425e5c40508352f263a483ea978f08b409b83248e8304cc04e80c688fb1d0423e4bc5803a0e125e1c3d307ae13225e0c0bd039d2efe1a1833f08352e062788b80977b13ec2b4852097772d4c44c48bb810222ea5dcc83b102a22625dbc2dd06412ed622384e289ef13dc30b4bb38d8e2ec6384823095e30a3c5788290975f04dc35c4bad82620c825d5c1d302ce07425d4c21103a12e9e042841e974b21141d94ba3865e080a5d0c08116052e7e41883b2973b0d1c2934b9b8b52199a5ccc5a917252e5e2d78b2c972b0fc42724b93907a16bc1d94b91832a14da5c7c62d12ad2e361fb84e4971704ec1924b898b72169c5914b878c5e1f025c2c2eb05d21b225c1c17915092e060ba851496ff0984155827a96fb04cc5bdc11101852de612b82590d662ca25bbc32516eb1c5c16d4b65802e2d925b9c17103992dc65a0841d0eb72d5c3ad4b6f841a19f25b6c46f09952dae27a8538893312642654b6987d6133a5b3c281050609841624b65826e03225b1c6970d46219a466c8cd100d2d86349869f10cd2d7e1dc83b708452d7609d8b5b87a60f5c2664b5986a623825abc41d077a107a3adc6b70eb611fa3aacb410d8e1b343aa8765094e100c470841d077a11fa5aacb41094d2d4e1a1833f083d2d4634f8836969f1a843498806969b21b45a5c5b50cd92d264468b478ec2129a5a2c22d026e0c8a5a1c1310226030a5a0c40508b2107259fc49b01552cf6201840709b7136c0554b3b8d8e1b24394888d080e107420f83bd06a52ce6084810b0cfd050e54d8142966f0f641eb867a959f0d0c5674b358f620eca550c19515412cce04a8b31831a0a0a597cb2f07d52a1e202846f08390d5e1ab8a86965f1b8c3a74b2d8ff20eca595c49f01552ca617282e70d712c9e27685570a292c961f586ab0e8d2c8e3e583b296431f8c1d94b1f844206ea58ec18f04f52c6e043889a96330d3428b4b178d762c5623784750e89298e0b98a6296270fa41f28b04924318cc4904b118d721ccc1b34b0f8c7206842ab84ed0a712c362b18b0b869a26c2584c5b10cdd2c1e2c9866e960b125c24f88989607005c09c80c893e727cc2224b018192030c00b89de95ff101c04c807e95fb101c20e4afb808e1df42e14af9812a040257bc5a70b212bd630f843a928b124c4a24af1833a2bc2579c49309952bc60cc89de8da30f54368836895df164c28a4aed8c7a174c2a24aeb90c215843db4ae987fa1a642744ae7832a0a4c04b80dd03ae037a572c64b142e0c8418f866102161164253805f15c71af43b44ae18ba613fc2c8423b848208ea56fc2f305662b74199823512de02b45624add847e0af41994ac584ca0a7c1518aaf8c8a06ea4afc24712bd0cae164832b03fd28760fa801292cb03b44c2493784ca0c241664785804e01c23bdc235048a1dea3c1c61d059d1e0624b849b0e8a1adc36586bb09e2185a3bdc8eb00aa03ac168477984aa0a422a4c5490c3215323b9c83114391dae35486b30de61cec2cb817c8ecf2b140ff475f8ff228723abc63b155d) (ReplayFast.packedGroup 6 0x100c43c4dcb8c2618141474a23944619fa6e4cbbf010e22326e3c0731945371616a862f038531b62b08c6c9b870b543ed4dc185ba0c7a6dfc1ff03f2164c0b885149b7b0b544b14dbb90d21f544ee87ec9b6f36dc1914db985aa0c7a6dbc13b063e244c3c4476783fe16cc3b34db59836030a6d9c669079a19aa655c6030cbd27e600d89f8946335a40628cab0d910eb61d68a309b63016c0644daf810a2bf26d6c4771b57317467f8515010205c414142f585ea0b424afc48d0cd509e63f1827902ae23ac4af4da9984e14d24afc2790fc6051c4b7895f198129de2ff83c70bf1257e0f482d101da36a40ff427994ee0c541238d610fde048c3f8864b1b56257c19987e91b5a1f043f28acb0b2609e40804dad81aa1f926d5c24714ee03f444380ed1b5316cc2d08b209b3b157c6ccc34d19ed29de1238a7694f703ac07c4a779b2211b453b8d9d0fe129de53b86a502b60ce46cc87e30b9224642d08a7a94ef364432a87e31b521fc412382f90d360ce466085d10d1e117c53b84909b5336442368d9d9552164c6ce87c1031a369e12382029b4b19fc109867a9b471d146d0c71f05ad367e023877c9b3b364418a8d9b80da1f926c8cd910fdd3666242848b1641365e0f481f89b2b03b41674d938b160b326c8c6a10cd619a466584870b3e2c826c7c6cd0dc202aa6c6c86d05c61faa6c5c2d518f93626407882f02f235fc0bc82d51b0f183c1384d858b2e11e43314d838c9633e44b186610b2e11c444c4d81803a031a6bfc2d504e22b4c69b4d7d82e61aca6bdc54911de33b40dc4a9b953605026bcc0a106d135de4a788be9aeb095431c81a1052535ce2e885f89ae30c5c4c54d6f8b6616845d24d6d83da16842e385909ad703b42354781959e1e026b4c01719492dc65a98b709acf00644fc4c278682309a59ec34316792bfe0428afe98170f741f085488f030f5c3c04b3b96a62cea210c42118151d561eb875496e30f5c5b84cdf96b6337a670c56f19c10d2e19f834a8a63181c2984b1387ae2c4a699c6331a6521d631d887498770d0c61d4c418c76310260bc63b182d3596319867a960b0f5c58248d985622362613c3d7184d048615881209443159c5104cef867e33ba60fc343183d358e2d98cc298ef15a463b4d278c9e300257fc25d15fd24fe120893e937315544dc4d0b9a16239268ac5771a4d243e2bb890e99931a6c68a4cbf8c7e32fa4dbc647136d270627d89c086af13ec1ab4b638ada332228fc5a90a3d23365b188cc9ac31a845844aed89fe2bb26afc8490765357616a8d5b969a21ca6acc44d0735326600b8c988b0f185c29b85870b89355e04b812f01bd2c662768555163135560f682d29aa70f8c2674d518b4e19a26a7c5930cc5353623b82d514e912fe2d3866e88cb004400481f103ea0b3c03880f3079d04ae0958465097d352e30c85209a9306d43228c309a8b0bcc13282a0927f060c49f4d258c8e02da46cc5710c8a06d41b588d90a96092c11c8d4491b306d42b88d2511b1309e24d8497184d34963108619036a15c469249718aee25c2618c56b1861351e2d186689a8b18845258abd00a9350e13281b1060a0a826a0c623087534fe19a83370472330269ec1b50a92179c0ee4d3b87d204f42674d3987d213324e7c55509da273a69bccf9190934d61f4838686970d2c44d4d3389362484306842a824f0a9409382a09a631e843c482d50f1934be325867a9a5b10443124d2b83ba00240f14d298482009c52a4bdf97be10ba693c02f06b60e52692c2a103c600d4525412184ca0bcc15182a10362346c125805502422612691c63105ca170433e490f805e243a690c46d0cd5347e3a383ea9a3b16ec2a44d1b99820cca68cc36b072d345e17983349a2b0c042e8868a9a2718d45c286c91a23127c33f4d0f87c20f7c3444d0d8b121762685c3db07ba002c1c84d09806e0792210c343067e1082683c03503c9341609d89a8816f048405b4d03895e1a32638c56318e134060ee806703c10a9e13182ce853f0a9c14f4aaf955e06e2369c1190da51536321857106d61532298c4010c1a14c4235493b8b6a24ea67fc9e10cb933f634d82ff066933ee0bc8259010609d267cc64d0b2a197a67bc41f0c22144a67ac73b0d9633ce328861697b313bc5ec4ced8c7a33b2678c60f0cbd33be354872906a133b62eb83010d1533ae4cc82a891f70ad447d4ce980b62602673c2b5015a038a672c2b51101338e072811b01c1338615a81b503c60394070811b0475337e10584cf0996018c08a86b899bb0d344a84cdb841a082429b4cd9836a191415a82a099af1a4c47cc63d11f1335630988b299a709c4309851699a305dc3594ccf8d2619aa666c179045d2fd62b38bf49997123c2d7866c9983055c6604cc98b8e13fc5634cc7849a0adc0ee4cc58b8e13fc2a34cc38486080a660c14700a931de27d898f180e2b1a510c4fb0b5a28824b6c2ff0c820cdc19a8c7712d928962b38a24997f12c434c8688997b173431e868902561a2a65dc05d00b2133265ccbdf085532de0d0853a996b0d8c2154953869a254a659c25504e132c612185f8995f059c1384cad8d6e1d942554cab81062232654c25513a1329e0bb8270994b04e40634ca3833a06644474ca18b5a327e0c885208a4b05c42924c9d8276326e23b84ca993330643644c978c2a)) (q (ReplayFast.packedGroup 6 0xf7c1f0869b1bb12756155803907b60f8412385fd19fa1a84424884506632ff4418432d8ff217bc3ca8d0b107200e41ed83e1084a20c419687cb055609841238b1d0bfa33f441e86a11092211431489fd1596165c2ca833101022cc2198c7f907b600e41f082470bfa1a8442284771b5e154440683d1150e26b44f2889b0ea2207c30887310ada0d944ea8840865b20c404481c10ff200e402983db07c2091c2fe86a1108a03540978331065a2b16061809715890136350804c9a170f6c01c83e1143917be01c83db07c217bc50ec6a5009917be01c83db07c2013441c82b30be61a6c3508849108a0ebc41a864b12420b740a98332875f0acc32381f78162245a0b2c03907b60f84026c2470bf900e62d68165009a1fe441e81f70bd2070401c8593075e16c46b78c1b02ea342c42085ef143a2122685c551101a0f441ed83df0ada207c6f288490c96197423688311bce0d3423d847310722f9467b873b09ca1acc0aa80850f2907d6314862f109207d43f14c1b8aa2259c420856d103e23a441845238c4e18a451d8848809b16c40fb85e9108a01342918848809b07dc2c985e90c961974418846d07b60f7c565804d1071284623b883083ef164c0fb8a110d361a943508849107237a44224a1187b60f8412385fe83ef05942d6883d038200e42c983af00a60f7c1f085b11ade07dc42485ef1082302c56a81b88bdf259c0b881790f96098c31585ef0c1e27f43f182cd034228422f7c3db07be19746f3846d10721a6416984e501e227d20fbc3af02ca16b42d88d6f0ff220f42b08593101a0f741e883db0c962e0432e81f709da348c28983471bce20e441889b90832207c6858447072a113441a80150f2a03145b28c1a83ef164c1d785ad0b6235bc325883d0ff2197423683db07be0f8442085ef0bfe08a40fb8de710721394097832305c637ac3f145ef9082164c1d781650b5a16c46b7864b107a15843fc86290cba197c3388039101a17bc3538df104560c5c18e867f0cfa11646fb85150a3613bc1de8be69bef0ebc2d88d6f02ca16b441e85610b2620340e4883108f61cf45f2834d0832207c0648d0b089a1e526f8cc0b032a37c40e64df582f2073a6f9cd050f29146634d852282cb1ec428c85ad107a0594420859312ce00e43d882431be127f61ef83e10c962b5442445198b5a20f43d885930a3227f26ecc2ff0d1d27f612183e107b617fc2b789fd108114663d880390a3237cc3e545198f621464315862f1bb137ce121818103f137be15688a88a3306542d6883d0f62090c01c8def0a321f8a6f7c1b5108213b42a98dbe8a33164c1d785b11ade16b441e8def1092258c16a87f90d4a20e42f487b1048600e412a892b05260ba46f984ef1be20f741ed85150a32157c1a3881f005e0e526f9c3af0b6235bc2d6883d0b2600e412a864b0cba11e423b84710f62090c4068df112ce09d439e80730f0219ea6f8c17103f137be40683d107be0f8434d86990ff220e416a865f0cc633e4307864f08f209c4139874502ee2b5435d87e31bdb01cc1494de3806e23926ecc841036a1f8a6dac2dd0d21331e2ba8189198d343e1ca8cf1869a207a51dc6931a1d07d63208d0e807316c401c41658ade302a026c15b09c900e601c88450b2607cc6da8a3b009a1a6c35288491bd220e2026c1f3147607d42d685931bb220c43fc883d09da21142c983dd07b6154c4dc8513103e0d1c6858395006e1e5402687cb05aa33c407b404d809a137426c8af8809b0ebc028804d14d2059457c4dd9907a1ec42ab883109da0f741ed83df07c22c9c4dc85130f96207c1a38d0b072a001c14180d9058a2b5435384dd09b204026dac5ad107a07d401c859313fa1ec459387cb1a7f098c6f1452387be0f842914bfb84ba02641494a1d8f62192c2a8883d09da14ac40683d107b60f7c2bd88311a46144c5c0865d1bce11b420c883917f6137c223812f02aa20d43ca8b651b6927f62bc881f137220c201cc8410b5a07cc0fa883d108a164c1ef83e11bb209943228ad51092192c6f585510ada17a42b7881f0f62197401c87f91a7e0bcc0978153066a1e54155801d018e1f2c0bc809713fa073a01cc3e107be2b54424864b0b2619742368963103e20f402683ab05aa379c3e5883910620d7c57c834d02aa33dc01c8081143937ae1f0864504ca0f746058545036a13ac3d885610a2a05e43e58de3812a0a026ecc7e3108a21042c981f31bc61ec42b783e107b617fc6ec88490c96302c0ca8deb05c61fe43528de7107137ae325865d08da258c6f488390d4a1fe416a87cb15f21374146809707ba0f6c1ef84e1087a055441a80a10f2937a63258de69bb3302c0ca862f07be0f8431e86990d2220e416e8dd91bcf2b2c4184de383e61f8c42088450b26014c0e081b9181617a46f188491bcb18f46874de39082302c2b6881f0ac218bc406864b0cba378c3fc82e30cfa285c22c8831069a11ec5f285130e7a08446e54de387ba0f7c1f08d3f025e054c3ca801d018e025c050883513e7190c4f94d3f88da0ce416480fc986b30d44758d3e9bc3049c6a180549bbf1f4c2b087a49bbb213c044879c9bb7295c2d981fe9bb3183c1474dd781220a0a14ac86902f21f52146c2950c120a326eac06d0ff5374e114831e9ba30b545ea4dcf81aa1f426e6c08910f9287e0448a1e90f3) (q (ReplayFast.packedGroup 6 0x20e441a849b02e2148c265813d026a284430a860d04e20c6433f4a11899205c4291842d106227644dd8c61076e298459749f38072080c01c89f293fb05e44c149f38be619a2444c889108922b63208a3a911300e433485f316e5161e130813b115a1e5228cc0210d861ae2221c04d08861f2c28c858703ea0b542368cfd0072222413b81710405222616a8c99109236f41e0846d101a0f441ed83df1062021c04484730f2a05542708449106a342c39d83a915a6329c3594587809a110c3e588391422146616a8ad70aa20b5428c883907be0f8450d86630cc228a44a1860d0c9e19344fe884904e21f8c617888905ba0b7c348863d0c7e210441a85870516068421787b106c615e440f488985aa20341e8892b0ef22e840b380730ed5146664c8a291091110e0268519107237043f18a03111227cc2214a0387be0f8416e82e310921a6434749f38c1e18343258a0310921a646f28a469113013428c883903ea37043f18dd9012a117441e865b1836128e0b889f48887013428c8dc10fc6025422e883d0cba110c2cb89f288bb063c4fa44438a3220e402681f51b82098c6bc8095062a00e41ed83e109460c8c097845d142e212434c85fd088637941218889058911763f1831508ba280c3d882c515ea20d425088490d32110c6f28889889a22244fa4af587ba0f7c1f08449087a025c1468195034221043218a8d95ea153a251c04d0a3220e40fa8dc10fc6098c6bc84a3074e0c5401c83dd07a20f6c1ef83e1045217f434c88490cfe19f4250845d041a20d450187b1058a08b42248047087a1df404b85990b85280e2ba8579107a207c43f8830894700e41ed83e1151a0c8c11485fd0d322124251867e93e720e41318d7903ea00e440683d107b60f844f9804100762a3419182290bfa1a64424867f0cfa044c2bf8be7051a1aac0d08a02951b2ce4083813110920a343ca86990576379454687b093e720e41318d7903ea154401c83db07c2317c60b88490d3217f46f2824310821ec44f989f4982f0c8c40683d10cfe19f42bf86ab0d6e1b9c3b284a71bce00f41088c170281379e191880d07a21cf444c895d026e1e5415d8c110f61317e41c81f50aa200e440683d107b60f8411485fd0d32212433f867d0afe08345f388990d6e08b4031805b0eca1ec4253857918be207a6ecc80d07a23264424864b05c625d433f867d12c628a4190857f041a0f0422c8b3900be22626e0c04d012a09846bc82af055a0c546c1c18d16cd35e604a827c83eb18a40fa86991091342e2a885810afe165441e85730ace207c61c884099fb0f6c1ef82290be60c9409784e4993300e41ed83df07c21a642fe868f04523702500c2af04f9146601c804d0a3221245008b728b0f0f4433089430c16183414985390b0e10a43bf84cb176704f435e4ba1985e20341ee83d106420c7c45f813d0456210444c8a250b2e20f25b9c18d040528c623b8a1d869a28da500c551045217cc0b283df07c21a3c16e8c370f2a2b541318de501221f8c420828113e706845b945198982013432a831500720f6c1f086710d4e14642fe459983420a3228cc5510a3220f42ba85730ace1ec440f888913ea02040488df28a3308a412187b10a32166409e832305c606343f189d50f2a2c0c04089f48b3308a4325880d0b320c8c1728de71062165c2ca8b051935275613188ad855e22b22ccc64b0c5220341e883190276285c490867d092e13142638aa90b2e1654582873b1a462fac10887330d860da428881d10702008228cc80d07a20c945e7813d026a360a0b2c2430f61013601c83db07c21fe402687b10aea15bc2bc824d107a210440f85fd0d361a9435088491072211432587b10ff205944184331830228020b2c477156e0d344d688ed010209bc0b88a010f9501363fc803907b60f840268a1d107101363fc803907b60f840b2804d108905960b287e30c5e1fe428c88490c960cc44ea879513e602842a887f902ca1f8c31785191092192c4ea879513e620d4518867d065a24ac3e585990b82083442081d10ada007440f459984a602742a8880d07a232640e7817105022e842cc4a3193aa1e540b287e30aa21fe431785191092192c4f9809d07a20ba451881cf039a005c5d94a318aa21fe428c88490c9627cc14382e9013220341e881710b322c0c09c801701022f4c03184cf13ea11c423c84770f9605cc6be826f0d6a226c67a858112c5166604c809d0aa220341e889df02ea166441e801d0ae6207a4f9c80d07a20a4c1468d6905d2306468949d58ff2091c4ea85ef0f9527564f987f8884f109c29c43318ff205943f18551048e06540d088410ace15b441e881f06621f2c4ea879513e7054c06a883093ab06740d08199101a0f4400e8cfb0e821aec6518a310e7235e44fc43318a3221242f7879513aa190c19849d58f2a130428c884907ba0f842a7861f13aa0cc6198883493ab0f741ef8455087517be15c8b32865b0f741ef83e1117e0a3c1488841032a025c4f941658ff20a142f787951a1620e419688350c5a33f4424849b13aa1f2c0b286a1108a27f44c68d2f1b4a3764041849b0aa220346f4803b002e04e417684cd0e42018c6be81d29bd3126c40683d11bd204cc04f84cb099a031c2388479003a207c1f5856d0e9221042de87509bd30f444bf4dd987a22c0c5be897e99fb) (ReplayFast.packedGroup 6 0x329e2d38487173d32663d98d89109d31c608880c698db090454a4c1b82e2306a62fc19505ba0a7a62ac5cd0a8d30d662a8639186931563f6863b10b530d631b87e68957133c22c84aa9837164c2904c178b2632aa01cc0391869302e01c8de0980b00e46ed48d980722362471c03911c51d9e01c8766974300e468d46d380721b4a090c03902412cbe01c8c54963b00e46704af5807233021d9c039076508ee01c823a8ef700e43bd4adf80722b7a525c039149501ae01c806a948300e452048978072225a48cc0391231135601c84d4922b00e448a4a578072295a473c03911cd281601c8a0492df00e44b7489f8072227a45ac0391169230601c88c0921700e44854a9580722a52475c03911d5015601c8054910b00e44424ad790de0b54401487f8c0e11dc43f4a93805e0d6468c4a479b861fba501c4870b4e357a4ffc1f915322a4a4fac19106ba14a24f9c9ff10e527ae01c8a5f0765269604489b2932715ac27d899292eb182426848e5890a22b62078d6a909305e4304899e908b208c4258c7110b121064348c71105120f6437883989fe35b241acb4b109d20c62da8858903f132c1dc84cc901b1b7c05547f98b6219b2292c6070c1202244d08275068e14923f1c34d13411f2e323826513491ec638f82d88f2b1aec39c4187830e375a3b4c2b11a89161e11f80d48a47098c58e44e1800a1be40bd43e1831209ea1efc167111d0f6e04a80fe87a3083c0e643ab8542349414f41f58936255a0b2c08704e5039e6be873a80a313c40b7404d812e10c201cc0e700a20f841ed8039009a17dc2fd816510721e54422822907be0f8412382430ff21a9c61b8b8b05ba0b543e58ad5031a1a4416289ea82cb00e41ed83e1009a17ec12187b100a221142fb86991092192c35287f903ea13040738795045220341e883ab09c228a41928bcf063e258c5e383c116722ca435e86c90ed220c423987510b0215fc2ca867b107a129c212840308a6185c0b28ad30f950eae0268051108a0f841ed80390bee1a943fc82d50f960c4e0c68d3e82cb0d6c60240e780a221141f083db007201342fb85fb0452039c35286990ff221240b28449089a20c441a881f06260eac3f1897505aa1f2c1eec18d012227d21d5c3e107b600e42fb86a50ff21ec42fd85650d3221240fa822907ba27543e583ab1082302c0ca81cd02e22b5a1d5ca2908e6100c1b183ab08550f7616a89d50f950eae325880d07a228a432f831f08f619e429a858109da0ea2189c3e107b600e412185fa82cb1fe41d58835062605921d5c84510920f7440f87f90452138416a87cb01221174418883d069a0eaa270c3db07be28a4192846d025e13821eec7f907ba0f6c1c88de3068e1ec4189883510620eae1ed83df137611b40aa84e086270f741ef843d01621f8c5018af481cf013401c83db07c217ec2fb805101ce1f8c4228229048e090c3fc86a70f620c4c3e582430f6208a4131809108ba20f4094856113160734420819518150c4e16a8db906261cb4659883d02e2352a189c3df07c236d2073c3df07c22b5412386a680a709845004051809a00e41ed83e10bf617dc35086930d3e20e442487f9045201443ca813b06460b7417187e304ca0b3c16683e107b600e42fb869f10721a843fc879502761a4c42485fb0452090c0f8866d08da03d426585f309361f2c163883515ae191c150405180720f6c1f085fb0bee1a84349869f10721fe4114805300a227cc12187b101ce0b741898323025e161c3e5866d04520f741ed846d1062023c07c82c9040205c40c889d9107a15840e985ed002a106c1a38d0e81cf0f841ed80390bee1a843fc85fb0d26090c04785f30f9622b4132869f10722124291866d08da00e41ed83e10bf6090c3d887f904520b3416781f101ce2b5c1d5813d1a76132c40f849b11ca112c41a43ab8ff20f441d58a47165204d424f8bed022d2b5e3d8803900a606540dd89c118da20f2523c7f907a2302c420855b07561ae469185c1033e26ae30585368757302c420855b106202e401c83db07c217ec11486c307560dcc47280210896074c41a826f13890eae4188285011e00e41d5881f1356004c1a3835f1376352c41a80b1055122b63d880530fc606e44568c0b14ce210251dc18d050127ce1f083db007217dc34988490d421fe434f85fb107208a41e88325027a0c7c1718b290fc6203412189d50f621f2c569827104e635f4043883093571f8c01c83db07c217ec1148015048627540f887b10f96002c2b28aad03a605e441e48e5805a2392221c647135501362218845009a00e4444c69f0cd10cb6246866e809b110c422804d0072222419687cb13e62124508c6930cd127ce18a805300a219c418980390cda0a9c07a85f3831a27d2196c04d0886211444487e3115a17cc19648ad87be0f8416e82e310921a4c347432d8f2a095429183dd07be1de44e88097106a0cb421e87b10af211522f9c443108a00e4334804d0886211429188890fc609541338315007217cc349884905c6308c04b808f0406060c00487b1057e22fc19680e1108215b42274889908a00e41ee83df11121f2c4f98171115a191c0c8883d0cda11b45088795016220c4222843d0802112c678841a942311b44c18830915b27cc41c88ad10920a1441a849b1476132c09d8a10947700e4236866c9423))))) (q (q (q (ReplayFast.packedGroup 6 0x352292c265152a0b3c013824101da01c41f98ba4824302cc14e86290172048434a897b11dd04862608cab152a056412080fd01da060c3c28adb07e6357a059c29d0c4e18ac31780b30a4a04843f648e38d2e25b2292c0b30c5e18b414e852510ae1fa40da82b111b220944c98cc08a4b02cc317829d0c0e189c3b487e50a4a319c3f745258c4e0a7429280b30ed20be434b8ced14b2189c34684bb11c6265e02a8157067102ce3178525053a1824059884d011209cc3f487ff05aa2b1443240b38c562974059899710a102ce6f38a5d0a4a0a743018627036a02cc670899710a620bc4078a2b0106346c427856b09f631526f3ca5d0c5e265c3f24a5d8c5e18ac292829d14ba1fb456b8ac58612099455c82cf152a03b40c1824113920eca52ec62f053a02cc52381b519d602243178a470a4a181c3138ac501122972675c7fb05aa214a059c62f0a4a0a7405c82670c0e02cc67582c10fca225c6f387df1a5215ac3f187ea9bcf225c2b88d2899d702cc1848524816718bc14e80b904ce181c05982c10fca060c56d89a31696379c3f587e30fbd268e243848f164102ce29280b9053a23bc6f580b3053a181c67587f50fc6268c4004ceb81120a740da85250c4e297609d8cea934715ac52e40b3853a06d429286270ae20dac2a6854b0bae188415480b300aa009c1208089053a18244d181de9bd7099449b82cf01da2a540c187731bd309044e44de7830615c40178d2903ca078410a805501d60b440f9866c9bcb168c2934de38c5618b442d4c1b8c0618241388c1b0cbd37860da8d2a8ed306d43b44d1b85aa346a21cc43915a923be316862b11dd373e07683b29aff0c246bdc265055133ae184826519d523be3138a5910b606d4184826511de0b3a64cc1b100a928ae16a8a2a91df02dc1544525853a189c39f89a7036a1da4314880710ce04ec292886d11de215248fc097134923be044829d0c52269c39f81b50c0e182413a89ef0fc62a540b88015105a09042b881de8a4b18a414e89a70ad613ec2928854853b18a414e88ef0f7e18b431787b50f4e0bfc48f869d1245247e47787b311de1edc6bd88ef053a18a43df862f0f4e18ac3dd87bd0d2e27c431687b50c4e0bfc34684b71b662cd2477c29d11de0be414e891f11de1a74313868d096a056c5c9c96f067123be48f88ef053a18a439f831510aa056c06a8245152924ee2368460923f24ec48f80891afe326249dc29d123e23bc49d80890c5e0c541338b930fd220944d48985025e373a49dc29d123e23bc49d83150c5e18b431582671afe218c42b87e909f615a456385d715ea26146e7c0eb12de373a6bfc91f11de35ee0448b938c0e279249dc0890c52181c4f2886691df24ec6bf893b123e0224477897510d523be49d8de1053a1a5c48f80890c5e18b4303862712ea21643f582ff11de1a342e984b708c211b45c9866e92773784317829d1bc624ec6bd87ee9bc718ac49d886e9bc3247c044862910e637844ba886c9bc318a414e8315169e235a6edc5650ac2209a48fc91f053a18ac428862f1af61f926dac3eb099135ee34d85cd11dd27c62e988ee923f18a442a48498d360dac2e6856d1af50a76304829d0f521ecc0448d79053a21244f8862d0f6a18bc3d387bd10831a544bd429d909227c405c8267058e0a743fd808910821fd431787db0c4e266c04b884584ca247a420c62d0ffa111c31384b10c56200c1b5843b0c3e1fec0448975100215a4292429d8c1236d414e82d501ed0a764248db50c5a18ac4f886270d320a7442284b11bb61a242e688409bb718ac31688450d32235c6e1886e92f70c2449148459b12211214ec9f110921a64317862b12f612c42238ddb0fde21bc2b6836b1516173414e88f89bb7212422389f109620fdc24684de9bb300541c9497b8d3218b4315862710ba216c2b685cd07ee25ec3448c1d095e16be2d783b2916722cc4274dc38b9a32fa6e0c8b310b136d642489f10d3218ac3138db9096236d26dcc62d109536d634485cd10a136261b68a2510b530762e6856d0bed21264f88609109221343ff8089183a21946bcc2d504e5307642680890f6e307464cc97510c1307631787e913d72d2c4ccc2650612123c55c89ea9093181c42487fb0f5202244cc8ac593ca20124ccc089133225d440049998c0e11842368b4a909318bc4f880b904ce0b1c313813b10921ecc3d3808904ca266448f48499b122b1464c886b1092214a562cd89027618b431589f10c122b1407b8851144a17342b38d7906c220842b2801d064a08a42d68c1d07092b1631789f10172099c16382d5148e214c0448ac49b1335744f84d7f8c5621444248868958b0c2449a8ac49af3212c1b58a249abb18bc30387f908da1184692c7e5091e121c3b989369a3735fc6688d36941315b45044d198612335a5cbc59f172d343e2498d210995342e3498b9a853b0a742a449f18172099c16386290c12201c3df89f110aa022468589f304e5342e2608629011218244ba8273195635724f8c0b913e2115431489a710aa02244ba886d0ad2297627d852493e318a4403886702762974416801d13e12976314880710ce04ec316885f134e1cfc313836b165e025c52e885499fb2904346868b097633c62e880549933353464c496d92da23ba670c9970ff53306303884d0fc62182655c48d10cd) (ReplayFast.packedGroup 6 0x37cc17c8adc886b18bc0fb8437086a1faa21bc62f03ee15043f486270e7e2964059878b02421e9c2a387df10fe1fba21ac62f03ee150452381210f4e1fbc27d856b183507de19685410e7e02cc0fb81b5086e0bfc158829f016210d221bc1f7065a10dc05885271bf510de2a080b30ed2150405984370f4107de1968541024202cc31387870f7a1edc3b887a9056607da3b8c12105aa24543d9432d8e7e0c24059862d065a1e622a3c44b06d600dc2b889e915da0e641e18b21096e25da293c3090e7d0cb631681210f6a06d415a873f0c4e37ec056893f0a8d0486090862f0a4e1dc43f7832d062a18bc0a9808f1b3604023b8c527065a175e0a98ade8a4f02cc196862f0f16048421ac4350f4110de3cd8603156e1e5a21ac315130a24d40758af512de0e2606a879682430e2439f832d0d2e33b40e0862f0c0a189c090843511ae1fac2b081790fca220c28a87df0b260dac33789a3037223ba21ac2b311c504861c4873f065a1a5c31780b30c4e1e2c17f89f1024236cc1d943898e7e0cb434b862d016629643cc82b312d90cb639f862f0c5a18ac05986030c120cb41c4843509821124223878f0f161e5c3c8856510821da42eb87a0886b0e2419681c1086e149c21a891711e6112c4898915116510d629384370c5e10d43f487ef122a1f922ebc2730ee2197c33087310e920f0420c8369070225541f64435865a0e2439f85cd144a10d456a452787120cb431788db11e6149c22585d6922f02cc3cd8861089621346f888248a4f236c39f84370c1223cc13980810a4d23ce0e080b3122d236e70584378e7e18bc21b8541148e0c24132893715720b3c54a80ed004a023c1d98a15078a0f2423280128baf1fac3f28df10fbd150639f84bf8b62284221bc6270c5e1cfc1c4832d038202cc13382c70f161da4422830904ca2ae41678437054203b456a83b30a8216e44fa891687130cb439f862d0c5602cc3cc8389089a212c4118df11b1221621c4c62d0ffa182425f885d05aa0e2225fc62d0e7e182425f83899b8218b41c4884a897f02cc316879914b227ac42c830904ca2ae4167897501da020454a843987660ffe2478a14865b1cfc317862d0c4e10e41ff832d0ffa175c3ed432d87fe0cb439f8dc3097d175e25880b111b610f4311830911e512fe316860910ba0b546e0862d05aa1cfc3158c6d02e212fc6c445d3890a122c1d944bf982e2ef2196c43907fe1cfc34a862f0c4e0cb425886890ba6175c42089a3116a138a196c6950c4e296424684bf06120cb468185ae87ff0ffc570880102f21fec62d88830fe9316e57084390c5a1ff43178c5b0fb52b863178e0d15c234643f48a471c1d34667048e0708712b861ff873f0c5e181468c87eb0ac205e428a859315c2268c3364c5b8e7e0dac62d8a089c27023c5474e0d87fe383467588b29c2311b426548b38c1222ca706c62f0fca346668c873e9c130ffc21c873f0c5a182452c885902f225d4040827105aa2174293c30904ca2ae4167829d01da20d21ffc3ff0e7e18bc70487e91c1a149c707c9150fdd149e27d86070c1209c40b885b51696149c2368a0c9c1b291c2da8b4b15c2268a705c60904e205c42d689c09c1310e41ff83891c0f02c4702ca951bff023c6dcc025151f054406e43898e7e18b452c885713d60e2448a885c87131cfc349838893d71ff416a89eb10b920d624783b287ff140c39f862f1b7220d41ff8a8f10a534961f18380951f13ec2b38c1a906b33ac692883487ff173434985a907fd10e60e080b30872245e54780b30c5e1e2c39f860904e234643b444398382099c16380b30c5e1e2c31687990e7e189c2e68a250872211239fcdff0c5202cc3d1862d10be1cfc05886270566245a035c0b100d537fe6ff862901661e8c316885f0e7e02c470287bf00d715bc0354e058c5221b40bc80b30f461cfc42a88831c0720b4700cce1152937fe2b384fb1bfa18a44f98c1b10e537f62d4851f002227026fdc2b5036a0a7a6fccd7d06921cea6fbc3c9092137ce0ae814b00a937c60bc88829bd71fac3ef887f90fe1f92658c56f196123f625b868887ff13ec2b3851f158e17dc2fc88fd00de0ffa6f3c08f002535760a8805495c307b45704d1d800a1df268dc5a7076524563018ab6910308ec4404547836a245402a86210bae151a670c24902a2085a660c5f700de17e21c4ca250b52147c1b68389183931b616a860904e12456520891498cf16ec249868e8ee318241398271010e1dc262ac02501c929760198a5c958b00cc02a4a5d82a20392489c9130f7901ae01582b5036a0a7c6f08c6500d6036a521c02b13220384035800d03b528ae2bf8be6910718144414a03832a0d8468e497b8cd636cc501866892271814429886b105605e4441c34d0ac6145a3b4c9130f1914960a88a94853b285454a4121896e1a32059c1210166149414e869d05f208fc441452582420a74313873f0ed2269a090c60902421494315872781ee2142292c1210a4a17340598cbf0c5a25ea2a3c54f0e4e151a4c9c56f0b9a15224bdc60901ee212a477c5d309fe153a292c6290242182407b885482430484292862b1485149609089a71bc602cc315884115ad048609085250c5e291a292c1211aba1cfa090c0b3053a18a405c8627024227cc477830919d612c434885d30bae221429282d518da)) (q (ReplayFast.packedGroup 6 0x1fe4ea807e81a3060c0ed407f80fe01ac15a81b5089e00dc2b8824303c501fe03f80d10ff5087e30a840b04e609c40b9808c81a3034403f87ff100e1f0c3f987f70a560a1405c821f0fea112c3fe849b14222e3c1b387310e721b8c5178107022227a4586421f80fe1ffc068880717aa20141b9821f089d034603f80d10ff50bb63ae877f09020e9c2e141af8cda03b45cb40d180fe1ffc40387a90f861fcc3fb852b050a03440d7837308961ff424d8a11171e0d9c3988739161a1c9432889211b4a044417641af80fe1f0c3d480d10ffe1fcc3fb87f50aca238c4008369035e006c1f484cf070e11dc1a3851f10090da603f87ff100e113c24f84cb08ee087c40241af80fe1ffc3d487f50f86201c3f987f7089e034414281af0d9a1c8c176821f100a192c23b8acb142e19f4267857f1625087e32280b104ca07dc04788b2835f1ffc3fa8565100e1fcc3fb88e3100213ec06881af0d4e20143258477159636942678593092e0f8c1f283a90ace16fc2fb86010cfa083c2f041af8ffe1fd42b287f30fee238c6fe880081a31ffc403852b050a02e4068837308961ff424d840314222e3c1b381070e621ce439586e318c2029c5ab88e100f613441a940d18ffe14ac142844f0fea10942b280d1007a017c00d89f9175606bc0e840d18ffe1fd42b288070fe61fdc471880109f6113c322826501a2127c08486810b7618942198ac881a315943f987f7084a14ac09f86eb0dd21bb437887330e2e1b341b480d1100a192c5658da5092e131c1c0834915a61d142df85810cfa185c105820f080e35f40e640d18caa0b6203fc0d1109a219c03f87d10f6e2f3c41b86450a560a1405c8439089e215c1b9821f064a0c8411682e7165227d436f8a2f1465087e5e78813106e14ac05c821f153613fe02b8a9488731f443db8813106e0a1405c84250162112c41284ff064a0c8416e826503ee150421c8a9489ff15945e7821f153608b400d8061175607441c281af835e0da439b8700843f2f3c173810b16721a044a7865104e609c42e180871afa1dda03fc8670fa20b5443289eb04ca0b5443287b70c8a20942278565084a02c40fb843700fe10e416e8323045216c4101888702e203f407c846d043d10e613282cf15720a8c07680d3087101fe16a886504ca10dc02b8813106e02e418e83190d9e042c082810716721a044a7860d0ca2194c2dd84ff04de05cc5ab807f113513fe13284370c8a073413a819501020aa450a80f90592121c24783b309fe2bda367c6cf02821a0433f86ed0dce183432886530d9a1aac5f5826f16ad1b3e0a086ed0dce1b3436784a70ca62d0433e826f17d503462958285017203441b9844b11ee1f143e487d90f4a1f3c3e6849b080628445c783670e621ce439986e313e22c3409a813d122a2f3c4fa4b0d8996207c237875093e3194460689210b0a0b9c626861691ef034422583730a560a1405c89f1161a23dc40d88470f7e21cc42a8477156e286c51b89430cc619343278b11810e0efc073827091ef2b8447b884b101e1ecc429849b179e28a46de88ef1a5d23de5ea88f710b92c36322852b050a02e44f98ceb05aa099440c884310ba023c24d8a11171e0d9c04b87390e6607dc3718101122a384247bc49b14222e3c1b388f7145d2b861738c2c945f3184053807b04e5284624d8c5093eb0f5458849f181a227ae225862693d3194449049a7868234cc4084977868e147a4bacd6d12db121c1d949178936248469989bb099219443298367076e309248ac403026a0c646308921150e2d5c328873a91df11c423c857f0e79151e23687f8875b126c69d84c909960f9418e813506322484699868118960de45d440d1875a1f3406883ad10aa19146758265089e214c0588a2903ee04862368a7081a30eb406881210162113a090c08f02410346132892501a6034419688cf142a121c2478839173d0eb61d687d91036211c3df882d0aca238c4368dfd13e621cc55b8477146e198c326864f06920ea21d6c08f0a8e035c06c88ef089e02c413283ad17aa1f5c40c8843086e015c08080f908c612441e483c5002601c40b8822917f209c21d6c44f01620eb4489c7a505aa1ef21d6c26512261f1c3eb856508ee10dc50a80f9075a118c59183c9002605c40c888db0fa5244e13282d51056159421b8a1501f211b423184910792004c0b8819111b621aa479c5b103fd23be2a380d71165238e0bc834d0a2e236c58684ef09e22c6a46dc34d154e26b2459c1011107121c247887f90720eca420c1350995151e22780b1024309943228121054a0a8c06d81b7060e151a3b8c2b5036a19142b7854b0c420a9409380cf11011cfe6d2873d0cf5150604782290a81048606581208c4f09943228a95011e2854243848f082231141d94547804a01522a0c265020203e4076849114d21d9c1e28203110e119454a452786ba004a21bc32d124a015221ac1010026123c1af432d8c8a06dc18282a883ef035c090c15111cd02ce0908de30c5618bc3f680b30f3e02c44d3862703ee0ad442241f7824218ac6f1862f0fda02cc3cf80b1134e189c6bf8a95009606ea090c73f024207dc6e18a5883ef1cfc0908dc30659048631781f70c4e1cfc52c80b30f1604843d38547086a1fa42a08deb0fdd10d6317873f03ee02cc3c581210f4e10d42b584fb145e) (ReplayFast.packedGroup 6 0x26de1328925016217541968db900a90a6603f82990ffe023c13289b714021f424dbc8b310ca0a5c37548b385aa28a4236829c852f2a5450a8487091e0ecc0128e13052e2ae2418c64701622cbc64c80e08533023c14c46f182a2315214cc07f05321bae29280e506d3009454a40658c8e02c407080df00ca239a14cc29906d21fea373c3bf19dd0da614c82af0f9a0a641b487b287ff018c2664369811e0a641b480b1052e0ffc2958b1087ff099416782cd01da1dcc1ff8a9486d30a641b445d58c8e26dc2ea843286d30994492807f126a36e44674299811e0a64373809701620da43fe46e7853214ac05c86e7050a1bc43fe849b171e2c6c375847710091bc632384328dcf14ac03f85d5136e1fd461687fc8bab0c1c1828055158a2a3a14cc2990936100c2ea8299055e02e450881f710621b9c3d289e90fad1b9e30e8a1106c60a1405c826b0de21eb2135ca1107aa126c5c784251756100c47b82e705ca1b9c135847508de2d6465d88b31ada22625acc46f08ea156c1b183d50936074c0e881790a6619ec3288b150e761b8c5098c6116b120c614c82af09362e3c508852b050a02e441887a5183623da418ca1106c60f5424d8b8f084a2eac201852b00fe0a1405c88310f5a09942198925126a0b7456289210d0203742e0812f1792316c266483181720a1450883d509362e3c0fb8425175614ac1b8807f11ee156c16e82e7106209ac62680dd025e133419283e307260d1c470808704de31840e68d7b8dba066c4464c4d802a07440ca8d7a84d70b9c116831704d62ca2418c36313d220aa14cc2af0a5631343da883310221f3c2ad8ced04ca20c414b8299059e03b42088e011046238c42c87f90c4a123c27e83b2906309944928525055e33b43e7881110661ed403f80dd001200b44118de311c62164418800b0a51378e534857a9a33125c5b64c99805a0dba626c07f0a5626dc01680b10a4a037260dc2dd086526de058864706de26dc502843d0c46013c09581bb83760aa248ec055036207821c7c1830025033e04780b1019d07de24d8c1a819f0ad468c891d189a0c1c02a407f80fe07dc05880cb019e113c15a8a95048201c41c78d2883ef07dc64c4d899a3236226e0c88d0df606a262fc42b0c1a184433f8c5f0a71326664c844e979319444598bed020e11d45868bc90999366e015808f1a32036c6c4c14500a935b62de8c0c91df36944774c4d856a34644938c4c9abb023c68cc03102a2036a676c7cf1ba2217264cc037056a247404780db0e6f05146ae41f78162191c13281f701620ad448e87cb060e0154018873698db0da442d4c5b80c60c8a626cc99053d311633e8d230b7a2c12616c36314213096262832080ff275403f4c1b97aa11dc60b4a698b5a168a4c6c86f15ae2f52268c265059a10e4150443384ca134203fc43300fe1f0c40282650ff601b44928935011e285402a41f580c22a7203fc43300fe07d43e8886505aa219c3db8863017226344268857106e192c16a865f14520f044098285080611cc53484a509fe348c5f18b29113213cc6394be3863e0c841168a9a94d30b5451484730c96285c33d895705ce29a24c6c26510c6219c3258d23106e109432380b115ca0b7426841f5886601fc14280b903ea1f643eb8be30f9e26343e684770dcd2f8e3ea87d70c96348c3e487c50172191c058844b0f9a0dbc3e38bd508ee34ec60b8493092e127c22286c908021b544f2841b01160d2403a8be31131305e50b8bf98632132a0fac43303ea1efc5dec9130f7a2f543d94a2f990a09ae36f8a2e83eb10cc03f826b03ea215403f843304d607d4588c28501722c425d5c3410686204424d842a96232144429884b105e203c675864b1452126c10f8ae1181a11e4238842d14d316f43a886dd145d07d60fa881b108e27cc439885f156e11dc50d860f0c9a193c4dd8b110cc507d614280b91ba221bc42e81f5142223dc373846d011e0a72135c4330c8e02c4135885510a633ac514846d04ca07dc538426b889610cc135881b108e27cc439882d156e11dc50d860f0c9a193c51b80871bf209c2135c4331ba201fc22585db1032210c225882b11c621ac437836f0162191c13281f7011e064408080f904d603b41548a6908720802135c2dd08da2efc69d8b1f0926125c24f84450802103c07c841b083a29a416488870692021c100822913ce05c418f81cd04d6067c6258616963f34ec26584c90cfe1a0409a83e50b82312a58dc7ff100e126c1428b8f0a8e1baa57bcc0d0a5e185a375c9c5099613245f68c6100c21b7c375813e8ebb051407c4433886602c43ae4ac9890e20d24f5c059153527a624d8b8f050a23dc2a386e691ef0f541a084030936248434086510ca6170447b891587aa0c8c40f872504560d8c39e48f7826a04f4459cc4b0d9a2d5c3708c60886710cc3aece01089d1cde04780da8e4b0c8c40f84cd045a2c92378c925126a338402a46e797860b9c24d89c5171e132c630813d0dbe2ca2367cccb076517862d485730a4110ce132843300fe191c1528b1f054510ce13284328b7f16d42d1ca57040510ce069807f01ae10ca2a0c48701f510ce3238925086613421d3c5a30a420e9c33444d185520b3421cc21b037510ce07c810101da0b2424783b30b4e295c0ff43a78bc616421b4c49b171d07d642e81f510a5))) (q (q (ReplayFast.packedGroup 6 0x200437588050c9611dc5658a170cfa2fb42bf85bb162629ac267836113f22a72375c7f30fee1fec3fa856511c620045338dfd100501fe029807f0a561bac1b9844b189a1f943e6880f105e212c24d8c0f0ca2194c49588770e4a067462ac13d13cd3136225835692eb1e541b3435786e614ac02980b9122e1f3c3f3883310222c6c0e1892b033a06641ab8c5b10b10d5e27d85b50ff20d5c4ba46eb80a602e437587e50f9a203c0e18779125633ac0cc8c4d109e27744dfc07301191bae03f8c551bb615943e38dfd0dd50d2628187c50f921f1c3eb864b1596285c33e84970b7615fc1d483e50692159c4df838098b705e44ee89b7010e08b418e888d19463464689849f0ca21c9262cc179069a277446d8517010e11d4237860b068a2cdc5ec4c5580fe315405c8c590f8a1f1c3eb864b08ee2b2c4b68593076a1f4a62ccdd10dd6206442188e310d616b41dac56707693156029807f06d202e462a87c7101220743bc892b1bfa209c0bc89dd0ff226dc043846d045a2fb46514c5580a601fc1b4844f0c8602e4626888391061f143e9854712db0d3446d89ad083605d420386d98d6a1b640454883925606544418ccb198a16c44b6866c9107220c62c4c4d9bfa01fa1b4c7c10fba1f843ef8dd10aca238c3f78dfd0fd501fe02980b900fe0dcc2258369183614944284c31827a1af46258b15099230b61db841a9837149448b436986d2216a5e4c7c10fce09ac3f6407f80a602e422784250bc6176c5e4807f10a12f262ed80530bc6113c21280b9180e2f2410fc07f043e1f52603c07f102e20fc3ea882911c621a25e4c0b916b301fc41f87d510521de44958b4b033a06642368b4d9a762fb44a286c88bc71f043ee87e10fca1f7c6e885db0fde238c3f585a90ff2235c4d184fd03da16442f18c9e96230d3c4dd83c10a3525de3fc846d12ed15060768540961b152c603854492ef25dc4dd4a6d8342156c6bb85991b9629b257dc26315f60a0427581710a2d2bee13186248d5b0b8c45f8d770b32096c12e81130d590ffe02f83fe945f126c490894f0d021944147819d0b851b5e20d873b080e1b5c0454a01869a146c46d8517078211bc30584ef09e2372c39d867d04221bf40d5462792ae28441b389f50e621ce409e86e30c4d27c614782910146328a48bc425134e284449083d506ce194432989170e6211d43a840d380a60afc131805301a60afa4f3cc0f0d0219441ec8afa936f158419181cd03a604d409e819d0a31034e0698a3a898f0d341c08383098e130c19181c911b5263608080f90026118c6fb47538e361d4c2e14945977e223460c8407052201cc20e48f7893e125c1a6851711b6182c2778475098a19f43a8832317d608b436441298cfe182c09485169167183c328865308ea1a041478831833a1cf2333c6170cea14da2eac49b0f4e1ecc1718c0f0c1e0a3c50885330d01149624d89211a66253c30688bf085a23dc3f2436981720da422587e70f6a10de2ad82e300fd0da63ef87ad05c6176c03f40a78aba01fc3f28b190fd501fe0d088bf0b32372c29c825d129e0d0424f80a918321b72035c27104ee095c12c808c80a7014c42a805306d2029c15a805310ce211c40d807f0c8a06d4035885f0a4a00dc416836d186221b42af834d135e26ec043846d08ea11dc2378bd910e616c428b856f0cce05c469e407f80a6219c05382b5108e01fc14280b910e210dc42f84030a4a005401b882d0ab20d8c2158a33070a127404b84c307d210740408c6101be1b846c482050d99149603f80a7011e0ad429280e4814f014c053836993aa1f62053c05310ce1efc03f80a70baa0da4700885f108e206c416856511c621b447d89bb068e22ca2eac64510ce02c42ea836b140a0514016808f01b917563df8847103620b42b288e306d221b4058864511f6023c45980dd068e04bc418841a814f014c433807f0baa02e414287bf10e2217c0538e0291f711b423b8d5a814f100c423855b10360d8c4718a19085628cc24e88fb0692029c12c808704e610744f9846d1699029e4f380a71af614e247dc9bb09860e022eac0b1011e1752477c35b116706446f34831928a132a378c14513211bae4158dd1104111a62b5818b11f5014e02982b500fe023c3754437856a023c418404d8ab20d8c026429780562442026c04d18bd014e4ea80530ffe1f4414b8865011e22ca14bc07f152a023c14b86f085330444216405380a60a643fd44119976074214cc26500a60a64401807f08221ff424d8b8f012e10da208c08f136d0cb62348410843f26344284053811e014c10f87ab05321e9458887b509360cb43de89130c9636f451488ef1a5d0cb610f8b110f6a099424d87ab0f5e0a643dd807f050a02e43d98a110806255c04b8925065a27c43d68367158a1cc439c80dd0dc604bc31349f18936151c4f4c40314c226ea313c9f11619087e02989e9053201fc313821f0fae07dc3e6421f81720a1451784251756126c5008097171e10b4675821e965f13fc3664a2f884a2eac24d883f0faa26344378ad70c9636f46978ae1043e15fc517842c8c4f0a642128b2f084a189a597c07f10a231b404b8e04825704ac16749e9853201fc4f48b11163733b44254b1180fe26da547ccd50a2d2806132832d1bfe01543aec0eb0eb927a64db862710b510de21b83691c25) (ReplayFast.packedGroup 6 0x1ff42498a67100604a437545d58fee285c4a78805051e0a440ce87f908da2fb40fa452584120834610828e898f018c449443d869a2bea21bc349147510862768553092e23b41a6834f084219f42de88f2884319443398da8869318741a443ad89da155c0d08599012e10f41b0853886af00441cb434984a6188c5138290843f00840e840a787ba029a094c36b1516025c47b40d398320a42053c0a705c6014c09480d30f561ecc3da87a50936175448b8c0f0ca2194c49589e90d02084410f426b84aa0b8c6118097014a037c4f8812f045a0c8a069c129014e014c15f807f0172034c1358b1b011e126c5c78d571229034e17189a710961f3424d88771a662484292892b0d02194432980d284d7029c1718129134e014c05c834904d6376c26383570f9e1f4c4b6849b12421494459435785c6299c4958c59033a216424d887718aa24521a4c2e300a602e41b98357183610dc42d426b85c6269c13587cf0f8e126c2a3883084d70b8c0e18a67125606746fe89a70bb6216c41f8829093624841d686810ca2194c10fc4750e7904a60948bbd0252029c02982bf00fe087c39280b9084a10dc171807f00a609ac477864306d623dc04b86f1140909ae6ed84c704d61f143eb8a2f0fa509ae6e88c5910d5087e05c8425086e0afc1718349043e09ac63b87d486931f3458b8852843f109417180b9043e190c13584fb0f8e15941a4426b9846025c04780df03220514534421f85c6176c10f4129814e014c15f82e300fe02e409487b30f4a308c04b826b16261eb4047888284d724ac0ca87b3084a1fe4135898f08da123c24387bb17da2cd40d284fd0bc205c445080871b921b740544129814e04a42128053057e0b8c03f80b9086e1084477864306d623dc04b8a8b11ea124c30f894f0d022a8414748f78c860a3414881950c1e253c33e84930b762a32095ca8b11ea2564311812a91df1f546dd8c230102025c441c02d01c11086053812908421c92404c08f01fd1c9617180b9101e1f344278c23125627740cc89be8843029c0948ddb05c602e42128c070c861084263c2e3101220743e38827038624ac0bc89dd136e021c116831d1946127c5a644219bb60b8c05c88828253109405c8437025237f44284129817204a41b4c02d11dd04a62128437025237f44144129884a0b8c2b28dfd16b1029e02987e5014e10940fb87ef07ba04a405c80530fca1e9c5e4835706d1029e02987e5014e1fbc6e883dd0f81029e05383dd0253014c16e87a700fe0afc3e08421005a023c67180e514ba01540f482d101e61fe2053c0530fce1f943d3807f0e4a024405384c70fda190c1b58c770fd604a424985e38876187c2b68b0c825315843ee867f0d0219443298263050204a40b8834f17d61cf2263c3730122014c3f087dd0bc6064c26387ea91e7259c476834f0b35131e24b86550fc21f74131828102e2259c4768593069e19b44d1857d0b35064e048845c814f024402987e70fca1f843ee87df0aca029c3f68193092637f43f588f7098e05c41b08b1f0501064e04882630502064c3f5834d0251029e02987df0fce02e4295836f11e6124c58f828102e2064c0534b1f8c3a3502479c7e10fba151c58f472580a601fc15f8369005a023c6718a5d01ca015409781e9064608a447945e38cfe1a0430686510ca61704392813518610da63d387e506d2178a48ac49b05c6303c30686510ca6269c21589150d012bee3fc846d0836108c200808115f520c633f8d77129e1a0426486510ca60a3c1f28830976704d45d94b4d85c6303c32886530e4925de5df880e81a706744f3813d122901fe03f87ff00a61fa43db82e301a625dc4328b1714d61f4258bc2d5038525de03f87ff00a61fa43db884d05c6204c41b80d314d61f4412a8a670ef2218c58b844b10ae02944bb8aeb10c205e44f8822d12ba074a58bc44f154f02e43ff80530fd221344098837084a20942b286ad10c637f44308179069a23a44ee8517010e182c6078aa7078211645ec427d89e213bc58b407f81a601fc3d487b304fa1ef46e88a6b0f4909f6029807f0f5231343d687b30f4e0b8c3d587af01a62d34048828304fa05c4129828f052209ac3dc855f069a316e4768a00969b014c03f87a9189a1e9c1718b4c989b1e9c17187b306e6112c3da85d5122d2d3602987a70f4a1de449587b30f5a09ac589c7b90abe1fe4236848f090e236c59a817115b509ae3d687b30f521ebc3fc846d1bfa1eec0d281a7169901fe069826b00fe2c4c53587c29627014c3ed82e905d61fec3fb80b91626112c3fe849b03ea2cc623684770ff220120fac4cb03ea1322589c7fb0fe61fdc3fa856511c620041d38627900a192c0368acb0b26023c0c882010406040407f81e90da50e9e3f987f70ff61fd42b288e310021fe42478487165a13f40f68191074d09ae069805300fe0b8c1358a6b0f8109ae02982e30fca1f843ee82e505ce02e4210837308961f9c24d840304d6189a210c2e30fca37443f787e10fba0b9417387df0aca238c3f587f908da268c69d857d16521b2421080871afa2b4c6e48dfd04e21fb418b819b039901fe069807f14d702445984a2f88ee25b203fc053017201fc3ed87c30ff6299c535837308961ff450883670e661ddc5174a6b925606740ca8a6710061de43fd87f30fee113c3fa856511c6)) (q (ReplayFast.packedGroup 6 0xb8416f8882800b001423587ff00a61fa403f8865106e02e40c386d992621f420c3c2e305aa1de40c38c888d5b05c4659446b88d601fc01b808f03062b6c009835907661506076848701fd11ae03f808f0056060c1d6890884fb13f46f24187863e0c84104805f020e2a6a002c07f00a600140c387e50ff6214c45982d507c1061e002807f00a61b64235818704fa150415d86ac84fb0b8c61180970056023c0c18dff04fa2632454c08105051b66402864b1596164c36ac18319851ab6454854181721f5c3e284770db2022a235c02b011e060c35681831319061e3ed87ef08d637440c387c088d70aec6e887c083eb03b42438808800b01fc498807f11ee00140fa87fb05c61f343bc8097011e00ac0c18dff01ba09f60978145064601541148d9683eb01fc36a81e10daa23dc002827d05d20bac03f85410a8e060c015808f00260d1c56d87f7017207d420d8493080224cc1ac8b2d01da121c2354933830600ac04789098026358c1af48c98aa6272a2eac55f11b509f63f987f700fe070405c892b0ef209f424d8a111242029434089330baa14cc32882110fea154440181f50ad62c5440087031402059c0d5427d8ef2025c495807f01721ff413e82550fe61fdc32a85411002242404384071062251445082730a16185c32882d90e3e2c5213ec19504aa059c0d2827d100623243fa46d58daa24c403f408b9292022a2dac5b5129308cc19f89ba8dab23dc05c86d50f8a08cc2a387c501161b6612e86d881170b8c21a88410115245e1918917099d08ce171849b0466313a045c28f01160a4236cc61504b61b6420e4841893e2102263c323099e083426349178412131a464c57112c1220e51e80a88347242405481a314791b5647b82e3000a01fc05c8c231912025c36a89a70466023c2da802b030611b406e8adb01fe04bc0768323076608a44e4423385c626fc24d88c9046621dc5088681027a0d8c10889e68dab109447b80b90a8e16d617189bf1912308c5df883117da02a448486e103461b3421ac13d0646032e03184ce800b01fc00280cb07c324c43e640cb800a01fc06581e191a6061c3e140cb91ee001403f80cb089e0dcc11989310f9d032e03f8931089600143e387c511ee0b8c4df807f03820e343e9834d12da05c4015808f086a032c0f0438d8b6a06143368487091e0e34591423385c6126c48b8a110d02253c299828e81af0aec1f0408b937e022c20e860d110619f437082110d99022e03980a90dba1b54045400591ee01fc00287fb1846322404b8195011e0eb406b81e1830600ac00982330869001647b807f017207843fb8005089e1ff401b849b1422255c49980a505d207d42368183011e20240098adb01da0d6459640058fe61fdc12a807f038202e4212844b0fea09f40b8854110020d340bb8945000a2424380877905260ba40d589b90b26330a4a2c08717e1242635d86b5111a1b84054804100762fb46898651162909f63f987f704ea021c2a088010abe0d3446d827d0a2d15062da81850cda121c2478b2d071b13f448441e180fe251422788f71912065406bc08f006e060c0098adb071a0d640f083b301ae1502119c0d71b120d7c11989c8928b112c21288f700fe02e46118c89012e06544a2808f129126fe1ec83d70d0125260158183086a035c4a48d88934700ac0c181de928b322461182e30b6a268c0b3866d08da20c45f680a9128a1b724d1cc8918460b8c12a81c104ea021c336846d17862fb405486dd0dc237240d186cd027a0c8c26384ce9267126c49586810baa14cc49945d5893624ac34085d50a66200a4b6c55f18b5245649887c091ef014c03f8183011e2b6c4d18101142a051405380548d5b032c06b8d89014f08cc6cb407f814e1ffc3db80530fd201fc43286eb0d5901fe053807f0d5b0f743e8426b85c629b4356407f814e1ffc3db80530fd20b8c533886300fe02046fe89dd10c101fe05380530fd21edc3ff82e314ce218c13382bf102620dc03f8c2304d6025c42b812b154d23d62ae8363197123ce511877891df20643258ace9193126c1718c0f0c1e18343288653051e21dc2158681099a0844299877f8b861cf43bf83e70d7922ce32582e31452309460748838806101c0544831810e2bf2392c02d00251bc62b1896c8dd70b8c58b45e38cd636cc65386688bab24ac5088a030d010eb65a58487091e06441d3cadb076506be0d0855b0a76230c1b08c48814f029c3fd80530f521f6c3f987f700fe02e41d682dd05d60ba41d388010ac206bc0fa8493092e126c33c86770ffa17544b687f50c4e200c321836b0bc5189e0d08ad88bab09540bc89dd010e17b420d8617069e2f620d7c5610fe61fdc236847508ee11bc40285d50f86098c0d782ce8bab05e44ee808708322f6428b43a7814e1fec1d3862708790e9e1d3843d83261f0a1d3c7f9090e123c59684fd0f520e9c0c885e0875b1fec02987db0fe602e42ea88010ac210f4249849b0ffa0eb440181290c861fd462c896d069a1f0c23b8afb100910f63fd87f30fee19fc4a78651051e0a440ce8199087a028c05286bb162a07d221ec7fb142e20144a78291012e35dc40185610ffa190c09586eb0fea10f43e145d58ff6014c3ed80b90baa124c24d87fd06921bc431387248de3014c3ed849309361ff41a486f10e4b23243e146f18936) (q (ReplayFast.packedGroup 6 0x1fdc565859318d22a1c4f284230ffa10041a38511077e20041d48529154a15fc2b385731a5e11541b78ac081cf022407348b18a222f42073ca871b5e039a44ec0050ffe1e346e68804898b1af4582874f1b6909f600084c502e209f43d482430d8b16c4101427d800a00043c687fb0ffe0224262817104fa1fcc3fb81791606200449789c110061b142ad841d084636bc5be8611068e35f444e86b90b4f083c29b44c580021fec002878d0112261c2d3827484fb00043fd84c504fa2cc43ff46c58ffe2cc43fd427d800a1e343ff8089150e108c6d7827c8047108c26780c900ba2d7c1be83eb00461b143a7427d8ff209f42da489d8fe61fdc0bc8b031afa200435c851f0b82200a37bc71905b109f61a381710fe61fdc2be827d100205dc44e45b5891e121c59644c580021fec002878d098a1ffa2d3c6550fe6142e16c8ad30e31131604487f3130609d4450860f04ae09644a78921093e131426d80c288d732ec0634269952a092410142338d661d6423f41c3890e1ac2001c34100062844055417d823e35aa03fc34f08450006002807f00021e5c426880f105e33ac429813b064a08a457088af1b7a2a042da400180fe001400081c30f3620dc4098865011209cc3258a750c2a095c12c847308f609dc4d08dbd0a222b4c354873b0de615fc0be867d178e2ca20e1c1c31a9a022440c823308ea275a0e1cdd10f41000603f8267000a1da416a808910ca2064421813b136603240e1826900020b8c14789171b6d000609d808901920b5440c8843038609a454389b30fde11ac17382e50b4e11d4459850b09fe0b941738b2918961b7c37b817d000205ac45880aa916702240bc8017003a05cc59d45a78112118421184cf167a0df402e8173112911ae16a87ef02e20224543813b0192210c40c82671b6e072423584750a1621ac132892514d111ae09d84611082183426341c381122a1c09d80c9136622844c1827508ea183c47b85a70386005c5698b2908d516fe30a825704b21f8c44686c10045059612c8164898f131c33e407f80fe21342a385be8ec7032462383228b7f00143cd8089102636bc4c18461138a183420285bf0fd23224611809d181e059c5a445bf82e2204c41b80050f3609944928a9500ae16fc43081770d661d8c594867f1686129a03fc54700fd16d6171813b04e231f412b82591652223402d83ff0dba2cfc0634233827627bc45780f7130e269419282e30392169c47b407f800a01fc1198797027622bc19284cf05ba0b8c11483e30fca099416780ed121108ce0028877178601fc4eb8831010202244a48787046616d43c5423391660404119812f176d25265708c7f179e1ae46be8c7c922f25740b3820913bd01fe2a3807e91ef185412b82591342223435486dd0e520d4c1be8377099a2844595450b82762d6c04489a513de169c13a8177122e0b9c59e89a111ee142c65d86770c2d245e044827502ee04ec5ad89a513de257447b860d1a222cf247bc7e31342008c28586c10c2e19443a845a78c2a095c12c87e3111a1b0436e802300762cfc65d423384ca2ae416780ed0766068e0c18d6280ff01fc00288771082169c1718c89184610d447b813b0f2e20c411981a291ef21045e1891683472f0c0d145a7800a21042d3878b0fca26944c18461075a2cf40bb87ea8b4f01fc132892511ee1ecc49a88cf0482169c3fc490984ca249449a88cf15720b345cf85b911f7119410145a7891e121c5cf87730b4e07fa47bc841106223dc09d89ef134a02244c18461099e27142118b3d16be02ac1be81770dba1cac1a948f7800a1e1c3fc88b3891e121c1d985a7149d11ae33e857f0e7501fe002846b0a8e21045e1887700fe0b8c6448c23086a067435c83ad1166371c4ee48b390ee1e746ee884f1b5e35f4450407f875a01fc3c589fd0fc911ae142854708d5220e32984970cfd21de1a1833f101e26843c7446b8b362f0c4bb846a8b37194c24b8bf90cfd11ae0028841075a01fc0bc856108d621dc28b851b0c220eec20d859a90ef0d3c1db859b8f2e04ec267446b800a19540e187f9091e121c2cd857d07650f7e16e831717b9070e2b08179150a14545ec8cfb010e1e5a03fc79d109e260c4d2846102e62cf2029c77900e6070a002c00500a61fc4433807f10aa0f7c403887308ee211c40d89f304aa05946598ab7146e30bc331864d0c9e0efc0e1875119020b7c18d80cb0d9101fe002807f07bf0f743ec412b8036328a03fc07f000a04aa15fc03706b2004a0e1c31f064224ac02f820907bd04ae0c18adb03ea358c6af407f84ce014c15f80050f7e201c43387f1108e206c42a846b10e201fc0e1812b10be220c2b288e3075a21b20e1c255038631fc1398c2f116504ae4338255108e206c04783ad10da15840bc88e313ba20b4043836b14ba04ac04b80af0ef20a4c02a82dd05c20c5c65181e903a632ec1668493163d01fe002880710ce014c3f8885504aa211c40d807f10be113c43b83731106070c63f8273116732cc16f8a629107201c3f8846b108e206c05c83ad10da15840bc89dd010e220c18b81cd051606644ba8a32910705e443b825513e208b44db446b900e1fc453383ad10da05e46b8872c80ff0014403886710aa014c3f88255108e206c05c8425089620b42b288e310da23ec6fe88311a7621c40d08a670526) (ReplayFast.packedGroup 6 0x1c7e2bc88d08dff0d041a285348daf100c65a45e58c8a271a27bc007001e0e6a270c05f098f08344494415826e1b22001c3150ce2000c00083130fa10e362d083b284370c6406140038ce20c54000800500061b5c2f287890f8a1f2410d84f702760c841c68085098e138423a841502d205ac045861689ef179433883150002086c3d286d70fae000c0b882dd05c61f0413282cf157203b454a8de91645086e18a8671000a00042f2878902761b5c3eb800302e2086c19182290d89086e338831500021b5c2f280050f1204ec0e082c70f92000c17282e70436025c6b486ff018d0e3609d8321137e2d4c1c644c7898e13dc267438d82760c8c064895d0e3e11d4045867f093e0e3238fc9e1098d1bfe36481c916ed1b5e33883150002001432584770bca1e2409d86d70e3e0c54338800500021794001817105ba0b8c3e086ff058d1c7e18a8671000a00042f28789027611dc325800302e22aa45fe87cf0dae164c16e82e30f82099455e85a28dff099455c8d631b2a2c8a36bc4c708ee192c09d867f155219f461b8435177e133c2bf822b07762c122f2c0030b3705c469f44218b2609a21efc6d708450dfe4548422800719c418a800286fb179431088b883ef025422e41ad83d21d9a03dc19114d100be2d6860080070014000802f0d4e0f7c001842105c6166c38f84770c9604ec17282e705c607045ea8acb166e305c0fb8bbf1b5e19e40d6847700f506b609d84cf07760f8c68c8daf177e164c17282e705c60ea42be85810b060df402e8d3b0192031c05586dd0dc21cac64786ff0e6a0d4c1b2841b0c2a05bc0d6852b0a6a154461f437d9b5e2efc09d82e505ce0b8c59486c70d921b7c37e874701560fac06389b306fa0dfc1bc8c8f083614d430a81ad02dd1c7e1718def0fdd166e6f7878a884307042cd813b0842192c23b84c78cfe0f5c26344218276070440c88430e3e0c8423a846f11ee248433f8323093e0e3402d80c9018e021420a842105b5166e3c787a10c9611dc565859304c6285c33e8435012a16ec2f2879d1962165c44e4003800a000401786a707be166c48b813b05ca0b9c17180030f7a1eac3d787a70c9611dc5658261012a17943dc81f71b5e01ee68c84cf124a165c2ca805d0e762034063400380f6000a492c4770c96346436d88990e9f165432e46db8b2e197203dc4770c9604ec17182dd17aa2b2c18b8b3717fa36bc26783bb00f6005c6b48b030396074c04b8081032a156c2b082630db611743f546db85521914323885a80f70b9417382e316521af436f874f015636041f5400382760b9417382e31032210c36d87ef08ea11bc492892f18fe0c9459488990d7a1b7c3a78003099a126c4a4856109de145c20c84131366185c03d80aa929321ac2d6818f04d1000e23a800313520faa497c2db165e1c6a492c08b18fe312a48bc2e505ce0b8c3c9878f0f421e1c3c5864b08ee2f54565826106320c5c26783bb012a17943ce85610baa16540e9805d0989166e0028001005e1a9c1ef859b0276245c3de87af0c9611dc2634917986e08ac1168229115e04ec4df88f70cfa19fc2dd849f0d9a1c6c16d84771596164c6a985fc91ef192c40c871f08ea022a2cdc7930f1e1e843c3864b08ee2b2c131867d086a21042bf80950bca1e742b085d50b2e2fac26243df8f121f5c09d864b08ee2f54565859317fa133c58d83e307be090c30085790aea1f1c2ea87d2898f210426343df8f1204ec3eb84cf07c6166c60b85930c961f143d282c711ee0b7417187c104ca191c55e83df0aa2295c30048f7899e0eec21a867d1b6e3114515475b8eb62782017c313005d1c1e04a8a3a871b26fc1c644c398322bc2001c41516b61af43a786c908de11d426183eb11ee19ec2b280c7039e000c44c8c8f0b0a05b430b46db8276132c24d84cf1b5e0b9c171870700ba018c06383250db602aa383c13b0996126c2678b5b1b5e2efc17282e705c62ca436680470d921b7c38d870701560b6c4d980c7064a323c44988f7038e0e841db81e708361854308816e91ef1af43a78893003a0faa38fc13b099e210421a8323137e0c8427b867d041a2dd227bcbbf0c1a30b404544218e321c6c36f86b30d6e02ac12d84f6871b022c5b788928117194432982db0e3e1d12017c0010fa2022c47b87a5027600141c687c70af2108416e82e30f82099416682cf12b2245c49287cf08a2126c50884cd06c20f8c0178398924b11b4497859f0cd9245e1328925047615e426584cf09360f8c3e7892f0b3e27da210c7c70a8e1f4419182290f4a1f243e286550996133c249849b07c61f3c48b87d308421f545b1892f915a332c59148ad890e22b248bc5790b521fe42fd848f090e16ec591867d12e21834506438d8a8e17541c687d29213292420d421b85ba0b8c3e08265053e0b34151821b155d23de00087d1011600140e082c70a8e04ec265849b0f9e070447b82dd05c61f043238265059e0a8c66584d101da025c59180c716c600743e348f7827621043e48655064230dc21a822b16e92276622879e811700140008789113a0254002879b0a8e1e1c3c481810115227644e8005000202543c4489d800a00043c480050382360a13ecd930765022e3c3878905060a04156825301161e2a000c00500021fec13e8805113a05c43ff878d0ff611dc32580890fe6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c6ac8361068e14e4476819502e2090c0ef43df92621f1a1dcc3130f490b6e1a689b90942196c5df83de8253042c3de86291032210c4ac89310fad042e260864b0c5226fc50b867d02160c7a045c80d04be00f40c38aa1128e1fbc3d387e10c520c542708a47122900f65508187128e2274513892502aa022c415803d0d02124c2f88485091620f45d2403d8c522494045882b155e289c26089e7007a19fc4a78651051e0b6c0ce8752807b11340aa881910de130424981290be221742368485091626ec5d2834f0afa00f2045c629155e249440c84c10ac2279c4df834d0772022c33e43b9869a18a45578925103213042b089e7137e0ee433f808b8c16183404585130782106a1dcc4c1155e249440c84930ce610dc1dc885c886f1f5c0488436877318a42b0834d0cfa256c33f8a27007a26ec58883c10772144c1c381c51b9510de3148449086d24966e28313134d1bb63e3882902aa174e04888390ba60402252c6290c9619f436d8a17069a256c25084a5177e196c4bb44a58c5219f401e8924894311cc5e5403d937e128425286b717ce1cf4376803d0645289e314826b06822c3a4f3c9bf0c522f3c190810f17c522763f78aa706261f020c3c78b113a2a844a387930c5213043d0818713ce1e1a4b9c46d1ad5249657080410e7922763c58aa1062a070416289470c521e843758b330f11097e4b9825e8ee30d342af88e904de33da12fc80d1542130412f883b10d6289c539410b841a042a12fc25f0c52203455084c114e62abc55987bd02aa0ad40478771113a21bc415802b124a036a559c6290c960b54387c67d063e0c84106805f167208bc3878140955f2a9c0aa808f01f2040407680eb091627f452b8ab317492a9e2b082d511ee28a2539c25f1542269c4ea825f901a2a8426087930f42097c513c2d5139b192c31489c909c1097e3c487a10c962a8404a825f060a0c1c52b8885020211b407c8a73110d097e511848b04bd233e4938935139a233a406c9731019246e34f891a92e7251c550480d95420c54513846d101a214c32589730f9a33ac330497385c6203457287e4901b2a84513846d05c620343f7864b154e25cc3e04aa784c60b8c16e848509162ad4590480d955e2a84513846d101a21ac32589d512e61f4a406caaf1542289c16e826515fa20345728afb154e1f5a57dc46d15f52bf65578aa1144e11b416e8ae515f620ac3eb8961069a1ef44dd87cb10b92bee51482d5134d2b964ea8aaf9542289c17182dd0f16122c5114aa18c5219c418a800500061e5a513ca2715822a82553c9610f7923de0bc88f7151d2a86171878b05ba288c1acc359145d289e5138ac10f39289e18a8aa1144e2b046984a2785c6289c560878a944f2a8416e8629155e1e5c40788210f9a2a9c1328ae50f660ad43e585e5109621442768a2695cb05e40354aaf95822aba570cb370ea22d1c39f4a8f82f22a3a567c7cb016210ca560c15514e12abe3c787930f42192c32f8d270b2e165427f8c6a954f09942a985610abe20a466c87ac95430b8c55082dd04bf288c04a8a2f0b66097c0804aa18f16055454dc0910201289e1b18a270099069e1478291034e06944ef4a9388f60ea2546c49b188129b640f8d1f099901e60418079018528ae4b18a2907821164515409f818e0c8c04f822b045a298e363874707d9293e16a8a4e949302845244a5d81660002527cd8b18f235f2524cc9713a124be16e82a3012e24ba51ec409085928ee22c8409085528be1f885b3079d0a063108280901b113415a80370f9617944064a278cf214d2511c265157228466ca83b28ee319143b881b5163a00c45034a0d8b2e144a154c645036a0aa22c7c2c9001a07e2280c58f0a01043e0838b390c1e0a42086c10f021a253c148410b86420c7c02f810a80a709bc02941af8c7206ba474c55f11d1281e1328c0a8aaf18e42ab48f38d42235a262cbc30989238e05988f28eb7192c3ad41298c6a04a22b1c56311c51dfe1ec877e8117192c04548f58c6e23d23b8c44d0ee128161a28bd88c4f190467e45578aae189a501c633142115c62b88a9293f702cc4fd46d78c6e1b5a4e7c637139d1de60598778925702cc49548fd8c7e23f2500c6411afd2116320884493fb16c46b749f784b209ca4accc23064222944ac8cb289c3192c33e80030982138418f820d15c913863258a170cfa0c7c19084a509c127c65a18b41177527a604b8a3293cf1e244f0c1811a7d1d6e32886530c1a1d6a4b0c84310320b941738917011225845b28319165227bc56988b304e9245e17187ef04ca0b743d081551572023c48b49cb84c62ae404a8917922e25b24e4c9490cfd271e080848b16451b6e23d86da9383164c2fb4415826210524dbc489140d097e0a480110b4505b641983d907ae35920b4cbc7179e1b2412f816902da073a4d9c0ed090a03ec0ac890a934f05540478101090a122c59181ed0ece03e44d2c0eb14ad042e0858a9a934304c45d74977867e0d142894975910a03f24b8c01d03a125b66ca8ba492c32f1c5bc80f692b3041c0294949979e0c840858be2925f0c640634925812e02c4648885c922f122c08048f7883209da468c579047622a40d881dc915315e411d8d0700a91dc6224836d0ee1227622680370e3e03840588370901b0dc438f403d807a0502395c64b0cf9) (ReplayFast.packedGroup 6 0x1744442458387aa14c6628883289ff1a64346868b096a33c2270c13b08ee133c5c58d270cc228dc031864d1915129611d8a5288c318b4628441385ba0f8613182cd03da0b3c0758d9507660f6e2d98128873f16ec56a431d80ce080a0f3c811113101460f38050838f36c4192416f9a4e250c0b7889a82d3349c3308663146e2efc32683bf0d6d027e34c8922807718a423084f70076000c260809f063e0c8402f8131038e05a43eb881909fe0224115875b07b5071e01d8629013e0c84098812f063e017c23084f7000613040b48819038e1ef45e784a51342105404080850d66130c22e87ef09c221ac183856102ea13c45778128838f11843148169000606046b18413076216841f04169807618a404f8321026204bc18f805f08c213dc3258a2912c619f4236847308f608342bf839f1775027e17382e5062613fc01d8a2908da027c0e3812f073e04dc17382e509fe00ec514847b08e618a44b1864b08c213dc00184c116a62eec4d086cd19f216042bf87650cf62d5420188e10c2e2b4c0b487a4838f0b9c172831309fe00ec514846d0c52118427b8003038e020418e44ff8c52118427b803b0fae206407b825715a631ec4d0832500b627ba04fc03b0c52258c514847b08e611b4325831305ca0b9c23084f70006130427f812f026e0e7c5a98bbb13421b342c0857f0eca19ec5aa84030c2e2b4c04f44ff8076258c2c9832504522a8a27bcb370c96210a0b4c2e51342284c0b4899b06a505a617289a114260b9c17180bf013605a42b2835289c3272c3f744c7940a145a253c64b166d071e01d8a2908f618a44b183250192016c5a982e505ce000c260875b11262ca44d481c9038e284c6008bbb19f216042c18b3b06a61a0c0b744a5937e2d4c314875b0eaa19fa1edc6290cfa0f6c33f403b807611863148947000510de15688d087b72d0c263421d8942281428b8c950a2500ee314803b000608742d085b307b6104e131809513662e921f6c0ed01fd0f6e2d985a11b9e164c554846d07b600ea1f0cba5031a265210ec03b043a00ec3148003012a138409443838abe0d346cc865b084508760758129831a168a01dc6290006251c01d81290c52000c26083150172244c10e808905aa21dc421886b0eb61b544fe848501da0e0c16e82e31b2a0994523438388ae02e443b80890cfe14c42308b5716e211fc2778c730eb1087631487d70c961b542c985a10b661974591846d043a35ac2498a17181e0b743e0835984ca365210ec0ed0439027e314867d05ba0b8c3e0826515723654591848b145e00446b1403b8c52000c4a381290c52000c260803b1086206443587d70ac202240bc8961149a1d6c4ec8a850cfa19fc209857f16e100ee094862900060b543e9803b0f8e027c0b8800d063a12142458b2303da20e43b387d5045209244c58a950f810c7608080ff0292221407681ad94ae06b204fc6290006027c16e82e30f82099455c8d951646122c1ac409f8c9618a40018a170926027c2c985a10b661974591846d05b703b46b5821d8c463654169821d12e9027e314864b0cfa16ec00182db0faa027c0408203046e295c4428a7a85b70fdc2b685fb0bee08dc52b888501d603f407c84d909ed027e314864b0cfa285c69185bd094900ee314864b02520b543e986db0382377c3e28b37000613041a6801d09420e1c01d82e305ce0b943e084ff14c500ee314864b166e285c33e895b0ea21d243b083ed007604dc04f84a6825304a40fb82db0c5207dc2d68003063a192c16a819107c21f1c1c185670faa348c21b8a170cfa16f4252808100f603ac270c14901f11296314864b166e000c2608b6516861b344f8876508f627145aa443785c609a43e04383803a15942d68629155a352c1a3838707060f8c1b084370cfa16ec2fd822903a2065429985490fa910de18a80b903820b1c17187c104ca24ba18ec12903ee18a400184c1108620643eb808916ca1d6c0c883e11056159400e89a912c204c418e867d0cfe2ea43aa43e18ae60d6c55643b98dea05fa094c6290252000a16dc1871225097e01e825f02522a8212fc2db007a16b412f87bd1086022c55084c10772279c4a487ef129e27543eb88bd04d10ee648b8aa085b7022c5508a2908da2b02135c2b5052d097e01e81878b5a0614661408b807a2a84045810b025316a4444410b862a07dc698408b9542251c3c98aa109821e844e6803d15420b74171878b1446122c1ae8a2e807b2a8401e879702aa03bc01e808b0f661e5c18a810b19d60f82085c03d10a6192c045880d15421304314870e81172a8401e879702aa022c077c48d14e1022e01e862915421e5c417880d09820c54429864b139233ac1ee87cc807b2034550803d01161ee4077894710d503be3ce810b05aa24c43e9408b9542251c01e862904be1fac40a826b10d22a843ce815510d61bac2e987d2807b2a844a3808b101a097c01e8187154203bc3de824305b620ac094886f0ade24c43eb8c89032a268a16dc3df006e1f5c3bc8097011e24a2094c9b915022c62077c12905aa0b6c2a9855f0dda0ee43d287bb107202540aa80ef02010ee616a843685b704a416a864b0c5213044df867d05b6129437683b9086f0f7c56087d5090a122c43f43df806e15e415d890285b7192c31486db05aa13b42de82db07720f7c2268579006e)) (q (ReplayFast.packedGroup 6 0x5a4189802908421a6404f813707ee374c5164137813e0c843e38699017204bc6e1845306da1f3c51287d3069a26ec23688e109c602ec2498b8e805304dc1fb802885e31a6438a4029813e0c8418f812f04522a54014807081571a64055419b89261b5a09bc19b017204dc21284530d32027c53a832108da04bc27184e9095e0fc460a83b2826f02cc04f82f110b620cc408882301ee0c7c2ac861304ae0c84098813719b631ea178c4b10d32027c1908a75025e11b43b6862683371a6404f87c90f8a1f1c3ea862b0ab20c8418f828d19b60e9c00e84330f9e12c40cd428d9a4e182c27684f30cc22a4c32f419b813e0c8409b81310ab218ac3e287c9062a02e41d386c903820b1c146899b191e13d40cd839f0a6d0a3604b884482d30c4c178828d02d10bc615482f0851b027c1fb869906420c7c0978229051a1f040448a7512a211b41a38b8d145e1dbc2578b20851b027c1908137026204bc693831f0d32130401d862f12720a343e780ab8156122c5da42f18fa224e42f841698982027c01d869902d20db421f82f1144a2964190831f1a4e04c409b828d0f821f7c4a987ea85e3027c05c8453186a10fc178812f08fe12a43e38ca90fbd12a6201836308c2124c52484e312761f0223fc7d519521fb221fc7cf12721f9a0b4c69902d102ae25888e5015632fa219c12f080618dc1b186d7085e0e1424980bb07c6271423684e488270c2415043a7813e0c8418f8131026e224a1bdc2610e0d0a360508a490eae0a341ea84a904122b8a178c09f06410b4645788648553027c4574169813e0c84097863f0962239434485c90766122c5ca40ab8b920eca04fc09f007605a443980ab055219943fc42a9813e00ec0b4887305ba19b424784871abe07b416889a503fd0a66655866c83ab16e46af40ab8076027c0b4897b10e5027e05584ff011227142368ccf013d05f61ea83d708c102ae04f84ff01120b740be831901561a54496893904e61f9c12986411a061a2c166858d136e0eca055c2dd013e00ec0be8319027604dc09884ff011202cc409883704e6184c12a825704b22604109820f0d6a1aec3708739015603141bd8cd710c505f604f84ff0112099c16e831501720a64061809702fa1f9c3208265157207546ca85ae82fb0eb442c881110660b7c45089dd05e205c40bb87b50c462b6c4ef80a71996015c1d98055090e05f40e14299813e0a6416e863f0825075613282a90546280421981d515450bc612a82df05ba243416680eb03d2015402b89df02ee09d214cc2dd0532249c54a8ab904ca36542e983b285330b7404f892d09fe02243f488a102e2332c30d83a684370b3c07582cd03d201546ca89fd14ae0fd447d409f813e099404f86230c3a094c0b4884309fe022413382dd062a02e43f782c105be0b8410d828b04e60c6445089ef11661ef400a81710142217404b81a310ca0a6412182030bd2079214cc7bd0142206442180b30d1a1a2c24985bb19761af44ef873902ee05ac1bd886b144221ba0d1c92309621a44222843f088e136426e836f020214fc2a18c64813f05a437584ff0112068c04f84ff011205a4059840305320a1440c826705ba00ec18a80b904e6275c309825704b2261c4a88b5715a61aa439087590e520bc4109820f04160c9409d847f08b22e3c04b82a910de14dc36b850f06a5068e320826705ba0c5405c8319157225b406180970546068c163409f850a05a442184ff011200ec04f886502760c9410584e119d227ba04fc16910ba0b7404f46eb82d21fbc27f82e105be210c04482dd0dd6219409d82cd03da22844f7896d02e222cc6b187bc8437022410d89388dd705a43f784ff04aa0b8416f884301120b741398319059a0b3c45089ef03da07a40758885116625b402a87bd0d070fcc120878489ff12fc27f44138d26104a27fc16906261f5a0ddc641084a13fc34c804b009205641fe868d0d16340c24985c90b9a2e942458ae908a612945c78097037519fe24588648c3712dc45644139a1e1a320b4c03b02d20b7420987d90076353443380890caa0c544f9881b108e286c07b846d08e611ec129825704b225441a3889b0afa28bc6ca8d5e88cf049423384bc82d305a4339861a8ba70fd412485d3180919ce16a8421811209cc30789870cbe05c4210461b882605a416e8265126e0b3c55c8a9501da2c8c12485e787ea174e2d988fa88a30f5c2c142a984ca0aa42284299822a0a62270c10916f507ce49b8265126a2a5455c8d95110a2c8c24583f30202003c00383cf03e601c2228c2c7108909fe693889a82d3104c32a82dd02d20c5c18c82d50f8213843e884771936133c24983e304fe02e431f863d0f9e11441b887d5014226ec64980c7068e37643e3427f8d1a1a442ee85cd0bce1f545518203122605c413f44e182d20b5420982dd0f821a6449187cf01422e3c249868d0d1e174c30e85c9142105a620981690be20b7c17089390f921f1427087d082d3104c16e81690f821f843ee808904e6286c307825704b211b4239847b130e254432f8171068e14442c9889b0fd615f45528699145e340c59041698982104c16e803b05c224e469387c90d32248c3e780a1171e124c254868d0d1e1d942e9861b0b9205a44b98b2286f714f429b837b06c917c63e08d4d0fd1079e41981e68ba70fc4245868f09ca) (ReplayFast.packedGroup 6 0x36bc20d808108ba20042b08bee808320143fd847706ba1fdc3f980410aca0304400816f0f1a28c432c8daf088905be23b80b90de103061ae87c3031e064c0e0849c80831fd41ae87c3100a03042ca8597008103064008095018101063fa835d0f86164c2608041012200b40c68129028a2632060c57306f901061e8867106ba1f0c3fd880503821fdc3f9878d0082130c400404188ee15846d7821d0a0e144427f804102de08c40e9819707d62c943a38a870d8e030424c4197899e04cc26c416f8e121c44363874d02662da2020c47709fe36bc0208197040e08240e784d907d61d2438b82d702dd136626484cf01822a1c4e28cac832f13fc6d781cd03a6065c44d86b3150e1d2c0608b6887a320143fd847709820d743e181c10fee1fcc40386290c9600143c68daf09b220042b086db071e111410e851109fe14fc5f5867d04160f4229fc477098a2c140998c9a89ff04e400b84cf00c6074a26cc4c1100e18a400284c3831e127604a8b66888b1b6c1a6821c88831b440d08d8e87e7159431681a106c623d40b4853b093a184c27a8dcb0526084c051844486bb201427f87ff09b220043f987fb00da11dc418819106ba0204047887d19fe108c4f289c50f1a05cc2c98347077e10043fe86bb0a522a94397835306e6266c2b38455012e0dbc220435d820204bc26783e301fe03b41f984c306ba0f3a27fc4d9100220146ea84ff0ff6022429f87f5135204bc0c880fd01d629a229fc4d9100215cc1ad81911559143e04189f689ff13fc3c6427f82ca09fa27fc4c109bb252c263880489b305e42b0880509b21e343fd8089130e260c32d8a8489b3201405984c7025e05544a58737000a0c2c0f482cd0c3a1fec23b84cb0926174434844c7811e3754080445b88b6185a261c75f040112a600e89ee88ff02cc207843b12f212dc002444593f2223a21fc33d066a0574475434b8816102460f834b141910ce149828f022202a2210c1951255104e059862d0f9d0fce2db85a516590ede1b380a314650eae00c8ca4872b05c4480406780ce0e521d3c55d12e10e7e52e8806871f19343a7438b87f617fa1a4c64b0c52285c33e8a2b063d0d0e24d84308117022c3cb432d85c6256217ac3ab0f050b4e3208412855304244f5425383da1dec0ff424195ea07a417a421b81121fea0f9cd870cbd0756216842b014a27d20e4c0750c2d068e1a6855f1362021c01388da82d318b41b185590a7104ee0848c70825b0f646cf85c4816f0b845d6409f86820d0c217403b836a264a014c73b0c9e3212007c03b001e00a404f831506261f644f980b7025a04ec61b89ef0392151c4c1412d8076003c014831506261f641cf89f2816f00ec007802906261f6418a89f30f7e02dc54a812d027600ec014800f062a0c4c3ec89f30f7e02dc54a824100ae27bc36287bf0112206c0b8818504ea16fc436412d8482219c0ac81c303062a8c56d81d4816f003c01d802906261f6418a89f3016e04ec1cf40b786260c5405c82c10076003c3f887d90112027c096400f897e003a013c47508de1064263400f80520c5405c800f04ce0b544218819004e244c16380b710ca068c523891f108902de0078267062a02e401382c70052244c16a808903e60994184893515722a544228d95059e22141d98097016e122c2588169133620aa0f9c00f04ce00a4013891305aa20644218315148e068e12a80b3013e2d1457840278052003c16a802710ca04ec0d1826506122ae46ca821b0765068e04482670052027c18a80b9148e0b04096c92b114206540b88762804f009c1328309126a2ae454a8d95110a1a0c1d940278052003c18a8267013e02e452382c1004e225c4958195127d009e0078267062a02e41608029148e0b5404f8183014e1de4654892b012e21740ca863f034624fc311832c801f00a4189800f0fa2009c489812d04ca24d41848937124e2ae402a8d9514ae179c591412d813e04ec3eb84770f8a1f2405c87c10c5e36dc5a284cf045630ec261841b0e921b241db83eb003a1d02013c313001e1f443eb809f062a02e4096802704a61874311826505821f0431789d1051e0a446db8c9d0f9e065404b822909260d242228d2b07161152096c31501720c2c1848897058234a449f856f037d008e23b8022801f0c4c3eb80290f8a1f2404f82a9025a244c0f987c10c5e2d145788253055207cc007838f0f8218bc3e287c9013e0b34169830b061a225c442805702022bc4236860f0cba164c52b8886871f07a40f68885138d003e040800f071d07ce18481f2871f1f143e4809f0f8218bc5b28af11876097412d841d16ae1aec23684730e8a15f45178b22825b060c0538885071e225c54a8055004e1f0425a80eb04a618bc451812c871f060c12082030f0a07e42c583f316450cb6357805485b70cb43124027859a365416781e903da2c8c075805504822a8c1e383cb0f0a03c401342d198ba1452154c4af090a0b6a013c027071d00a6014803b05a221cc014803b05520e7e4338b6112bd0b46014803b013e0c4c3ec80f7063e183c11489871502197a0ddc3fb133905a6223896880ff11d403f4029897e00a209bc59f173100a604f831300520b443eb8137017205a407b4035806a0e520b4c69904a60c240dd892310b904de3eb89390fdd00a6189816900520aa433987d08053))) (q (q (ReplayFast.packedGroup 6 0x1f423a5c58b0d111b4e007884c84730ac468b82f3130a0cdc11c86d28e9316fc2c5856f0e91000e4328003114d1d263458cc1112d1d0648289d88e5323ac16742fb8e4e0cd417d8df28e4f0acc38fc337067a0944525400390ca000c35087fe8e2f025c3bc47158b5235122f2c2b50bc91c3e50a80ff112e03ac166846b83d20152001c865109a02cc0018b6080a711ac02946f7928a281228cc1a104aa02cc1498a670222262c6fa820b00b6146237ac4770cc51bc61b28b6a8ddb0f141e680eb01e625bc4ff8203110e07a4165846500a909e613c87da8a57127c59c84ca806b15e41fd80348a031744180868e807714ac280400180760002375cce500010ed61da80008bcb179400046d59a920002268c52b09a111a623480008da3378400046c599620002341c881000119ce60e80008ccb2824000465990920002324cdc3000115c62b88000887314ac21c464595160002321c8d9000118f641c80008a9b1534000462797ea0002312ca210001188e56380008c3723e400045f596c6000228fc51f000117c665e80008bd3289400045e795da00022edca970001176629585da8ba728b400045cf931e00020dbc1b7000106ce0d9800086d70dac00045cd8b9e00022e3c5c7000106d60da80008b7f18f400045af8c8600022b7c56f000115ae2b580008af714ac2bd45a98c8a00022b4c569000115b62b680008b3f14ac51f41bf8a5606fa2a7c54f000115262a480008a97152c00045458a8a00022c5c5cd000113ee27d800086e314ac1b845678a5617620dec52b03790dbe295836e8a87159c00045078a5619221bec2f906f911ae0838320839f073402d81ce887f11b46b043d1803a2b4214ac339066e0934161425f827211aa125c57514c903be007825e800303bc40183d110a221bc07783130faa01b40004039857a10fc19b824b11d500060008863007203bc401816114e103be077886f00720004431829506261f540aa831515ae023c121810108da353c55142958f76141c189829510d21f54077886f062a2b5c2b088510a7f09c430788f70cc1141e01c84d9811e0cbe3ae807a81df00e4000886302aa03ba110c2371ae500e642884d910de1e7c007880306261f54110800110c6056c01c832f01a900e63cf800f1006000443183130faa1364437815b00da00e21c1c0890706254a26cc79f001e0f4440142218f3e2144007880306261f540008863044221bc036815b01aa130e4b780eb032d08863cf8851001e200c18987d5011208843dd800110c61a8c46b82951a42276224cc56113b2241c54243d180020f42110c3130faa1e7c000886310a2003c40182210d4621bc0ad858684430884428432d8b52227c64f42218f3e003c401823f0f3e003c40183130faa02240008863065a0cf419a8275025e23040b889ef044200540ed432d86261f5412a8d170fd900e60808039032d09a602c8384847b060c05340fb806e0af40f240f199a21cea01cc00901d625bc0068ac306710026078824080030c4c3ea883f093200e43dd81790002130c414400186261f5424c80390f7605e40008803047a1a8443785610d3621c4325826904ea020400485930b4216cc32e83b308da03b412080fa80130c4c01c80011006091c1038009152a23ac199832d058500260048bf284d30c4c3ea87bb02f2184c12a85150fda164c1348a9500130024537432d8002200c11e86a110de0c4c3ea824702a60cb211ec0390f7608f441483130faa12640bc883f0987068c428435d9812055c57a88eb06b908f600088030072130c26c88eb0a0e08f419a803906262a5416145078002200c01c84c309b223ac57a80cc89b30c4c1288157067a0ce417982c289870004401845d82a633840ddc8eb019900e6000880308ba093426188290072136419c8123037623aa261c3130faa0004401845d09861264126883f102e13543cf885101120d340d189ad128a334423b86f689b3000440182bd0f3e0c4c3ea80011006117412688a710de081c4288593143d130e26187ed06261f5422e82550002200c12684d909aa1e7a26cc3130e4e1f5226ac2bd087d117600088030d3621c4350886f0c961b542c9845c89870004401824d05620bcc49a8ba083770fec02585790bfe34340dd449990d20004401849911e621ba24cc001100616b4123820706261f54196c0d510a1081e57a81ff83d207fa092c69b048e1262000c4c100020c5418987d501662b5c4288003097e21c2000c3130faa0c5426080b3024a19c4000412590e2081c19687ed06261f54260883f102e2144092886f156e11dc693860f0c9a28dc33188b104e1049618482650c821a4c167868d1b2a2b3c092432d89860c4c3ea80b3107e205c19644c390e2214418987d5107e205c007879f196605c4261886f156e11dc693864d146e22c433144c395b6333c0fa8834897b193c238865c89330ce457a85d10bf217f434784930931049609284bc89330f8c2fa896b099911765658850888b098c6ca42f18156135417843d190c61a8c4af437d8c7e1a2a1aec23d0669081e428800f0f3d065e12080fc82df0fa426440c199a2362a020c35d0f860304048804108ba2002020c8050ff611dc020835d0fee1fcc32e860d0c9a193c20d8663069e368a060c041100a1fec23b835d0f861fdc3f9878d15961834326864f19fe) (ReplayFast.packedGroup 6 0xf0e31a87f70b7e16a42a58846805b00b441786350fee003c01e84fb0bc2004428f402d8c6a1fdc417800f0f2600b4225817d106500b631a87f7105e003c3c98847074a0e8c1ce8045008600fc30f802d02fa079c1b5843b0bce12dc1cbc399072e0f0c1d9461f874a0e8c1ce8045008600fc30f817d03ce0dac332463587ae18941e986a10cd611b426446258d4218943358db30c67120c1d946258d4235422c3c44d02c213a22b1c56f0da1069e31c81a6809b18c402641d58c7607522aec31517ad11061ea844083470cb40d1410f862a161a084c109021d139e196856287a315741e8410d8c6a04320a5c2b30295129631b8cb4868718cc1a142d38092129207dc57901f5047608e82d286531a8419444c189821a9a227c4c1089d1156260845489231304248400389ce000a272c4e50005138e271800289bf137c00144e989d2000a0afc15f0005058e0b1800282930524001414d829a000a0a7c14f000512b62568002890b121400144838906000a0b0c161000511262248002888f111c001444d889a000a1fec3fd00050fe61fc800287ef0fdc00144b38966000a26bc4d7000512d625a8002895f12bc00144b18962000a269c4d300050fc61f880028917122c00144898912000a2f9c699000505560aa800282b30564001448d891a000a2f8c6a5000517ae34f80028a031a5400144678d3a000a0adc15b00050df635180028247048c0ad869b15ea1404664861d02ae1ca42e8837d08cd0ca6349869f065117a635084d5849a13522a5c5eb0fc111462d7836b0a9511162308832865b114400184450f5e0dcc002856f065a211c2c58699111619241b68549036617c402a432d88a202cc27b8b510166001422287af08a2000c27b856f07aa0f4c196883b0abe17961c0834d105d114622287af000a11442af862510751146228834707aa0f4c1c04451905e0f541e98451107615562af894088a300142aa4445800a0f541e980b30aca0e041a3882f069a114441d84450006155628f853d9086147623b8bc2888b001428f8005016613dc3248846873711b45e142f18aca2f12110c3d507a615544a041c587ae0f4c2648477105d02ae23b84c8800b20bc0558003000a13b441d8bc308da11dc5a5884281570014276883b0156211c0e2822111be0e6c3c941c5800a02ac42382f109ea184c405803f07b20f541e980b3103a156441782710a7603dc0b28385111a0714360801e85e3251c42182d50fee056c09140ab800a182c1eb83d9016619ea002c0b3000a20ec2a9858e800b17a43d7857507b20f54059858f0a7a15640ca881d05e219c427b8445015603ec00244458f2623cc1cdc5e50fed0bc60598847073602ac3c9882f001e114417887f68737000c1cd879316ba1fdc423800307ae0f4c266812f02450e6e121803711a903ee1268444815715d4226803707ee0e6c1cc83710156211c2f987f7049a237428e80fa8be720bc07782d51236210a055c3f70d32253445a80aa8bd70b8c4df45e98166156c2c745e5801e20ba110c6990b5a0fdc22685730c02088452b88b5096a139a2c7c3d507b214d229fcb5b19be11e464143e187ca11e4267439f801e214a194c0b3000a0e7c1948aa10f450ca61cf800f14ba2152078c0f107510bee44b8690814f23b44c48377161d02463bd81f880070ca442682fb0ffe02e45508867014e1f4404880030caa0f8418588970e6e0634012898c814f000c05387b705aa163c26c886102f214fa2c7c0a70f6e2bac2b2836910490bee194815305f61f4405981230b1d0bee123815305720bec199458f865202e4426800310ce0014550844382a62f5a194c84d0f36003c3ff8247109a000c32a81d717ae1f4404a832901f204040768490865316cc5b9423f847e22aa169c1191471029e05387ff06520cc416987d0866302541984329847a2bd2169c0030ffe08fc19441d7840e09042d985a11b9d029e369879b0db2029c0c28575155a075c1ad858f0c49075e05381850aea2ab41ad88250166029c0c281d70aea2ab41a385ad062a1b4c3cd8005048600ac48882b503f6167c2c585e90bf60d8469241d7814e06142ba86d30f36090c01581de814f1b4c3cd800305aa218416982b50fd21ab4053405384aa02cc659827300a60a42053c6d30f36218416982b50fd2095400182d50486075c139808100562a8c0ef875d014e17ac02a87370f09075e369879b10c20b4c15a87e9000602cc18a80050ce2204c0ca81d7088606cc12a80030caa1e6c16a827301021cdc4c6444384aa0b54059855309da32cc139817712560a4c29b8cf905be01cc68e85c485a702cc18a86d30f36001412181830b4a20942f987e904ca0c2416984430bca06544e788568be702cc0c186d30f3609542f980970526065401581da8be7029c6cd45a58af23422100c1ed0b4a0802000c2b500021a0c01b836c8b73084c2e2458f8ab22092222c2bd141d0bee475815705f6111407c82c908c61d9a222c00311d6055c18a80950fa20ca606a884c85f723ac0ab81010b1e065a0a5c2fb029625ba001c0030fa20634222832910ca17cc3ff848f090e0ecc68d8ba31aa111160018b330fa10ca643280030fa217cc3ff85b9088a0ca4599444590ca346c33643298cd60ca422245b990ca16e433688648be7000c3e885f3109a003c3cd80030126)) (q (ReplayFast.packedGroup 6 0x357c24786488cb3070c324c87300da21522c0c64d0cbe16042bf8634825b0d8c276834d0dae28cc4e7853512aa044c108895b0259191600787a3062a206c2a5887313e6190c2368155001e29c43d1464382ca349c3308a370cc6250c32683bf01e209c231dcc2f18fe02bc11582df063d048e2c981230cd2214a091c3130f9a215432a863b024633aa31dc3130f9a1cb43f246358ab230e2319c15900a9047668b811d12dd189e257851c834f015c0d3404d89360132311c181055a06d42b7824303b9187e121899c8c0b0f8c62b46038cfa179e1fe85bb0bc117960d0855b0142230a2f1c629142d178652b85fc82c7053c0b180548b9f0ca42f145c787ee0e622c7c3fd000516260ad83388b0716cc2d08b9e8ae315e431345698c7e12c434643db98120cd40b188ea80ef02cc668850904b2185c03b8272871b0f6c1c681288aab0f042bf827a8a970ca446b453d8b9a17ea298c7350ec914762df874a86a30d44509814a8a3317cc1148a57063e12d45fb402980b2050a002c005005103c600280f080a7001402944f7800a1bda26fc0050a310fce00283f2869700141a5427f800a09fa154c0050551129e0028b24851b00141464027800a009a10ec005043911f6002889a834f00140d3412b800a04aa20ac0050829111600289a0881f001444940e7800a039a1fcc00511650fbe0028c4a87b3001450243d7800a2eca1eac00512fd0f4e0028a9c8797001469b43c3800a33d21d4c00519090e960028ca28747001463d439d800a32021c9c00514f1050e002814286bf0014578432d800a2cea178c00516510a960028b848513001444c427b800a0ea211fc00508f9088e00286aa8443001435b4215800a1d420f3c0050e89079600286bc838b00143664189800a1b22023c005008d05b600286c68297001439d40af800a1ae2055c0051601019e002876a80cb00144ef4045800a2252021c37d0cdd00fe0a58726805b184c1448538802f0fe41c9400b802e0314064809700be274c1524005905e02bc005862b105e0f5c1ea8531001618ac01684a70016019440e836f00ce1fdc00287af05e2088c3c987e108922afa002c3a5007e01141ce83a3008620bc005862b04422ee42ac80050f920f641ea8c63198d019e00580050f920e9401f8045073a0e8c021882f00ca20741108bb906de0f64007879308922afc58f87e1035e035c3d74065801618ac1d283a3073a0114021803f07b20f5403387e101562ee40f380650fee002c00287c9105e003c3c987af057600dc03381890aee22dc0f28215037d019603387e1088e002c3158065005a05b411187af038a24643194223801618ac1ec83d503cf156c65b41c580ca002c002823f0f9105b61fc81630005019e00580050f9220bc033827a8157163c0054067801600140c687c8801702ac41d882f07aa0f4c00585551039002e005882f005a079c421400b8016019c0b68223103905b605585e11075019e0b6800b015620ec032882f0c0a18a40338847103a162c2af834d1382144a0b6c0ab107620bc1ea83d30aa215b44a0881c80170f541e98347038a002c2a8856d17b5002e0558065105e0cb41af800b078605b42ff83cb089a1e4c00782470fed0f2e41783d707aa0e641b5844482db00b4421858b0b1205b21e1c065005a210c2fb86730b8e05b642383b30c9605b4256840f0b5e0dac223843a865b02ac41d8065105e00b442183c9079617dc300858b0b9a211c325816d0a96207422384e912fa137a0f3c51d07ed019e2b68065074a0e8c1ce8045008600fc314862d0c5e211c0f387e10b160dac2fa88fd0c360ecc52083ef00ce29da111c1c507ee15b441783d70b0605f61b58447072102ae1e182230f5e20bc0558793001e1fdc2b483a507460e740228043007e05f40f385af06d6190c3f081c5088e0cb442385e7096210ec207857107650cb631784f6844700b430183a5007e0114021839d074602ac3c9817d03ce0704417800f0cb21fda055c82f07ae0f54222882f0ad20dac2e784fb0c46088c05580af089612cc02a8ac507f20e62057c02d0a7902ae225836b005a210c41783d707a619140578055158a0e6405583f880cb18d4032881d005a210c417851d0c560e9401f804500860e741d1862d03ce0dac31787e10c52211c41784470c3e119c55f85e480cb20bc1d283a3073a0114021803f065a1f240e286350c5218b4317884703ce1f8423382610fee003c3c98449055e024c0324635838a00b42f98632838b00b40e28842894f210c25884a7108d13de01684f685e30f541e982f08c3f0e941d1839d008a010c01f86290c5a187c42346038c06211a2c7c55309da18ac2c7463389ee211a301c84307ae0f64325851e805b00b45a886331aa2180a319c02d16a22c22301c02d07371224319402d805a00143e4839b0fee0cc4301439b805a00143e4839b16b62d740978a9b0f25180e3d7802d0c5618d430183a507460e740228043007e0f5c1ec83d30b1e19ec26484ed108e11b46858bb88c6b156c01646038c16180c2c7802c82fb05f4417462787ee180230fc4b103cd09ee130827b16fe0abc2f2c7f7001e1e4a2a5c3d507a61552016c54b005a20742f0c55f07aa0f4c2f2454b805a0e9401f8045073a0e8c02183c31771147e314867a8787207419686270f9100b61e1856d0059) (q (ReplayFast.packedGroup 6 0x8ec0c18203011e365414e83cd07650f1e1fe807080df243c0378d148777175c3fe885f12621f3c1e3885907761ff416a854b10b90f1e2eb87fd10be02e4281803c877703bc42543a9842237021d0c59315450e0615a824306eb00ac52a4297856a15642a98297104d0d563158bde8233198423c865f0b2a046403b83a886870efc1dd8380829b057c0a6805485db11dc321428b95ce077a12fc05f081d078627284e307ee114a0eac7b103cd072e32f83bf06a9059e2268aba825736840f340d78652235c01e40a589f6150c650403b87ee17da00fc16702560954317803b003e0ba417582e3093602944028853171e0a2c0a981cb03aa100c0f0849b08c223bc16e847508de035c1448add0f7a159420841e18ca22ffc60640d781ae0d9c60687310ca208520e5c1670076007c17180a5100a054c16e81cb15ba1ef206bc67501ad02960b380b902560954317803b11de007c171849b1a5e097c0f080a50ff605bc0a9812084bf04ac317849b1a5e059c12a803b11de007c17183a108da11dc3fd815314e1059e095862f003e0ba4175849b068634bc2dd82ed0f2e028412f89fb085a10c402383c7032a18441b085330e021df40e081670a910bb61a1803b09360f941ba81e0814b0ba417582e3093602941e98a19103e0bb21a1c03b09361e843ab885282570c4c1a140d78c2e14bc2c283670e66052a052c49b02560ba417589f501ae14b429980a486eb11844dd837509910f963ab84770f410f1e317849b003e04ac2128bab05d61ecc3cb80a104be10b4149840b07490d0e01d87d70f8a0d0c3e3864b181a0e8423b87cc8743007c17482eb05c6126c3178aa9099605bc264857f07a60f940508a3d05110d0e01d87d706e607843e642ed893605b40f282890e8e1ce42de83eb06ce13341a180a107a50b6e1c78aa902de165c26241e18c96007c17482eb093618bc20184770256280c57b846102de27d20e5c01f093618bc16d41378cd619a452f81368077007c17182dd0936109c01d81cb03c20bb412987a485db231453541e18936007c16e82e3084e00ec0e582ed04a60782176c49b003e0b741718427007617a40e541d582de100c20d8a6103a9072e3c687870d42093419c812f087e132a0b7c69d099505ae26584c900c20f4a01dc03b003e0ba4175849b02de15940b5816d008e07543a3877d0c1a30342e183a107d6151c264416b82de15943178425175600ec00f82e309360f1c65d816b181a18343298651085a10ac145836703961cc40b882ed042905ae317849b19760f1c0b785650ac2154400f812b084e00ec2dd86750a0e072c0b5840907cd05ae215861706ce05ac2c284f90e610f9e24d8cbb078e18bc00f803b0aa216ec28381cb02e20b8c22e82ed87ce132423682ec88bb126c65d83c70c5e007c01d85510b76141c0e582e308ba0184265846d0901141e0ca828b187a1522240c17105db15442d882ed0ac23584400445d8806126c65d83c70aca15842a8803b0caa007c17184810eb21ccc1b383430516072c0b885b105da376c3ce88010d421172176c4fb0a41087e2bf85c282df126c31784251756109c01d8655003e0ba410f8411051606645c7842d086218342058c0d111a1cc43ba83670b8605bc1d086bb05d9120624084c8843f126c17482eb05c60a940b68709043e141c216842b051608c40e8837907a61332283c0470efa1d0c24d860d0806102460685c30742141a10fc2eb05d205b438486bf05c627d41a1828b0462087a30ac16d1761141e1e984810995109e00f82eb0936109431780a1175604ac216825f0526102c1d2849b014218bc2188361003e04ac1498195007610b43068c0d0b76152417482eb04be011c3be87010c22059e0d581670aa2170c2bf85150a8615bc3dc403b803e126c317803b014204ac2168431052618342998c0c8077007c24d862f00760b6e0d0855b01ae0294095c615050e10b2052c0a50525035e24d86110a5e10aa052c4270ccd00ee32484030ce20a142128507003e0b8c16e849b0c5e2e3c5018287051614bc3338553014a0b6c131812b0076035c4e1878c814b1a6405286a10bd2235c3ce46998652235c400452f8c1614bc6064649803e0b8c3d987fb0bd21e5a16dc7890f4a17a43e1403b84c60a9c166803b05b504ae3d480a591e61ee200fca8d093610943178bab10ea2484340894f014a028c30686530ca216ec147842b032a08441b085330a921dfc2a884c90c9205b40ea83ef0d7e0ef41c3812b003d192624d862f1242194c2128bab0d02194443a80a5129e0a3c108860d085614cc3bf84c9032a16ec1b085490aa21a6465d86488d3b0184264469989362484340860d0ca210ac1b387330eee170a324c387077a1cf2208c49b08220f1e24d83fe84a70ca44534197845a3042014c0c30052031208cc1f30b2a09c4569800481a70ac40da8714801b028404e80af00ca1ccc37840099832034c147809903322232003c0070b42094a003c6490986046400480071abe03b40cb400781fa03ac00689ff000e080c0f483c7048301c402a41198c920404120811915ea03b40f48c051abd192634c82410c911a6607686ed1abd192618a86488d2b09546fa8a8905251a0e4bd832906261f62339c3f702aa1134274466585ba299a32cc7a3001e2152324c80701f2065c04a87d90cb2) (ReplayFast.packedGroup 6 0xf0414440bd8ab618bc37f806301720b542a7409d8aae027412987d2813b156c43d855700c60a1404e8d8d0bde200204ec55b10f60b7434982630cd636cc3348a5f04f9018e14985e500c602fc0d0855b0c5e2fec46186ff07ce14ec43d84eb09ea15943ca8365003a0f440b885ad013a2e7469a409d8416027405e8d050c29018e149810d017e140c0d0855b0c5e2fec46186ff07ce14ec43d860b09ea06842b28c29041602742ad83d100c602f430a831b1351018e00e805f00c626a41c386bb0d521cbc379817f011209bc0e5410d8ab60684149862f021a2064429800f100a0f9c2f884f517f621ec29d82dd0aca08a42c4410d802202fe1498557017e003c42740bf852602fc0ec85570342156c461887b050e0b740e08285100204342a58267058507660d0855b0c5e2fec46186ff07ce14ec05084f50aca1e541b2887b0416155c43581d9045a04e41f48801087e133a05fc2930ad606842ad862f0aae20545fd83e710f6230c29d84f509e6028404e8565062e082c2bb853f027202fc0238711179914fe359853e8aef2004317855b10f606845fd881507ce13d446180a10a76159411482dd0be216222b5c55b0c5e1bfc1f38557051a213a2b2c3a7185102f605e80bb17a6082c032454b917e155c16e80331001107608b884e86a708a41d34293883a0a4c1a9854b0f421e243c7854f84aa35d4139807307ce13d4146808c8a971e2414281c105861da41aec5f106b910761a982930f120f9c305841d0f2d148e1fd808c883b1e8455b876905aa045a1a9c557075a1e72149c1c1050a0a4c16285570a461e72149c1a10ab618bc25d87a10aae0f9c29d87970c26068427984f50c22099c3c7829306a61e42149c62f03420d8c149841d0a5f0fec615429386c618bc0d0829308e611ec10a82230dba1bcc2198073083e0ddc0bf898886a718bc30982930f1e0dcc1a9847308f608543988365014611f21a9c3730c5e18443c7841d08360fec35d872f06a60efc62e45018c96093c0d744bb8d42229a1bec4bb0a020df43d1851d81161e3225dc66b1aa20e6a25bca5b07650e3605987890c521e8c31687990a3a12dc25d838c8a3b18ac31487a30b162b52261c5f30962147224fc34f146a1b6a1a4c64b1a460b941a4402f845200ba103c62b119104de1fb852e822f01b456584c30b26081c06a410d90d61a843e98263026d042624f82eb17da0434084811689131214244454987ee161a2a3c799001e212a29ac8c700a9122629a84890cfd14d62468ba484d318ac4d5406180c209a2297c14d000514b66ca8ab5164514866d2816f03110b6e314847704a2125c6d282da8a0f102420d41d9834218e40ec88c309ea019227cc00f0f11131652b8766885f0c2c166440b82de3694262417d87ee15b40be42398d4208e21c2c019070a0184063421180021e2209ec497188504d609a813d0311044e31583630a6a08441d48dc10e02102c023842f022632d2237c46f0835132620d8407080a11f2107c2130b4d06a610781a8894b190431f87e68903052431942d1937a19ba082c0891b3903a6137808305a2145423c83d880f311f40f38aff0dca01e408280e8889f11f40f38aff0dca03a2099c13305d6113a072c44d02c20392004c5610c5e06842ab8b0f17f60d943988009111a306410981750526073c006446983de1642230c2430af217e222ec6110695012e446804a80ef192c4b185950b2e09c451480770a12116c0a5405184aa27ec4958111031202bc382888d19a20142227c09d021a127c08b4431801e00f2068c48d01a1036e38b80da884f00c447544118c5e2c1417484970cfa052c1088bfb051e096c3594251871e19742cb81e682bb124c252407182ba0944038440d8c9a193c0a544098c22101c506821c87f709746f643eb845207421f3c62f0ab607620a7c25d1599012e152835e806717c419b814f0669005e201844d009600cc00b88bb01c9046e08d8054829f053c4b743e58be215c21e3c4ed0a6e336c107831e836b065456c81b4841b08342e243bb8be6174a106c213041a0c7a1d4c5350a7208440d4436d8a1e370412b8cae83170ad42d4856b036a281c0c58d00860b09c46698a8304ae096437342d3939e0ea431a429f8be6186a14dc4970ca634646d2816f0a560f4a135ccd1029501f603e80a1081908ee1fd82d28433165c07840df84ca0bd46a240358af200d2068c5010cd502b61b6854e802f0154562815f002e038c1b089e8800302b400080498062012411d815f078d02b6056826b017200f43ec864100020ad4520868b0d1a12d4015805503620342056c26b017200f43ec80010be501be38181e6806b00dc22685c6802317ac46b40018432012c05c80df0f9a033c037803d0fb21f4c31680ad084a0ad400083710aa604b43e38035002222a210cc0b901be1f34037803d0fb202b402a8a4103620862037c0ad012e033c21282b5053600dc2bb846906e2062c037891c853718b4212836d0f8e324436a4219819e18b401587cd01be025c15a80b9007a1f64320895709261a44068c21901a1037e15a829b053e06c40678425056a1cdc04780df01b600dc227429b860a0ad41f240cf819e0eea058c3bb08920f9c32380b1056a2644521815f0536239a1f3c7cb07750f961838d5d00a90eee1dd82b5108a02b413283091572))))) (q (q (q (ReplayFast.packedGroup 6 0x20220d4cab10d161a341d985d10972015209dc39f0f4104c63c8800f1041040e0df81e280bf05e40bb84ed0aa602cc12c8ad3111a1c343bb86fb02060c7c1908cdb00be3332081c5b9035214da034c0b30aa60b5467c84ed1966259c476827704e2165c19f825700ea2b4c13f888d0eee0234182820d0c6a0f1c1038537082a0ddc1b68321018e04ec5e38440806b17cc05982d519f2190409880351966259c476827704e21f74252859704ae01d40ec827f19dd00d62a984ed0a0617cc081861d0c820b5467c81310ce2072c0e982430c7e0dc418a8171006a01a41f881eb0d1e12bc1d941eb8aa6140c27685f302060b5467c81310c3a190433881cb03a6090c18a863f06e205c401a80690bbe2a8a034c5f305aa07ac11386850ba201a40a684e508da12142458a1d173d089e2f9822683d717cc0f582278d1e17f425785b3076507ae31f85f30d0a17442408453000500d6059826707ee00d42bc82c10bfe2e440ee41d989da154c1b186350696319c21541d385aa1e9c65981711b2a0b3c59a80eb0b66168a0e5c55319f22c9c0bc8a8f0b2e09c419f825704fe048a098c63f06e219042f984ed0aa602cc16e8687063e0c8428c8cdb0262072c59385930bfa0ff444b41cb8f56014c3d3413180be19040598671038208bc20787090262041c38987790b8a1e2c2528635006a1f7a081c2d5016617242d085190bfa17e41fb83fd0af607040d786190b2207ac02a8103096a1a3c16e831f0642336c12f41af85aa172428c85a10bfa0ff444b868a8327154c31140e38ac2038a0bfc7db02db1f94007878a826f058456f400588ee0e3c24f8a310cc628dc63f8d27000a129c28882150d86133c09a80210456074a092c0851415038e1a6821c81bb0b740d388ea81b7112427140238112008a03cc0890c1a19445ab8078819f0b7421380da812307a4113406d8fb6033c3d440078caa001c4f9405987a60164031c05f03a101761a083450a7100be017805d0036135c2698af901b900be031801b00da00ba02ec01b005e0174258806300db11240d7405d80c6006c01784490c5e038c036805d0aae0b8c40080910a022012048c66b1a8e0e6a036c09100da0372071c06301ba0ae400d8161005e11240d0855b00ba0b7419d822903a2005407180971185037606e81250f8604dc00d80dd005e017416e816d0ad21f620b6c063003600bc224862f07ce06bc305824e826f006c2f8412581ba018c00d802f0892017417187d9096206ba07ac25514a222fa06ec063003600bc2248425017206842ad862f00ba155c16e86ff07ce06bc30584f5092612c425981250cf621b406e880702c217c45c940dd862a27cc2d68298817f001c40340338c2613d4615402f8036018c0d0855b0c5e0a1401780bf18a600cc0b6805d0aae0b743e98827100211341fb8d8d0be6230c1318097054e0b340f4814d026e13a425a80f5158a03720b6c313005e018c0d0855b0c5e0da40b64033817e00bc1b8801b00c606842ad862f02fe140c2f8803302da232c22683f70a920e44236834713761f320bfc02f0066155c3e940bf805e1f3c05f806d8326018a019c55b00c6006c43d82dd057200ca017c02f06e201b4408801b00c602e40d0862f14ce0f9c16e84f5024a0b543fe81610be20332092c2550a5e229204ec3f70ae61802036c3e709da049404e806d109d049600d81a10ab618bc2f885f31aea0f9c29d860b085219ec403812510a90276317855b0342314c00d80630b5a01b4410844d07ee15cc1cc809d0c0101b6317855b14ce0b741f381a118a6006c031812500da05840664125868a0b54146406d80da19cc3fa402f86e2006c03181a10ab618bc092885d18a620ac22683f70aae21ac2b988530732072c00a880503a205fc01741cb8be2100c629882b089a0fdc2a4857308da24220bfc01b0be60174171887282db1f3c62987c6824b006c086c5eb114d02fe2ab8858817b0c4c3e640a382f2137a048c55710d901762ad887a803706842ad862f11861bfc1f3853b10f6044427a809105be006c1f980a308520174116831b02da29b202ec1d10d6632ec057401b8ab621ec04883e709ea184c0d088c3022218bc29d85570dfe018c05c805d05be0b8c08881a10ab618bc05f801b038a07943b286e10e7202f4219836500e60de4452831703a102fe31783190c7609cc1fd86b280bb0b7c17181a100ba0c6c09a83b9039901760d0801b038a011c0f287650df21ce405e836506f22fa200dc19700ba006c05e853106c902f625584cc813b00541f540918122156c43d81a11186044403180bd02e2027447988d7065210f205ec1cd039e082c30a409d813a010404885ad048e07ec2ad887b05ba0684461809700c618bc0a98bf3024a001c697849303d214d204ec0910b5a369c40240918aae02f4400809d10d6156c43d83e70c22182c0d08063021a02fc02b81cf02e2023c3ae846b01210436400820b039a05c408687d305720a0c04089e5109d043620e8800817f02f42ab809d10d60f9c279855b10f6068446181110c5e14ec37f8063017207940e287390e460bbc1e9801f027a0d941f08288817b155c04e886b0ab621ec16e83e709e613d430581a11186044431786ff05be02f43e98263017e0c5c16782cd039a07a4075817f00aa1bcc02b816c817f197c643866118fe) (ReplayFast.packedGroup 6 0x2a545cf85b7063a149a052c0a5006901ae2c5800680d307a4217403581761ecc42780350106001c407831500d218f405e817900d633ac5648cce80d302ec3d9884f017a020c0038179164e01a44298693199e266409140bb806a1e5c05d89328183090c2b783748177023c0c1823d057e1cdc0f780f901da1dca01ac083000e00d425f8852813f03440034035806a213a041c05f0106213c01e8035806a02f2041c80f00be026c04180bd013e02de0c387b2813f0d245e38a4f088a0bc4190409b85aa07dc3e64083901e020c3f282e300a602f2041c08b00be192c330846d119d019e1948b0880bf0c4c3e685cf10a5016e2f98006806b003c407803505aa074a01ac0b910ee00d416a8cf9001e183c309825704aa250c32f85930b2e017c11f845708b2016c00380690be6162c28c85fd07e218f41d9405b81660b5432f83490bc619ec173805b178e0e8a02dc0b305aa0d24287800f01820e8c3bb8445043e0c942a9805b060a031c04d84da80bf0b54307865f1286095c67c850f02f209b4060806708ae116402f80070692178c0e382f080bf0b54307865f02f2164c12a8cf90ce217cc02f85bf0b161d240d785190bfa0fc459a403585aa02cc67c850f001e09c4041860b0c96193c00382190cc608fc1de85130abe154c1378519098617cc0b3825d006a2a543ef408399f2198432f85970a12116c11f403584aa0b543968d79010602dc1388171013e028405d88110f6a0c9419080c104160b7405780571ac60a7c2f980350351027e0598197013e20420cbc77905be095416a827102ee02dc6bc808301820e8c22288ff018d04462588006821304240888197022e001c2df858b022e001c17c84770d22124c265812f0ab9044608483150382205401781a10532083423b8d7514ce04441098831022e0bbc1c987211afa073a08bc3150c96045a106c109032f056c2ae41098caa095440a8801054e08340078109000e0bec029827319660b7417082df010e35f4057822d053e0c94154819685f7156c6ed829f02ce092444b42db874a0732169c447095a000a165c65504710ae652b853d00a90a8e086882a836f04ec40241138fa636643e3409b86c6273c2af82d30226026c1c2411b85420a8c0db811a854f2004218884e8533154c2ad87b8852f05844484293869a334a107c1310fe905ae2a387fc819f03bc00385f3196619cc067848918261fba084c2d505d9006e084801b02d619e4533416b82d636942e0860b041e1a020fac7c31baa20120dfc08f037e040407c846305961d7426241ef8486060c0fc41bf8e6e08f40f781bf03ea1b3a0dfc15302aa08e40a2807b052605140a887370c3a174417d81bf08be06b20dfc1bf0e6e05140d64293817200f4003428b81662e1a11cc0410f51083640082d510d507be39b81ef041a18842d08590841b172c39b418b8f52003c3d9416787ee0eea0a6c627000d033e2468672817f112c01b85790bea16bc1b5847f072d01be2eb87ee807319ac2418b970cd1005e02b88ea802305cc0cc88a1178227ea003c0bf00de0c4c3ec80170f7e001c008872d10da206c42a82ed02aa0a4c14c8806802f0c4c3ec8017007217c440380cf10da191442a40cf819e21cc00b815502ce05344164167802e004418987d9019e21cc0aa8007006e11342bc8255016609c445281710102090c1454039802e055400b80390af211341fb800309d2117c12189e28073033c4398017105a21540b38039100d059e18987d90c8a21b40a6c3130fb2004400388a5010204042368a1d10a9033e00b8cab01630554538408d819e0cca00bc01700df1a0c439401786261f64003881b002d004618987d9103600443418873000e005e17688548023005c008806e802f21b442a806f0fe224d404687bf0472201c18987d90166003c3d182b5016205340b389af105a113401b801682cf0204655810080df01bc05fc20d0f4501be04687bf0fe20ad40378155011e059a037c0bf06261f643f8808d0f7e175c40380b110e6001c059881b105a35e450d860f0c26095c32f83c1054e21b40c5829706c616041d48a3b00dd0a9e18987d9000e337442a40bf86261f644398007103602040aa810108da190c42a408d817e196405f80b906261f6418a881b0d0621cc4f9829910da05e466a856119f209dc138851504ae09642cb827f01190a6618a83130fb21a0c4f9887310362154176864485270c4c2ae87d8851b1584547428783da164213ec4770a0d09be2a9858a84bf0c5415e88c50f4909762a8855307fa162c2ff424f82c60332118c59303f5071e22281c6845f18ac4528cb30342014c6ba82df02e6148c5e380648047008c09780d4844f17340f485da8283192c3148a290a56368416d40058ac2003c00241078112261c5c1865b13b102a64cf850b130d00860d0855b03a222fc60c86e90dba1b0412e8599001e0c8c4ae8107028200841f980a8834b12545b6413d848615c2028c17304ae09c200bcce7002e0152023c0b30a56089c4418497027a084c290816f008e22341ea877d00a206942e1422782962b4c059852b042a148407889830f01075e12381d70ab900362ad81a10c5e01745f581cf039a08c40068c8d0e15083642a800f017d07ae0f481fa83a7143c06081d283b30c5412a827883a70f2c6c2840c83970fd424841bf81da)) (q (ReplayFast.packedGroup 6 0x260c67f81e902e208c2084c337039e25ba01ac035021107b612182b106650426427880102b60bfc435831317ae1f4a029c29912dd00d601a803d0f3a014c0aa82ff10d60c4c3e9808f0202121424581ed07661ee455c81090fd507b6242848b076607b40f7405385ba0c5415383130fa6004c40a819700a61faa11ac80118120bfc43583130fa60c0419c8243048a08d43dc82e502120b52180c32701a90bfe25d88010626001425d88010176027a17dc32d00ca266a17cc4e5057217f20e8c3a503a2045608a8614801b003401742f58c9611c424b82de85e316ec017806a85df098c07042ed84c60384170896f132d0b9e0cc847c85cb1ca40758054823b047438f42a182ae01520e3c1c705410b8e0d4821e85c3074c35740e183ca03820c1c183114d00ce2ad81a107f60b841b280330a710b86398873918321b8c21942df8a56102a07dc13b039603ea166c1110415095e30e851308ba13b4216806b04ad06ce007809a835f0f345554163832216dc5f940fb80d6061c10440e5835e07c419d40e183d20b3204bc26503620bd46a1408d8bae1fbc4508081057a00dc072801f10ba112c070809713f6065407d406f90d602ec402808d02c609c4182898704aa01bc3d04163900a20640bb82430366095412c87ef0d76175c15880d105e606c439c83330166058a0d9c80502e220ac16f88528167090c0b8882b016615e40ee81950366051c19982dd05fa24ac3f741b3832a20ac45488d103661fbc2768539003e0d9216fc24301ee1e8415e85a4811b21ac05d880510a6254c66e87a10102175c15e81530fde090c04642d584ca1faa045c03d01150ae62d082b8841b044409a820c84cf04b413342bf837e0ce215cc3cd090a0eca154c5bb001e02ec3c3855700d50a7e3de802f0fdd072e0e781cb00a90a7602d812d04190a2e09681af04150a1e2b6838a843304344024039900a233401c40c7818e2014246866c818f1fd406387c30ada0fdc10c8a2908da2be40a48159057109be30084e50292295a01dc56d0075031e137878d050e20040bc80c704ed09be3f9826f100a0a2c13784dc853303ac07e428b85da026a143c3b50b2614342b08179150509be1378487091e18f4596426f86522e6c400856102f22c1c541426d832e2ae2133c197041109760cb800684af124c10640e78112039c4ec423f84e2095c23e423d832e1342014c0650ef21384014422f86c20dac43c87fc845b052402a422b82b21214272419b8222066c3fe421f8b42178210dc1ad0411086602d806b0bed084e33884c0842319c42b340078d22001a106c689000d082e346800684131a2c00341fd8d1e001a0fbc4b5000d07c6233800683cb0c2c00341d3861a001a0e7c303000d072e1808006838f0c3c00341c38622001a0dfc2f9000d06be17f8006835b174400341a98b92001a0cbc309000d061e34d800683071a4c00341678d2e001a09dc5bf000d04d631f8006825b19040034123977e132203bc62900ed046e31b812c822b0ba429240ff88f6127a077c5a90235037e19f835081af101423740d185e6037a016c6090059032e12683e4818f00f410d40bb886200d205bc0ef0069026e01a87fa8107004c659407b895e001a01ec00f0069004e1338013007a01a601a800f000a0df201ec01304ce02e403d8adb032200f40478007010601a203dc07b02a2004c0e186ce81070014246407b8172004c0df808300f62ad2041c013010603b43674083837e004c05c82cf00f7225c06b80068027020c03d82d50136004c244409b811e0fb450a80ff01d606b402a408380f606fc1d881ed1aaa03ac262407b85aa04ea034c1bf0e1d00960008012800b00040028013806a003c3d0808f00260cbc2184013811e06fc00380690105001612980010fae00d40078789037e023c2a083ad0eba00f400380690e6e040456481ed0989000601a800f08ee000430380b30c520a2c1c6800713ca106c0408347126e099454a8309053a00942968013078a1192000c655006a003c00082d50f12023c04d875d00f6001422b808f0eba06b4041c7370106040203dc477071e01ec3e9409b80020b5401a8477093e1f4c00784d90f1100160008035001e0b543c4808f08ee2efc0f380050eba02dc102809b0e6e040205bc435037e0f5c0f284cf064621041f18229000e01a439b8a9f00a9026e00082d5006a003c3c4808f0caa0814041c7370eba03e402a8a5701da072c54f4005806a003c3c4808f037e0b7418c8d95156a133c2658b2307c604543ae8005040a0b9416f873700aa001c3e08101126e0f240128a9f03e2004a002c1e500ae01540f48c04800300d40008477177e0bb2000c03508ee19843268bbf190e1bd451b83bf03ce020c00087c1185e0b7c1ce83d701960792000c035001e1e2400087a5006a11dc5df8c870cc2193437a8a37077e001413d408388ee198464386f5146e183c326833f077e0c8418f82150106003c09a822b05da1e9410887c081070a3c1048134806b020c0fb803481071f3404187e5006a173c429809b016d02962cf81fc8107029401a8083000e0c5406881f70612099432080bb011e031a068c243024600d406885ab1545048e0418007006a13f42ce85c9050d03465cf8083000e0c241ac409b814a00d4407809b045d031e16384d0817706441848d95156a) (q (ReplayFast.packedGroup 6 0x278400240a7869a035c6018475014d001e0038075969e229a003c0070366000c03a87a10002001c498802480eb001c0008003006a009403a85930302330a03ac09b00ea157c23b802512621e3c565864f0c9a0a1c08d80ff025501d604d8477004a070403a878f01fe036c25e838f050e046c095c057025e129c26741279b5a026a03ac09b004a11dc15d8daa800f00040018035100a01d400341198cb6195c08c4123950603a45424075800600d400081c10136090c01187c3030201d42a881930aa6157c3ed813b00d61fd43178095045e0a042a240758382026c12180230f86060423b87f314fe01d2003c78d000e026a05fc0bf0ff9001e0e0880508ee001c0c088c502270f7c0894007900a090c3e180d502a2051402a81ad028a054402a812f100a11dc09581e50c3a2bcc003411181721f6c1628c3316661f0a079c135041100060c18000806702e40db4001800206cc0914001822200cc3c38003024e1ea400087bc806700cc0918111000600d4079813113aa06da098c025000503ce096812f013611dc00082610ac22efc26784cb07c6124c13e819704ba09b416783470416177407980ed079e0eca095c151013d00ce0888003024600cc0128127036d00ce0918111025e00d404d800308ee00142b080ff177e0e3c26783e3024e05fc16282a9050e18bc13e8dab00ae09241a68593094e04c42fd81a5150e00cc2b6412782a20a1a091c23900050446001811102370a1c1248095035d044600180e5804a08e2070c1f1039d020e09a82cc8007000c0f8808301c207f40d6824e81c307c40fb896f0b11012615981610091020e0df8002809303944b781f7051500e60df82ec801f091c4ed40038072026c0078003006a0124088811b0076020c02d813d03020984156812b024622a402a813107fa0384236848109c9046e01a80030072012402d8449022202b40af858e8093016c04d800f009200ec2a38083025a18b4121813d0302098415681930c46046c09884370af20fdc09385ff0b7606d209ec00f0f1e1e24009864308e611ec0b28cf904d608fa041c09b001e00ec3c7878b01fe020c3c481810382090c14381590476080c098859301b5020e009808302ca33e4693826a809301240aa809f0c3a086c0478a7b00a9027e170809e8257070c55e4123825a048a056c111026a0834112820a807302b401c41238362071a089c7f501c30d341bf40ad80b602b2067c06b0d8902b600180350486033c07087f50af20fdc09e85ff057202b2070c09b038206043f98a7f01b70d342af8c03094211ec05340cf8486026c32a87c303ea02c43c683830fea15e41fb813d0bfe02b62d085b3035a2cb403d822b045a1392010c1790931000e010800300e7062c3c34021800600d403980210135027e070805480770df43d04021801e0df40db80210076033c3c4403b82f202b2010c00f00b61e3c236848509160ae41d981a9041a151c4dd834d02620fdc01d821f0bfa07dc114829d03fa05fc16e802080e7027c01a80730f86026c067805b08da121424582b9076606a410687fd13760d343fa83f70bc207dc0e981fc80e7201400180730f19033e57c814902b20a6203ac12b0cc501ce01a856102f2041c04d400380e6000c04f87bc800701cc0aa80cf0136043402d87d700ea11341fb84e9000612240fb82e280eb024c086803500ea05c414182af02461fba03ac10d10562c6403a40cf806a01cc01c801302f2043442980db019e20aa06dc1790ac20a4a039c09b02aa01cc226805b07ee000c27481f700f6122c15c83b303521782039c0730f5608c401a86550f5a157c1a680ff0942029c2c985950296036c3d589130f4a334c4a28cd0814f0d342af851b0a262f9427884f704461bcc0bd40738462055402d8073089a0fdc2748003057207dc52b85e1035a2b14120407380e6024c053817105060abc089803502461f7c4dc807482470bc402d826300ea08d42bd83fd049217fa053c073006a029c089c59301b7016c1318075046a15ec1fe82490c01029e4b3807580d6016c131863d046a053425b407380b600d42b0815500e616542cb80a7022605e4288850902ea1f143e38409043a048c4f6807508da195c30b84130222036a089c05b015a1f1c3e08b1903e502b6009827104ee0a3420c8942814f165c2ca862f014e05e4288850902ea1f143e380e3029e195c09140a78ac20bc4142805b01061f1c1a680a70a2e04ec10d84eb041a06e4056407380b600d4039811302f21f1c3e089b903e701ac133411392ce01ac13387c10fbe1dc40f9407380b600d42b0862f05e225dc5c082a702f21f1c089834d137208345f2851301fe087409d814d0f9e13ac03982571a590a9e04188e90f8d0a661778054850f098c11ac2ef05c20152118c7a902aa00d411887c30136016c11a844d07ee275427480030fb60ae40fb82f10bc108d604987f5069a1ea42b087f302aa102420d846d020104ae63a865d071e0d3c327812a846305542634225844a074c02a421b83ca086a07dc187050e03ea0e7c24307b500d60e78313000a00d2075c0ed01d6124402a81e91531073e4008035109e073c17f886b0626045c3e941af820203e407681af092107be0a9833314fa25ba0e7c801030e00d417f886b1002213c23b83130fa608d40a98157028e1e746ee896f00aa) (ReplayFast.packedGroup 6 0x10245d3821c803b010c00080bb006a00543f9851d012a03fc00e87f51866164c1a3817d018e1ff416b80790e31007600e812501c502ce02180010176005401a809502b202cc2c985b30b422aa41d9807101da1f0c131890a8167120411b81fe812b00d400a8001008614740e080bb0fe62014054848d02221f0c49a80950165010e02180a7814e0002038c56118de10645c1404382b6005401a8043021a091c2f8835d00ba06ec0bc83fd042e01c441580d9163213a441e84888087056c01a80150ac2000431480bb0076043440c80a9048e17c402180a30b1206ec13c82dd00ae0d7c3098dbf0592025407c40a9815200d202ec5ef0fad010e0ad82f31572122402182ab00a60cca00ac0010182017405d80bf0f861ea401a824301aa04bc0aa84810a3a02241c187f50af227bc00a89350f8605fc16083951141030600080bb043202fe00080bf014f056c31480a6817f056c02e80350146043412385f10f7a0a5c01d8089018202fc08281bb04760a8a060c089021a105c4d6885d0546111c1fb857909d20b4c4f140bf821a20642c983c1019620ac2af834d1616107c0bb8405080e08ca021c15b0fae010c3588b8881671204080405d8002017405d89e10f510176000862902b60174053c2470be20ce416e872b142e16ec24982f907fa06ea02ec62500ba1ef203cc0010c521ccc1db8078814704343eb40798806000431480350e661acc1b384f104b606640518c5080df00d42b080010c5200744cd809903a101b6000803504aa18a4276855300ee01b423884790cb6259c074851302ee037c67785bd013226d4697406d84aa000432580350c5213b430b8aa9071e165c17a82df0296309c03e82070cf20a4202fc0370f66001c04d82bd048e19540a980cd03dd00de01b800708ee00043258035017600e4036834d143a2efc02f406d800202ec0038037007200d423b8bbf02820002027c2f5009d00e608b8000806f001c23b80010c9600d405d87a90fe6090c01c851d00461f0c01b834d1462017e06b804f9b42094201bc181000202ec12180390a3a195410987f3006a1fd401b87db0c460ab40c98437024e013c2c9846103f61634108403788ee00043148035155200dc07f85930b2a04e417a821508c20a942dd872a807311dc01a80390f86234c0c08112807311dc000864b006a035401c87f50baa2b2c0b8859303d61cda01cc12f00021954109803788ee000455484cf0b260f8c30f400780be000405d8007006e00e425d83310fad00e612188050b622a8a003c0010176001c01bc7bd09761ea2003c001006a02ec1218007006e0dcc2af834d01ae251401c845510ee01b413c82b1023a0ca43d080790112254c3f188e10ac62c2c03f80a7080221741b780f10c8e16f421d84930a3d01b60008035100a14742d8832901120b4201cc035069a01e42c980390bae09e201cc80500da0ca448289ba806f001c00080bb048618a401a8037007202fc04482790562034c43b807f150e04742768553065201bc053850b04ea185c0bb80b3080e1e52053c0010ca2075201cc243000220143fa851d0b620ca4044846100721d0201bc0370bae364201bc001006a20143fa87db00da16c419480370af20ad424d84610dd6078c2dd8553032a09a428f4007848600d400381a302e229fc03cc0350abe25dc053400784aa00d400080bb0c52001c43b80bf011203dc09988a100fe2a1c0bb82d9089e01e438c84ef029e334205fc2530f4100e633785b502e216340fd40078002007c05d8039000e0af406040398002007c12180cf057a0a1412180db006e15e405f8395066a0ca401c40db8bd220aa067c0350aa613b40008629017620143fa87fd0b620ca401b8579089611842dd82070a6e0d840ca835703bd0336475808f035d02be0c480af111a1bf40d58bfa819316ec33c84210a9901762f882b7039d00262a981a100ba0022051c6170cee0a3a050c0930f2d025e04b8af4811b0004314873f08fa104404c83aa809718a412a801100950116000801f10ba020440c80b90c5200d42b080bb0346021c2f6802710560a6c20d844b069e0b9c34a4039800200d40d1808d1055000e17480448003000c0008187007101ae1a6827c803303240618019014202640e286ca8007000c00081870146051c0ab8055035a099c12380b9019d000e0008003030e091c081400380d6000c0e08001062a03343c482c304ca027c12281570711033600081870002054c000812b019901ae000806b0f2e054c3d981bf15b9033e0df818701b60a5430e8157013d028e0c38247057d01ae00180010146061c03540a381461e243c38243021e055c06d861d013d028e18a844304bd01ae067810304861e1a001c001000601ac0518287012a09140ab81ae819f040c0a98108814700040b3803880d700040018035023e061c42987d710320c5403587a1014602a60bc80a881471f5c3d088530f7a090c08182b10146046c06785930209028e3eb87ef04aa214c3d080891032028c14a812f028e055c0618055014206b4079885c81470b740d381ca80d702e426a87bd02f200fc2b081a30fde20ac051806b048e03ea095c1bf0001047e25d8000823701ac3de882b049a03ea081c335067a055c0e540db830e06fc10d83390416047c15040bf927a040a003c0bf0fe9000600380010006)))) (q (q (ReplayFast.packedGroup 6 0xd43d284770ab22aa43e287c1005e06842e085bd006a18c432584770a560a6c02c83e10041000601b8017003a045c17989651572000201bc079002d007600e803680a700d43e3804d0f9d00de25d8035002e02e4037863100320c542ec87cd10a6208440787e50f66299c0d0802f003619e417582e90b7a11c423c80591a720a2200bc06f006a0b0c31880190bb2005c0ec88ef006e20ac3f787a1053e1ef400885c114ce35d40d080650cf20ffc1d340378586005c01a863103b223bc18a8279048e002401a80190bb218c401b833300a60b74475846d14ce1cac4958a1700ae2aa43d685c10b7a14cc1a18b04802f00d400c83150f4a1f043e38789005e068409985bb0b820e9c12380770c2a005c199406f848601ac0374085806a0206004806b03f6167c0ee407f97ae1eca00cc009003e006203ec6210e0d00060008ba480f30bcc55c896500022c8a03bc035037a055c0a38af511d625bc048401d85e6259455c8b9f0003099449a800105c9001608680050cd20ca43e14019803a017c00c40539812014c199832b01f901c602e849c80df0024101406d825e0554254851c801f17c40074045890a122c591404389f21f0a009c013016d000e12a8629011204cc4508b0302e6000c174835e806b00240228043006900060b180008007000c17d406b830a000202fc191000101760c78000809f0274000404b80061552023c2010001011627d80008087150c00040398496000201acc9f0001009e08580008043000c13d401f8ae6000200ec35b000100662948000802b13f4000400d91720002004c5ad0001001e2ba80008007140c000c0070136001c40784bb000e214c0108035062a001c00187b3007233ec00040038012000a000c001006a1584006817908e2005409140098012008200ac00d023200d2004c0b905620bcc04b81ec800300d4000800d0c962aa41c78597008d000e01c800710a600843f2801d000600d42a984ed0f66090c05c800d000204cc00f884b0c9618a412a806d0c2e01dc1b9840101ba0dbc22a80150012020405a88a10f0605c40768583040500560068035000e04bc0a38157006e01542c98205097a03a400c4003800e1f9400e87b300060cc43e64003800e00843f2801d0f66090c4298003004e0052001c0070f6600d400687e500020954099801f1096192c314808104e609d40bb804308e211e432d80030abe14144108617008a0ba405781390186026403e86b50785011600086290e56032450b40038102001c3f282550002003400f884b0b5e18a401a80b900060dcc046845509de185c20080b511c60d841748d67015d000e0068001008a02640618779018a04e40014045800e00d41ec8cef0a25010e00083a11551007600e8039800e02f200ec0350ac2001c4298021001a00040bc8cfb003a012c01b84ff0b2611c40914037828e055c4b781ff00a9008600387970bae12ec00380210f2d009e0a3815700aa23ac11340218042017c0064021800e1e5c00387e502a6001c00e87cd0142005200ec03502f222840408015848e0026080800d035e03ac07c40078012005400080bb0fe600340038037003a02a41bd87c2803b00dc00a80010176002440285b10fe618a401a800d000e158428e89d50f8605e41948039004219bc01385ed0b6a0a6c20d857d003900de00a80010176002401a800d000e0704088851d006e0f743e14037800202ec004800d0fb600d400a8007038204443f9803713b9002600a8009103210fc5df400989760024000800d002a001c05d80430f4202a43eb8261055600541238035001a001c2b081c105e60344199815701de13b421c8dbe808700541238009006a0034003856102a60acc1998a4b042e20ac27387d70126375c080817108da236a004c4bb001100de000800d003e18a401a8015000e02ec396808705b21c6436f80430d65002600080bb04f2011400a8001017600340038629006a02a43eb81330ac2007c42e803700fe2c0c0378115001220ac2b6804f0b360732027c195033a0e9422883ef09d6053a01bc015000202ec006800701521f5c04084a3010a003400a8007000218a401a81330ac202ec01384ff006d011600a87a100ba054c00a8001017609e43148035001a001c2b0817903b227742f6804509de33ca021c19904b610ca01cc259010e09d200ec34f03ce1ec411f4015803a070432a80010176003411c8015003a003423b8035000218a45df85611552165c2ca864b0cc202ec073806b009d00560068039002900de08a82da803b00dc0064015801a000431480350c9611dc2958bbf0cc22aa42cb859501760b5c0068477000202ec38d871d04421bbc24b8d1902de04fa006c00d013618940538852801b0004038800d02aa010c01a8015017600740388001001a055405d8a910086000405d87c3001a024c03880350c9618a400a86db02aa1fcc03c8af909161214596863d163223c43fa8347031a1c9203cc5610a121444204821d0392107a038c00d02aa010c00080bb100a1234538400d800202ec0218035002a0254059800d003b2aa4236807115f21f0a006c0350002005405d80430fe614742b0809501fe01e405985930a22041c3e1800d0fb62be4245848507662ae41838128801b00d400080150176010c3f9851d012a03fc03c8511069a003400e40798ac2) (ReplayFast.packedGroup 5 0x7d40aa810080230004072400f8012001c1218003006a01ac01580a503bd0036000809a801700d40d082f10041000e1898001006a002c0348025007a00ec04d8043004e1e3c001864308e611ec0378787058e014413f864d0cbe012c017816d006a04b411e400b800200d400180750f1a026c00587a9036e08e4007805b0f8607d4044800d041e26a40cd812f01aa078412480ac801b016c004801f07ee013c13781f714ad002e000878d0136070400380390486002c1a387c30112108c2368067036e008c0084003801a000c007c00100e100364f08002801701f40064003800200d428e809b0116010c044800f04320044039855b000605ac00c820f13520d8c0308016800700d4000809b0116010c28e800f0432022400880730ab60b1c00182650c8e002c00b8019041d005e0008035011226a45f0806d028603540cf835280230004004821900d6090c06a81fb03d21202007c00f000219540088041002d004600082ca8007000428e809b0086000c007c253001d000e000803501361474021808902fe095404587f3058209d4001801b00e600bc0d0855b14ce00442e082eb005202ac1fc80628037001c12180848007000404d87f30caa039400180178486008a007c0330003000402e80091b4d0006000801b001e005c0f88048802f0004007801b002e07c400c82a3005a0074018810d0fdd00c601a81a1005e16ec010820d021a217200ec10d0f79005e000800f003600dc0df8017006200d40f8858912de07dc0fe85bb005e007200ac035005e16ec0fe807b03ee00242f083fd07e201541d9801508d100de01a81f100321f1c3e0802d0f4a068401781bf0b76020c01087ce805b0af40704021806a1564315836306aa00b4147816905ba18440ae81fc8037000400d800f0042028c12385f10c4a058401b81370fdd00de07a80348043003c00d8001004100c60b081370061008601a864b0c5600dc01a83150be2091c010858903b2291413c4037806a17c40048247007e16243e088eb05ee179c01740218be2091c0108588806315743f24021801217c416e82fd0c06292a00dc001001e1894010806f0f7a01bc0b0801a801f091c00085f102b601bc2c482f3001d008603787a4803b054c00dc31500fd005e01a824300d60af40a98add039600c40ed859f03f1000600081bf030e00241238339025e2bd40d685fd0c0a07f2000c4bb006a007400080170032006c15981d7105601341d7885c803700d400b80190042176401b87bd006a1fbc05c8631062a054c090801a806f0c542214021806a0af4003824d0101005e3eb80190f8e02e418a806f002e0acc1d78052802f)) (q (ReplayFast.packedGroup 2 0x17c0008003001a003c00880170032006c00e800b0f821fbc3ee8a47003d002e01a805b002a0b7453382f100b61f1c005820d0f9d0076006800300221e9400e87ab1226007e0aa81210c85006e000803500b61f0c3d487db0cca005200bc003001e004400b80138026055453880470089005e00180010022) (q (ReplayFast.packedGroup 1 0x14006800b000e004402f800f001209941018249013d003e001805f00250036000800b000e00440fa80b10005001e00180070701002e0008009000a) (ReplayFast.packedGroup 0 0x1898001011e000a000c0010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h3 h14 h22 h28 h44 h58 h60 h64 h66 h78 h81 h86 h93 h94 h106 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u86 (R u78 (R u66 Z290 66) 78) 86)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4073,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R u86 (R Z1127 u70 70) 86) u94 94),Z2064,(R u120 Z2911 120)⟩,⟨Z440,(R (R Z1339 u94 94) u122 122),(R Z2354 u14 14),(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R u78 (R Z704 u70 70) 78) u94 94),Z1588,(R (R Z2537 u81 81) u97 97),Z3505⟩,⟨(R u86 Z901 86),(R (R Z1839 u44 44) u164 164),(R u37 Z2706 37),Z3854⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z4105 u106 106),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R u71 Z1172 71),(R (R Z2142 u58 58) u170 170),(R u121 Z2943 121)⟩,⟨Z503,Z1389,Z2394,(R u120 Z3305 120)⟩,⟨(R u71 Z742 71),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z3609⟩,⟨Z926,(R u37 Z1876 37),(R u120 (R u86 Z2783 86) 120),Z3958⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4123,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u86 Z1220 86),Z2220,(R u121 Z3038 121)⟩,⟨Z557,(R Z1443 u124 124),Z2435,Z3352⟩,⟨(R Z780 u14 14),(R u37 (R u1 Z1672 1) 37),Z2627,Z3666⟩,⟨Z970,(R u37 Z1913 37),Z2824,Z4017⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4147,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1265 121),(R u101 Z2307 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z596,Z1559,Z2483,Z3427⟩,⟨Z803,Z1765,(R u60 Z2662 60),Z3752⟩,⟨Z1020,(R u101 (R u71 Z2000 71) 101),(R u120 Z2889 120),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4079,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R u7 Z1135 7),(R u57 Z2076 57),(R u57 Z2922 57)⟩,⟨Z456,Z1355,Z2369,(R Z3258 u125 125)⟩,⟨(R u7 Z713 7),(R u93 Z1592 93),Z2548,Z3545⟩,⟨Z905,Z1845,(R u101 Z2729 101),Z3942⟩⟩,⟨⟨⟨(R u66 Z180 66),Z4109,(R u66 Z180 66),(R u66 Z180 66)⟩,Z1182,Z2188,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z515 u3 3),Z1393,Z2406,Z3317⟩,⟨(R u71 Z749 71),Z1639,(R Z2593 u122 122),Z3632⟩,⟨(R Z938 u3 3),(R u37 (R Z1888 u5 5) 37),(R u120 Z2790 120),Z3984⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4131,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u120 (R u86 Z1224 86) 120),Z2256,(R Z3050 u124 124)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u93 Z1487 93),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3384⟩,⟨(R u78 Z788 78),Z1723,Z2643,Z3690⟩,⟨Z982,(R u101 Z1936 101),(R u120 Z2834 120),Z4023⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4153,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1293,(R u101 Z2320 101),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1571,Z2487,Z3470⟩,⟨(R u1 Z819 1),(R Z1791 u3 3),Z2676,Z3757⟩,⟨(R u93 (R u86 Z1051 86) 93),Z2029,(R u120 Z2896 120),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4087,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R u7 Z1148 7),(R (R (R Z2112 u73 73) u97 97) u106 106),(R u57 Z2926 57)⟩,⟨(R u78 Z478 78),(R (R Z1364 u28 28) u155 155),(R Z2376 u106 106),(R Z3263 u125 125)⟩,⟨(R u7 Z722 7),Z1598,Z2560,Z3550⟩,⟨(R u86 (R u66 Z909 66) 86),Z1865,(R Z2748 u125 125),Z3948⟩⟩,⟨⟨⟨Z184,(R Z4115 u106 106),Z184,Z184⟩,(R (R Z1206 u22 22) u56 56),(R (R Z2195 u44 44) u171 171),(R u57 Z3010 57)⟩,⟨Z529,Z1425,Z2414,Z3321⟩,⟨Z764,Z1651,Z2607,Z3644⟩,⟨Z948,(R u101 Z1901 101),(R u120 (R u86 Z2794 86) 120),Z3989⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4135 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u120 Z1228 120),(R (R Z2272 u106 106) u124 124),(R u57 Z3116 57)⟩,⟨Z582,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2463,Z3390⟩,⟨(R u78 Z795 78),(R Z1734 u2 2),Z2647,Z3701⟩,⟨(R (R Z995 u28 28) u148 148),Z1958,(R u120 Z2841 120),Z4027⟩⟩,⟨⟨⟨(R Z386 u70 70),Z4161,(R Z386 u70 70),(R Z386 u70 70)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2332,Z3211⟩,⟨(R u78 Z679 78),(R Z1579 u29 29),(R u57 Z2497 57),Z3475⟩,⟨Z864,(R (R Z1817 u67 67) u97 97),Z2683,Z3816⟩,⟨(R u86 Z1103 86),(R u120 Z2051 120),(R u120 Z2902 120),Z4049⟩⟩⟩,⟨⟨⟨⟨Z159,Z4099,Z159,Z159⟩,(R u71 Z1165 71),Z2135,(R u121 Z2936 121)⟩,⟨Z496,Z1377,Z2386,(R u120 Z3298 120)⟩,⟨(R u71 Z733 71),Z1609,(R (R Z2566 u58 58) u178 178),Z3601⟩,⟨Z919,Z1869,(R (R Z2776 u22 22) u56 56),Z3952⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4119,(R Z192 u67 67),(R Z192 u67 67)⟩,Z1213,Z2214,(R u57 Z3014 57)⟩,⟨Z546,Z1432,Z2424,Z3325⟩,⟨Z776,(R Z1656 u94 94),(R Z2618 u179 179),Z3651⟩,⟨(R (R Z964 u67 67) u81 81),(R u37 Z1907 37),(R u86 Z2799 86),Z3993⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4141,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1245 57),(R u37 Z2278 37),Z3167⟩,⟨Z592,(R (R (R Z1524 u14 14) u22 22) u29 29),Z2473,Z3417⟩,⟨(R u78 Z799 78),(R u66 Z1751 66),(R u60 Z2655 60),Z3745⟩,⟨Z1016,(R u37 (R u7 Z1974 7) 37),Z2858,Z4033⟩⟩,⟨⟨(R u1 Z398 1),Z1328,Z2343,Z3231⟩,⟨(R (R u78 (R Z699 u70 70) 78) u94 94),(R u93 Z1583 93),Z2511,Z3495⟩,⟨Z879,Z1825,(R u120 Z2692 120),Z3822⟩,⟨(R (R u86 (R Z1123 u70 70) 86) u94 94),Z2055,(R u120 Z2907 120),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4074,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R u86 (R Z1128 u70 70) 86) u94 94),(R u57 Z2067 57),(R u57 Z2919 57)⟩,⟨Z443,(R (R Z1340 u94 94) u122 122),Z2358,(R (R Z3236 u64 64) u191 191)⟩,⟨Z705,Z1589,Z2541,Z3506⟩,⟨(R u86 (R u66 Z902 66) 86),(R (R Z1842 u44 44) u164 164),(R u37 Z2710 37),Z3866⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4106,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u71 Z1174 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨Z509,Z1390,Z2398,Z3306⟩,⟨(R u71 Z745 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2590,Z3610⟩,⟨Z928,(R u37 Z1879 37),Z2784,Z3959⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4128,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u120 (R u86 Z1221 86) 120),Z2221,(R u121 Z3039 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1444 u124 124),Z2437,Z3353⟩,⟨(R Z782 u14 14),(R u37 (R u1 Z1677 1) 37),Z2639,Z3668⟩,⟨Z971,(R u101 Z1932 101),(R Z2829 u56 56),Z4019⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4148,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 (R u93 Z1268 93) 121),(R u101 Z2311 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z597,Z1560,Z2484,Z3430⟩,⟨Z804,Z1773,Z2663,Z3753⟩,⟨Z1021,Z2011,(R u120 Z2890 120),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4081,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R u7 Z1137 7),(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨(R (R Z461 u2 2) u14 14),Z1358,(R u78 Z2370 78),(R Z3259 u125 125)⟩,⟨(R u7 Z714 7),(R u93 Z1594 93),Z2551,Z3546⟩,⟨(R u66 Z906 66),Z1852,(R u101 Z2736 101),Z3943⟩⟩,⟨⟨⟨(R u66 Z181 66),Z4112,(R u66 Z181 66),(R u66 Z181 66)⟩,Z1187,(R (R Z2191 u44 44) u171 171),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z519 u3 3),Z1421,Z2408,Z3318⟩,⟨(R u71 Z751 71),Z1641,Z2594,Z3633⟩,⟨(R Z940 u3 3),(R u101 Z1889 101),(R u120 Z2791 120),Z3985⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4132 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1225,Z2258,(R u57 Z3106 57)⟩,⟨Z579,(R u93 Z1490 93),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3385⟩,⟨Z790,Z1724,Z2644,Z3691⟩,⟨(R (R Z991 u28 28) u148 148),(R u101 Z1937 101),(R u120 Z2836 120),Z4024⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4156,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1294,(R Z2325 u125 125),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨(R u93 (R u78 Z628 78) 93),Z1572,Z2488,Z3471⟩,⟨(R u1 Z821 1),Z1799,Z2677,Z3767⟩,⟨(R u86 Z1053 86),(R Z2034 u56 56),(R u120 Z2897 120),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u70 70),Z4089,(R (R u66 Z87 66) u70 70),(R (R u66 Z87 66) u70 70)⟩,(R u7 Z1149 7),Z2122,(R u57 Z2927 57)⟩,⟨(R u66 Z480 66),(R (R Z1365 u28 28) u155 155),Z2382,(R u120 Z3292 120)⟩,⟨(R u7 Z723 7),Z1604,(R (R Z2562 u58 58) u178 178),Z3555⟩,⟨(R u66 Z910 66),Z1866,Z2753,Z3949⟩⟩,⟨⟨⟨Z185,Z4116,Z185,Z185⟩,(R u86 Z1209 86),Z2198,(R u57 Z3011 57)⟩,⟨Z538,Z1426,Z2415,Z3322⟩,⟨Z765,(R Z1653 u94 94),Z2613,Z3645⟩,⟨Z950,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u120 (R u86 Z2795 86) 120),(R Z3990 u106 106)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4138 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1235,(R (R Z2273 u106 106) u124 124),(R u57 Z3117 57)⟩,⟨Z588,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2464,Z3412⟩,⟨(R u78 Z796 78),(R Z1735 u2 2),(R u60 Z2649 60),Z3703⟩,⟨(R (R Z996 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),Z2843,Z4028⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4167,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2335,Z3225⟩,⟨(R u78 Z682 78),(R u93 Z1580 93),(R u57 Z2499 57),Z3488⟩,⟨Z866,Z1818,(R u120 Z2685 120),Z3818⟩,⟨(R u86 Z1106 86),Z2052,(R u120 Z2903 120),Z4065⟩⟩⟩,⟨⟨⟨⟨Z160,Z4101,Z160,Z160⟩,(R u71 Z1167 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨Z497,Z1378,Z2388,(R u120 Z3299 120)⟩,⟨(R u71 Z736 71),Z1614,(R (R Z2567 u58 58) u178 178),Z3602⟩,⟨Z921,Z1870,(R (R Z2777 u22 22) u56 56),Z3953⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4120,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u120 Z1215 120),Z2217,(R u57 Z3015 57)⟩,⟨Z547,Z1434,Z2427,Z3327⟩,⟨Z777,Z1657,(R Z2619 u179 179),Z3661⟩,⟨(R (R Z966 u67 67) u81 81),(R u37 Z1908 37),Z2806,Z3994⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4142,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1250 57),(R u37 Z2281 37),Z3178⟩,⟨Z593,(R (R (R Z1525 u14 14) u22 22) u29 29),Z2474,Z3422⟩,⟨(R u78 Z800 78),(R u66 Z1754 66),(R u60 Z2656 60),Z3746⟩,⟨Z1017,(R u101 (R u71 Z1988 71) 101),(R u120 Z2886 120),Z4035⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z1336 u94 94) u122 122),Z2346,(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R u78 Z701 78) u94 94),Z1584,(R u121 Z2516 121),Z3500⟩,⟨(R (R Z885 u2 2) u22 22),Z1828,(R Z2697 u124 124),Z3823⟩,⟨(R (R u86 Z1124 86) u94 94),(R u120 Z2056 120),(R u120 Z2908 120),(R Z4070 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4077,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1129,(R u57 Z2070 57),(R u57 Z2920 57)⟩,⟨Z444,Z1341,(R u78 Z2359 78),Z3254⟩,⟨(R u7 Z707 7),(R u93 Z1590 93),Z2545,Z3519⟩,⟨(R u86 Z903 86),(R (R Z1843 u44 44) u164 164),(R u37 Z2712 37),Z3868⟩⟩,⟨⟨⟨(R u66 Z178 66),Z4107,(R u66 Z178 66),(R u66 Z178 66)⟩,(R u71 Z1175 71),Z2170,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z512,Z1391,Z2401,(R u120 Z3310 120)⟩,⟨(R u71 Z746 71),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2591 u122 122),Z3612⟩,⟨Z932,(R u37 Z1880 37),(R u86 Z2786 86),Z3981⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4129,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u86 Z1222 86),Z2222,(R u121 Z3040 121)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1445 u124 124),Z2439,Z3359⟩,⟨(R u78 Z785 78),(R u37 (R u1 Z1678 1) 37),Z2641,Z3670⟩,⟨Z973,(R u101 Z1933 101),(R Z2830 u56 56),Z4020⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4151,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 (R u93 Z1274 93) 121),(R u101 Z2313 101),Z3198⟩,⟨Z598,Z1562,Z2485,Z3449⟩,⟨Z809,(R Z1787 u3 3),(R u60 Z2667 60),Z3754⟩,⟨Z1022,Z2022,(R u120 Z2892 120),(R Z4041 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4082,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R u7 Z1139 7),Z2086,(R u57 Z2924 57)⟩,⟨(R (R Z462 u2 2) u14 14),(R (R Z1362 u28 28) u155 155),(R u78 Z2371 78),(R Z3260 u125 125)⟩,⟨(R u7 Z716 7),(R u93 Z1595 93),Z2553,Z3547⟩,⟨(R u86 (R u66 Z907 66) 86),Z1858,(R u101 Z2742 101),Z3945⟩⟩,⟨⟨⟨(R u66 Z182 66),Z4113,(R u66 Z182 66),(R u66 Z182 66)⟩,Z1199,(R (R Z2193 u44 44) u171 171),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z525,Z1422,Z2409,Z3319⟩,⟨Z754,Z1642,Z2600,Z3635⟩,⟨(R Z942 u3 3),(R u101 Z1892 101),(R u120 (R u86 Z2792 86) 120),Z3987⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4133 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u120 Z1226 120),Z2267,(R u57 Z3110 57)⟩,⟨Z580,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3386⟩,⟨Z791,Z1726,Z2645,Z3694⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 Z1939 101),(R u120 Z2837 120),(R Z4025 u106 106)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4157,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1296,Z2329,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R u93 (R u78 Z635 78) 93),(R Z1574 u29 29),(R u57 Z2490 57),Z3472⟩,⟨(R u1 Z825 1),(R (R Z1813 u67 67) u97 97),(R u120 Z2679 120),Z3810⟩,⟨(R u93 (R u86 Z1058 86) 93),(R Z2035 u56 56),(R u120 Z2899 120),Z4045⟩⟩⟩,⟨⟨⟨⟨Z141,Z4091,Z141,Z141⟩,(R u71 Z1161 71),Z2124,(R u57 Z2928 57)⟩,⟨(R u78 (R u66 Z483 66) 78),(R (R Z1366 u28 28) u155 155),Z2383,Z3293⟩,⟨(R u7 Z725 7),Z1606,(R (R Z2563 u58 58) u178 178),Z3598⟩,⟨Z917,Z1867,Z2758,Z3950⟩⟩,⟨⟨⟨Z186,Z4117,Z186,Z186⟩,(R u86 Z1210 86),Z2201,(R u57 Z3012 57)⟩,⟨(R (R Z540 u67 67) u73 73),Z1428,Z2418,Z3323⟩,⟨Z768,(R Z1654 u94 94),(R Z2615 u179 179),Z3647⟩,⟨Z952,Z1905,(R u86 Z2797 86),Z3991⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4139 u106 106),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u57 Z1239 57),(R (R Z2275 u106 106) u124 124),Z3158⟩,⟨Z589,Z1513,Z2465,Z3413⟩,⟨(R u78 Z797 78),(R Z1737 u2 2),Z2650,Z3742⟩,⟨Z1001,(R u37 (R u7 Z1971 7) 37),Z2845,Z4029⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2340,Z3226⟩,⟨(R u78 Z685 78),(R u93 Z1581 93),(R u57 Z2503 57),Z3489⟩,⟨Z868,Z1819,(R u120 Z2686 120),Z3820⟩,⟨(R u86 Z1109 86),(R u120 Z2053 120),(R u120 Z2904 120),Z4067⟩⟩⟩,⟨⟨⟨⟨Z161,Z4103,Z161,Z161⟩,(R u71 Z1169 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨Z499,Z1384,Z2389,Z3300⟩,⟨(R u71 Z739 71),Z1620,Z2586,Z3603⟩,⟨Z922,(R u37 Z1873 37),(R u120 Z2780 120),Z3954⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4121,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u120 Z1217 120),Z2218,(R u121 Z3036 121)⟩,⟨Z548,Z1437,Z2430,Z3328⟩,⟨Z778,(R Z1658 u94 94),(R Z2620 u179 179),Z3663⟩,⟨(R (R Z967 u67 67) u81 81),(R u37 Z1910 37),Z2817,Z3997⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4145,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1251 57),(R u37 Z2287 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z594,Z1553,Z2480,Z3424⟩,⟨Z801,(R u66 Z1757 66),Z2657,Z3749⟩,⟨Z1018,(R u101 (R u71 Z1997 71) 101),(R u120 Z2887 120),Z4036⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z1337 u94 94) u122 122),(R Z2351 u14 14),(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R u78 (R Z702 u70 70) 78) u94 94),Z1585,(R u121 Z2519 121),Z3501⟩,⟨(R (R Z887 u2 2) u22 22),Z1831,Z2700,Z3824⟩,⟨(R u86 (R Z1125 u70 70) 86),(R u120 Z2057 120),(R u120 Z2909 120),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4078,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R u7 Z1132 7),(R u57 Z2074 57),(R u57 Z2921 57)⟩,⟨Z450,Z1353,(R u78 Z2365 78),Z3255⟩,⟨(R u7 Z710 7),(R u93 Z1591 93),Z2547,Z3524⟩,⟨(R u66 Z904 66),(R (R Z1844 u44 44) u164 164),(R u37 Z2714 37),Z3940⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4108,(R u66 Z179 66),(R u66 Z179 66)⟩,Z1177,Z2185,Z2999⟩,⟨(R Z514 u3 3),Z1392,Z2404,(R Z3313 u124 124)⟩,⟨(R u71 Z748 71),Z1637,(R Z2592 u122 122),Z3613⟩,⟨Z935,(R u37 Z1885 37),(R u86 Z2788 86),Z3982⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4130,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u120 (R u86 Z1223 86) 120),Z2254,(R u121 Z3041 121)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1446 u124 124),Z2444,Z3382⟩,⟨(R u78 Z787 78),Z1712,Z2642,Z3689⟩,⟨Z976,(R u101 Z1934 101),(R u120 Z2833 120),Z4022⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4152,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1288,(R u101 Z2317 101),(R (R Z3205 u122 122) u125 125)⟩,⟨Z599,Z1563,Z2486,Z3469⟩,⟨(R u1 Z814 1),(R Z1788 u3 3),(R u120 Z2674 120),Z3756⟩,⟨(R (R (R Z1047 u5 5) u22 22) u29 29),Z2026,(R u120 Z2894 120),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z4085 u106 106),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R u7 Z1146 7),(R u121 Z2102 121),(R u57 Z2925 57)⟩,⟨(R u78 (R u66 Z477 66) 78),(R (R Z1363 u28 28) u155 155),(R u78 Z2375 78),(R Z3261 u125 125)⟩,⟨(R u7 Z720 7),Z1597,Z2557,Z3548⟩,⟨(R u86 Z908 86),Z1861,(R u101 Z2745 101),Z3946⟩⟩,⟨⟨⟨(R u66 Z183 66),(R Z4114 u106 106),(R u66 Z183 66),(R u66 Z183 66)⟩,(R (R Z1205 u22 22) u56 56),(R (R Z2194 u44 44) u171 171),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z526,Z1423,Z2411,Z3320⟩,⟨Z758,Z1650,Z2606,Z3641⟩,⟨(R Z943 u3 3),(R u101 Z1895 101),(R u120 Z2793 120),Z3988⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4134 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u120 Z1227 120),(R (R Z2270 u106 106) u124 124),(R u57 Z3111 57)⟩,⟨Z581,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3388⟩,⟨Z794,Z1729,Z2646,Z3696⟩,⟨(R (R Z994 u28 28) u148 148),(R Z1957 u70 70),(R u120 Z2839 120),Z4026⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4160,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1305,Z2330,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u93 Z641 93),(R Z1577 u29 29),(R u57 Z2493 57),Z3473⟩,⟨(R Z833 u145 145),(R (R Z1814 u67 67) u97 97),(R u120 Z2680 120),Z3813⟩,⟨(R u93 Z1064 93),(R u120 Z2049 120),(R u120 Z2900 120),Z4048⟩⟩⟩,⟨⟨⟨⟨Z158,Z4093,Z158,Z158⟩,(R u71 Z1163 71),Z2126,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z493,Z1373,Z2385,Z3294⟩,⟨(R Z728 u143 143),Z1608,(R (R Z2565 u58 58) u178 178),Z3599⟩,⟨Z918,Z1868,Z2770,(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z187,Z4118,Z187,Z187⟩,(R u120 (R u86 Z1212 86) 120),Z2203,(R u57 Z3013 57)⟩,⟨(R (R Z541 u67 67) u73 73),Z1431,Z2420,Z3324⟩,⟨Z775,(R Z1655 u94 94),(R Z2616 u179 179),Z3649⟩,⟨Z961,(R u37 Z1906 37),(R u86 Z2798 86),Z3992⟩⟩,⟨⟨⟨Z334,Z4140,Z334,Z334⟩,(R u57 Z1244 57),Z2276,Z3166⟩,⟨Z591,(R (R (R Z1521 u14 14) u22 22) u29 29),Z2471,Z3415⟩,⟨(R u78 Z798 78),Z1750,Z2651,Z3743⟩,⟨Z1004,(R u37 (R u7 Z1973 7) 37),Z2850,Z4032⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2341,Z3227⟩,⟨(R u78 Z691 78),(R u93 Z1582 93),(R u57 Z2506 57),Z3491⟩,⟨Z873,Z1822,Z2689,Z3821⟩,⟨(R u86 Z1115 86),(R u120 Z2054 120),(R u120 Z2906 120),Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4104,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R u71 Z1171 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨Z500,Z1388,Z2392,(R u120 Z3304 120)⟩,⟨(R u71 Z740 71),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2588 u122 122),Z3604⟩,⟨Z924,(R u37 Z1875 37),(R u120 Z2781 120),Z3955⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4122,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u86 Z1219 86),Z2219,(R u121 Z3037 121)⟩,⟨Z551,(R Z1442 u124 124),Z2432,Z3351⟩,⟨(R Z779 u14 14),(R u37 (R u1 Z1666 1) 37),Z2626,Z3665⟩,⟨(R (R Z969 u67 67) u81 81),(R u37 Z1911 37),Z2821,Z3998⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4146,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1256 u29 29),(R u101 Z2304 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z595,Z1558,Z2482,Z3425⟩,⟨Z802,(R (R Z1759 u97 97) u106 106),(R u60 Z2661 60),Z3750⟩,⟨Z1019,(R u101 (R u71 Z1999 71) 101),(R u120 Z2888 120),Z4038⟩⟩,⟨⟨(R Z410 u137 137),(R Z1338 u122 122),(R Z2353 u14 14),(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R u78 (R Z703 u70 70) 78) u94 94),Z1586,(R u121 Z2525 121),Z3503⟩,⟨(R (R Z889 u2 2) u22 22),Z1837,(R u37 Z2703 37),Z3825⟩,⟨(R (R u86 (R Z1126 u70 70) 86) u94 94),Z2059,(R u120 Z2910 120),Z4072⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
