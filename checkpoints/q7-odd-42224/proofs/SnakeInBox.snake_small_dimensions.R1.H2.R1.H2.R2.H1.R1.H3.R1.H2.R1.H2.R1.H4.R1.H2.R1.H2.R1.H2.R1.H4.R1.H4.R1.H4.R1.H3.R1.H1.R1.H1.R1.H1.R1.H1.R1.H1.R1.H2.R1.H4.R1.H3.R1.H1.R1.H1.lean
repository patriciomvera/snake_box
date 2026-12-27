import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s2469048 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362787926) (lf 155653) (lf 155653)) (lf 12282290339) (lf 1794243) (lf 17248936173)) (node (lf 1216014783430770704) (lf 16040583343) (lf 51682885550102) (lf 140754468946156)) (node (lf 17593863946260) (lf 16845725851) (lf 9371954918370892693662) (lf 3309863)) (node (lf 53328528744465) (lf 869299194305052832) (lf 57731273498697) (lf 15033491552))) (node (node (node (lf 2483200005) (lf 13423370312) (lf 2483200005) (lf 2483200005)) (lf 127555161342116) (lf 13758931085) (lf 1153051262549885104)) (node (lf 5436088337) (lf 1450157) (lf 15101272217) (lf 9445881521099734106302)) (node (lf 14698127515) (lf 16980091037) (lf 1153045214564909264) (lf 3162443)) (node (lf 106113677861009) (lf 125907840344261) (lf 7315742763) (lf 125354526933016))) (node (node (node (lf 1188963496839159812) (lf 139651399532616) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 26941055082509) (lf 14027432137) (lf 1859763)) (node (lf 5570207763) (lf 12282388643) (lf 68725987057755) (lf 3162371)) (node (lf 846764701413228684) (lf 1432213954964602910) (lf 15504007331) (lf 3244381)) (node (lf 11476967587) (lf 1646665) (lf 59930162339885) (lf 138548935098396))) (node (node (node (lf 9887797121271134789636) (lf 138552827412566) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288719399) (lf 1728659) (lf 16980599019)) (node (lf 1252017190694215698) (lf 105015642841255) (lf 69825364451415) (lf 3211535)) (node (lf 12819095707) (lf 140200551833759) (lf 1892455) (lf 3309935)) (node (lf 99517413499043) (lf 8560226109437932765320) (lf 139104127590573) (lf 105565196386356)))) (node (node (node (node (lf 1335429) (lf 16912924796) (lf 1335429) (lf 1335429)) (lf 15503646887) (lf 5436448837) (lf 17248936113)) (node (lf 1302663) (lf 35737416605713) (lf 8191327264458147414166) (lf 140754468831420)) (node (lf 119307817394327) (lf 1126004373065121946) (lf 53332690051105) (lf 3244337)) (node (lf 88521357631641) (lf 1153027620231053472) (lf 128108608659657) (lf 17046757502))) (node (node (node (lf 13221568645) (lf 15033983072) (lf 13221568645) (lf 13221568645)) (lf 127555161325704) (lf 647239) (lf 811091)) (node (lf 10805715085) (lf 12953460881) (lf 1794139) (lf 9408965512754617893054)) (node (lf 14698111123) (lf 106115557073053) (lf 9445746397715736690848) (lf 3293515)) (node (lf 7084274890716363292816) (lf 15369609413) (lf 16040960235) (lf 94568469331996))) (node (node (node (lf 110510650499205) (lf 15034081376) (lf 110510650499205) (lf 110510650499205)) (lf 486415151055273996) (lf 14027432081) (lf 17114783959)) (node (lf 12013723795) (lf 1482805) (lf 53332555702301) (lf 3252619)) (node (lf 2214846487) (lf 17114341567) (lf 59930162520101) (lf 3244383)) (node (lf 1351717) (lf 468418346611163204) (lf 16980484331) (lf 105564659515436))) (node (node (node (lf 112710479126669) (lf 138553498501216) (lf 112710479126669) (lf 112710479126669)) (lf 4228243495) (lf 14564352197) (lf 17114816731)) (node (lf 118207768879251) (lf 855784546461073558) (lf 105785658228184424664121374) (lf 3326223)) (node (lf 14966841503) (lf 35738289045536) (lf 495453140528185382) (lf 3219847)) (node (lf 11611185285) (lf 647245) (lf 1957999) (lf 13893009460)))) (node (node (node (node (lf 1335443) (lf 12885549120) (lf 1335443) (lf 1335443)) (lf 11208532105) (lf 6241755205) (lf 17248886993)) (node (lf 927837191354318982) (lf 11879702701) (lf 9076798001593970114710) (lf 69827176546398)) (node (lf 118757524684936) (lf 12953559213) (lf 53332488618016) (lf 3244351)) (node (lf 123705863954585) (lf 1728707) (lf 15638257865) (lf 12215058456))) (node (node (node (lf 882795696314450053) (lf 17047249022) (lf 882795696314450053) (lf 882795696314450053)) (lf 11611234467) (lf 1695943) (lf 2056439)) (node (lf 14026940553) (lf 1466419) (lf 6376087635) (lf 17249067233)) (node (lf 144131132739452940) (lf 139100905971885) (lf 7181475939) (lf 3342673)) (node (lf 1335331) (lf 1630279) (lf 15772442795) (lf 13087506460))) (node (node (node (lf 10268844169) (lf 15436734566) (lf 10268844169) (lf 10268844169)) (lf 130304812884133) (lf 15101206673) (lf 16577650871)) (node (lf 29139004465171) (lf 29140413874196) (lf 12839492372788972978204) (lf 3350935)) (node (lf 4228112407) (lf 140200686117039) (lf 486444291670442020) (lf 3178861)) (node (lf 29140078338053) (lf 468418346611146760) (lf 139104127639725) (lf 13892943916))) (node (node (node (lf 112711552966797) (lf 139653278580836) (lf 112711552966797) (lf 112711552966797)) (lf 11879702695) (lf 1720516) (lf 2072701)) (node (lf 118209782145171) (lf 1107989974220062870) (lf 123710025195679) (lf 3227927)) (node (lf 35736342749209) (lf 4362469408) (lf 9076870068535266394310) (lf 12080701492)) (node (lf 15369281669) (lf 876635) (lf 13503584176538449985582) (lf 126455917625396)))) (node (node (node (node (lf 1089541) (lf 125357211287616) (lf 1089541) (lf 1089541)) (lf 11879620745) (lf 3984911095072614285324) (lf 1153052362330144944)) (node (lf 2214731785) (lf 1450159) (lf 123709622509769) (lf 141304358985967)) (node (lf 87421711769747) (lf 12685058205) (lf 123710025113761) (lf 3178821)) (node (lf 123705863938201) (lf 55530236715013) (lf 1908937) (lf 10201194520))) (node (node (node (lf 1630343) (lf 123158724870216) (lf 1630343) (lf 1630343)) (lf 1053937981860438178) (lf 53331750395977) (lf 2056419)) (node (lf 7674638256168252833928) (lf 1482931) (lf 14967070875) (lf 17249050817)) (node (lf 103914654638235) (lf 1564735) (lf 15504023779) (lf 3277139)) (node (lf 3422871587) (lf 127008023060679) (lf 59930565189677) (lf 117658213859356))) (node (node (node (lf 7379382255801213173892) (lf 17047347326) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707655931444491223180) (lf 5839151123) (lf 8389615707)) (node (lf 10182728842672787832836) (lf 12617949362) (lf 53332690034719) (lf 3326217)) (node (lf 10805829783) (lf 17114325175) (lf 1062977070778040484) (lf 3162479)) (node (lf 10773348923200854310916) (lf 119311039013061) (lf 16980484301) (lf 126455380754476))) (node (node (lf 647185) (lf 12819226795) (lf 52232641372183) (lf 8389607516)) (node (lf 18143619768341) (lf 16845873323) (lf 140202699612375) (lf 3178785)) (node (lf 35736342732817) (lf 141300197744801) (lf 9076870068535266164902) (lf 13422878792)) (node (lf 8412526040113556504708) (lf 1794253) (lf 16040911023) (lf 1597622))))) (node (node (node (node (node (lf 141839281831940) (lf 15033876576) (lf 141839281831940) (lf 141839281831940)) (lf 15503515811) (lf 1925315) (lf 16040960209)) (node (lf 1302673) (lf 8781505959783715651750) (lf 122610110881991) (lf 1153060609606910140)) (node (lf 17593863946248) (lf 855787295240175770) (lf 9371950412022486253726) (lf 3326247)) (node (lf 53330676293657) (lf 1153027620231151792) (lf 7047274569) (lf 15301927012))) (node (node (node (lf 4630683653) (lf 1597519) (lf 4630683653) (lf 4630683653)) (lf 1044931881714614408) (lf 1062963875027648652) (lf 1007715)) (node (lf 5436219409) (lf 106114751766673) (lf 14564270233) (lf 9445881521099733975230)) (node (lf 10671579283) (lf 106115557138605) (lf 1013431976446263456) (lf 3195211)) (node (lf 123705863905425) (lf 15369576645) (lf 7449960547) (lf 126454038577176))) (node (node (node (lf 1188989885118226436) (lf 14362001487) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 59926672416805) (lf 114912724066449) (lf 1728691)) (node (lf 3422740499) (lf 12282388627) (lf 53332555816989) (lf 3187075)) (node (lf 103364630364300) (lf 12953575607) (lf 15772442787) (lf 3277149)) (node (lf 11476983971) (lf 44535120453701) (lf 68726792233005) (lf 139648446742556))) (node (node (node (lf 86321394720901) (lf 139652339056726) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 14698602707) (lf 16980599003)) (node (lf 1252047977422446610) (lf 100617327796375) (lf 52232909938719) (lf 3244303)) (node (lf 14966579355) (lf 9371810785588483047582) (lf 495453140528414790) (lf 3342703)) (node (lf 125905692565667) (lf 8560262138234951729288) (lf 130307497500845) (lf 13087703092)))) (node (node (node (node (lf 1597573) (lf 17047142526) (lf 1597573) (lf 1597573)) (lf 127005875298467) (lf 6241787981) (lf 17248919785)) (node (lf 1433759) (lf 1369129474381430828) (lf 9076798002144061571222) (lf 2089087)) (node (lf 119307280507017) (lf 1126003272882405530) (lf 53332622934096) (lf 3309873)) (node (lf 106113677910173) (lf 1153027620096835744) (lf 15638257893) (lf 85772107743256))) (node (node (node (lf 11074117765) (lf 15302418532) (lf 11074117765) (lf 11074117765)) (lf 1342130966160039970) (lf 778319) (lf 811059)) (node (lf 14026940557) (lf 1581233) (lf 6376104027) (lf 17249067261)) (node (lf 981871590655615122) (lf 139101174472877) (lf 1153045214162190496) (lf 3342667)) (node (lf 8264866511433774596240) (lf 13758931077) (lf 15906726059) (lf 98966515908636))) (node (node (node (lf 10268778629) (lf 15301640271) (lf 10268778629) (lf 10268778629)) (lf 97318390292645) (lf 15101206729) (lf 17114783927)) (node (lf 945853788618670227) (lf 29140480991253) (lf 68725987057693) (lf 3285391)) (node (lf 4228128799) (lf 106115691372719) (lf 486445941139456068) (lf 3277151)) (node (lf 29140078338083) (lf 360328107062231048) (lf 15906726061) (lf 13087637548))) (node (node (node (lf 112711552868493) (lf 139653010145376) (lf 112711552868493) (lf 112711552868493)) (lf 7449468967) (lf 14497235140) (lf 2089211)) (node (lf 100615985504407) (lf 1107989974220161190) (lf 105785658223678075989245982) (lf 3178773)) (node (lf 8191210140627843104918) (lf 4362584112) (lf 495452590436827174) (lf 10201653272)) (node (lf 15369347237) (lf 745549) (lf 69826438324327) (lf 117659824472116)))) (node (node (node (node (lf 1597587) (lf 13893107776) (lf 1597587) (lf 1597587)) (lf 15637733541) (lf 7315497029) (lf 17248886961)) (node (lf 1187857) (lf 106114751783085) (lf 15101272279) (lf 69827176546366)) (node (lf 972865490711134344) (lf 12953559197) (lf 141302345490649) (lf 3277119)) (node (lf 123708011454623) (lf 1859779) (lf 15638241481) (lf 105563317338136))) (node (node (node (lf 1122439) (lf 13422420040) (lf 1122439) (lf 1122439)) (lf 15772000427) (lf 1827023) (lf 2023651)) (node (lf 11879587985) (lf 3557187619) (lf 8255168603) (lf 17249067201)) (node (lf 414348759850500116) (lf 139100905971869) (lf 6778806307) (lf 3162451)) (node (lf 2617548835) (lf 56630687899719) (lf 9224444023324234498218) (lf 109961632350236))) (node (node (node (lf 110511187435657) (lf 16912449615) (lf 110511187435657) (lf 110511187435657)) (lf 130303739076749) (lf 8265082710607389065360) (lf 2056315)) (node (lf 29139004497941) (lf 29140413874196) (lf 1826911) (lf 3178761)) (node (lf 6375596055) (lf 140200686117023) (lf 486445941139210276) (lf 3244397)) (node (lf 55528894341157) (lf 114912455614661) (lf 16980484325) (lf 117659287601196))) (node (node (node (lf 918820095555379332) (lf 138553901154406) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819243183) (lf 1769668) (lf 68727732019293)) (node (lf 118209782210711) (lf 9076653868811560468630) (lf 140202833862871) (lf 3277079)) (node (lf 53330676293663) (lf 106115691421873) (lf 9076870068535266394278) (lf 1491079)) (node (lf 99517413499013) (lf 1486246157188972620) (lf 16040943847) (lf 138550545711156)))) (node (node (node (node (lf 1409359877) (lf 126456722931776) (lf 1409359877) (lf 1409359877)) (lf 15637815461) (lf 14027432133) (lf 1071986469257216176)) (node (lf 3288473609) (lf 12953460911) (lf 123709622509721) (lf 141304358756543)) (node (lf 10671595675) (lf 16980091061) (lf 141302345490593) (lf 3227973)) (node (lf 106113677893777) (lf 1459208065542299652) (lf 1925227) (lf 13892780056))) (node (node (node (lf 1122313) (lf 125357748158536) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 53331750363153) (lf 2056403)) (node (lf 1204243) (lf 12148170915) (lf 14698569883) (lf 141304224555201)) (node (lf 846764701413228684) (lf 69823350956079) (lf 15772459235) (lf 3293523)) (node (lf 3422904355) (lf 7896134315035445444742) (lf 68726792478765) (lf 123155772080156))) (node (node (node (lf 42334217805837) (lf 123159664394326) (lf 42334217805837) (lf 42334217805837)) (lf 8707709976289488486540) (lf 1522266157846519826) (lf 8523833451)) (node (lf 1237015) (lf 12148162724) (lf 69825498701911) (lf 3178765)) (node (lf 12819112095) (lf 17114325167) (lf 1044961022799544484) (lf 3211631)) (node (lf 11611185315) (lf 128107668906181) (lf 16980484269) (lf 138550008840236))) (node (node (lf 385055) (lf 16040452267) (lf 51682885648454) (lf 68727664902236)) (node (lf 13745439023113) (lf 12819194011) (lf 140202699612319) (lf 3178789)) (node (lf 53328528777233) (lf 106115557105825) (lf 9076870067985174806694) (lf 1105999)) (node (lf 1368103) (lf 1925325) (lf 17114718383) (lf 13423263816))))) (node (node (node (node (node (lf 1106053) (lf 15302312036) (lf 1106053) (lf 1106053)) (lf 12282355879) (lf 1925339) (lf 17248936169)) (node (lf 1433745) (lf 1450033) (lf 122609976533143) (lf 140754468946108)) (node (lf 17593863929864) (lf 1126004373065187498) (lf 1843297) (lf 3195179)) (node (lf 53330676293649) (lf 1153027620231151776) (lf 7047258185) (lf 15436144742))) (node (node (node (lf 4630814725) (lf 1695939) (lf 4630814725) (lf 4630814725)) (lf 127554490237064) (lf 1695823) (lf 1007699)) (node (lf 2951695242168969035784) (lf 12953460909) (lf 123709622395033) (lf 9445881521099197104318)) (node (lf 120407194820755) (lf 106115557138589) (lf 1153045214564909216) (lf 3244363)) (node (lf 123708011454617) (lf 13490495621) (lf 8255299691) (lf 138548666662936))) (node (node (node (lf 84122371432581) (lf 14362992726) (lf 84122371432581) (lf 84122371432581)) (lf 216197523944275980) (lf 15101206733) (lf 1126035161941164210)) (node (lf 5570224147) (lf 1466531) (lf 68725718605853) (lf 3195139)) (node (lf 103364831715468) (lf 12953575599) (lf 8634112179769926238370) (lf 3342685)) (node (lf 15235113123) (lf 40136939708425) (lf 13429720636300764741676) (lf 98967589650476))) (node (node (node (lf 95117487743109) (lf 125359358771296) (lf 95117487743109) (lf 95117487743109)) (lf 7449485359) (lf 14430134419) (lf 2072827)) (node (lf 87421443301523) (lf 105015642742935) (lf 69825364418591) (lf 3260687)) (node (lf 12819095703) (lf 1581121) (lf 495453140528414758) (lf 3252619)) (node (lf 125906229436579) (lf 8560262142083443769480) (lf 139104127393965) (lf 109963242962996)))) (node (node (node (node (lf 1204359) (lf 13087801408) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 7315529805) (lf 17248919761)) (node (lf 1695903) (lf 1369121227842879504) (lf 9076770979996205891734) (lf 69827243663423)) (node (lf 87971199107208) (lf 1126004372394033306) (lf 53332622934048) (lf 3326257)) (node (lf 123705863954589) (lf 1614019) (lf 15638257865) (lf 94568200896536))) (node (node (node (lf 13221601413) (lf 15436636262) (lf 13221601413) (lf 13221601413)) (lf 96218878664867) (lf 909391) (lf 679987)) (node (lf 10805715081) (lf 1450129) (lf 6241869907) (lf 141304359002337)) (node (lf 1286173) (lf 139101174472861) (lf 1859683) (lf 3178833)) (node (lf 8265006124671624773776) (lf 15369543813) (lf 16846282987) (lf 12215091228))) (node (node (node (lf 110511187370117) (lf 15302516836) (lf 110511187370117) (lf 110511187370117)) (lf 130303739125925) (lf 123709085524113) (lf 16577781975)) (node (lf 15944596496403) (lf 3557179428) (lf 68725718491165) (lf 3293443)) (node (lf 6375612447) (lf 106115691372703) (lf 486445941139456036) (lf 3318163)) (node (lf 55528357404707) (lf 468414498119122952) (lf 139104127639781) (lf 109962706092076))) (node (node (node (lf 95118293049477) (lf 126459138850916) (lf 95118293049477) (lf 95118293049477)) (lf 7449600047) (lf 1769682) (lf 2056427)) (node (lf 118209782161559) (lf 1107989974220161174) (lf 123710025195735) (lf 3227925)) (node (lf 1318945) (lf 4362584096) (lf 131407143526599) (lf 10470088732)) (node (lf 12148056197) (lf 745551) (lf 69826438291503) (lf 123157382692916)))) (node (node (node (node (lf 1597603) (lf 117660629778496) (lf 1597603) (lf 1597603)) (lf 11879637129) (lf 7315628109) (lf 15638077617)) (node (lf 2214731789) (lf 11879702701) (lf 14564384969) (lf 69827176415294)) (node (lf 118757994471560) (lf 16980123837) (lf 123710025179297) (lf 3326271)) (node (lf 88521223381137) (lf 1613893) (lf 1908965) (lf 13087473688))) (node (node (node (lf 1237127) (lf 13893173320) (lf 1237127) (lf 1237127)) (lf 11745452195) (lf 1958095) (lf 2023635)) (node (lf 14027071633) (lf 3557187603) (lf 14967070931) (lf 141304358772929)) (node (lf 414348759850500108) (lf 139100905906333) (lf 7181492323) (lf 3195219)) (node (lf 6644080675) (lf 1468220762757857351) (lf 1941613) (lf 10469629980))) (node (node (node (lf 13490069641) (lf 16913129596) (lf 13490069641) (lf 13490069641)) (lf 6936768500368374268044) (lf 1728595) (lf 8523849851)) (node (lf 29138736029701) (lf 3557064724) (lf 53332690034775) (lf 3211529)) (node (lf 6375858207) (lf 12819292335) (lf 130307497681093) (lf 3309933)) (node (lf 55528357404677) (lf 119310502125765) (lf 15906676941) (lf 123156845821996))) (node (node (node (lf 918828891648401540) (lf 139653412798566) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 1761367) (lf 68727664902236)) (node (lf 7895918115861830975622) (lf 12819341467) (lf 123710025162911) (lf 3326231)) (node (lf 35736342732825) (lf 141300197744829) (lf 8781695141208057757862) (lf 12886007872)) (node (lf 125905692565637) (lf 1695949) (lf 17114718443) (lf 139650057355316)))) (node (node (node (node (lf 2483101701) (lf 138551351017536) (lf 2483101701) (lf 2483101701)) (lf 15637717129) (lf 15906513101) (lf 1153052362329948336)) (node (lf 5435957257) (lf 12953460909) (lf 119311441666201) (lf 140203773386943)) (node (lf 10537361555) (lf 12684992669) (lf 123709622460577) (lf 3211591)) (node (lf 123705863938193) (lf 1459221259950268420) (lf 7449976939) (lf 117657945423896))) (node (node (node (lf 40133852209157) (lf 126457259802696) (lf 40133852209157) (lf 40133852209157)) (lf 26941055131685) (lf 12396576851988690042896) (lf 2056371)) (node (lf 1543675923) (lf 12148170899) (lf 16846119067) (lf 17248821441)) (node (lf 87971467575436) (lf 69823350956063) (lf 15369789603) (lf 3178845)) (node (lf 3615787041520735256611) (lf 8486430125394151096454) (lf 68726792429645) (lf 125354795368476))) (node (node (node (lf 9887797112474236461060) (lf 125358687682646) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8707709976289488437388) (lf 1761491) (lf 8523833435)) (node (lf 47830433718291) (lf 103366241173668) (lf 53332690001951) (lf 3244301)) (node (lf 14966595743) (lf 17114325151) (lf 1062975421309026468) (lf 3244399)) (node (lf 12148056227) (lf 8560262142083443769540) (lf 15906480301) (lf 139649520484396))) (node (node (lf 647199) (lf 12819226791) (lf 51682885648406) (lf 8389492828)) (node (lf 18143619768329) (lf 16845889691) (lf 8265145767599913156766) (lf 3211559)) (node (lf 53330676293661) (lf 141300197728433) (lf 1908841) (lf 1695879)) (node (lf 161631296610338) (lf 1794255) (lf 9372022478413690945710) (lf 1491023))))) (node (node (node (node (node (lf 1204357) (lf 15436529766) (lf 1204357) (lf 1204357)) (lf 15503581351) (lf 1053962173398220994) (lf 16040927409)) (node (lf 1695889) (lf 35737416622125) (lf 9076798002144061571270) (lf 139105000063164)) (node (lf 88520954929289) (lf 1126004373065187482) (lf 53332690051153) (lf 3178801)) (node (lf 87046200935750735069642768) (lf 9445602264933595480224) (lf 15638257893) (lf 16912539772))) (node (node (node (lf 11074084997) (lf 14362894422) (lf 11074084997) (lf 11074084997)) (lf 127555161342088) (lf 663631) (lf 1007667)) (node (lf 9731940489) (lf 11879686289) (lf 1008925627905540248) (lf 9445881518900173848766)) (node (lf 14698143899) (lf 139101174472885) (lf 1153045214564843680) (lf 3260747)) (node (lf 123708011454609) (lf 125907571875973) (lf 4501501009324950700074) (lf 139648178307096))) (node (node (node (lf 9731907717) (lf 15033172047) (lf 9731907717) (lf 9731907717)) (lf 486415151055323172) (lf 123709085556881) (lf 17114783975)) (node (lf 10403111059) (lf 1466515) (lf 68725987057741) (lf 3227907)) (node (lf 1302559) (lf 12953575583) (lf 1876069) (lf 3211615)) (node (lf 8338730055520019054755) (lf 44535120437257) (lf 15906726117) (lf 12215222316))) (node (node (node (lf 95118293082253) (lf 126458870415456) (lf 95118293082253) (lf 95118293082253)) (lf 4228243499) (lf 14698569875) (lf 17114816747)) (node (lf 100615582834835) (lf 135802505322647) (lf 105784551419033653416149022) (lf 3293455)) (node (lf 14966579351) (lf 35738356162593) (lf 468430992672604198) (lf 3187075)) (node (lf 12148121765) (lf 8560262142083443753096) (lf 9298226494919463764140) (lf 12080242740)))) (node (node (node (node (lf 1335431) (lf 109964048269376) (lf 1335431) (lf 1335431)) (lf 11879637157) (lf 5436448781) (lf 17248919729)) (node (lf 1695919) (lf 11215908654132681342992) (lf 9076798002144061472918) (lf 69826438225983)) (node (lf 118757994471574) (lf 12953559221) (lf 53332622835744) (lf 3211583)) (node (lf 106113677910169) (lf 1630403) (lf 1908967) (lf 98966247473176))) (node (node (node (lf 13221798021) (lf 16913031292) (lf 13221798021) (lf 13221798021)) (lf 11745468587) (lf 1712335) (lf 67076786634802)) (node (lf 11879456905) (lf 12953460881) (lf 8255152219) (lf 141304359002305)) (node (lf 51129505521685) (lf 103915996946589) (lf 6913040483) (lf 3211601)) (node (lf 8265006124671624741008) (lf 8412634141899923931268) (lf 16040943787) (lf 105563585773596))) (node (node (node (lf 13490004101) (lf 15435874383) (lf 13490004101) (lf 13490004101)) (lf 103915460010125) (lf 14027399313) (lf 16577781943)) (node (lf 29138736029715) (lf 3557179412) (lf 12839366271999406604316) (lf 3326211)) (node (lf 4228112411) (lf 140200686117047) (lf 468429893160960036) (lf 3342687)) (node (lf 55528894275619) (lf 468418346611163144) (lf 130307900350637) (lf 11543371820))) (node (node (node (lf 112711552835717) (lf 138553766936676) (lf 112711552835717) (lf 112711552835717)) (lf 11879702699) (lf 14497235140) (lf 2056411)) (node (lf 100615985488019) (lf 1107986125593821334) (lf 140202833862875) (lf 3211543)) (node (lf 53328528793629) (lf 35738289045536) (lf 131407143297191) (lf 11543830572)) (node (lf 15369412773) (lf 876623) (lf 13503516619794991923246) (lf 125356405981236)))) (node (node (node (node (lf 873787397950718084) (lf 123158187999296) (lf 873787397950718084) (lf 873787397950718084)) (lf 15637733513) (lf 7315496973) (lf 1153052362330144976)) (node (lf 5435957261) (lf 12953460911) (lf 14564384921) (lf 69826371108926)) (node (lf 1270064574955216914) (lf 12685058221) (lf 141302345490641) (lf 3350935)) (node (lf 106113677893785) (lf 55530505183301) (lf 15638241481) (lf 109961363914776))) (node (node (node (lf 1368199) (lf 117661166649416) (lf 1368199) (lf 1368199)) (lf 15771984035) (lf 1712209) (lf 2023603)) (node (lf 14027202705) (lf 12282405043) (lf 16846151899) (lf 17249050849)) (node (lf 88521223397517) (lf 9298023808193998979228) (lf 6913024035) (lf 3227987)) (node (lf 2886000675) (lf 1468229559387799623) (lf 68726792478821) (lf 13892812828))) (node (node (node (lf 13490135177) (lf 17046683727) (lf 13490135177) (lf 13490135177)) (lf 8707709976289488486564) (lf 6107619411) (lf 8389615723)) (node (lf 29139004465157) (lf 103366241173668) (lf 69825498701915) (lf 3227913)) (node (lf 10805829787) (lf 12819292319) (lf 1062977070778040516) (lf 3342701)) (node (lf 55528894275589) (lf 119311039013063) (lf 15906676909) (lf 125355869110316))) (node (node (node (lf 253969) (lf 139654889193596) (lf 253969) (lf 253969)) (lf 11745452199) (lf 52232641470487) (lf 8389607532)) (node (lf 1253401) (lf 16845889725) (lf 140202833862815) (lf 3277083)) (node (lf 53328528777241) (lf 141300197744817) (lf 9076843046387410583718) (lf 1597575)) (node (lf 125906229436549) (lf 1679555) (lf 17114718439) (lf 12886392896)))) (node (node (node (node (lf 4630585349) (lf 139650862661696) (lf 4630585349) (lf 4630585349)) (lf 96768164659336) (lf 15906480325) (lf 1153052362061512880)) (node (lf 3288604689) (lf 11879686289) (lf 15101272265) (lf 9445881521099734106334)) (node (lf 120407060603027) (lf 16980091053) (lf 141302345441441) (lf 3227975)) (node (lf 123708011454621) (lf 13758963909) (lf 7315742819) (lf 123155503644696))) (node (node (node (lf 40133852274697) (lf 138551887888456) (lf 40133852274697) (lf 40133852274697)) (lf 59926672416811) (lf 12396644407632502292496) (lf 1859795)) (node (lf 3422724115) (lf 1499315) (lf 1126021967331868826) (lf 1157564759124213952)) (node (lf 103364831715482) (lf 1432179870104141854) (lf 15772475619) (lf 3195229)) (node (lf 11208532131) (lf 8486466157489704943750) (lf 68726792429613) (lf 126454307012636))) (node (node (node (lf 9887797121270329483268) (lf 126458199326806) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 1794259) (lf 17114833147)) (node (lf 47830836387863) (lf 12617949348) (lf 69825498701855) (lf 3162383)) (node (lf 10671579287) (lf 140200551833775) (lf 1062977070777794724) (lf 3285391)) (node (lf 15369281699) (lf 7969930299079227113608) (lf 139104127590605) (lf 12215287860))) (node (node (lf 647215) (lf 16040452263) (lf 47834259308566) (lf 141304224653501)) (node (lf 18143619751945) (lf 12013887643) (lf 9371954918371161129118) (lf 3227943)) (node (lf 35736342700049) (lf 141300197630113) (lf 7047274597) (lf 14362402902)) (node (lf 11745419427) (lf 1925327) (lf 16040960233) (lf 1695926))))))
set_option maxRecDepth 524288 in
private def p2469048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29862fa86a094bf195433d4a5d806a00dc1744a5b8bae157a523c3130536291a52cc0510219295e31b830494ab16543104a538b2a2132528c4e509c2237214dc66b06920c4c14d86b311fe046c18183070c6e0b1450e86a08df3020436f87670df11d7e2eb81eb0abd123e219842f0a5112262448635091d1c4e38980808dcb1d7c3724309845e0c0e184863d060522ae22788aa949f019c09d4a4d8bba1872525c1e9045129261888a4786920e1a522c58d0bee187a521c16d070d250e17682eb01d6250a520c1c9147f16542af4a3d840a0baa51dc0db08f923262f488c894730d341a58090946f0c4c3d64a3586be0d840484a33876611fa353c05101711a9635386310d4928c62ca8a2f8b8e28b629d8558945710d4217861e9453164c2ab4a278caa19e2512c5391409288e1558388944325bc1674a1f8a7214ec2fe4a1d8b5e08e250dc1db0462095250cc231038d285e08e813e942b0ab402a82269427115c26a847a9423195434a4a0f80ce06540a24a0d8ece1b04001471b8eca1c6a505c057044d282606d847e8daf1d9436b4a07876211ea502c6470bee15c2501c6311403176434049ff891a123c23184fe93fb11c4239845d094d27ee26586788e571cac1f949f985720c5c16e49f78b6a1a1a4fac63508d527ce22e849508d927c621d83ce920b0bbc176827d120927be15c82da93db0ba410882da93d719b44d649e9856e0b6a4f3c2db0c8611ba4f2c32505bd278e31882ea93c314d429b889293bf0ecc2b348db8402236a149c2a305260242370c6e101012776297856293b70ccc16c49d9872a0f324ebc1d31225275621e80810e5a1d9c36f49d382fa0dc2198c331110927460f782d6939f161c2ac49cd83920b6a392c72507e5272e0ba836c939303b424649c7865a1a224e2c1eb0ab1270e07882ee938303b417649bf82da0dc2083c107043d26f610082ea8e4f1d0c365c3f30d961c9a4ddc07104b926e633d86230a9922e60c888b8936f03b417749b58b1608824d9c65512a526c62a689af8c4619da4d6c2bf06860c1a4d5c1a105520e224d4c30f11d9269e04083410e271b943af8712934b057405980908dd7000c06c86c10ece1baa4d1c3a908d5268622f8470933f0c9c342499d8a720e8c2c4855a933707c41d6855a933317cc29f8570932f13b42318486932b1af40d2852a932705b41b6499188be11aa4c7c299012126362e3853b0aad262e02683a507c526262fb82090ae524ae32f892a930f166431048ff855e23fa4c2c44f01211c8622885288d871b0c39083f2930714bc2a649818ed21b124bfc3bf0b220eea4bec30709721aa24bdc6550ced25e62ce85a30a9525de1e6809d079125d6297856492e717ec14c861e92e317ac348496f8c4e19e24b6c961012225ae08d8357060d2586117896092d30e8c2ab4967823a239a4b2c53d0ab1258e39183f292c30d54182495f856e0b624aec64b05d922561ad889492b708c4185495988ba11b24abc6650cd621da4aac2bf02360d5c48f490d868a24324a9c4db0d2925460ab893d860e0c2c0ad893c929f0a44048494d86421a122d0c35905d90926102835505d108ae12282490b4208aa4a5c63f08d925261a883530121251e11381bf045125161a182ec92870814048494180360b5249fc2a103d608a249ec279012124ee0ef8224927314e42ab49378ba6156249ac09b06e124ce0f38931854208a2497c41f0d0124b61048224925717dc35049298cbe1a02493c66b0619249632a89238b7e19da490c6330ab1247e176891d8c620c1a48dc3a30ab5246610082c105dd245e100821e922b0d3c32586a0922714bc2bf854e9223005c1c6838f07c5243e15b82d6921b0d1c0484903840a240c1a5890b8c6e0bc2484c20105820ba2483c273120b056c048490386960ba2480c297040a089a47fc297012123f61148227037e07e247dc1dd05ad23e622f846c91ef192424548f5877215da479c2a105561f22382c7690e0923c627884be91df079c3eb48ed85720b5a475c1ef0abd23a631f846a91cf1184065488190421de444046ad8d5a205a472c2ab0c31238e251811091c30aac30f48df82c604aa46ec08107e61b843b4872291b70bac177816501e923661ca846e91af18fc234855a91ab117424648d3857a0b62468c6650c89233e29c858b0ae5233626d850c919705d41b848c989a61a42463c45d091523162eb82a704ba02ac31048c388ba121a460c5b50ced22fe230846c917b07ec11048bb859a072411448b983460242448c34f112122de155818f071122d604080430dbe1d9c36946e980ce0972368c0810da21ba2459c595107522c6265850c915f1f3419487b2915b072416648ab80ce02e2454c1d30599229e0e1820c914b07ec11148a385420882450c193034e0242448c353055602440288890913f0ab40288226913b060c1b6489b83de0b6a44cc17d06d9225e2ca82ad045202c431046c98006020436287690dc11b1e00186c90d8d22561ae80909127000c1f986c70eca1c92448c227045206fc106488f850a0daa446c451055a187a367c0030da21b3a445c0b10445222615086188e0f020414686df0ece1c1a443c31f0d0522160f382d6910706740c68090910307740f6801690ff163c104822690fb070411c84038806005a43dc4c309aa143243cc3a308d5) (ReplayFast.packedGroup 6 0x27e2596c2b705d5251615f894496570ed438f872496531284593c64308d91136292852b09ee1132592c45708b2224a591c4370c352c8611b81c6963f0b04161838c8d931c9427186cc81bb037c06e86c8949b0a9c2248a4c963b0e8c474855a963713cc4614b198cda1ac41ac864b14c12c5e1528329070d2c5626d86908b47168c3174b1386721a92588c2650e452c3e3148566961b1634585c64f0a82082c2b94b098b3a25ea3aac5c507e61d52583c17f06e12c1643286b110e12c0e0da862e8e4f1c9c267495d869e2572580c4270856142a57fc7cf11b92bf642588dc95f7118c3224af98c961a8a568c38b15a20e1257bc17f0d99105e29e855c848f091c122841700b92bd632582b7069e0bb2579c855002a002c009879495e3134c34a4aef8ba61a0255bc5d3156d2bb62ec8aae956f21342ec801500162ada575c5d30fdd2ba60fd856495cf174c3de4ae58cc2198c559480d901a1f22571c15102012b8619383330f5d1aee35786bb10d51ab6356881e95bf0e441c9864495bb109c215850e95b71ae4355881e95b317843434ad79302038a56ac14b029a1a52569c42d08561a42568c34d11fd28a606d810087430e845144acf874216242ab4acd8cc217343434aaf90262aba555c00b15552b2e19d833d0d991b0e21e86c30e592ace3f48ab29593060c0ba87ba958f1ffc00a800b00261de2562c95310012b0e21d843915752b062978566957f0cac55ec5db0d112aee26b84df11b92ae63e885d9155b002c5564ab780261d9255ac7e90d121a142e485d90cc62ace00a801300161dba557c0150026002c3b8480d8d0a198c34485e50ba2204c557801510192ac615d8794955f1a1434486610cc617940054aad802600543a64aab802a004c3b34aa98e96139a553c31d00ce0952552c63b08d92a8e42386c895431144358852a953f114435886208dd30c743744a9d8a561a6c2914a9b857e08c40ed8201038e18cc17782eb01d60d540488051053e087a54cc0e710620434124805101212a5e14e8380952b08c453e801494c70b1c5318012949319bc25f4a478912122c32683bc92ff14ec3224927857e0d64493496d858e0b1420040b980a6113c05c496385660ad43634951883e11c248ec66f10520c1a478c2bf06b219ac18248a788be19bc09388f08dcf18dc48e453389ae136c39586cb0dce1b3c299862e91230b1c4734831858e11840728123019520be486809102360c0a416c67d0cee131426686570e4920ae162830a8af3190c23845758aea18cc2bc482982521002413c643058a20961c684708df708bc118873b012101ce016807283b3283436386fb0e4a16f40ec480d80261dc23fcc35111211f8e3598a468f970c744b647b18112254200bc781002d1e563c3880c8f071dac3ca47798ee61fe23b8c7750fc51dbe3b887ca8edb1dfc3d847698f0a1da23b3c76d0ecd1d963c187648eb31e243ac474d8ede1d3239fc7790e7d208e3318a94904310c44bf44078efa101a38bc77b0e2d0e3e01c838e8eef00dc45343bf88620efa1ddc43107750ef621883bc8e771df439d43b788520eda1dac4290769101e3bb8406802b0054203400b8016101a009c013080d005e4148016901b20bc00b47958f2a005a3fcc7f9002d1f8e40680168f971f8c00b47b1904e005a3b4c82d002d1d9e3d880168ecb20ac00b47599062005a3a6c7cb002d1cfe41080168e77209400b47179046005a200c401002d0e3e1c7801687230e4400b43f787ee005a1c6c38d002d0e4e1c980168e2b1c5c38a470d8e2e1c32381c7170e051bd638b86f48db31c5c36c445b8e9a116a1f9c74d07e502063a6808080071d3400147338eca1cca37fc7650dfd1bc63b286f08ddb1d94376471f8eca1c7a371c7690dc51ce63b489628d8b1da436247378ed21cfa394c7670e511b7e3b386de8e6b1d9c3ac445b8e76116a399c73708b51ca6399845a8dcf1ce422d46e38e6a116a1f9c72907e5020637380808dbf1b7c04046cd8dc60202001c6cd0005291e5248a4692db0afc4b6429b854a0a6a391c42d0e4525f6337897c92a302344a8491f857e247a524c2a5149128562cc8a14952b117c25f498b8946262a4c1c57f130525fe1c7897e92c30afc4b04249857e092249fc595127d17c621685f0887b109c21e45ef885a17ba275c42b09d5139e21584e689d310ac274443f884e10fa50fc435143d2a361ac8a8c934b10cc4d2405980660162229c42f08a503d601a80f4914f09dc453420d806e083227fc43309fd0ebe1c683ae8a8b0e4c2a245038866140a27ec43309f914062198500877f0e3c1df43bb871e0eea2fec4350bf90ef61c783bc943b09ec50e444d889a0242549c34f0d660e22548c4f30a492a3e32683b90ae11b9637280809303000c4c086ee94931acc5244a8d8c9619ac35447138e260cfa362c6c500052a2e2f485649513134c35449078166241a543c6390ae52a162ee825a950718ac2a64a8181e20bb2360c00303b21b043b386fa893313cc22584990a41253e153894e94ff08c41824a7d8cda0c12455c053115529ee14f80908e470fcc2f787230ed21d6a53cc04b022529de32880f305d929d631e86a294e718f41754a7180321b1a537c0ed091129b60488a5d857e2972535c63f0c7616ca534c2bf14cf0c745314a65857e298e33682330609)) (q (ReplayFast.packedGroup 6 0x1be40c34a19858a15040ed8a1898ff0c741834c7d8bba172c5794c7b8242050a63cc2330b9617cc2d94c778242292263ac63f0aad31ce1d184a311d131c633286809533003454c48db801e236a54dc00f153527fe32589fe923b003448e4be788ba2f9a590c54316412fe621884350ae914ce2158532977b192c5fc4bbb95ba2eea5adc58f17792b0e2158ac294a310ac5ad44d588561352364c42b0d91123e2158a50889b123c2264abb88562aea595c42b165527162c389c492571aac49548db8022236a637c7b511b92a561628a94920b308c482490b8b16242a605c597181527fe1b089fe973f17745cf4827858e209a48ec66f1239304e2cb8c1297ef1acc5fb4c1f8c96307a5ccc6491731272632889c8939f14e44e74b21858a2c82567c539159d0e862ea83a09573176c55c47b181061ec25d1c4a118c1270e32889c28923194424849398b1a2e8a35dc5d312711ab635d86ac957f1ae455f4aad8fa22ab25efc66d17bd01ce2108072904300e441043bf80720efa1dec039077931b618e8145027e01b408e875898c721640058c6284e308a4138820c98d707b416d4c6984660c2a633c2a10c3531961cc81d70a9d318e42c801500261d62630c63508d9300601080d88b0314bc2c0854c849b0194017824d0845247609482c70022001c202891d18020c2a62fc3b316a32d4423f4c5d8412193c59f4c5b8686316615f82ea98af19444f54b2b89b6135c5954b3f8b162cfa62ac901040a0a5c62a802704410eee01c83ba98ab021402c890098a728e453b809098a302bc02c8224989f0afc102835505d53136190868695d32ba41754c4b855231260238228988f0e0c1c28c45852e2e72621c541040615ca560c5811581310632a8692892311940788490987f10ec0c28510987b10ec2874c3b863a04740a149df8b0214bc4ef4c3997b22dfa61bc1ed13d130d61cb8399112530ce26d89530c4a11ea0b2c2ef02ca0baa618c6550d2130be30c861f083a02d42294c2d8cd60d643504c2b87160e0c1a88b9c98531184613864305b5309e0ee81ed0721306e1d68c1a984b29d42374c23806a00dc1774c21899619f260fc20506be0baa60ec221004e089a14fc29f008e292a4dec2c11379306e4cd8c198c7e11c2587cb0f08fd305e10482ee97d7072c36349eb818e2faa417c2bf06860c4c17682eb040a0804601829d05520244417815f13d608e260ac33b0bda1a4a609c04f182307c41144c0f883e1882606c5b512f5302e0f7891a981307740f6875891f70aec47d4c0786320b62602c1ed05bd300e1898b9d0701300613c823897ff00cc01b822697fb10dc2854bfb86860e0a5fcc34f05d60e241028b9c97ef0d445fac5fb0d4128ee2698a3a97e7137c34a4bf1857a1dc25f7c32f05bd2fb602a822897d7057c07a4be9894611ca01ec0d5007a04125f3c49308d92f96160820b05dd0be617c825c97c70b041c740af844202bc1124aab8caa27ea4e1c2c31385242e29c81f103be0e3c2bb47b78f6e2aaa174c90b05d12f861d984db0ac6188c3484bdf8cca19bc5794bdd84f209f40e34afb8cd2192457d4bdb865e0b725ecc6570b6e19da5ebc5bf17ab074c5b84bd38986135c2864bd18c7611c2178c2a9052e28e404880eb05e12f3e07388e2979b03b4328849711a92f2e26580d314412e062628b8096df0b5416680d101ae189c159896f0d8e19dc26284cd16dd2f260e98bc78b7e2f1616686270ced26162fa89149257197c04e8647125623fc1a889849787283438c839a978303ac0894bbf822a05640884bbd8412089c08a811102b2263a5ddc2630a22143405181550d992ee613282610ac92ede104864f05d52ed602b822897671aac323892a9763073c0eb89630d8a2ebe06882ce975b0b345d5c62b0a9d2ea60e786c6974f074c14649398b0e24e25d2c5d90d0d2e760cd8b9c974717cc29f8a8e974317cc29f8572973f0a844dd4b9d831602425cdc4951185271629c85d713892616522809d130928962c38a2496f32de433b4b9989e61ac434f409d8bee191c34f81690d41026604e80990a1d2e5e2cc861e972b01541f04b9383962dca5c8c1b305992e3e1468b8d8cae16ec33b4b8b8e4a06cc3634b8983060dc25c3c3b309012e163a384e8970713045c0c6590cf12dfe33c8677082a2df6260872496f706141b844d589ba135446e4b798c46152a5bbc2d5059a2dd606a896296e71b8436686c512c6033c1674b7195060b324ffc15902ba27fa33dc67b0a952dbe2db872496db02d41ef4b6b83920b525b4c33b16cf0cf446e4b65805200bc1124b6382ee22c25b0c1fb0ad12d7e05e80e096bb134c461467b8c4619ea5adc4db09ba269a53ac3950a9527fe53a82ec8913122424689ff0c8605a453b405d8dbe1b6c02e4b558cb62d525acc39912c52d5e22e846a96ab197446e4b5388f62d463148562969f14fc3224b4d8cba1a425a5c3a508dd09d6310861704ea17f25a4c6210c2e09d450f4b478766158a5a2c6630d092d0e0cd82a907152d060e982d491b70aec46d4b3982ee04024f3c2db13ce0af415d8b38967f14e42bb4b3d8cca2bba49bc595126d2cee251846e96730eb41c64b3782e60db259ac16d022911062208422838709dc0e14b3383ae0b4253fc2c514fd2cc6163811d060d070e0e18238931f0ab44c74b2f83ce) (ReplayFast.packedGroup 6 0xccc16f81c90df51c6604783ff06da0ce4332831b05720c1447d82388df7000c42a858f10a2244c1ca857909cf0c6c16c4431909215f42128433086a1ffc2ca884d03a60b3416a86270c562a0c2a785c10b722a34011885912c61c9426b869515960a245bd4003994a1fa400187d11792294a001c73b194a1fa42188425195e2a142828bdd10b21ffc4bd841500061bec273871905aa2ddc3cd8bcd01ae1c9c65688448e33075c52946fb8caa10941fe83ff085e10cc1fa83f1095a2e0425587b714223254348833d010e211437d85230942127c23d879b106a0ecc01e85ef02fe324a37dc16d03321e6c046c0d5020a007416a4087886210cc249867e80072f7442c897b082a19543ff8cab0a0a15f4107877d08620ff4046808707fe10cc1fa8719059e0b5431582b3056a258c0e480030eba1c0427383f1170212ac3db8c950d220c742f781fd04ae09742cc856700da20d41d986fb09222112273c7490caa1094273471997ba21644bd84150caa1ffc6558505047615f4107877d07fa023404383ff07ea1ca41f884ad170212ac3db8c950d220c7438c81c90596095c12e862f00da06d42a486fb0b8a02ec36787568e330b3431582b3056a258c50680030ea61d7438c87010b8a17bc2a781fd072a0e6c2b384730766124c4224729882a19542128729059a258c3a484e78e4a167465686930d220cf42734729882a10c421282cb0e521e6c5e68845195a1c9c3aa80d1039e224a394c415084a034c06784cf0e4e1cf42cf8cad0e5218ba542ca850afa32943f48849195e16542c78599109a214441a852f18ca328c6534caf8cf22a1654287fe994b1ffc15b8595109a329442c89250fa2079c16d4cad8afa167c2ce85b7109a164c2c38835168e2142655c42f08660a14309837102da149a5eec20f085e10cc21a86b10c3a1a941428bdc995306143684ca5886610d4546473b8afa083c2178435102616542c785990556213442888350c3a1acc35e86b910b2212442a86550a5e204c652873b0fd231946534c9783d2325a653c4251872258c167473b8e760c8c49287d0994b195440983fd07fe0fd451384cb0f6e328c3f483250e77234c16f88fb03da1cea651c4c10a5e10945eb8c6518722f6433b8963059a18bc0e780c103b12f6e0f382de96870ecc4224a9588aa11c2542c433086a1954546885894f707244c1467f8ca2230a107c20f07fa176c54a8c7c841f29ec10787d10b6a0ff41ff8a9510aa2adc33f87ff041232944c1885094570a2446e420f8fa20ffc21783f5086a083c40982ab1686187c4268a2b0bcd083e53d85b507fa0ffc107884d156e1be42ca8ca6841f1f442da83ff07ea151c2f3820f0fd2074c4c1885104121ffa107c20f1457163c6518850841f28ac1078a8517f210c404784350c820adc15d857104192a16107863717f129ee3e883ff07ea2a1442a85e714f607bc3f481c90b6a2f1253dc3ff07ea179c42a8a7b102616542da8bdb194f329c5154bdb8b2a2f6a53dc5b514f62d0a653c285086610d41b5897b06721a9442c4a85950a21441fe83ff19462ada652c1c903a6243c3f44ca38b6a328c2da831b188e1fa2651c52f0afe328c64d87e89947074c2a64c4783a6260a5fcc31b05ad2f7619c836a97b7183c1104b438b2a0aac5154a7b8d6629ea54ac5b50ffe10cc21a8a8d14f52a162c78bf894f725ec42c4a1986262d0c4868c4693030594627809092b7253c542482b93022d7a2a1c20314310506118800f0012256c18e8141152a0c0c038811b001e253c50d4253839215320a0c00f04a62f6c48382730282058453d4141863a05021b1c5cf1945094e118800f0012256c18e82c500e2019c00a890d112a150c415866d02c21f2c1b18bdd0502094c2d94bdb8462003c004895b063a0b140ed8a1b154e01c400a854310562f740b0809083c307845ed4ca38bc60052562cac51005328606982d4993f035c4b1495b863a0484337896d12b501d61a2830280d31dcc3ff80690336243403a4c878c7a2fda157c3ad0af101d6034819f032e1ffc3b9818b11fe066c5ce8c870f8e0abc373894910160e0c35c880919361f7c0a18bc912f620142da8c8f075200b403a4c9b85720b624f2c02d0af125263358bf6883b187c20e8618855f252408e80690ee61ffc5ce818b11fe321c3e3819f032e0e0c35c8809055e1f7c4f28c9f19210abe3b98bc9100a323c1d483ad055d323e23889fd0b2631d24a4c06902421dcc3ff8b9d031623fc64387c7191e2b1c2ea85d9100a20244a489251015323e2da866d14fa172431b880917ee25ec4054c87845e0c0c0908137190e096a157c827055d321e2ee85cb158d0bf63328684855f0484563866d191d01a664d8145014e01a409f8c87055e0e2c1c08121023a0bec17e8ac70ef2150c4a3860b0c0a16ca64fc1dd13c9327626983391421326e3b987ff121a32661558380988b0aac1c34c2b8b921a224a4c6b3185631144a44c9780da097264ac69504da1a42649c0810ec132460f6877892930e2c1c282af129129863338a60991f2cc418282370ef13236155838a905719b44154c8b845e0952644c66f02420c1a53ec5ab14f9321e0cd8063028932160818105017a038a641c5bd1903131c33e4b758caa2f644bd86790b7a130446e4af385aa0b345ba8c388df317542e38af2830f))) (q (q (ReplayFast.packedGroup 6 0x24c05986df04521b4c396857d0082352c21e4cf5906e1ee442e843b175e33d44894d4f9a8a0924019804b00a202441ab89090e7e35343b64bff9a922ffa6a6c3b31865352e1d983cc904b0e444124bff84921994190868512aa1a1c048860f0c162ffa6a4c051032a0432679c10d031233ca6a3cc4f0121332652e8cc905d135164c9810c9a8707ec2b34d418bae253c12e48878cca221a69fc26d0ad134f631887ca9a77062409d4d398ba61a1a69bc7bf1a6b0ecc3d94d3385120dc2527c00d023a293c0484d3185022082697c81509b60824327879b9a5618943cd847c9a5b05f462cc36d06723162695c4db0412193c4a98691067217a41758641104134763278209057e1df46118d1c82f705ec61e47458e8a1d8c26883f10bdd2ebe15a8bae95b30c7c56c4d298982131c2ce8722966f0cf459b4b5f96be038406182ce841f083c1664d278b0a1532692c59d1a35348e2ed868697cb193c5f24d2182e6143268fc6650d0534760b2810b19dd346e64a87230d21346622f8c7692cf0afc073896699d715046754027804e00bc1f04d1781da125c5e683bd1a2b015c0884ce3879a25dc0204ccd8c82338c6664d138fb60ca43e04cf78016005467b4cad8d5632b259fc4370791241e1048907167e2f8c1774d11875a11ba687c44f1489343610482f1044d342e24286a89a1319a427c86a8966319ac5984d07875a07d42ae4d0584120ba2681c051022534060d0818f012133fe07689449113163c4444cfd840e024267dc33906d91ffe27c87fe99f3125c4ac4cf780261e0a67acba90d9933ce0ca809099e3002c00980150ec933be4c7887e915706544554ced8c2e02de05b8618995b28942e986bb07760f4c6564cdf8cd60c7466f4ceb841615da53bc091146a29da674cc23146a250a49dc2011275339e4bf8cbc808b011408a405380a6065408a4ce589fa1aa2483c04b04120ba41778c1d120e0432671c58b133533860258110962316745884cdf941e1f2a66ec04700612a1e2fb858f150d20862bd88210ae52e662c785f70ae92a1e5438b98905f20bc01b8c5a8b9b17342ae4cdb8b0a2f5a60ec641041215dc60e8be299b300ec1e64cd788da0f542384cd58b1614e44cd8ccd0c89334e355868499a310441e44ccf86b20afc1794ccd84122f8c59f4ccb872a2682664c2050121331e65e855a998b04fc0a18159015206ba661c321060d23d63ab88f497c70b0c5f14cc18016004c00a876c997f004c0058015002d32f61d683a9080e32ee0098015071932e635985f7122932de0098015196b002c3b44cb38752178c2af4cb1874a0e32657c5f71731168615f85a0995b17dc2c686169957036c0814ca78b1a2812651c66b1945329600a873e99470afc3224aed8b922bb264fc6ab15dd00e601a8039091931e62fd8090889b220c2264c6782a2040a62bc26316e5314e0fd833905d1300e2fb857297bb060c0814bbd875a1d9a50cc74f09d5204e22e88128007000c50c4981800626024adc00312b50d8e00183628283000c0a04b9d8006300a178c00305e120be001882e96f7000c6294b5b80062ef2244c00309112d0e0018b5a95a3000c5ce492b800624aa4c7c003131d2a6e0018ad08017000c00540138006004a531c00314c52a660018a988527000c1494a8580062a6a00ac003002928e60018a38920f000c4834a35800628d244ac00311290a6e001829a8fc7000c3f149438006250a536c00314d9253e001894e920b000c48248ff800623fa45cc0031171228600188a0927b000c49e47cb80061f2a486c00312191fe600187f88123000c04848838006220a541c3ab08e5294e2a889c1872a11ca4dac90b136921660e781d890ab07a4111802908e521362c5884c90a30c8417e484d8a72242c4cd8c50909302c405b8226908b12dc32248358a7e19b463c4813892a21e23ffc46318ed1fa606d89448fa31434205850e8f37036c3bec2bf05dd1d5e24a894a8e770c7c34347198ca20afc4e046cf862a1a1221ac0cf01aa1b3a219c2b9113510be4e6854c884b0ecc23d43ff899a19f21fec2eb18ae0ba210cc1970701083e64f82d4811f11841c8408781b61202001c2190f3610d4217820f0006186c043884907fe0a145c4408784321e6c0478855086a10bc10780030c2e186c14284250d7a1ac440988590caa0ff43e88433144e0dc40ba817f02e20dac4bd833b0ffe170c36887450ec614142678087093e0fc425684ab108a20d4348847b076617ba10cc435085e083c00186170c36086435e84a110260a14219c42f08660dc40b685228433023c21a842f041e000c30b861b04321ffa1ffc2ab10250ff6001820f085e10d463343f581ce0bba10cc433086a0aac54686be811f000c107842f086a186c30b86b90d6e21244098285011e2e243cd408f886a10bc10786170d56216435c88130d6e186c1fa866510920a14212808f07fe0dc40c2836b06720cec56587ff0dfe0afc18282a10472070c0e0822500ae20d43ff808f07fe10d411c821903622c2c4de892103fa2144328884d16862b021fac84910260a141fe83ff07ea0c844e987b6886319444e0400380062154218820f0d6e31c2218c00310aa10c418f80030e322152394c0a311b91c6610786fb8cca1a1a218ca5310921cec00188550fa210c43f4871907ea0ff41ff817d0f6e) (ReplayFast.packedGroup 6 0xe9e02b859712760f941f183a712222c7c0738113016a24126b9c05701da238a6aacd7b02f20ef42448a7194e20afc26d8d5701b60bb419c8c33113234da538c7eb106e217c42187b90b06274c0be8baf050a0db46aa82bf06721a3c4a182ed012601440738a71159525ae6bd81791ae60afc6278665064225ac02980909af700d401b877c9af3039c0884d7382f20ef42448d7310ba21b441d8d7789b635d62c183b311f935ce0bc83210b2a0afc6278665184625ac048898f00a206544a38229022607c40738ade91fb021c47e4d71863e1f12244c0ed091135962ed8d6496bf054423e46f38de62d7a6b7c3170fb534ee08d8d3a9adb1f4443d88dc809b194407684891ace044402683bc9ad70e8c2c983dc9ad32aac3dc404d809a2f8a6b3c65101da044408780ad1209359619a8aa50d0d358e2098bc292e305f426d8371166e0db428787d110f625c26b0c65509b6289c26384c1182a30c459b85eb11ba06141b88d5f8146143a6aec3a50061356e2d58cc09ab328441b6817d0f81347621b85109393190c5f189c890572f7c49e417982f2347424b887510561fd415b84a310c621ac42b88410b060ecc16d81c903ce07bc3ee88710a5e284c4ef85630a9e260c13583970b721ce4456c75b0be120ae0bc881f10d6347424b886310ea128c420840310ea128c42083b30b06036c075810b08fe18b4314856703f622b43c48d2888070ecc2c180f708061f0c0be8baf06da0ce417481fb0ace18ac3148537059e11ec23f80d709ba20aa201c7890805353e22c80bd08fd35360ed894f043d009e0758057131e089c11482e505c6009c227894299e7081410f460b9a7a0b6a0bcc1790c1633ca69ec1dd03da005a679c2b705b20b6c0f381ef0faa2194492831b10d105e630588171a3a219c3f6817901b603b4075810b094633ca694c98f043d33d61b6836b013e0a1c0c34cf390b61fb43c088390b060ecc23f862d0c52159c0fd898f154722b410f417990ce125c251885b108e20e42c183b3170e1eec5d788fd09c2139461e8b6106da0dac0b68179021a00ec1e783cd081200944f08567177206cc5514b6186721a3c5b082e898a70d5c4844c3d975e0b5416680d70c4e18ac1598c150ace300636286fd03f92e1e3c0840292a307740f687708c17182c4a8803501ce2e1a5c7c1dd03da1db25c3c2b705b607740f6882492a3128c4a84ac38636257a4a8c60b092e0adc68e82d905b607240ee81e703da07bc561895109b61db442e846112260e542384ac38fb221b4492831b10e525463058497056e0b6c0f78d1d12aa07b40ee82d906361afc561833914ba0ba41768825042618d454c8831035a02d423883af07f6254413a4ac3942220fc6a6886092ab0adc603460b8c16255426d8497102925563058d1d1036255406d80ed102a128c5c3880e92ab182c68e881b092e2054251880f0b060ecc47ec47b0c4a18a434a8c530acd22ae02b87750d2e28442f4881d04920c842cc8abb12aa263c04888ab11fa113c2e9861a9577012c67944039a9209244b3840306ae0242305cd1d01ee182c2518ac301b600d407682bf16ce136c430885f0caa19dc5138aab082a14243dc837106da305419c8abb01260a244a18d3d0fa52aee26f842b01022aec3858b8e96cf355c0968b670fe21f945c387ea96cf2d9c4398655144e30c44bd8c951a512d9e5b3847d090218b4312845908520ecc348883f0bd62dfc16682cf0dda30025b3c84310c220dc32a8a271862305459b84c7098217ac46e818518792b0e3058d1d092e29b426d8ac310c2289c284836d0672259c2014a6d94da355c5b3887315561efa5b3c24901ee2d9c6a98b3716be1bc46a7833912122974412804b021a05b456e850f06e2028c5654a6d9a9209244b3840306720d5c0488a110f0d100e15f8d49121229741748cc905da062408d89550c620434186831d0096100c0e1460b9a3a33d406d80ed01ce03ac084810b094619943058d570856136c42f87eb106e1ee42c1817d175e274c142836d06721a3c5388acb01260a2453687d3063e2582538c20f0392087c0fd82010aca1db429b8a709aaf355c3f8884f107a217c3df817d175e0dc423e8b3706da05ec316833b1596020416782cd0e16035c5f5828c9aaf355423e84810c4a115c2148d370d2a1a4460a817d067a17ac1b8850f0fa21ca26aac8370f7205f40bd8b3706da0cec6a8460b8cca0c843428d390d0e04fc2ed85d90b92183c3058121001623f267ac4a319e925c619d80a316aa25c446e4cf59a3a33d45ff8ac389b6135c215849710be1fac41b87b90b0605f45d7836d06720cec34782e903f615943158535059e2b0c06b85110992278267acd1d19ea1fc4427883d057e2ffc3df817d02f60dc459b836d15960ce419d820f05da02040e486330e1624dc5d3886c99eb2ffc24b8b67049233d46a9c0f7001a02ec54c883102da024456e80930a1e1f441b6833d067635443688acb0e621bc421e80e1170d35463e88add0f722d543688bd30d2217ac3954b678fce1f943d587eb0766160c0be8be10bd617b46198a1302f61f445b34cf5857e03dc6a78339067a0cec4848a5d05da18d44128019009604340b68add0a1e1f442388395075a0eac0178cf51aa206b40ae815710460dc400580a30b361b94368872b0de6115c5af847c9aa3)) (q (ReplayFast.packedGroup 6 0xb3a6b2c03501e602426b0cb351105357e4b88b2f0f5134b6696878e9ab319444db48878bb6221a652c013001632926abc6610cc61eda6aac14d030d2bde0b88af69327264c336801297db16644c78bed040a088208cc0ef0232032a5f6c599131e2fb4048427184e22d926a9c051022935462da89829a8f07743ca4bef83ce2fba698ca5d128601440d181149a5f0c6c6b74d2d862e1e32695c1e703ba07b43a64a2b850e28aa662c1c91a5525960f2896488cf04746628c3b019601c431d8467132534ae15c8bf89a53175c3104d2588ca03c42454d2382ca34a21e5c3cb07a2160c1db4331856e0cc2690c5d30b2a186a68ac27b0bf933662ec8688996319bc090896d060d32a61348564992317a430d4a2b971a28aa399c9630e6618ba153c7cb054e1ba2634c1fb0076088a2f2c5e50d0d2ec604d801d16e52b164b182cc94fb197426b86948bc318ec337866d0bc11bde18d813391a6302416f40278266009c40541338266009c401440f881e1fb2379c0170db70af416d45cd8a761732207c31b057223ec4698c6b002d0f7e18f8d22826704cc01387f6826704cc01383df004e04cc4ac849707bf1ff440488010caa289c26d8d61098e130458a8d2512f5023e04788bf07bd04ce273802702661f7a09ac4e70f5504ce01380f718d204cc4ac88010de6136c19e833b158a0c8418f87fb0f5a1f1c0be87fd06e20a243668117041e20140e48937074623a2099c02718d203dc09986f30672199423686870c86117c2ec8a7d158d04ce6348958822f1b843668bb1041d017e2888bbb0146083c37286df0dee1b6c08b8133026a035c207824100bd31a601380f7092e128c40087fb09b6199459b86f306762b143438d391a4616d440287c717ab16145ea4ac58ffa0c8418f87ad0f8e2ebc0bd86e10d9a083c0e881cb0d891bce59b880109b61ff4562869706d61894132804d08fa1b943794c5986362ffa61ec3210f5d27762bf89dc9717234c47d8b8b180b30143b34c0789be34825ffc8fb11a630143b84b8b8666326a5c3c42d08561a5a5b3c1cb03a21baa5b0c1eb12412cd61488c8a963f139c3ef4acd83ba324255ec96303960b3255cc5c9197d2a8e0a0831d0c8618ec22f846107220c145418233001504ae182812b061529c62a082c511a129b619a8abc8257058409549d58b922ae24c9c2c7023a31a400949718572301a0f9c1f305b923f60b98ca8915734e4566863b0cc6178665e8470805b00b41d744e78572139a201c121027d05e62f08886809b027c6af4027804e05e420487f5103e21ac65887c302fa0134327820906e20a141b683391a0a26f417580e70eb20ac40258aa2809b009c40f8179196221ac201804d077e015c08a8bbf035a02d447e440390ea21041de8bcd10c610243fa83b30806036c4eb847e8f37074c5d6478183d21d62244c2b3056a1baa013c179004e102615b808f1af20f7a047c04b00660b6c0ee808f08d90f7e08882db18d600d40ee8c27071a11ba013c179004e0f7c24484090412193c40b8b3518b11026104864f0f02012c028840901ce03ac00b809112e226f2204c64f17ca0bbc161801687bf009c3f688170f0205e43cd87bb0812345407680e701d60efc1ef440990ce211c41c83bd08122f3442d479b90ce1e040268b8710b60efc23980e701d60e543cd83df10711e6e2c183b319b21e6a204cbaf0b060ecc6ba8c3d09c21e6c01d83cd079e102401289e10ac6159c2f58b8a8f3735d41d985830f36036c5a8868f166a0db23cdcb610eeb264c089402782f2009c3cd8d2b103a1dd455587ae8eeb206c3ba8179009a0efc40a84db115635d407380eb07be203a3cdc02702f227543278d7b09121e6c3278b1f01b629c4104864f10c2289c62c8509129630c42f4882093ab009c0bc8bff196203dc69684db13aa015c53680db16cd275669684db1ab20cec19e811101b603ac6ab8481078210a408a816d035a143c3e8809313a934b66b48860996305e463081791af62c7c0758cb100a2351a658cb1f01d604540ca8d46963f04440878d49009624143218b1f08dd009e0bc8027196234ae2448d2e996305e440d8bff077e32c440a48e380ae238a658c4db1aea203c3ba8d1501ce03ac1ef48ab89b635d44078057022606540c48cc9067222aa5ffc179009929c626d847d0c4a34aa4b5c2090c9e162c485892c8f371e6c4b549718a8234c24b5c2090c9e34b43dc479b89b605e4327848904121e6a013c0270c9e35ec104864f057e26040b2805119dd1226104864f01da12244e1891919c20e3a1efc05707bd23f62cc83e487bf16644c7898b1aa1014e02b83a30b2e0f8a013c0270c6a05e4236402782f225ac47e805312e235ec1df8057004e217c3df84db02fa0afc1b6850f067210dc4de82ed07be039c65840278afe14bc02b8bff09b60afc6278a711aa603ac2cc898f004e35464a3891097ff1ee459b817d13a60db45dc82bf06720bac4a181fb012615943478d5094e3044c176816d19f525c66b988fc80a723f402b8d7b02f2014c5df8d468aa70e542a948fd9af605e41de848914e225ac0bc83bd091223f44b889d788aa11b24b8c17908e60e546b2897109b611f406d8bfe92e3217c4eb87d291fb1fc43f287eb0afe0ecc26d88fc92d735ec0bc896b1aaa35cc1df83a710da212c3de897110b9) (ReplayFast.packedGroup 6 0x7dc36d878283cb079415d82da83ef07dc1d685cd134233dc2ef8a3e83e70adc44d41e183c207cc640878283e70ae40f94c81857a2212226c79f06ca1e645e4878d089a189c4b78c390996258c3c580190282119c3c1444d97921e345ec8799059a0b3c0eb81cf089a194c32c86550f4e33f444981d9190133f605d80d10f160c740a087831bfe01b463d800b046623c43c8444d987219dc36385490899285632582eb142a28d2657c2370609300e2c786471805324e348869704c62d52633cb8d16fd30761008c1c94e7165469449898c9629cc350490f8c96163c4c447298306132c5c48263170219f433c8b630a222b74206865702aa1ca23e7c12d030619c43e7866506421a1c4ea84a908be048463b84d30a1a1f4426887430d96196c34a87c706720afc183452988a22bc429442719c06243a014c02904e12d3e2df89b0811f11b4321808e964b2f645c687d6963716fc33e4acd82b203d2044c08902320e322a2c667169d12de27e84b7080a1512548c595045123de0d18d01004d17961d985830acd052e0a58c66837b06f43e387fd0d1617943ef8d831bb517963e386b10bca200a45dc4110a9522962168c930be106f640481bd0d161ff43e388031b061f7c2f2c89d17120a1c144818306721ff434589a702aa22c43d683191b3a2cc4566444d818218ba0e2c011038a237c18641bd837a202211fcde3127906f601c81bd0f8e1a2c3b987fd0fbe20045e4866b100a165411f81750f5a11343fd8caf100e160c1d9849915ee0a1c1b582691a7d12666f681d116ed08fe1b8836d050a0a2414389a702a20554081847d007618b445d41bd80721f1c0de816d02ea1eb46ce8319142e2b320decb8d0d161ff440089710f5a0dc41428289050e0db44d3815102aa2b8c081847d003600ec31686250c5219e433b84cd0b7e090c11f8b25100a06f40f78595114900e624984f308ba23dc324803916362a4424c852102b20ef42288cfd0bc9360e0c1837105120a1c44e8b8d134e060c0aa8ae30fa214346f780d5019e13046c14dc98c9619ac6e489269c0b17543104b198b4227ac58c8239124d380e4698d2a9c031904161899b080134de69b87b89bff0c740f4806d166a00141d580470af205143d880909bfb07a40368c97173e31ec2e5800a88cf0c741638466809f07a4036804e945b173c5164dfb8c7a1aa2540c2c3150135760f389e89523124c548404f809e3572226c5990896127c2264df98b3207ac1d18a5a9bef07ac2eb8595127e225c2af83ad00b137d606d84d30901366665e8d98973308245cc4d379a6e12026f9c1df044132be5128caf077537c6392865916fd37b64b18dec9bdf0b345bb86270e4a130433c4deb88be04846518deb124d327e32f8c9e9bdb0b3c0678abc9bd714f450e4de98b7e16060e985809637124c58d444d92e611325d4c1d71751379e0e482a69bcb13bc63b4de3828602a409f424d849a0a9a023c04703d200c2130c26106d52fd6048889517e9261e2278986910717ec30188830a4d2ade2e48ab689331ac424c43db87b618826f0c7850f961f626efc35905d5377615b88849bb71ac44014dd981b6355263ec5d90f6d26ee183811b060a08bc0488c8918fa253c224824d137515162a286449baf101c00989b69bab058c25c84fc9ba7249c4f585a095c7052c5714dd19912002a6e7c84311b9373635886a30d4213dc63c4b07971a28ac58388dc9b97060c56e48df8972237a6e4ca1d0d4116be2d781c29b8f170c33e4dc58b7a19f26dfcdbf0209370e569865510a534ce5658af71a65370635b82fc83ff07fc0e34dbf81361c1a415c143027e01c4033882a932730ec03889929b7b07f42b24dbb83a20b5255ecabd0d8d24ce2cc89329b732a2c30c4db7801a00143c1493380ae24ca6dac2b7086136ce3ec814113261da266ac5eb19a936c66d787ab063a1f126d7c319062e1ea26d5ca711b5536b601f83ce9b5723446d4c2c7071d2c464bd8a27082a12ac5884d9d857236725c9cb9316ed369e2608da09b4b25ec5138b8d1b4710543934da18b8616ec3954d9f88a2148a4bfc66d12fd367618c82dc9b371b7c396843e9b3317542ab4d978cde19126cac66f1979364e2ce85350ac536462558d8f88ae11ea498c0570b3224c26c6c02d075e107c12c4d8b8b2e2c7239dc6650e752b663328ad89b131adc5774d87875a11ca6c2c02f0719360e0e588929b0318ec336866f197a11aa5d5c2cd072a2eaa6bfc2bf063a29a46448cf69afb07dc16d4d7b8b0615fc41d4d4783da351a6b6c86101da1e926aac64f04120bca60bc64f182d2b7e2d881c50a8926de005801515bd2086104864f0c7218f44db88209a9b0c8418f87a89a470db41b5809f1aa934363278d0c8b17193c2c54981857e2602674c64b19d133fe3288cfe80bf098c02f4cd595ba35b2611cc231a45293e18e8a4e920f193c66a458b8b16241a4c0cc23130131b60a08c6c9577001455d4c1d801e3532543c637183917963248a8682330b0c08c4335866a17925a5c4a31695264e18e89929a4b197c6694cc38cca330a666c6371999328e3258ca294b3068452c4d098ca23492675c6491a11333e3258cce8b43192c2d04bdb8c9e33aa191c32317b531f62ed8c7c8df3174c37c41e185760782016c421005935e6028821e9ae30c6c6b84d6f856a)))) (q (q (q (ReplayFast.packedGroup 6 0x1fc44278615098201842da85d70fb212642ef4061849a206c25b87bf10da1d1443987a308421fc418986150982131c282884f00c21acc43a865512f6271c3aa859b0b3a30c458a84d310be117463b8cbd191d0186126881b10da12dc3df874510e61e8c30a84c1098e10843f88ddb109e1e1414d88750caa25ec3fc8339138e1f643aa8b170b3a167c0b68ad118622c5412f84df0a0e217c409883d007a1ccc36e87090d9a018401f828b0149271e24c8c66929b03546dd47f98caa1304263886d08421fc442789b314221a4c42f85090b3a204c3aa8725107a00f46f6429b8f7e093440d8349049a206c3c2829a8c2b093440d8785144e19e433e88751c0616d4359831305370a6c30a47458ba61ae44e344b790da12dc2ca824d10361d1443985d30ed51d16126881b08421fc43c28aab09962f2c43a87f90f4512de126881b0d721acc4398aab10e9093621087f106ca1414427824d0d16009c3d18b07113a1d143df886d096e21cc19088aa896f093421087f10a0a0d9434580270f4622743a2886d109e2c1c3df88070f0a289c4bd8dff19fa16d46f78de70fb1093621087f1109e21d425b87a318ae034c3df87a310ea201c21087f106ca1414427866b049a360c4a6424d8cd61e143ec8de11962119c65a8141063a020c4ad85dd089209343b444b7900e12dc3358a51129b21cc355894c94a310843f8896706b2192c3c28cdf0fb22f244368595137a306c3b444b78f7e274c44c826302fa19ac40382bf0672192c2828ce91a2e024c041885f0b4226f452880db116211f443984550d562bbc25b86a298af0b3c15982d503060404082836d06e2054404d801d18ad32c63ec831d0f0a01b403380711b66225465844218842201a703c6ab125134762c989689487196426086748c2b0e1c56885fb0c32187435284d3086e1854521850e92e7112c24f8d6a916f055423e47f985561fe435988b713560e24048816d1a3a25ca701c655069221d2137c6490d41092e125826f04713636187895e9af324944364b798b7e2de2210c421056e35e416d442183e621d4273886d084221ca394c729113135e60f781dd03da1da423085a11946031c56f89269a2b0b041008d7919d12f4607382c31a9233a234cc06d028910864928b2f0fb10be633288730c760be423883fb07f237fc43686530f0a0e5420f841b19760eac41e85850cee16fc3ec8bad05420724310861b1b1a1a6468a42f99bfe21b4329857d0cee16d42df87d90b320a845e8839508420eac5d681c905f236326ffc66b1622165443a8639181a155a6d3c66f0cda32da20bc7530b890d8e1b18416996b050418e8359057e29a45988c8919692ec633c8da70ced2c1e0ba80d313960b3c1b8833d06760acc16a8bb10209233642788cd0f7e034c0ba89cb067a0cec5138371099a13145838dbe919b07dc403833b0a0a289c4bd88cd1bdf201c19d884f16ee2b2c57b809306e217841448de0919b10542da812d0a8e213c0e488cd0e821d4c57b84cf06e20fc412185c4919b1e1424c87d90b2a1d7c58882a68e8b0cec19e8ddb109e37bc3df874510ce2334439865512f6289c5ec85bd0e4e12ac34885ef07b61d723a2c84f067a0cec6f787bf100e0afc19c8ddb0f0a1d1442f86511bfa21cc3328cc3064204740908687174a17244db4dfd8caa2bce61c8ba915e537be0698175022e24d649a8104919b1adc428474589b62cdc0c1889d06e21f44466833b009a324c5ba86d1022e1d121edcba916ed0f66236847107b20f6a2a2c6470a8908fe163811d047d376e0678d6e989712b4317499788c6121c4cb84f9004d2a1e0f88c4a891b163c5438bb681d31194074848c9bb30e2c1c181a1121925b60908143105601b44b64cbb874a0e7c65d4d9591be0c0a6c5cd8b0b2e014c4cd81df071d101e24f86650d6e1a0450085c911f2101c00a800b00260e341c8846a9b2718d46eb4c3d85aa034c61e4a098c86115450482ee9a7f03b42d04d298bee30b2180c31d00e2050c180811b12b5347e01f81810205120e24183ba98671f244798141063a119c6fe877096930c643d74b118cda3652529c6570b6e19d247ac44f0c3d1a5e33686448b230b343158a5283ef1954508869316220daa0f0c79103ee07843cf864f0b22082447a85770aea1e7432085e909b62c5434b86250672376423e432f89b612020fbc1e10f3e0ec41dc879d09b6120461980db067234143c841e183c21e942b081f709ce1e3a0f0c56103ee1e3c3cf8799144e078467e878c83c31e7c265878b065e07820fbc79f0f322d243c5836503ee113451387a119fa1e3423381410f060eb44fe4cfd8982131c32a8b37171a28ac68d850906e107de3cf8b490f161e5c3d2866506420f7c69c86870f1a1e842da81f7198b16145b84b498f3e1e643cb817d155622641b887a507be1e340fb8289041e2b2a1efc66507bd23d632788f4926f192c6ef492f8cee19e420a8d930ea91dae18a8d1e83ef1dac3c781d303ee1e823b5ccc50f4907de3d283c10a0a072434589370ba607942ca86330c7218fc320853d0f1e157c0e881cb03ee1ae41558b490c3224bc2298085143d07de3b587990f26339c1d68829097e34e43c184d3064202ec3c586c7113205ec56541e583ca07da640cd9d0f15177e5c685cd8cfa131c3924075863a2b44117807483ef) (ReplayFast.packedGroup 6 0x2c34001464d9616000a323ca450005183650280028bfb26740014207840e000a2b7c56f0005080e10180028417082c00143b98772000a2fcc5f9000517ce2f980028adb15b400145418a82000a104c209000517de32380028b1f1934001458d8b1e000a2c4c64f0005161e2c480028af7163400145778ac21dda106c561041915d62bd80028ae715d400145718ae6000a29fc577000514e62b880028a5317dc00144478a7e000a210c53900050efe2b083be877b15842fe42f98ac20ef2137c87f000505ae2c3800281cb0d24335826e81730aac30e408b85562952030c3a308e100de4c180250a9500d61908d2480670354599400f861e326a006c5d311d500163b98037006a1df43b98035006e333c3c4800f000a003432786510efe018419c83430ee2022c3c380331366005a019c7870006003c002800d017200cc3b340b9825a141432a877f0ef6289c34a869312f613842f58da28117003c006800501161d9c1908dc1001e00340028771002e009c44e8db68117003c00680050ee200cc013808a8067003c019808b939636da019c033006a12843ba406194ba1dca001c00300c2219c045881b034a1af405c899508a21e14155890d071102e600180610942219a045c83d10e6000c030886705f20664045887501721f646bc82f900c2219c0018199107a022c43a80b90fb21284552847316522e8c4398655025a213c3c2869b07522f9c23688bf10be117c4db85c7046e29ac2f4869109c23692045c06110ce000c17c81990f0a19ac210886d0b2a111c11d860d0a52022c041835d09ee046c6e6816b0c6e2484072830d03e221f2306c06110ce1ac433587850b8e175465b8de509de18d4441869e8a531ac44c78a9f18f21862223c0030f0a1f64658831d03d634ec6a04421907a21cc21087f117921f6417c806110ce000c0cc80b885f320f4439800300c2219c3c282f90672201c1ac835506ae21d445c80910caa2334250852885f3201c1b2883d08420be419b87bf0fe221cc001806110ce213c15f8a85175e12842238b81099a1a6c4368b6f17b20a8a223c83d10e6000c0308867144e21d43258d30861319ac35086a3061228741828303058e237a184c011058a237c18342f9900e0be43ec83090006018443384a1107a21cc3c282bf088e37fc34d8305060e22fc29e81c1046a237c45c85250a4618443068558888f20f443984210fe22f2443643098f0a0ce44538875112a018443380030346128455042f9907a21cc001806110ce1e1418482f90672128445088950346111c54e42f98006018443384210fe21e1425082f914fe2a0c3b48831058e0c14183822f018e22e468180908d37000c03088670942361c45f87688613000c03088670f0a369c184869b119a128440382bf12c2299418388b9196e049c6cf8090919b0ce403088670d6221d4453c83d03ee21ca34dc309107a21cc45383390d362282453c30900c2219c2898a290e4312d423643098006018443384a10e42229c48b88cd0611245e001806110ce128448b88cd834614aa453c72100c2219c41e88730f0a1144466830980c2219c3c28a29114e12e41848090945332dc53182331b291c866d3800300c2219c25087210a4a000c030886709421e1445c822f164e0c12390c06110ce000c2508721122f20f44398785119b0ce444a88a183ee21d2390c1a30e4120f603088670d6e018443386650d02000c2508a010b9223e465b47a3850217f2001c4210fe20184433883d10e6000c40d87a3114221b446688750d6200e41df89731bee06f415f83590c96307c4de8b18914320f443984210fe2018443387a30f0a2284313865510ea0b3c06987bf11520b3465887d903920c746b080b8914320f443984210fe21e8c42788a10b6a16fc3ec82a1122e1efc50bc0d30b6e16f46ed82cf05aa0acc0eb8893098a288248bc78502820c7405c8c970ed230ec11f80711b4d228641e867710e520f603088670d6e018443387a308421fc442882fd0cca1efc18f8d8901a61f645a0886c800720f421087f10f461e1445080d30005228641e88070686288c40387a300c2219c3c2816d114228a4481483d80c21af4433400380061efa357c64b0cbe0d3c35786a28ff30d0c15f83048e8b07a459a42d3873a008c01282d281730c7405c472383be245a30acd010212240a029c4a300a50a8e5d4872485170c5417e424d87160e14151890c82df046c661406180c2201a05cc1410d32285c3b44061849a206c21087f100c2213c05c87a302de1ae4359887310ea19546ed8af2849f0d0c1c4416f849a206c14587bf01721e8c126881b055610843f88bcb065e21ca05cc24d10360d0c126881b0f0a141c43a816f0f0a093440d82ab00c2151c21080570b3208a44a389011a020e0412780b90122128c5e0424f849e00ac0fc450785561acc549864b135634046438ce882df018441e85850a0e1efc126881b0556213c68b885f02de195443986b9065f0c545fd416f89b605ec4a98b15192a1c4c0b781510a1e21ec3e8832f1a360f0c4bc4507849a206c15583130686086225bc04b18210a6e1008df280c312dc3df886d00c2093440d874510e60a6c35988750a0e33e442f45078caa254c58a8a2704da131c2608b090e450a6e126881b05171e1400140618f46093440d886d096e1efc3a288730842)) (q (ReplayFast.packedGroup 6 0x238a169c547100621ac01385970b16200c435802719fe20e4401803501ee211c42d8d75000313842c18b8d12f6170c392871b1b421bd436c84e507660b4c0708001073a338a169c3b316a211fc2f6862d05a6123a2cbc035108e036c07380eb01da216c40d892510ca165c41c8583076635d42708b5108fe17ac2f6897b0c5a170c392848f0e360b4e16989768b2f165c47f829b1826005a40dc0ed136e15ec02b881a936f00d41dd8925114e21921d3c06110061f541d38a3301ce27fc4db8865114e28d44444a47922e21b451ac057077528ce1d388030c9608241778641121d27fe07689b70b1621924dbc1d3178e00d21d3c061006a1f544db83a713fe21942df8c4693ff127459943a7936e200c32580610faa00d41df84a317920e9c43249b780c2200c3ea80351072160c6f4886501ee211c2ca89ff039207442e8885b145e0ecc4db85b50abe0e5465e8ce309521b646d049ff90720b343168b090b42216c06d8a32936f00d433b86230ace07ec15f8936905b28a43f14061806a1f540308bc910c901863cf8803006a1f54423859509321c44030886b0caa289c4bd8b8d0b861c945c084ab0f76284464a83391a66205c19f82ab0296291c01d890080c31e7c40187d50c9626dc40b82bf105a25fc58c845f00c227fa4bfc5950b8e14ec4bf8a2f0aae11840ef8a9a93ff0d6422f8deb08da33ac253482d806a126442387bb1592034c416837104860b524dbc5950f3e200c15586b315260a6c4ff8a3518aa30bc0488a1d150e249c4db8016946b1acc1558a9313fe165414d8a6b1826072400b82d50586034c51a87ba967309b42f84b338746014c594cb57077d2bee57d8cbc963b14f41c94b19997e32f42ea8c8e949f0e8c58e88d708e10d162fb85290d4104ee3dd890d03360d1c1a283130282019c09d8a4f05f6005c553c1e9154d2c5e2108644961b0aec15e8016831f063c47f4b0b877203a2450c5d30ef521a615b8d7c881f14a434f428b8b1a15ca01ac869081e00d443488170d720a2c40b48078d720cbe155832e8df71624104885f08c2201a178c6350c8629440d0834b128502c62518d8a814f08044de82f10696273c4a38a51014e02c435345d19ae60be45e643358c9630b201ac36510d20cd41ef87d50ba21eec01a886b004e1e7c37d85b50ba6311c43245d187be1f541b285d1004e1a2c450886503a615fc7038ab98b6a2dc22e8c3df0faa1e7c06985d111422d0443248a1993e21aa2e8c79f108e2c1a19ac86906ca17442ed88a110d6009c0f08847160e0cd43dd48a18d56197c55c45d18ba20d94703886b004e078437dc8a10df52ae62fb8af29143211c58383210f7517461b288470b6a174c2ec8ab910ca17443dd88a110d6009c58381e091431f540e986630d561ddc04e898f112a21d466288388ba3176455c845f0ba621441908121123a346435585d11142163c37381690a0117461908825134231ec1d2802c866b21a419086650d0e0cd42e8896d197d2c2669f880295e714a42c686a115bf33b444a4ad1921a0c1a283c34f0a0d0dde1bb88ff159f03ac1744aa387020c1c08d88fe95432aec54fc0eb012127c601f89f083ff0b1411a81fe8257004411881410255185622e858f0c89086610c83fc800b001430a424d800a0932283c0050a0d23de00288f686030014180423f800a08fa4b6c00512d901d60028074953b001465d4a15800a285254dc0051b092a3e0028dd8937700144dd4a77800a2fd2538c0051c0120ae002882a94d700145f642a7800a0a9a531c005154529760028c28874f00141d34a55800a29da528c0051a0121b6002886c9037001440d458b800a162a4adc00512b5291e0028b9c85e300141784a45800a309a51cc00516f528d60028b5a8f0b00143c24a29800a2b423b9c0050ee5263e002898e93cf00144f34a25800a2a6a414c00510510a4e0028292904f0014413438d800a0e321c9c005072510060028400922300144884391800a0e421fbc00507ed28160028a46939f001451c49c5800a28d244ac00511291f8e00287e2928700144a1494f800a253a4d2c005134924f6002893c8f9700143e5490d800a2432048c005012123fe00288fe936f031c2d049b58756108a4d9c7f700d301a43d644df89be2b54286499d892a121a4ccc0d3167121665ec8ddb179225bc33c867d059a00cc32c8858932b0c6c17e4825800a2092227c599089e2e524b5c58d0b12082429f49398caa271a3d1c5fb06a21a922b0c5610f4524b62b08ade800734a400141e183c2000a2a2c545000512362468002921f243c001492b9806000a014c5610051245e5cc80029217158469b49079b56000a475c9990005237e6aa8002919f310c00148219042000a466cc17000522e65db8002914f317400148a194e2000a444c96b0005220e5f2800290ff233c001487d999a000a43acd0f000521ce444800290db33bc00148679a0a000a42fc9070005213e6538002909b32b4001483d9972000a41acbdb0005206e68680028b17162c0014807936a000a3f8c84d00051f6641a80028a87150c00147bf9216000a13ac56104e91e264e280028f0f2a3c00147859686000a3bfc93900051df65d080028ef7273c00147779766000a35dc6bb00051dd64968002813b027400147739256000a3b4ca2500051a6e56780028c9f) (ReplayFast.packedGroup 6 0x1c2c3b081b3051a17c403b809b009a15ac081847909d50f7e288850d01461352151cbd90b9907d60908c7e835f298c23641078872131c288405f85422e7c64b85cb18c5009e013801700be1e4c40f81f5059a041c40e8811027606bc3d741f583ea041c02f881d004e1e4c31582cb187a199469c8687103216d45768ccb0aa107d6083805f103a005c01388110f26207c09d87af05aa06be332832107be34e43e481d3103104ee6ed899901a605dc167810505aa189c159801d02762b5c26d895301323254389413b95c62fca02fc01700be060c56e813b035e1f0c0698c56835f005c02f810703062b7409d81af160e07841ef87a8835f2c1c3e0413b802e017c0c18add020e07d443b813b020e07d401387db063a119c0a0882500da31ec151800b046601b418e86990286046c0d780b3154d0a8e14e806d063a0eac34c857913fa1ec40d7844305450a7631d8bdf075611c20fac1f5053a0f7c3ee429d80be07d400b818306da0ce4332832111561a1c5d288710b92318c45482b1191107d600b805f03c20f7c00b87cf00bd07860c18add02772cdc44e837104c634cc0c1837105122b7462b80d51725017e08380270f4a1e9c0f0866500be1e2c19083df0d0e34e43c685b5188e1e8202fc027002e1e643d381070f4a07840be8bd3175e22644e98b3700be098c26483df0f1a0a2446e86cd16aa17ac29a820f162a07443994107804e04ec14e85970f4e1d143c6844d0f421e444bd831d0282119c2da88250bc2041c0fa87cb050a1ba23a2c799002e1d1451383710982131c284818514222e345b447458f32005c371ca270982131c59b8a2a8b2f005c14e818315ba376c1b8889d04c6315c06a85970caa289c19e893912f637f426084c70e0e1d54026809b0b3e136c0818ad701c60acc37786e30c5d165e00b829d03062b746c18597002e0a740c1802715ba0dc444e826302761f7438380930e8911de23b862e8e8b0c740a0846718da20940d7806d0236050a2cbc017053a060c0138add113a0ce409d81551016360c28782bf0fba0c740a0846714d210dc644882518c601b4151c5dd13690a76013813b103e204400b87930caa271c619428f85461d5209dc6710d7e009c00b813b0f5e1f0c4bd80170f161ed45c48b370b6a0a1444e833b1272376c6fe87a90f7a1c1c0498c8f07460ea42298a7282772f2c55587a680f7040c56b807b00ee052c1b6828e820f0dc40b6869880c30c440c58a290526322a01aca51040a041c4814029930e354443a401780c2205c014801706461fb200bc061102e00a418880170276200c1a182bf006a06840d58091128618c44b041a182b2055c48f403580c2205c0148311053a0d0c1c180170f760684054879f01a600d4359886a806b00d40148061102e0a744bd85b516d6097209dc061102e00a4188829d0702018440b83431005005e0148061102e0a740968329002e04ec1c04017805205041948a2900ea047409b8745002d09ee0f585d70b2a095c13d86188aef378c49e813e80c31f5401485970bae16540f58a5b06ca01843cf8027054220e4008878907ea15dc106825704b2021418e8072907300a42cb81eb0b2a296c2eb80610f3e0a8449f80290096014400b8141046201cc12c47d58052165c0f585951145165e432836500c21e7c01380290542165c1d3883910060afc1ac8937086222e40fd89df10b5165e1b280610f3e009c01481db03d2005c40183f581ce16821d3c599176909d616183f480c30d9401480f700c209d40f483a684eb0184014831d06ca03dc030802905422e7c13a83a780520504233801684eb00a40368c9704aa16ac63d8cbe80c32b243dd80610fda034c4238101005208ec1b8836d04c605446df4061965e00a6014879f074e205c03087ed057209d42cb80350ce21f5443585f71bbe06f23eac2750b1a165c03087ed005224ac432842103de266c48d8c5084eb165c03087ed006a19c41d3881700521e7c3ea827510ca249443581bd056e24da13ac0610fda0e9c01a867103de1654517894910d61afc47185b50abe09d41d183a908a602141de8cec8b2f01843f68597124e01843f680290f3e0e9c40b80350ce21f544a481bd10ca0adc2df89cd1305252603087ed00521e7c1d38817006a19c40f981bc925700d449287d4924f082440149238b12316a416c6b3129220b4184491b8b26246a471c97b006923362a0820312551bce15d860f83ba0b6a302c593149d0e9e030800f0fd90c9619282d880531f5401a802910ca16fc379402980c21fb430283a703de0b6c320863d05762c3402585950ab615641148029131e183c04e481b8342354a379c0610fda00d433b86090572188c25182db10720724693460b85562a3a304ca5d08d9181603087ed0b2f00d443587d5124a21940f782db0c822c342ca899a874f0e9c01380610fda192c15b859705de0bac4e280e700a234f461145978b2e01843f680350faa0804302892310c9181643481ef0de5165e1d380610fda0adc32980270c960d642d089371b6a039c0758597124e375435186a90c0a18242fd80911a7a01441144597838616bc2028ce4874f01843f683a701ce0adc30543a780c21fb415b890314b229444e789ed02190b4e15b88cc80c31f5401a83a710d60184492886480c31f5403083a705a6200c43580270b2e))) (q (q (ReplayFast.packedGroup 6 0xfa461883c910ae20cc294857b109e1e1c1ea87ed10850b5e16b8be90f310b5e16b88570072372c2cb881080f30034429842b085a01e4618885680f301e43dd87e680f301e4203c42b085211c422a845d08f6210a03cc429084e0e541d183ad10660b5c42b807f07920e8c419858300f20eec3b4407f857a0aec38b407988ba15142108afa807300e416b86b110ad00e603c80391096003403f857d0b0a15fc419844b080e17cc30f898f09ee161a203c44b093e01e4226861f131e0a642788407153a0f9a226c44b093e01e42fc840707ce1c8454e4407893e01e402a809102ba14aa1f6c44b093e13b41dc877f153a0f7203fc07900fe13cc16b885680ff01e401c884b001a210c03f849f0906101c419407f908601fc385883280ff01e401c884b08960b5c42b84f700fe263c32343a1801a10ac21484811b86036c42b8af50ff900e603c83a1007220ca1d0c49f0746164c4c683ed0ee623a41d043ed896a11aa16bc00d1b8500e603c80390782124c24182d7108500e601c87e703de279a03cc661100601e447c877280f301e400683ed0b0d0fbe0f78a2e87db171c2fa86a50b2a2b7a1f4c57f00ff14bc22640798cc201e403ec44b0a4101e6419884b0cc20fbc1f683e900fe01f403c874512b2373a401c4450a411d1633085850e1710ac214842708f60f2422a88d88cc30034249849f108620cc1dd82d71096101e2038dc310ae245c3fe44078b0a101a16bc2d7001a1da42c3cdc310ad15ae0f785fc85bf161c2108968813b0ee44ce402b8a4a02d4290400d80562564006402b8056124c006402b813a119c3f3802b0cc22042015c09d08ce1f9c56e816d02fa1ed419988d3028a23ec16f802b0e2d003604e84670fce0fbc1f683e900fe01f403c856b0afa160c2bf883315fa0e8c006456b90860274203c42b08521d12193c44b0c410b5e2c1842b0e16109204ec407106600e43f382d710ae1aac32f85f70a521a7c40183ef00f201fc03e83e907da0ccc637832710220274279817d15b90276203883305ae215c355865f0bee14a434f809d105a1e64426884b0b0a15ac22a862910720e542a588478b6a1a0241cc9a108de13f4250456b8ad6210a416c40701ee0b5c42b85f70cbe1aac2948af30d3e17642e4877308be13e427784a708d9200e16b88570cbe1a1416b86ab10ad0b5e203883300721f9c18d8407106620b4401803905ae1f9a416c03905721f9a401c407106600e43f381ed03ba1c5c15e8b87067222e43fe44079006101c40887e312b114fe2a082030a7d205e1f283e30836002a401c843080e20443f187ed885610a44eb847a8fc7128c24f8dcb0f31198619386b90d0a19843f644078d72101c3f383270fc61a143f6c66319b21dca3f1c6b9080e1f9c1938c2a8fab0fe46cc47a3869220b23cfc3591b9106860ad81a08ebf127458546bf810a23da291c5950ebd009e35c80268a0b141435f41ab8a0a06aa0d6c5050359129e28284a688a7141422944ff8a0a13fa27ec50509f914062828500802f148c00b45278a4e005a292c525002d148629080168a5714ac00b41a38346005a0d3c1a7002d06360c680168323064400b41938326005a276c4ed002d06960d280168a2b145400b44938926005a28fc51f002d126e24d8016894b129400b451d8a3a005a228c451002d146628c80168897112c00b44f589ea005a28dc51b002d145e28b801689ef13dc00b44f189e2005a277c4ef002d13ce2798016888b111400b46b18d62005a0ccc199002d06760ce80168a27144c00b46bd8d7a005a250c4a1002d1ade35b80168d6b1ad400b419f833e005a24fc49f002d03963f1819f0d6628a43d1866b17ee18dc189819b15a217ec0728dd4804f1aac35b80268ee70054009800b0e2d101e01c8833080e1dcc23380270f3e1ddc355887511291e7e3bb835d131d1dce1558407002e00e441984670ee61e7c42b47cf862a1ae4305460d857e22e229fc58f077214fa203c039080e20ca097c1eb0ef500e609780170782119c2c687cf10ae14a4358888d00720eec30685730c72081c04e809080731ac401c47cf825e005c215842915a6189423d8be7108504be282812f0d16009c155879f9b862e1c56e86b9067205b418a8386825f215c233812f0b0a1e7c425412f825e0e54214842707911eee233879f88421d2e48787fc825f215c09784670a5210ac214862d08f61ff44218209122e2a342428cce825f2b740b6842b084e142c42b8429025e1ed43f188111b961e643a58843152a11ea3a5c49716ad1d1623d870b8c521132097c12f059d119e2158429084e119c314870b1066160c212884307920e5422e84708e17119c297884b0c4614b468e85b50ba619dc42945cd89462cca2b5c42b085211ea23cca9b0aad119e233884b0afe1132233c42d085211342b5858303f620cc23c868b1b86173423380268b9b174c35c876a88f3119c42b801708f21e646e5881110ae1e6400b85978856109c287816d02ee1f8c3da44798b2a015c23c881114160a144e987b5044a077c0f8871717a21ff223cc2ab1415119e1d18973093e2ca2226c429085a158a221cadd1776131c5be43f383062b741b8889d07e619f433c85111776216432c840d09321d521f9c18315ba315c06a8ddb06e2227413184c7098237c436583f31126278424c8b770e96) (ReplayFast.packedGroup 6 0x273c4a1863305d2039c075809101ee1a9c41884310e7e071c11687cd124a22ca218c43100e920c60ff87588d4f0d944d386110d7235b2308c4310d7220fa218cd770d790df61be8005068632621bec37d074e0afc1ba843106fa01d400280f7111220c407380eb0216087c11481fb040a080450b809115261ae430886a715f6018c032887d12ba296441d8841124a1f3252cc9df1aee21c24aecd6910c520c62508375057e25744848903086201d4002810d14b2012c57d883101212bee3b6873f1aee1d62444c37506fa0afc2ca8221053608a425b820500a202444a186330ab620c41c6487d81b635b441f862987661794314847e8b17229c44483e90b1621f445c83bb00a20a046b24af781a61f9c46589cb050e0a24571842a95eb16d40e9859095e719e42c284c70cee16dc472884d0da1224e249845d0c92224a56fc413081a0f2256ec2d515a72e340e8874a9597068c564c1910121014e02b8d7300a60efc44445038db6075c0e78502872311841c849e78346024236fc289050e10b2281c9e70dbd100e24f844b0a550d1e35e819f05562b241a3890d08a2149c201850295931af46224aa9893e11ca553c9250f812a3e4b8878a94d3167433b4a638786142a52dc30f169128ae515850c949f13442864a3d8cca009c5774a39862a28d635c82fc94671e3c3f280530fdd025e02b84a30229025604a80970a1d28ae050850a942f1af40d2838893ff136c02649fd804e221a0bcc02702f1237615588dd0d7a0e0a46ec6bd11b9248e2a28aa891cb2f142db82cd175a2d6440847818d7a239203ac209124501860a08c6d00ea04dc08e878100c127be42880271359278633889e08dbf19dc31386230cae1964167854b0cfa034420886df1785278643b8bc90fba27844f6c6db13cf16f42db8b81175e0a3a4f0c877178a073c4f389e11081279e2c286770c4e188c32b8659059e152c06886de93c321dc11d87dd13c21e9c06982cf1bf2189c43887ed0ced27863ee82a10b32015c114893f03921b6c438478580ae1e124d6c6f70fe908661a1821913592766028886c8df7162410486fb10fa05944c749d78cae19dc2cfc59f0b3a24aa4e6c5e91255271e1d9803b13b126de003846d12a711c424f83ae8def04cc37b8876826726dc0f7887103ce1f742df81c902661e9c4a9880b056e260c45c833912e2272c3e149b793d2202a4a9c953103d26a632889cf147a28e24d3cadb10ed26962cc844b07cd267635f809092e70adc104816510d925a62c682090ef922b613588a487ab12f44564133886621c44f781e70fba072409983d5108216145a7831b10ed0f564f783d51811254e1878132929311b44fd84a090d307bc004804b096e21a4112829904190096012802305a924f60e88abc927331b43ee48898b16039c444492f931e1872495c583168d249e0ce80908837155c20d8616923f243418248fd8ab2186413f8a1e91ef13bc20748ef83de30343bd434783160d1c1c348e3839229aa3d8c1d50732153a125c2b907060e1447f87b102ae19b418189a911f6092a46ec9cf034e289245ac383070a064c47f48a383ce08242c688a291570d8427b86a2912713cc243488d8a5221ca43fc94f0c3921d60c981a7012121ae2cc861890cb16fc4c1485b88960f92193c599064d216632484f30d45215e33587ca90a70154111484f862209341c181a7121921365d48549056a18bc06082ce87d316241f4484b882a16742cb45778cde04842bb484584be024227fc4b909fd210e5178cc69073117c43c43ed88ba163c1dc899d0af60fb2207c5f7081d02762c7845d013920ce52e8470905b0e6c38d846685471ac4142894f06d613dc589400d801a0a8a408c00d1be104ee006813a8dc70034371428f801a0a3a000c00d00011ff60068bb08fdb003450b47e7801a2c1a3f1c00d1bf91eee00689388f6b003462b45df801a177a3ccc00d125d1dce0068c928d8700343614755801a36823a5c00d11251d160068da48e7300346cd472b801a2da2393c00d15ed1c960068d22822f003408b4721801a28aa383c00d0e0d1c5e0068cf48e27003447e470b801a1c4a0c3c00d030d1b960068b748dc3003461c46df801a30d236dc00d16dd1b460068b7e8d9b00345b9405d801a017206ec00d01b91b2e0068aca8cc3003446e4597801a1d522c3c00d0e4d151600686ca897b003439c44bb801a1caa25ac00d0da1120e00686e488f700343704081801a0202235c00d0dbd119e0068724885b003436641d9801a0762215c00d134d10a600688b4884f11142954407914e08244e183ba87d3082443f43a189a612443ef432580260054005882485af12d44224087897612f4322407f83de23ba03cc9a50a4100e60f786da801b10a42138079109600344198585080e0e541e4400d80fe01e44258039064a210c16b83a5001a1f9c1f485410e2e0f543cc8dcb07422042006c2d7074a00e4192884300fe19040068853085610a42338541088e1c5c54e83d50f322f2c3da811f010e239a1eac4a3117d0c963ab807f80fe1f9c233800d10a610ac2168c310e96215a03fc40700f2212c01c83d50afa16142bf8833074a01fc2268b010072003442984cb0f6a0c9423687e3102111361d2863508c2117c1c88a9d0be6233a1eac407072a01e4425800d10a610ac2168429084e)) (q (ReplayFast.packedGroup 6 0x50434c876c8c232f24430860f804e2142218c10b0f72218c15b8bef03e6276c3e9885d124a2182085c10b0fd60adc16d8b8f05cb039c0d6410b800a2054218885d05ca12844e98285035a039c08587230eda165425b4431800a2054431843109422aac0be886106e2009c44c8b370676045c14488870fa510c600282e5102906b612481ad094204440878051159106b63088005102a183c088810f00a2048c0d68c530861183e30887b90b42218c30787eb15862aac43046118492259c6a48abb0122314c3b6460f8b42218c25189d31556226443083391212183c54c810d00962092307c2e90cca16840138285057e1afc664815703420c3418f85af03860fec2d584530c390b9617280e715320444056812285cb218c17280eb0c1e1db4025811502da1afc1b88091050a0814627821f153627d2307ca850fa6183c1b8836d050a0a24143833d022e21742ca829a8c1f05b408a85070a270144048450798c2313a172c43112120ce41b6816d02260144172443199c21db2178cd3f05220844289829102de192c10882cd03920bc44e9817d1132141c14283390ca6188c10f81fb0aca17a435486a109a622c421842f182de12845df82f08a0f0a4416681c902de192c2d083590cd603ac17889d313f60a1443082290a0e1a842ff8e068a2705bc15886270c5633a449b81fb0aca19ac1ac864b0bd21aa419a85070346144c08a450793f610c6013886085e31284178416f809601440b7876c85e3263c12c876d0096087c08a820513cd0b9e1358c0085cb0924171c35701210b5e2f289df0a6e1b02091c2c302450a46161829101ce048e12481230122032c1ab863505d90a4602880e707ea087635f810c84370acc36040a7814e001440780e70586086c420864b19d20bb402883391a89086e16180e711ce1a2c54c86bf0247048c1248090842b0a44679416f858233a2053c211014e22cc0b787e5042a1cfc10d821d05ae20fa12cc2c11a2a0ab4674421b97922a143e64215842a05bc3f280a711661654108801904b2210410d87cd05420b5c41f897b0a0616d43d9831d192d086e0e98b4111521e6c10d898285af27f43e6425980960b943e682a1043e08141088d3f03f614bc2b285a1106e17a43e6864b003214bc06d80eb05c602440328031072a0eac5d6854b12f2073c2da8259125a2a34269847d08b20b5c22b81d9001613f441f86670d621a02172c019042222a415982b503a62dc42e08bc30f3508560b787e5014e22cc10a873f03d21f34108821c842b07240d881db0f9a2d044c189130046104c5e182b5059905be44089e8814f029c3f282b702de012c307873e82df05bc61b873e82df08040ee8224814f08440538051055a08a44a3822703921cfc0fd81f103d220ec3e6852f13062f242da883f004e36e2053c16f014e03ac0c884a1021d029e0b7898f0122081411082270392029c41d8913094227020b7c16f131e02441028227189e0b94124416f800a203c1088215107605bc10e87cd045a1cfc10081db044108b60258a4a843b074c5a0879b059a260c012821b856602fc6b1416f850a0a844e987cd0f66074c5e482cd06d620fc158833902dd0856002880f006a1cfc25b8285131e0a644e980eb15761eca108c0050afa160c2bf880f107600d405382110e7e12dc142898f01d626fc08642118b0615fc41d80e7058615f405388e7021a055c4c78227040a02441fa86be814f00d402580510e7e0b0c07380a704220ba44738161024b0d5404840a7809600d439f80e70586014447380a705da332431981251085029e02880a702c208841028090814f039c161898f042a05940b08635019500d6100829b131e03ac1ab82e8800b001411680350436087405382e58c6a042c236421b806a0014116810b01ce084454d89f518b5001600282f1120200d403a85d104360b9c0f881e91036036c07588ff0122089c0fd82e51356141c308886310ba1f4c49284308c2318a43e6883b1082249430842f1806a06fc4a388ff069a2b3a173c2ab0436089c0fd883100ea17443b6873f0c52036c40d421b80ea17441df883112022944251898b1782244447f8946800b1664173883104360bc400285070eb1001603a803503b6077c0ee85070fba21c400287f485e3086c418807505f22f34173803505e21db40ed81df0fa6217449287cf10c10bc643e8d7700e9086e03a82f9179a0b9c01a81ed1036141c43e821b0fd635dc3fa421b80ea00d40f8850703d2222443887dd000b22bc10d82f1000a11b2457c6b91bd221da10dc0350436093a456cb0f115a2d42444c075006a07c40f482f9179a03dc6bb885d0fa624943e78d6c90fb0694250811485cf00d4418887d0e7e07c4173487d806a077c173483181ce206a173c07505f22f3441b8035043620ec2838841106218d440d846d05ce0014250838107121844492865513f622ba418c0350426316a40dc90314a20432116c035042201444e782e8806b00d411682ab049d0df62ca87ee86ef188c2b2418f80ae12940894035831e00d2116c37d045a08141bb46a787662c3a218c6b910c10dde528881b153e043a116c2bf00ea03dc1bb82211ab2087c02b804b00a233a44e7894305d218cc07380eb01221a9c41884310eda071c11687d3124a165442e443180ea0afc1bb8221043e015c025805119d2) (ReplayFast.packedGroup 6 0xafc10f862b05660ad463282e70b1208244c0816513b10b9e4ef82e71255087e14f8063059e0b3401081c9039e087c29789df076624ac6a782e6843f0afc3e48589041222e44c0833900a2223c10f429f8f921f141f387cd09fe1e3414f82b712be11946d78339067a0cec0ba88b906e2160c383803f01460f441ca883288cb272c4b887a8853f1f1414f81f30fad0a7e3e484650fb613fc3c687c512aa1ea4394817507ce0dc44e5826306721f744aa87a90c961f34335829f0fa6117424984f319461aa424382f90ad90a7e19c8b810a8e2c9415b85530cee19f431284cd053e22e22a9c5850fba192c2de84bd0e1e1d6c35883410be2000c0a88c5e89ff11943ed87c5056e0b6c27f87dd07ea34aa29fcaab094113fe3e2895f1b6219544a4848988c20adc52282da88cb1f146b8895e87cf1f1456183e6888f134c26d849f0d6e01f2218c57b0a7d102629e891a87cf1f241f3878d0f8a1f6c4af8db10e52127c30443fd8d6221621f3c7c5074f128c20442f18d620d12172c4470d2d0b8623f86250f310a7e1d98d9108fe109425e80df17090966002878c84530f9c24a83be843b1af443a8388842f03c424988d483f30afc1888c5b035b0ff437341a38d7a1654228861f0c4216a42b0419185d20e2456681a702b2001c00881f9043e29ac02c416182be12fa0adc4470b6504262cc8108808b128c1d28b6d008904961dd857482470e5459f41198346354a088c1c90aa5043638184ba806300c4250810d00a2044404880eb0322043a088c0310221044e49287f282231284283410d806212845df81150346141c048410b897a2e12084c057094a216a018c03101ce03ac0848595131e00d425b876e821300c4075810d01220144084810b10d9042603181090fea136c01880db08fa189434a82bf06720442086c06302121fd401880eb01ce043415f8355022322e46bb85990fc904360318475021a015c02583bb0fca1dbc6bb8834821b08144c78226821300c407580e70c9604240868091138a33a410289bd0c861dbc5b28470821b0424031803101d611d4523810b80a21fbc031803101ce11d41df810b0fca277c0fd82ad044d042e02884a313160f943b78201109104262cc80630afa1a2c3f7803101d6036c23a87e5148e263c4ef83b303f62d4424085e909a61374084809300a222b410f859d14f5042632589c51bf633a2018c10b12120ba4102810902162424018876f05860bb4325812300a20872018c17d00c6042c43382e903f6012c086811109461f942c181130c960bb431e8119199202a401889df0fdd00c61d681f100610466325858300c60ecc0ae86a90bd215a2089c06310f6219c3fa86bf09b62f8466487d102f617b42f581470cc104263d58109157602443b784610231042e2d0810b05c20814092810b040208143b7804b06ae2674086410b86aa042c089876f058609d4325812591ce058404886bf1531044e03189191106192c3fa83570122014435f8113094635dc3f2410b8b42012c086815b0d7e0492031c063092e05bc0d6816d19f6042a0d6c16f00c603b40898a7900ae01444e48d59040a08241148090831f05bc031865101da126c0d689c91ab208141048217120a02440c7822982d20be4537421780a2068c08941ad80c6126c0768ce082df1c64031410b80c619440768919000a05bc3b882c313862a046b38209093a0be4085416f857e03b4025810d0ca224142d086be8217359c24d80ed08ca032c24881610b4213fa084cd490f55018e08480630582080449b406380c60424325810b04ea05bc54d8225043e192c1568c230c0e184c4e2863d0d41042e0d6810b10ba1c8c03182e5071a006410481ad0452085c63587ea842f042c10b885c84530424674808300c60b9454d8a6a835b04241fa806315360e343e9810902de018c1ca810b10ba04240028815054209bc1d382110a5e152c2da81ad0f720bc44f487ea835b0a8410a86e91541018e084864b035a16342cc80630fa60964114821303d209d43b642298212096414f87eb056e33a41148830853f0424002881505220bc40b7876d0f7208540368047154109660ed825880c7042432581ad0b1a1664031827508620a7c3b6443182120b0449b429f835a042c42e858d0b32006461b87eb042f074c24440638212001440a82050402085c10989e90fd60a44178876d0f7200c40318aa08453019402341ad821210c439f8ce9010601441148c1d053e06b2114c785021233a43e9881b035a001c114483187ea1db240dc10919d201441568946845301440418019131e08a40e48b8f0fd61226085885d0212001440a80f705e22d0424482cc8f0b04246748083148d1cfe16182c10eda1cfc3e982a104591cfe085885d0e470adc3f582b1115110c6084843119d228542278611877e0822218c64305860b045a5876c82170424325810b00220b0410081df02de308a085c10b035b0a443b6410b821604241578ce8821707c402582ad1521042608587b9021221744b381ad01d610c43b6820103be14f40ff80910b2a02ba218c5951835042608484310b0a15fc3c288368863042408587b908621fac30887d303a62f245b88861154a16d46264611835a259c18e814101d61db44a7806d150607a464b825518f6356a084c10b0f7210c43f581ad12ce042430887d3063a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bf43a3861309d611ec04a8289030a10ec04c80a48c2705cc0ff83c30a1e16960aa836c86df12f42a2836f0eb61d0c14485f109a2301c33043d58476151c2df892514862c941ea400d8a5e16141d98a130b4a16fc4c1800d039a177e37f81fe8b4b16144ef852f0766158c1358a1306660e641cb85a5051211640d989830b72151425d84d50e861c4c52744598766158c13581ff18021c0422c808108fe054c21245a58b0a277c29783b30ac609ac509833307320e5c1b785b9130607346008459064e030c23f436f897a151425d875b0e861c4c2f884d106de30fc39543338a5e16142a7854b0392074c12185bf0b7217042d2817d0306184c25e81350766284a09ac5df0f220ccc09a87c086670ccc6ce87f2866733e43f583331715184e0c2817308f6181e2d4836a8bbf018c4f4878e8b5309b465445a58a5e16142a5854f04860dc22d1c26903f916863258649100115d62ef8677157a189c2b6c1d1059915a60c689268ac3174c33285610d0102de05b84528ac3009c18d87e0824b150410585890c9e0492204c1df081102be0578343057e2a8a27fc0270d0112e619084b889f711c42098472897328d45ff87e1004e0bf2209c45d094d0fd633682c5195d081e1038a0a84970c3c12543478972058e0b184fc868b23cc435407b80f61f1a197c49f10710c9e2d285a2804717ac330401f8736008c00f810485c7294c33a85bd097509de31784ad0cf1098629e82c50c890866189834680ff151c15c807f05b5023e250808e8303195c32c846681cb1af445a40af8ff20afc1bf8a2904ee086203dc07b015e36343e240af81ca02ba080c58d0c3d03961a1807a815f02bc3ed8027065e01ea057c0af0fba01ec164836501ca0014479848d03021f342c182610fa60ecc0808d771582151c35e81fb0321098603d865104c20a7e627821c84c301ec002878d179620bc3d4418180f60d94479848d000a1e342da859904b22f2c3d481810fa6194441742598d7a0c9a0c0c5b50caa2c5426d85e90b3a17b430d84370a16143c20a84c103022b5457f41c58d7a067c201415f882610341e841018766167c56f859709c2363a072c0af12f61f72057c10100f6096455681c50fae19ac325807b069e1acc35184d3068a17540578d1d19461f3422a845d084a1f4a057c07b01ca1ea435989150bd2192c5fb834f015e1f6c296815e838b01ec0e2883d0c72243a12cc6b30cce26120e2c66b00f614bc05787db0d66192c1a78bf7122a17a407287a902bf057c5e5825882bf1acc1a2885910ea100c3e9892b0f990406325807b069e1acc33486a30972117c325834f0d661a8c15f80e5194607143cf40af80f61acc1a7865f0d5e1ddc48a85e9147a1f5c2bf852f05c631c427c84fb0b6a1f4c4958b7111c61f3203dc7c9053e02bc3c6815f0fae09843e681010fb601ec3ee866b06b2192c6ed83db0eba2f642c284b709fe333c1fa8553122e14a468583ba8aa714bc2b28bb904d20daa27fc1fb12ea082225bc3e70be101ee6ed83db0eba1d043848bd90b0a140c32a897b144e1f8c2de84cf095612b43488c95142217bc39386cb0a5e10941b8803d013618bc159807a820302bc3c6829f02be1f5c08087c888cb124c5ab4261853e09843ed80af0f921e340af87d70203119430787a901a605d45d789cb059e0b54080810515c60dc415981d715ae026c06e446588ca098c4e5802710a21ea2232c66506d60dc419d81750fba3534669426182be1f5c057878d0f920a7c2cc8ddb07b609842c4820907ea11941b58b8906720cec3ee82f18cd60bc2232c28504c622740fb844b0fba105e358864687eb1c24057878d057e1f24393837106da0a3419c809b19560bca130cddb07b61d745ec83c10afe14bc1f181d7039e1b1437e82610aca17a41f387270be20dc44bd87e3050a16d4225861a87cf09b4132836a84c307f4134826085c7275434041ff8ac607fc2b342018d8a158c2b386fd03ff09ac0fe415f8f920a7c057878d02be07fc3ed8595057e25ec2da8249040218e458885568493165431a845f18ea25fc65e4201857e02bc0af829f0f921e340ff87db144e080410f87d312f610542da85950a8e217c1248633124234740e487cd16ee167c20b42498a8e11b424f84710f9a339c2cf84a90b2d087e22e849308d908063e4829f02be02bc3c681ff0fb625ec51387e70f5219542a382bf0982212c58a86910fa6134c22e865118ee339c23841ff804e21443f387a882cb376c60082b31721057e3ee859502be14f40ef8ca308be210a0afc0af057e1f74325897f0b2a19ac1ac82bf126e307c2d081c3061a374c0af80c714aa263c3a681f1189102be15f81650fae02bc10081ff043e1f741fa8ce90e9a0ab425b421f82ca1f5c10f80530f99087e0ff80af040a08040fd81650fae087c0318d77159617942968a9913361d320ffc1650b2a1f5a057c1650fae16540b287d7015e18cc4cd889f049203ac07380910e9a077c0ff424984920b8c17440af84ea260402880af127607c43a6421f8b1205ac104827513021efc057416582ca1f3410f8589041215ec112c89f1301087e0b287cd00ae018c23a829f0afe0efc251821f0b3208921f1c2cd175a2dc415982b5004a358a112c22507c607245d5421f80ae2f3c0318475077e08043a685991315059614f80630b0a) (ReplayFast.packedGroup 6 0x13ae597807a845f08bc03d425584aa01ea271c58f0ebe0ee402b857b0862262c48844d980c61fda0d7c1af00f512ce22585930c410d8e1b1807a896312d4398416392fa058c354430181861e4a014c029100e1e4a014c0c30f4e197c3558029167a1e82014c0c30f4e0d6435085e90d46000c180857f0a5e1e5c2b281fb199e059c4c78a770b3200a40e4885288b713b429244598afe003421fc1d307c50c061ac864b0602160c29782bf185a17a4574441b8766277218fc16b0baa106a180c64b00050bf6526807a83cb15ec3c340c386021e94061868b087e1e3c01388510f160bf418f81e50f4110fe18087a50636257c3c8443b8b92101e2ec83248603195406189fb170619e44bd878b0b6a031403d840708760db419c8791063a050415f8c891afe264c03883f7060205144da80b50f9510ee1b385090d29101e263836b06e20614284872b0b3a30c2062c3ff0caa1b8c3fe871306e1030e1ea87a5018a01ec32a897b0b6a0ffc061878b080e0ce43c8831d1afe0afc0a08577132601c43c18145150614744da44078e4a1a521ffc655182a0cec0fb40c387aa1e9406286550cf21e44262897b018627b4097c07b0f1e34b46ee40c392f610542da807b0caa1e842cb884b1bf20c4409783ff0d220be43ce80c316b90ffe6fc812f13ae1e5a062c791057e0f543d2897b0b6a24943d086550cf209240f9878f07fa1e5c236849301860eec45380010766284421284811b220cf406280e10dea1d521fec49f10f10f5633283d50f421adc57743d58d6e1a042da85db00f60f544ca878e87ab074c5b885910b0a127c3cb431f8f4e05f41b88b3706da0cec18d831f0f1e01ec144811683cb079451e878e83cb07bc0f243c58bae01ea1e1c8c500f50e6635b868086df00c43ef43118b2a2d82152c2a506220e1a0f1c77d0be6163c1dd85728027078c03d400b802a002c009838e867f15041c941eb83d601ea106c94704190cce26e8b5e86570dac1448b8d0e2e12d45c0875507fe12ea193c7ef0b0a1f92173c4c71b8d091625d8715067d090664a8a2b08f508ae20382090fe107f6152807a83770c4403d41b9871a156a0a7c8fb029d063e195807a829f234c60240a181a62d0204cc03f079e02840814041808207540e6852f0b0a11644ef4041829e02641cc8397050e0ecc29785850ac6260c1e785b9031e01040db848f096e22943ad84e3018106de1d984250902115c06f8660831f16e41cb86d50dae030436484570849053e29785850a9d02660068397087e1cb439a872f050e0ecc29785850ac6260c39c85b9018217c4271865d067a1a5202ec52f013201744ef858506e20a240a781cd08b1053e2c2836d029e04c404c89df03f614bc1d98563001a260c43285b5036e1ac435b8877031e20220dbc3390bd231c440489890dee063e3478d74829f14bc04c805d13be16140e982cd06e20acc1448458826302642c283b30a5e158c2f4805d13be00341b88285051211640e6898310ca16d409886b70d0218742228ae4826314bc3f981d3059a0ad415982e68133003429783c100ba0dc41b68289013204c40a78863124a218435b88510cca063c3dc87e70fd5053e19c800d0b0a19ac2d0814e831f0c6c342414f8d6214bc35186a109de17a42fa8cc10aca07ec500823b10c237a40de8b2d0fd504d624988c28263003410f409985f204d43c883390132200424d864909e6121c31d83fc8133202c36589250262026209ac18f0f3a030c4ac413183a62b12061c4930f3903062dc85c1097901762c287b0801b003402e889881332c7c404405d826a0a1c006817d0b0a0ccc1cc83970a5e01740618b3702aa053c28783c31582158c04c89830b7212f43ad8b388133073412081fd180204c437e80bf01820c9c25e405d8b0a14bc11e809900b9030e1998135050e0a2421686ff036e0e5c0618660836f14bc2c2813505120a1c25a874f001a05f41998ac113be15941e1843b0a1e1a3c275413593a6003202ec3c30ac500362c2800d050e14bc303400d86660e5c297858500ba158c2b283c3001a1bf40528511047a04d426887430a8a030e2dc80c3130504d62df89b1018707340fe400d8b0a0ccc297805d0ac60f141e18565001a0e641cb81b703761c0437f8703045618bc0dc86c5056a030c09a84bb047a05cc0c2842c847b0dbc28841358b7204d2115c22b08b612f406080c50b722d0409ac98303922e345ee8134837716142978333072e003402e8563078606dc2b281bb0c5e08ac25e85b90b4e16044c1823d03922e345c48134836f1cdc0db84bd0cae196c26885110a1605cc3898a18845712c4256850a837706e40fe41b7896612bc285409589ae2d3202ec333072e0f540068399012a0fc421d8173030a060c05288a500ba1c1426b865d0d2a0d9c0db81c903a604d20dbc52f045609140dd81b70c5e2b042568a6288770ccc1b680998b0a10ec1f8852f0b4a1bfc04c88a50d1e1a34286850f095a0f0c3178ac1037207fa04cc5850a5e136404c850d0a1e12bc25683c30c5e06e456045a58eba1b2c2f8443b987e10ec1b7c4ab0a1d02660aa80990a1d02960b9818508f50256199839707aa0dbc2dc85850a5e0ccc1cb83d506de17ac0068983039a025439b84d1014a05cc2d2850c814b30fc2f584b5085a1d3c37f84eb0a1602661e181fe812b)) (q (ReplayFast.packedGroup 6 0x19342f4817708ea0eec2a181a30c4e195445487c1147a1ef20d1cb150d22111c27087450f8105de2c687af0f5a19342f4854112d6162446687c300121ee422e8543120e1f040628745144e1954255869082a7164437440818caa0ffc513833d0e56020425587610bde1a42099c7ad029e0c6c3e082b9062e160445c87c305ee1bec49287bc821715ec02b84310ebe2442057c64b115502360a9810a80c3137c0308a7d09ae02541368a2b0e150186233896309be12f4299824080bf017c03081770f86060c40f816d10160c4c0578a2480c30234438806110ee017c0b681330fea068c40f81750f862f2449c41a390160aac35e805f02da093a046c0f70d36202c046881f05560a944e781a30455004e0098362811b017c405869b00c221dc2ca8c1b07ca077c1c8846d092611c41ca808c87cb202c2ca805f0d36018443b83e51832156a1f2c395043e02360b8817f1082218c1dd88a70b060ecc4eb83cd01fa22b2030c05f13de1f0c0bb81750d5a199440f816d0cb62bbc201899f10e221041f287f480bf26b402f843510ee2f2c3e18ddb089a207c0468b8304320182226c05f086a21dc6ed836506e222743e387b50a0a0a1443880d50b2a110c38b852303d61ce41e283a911fa222c2294443971a2af4221443580be27bc3e180d3047e1ed440f423f900e202a10cc575171a2af42a286d0838b1114702405f838a207c02f80d30f86087c10c405f838a207c02f8871055608fa152c2ab0b2a315410e423f85aa0724082803b1521071611f805f10e20714420837105120a1c1b6803d08560a9440581650b6a174c2ea85c710ee0c9433b821f0bc2117c31187a30bca217a152c1511016059415f8249043e1784431862910bd08fe02f8871038a21041e282a5103e0dc4142836d04b2034c3e1831d028224e42f08569047e08bc412806d04b50a9602f8871078a1af40fe80610f86034c16a880b03920d0c1528875037608bc12b405f838a21042a3805f103e1af41f281fd086a01843e1443581a61f2a1f2c58503a6336c5b8887712ae0c544fb405f838a017c420858506e20db41f281d317ae2dc443b89570b6a13fa1f2c33904b2034c3e18579063a24e43a68c89031a15a4192822f00e21b2212cc263020a2b8c01f870680bf21042c28547072a00b45d681c903a6017c06982cf0f0a18ac43b87ed0a95017e3e1831d02821a3463d805f071907161e0869b10e216640e2847507da15fc2978ddb07c607240e781d703a61b14150871d076a22f42b341c58d3621c424f81c510ee009c6388af50b21071612c869b10e2127c22583e501a62a9459387c3038a207c1b68bc90f510f9640582d5020a07240e9803b05420f94308822284b3113434d8871093e112c1df857f0a5e0f941ee803b072a2a74489859b039e075c0e98ddb020a10d436386c50b420a843b187090dfa09642818553103d113624f8aa9089a11b23e6c58912d11a6e24f844b0b260e8c6b5832f1026263463183bf0baa1a6a3e5c87116821e323e4c70510491f1e6ed83db0dc11f161b28a371365069e48681a719191b863708c83030104f608f813c8f63287c30d47a9867207d2094cb11058e22440948ce6844f018c400420d841a089a3d1c8610caa218a3cfc81f000a1e9a2a9c57f0a5e154a375c1cf03ae14bc2bf82b512c61b14384875d0dfa140c2a9c36b06da2ee404f8ba68a072ce42d18564817f15fc5ec852f1792244c16a82cd004a0acc05f89630a061d7437584b70aa605942b245778b3a0c9213cc39108d909ce13c827304a90c462bb878680f70c4403d42a5854a01ea116c22d00f507e60fc807a842b085403d423b926201ea0c8c23b03210186030807a8f3321fc03d478d909e01ea3c4cd0700f5013e027807a8f0f264c03d417982f201ea3c2c9fd00f51df6451807a85470a8c03d4777911a01ea3b6c85700f51d3e11d87a280bf017c03d412b825601ea0fac1f500f509ee13d807a8e9b299c03d45438a8601ea3a3c7d900f51cfe439807a8d331a6403d424d849a01ea184c23b06111cee4b6807a8e7329cc03d41bd847606f239bc88500f51cd64dd807a8e63357403d4047808e01ea397cb3500f51cb6443807a8e4728b403d45238a4601ea38bcdf900f51c4e415807a8e1f29b403d4705992e01ea2d7c23b0b5d1c06499807a8deb2b6403d46e98e7601ea153c2a700f50cc6198807a8dc732cc03d46d58f1201ea364c95b00f505060a0807a86470c8c03d46bf90aa01ea357ca7f00f51a5e11d891c8d1b30ec03d41c38476070a32eca9700f50a4e149807a8cb72afc03d4647950a01ea318ca1b00f5184e11d8a1c8c0f253c03d45f194ca01ea2f3ca0f00f5178e4fc807a8bbb258403d45db927e01ea2ebc7cb00f5019e033807a80cb019403d4295852a01ea119c23300f5173e2e7807a8b9708ec2f3406d80da01ea118c23100f508e611d823884b7096c03d407180e201ea037c06f00f501ae035807a8b4f178c03d425784ae01ea12ec25d00f516862e5807a8b3b177403d45918bb601ea128c25100f50c5e18b807a83d307a403d41db83b601ea150c2a100f5079e0f3807a86530ca403d431d863a01ea19bc23b066d16061ac88b88a8b170c55e81808a3b0acc56e43fd874625ec2da8c7507f908ae2c4822a815f0c4c0578631105d142e24984f30a49) (ReplayFast.packedGroup 6 0x1af40fe83c503d609ec03940138026006c00a897b0f861d3c32587ac8027006c00c80150d7a02ac3d580e1002619e44b7856d0a89004e00c85c30b7616d400d80130b0e12ac256816f02921f0c0e180370f65052600a86bd0e9e19ac42c86330f7234740a4416f802a0ce41a48a110f85039635e81a701c9038600a8ddb0c161e2a055c01b02de274200dc01506ca296c0098019002a1eac05587c301c20e541d187b305f2160c44987b91a6a275c0a683c9079a19f433c8a21081a006c6a78181157a06ea070c0150376006400a80ab0f861ad43d58013171a19ac1a488590f72038433b867d0c4e0b340e4847308e2181446b87b31a6a15f40a640e18032005405587c30d6a19ac1a488590f722e343d580130b6a170c070896f14820b32070c0150d6a161c25584ad01c210941bd84b30f6502ae0098019002a289c05584650f7206ec3a284ab095a10943d981c38b260ff2055c01503760e8c3d98a27002600643a284ab095a00de212821f0f71004e00c801501561f0c32a8013144e25ec2da81bb006e1d120b7c2bb057a0abc3b3401381561f0c32a8019002a004c513897b0e8a16d401bc4ab0d2205ac2f48780802700dc0b7864308be1184009812b177905be210822b0c8a0afc3d640378c7a18ec33780368157006400a834905e1006600c83c5003200540dd81fd02de095c117807383fa0974291859500e60f0c2ac80ab0d661ec20b7c01903d5004e31f845f08c2004c3b387890b4e173c3db4037845610840b582e50faa1eda00cc7ad170600643c580370f5602fe6ed894d043100de00a836514b6257a00cc005002b070c00a87bd006e1f0c05f89250f820064332816f0f56311c2da839882df00543de80370f8605bc05f41c3802a1ef405f87af003200dc3e184590f5605be49284e70f8100de01b80bf002a1ef400c8b1b0f82197c66981c3188e0c6c3d5403782de070c13680bf002a1ef400c852f0afe15342a58037039a0e54208824f08ca133c1e087b90e8234d42ef426d817e00543de80190a5e15fc3d7800d0a9a152c0ea824f88220e6c416871b0e822e34268416f895e12a40e1816f0cee1f020b7c6ab02dd070e05f80150f7a16d42df8e070f8107062a6854b03aa07345e1416f9252172463e40e18d62142c20181490f7102fe27580150f7a0064297857f0f5e1eac0b78bd9017e1b845c18c830dfe12ec25e870d0eb60384513896f03860b32070c0150f7a1f1c3c58c8317061b8400c857f01c219cc5798129909a0f8a070c0150f7a2f6407080190a5e15fc2a680370a9619dc5d48395105a189405e84730782125c09487b8817f00543de87ab02de2f6400c852f0afe070405f854b0cfa07fe2088586817f1eac0b781c1002a1ef43d78bd9003214bc2bf85bd0b0e12ec25e8a270e061c343ad80bf0387154c0e785028383038400a87bd003214bc2bf86590cf212ac256862f0596244c1f18395084a11cc24987b882df09b43d540e18f5e00543de80190a5e15fc16782d517b21eb4313862d05660ad40eb8ba90d8a1bac38486d10dde1bf42a981ff06720cf41d881c10f1603840b781090251070600c80150f7a1ebc16a82cf17b21bac15a8ba90e12154c36583ff030f1c9c49a416392f619543498a110956212a094cd3508fd01fe0b88706802b1eb403f87ab002a07ac00c8717078a1654518852300f6156465e83ad0c7e14f41c984a90f66160c2a3878502521f0406d80f10f7234d4170407f80fe005600a84330f550236046847e829b36442c3840b19a1052621287b2802b00543d78019147a1f045c680c50f860fcc3c581490b2a199c29d85c70bea16cc518898d03822a6c14887ac82931ebc00c8015147a1f045c6814d018a0fcc3c582c9066e05240c384970f5e03143e1866b00321ee469a87ad057e192c1ac88f1060e070c0b18ccf0bd2036c5a8414d859228f419b87c1002a1ebc40980c50f5a1f0c15f864b06b219ac47883070612058c30986010a7a34720a4c0150f5e00642c187b30b9a1e2c6ed818306da0dc43da80d5088628f43e04015859228f419b87af002a05241b58339049e12640bf86cb0299093e3c584a1030f16546c388bf0ece14f40ef88f9108505e60c38177893210b200ac2c9147a0cdc3d7836d06e20ce40bb85950dbe12643c584a11b0e22fc3b3853d07ea1f5447c801482ef0ce419e814d8f5a1f0c358864b061105263d78a3d0f8200641b387ad026605c40a4814d0f1617442e6890a82670a1c36f84990655006609987ab003205dc0bc81d30f7a10840b5899b0ece07243bd8ae710860cdc34b41798f560b3431581790f82199412780270d021ef42da85d90b92154466587b6849f1eac0bc87c10cca0b34158822b162e0e441d686ba82f30b3431382b104562f2433b87bd0b6a10842f0864502d61dec230847880df0eec4b5401985ee05e43de81330f56093c0bb8671059a189c3d686770e8e16d400c846d08e20e545d685850f660a8466b83d9093e245c28240198c4e19dc2da845f07221edc00c83ab00de258c21186e1088905e609987ab049e08ac0bb842102f21f0416682b10c4e19dc2f085b50c8a1e241c842f782a61f02127c24f0f5909b63c287c0849f08240e4858d05420882115c5890f5905e609981790f55068e1e2877a82ef150409987ab0b1a23343e187ad12d6))) (q (q (ReplayFast.packedGroup 6 0x57c3638523036206d41d6882503b201cc044865904ed022636381b1075a0e440d981b500260a3c2cd8657197a19e4399813d099e18a403387430ff6120c044884480e70f140698013082a103433c80730ca606020ecc01b078a034c00986770cfa194c32c86570b0e102c0398181854e1fea0afc171002a1d2439383ff02be19dc33e86250cb206042748411081611f441b858307a1057e3a987490e8205dc274815f0302133c33c415f882a19e4312847d106e160c0af417787d605da0c3c015059a2ddc313896f0e821d4c33b8415099e05de1f885c48267068c3b481c9006a2ddc36581f6810305bc0bf801b043e0eec0998769006a02044bd413382e205dc099836a82ef034c10f80f902fe05dc24c86cb006a160c0b8817f02f20f9c13485a906ee1a9c29686771002328c2da82bf049105de19c80f902fe087c00d88370bc2126436580350ff61ac43258a610d46134c277847d197a2a520b7c01b043e0eec069801301aa0dc41b68263067205bc081809b00660cf40aa80350ed200bc24c8b8d0b4a05940bb8583106e010c23e86d90c4a115c3aa867682ef15941bb862b0cee090c166416f86da03dc00d837104c6054401980930512148c1d680590bb501ce1e280cf01aa1c7c5bb86c7039206cc3bd82d707960e5451f403382ee1c1a00dc32f093e0e8c22585931ad6263400587d50c7e268a00ac7c700360b3c00a807280372f64313896f0cee16f400d82d501a6161c254867705aa034c00985b517920a840a0831d0f0e1f2200dc6270cee25bc1598bd91792376c0eb82cb07b60764255801b006a0ffc50881870d95006e31386770b6a2f645e4868b0d621bac3bb401597b22f246ed812d059a00cc13e86230caa196401a82910cfa161c208854b0b0a15fc00d82a30d6205bc00a876d0ff50a460e781d884fb2f6433c86770b7a15246258586805f050418e802f0cd62cc441286990ad2147c28a822f14ae1a8a13dc4f3006909ce25184e284db0014402424f8c7a278a11fc0d30972004a05bc0b70c2d05160a28012845717e413e8572845312c421e41cd939e0dcc2288620819708a41f0408781e2117404380ca835f23043bd41ab909625ea040c1f70b8616ec0404139857e365a093c6551629039618780e481db1fec15889a881c311440ce852a815b06ac33186b70d9e001e0d780070fbe06ac056810f07a902b6056803501c21adc09c40e18356198c35b8c710b222cf40d788190fc2074c0708585101e127c47c4007824e1adc59e81af18e2127c2da8591000e20643f08bd5101d001e0568035024e12841ea86b718e2164424f8b3d035e07340d586b7167a03b40938007047e08ac46f40078942117c1fc89eb000e13c4411422b824e12841ea86b7067208ac1b6423f81da049c24f83bb0c8225aa003c4a101ea001c4a941cd839a08ae0ba804e839b04c409cc7e7009d04c63f281310fdd049e47c81aa81db06ac27684630ca2049c1ea80ed0936122a093c127092606ac276866308c612fc35b852502721a12093c0f7035613b43318463097e1adc09384930a4a00ac0d441c38896187a0d7c6b7132906ae35b843b18e101e62228079084d055e35b870e816714c42dc854c815b06ac05684ef080e381a056c6b7015a114444a86a50c0624a2056c1ab0cbe1adc0d786a30d4a18d42fd80ad012202cc0ab8a03097e0c92059c6b70a4d02b635b85270cbe06bc35b86a30d4a17ec325840f016602b449485ff041906be703865f0d6e06ac2ec83250d0a0bd441141ab8b92381a0d3c1e90e5d06864868302833f2e045c685bf16362d3c33b84cd03aa188c0ccc82d0a9505be2258416829f23dc01a4053893a015c2cc877f0b1e0ee40298997102d0456296852f12d5042e0cc8012805f050418e81af08da0e44036869908e615a40178272820f0ca400940e195721a02058c3a30162118459d40b584fe088a02fc5910d01014e2c7810a809f2144009403581c221dc05a8115103e202c02f87a700c6013c4208035002627ec0be89d31132132c32b810704c60f7a01ac80b00be1e9c02988710522202c2ca803518361d62029c05f0f4e1bdc3fa80b501c221dc405804f10822bcc5e48653063a179c2eb404f9016017c3d386f70fea038443b805700a62f3c43889e100262f2402786470eb104560a7880a81c3038408a880b02de014c438416f8dee1fd44058005103e02d401389ef0026226419c82bf117211643964115901604540a7c36500be1e7a08ac115103e02d440589ef0026274c44c828502930ce42464115822a02d437b87f5047e207c01388711082003439641158dee28f43fa410f88be128423640b5816a038602f87a6816b202c250850701572b2c08a810f00a22a7a039c0d3002500de0cf8012803715fc29440158afa15fc22885290c3d004e00a801303fa006c3e18073006e02ac3d688dd00ea00142f88c9903f2068410281ab077a02a405a8c0d04ba084c30d40ab802a0d0c3d6401380e600dc00987bd1792053c3d5407380361f0c00987bd002a0c5455381ba806f00543e086b90d0a00543e086b919b2355a00dc0130f7a006c294857f0bd214bc2b281fb002a1eb43258c5a8037005435983350f5900662cc88f4802700541b280130f8200645708a3d0f55006600987c10cca151c57386868027005400c801b0026) (ReplayFast.packedGroup 6 0x6f61a78034836b17ec01a41b18bea00d20d7c529006905fe34e803482f30d6401a41718d6600d20adc5f70069055e33480348297199c01a41418c9200d209ec64b006904ee24a88c68267197c01a412b89be0902043c2c3010d0416001813a81ff18d450440fd86ea073207dc0050549010614480408093108418f40458092011207cc34303f1038e321824881bb165443440d588c226da065c2c114e102c633680fe80330ab400c40af858a04aa052c59507dd01fe0dd824c80cb0a8439c404780ca011a03dc2ad130d01de1e2807a80e71944540404d856e22e2021c18f1a2500ce056881c803b31cc05840078ad2004a001c01d000e000c238857908be1be4124401d800e000c1ca83a917be000c0038033003a1bec404401d8066001c001801d003620fc2c1821f10c20ecc1e68033000e000c00e801b107e00fc021894d1bb6160c02680fd01f6037c16a82cf02f2072c31583690b521b32026c0430066001c001801d003620fc4a685830d4e2d441358164803b010c00e80070066000c07b818303c20dc401a8289050e19ac1b68595101210ac37d864b057e052c0aa897f0076143c21b804d074632f447c87ff094d013623884730196104a021c01d025a001c1348007006608b400ec0030a8e004c06981750086376c16a82cf020a007410d404395ee004a019ca3d000500565448034800f001c6ed8b830f6a035410c889d06722f2c0098003078a00542be80330392157c5178559197a18e432081f48067001c6ed818317061ed406a82191712227413180030a8e2ddc16687090e222eec31382b3051a19dc36280770136212c37783410206049c07140158006001c6ed8b830f6a035410c86d51bb6001c0c187b501aa005416682b30d8a1bf400185471706086444e8b8916ee2eec3138677109618ac1318dbc802b001c6ed8b830f6a035410c80030392068c00a86230a6e14d436386d0802b001c6ed818317061ed406a8219000607240d18b89113a151c00a80a3009a1b0428881b30aca212c34786770cae0fca00ac0071bb62e0c3da80d50432000c0e481a317122274131854702b605941f985650cae29a2003c0030a8e001c03982cf05aa189c31581c9035e160c00a837106d605fc0b885a9006610aa00ac007000601cc167862705aa07240d785830cee18ac1218bb9002a05fc03f4015800601cc16786270cee0b54121800704b20db2003c00300e6000c16a81c9059e189c33b85b5008602940038493106e18b415885e108e200541d686330a7a339c1c68829112228ec52440a58c7e11a42ae4043859e189c33b85b5000e1fec16a81c90c56000c6c0894b08e611b447c855907520eb4652857d072208dc59085b303f62a2c105402f89de00d200ac54711661562003c01b000700bc00188a90c560d94021800703a600540528861092611cc1ca854f122616141f6883e814b00bc0018b4101aa22a44b180a506d60db40b886de814b00bc0018b4101aa00541b28043000e22a44b182b30c5a202419c80a506e205fc07c86cb08fa00d44ab84d30d622be2052c289050e1b7c06e88b6808700bc00188a905662d0406a81831bb60db41b8828903a607640528a0d0296055436980430a1e16141e3879a800700bc0ec80130006060c1b8836d1bb61ed406a84430c1e21ba001c3650006001c4374003805e076424c8b8d000600d41ff8655144e1d1439384ab06e20db434882890b49000e34580af005e12643ae8b8d0926217424f883b03b21ac425b81330bee000c40241339af624ac1d9862301c3053433c40af83b2004c0178365000e21bc0708035160a19ac05781bc81c304cc01780e1051204f2099c02f01c20a1c14481d902660db2070c36b005e0764009849906e205fc3658035160a201433580af815e03843258a7681e7194407984f5091500be0ec801302ae06c4133831d028206d4017876484cf055c0d881d90026060c44e837106720a1418e81411662099c3b281e900da0c7412a825d0b56167467842678cd20c740a08b3103ea31ec4f2876483630764133818306da0ce43c280150361099e00a81570f0a0764009831d02821cec3c38795005f1a642b4835b005d055e0ec801304ce00541348157045b0c740a081b5045a1e520abc1d904ce00541348157002509a60c1836d06721e140d8c01310120c740a082bf0e2606d43ca829d03620c12133c03503b2004c133818306e20a1418e8785028221bc4bd81b50b6a1c143b2426783b2091e009831d028206d43b2822d80da1a640d3856883b32bdc0ba80d306e2272c13182d5020a0964571801d013610a20adc3ff02b60cf438341b1828206d43ca829d05fe0bec0d841b5858e0c420d8c7350e9a3742068c0d701a21d2a0c3c445181d04461fd87d4814b0b3415989630d8a1b7436f837106d606140528267048d01ae035842302220972041c0830c0e01940f4825c83031aac01a417997d61b7a0bbc31d002505be18c801282c719ac01a415f85421634116415b8caa058c33c413d89321b2a019c6550cee19e420a813d067a1b2c235803309321cf43a8837102ee05d4267413d8caa19e41b68163139604ce0b8817881ff08cc0ad40898d6200d2040c5970b8a19643a986790d8e12b4581407381a6033c06a801b043e0eec0b7816d02fe05c407f80f9010204cc0c381c90596)) (q (ReplayFast.packedGroup 6 0x56c0d781f506120592077c83f06721e9411880030fe620240778633027a302c00f40ef986e0bac17689bd040a1e544f481f301e203bc0e4886f077e02444898395089d00d600680350f4a0ba600184eb0fe500d62a3801f06720c644ef83b303f627742f48809027a093c1748df500690c660318808857b0af4558405b8872016a17fc23711fd08c615c8003057e1f7a114c3b513b9004e03681e90542095417f8012842b0b1c162876e840f02440498706835b06bc121417b902a000c3f54165835e05c41214117837a08b41c440f9845e0c12060c0050f4a1fa44cc409f840e2942021c2bf040a06b4627404190de007c02083e3103a074c0fe81bb1012001407c8343040a1e941c08875020a074c02181fd0392027c0c58381069a202204fc83f14d62022020c041003e207403a8808808b00144044041901221bc2978c65003e207400287a50082218432880050f4a0d0c15f89a9128a313c15480db043a26640cd827d0701010629789df125617b40b2401f803e030443787f300061e9408b880900c611d4020817b0a5e0efc0228d750d1e24aa022c83f07c6128c02b81c903a62f3c10a86470f2a2efc022809080831fcc00187a5022e2024031836d06d605b404f82290a5e2ee40208097107d01060208d7509ca1c1a114c58906d60a14104898100a209ba08bc57f022e05ee19c860d1011045e3f9857f00061e942c2883f00ae0dac142826f1011030600f8229022e0c9c3f780c10b22004421d40c1815a1f9406087eb09b6199411880ad02fa05ec28787d102a610dc00689d3166e0a143b9858d1921030618c81530fca02b40be8bd308ba00343ef8665057e185429680c108d90c663328230805b00b423942738672219c3ef4117815a045c41d866506ca000c180802704ce226419c8805057e018c6bb88b8822f02b40138665022e099e1468684822f0d94013872d03a619940018301022e1a042da843b11f2125c5b88585106d08a6056801f04e6030c1e089f30cca000c0c187eb09b6143c3e887df057e054c114828d0d0e10ec090882304ce0c1a139c01f06320dbc194827308b21e12194c4a30656045c4008063022f05f41b88b37113227fc19d81168633128c195831910ba0ca415f88048657199447c828d08761a1a194cb37100a136c0be889913a61f4419c833b13fe1dcc66a88b8863311d4031880484e32264056401f89ce007a114c9d3113227fc143833d0451007e437801f107e09c418c402d805a051218cc37106d60c84275800d011e1e940ba832c84e3007c41f886f06320c841b3805d101234bc138431986da0c6464d860902de05f42504319803e0db40b687a502ea0c64238802d02de051200fc86f07820cac196832906da0dc419e880909d61b7c38d83a70f4a27a40e489131306170400f432d85720b660b782d88633190c2308d4706310cae190836d02da025c3d28183093e23e4236847308c22a741d2838d1a8e080c590432982da05d404b87a486430ce40268808863f047409f4119942e0464486431d827a0784121431982de0b7218bc27b02820932046c08d084904d613d814102690b8609e82e0850333ec124420d85020964106805103eb07e40fa80908627166422586bd11c10bee0448309029e056c17d42218b1a08241104311939e0d2c1b9845104b2187a187c13d037a0922184c15b0c72055c0a582fb801614e217bc31505ed059e1e983d7132105860b3816085ef1ae45a28c2b0d121a142ec8639001625ac563405b8b82132402d839708310bd635c8b710b6a1daa0cbc2ab032e0e2a160c57b11e9008e155848c8023117c25487e500221fbc193846d0fbe0afc056800d004614b40608031094d08c614686868183124c24b878f113a0ce419e833b11be036c68f847b08e2030453a40118022108422f87df0047162409c40118a8e0df4008802303e2151c1d68aeb0abd008e254840110521a5c411828d09a602b44e98b3702fa1f44143828900461dca0d1c6f503d6068c0f586e30e462acc22f866f06ca148c1e2807705421c5c1d6855904c21f9417c838d105214b411885e90c3618641348517149108c63f9865512561a441d087ea8023077c29e85470ab216d4575897b0fe500262a1800900220cfc2c48003058208c4492845508ba1fcc3f580ad12d6136c50342318012004419f80030a86234408941c78462071c16b42f1835e0a2a09dc45d0926050413d813b14090b96033814485c305e412142d782ee08c4057812106150b2e1a38248855f058c0bc803484cf0d5c13342ad84621dc2153c121027d0a960bc88b8838f18e40e342a3931e2e5a14ec5a10f310a460da8242851f17a420d81ae8353127c66d880e828702240d78616825b04b40d440138286004a09fc13f002506360c68012833b067400941898312004a0c5c18b0025019e033801280db01b4009419b8336004a0cac1950025065e0cb8012851b0c84009427d8626004a13bc32d002501c6038801282430484009411b8236004a09bc1370025047e08f8012823b047400942698d161412133c68b0a01096634583bc806b1aa401a424d8d3e00d2124c6a30069090e350803484831a9401a423789ee00d2116c6b50069086e1ad803484170d7401a41f986a600d20fac351006907861af803483b30d8401a41cd89f200d20e5c3490069) (ReplayFast.packedGroup 6 0x1e42e5429f8fc20adc09689eb05d9091e04480ad00020a4c40e85bf0fee091c3f08c37091227a423684710392127c1d78983088a107c19a4247903a16fc0e9824713060a7a14ac13d05290a7e0d784030896063415141e189421fdc09e80ab010a07845938942852700cc27580010fc2034414941c3811215f42bf8585035e070c4074295840a0cba149c7f7028b058c0bb85dd057e051202fc163058a05dc4dc867b0cea294c0e481cf03ae0e541cb86590e9602ec3b8806d0af2011c397805e8523082417840d184aa1b6c0e781d717022f643a580d11add09fe0ab814b064902a624f844b0152148213dc49f11f22a74239426d811202b40da828f1596100c41f4255899a37120b0c1d9012104b609e8163043a05e418e830c8153100c225815d025a00bc054825503620c9454e859d084500ae13d813b08ba124c401826d064a055c0b08525005604b2136c14b03620c5a12ac29d05fa0c92127c3d50f4906760bb80f9028b082c0488067033a0512123ccc5101d09060858089080600b60bb802c843b058c170421182c60b1206ac163058a04743b7405f84160242010c20b01f20ac40a240018422035402f886f0fde00040108bcb04da1e82108c05f10de000401084cb01aa1fbc40c800302fa1e844028063175e19e4510851106e2226431280d70146110c13183330e0d06f60b1821b052102060be84cb17062ebc33c8a210a22189c32b80d708720b3410c80810cf906460b8857b0582107418c403d881a1b0a010c0d5100a008401e8005057e0d0c07582ab0d7a0c4c10e827f010a26a40c840eb800a0d0c0dd865d008621d201ec021100a03543f788190006127c3d080571ae604244d283bf074a1624104886d17c603ac1774021900a008402f886f01aa1fbc000883b037a206400287a101a6289c5d782cf099a131415982d515a60d0c0dd86c10cba05b401e41bd90762014010805f10de03543f7800100061e840318a27175e1334262897b037a2e34233893d041d06f6150884b0b2e31042cf814882330aac2508118804320140108819032708b40c4c0f5022e23fc11b8163061d03d60de822d000a04f40c98875040a240c175824f05860c3c13d80f48043008440280d50fde000c3d0806300ae129423a8bcf021226941df83a5035e193c3b24021900a04f40108819037a0aac14f404b83fa1e32010c83b100a017c43780d50fde000c3d0806300960624010404b900a03543f780030f42018c41d804b031308440f6407f846e149a025c05f10de03543f781af00950006402807f01aa1fbc02f886f031200041238819000a0902123c001031201fc02f80c510dd0006402800104fa2372000c05f10de0624402807f01aa1fbc40c80030f42042c03184a108ea025c4a583bb107625ac0008d7484831eec3d04189900a04f40c481bd02c60afc627827d0236066c15483808313201406a87ef00be21bc03f881900061e8403180210312025c41d8d7b03db04f415f817905da0bac06d81fb0d4d062606a87ef1032201400187a1027a06540c48c4f012106ae15f82a4830f0aac2c6822d030d068601b822d039609f41c2407f81aa1fbc03f80030f42091c02f886f0342201403181a78caa049c33c8b830355068603f80d50fde000c3d08177034206540c4809104360a5412041a182c60b140f6413782f217c203fc07f1032041c0d0837906fe066c0c581370121068640c810700e20a9c0fe810719e219b411985a1015e096c1958067034101fe40c807f0336062c0488293020e243409bc22f0606047409b81a70c621d92120c1630d5e08bc07c8303058e04dc2bc8a9b04a907b60bb813f028a04740f6402d894200b203fc07f1031017e06a87ef004e090440c80d5015a017c338801f02661fbc00187a1100a04f415f817905c2092438c89bd068e184c186405f81aa1fbc0138241103219c400f813300bd0b1616282d68503072c1244241900e20120bfc17f0a4d084e0b18241048605041a3407180e205120f6c06d0ec9035606a800f1031046e568811b0121061e0d7861f083a114418c40e78336024206ac1ed065a039c3d0817504620d2c140886f0e520dc419b8b05050a20141b68c370912236c19c876505d6035423889e90426061a140c34b030226520f6c0e70f420d2c19681ed04f60734394886f02662adc0c0868083db0d2c0a0832d01ce1e840ba821f0e5221bc09981810501039e1a58805056e27a40f680e705d90d2e00f832d06961e8452e853f08d90d2e00f84eb065a232c51384cd098a272c1a4c33d0e410cfe0798a6a866f04f440242ed827a05e417643358b1a050a0f6c1ed03ba1d92197c1e105d50c762d782ea8417058c105831c81f3058c10d80f8865705dc090811d19e21d94119806d04b50c760bb811b060d012e402804b03ef07dc19c860c8563019c048404b80061e8441080890b121d1c126814f063a08dc67882fd0121008600187a102b606bc15882cf059a00840e4858d119e012c2508089100a208418e80aa8097000c3d08b83043202ec3b2804b0eea2012158c2b1054a2012058c32b003e02c43e6880486571f343fb40b192f616d42f9892501610ca63f280ad0fe60ecc4ee8c410fde0ce407d87de8173160c35e878f007e0f3c21b80b885c71394270848f096a16f445d82e2864f06f409e82428633)))) (q (q (q (ReplayFast.packedGroup 6 0xce400a407b82fa3084035c3c101dd015602a8020802b058c00a405f8266060402f8047908e011a02fc181026616640ad81af028a093400c816901220174151822b02ce13f2023c52f0afe152c34083950bb21724023405589461822010c0130096000402a806b00421e9400187f280ab04cc0258001009a004c0be818100aa017c3c788cb050e0a241388339028a0034297857f02620354215813d028e2b8c0aa81bd012203343e8807b0b6a070202fc0030052035202ac04b00020134009836f030204cc138833908b20512026c04d02660604133404d8026012c000805f018e01343d280030462060c3f980f9107e202414a805501df03bc1b64055827a015207cc0030fe6060c006832106d901362df802101f20f04026857f0b7e219433b867d03aa196432b84c7105a2de2026c1af00ba2a3c0c1889d06e20ce41438289009a200433b842b0c4a0cca02ac973009a01540b040f981f21fec61b89e90c1207240ee84a710ca209407882d281f316145bc839509f501763ab81e4804316fc02e83c101aa0084297857f10ca19dc33e81d50cb2195c263819881ab1e4400187de804300845e4878e80bb035400181830fbe1f9402e802081ab1e3c66d8796818f0004025801300be0cb403540bd8ff6050c23a806280d70dbc5e484590356202202fc013000220745e487e10b7e296c15c88fb05ba07244a8898308c2056c0b1811d0c8a0c1c185821b0b6208e2009c01303021cb2023c9a10af2364c2384035807e1982009c05f00260ba402f8013009608c4001872903521f7c118800302c605dc07c8179018e04dc1838ab301aa0eac0234021827a000c2c681af041215c42b9863f0042335c3f2402184620f041dd813d02f20abc24288de8027017c025800100261e9440480630e621fcc010857f006a20fc1f181c9047500d6297803512560db41b58265030a05cc383402180c611d409e81af024a08240af82750f29004e02f804b0002004c2c280210f2e15fc0d7815b0afa1e4410482f10ae218fc66b40218afe15f40c4817d099606bc150819f1841004e150802100d6004c05e80d1025e1e4205ec1510b7a16dc2da83e30392075c0e78b83032a1d2a009c021002603441b781e70e0227a43fd401380d6357c00980bd0ce6036609486e0817b01ac2da8d5f00260a844b782cd039205dc05e825d058e06c2035c0d900d61e3c0f38c21190101ae06c8c2100d503665e2867d0cee075c26384c10c46195c0cc4021854200840f080d902a216f40f085b50dc223945d481c9032903660f08d5f01b10786265817d13a622644588c3f04c6070e0aa870681b3008400981ad01b106c603380f881b316d4510867912de188c1668c6503921b8415086ed01b2065605d80bd842205dc12e806700da03e415f87788043308401080bd02a31e3c0f38c80817b30841088a43178a073c5ec8c83135e07240eb874b0a961e4405d8395057e1e0c07c806d19b900866108d5f0cfa004c4d7854b072a11cc24b8bd90cee189c1678625178a075c2638a4308ce12ec376871501b202f4113847d0a1213741b8836d04c60d02009c1770042004c10a406b9abe05443f2405f809600042758195103a1f845e5805f0b0a01aa02fc7e1179623cc02f806b901e1fdc0bb8163026e0afc06380f9155e2a74033859d0881017e3f08bcb02ee058c02f81ad0fee04dc15f80c701f22abc2ce844900d506b63398af280bf1f845e581770422058c02f85b50fee05e409b82bf018e0c1c07c8aaf023a020c1fb419f8a2216d4591419d84ba01b447d8bf105b90656275881d0fc203440c48792831b251c54d418982ee0084009882682a30844251846d0c860e4407c83a5008d053e3418b4515d905160ad81ac805304f401440c782f20512010c0c7004105160908306822f14b4297815b0c89031e0ca80f8809702b40254079845a0c3c17f8116809701e4116818900962022054c1fd0151012e03c8193018e01e40008187045a092c02585bf1306074c3ef40c7839601e2054c037020e0e1a047c163050101e60568079011e000c11880a90fe6202409e8c370912058c0bc82ed0c8a01344de892d0726031c18640a9828a023c07b800100f202a4044802b033e02242df817504620eec1b88285050e0a244e586770856194c312815502a2053c23e805d106d02a6275800301ee1f7c044802b01521fac0d887e4828b00040a2819d011206320cec089033a15fc2c281af043a1fea0a2c079028a023a0d8c28f0439067e1e0849f036215fc0cf41b1889602240d782a3046e14820cec5bf0cee196458d8b8d03fe2de20a2c2310339023e000808f0f4a1e4409e81450b7e06c43c782b70912070c24f816302f21914026852d0afe30920e1c08f0f2206c43c787a5000205142df87970b0a070c1dd89e9022a094a0e1c13505f205e402641b18002023c3d287911792051609780d102890636225840304f606340d882a2811f01e4000808f06de070c0448bc91012078403141c380f2023c1b7800103862024031808903c309b410e41c380020344120414f829e056c0d7858d11d610746eb41a99b5e1cda0a1c3bb014e0a42080c1af020103e60bb820b01f2024203cc089015a091c0f0802b0fee0784149829f0526207400085bf0fee074c0d48cdb16e2260c407857d03861f3422581430532) (ReplayFast.packedGroup 6 0x3432a801318821a542f484d3002e001c102807c806b127c5cd83dd09da2a72004c0230012024c06a87f680130034011803300260a8400480350412033410480130efa1634006830105420004249803f000602a4068854302ee1afc18f8770807f124c104800d0caa004c2a186bf01721dba01ac00d0602195400080130a5e15fc01a84eb02f600fc001880f01a224ac63283b30bda17ac0a68a5f0b7a028427082e308ce02644b1847681430ecc50884250902115c06f8244807f00042bf800d0a5e19543f087e5076624ac2f580a101c100d601f8001001a0be432a80130926194446a867f01b6134c2768691142232542f58339012600d406880b2806b0ce40068301002600043f087e5067a00d4059c1770be201c4192403582ea09540818b810069024e00984ea807f00042bf800d0a5e0c0417c86550026147c28d867f016613ac19c835706aa05ec6208695012217b42f5809305c5002600680230066004c150803f0f9a082400480c7019b0eec14585e902923102063c493084e116c19240098066008c006803f0412004c3be8301054202a43f0800907760a2c2f485f91882001c19d8273067a232c0ac82068153004c00080d1000e17e403ec35501510026249803f0412004c3be858d001a0c04150865500021f8403e80090d7e0e3c05cc0f11a1209cc578403f801a0c0400982a10caa0004297857f043e13ac0bd80b90006203c06883b313be24ac13585e90bd600fa05cc0010afe0034297865502f61f843f28c15076624ac2f485eb014200fe0a68a5f0b6a16f430e8437079e00fc17181b6814305d405040b380020034297830100261cc40bd80b30006203c06889df1256001c0fd85e9015102ce0b6800d000214bc00987e10fca0ecc4ef892b03f617a42f580a1000e02a6117828281430034000857f06da09545c083710e56028c6d6407d80260034249845d0ca203cc24384d30a3213b434885e90c3a0a742bb40238066008c35e8013001a0a840d283890672128432a8af10a49008e35e800d00661954011849f0626232403e4023806602840068001002603943f282a10caa02cc46e8023020e095433b8bd90b6a02a43f583b313be0ca46ba85e904d602e424740a985f2003435e849308ba194424380f309a61a4434a85e9067202a2059c0e50fbd028601986bd014102a649785190711008e46e82a10b1a008c110825101f90286009800101a200de0548107006e0b944864033801a007c01980ad1012004c075407380e63274248409f8bd23102035c0130f0901761b787e0802700040358013001e004c006801f0097316440e40419aee1362009c00d0002012c00980ad0225004e020805d0026012c12780a100010176020804b001a007c0198005015a2022025c00d00022494006804b003e1f8402e87f28097004c025809795560032025c00d002600040e9804b00b6017c17b857f05e9017e08287a480b70414180404b8026017c006800103a6016c000857f0b0a0bdc025883e80bf0034009800103a6017c02dc3e300b62ebc16682d5041e02cc31382b301ae119c36284d7098604aa02fc0010afe017a03dc0430051004e000801300d716fc028c97b0019004e009800d003e1f8402887f28027004c020c00d124a0002009c041001a007c0358075002501ae006801f103a009c0274041800215fc006801f03a601ac0098807008101ae0068001003e20744c180270b6a0a34344405f801a007c2c687f7041216241124013901209dc4d9400d802600340fe8171039606ec1c14055836a1862025c57b012e294414b809e8053062c0734021835e05c40ad8165064e07e447f81910ff5004e009800d02e2072c1254013802600340258001004200a43f98055002900a65e487a50142005615581710396058c13e8015070e18dc373819b060a084c08d82350c250086000800d00260084014805d8d720c5455a4029814200a43c840218042014613b804d8d722ad2010c36503a60084023c23f05a9008613b8365005226ca00ac17102c6072c13e81bd070e09240ae80e6802700340258001002600140b8801500aa202200ac27d032d004e3e7800d801a0004009804d002a00843f0804b00aa011c40e402181421e4a00ac04b001a0054000804d0026015440e8133030200840a2815b0b1a06bc1268169131e040420e845300a209bc3fb402180960034009813303021fdc09e85d1057e05e4165812c80330aec1c640158002003402680130096008400c81af02b604cc0c08014804300340258001009a004c00c800d0002004c1e080210fc2011e0c081330636053a010c57f087d006602a881c802b051400c824d02d2086c048400d802a012c010804d002605f4000805d008e017c006858d035e01ac2da85c10b72274c14282870512186c44c84370a1e08f40aa866080d7003444c8c210641017e41f87290f2d011e00081330302011c0c08133009a051419c827080bb005402580010042013400984e700ba01ac02f85bf101101ae0ad82b712e622e414a81d90a25017e0008021002a297405e858502c60ae408b842e80bb003441f80558b7e308200ac3c100960004010804d002605f402f805500f617042df85b90f4a01ac0d7805d10c2005446584c3050e0a2426a86c30a1d01ee03d81af002a132c1908898802b056c0be88990a1a)) (q (ReplayFast.packedGroup 6 0x1bec000401d803a0002083c1c5000103ee07d8000820b07ac000407780ee0002024c0490001040e3718000820328f400040ff84c2000207cc409000103ce16f800081c7038c00040f18ac2000206ec0dd000103be1f4800081d7210c00040a5814a0002073c605000100e601c800081cb002451940e18b9a000206fc98d0001036e450800081b3229c00040d188420002067c5fd0001033614d800081971dec00040c783e60002032c0650001030e54380008177339c00040b98e460002059c0cb000102c62918000815f1c5c00040ab9a420002054c9650001029e6888000814332f4000409d8df2000204dcc75000102663df8000812f2cf4000409593360002049c5db0001020e2e3800080fb156c000407b83be0002038c1f1000101be004839c80db1754000406b8aaa0002034c3a90001019e1d6800080c3155c000405f8ab2000202dc55f0001015e29e800080a70f1400040518b2a0002026c1ef000100c61d18000802f225c0004013802e1fcc02687e1006206ac000800d0fc21e3c1188421018a004c00d806e809b01d400b403f88be04e2011c001084205ac4cd81ef00721bcc0dc401f82ae052c5594017802e1fcc000842102d6266c0f782bd05b5005e3ef801f000215ac0118017077500b6000815b084205ac08881af11d60bea011c00102b610840b581af0a71007e3ef88ef0001005e00084210572058c30a4013800210842498d810c29003636a80008013151c000c013001a007c0008aab0011004e011801700261f84035800d00020024555803e8027004c3984023802e00140114017805a013400b806b1039013601187cf00020024006803395562022016c7f700260c8c00b802d0fe5008e011800100120034019805b100e0004006800900832aac02f4033804601ac004800d000200cc55587a4806700240008bcb1011008e011801302a500b60c7804c8047004c00b881d06461fca00bc001012e0022000c0170026003401980010ce2353400f880d004e0cc43f0400180a2005c01f8033000200b401180530afe0102029c0010012003432a8a27035a0362020c1f70019008e00080330b6a00b400b803f00a615fc297801300120a842de85b7001a195413480690046319402b80410601015e0098177002e16d4004800d0002018405d82b5019e0b440e4825d04ae01b415640538026005c004800d04d21cfc2f485f9002e002401f800d0026049c40a8177057e150c620833911be359407880830ee100b602980330026015c00b803f005a014c0068655018630545138001001200340c185bd0b6e13042338b89166e1b94378809b13fe3212016c0530066004c01680578e620dba016c03300261df40048053001a030c0008017007e16f42db85b504d2004c39f802d0bd2310404a872b04e6036c68f4033802e004c00680330ce2353400f880d004e16443f086870c7a06a2019c051002e00fc00080330afe0034033805680d300042de85b70b6a00340048013101e0d142f489dd165630c2029c0170b6a004c3f088f31b5e079c0ce40338066014600b8051007d00ce00b803f001a002413480330602015c02980678046289a029c0010b6a161401f800d001209a4009873f0bd2049c3fd80531001015e0098d5f0fbd00fe006801f103900ce2da8017000216dc2de8035006600042c2800d0012004c39f85e91882049c04a84670e3e0edc4f8872b0fed00d600187f6806716d4016c00d0012004c39f85e9024e30c426984eb0fd602743f240238012131c260800d0caa00042db81ad0252119a00bc02d0026005c07b8107068601ec32e4017805a004c01981070686005c03d802280670014016401783fa041c20285a10cda08cc00b825704b607a40338783058e247a011c071004604fa016c013020e01a2011c12119ed005e33680ae8017289c465814c8013004c00680010542008c00484a1002e166402b8109134a0ec41ca839f005a02c447c800a805b14bc2bf89130392350c11140178012128401980170c120dbc009800101a2042c0164017802e008c3fb40178012128400982a1002e166402b823b179e06344d240178012018c23a80130e621284011803300020eec08a801706de00d42c6815f106a09e201ac06301ee003400080a71aea03444ef892b04d61a3c39240178002018c23a83bb022a128440780ab04be081400b858d0bf215ca00bc00d000216142508655076635d42b180ff0bd60b8c46c89768013008c00980090fee13ac06a40098012166424f844b001a008c1808013054200cc01a807d000608c439887eb007e08242a186bf104a02640bb8017023a0ce404940998006003400981751396232c1ff8273067a1c1c06d809b020501f60198023001200d42cc849f0896004c1508815007e1df410487e1057e150c03e8177002e1afc19c8771023a024e552830680fb0344000403f801a1954000852f0afe0efc1ee83951226152c2da85b70b7a186c2f48c410aca1a440d984e1021a168a01ac49f0026117401a81e7067d00d600083ed0afe14bc32884750b32127c22583c1001a0c0400982a1007e08c401a800d000225ec5c08bd904aa16d4233861b0e3e17a4114403f80020fb42bf852f0ca2166424f844b00260a843f080d1057e00d60bb8017067217c401a83b10ace07ec17986bf01e20e3c0ed81c6802f) (ReplayFast.packedGroup 6 0x4601687a4800f0034002879300160044044801b05f2203c09a88150fee001c00f80c70fc1007e00680d3003e0b3a003c00500221fdc005813d00a2001c0368083064a055c22f80b30c8a01ac2384007800a003400d880f05f204d440a83b30b0602240118395079210dc3108299131e001c03f4011800a002c0088793004e0014014881d15b6025a014c0510086132c4fd80a5009a194c33e8b630b6a134c054805b01c6019c0508829097d009e0028011001600a4013881c80532b6c0274027800a1e4c19680428023001400682a1020a014400780530f26002c057805f05f2203c2968027103a004404481350c32273440a402780a62b6c6384011800a2f2c2f187e0801f014c0058051020a02c405780b90066017c03380a10c7218fc00080df023e00bc25f400b801e02b40058027000a002c0528051009a00441808231005225ec2da85c300b6028425482dd02de05d44e5834906e100a6275800a8023002c00280c70fed003e002800b0602003c0088231009a2fe4013c0c710110046002800f0096002a007c0050602002c007872904620b62007c00b1556013452d88ec80170014180800b005a02b4007818300520144013801102f6136c28787d1086e2cdc1b8828505121dcc2f480aa802300141808003004e08c433289f30ca2117400880bb09f5009e0018116801f0014180800b004e00b2005c005001a0c04022801b001e160c32a8029008e00ec60a8b8d0cee170c10f817b0766002c144848f036d00ee002800d0036003c2c180470fc225ec5138b8d0b86087c0bd83b31b2200ec0a64047800a0034028801b001e160c17c8053016201dc08282a100660e54033805f071a14b410b817b1a9631a42f24045800a19c41808269006a0314021c005017e1f8201ac00d00a2014c03280b1020a0a840578069021a1864229808504b1009e33280f10fc2009c0a7402d800a1fcc001881c8053001418080350fbd005e00680b1138e024a007c0050fca000c4074005801e001200acb530019001600a8017000a069411680510052288a00fc62b139a087200bc005002a064c0068015000a007c00b801305f200b40d08135001a160c3c888011bb6034c1d982cf05aa18ac15981d1040100a6155822d005100b600987fa805307d4228817f0c3d007e00a800500a608b4028806500ee041422881f5005a08dc124863900bd005e00a8005045a01441558107003e010c3ef4005802a001405680450d7a01441558a17067225ec2da809f0c31001600b8029000900ee0698030805300540568051055600a440486bd002619543ef897b144e2e342da85c30c3217a434884e10b0e00343c887fb01a624ac31582ce802f07f402980150d7a004c02880b100ca041430c8451001a019c0868059016a0962002c005002a1af4056803b10c20144155801680531af400980fb0052237201dc015043d00a60068311010603f200bc6550cf225ec5c684150b6a18642f486910d2612ac0aa8922800b003400a86bd00a607f400b81a500a20414002861900520e2200bc00d008e00540098017007620da00bc00d002e005402a803b8b061af40588065072a10dc1e8803b0125015635e80130f2e034c03282cf08a203b200bc015002d011e00a821f0fd500de03d80ea8053043410640178d7a00da00aca39002a001400b40158052005c09e8015008e03040b884cb13f619f432985b5061e022c2698bfc802f005c00a87df1012132c5c18baf1442035c10c4015802e00a400a4017805205c4029801300a2041403280170206114a023c7f30f1e05c45b184d3011d00a651c80288083012413c403380ae076c02f4029806600140238041006600140144047801a014415580cd00260be43f987e51aee1fac039876f0186025432089a8806728e401987c4808703d403c4031975e1474167402d91fe01540484029868609f402180291931008e04d8470802703e401880e708e201c41c8400d8026008c00681010fbd0036016816302b606bc2c680d10a72003400e8095119e0eec6d486148027004c006402d801a032c009c113003a003600981ab0019004e00680130cca0422009c00d005a004c006800300ea162410480ef0b1a020406c8109013216b4606858901a203cc0308047077501d603a881c8093019c27d4047810e0282016c07506010036016800d0043060404b400d805a00343d28013000620740c3800d0f4a004c001881d005a00840ad80d102e206bc2c68049061202dc1268539013a07341dd4021878203cc3d28003103a02740ab8020805b0464016804705ee0c02023c04d03921f7c06a8046805b036c08c400d8ce2004c16480cb001a00b406a87910fee072416a80d3034100b600680cb019e056c068858d012a314403e820300d20e441c6802d077615bc09d830901921912006c0130f22003405fcb83017d037e1c8815711f21004253811f039a12fa065c8090232032c040810f094203442c6811100362b1c06f81e300ce06fc45f87788197032c08c87f7018a33e408a88008233004c06580350601032e40480cb02322aac3e240cb9012004c04081c90f8a32843c8408192f616d406540138046004a000cb1d000100260048080822f068c00041158012069a088c1110001006e00d80008227162c000408b81160002086ca310001042e44d80008213))) (q (q (ReplayFast.packedGroup 4 0x2e007800b099605f444c83710a22028c13181c31161002e004800a8023089c001400f80120034002800301c2203c2c1800f102a07b43fb400f800a000c23a84d8801706240014009800a19c41348009018a00d2004c005001a000c070880f19f2205426d8d750fed001e07b8003800e1e440638002800f001c001804d04620b6a001c00f0022004c001878f175e2e045c68009099a00c423380d7157900265d78679144219f406b85448007001400680110026001c004800b0006232c3ef8285027a014400d808913961f9401581070672160c3f5827f048609241d985e909a60052009c00d0012003c003800b0026000c00d82f90f2e04d42c1879d07662e340a6896f14420b346a78b668027003400780090016006c5c682f90fca04d42c187eb0766053433c867d0c4a19642e1808c80130044003800f002605f426587290f1e00244fd8b8306e214446108657051200f2009c007001601440098017094e010402b807b01aa03ac09e803e802f1174005814102c603fc2388049104e037c05d400f800a003400b800f0042002c00d80890f2e00ac2c1879d0766007a00bc005000e003c00180210016006c04487e50056005c3f5402180460046008800b0041008e00780070e521e3c00480af0f2d007e058812300c9005e0068583002d) (ReplayFast.packedGroup 2 0x1400487e102022072004c00900030034001803901ba013402880010216006403e4009801600240028003001a2e3400e805d00a2003c009858305ce00441d988110e361b5c00a802500dd005600383cd19c607444a04013817a000a007c00d0006007417c814108ba125c05380e911f211bc00080370719)) (q (ReplayFast.packedGroup 1 0x128408680eb014223a2000c001000e000c002810106dd001e001800d0012001c2c1880900c635dc0f6400780060034003801d05f220fc08080e4800b) (ReplayFast.packedGroup 0 0xc00084a1000a01ec0388278800b01440018001021e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469048 : (runProg 6 (evenMask 217) (s2469048,get4 s2469048 0) p2469048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h3 h27 h28 h30 h33 h44 h56 h58 h59 h60 h64 h74 h84 h92 h93 h106 h110 h120 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2469048 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4042 u27 27),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z945 84),(R u101 Z1898 101),(R u120 Z2887 120)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u71 Z1175 71),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3205 u110 110) u122 122)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u93 Z1493 93),Z2433,Z3505⟩,⟨Z776,(R Z1653 u92 92),Z2650,Z3926⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4080,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1938 101),(R u120 Z2911 120)⟩,⟨(R u7 Z343 7),(R u120 (R u84 Z1221 84) 120),(R u106 Z2262 106),Z3259⟩,⟨(R u93 Z635 93),(R u93 Z1536 93),(R Z2482 u110 110),Z3661⟩,⟨Z801,Z1750,(R u37 Z2710 37),Z3954⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4113,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z1088,(R u120 Z2049 120),(R u121 Z2943 121)⟩,⟨(R u1 Z396 1),(R u121 Z1276 121),Z2332,Z3317⟩,⟨(R Z702 u110 110),(R (R Z1579 u27 27) u29 29),(R u121 Z2529 121),Z3745⟩,⟨(R u65 Z843 65),Z1818,Z2772,Z3978⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4145,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u7 Z1135 7),(R u121 (R u106 Z2100 106) 121),(R u121 Z3136 121)⟩,⟨(R (R Z514 u3 3) u27 27),Z1378,Z2394,Z3384⟩,⟨(R u71 Z745 71),Z1598,Z2594,Z3824⟩,⟨Z895,Z1867,Z2797,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4048 u27 27),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z952 84),(R u37 Z1906 37),(R u120 Z2894 120)⟩,⟨(R u71 Z327 71),Z1196,Z2218,(R (R Z3210 u110 110) u122 122)⟩,⟨Z579,(R u93 Z1497 93),Z2439,Z3547⟩,⟨Z785,(R Z1657 u92 92),Z2676,Z3938⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4090,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u84 Z1022 84) u92 92),(R u37 (R u7 Z1971 7) 37),(R u57 Z2926 57)⟩,⟨(R u71 Z362 71),(R u84 Z1225 84),Z2276,Z3263⟩,⟨(R u93 Z644 93),Z1540,Z2486,Z3668⟩,⟨Z805,(R u106 Z1755 106),(R u101 Z2729 101),Z3961⟩⟩,⟨⟨⟨Z180,Z4119,Z180,Z180⟩,(R (R Z1102 u30 30) u150 150),(R u120 Z2053 120),(R u121 Z3037 121)⟩,⟨(R u65 Z427 65),Z1288,Z2344,Z3322⟩,⟨(R u7 Z710 7),(R u93 Z1583 93),Z2548,Z3753⟩,⟨Z864,(R (R Z1839 u44 44) u164 164),(R u120 Z2781 120),Z4002⟩⟩,⟨⟨⟨Z288,Z4151,Z288,Z288⟩,(R u7 Z1146 7),(R u106 Z2145 106),(R u121 Z3143 121)⟩,⟨Z523,(R Z1388 u92 92),Z2406,Z3390⟩,⟨(R u71 Z751 71),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z2619 u59 59) u179 179),Z3868⟩,⟨(R u84 Z902 84),(R u37 Z1873 37),Z2806,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4068,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z999 84),(R u37 Z1910 37),(R u120 Z2902 120)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u84 Z1209 84),Z2222,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z596 u74 74) u92 92),(R u93 Z1528 93),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3609⟩,⟨Z791,(R u101 (R u65 Z1703 65) 101),(R u84 Z2683 84),(R Z3943 u27 27)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4102,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u93 Z1054 93),(R u101 (R u71 Z1997 71) 101),(R u121 Z2935 121)⟩,⟨(R u71 Z367 71),Z1235,(R u37 Z2287 37),(R u120 Z3298 120)⟩,⟨(R (R Z673 u30 30) u142 142),Z1544,(R u57 Z2493 57),Z3696⟩,⟨Z811,Z1765,(R u101 Z2745 101),Z3967⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4123,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1120,(R u120 Z2057 120),(R u121 Z3041 121)⟩,⟨Z446,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2354 u42 42),Z3328⟩,⟨(R u7 Z722 7),Z1588,(R (R Z2566 u58 58) u178 178),Z3810⟩,⟨Z881,(R (R Z1844 u44 44) u164 164),Z2788,Z4007⟩⟩,⟨⟨⟨Z293,Z4157,Z293,Z293⟩,(R u71 Z1161 71),(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),Z3158⟩,⟨Z535,(R Z1392 u92 92),Z2412,Z3425⟩,⟨Z764,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2641,Z3904⟩,⟨(R u84 Z906 84),(R u37 Z1885 37),(R Z2830 u56 56),Z4029⟩⟩⟩,⟨⟨⟨⟨Z35,Z4073,Z35,Z35⟩,(R u84 Z1008 84),(R Z1931 u166 166),(R u120 Z2907 120)⟩,⟨(R u7 Z339 7),(R u120 (R u84 Z1215 84) 120),Z2254,Z3239⟩,⟨Z626,(R u93 Z1532 93),Z2470,Z3632⟩,⟨Z797,Z1728,(R u120 (R u84 Z2692 84) 120),Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4107,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1072 u69 69),Z2022,(R u121 Z2939 121)⟩,⟨Z386,(R u121 (R u93 Z1268 93) 121),(R u101 Z2317 101),(R u120 Z3305 120)⟩,⟨Z681,Z1553,(R u121 Z2516 121),Z3703⟩,⟨(R u1 Z825 1),Z1799,Z2760,Z3972⟩⟩,⟨⟨⟨Z189,Z4131,Z189,Z189⟩,Z1125,(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨(R Z462 u42 42),(R (R (R Z1337 u74 74) u92 92) u122 122),Z2386,Z3359⟩,⟨(R u71 Z736 71),(R u93 Z1592 93),(R Z2589 u122 122),Z3818⟩,⟨(R Z887 u20 20),Z1855,(R u120 Z2793 120),Z4012⟩⟩,⟨⟨(R u7 Z306 7),(R u71 Z1169 71),Z2188,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z547,(R u93 Z1482 93),Z2420,Z3469⟩,⟨Z772,Z1642,Z2645,Z3916⟩,⟨Z915,(R u101 Z1891 101),(R u120 Z2839 120),(R Z4037 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z4043 u27 27),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u84 Z947 84),(R u101 Z1899 101),(R u120 Z2888 120)⟩,⟨(R u71 Z320 71),Z1177,Z2201,(R Z3206 u122 122)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u93 Z1494 93),Z2434,Z3506⟩,⟨Z777,(R Z1654 u92 92),(R u60 Z2655 60),Z3928⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4083,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1019 84),(R Z1957 u110 110),(R u57 Z2923 57)⟩,⟨(R u7 Z344 7),Z1222,(R u106 Z2264 106),Z3260⟩,⟨(R u93 Z637 93),Z1537,(R Z2483 u110 110),Z3663⟩,⟨Z802,(R u106 Z1752 106),(R u37 Z2712 37),Z3955⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4116,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z1089,Z2050,(R u121 Z2944 121)⟩,⟨(R u1 Z401 1),(R u121 Z1277 121),Z2333,Z3318⟩,⟨(R (R Z703 u74 74) u110 110),(R u93 Z1580 93),(R u121 Z2532 121),Z3746⟩,⟨(R u65 Z849 65),Z1819,Z2773,Z3979⟩⟩,⟨⟨⟨Z284,Z4146,Z284,Z284⟩,(R u7 Z1137 7),(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨(R (R Z519 u3 3) u27 27),Z1381,Z2395,Z3385⟩,⟨(R u71 Z746 71),Z1604,(R (R Z2615 u59 59) u179 179),Z3825⟩,⟨Z897,Z1868,Z2798,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4049 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,Z958,(R u37 Z1907 37),(R u120 Z2896 120)⟩,⟨(R u71 Z330 71),(R (R Z1204 u20 20) u56 56),Z2219,Z3211⟩,⟨Z581,(R u93 Z1498 93),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3550⟩,⟨Z787,(R Z1658 u92 92),(R u84 Z2677 84),Z3939⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4092,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1049 u5 5) u29 29),(R u37 (R u7 Z1973 7) 37),(R u57 Z2927 57)⟩,⟨(R u71 Z364 71),(R u120 (R u84 Z1226 84) 120),(R u37 Z2278 37),(R u120 Z3292 120)⟩,⟨(R Z647 u69 69),Z1541,(R Z2487 u110 110),Z3670⟩,⟨Z806,(R u106 Z1756 106),(R u101 Z2736 101),Z3962⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4120,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1103,(R u120 Z2054 120),(R u121 Z3038 121)⟩,⟨(R Z436 u74 74),Z1296,Z2345,Z3324⟩,⟨(R u7 Z713 7),Z1584,(R (R Z2562 u58 58) u178 178),Z3754⟩,⟨Z869,(R (R Z1840 u44 44) u164 164),(R u120 Z2783 120),Z4004⟩⟩,⟨⟨⟨Z289,Z4152,Z289,Z289⟩,(R u7 Z1148 7),(R (R (R u106 Z2164 106) u110 110) u122 122),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z525,(R Z1389 u92 92),Z2408,Z3412⟩,⟨Z754,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2620 u59 59) u179 179),Z3896⟩,⟨(R u84 Z903 84),(R u37 Z1875 37),Z2817,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4069,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1000 84),(R u37 Z1911 37),(R u120 Z2903 120)⟩,⟨Z334,Z1210,(R u106 Z2250 106),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z597 u92 92),(R u93 Z1529 93),Z2467,Z3610⟩,⟨Z794,(R u101 (R u65 Z1704 65) 101),(R u120 Z2685 120),Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4103,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u93 Z1058 93),(R u101 (R u71 Z1999 71) 101),(R u121 Z2936 121)⟩,⟨(R u71 Z368 71),(R u57 Z1244 57),(R u37 Z2290 37),(R u120 Z3299 120)⟩,⟨(R (R Z675 u30 30) u142 142),Z1545,(R u57 Z2497 57),Z3697⟩,⟨(R u1 Z814 1),Z1773,Z2748,Z3968⟩⟩,⟨⟨⟨Z185,Z4128,Z185,Z185⟩,Z1121,Z2059,Z3105⟩,⟨Z452,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2382,Z3351⟩,⟨(R u7 Z723 7),Z1589,(R (R Z2567 u58 58) u178 178),Z3813⟩,⟨Z882,Z1845,(R u120 Z2790 120),Z4009⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4160,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1163 71),(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),Z3166⟩,⟨Z538,Z1393,Z2414,Z3427⟩,⟨Z768,Z1634,Z2642,(R Z3906 u27 27)⟩,⟨Z907,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2833 120),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4074,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1009 84),(R u101 Z1932 101),(R u120 Z2908 120)⟩,⟨(R u7 Z340 7),(R u120 Z1217 120),Z2256,Z3247⟩,⟨(R u93 Z628 93),(R u93 Z1533 93),Z2471,Z3635⟩,⟨Z798,(R (R Z1734 u33 33) u42 42),Z2700,Z3950⟩⟩,⟨⟨⟨Z141,Z4108,Z141,Z141⟩,Z1076,Z2029,(R u121 Z2940 121)⟩,⟨Z387,(R u121 Z1270 121),(R u101 Z2320 101),Z3306⟩,⟨(R Z699 u74 74),Z1562,(R u121 Z2519 121),Z3704⟩,⟨(R u1 Z828 1),Z1813,Z2762,Z3973⟩⟩,⟨⟨⟨Z267,Z4140,Z267,Z267⟩,Z1126,(R (R Z2086 u33 33) u42 42),(R u57 Z3116 57)⟩,⟨Z493,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2388,Z3372⟩,⟨(R u71 Z739 71),(R u93 Z1594 93),(R Z2591 u122 122),Z3820⟩,⟨(R u84 Z891 84),Z1858,(R u120 Z2794 120),Z4015⟩⟩,⟨⟨(R u7 Z314 7),(R u71 Z1171 71),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z548,(R u93 Z1487 93),Z2424,Z3488⟩,⟨Z773,Z1646,Z2646,Z3919⟩,⟨Z917,(R u101 Z1892 101),(R u120 Z2841 120),(R Z4038 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4044 u27 27),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z948 84),(R u101 Z1901 101),(R u120 Z2890 120)⟩,⟨(R u71 Z321 71),Z1182,Z2214,(R (R Z3207 u110 110) u122 122)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u93 Z1495 93),Z2435,Z3519⟩,⟨Z778,(R Z1655 u92 92),(R u60 Z2661 60),Z3930⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4084,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u84 Z1020 84) u92 92),Z1958,(R u57 Z2924 57)⟩,⟨(R Z360 u136 136),(R u120 Z1223 120),Z2267,Z3261⟩,⟨Z638,Z1538,(R Z2484 u110 110),Z3665⟩,⟨Z803,(R u106 Z1753 106),(R u37 Z2714 37),Z3958⟩⟩,⟨⟨⟨Z178,Z4117,Z178,Z178⟩,(R (R Z1097 u30 30) u150 150),(R u120 Z2051 120),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u1 Z402 1),(R u121 (R u93 Z1279 93) 121),Z2339,Z3319⟩,⟨(R (R Z704 u74 74) u110 110),(R u93 Z1581 93),Z2537,Z3749⟩,⟨(R u65 Z856 65),Z1822,(R Z2776 u56 56),Z3999⟩⟩,⟨⟨⟨Z285,Z4147,Z285,Z285⟩,(R u7 Z1139 7),(R u121 Z2106 121),(R u121 (R u93 Z3138 93) 121)⟩,⟨Z520,Z1384,Z2401,Z3386⟩,⟨(R u71 Z748 71),Z1606,(R (R Z2616 u59 59) u179 179),Z3854⟩,⟨Z899,Z1869,Z2799,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4066,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,(R u37 Z1908 37),(R u120 Z2899 120)⟩,⟨(R u71 Z331 71),(R (R Z1205 u20 20) u56 56),Z2220,Z3226⟩,⟨(R (R Z593 u74 74) u92 92),(R u93 Z1499 93),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3551⟩,⟨Z788,(R u101 (R u65 Z1692 65) 101),(R u120 Z2679 120),Z3941⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4094,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1050,(R u37 (R u7 Z1974 7) 37),(R u57 Z2928 57)⟩,⟨(R u71 Z365 71),(R u120 (R u84 Z1227 84) 120),(R u37 Z2281 37),Z3293⟩,⟨Z652,Z1542,Z2488,Z3689⟩,⟨Z808,(R u106 Z1758 106),(R u101 Z2740 101),(R Z3963 u27 27)⟩⟩,⟨⟨⟨Z182,Z4121,Z182,Z182⟩,Z1109,Z2055,(R u121 Z3039 121)⟩,⟨Z441,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2349,Z3325⟩,⟨(R u7 Z714 7),Z1585,(R (R Z2563 u58 58) u178 178),Z3756⟩,⟨Z871,(R (R Z1842 u44 44) u164 164),Z2784,Z4005⟩⟩,⟨⟨⟨Z290,Z4153,Z290,Z290⟩,(R u7 Z1149 7),(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),(R u121 (R u93 Z3149 93) 121)⟩,⟨Z529,(R Z1390 u92 92),Z2409,Z3415⟩,⟨Z758,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2632,Z3898⟩,⟨(R u84 Z904 84),(R u37 Z1879 37),Z2824,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4071,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1002 84),(R u37 Z1913 37),(R u120 Z2904 120)⟩,⟨(R u7 Z336 7),(R u120 Z1212 120),(R u106 Z2251 106),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z598 u74 74) u92 92),(R u93 Z1530 93),Z2468,Z3612⟩,⟨Z795,Z1712,(R u120 (R u84 Z2686 84) 120),Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4104,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u93 Z1060 93),(R u101 (R u71 Z2000 71) 101),(R u121 Z2937 121)⟩,⟨(R u71 Z369 71),(R u57 Z1245 57),(R u101 Z2313 101),Z3300⟩,⟨(R (R Z676 u30 30) u142 142),Z1546,(R u57 Z2499 57),Z3699⟩,⟨(R u1 Z821 1),(R (R Z1787 u3 3) u33 33),Z2753,Z3969⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4129,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1123,Z2064,(R u57 Z3106 57)⟩,⟨Z454,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2383,Z3352⟩,⟨(R u7 Z725 7),(R u93 Z1590 93),Z2573,Z3816⟩,⟨Z883,Z1846,(R u120 Z2791 120),Z4010⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4161,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1165 71),Z2170,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z541,(R u93 Z1476 93),Z2415,Z3430⟩,⟨Z770,Z1636,Z2643,Z3910⟩,⟨Z909,(R u101 Z1889 101),(R u120 Z2834 120),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4077,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1012 84),(R u101 Z1934 101),(R u120 Z2909 120)⟩,⟨(R u7 Z341 7),(R u84 Z1219 84),Z2258,Z3257⟩,⟨(R u93 Z631 93),(R u93 Z1534 93),Z2479,Z3644⟩,⟨Z799,(R (R Z1737 u33 33) u42 42),(R u37 Z2703 37),Z3952⟩⟩,⟨⟨⟨Z156,Z4109,Z156,Z156⟩,Z1077,(R Z2034 u56 56),(R u121 Z2941 121)⟩,⟨(R u1 Z389 1),(R u121 Z1271 121),(R u101 Z2322 101),(R u120 Z3310 120)⟩,⟨(R (R Z700 u74 74) u110 110),Z1563,(R u121 Z2523 121),Z3742⟩,⟨(R Z833 u145 145),Z1814,Z2770,Z3974⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4141,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1128,(R u121 (R u106 Z2093 106) 121),(R u57 Z3117 57)⟩,⟨Z497,(R (R Z1339 u74 74) u122 122),Z2389,Z3375⟩,⟨(R u71 Z740 71),(R u93 Z1595 93),(R Z2592 u122 122),Z3821⟩,⟨(R u84 Z892 84),Z1865,(R u120 Z2795 120),Z4016⟩⟩,⟨⟨(R u7 Z315 7),(R u71 Z1172 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z551,(R u93 Z1489 93),Z2430,Z3500⟩,⟨Z774,Z1647,Z2647,Z3920⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),(R u101 Z1895 101),Z2858,(R Z4039 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4045 u27 27),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z950 84),(R u101 (R Z1904 u69 69) 101),(R u120 Z2892 120)⟩,⟨(R u71 Z322 71),Z1184,Z2217,(R (R Z3209 u110 110) u122 122)⟩,⟨Z577,(R u93 Z1496 93),Z2437,Z3545⟩,⟨Z780,Z1656,(R u120 Z2674 120),Z3936⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4088,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u84 Z1021 84) u92 92),(R u37 (R u7 Z1962 7) 37),(R u57 Z2925 57)⟩,⟨(R u71 Z361 71),(R u120 Z1224 120),(R Z2274 u124 124),Z3262⟩,⟨(R u93 Z641 93),Z1539,(R Z2485 u110 110),Z3666⟩,⟨Z804,Z1754,(R Z2722 u181 181),Z3959⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4118,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R Z1098 u30 30) u150 150),Z2052,(R u121 Z3036 121)⟩,⟨(R u65 Z424 65),(R u121 (R u93 Z1280 93) 121),Z2343,Z3321⟩,⟨Z705,(R u93 Z1582 93),Z2541,Z3752⟩,⟨Z859,Z1831,(R u120 Z2780 120),(R Z4000 u27 27)⟩⟩,⟨⟨⟨Z287,Z4148,Z287,Z287⟩,(R u7 Z1143 7),(R u121 Z2109 121),(R u121 Z3142 121)⟩,⟨Z522,Z1386,Z2404,Z3388⟩,⟨(R u71 Z749 71),Z1614,(R (R Z2618 u59 59) u179 179),Z3866⟩,⟨(R u84 Z901 84),Z1870,Z2804,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4067,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z997 84),(R u37 Z1909 37),(R u120 Z2900 120)⟩,⟨(R u71 Z332 71),(R Z1206 u56 56),Z2221,Z3231⟩,⟨(R (R Z595 u74 74) u92 92),(R u93 Z1527 93),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3608⟩,⟨Z790,(R u101 (R u65 Z1698 65) 101),(R u120 (R u84 Z2680 84) 120),Z3942⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1051 93),(R u101 (R u71 Z1988 71) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u71 Z366 71),(R u120 Z1228 120),(R u37 Z2284 37),Z3294⟩,⟨Z665,Z1543,(R u57 Z2490 57),Z3690⟩,⟨Z809,Z1761,(R u101 Z2742 101),Z3965⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4122,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1119,(R u120 Z2056 120),(R u121 Z3040 121)⟩,⟨Z443,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2351 u42 42),Z3327⟩,⟨(R u7 Z719 7),Z1586,(R (R Z2565 u58 58) u178 178),Z3757⟩,⟨Z873,(R (R Z1843 u44 44) u164 164),Z2786,Z4006⟩⟩,⟨⟨⟨Z292,Z4156,Z292,Z292⟩,(R u71 Z1158 71),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z531,(R Z1391 u92 92),Z2411,Z3424⟩,⟨Z762,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2639,Z3902⟩,⟨(R u84 Z905 84),(R u37 Z1880 37),(R Z2829 u56 56),Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4072,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1006 84),(R u37 Z1915 37),(R u120 Z2906 120)⟩,⟨(R u7 Z338 7),(R u84 Z1213 84),(R u106 Z2253 106),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z625 u5 5) u29 29),(R u93 Z1531 93),Z2469,Z3613⟩,⟨Z796,Z1724,(R u84 Z2689 84),Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4106,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u93 Z1067 93),Z2011,(R u121 Z2938 121)⟩,⟨(R u71 Z370 71),(R u121 Z1265 121),(R u101 Z2316 101),(R u120 Z3304 120)⟩,⟨Z680,Z1552,(R u57 Z2503 57),Z3701⟩,⟨(R u1 Z823 1),(R (R Z1791 u3 3) u33 33),Z2758,Z3970⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4130,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1124,(R u57 Z2076 57),(R u57 Z3110 57)⟩,⟨Z457,(R (R Z1336 u92 92) u122 122),Z2385,Z3353⟩,⟨(R u71 Z733 71),(R u93 Z1591 93),(R Z2588 u122 122),Z3817⟩,⟨Z884,Z1849,(R u120 Z2792 120),Z4011⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4167,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1167 71),Z2183,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z546,(R u93 Z1477 93),Z2418,Z3446⟩,⟨Z771,Z1641,Z2644,Z3914⟩,⟨Z910,(R u101 Z1890 101),(R u120 Z2837 120),(R Z4035 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4078,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1937 101),(R u120 Z2910 120)⟩,⟨(R u7 Z342 7),(R u84 Z1220 84),(R u106 Z2260 106),Z3258⟩,⟨Z632,(R u93 Z1535 93),Z2480,Z3645⟩,⟨Z800,(R u106 Z1749 106),(R u37 Z2706 37),Z3953⟩⟩,⟨⟨⟨Z159,Z4112,Z159,Z159⟩,Z1080,(R Z2035 u56 56),(R u121 Z2942 121)⟩,⟨(R u1 Z395 1),(R u121 (R u93 Z1274 93) 121),(R Z2325 u110 110),(R Z3313 u124 124)⟩,⟨(R (R Z701 u74 74) u110 110),(R (R Z1574 u27 27) u29 29),(R u121 Z2525 121),Z3743⟩,⟨(R u65 Z840 65),Z1817,Z2771,Z3975⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4142,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,(R u121 (R u106 Z2096 106) 121),(R u121 Z3132 121)⟩,⟨Z500,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2392,Z3382⟩,⟨(R u71 Z742 71),Z1597,(R Z2593 u122 122),Z3823⟩,⟨(R u84 Z894 84),Z1866,Z2796,(R Z4017 u27 27)⟩⟩,⟨⟨(R u7 Z316 7),(R u71 Z1174 71),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3199⟩,⟨Z557,(R u93 Z1490 93),Z2432,Z3501⟩,⟨Z775,Z1652,(R u60 Z2649 60),Z3924⟩,⟨(R u84 Z944 84),(R u101 Z1896 101),(R u120 Z2886 120),(R Z4040 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469048 ok2469048)
