import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2468334 : Store4 := (node (node (node (node (node (lf 286739) (lf 11611185315) (lf 1728595) (lf 1720444884832075838)) (node (lf 11879456905) (lf 130303739125901) (lf 139103053766813) (lf 3178789)) (node (lf 963857191877664914) (lf 169328347856932) (lf 13208364209916567371814) (lf 3375457)) (node (lf 10805829787) (lf 140200686117039) (lf 13503584176538450182190) (lf 1867876))) (node (node (lf 11074084997) (lf 56628540203047) (lf 120960776290500) (lf 3187075)) (node (lf 12013756563) (lf 11879702699) (lf 140202699612375) (lf 3522869)) (node (lf 119307280490633) (lf 1396149973036613654) (lf 1925227) (lf 3408231)) (node (lf 2214846489) (lf 1441187619047604256) (lf 1007699) (lf 2214846489))) (node (node (lf 9731907717) (lf 15637717129) (lf 999917878962176198) (lf 3178761)) (node (lf 12147925139) (lf 4362477613) (lf 6778806307) (lf 3440961)) (node (lf 102815008776339) (lf 94905178124557991190806554) (lf 68726792478821) (lf 3359091)) (node (lf 106113677893785) (lf 15369609413) (lf 8389615707) (lf 106113677893785))) (node (node (lf 918820095555379332) (lf 102815948431523) (lf 14832853147) (lf 3326231)) (node (lf 47832447000599) (lf 3557187603) (lf 13134568226422339960868) (lf 3293515)) (node (lf 8117288054694580748428) (lf 69823350956063) (lf 139104127590605) (lf 3408255)) (node (lf 12013838499) (lf 1794253) (lf 2072701) (lf 12013838499)))) (node (node (node (lf 1335443) (lf 125905692565667) (lf 1761491) (lf 141304358887647)) (node (lf 1543675923) (lf 1062946280693907620) (lf 139103053652125) (lf 3195179)) (node (lf 10330320810210796666888) (lf 169328347742228) (lf 1071984270166999238) (lf 3490145)) (node (lf 10671579287) (lf 140200551866551) (lf 131407344877742) (lf 10671579287))) (node (node (lf 13221601413) (lf 12282290339) (lf 120960776175764) (lf 3260675)) (node (lf 29138736029715) (lf 11745452199) (lf 122610177982622) (lf 3473719)) (node (lf 972865490711134344) (lf 100617327796375) (lf 109412288176133265261609002) (lf 3539303)) (node (lf 35736342732817) (lf 141300197744801) (lf 679987) (lf 35736342732817))) (node (node (lf 1155085) (lf 1044931881714614408) (lf 999917328870719638) (lf 3162383)) (node (lf 10268876933) (lf 11879702701) (lf 13060772241828668530722) (lf 3547567)) (node (lf 981871590655615122) (lf 1126004372998013082) (lf 7315693645) (lf 3449251)) (node (lf 864779649745649816) (lf 1630279) (lf 8523833403) (lf 864779649745649816))) (node (node (lf 1302673) (lf 129205167055019) (lf 9224371956933029675162) (lf 3473689)) (node (lf 10256777031044749778962) (lf 3959840803) (lf 130307497681093) (lf 3342675)) (node (lf 990879889489035404) (lf 69823216705583) (lf 1135037413930598604) (lf 3539327)) (node (lf 15235080355) (lf 1679437) (lf 1711436586065690716) (lf 15235080355)))) (node (node (node (lf 2483101701) (lf 12148056197) (lf 14430134419) (lf 1153061709118554302)) (node (lf 5570224147) (lf 1062946280693858444) (lf 8523604059) (lf 3457327)) (node (lf 1261025489527668744) (lf 99517749035156) (lf 1071983720075411622) (lf 3342691)) (node (lf 14966579351) (lf 140200551833759) (lf 7449976881) (lf 14966579351))) (node (node (lf 7231862348606289805445) (lf 15503646887) (lf 1540282755446358038) (lf 3350935)) (node (lf 29138736029701) (lf 16040452263) (lf 193520355475488) (lf 3391803)) (node (lf 32437539397651) (lf 100617260679318) (lf 16846282987) (lf 3285391)) (node (lf 2214797329) (lf 140750441922720) (lf 2056371) (lf 2214797329))) (node (node (lf 9887797112474236461060) (lf 1400875) (lf 6376104027) (lf 3293455)) (node (lf 12147990677) (lf 11879686289) (lf 15772475619) (lf 3424585)) (node (lf 1286173) (lf 35738356244535) (lf 7315497005) (lf 3391869)) (node (lf 2617548835) (lf 1884359) (lf 16980599019) (lf 2617548835))) (node (node (lf 1187857) (lf 1053944579064430763) (lf 68725718605853) (lf 3326235)) (node (lf 118207768879251) (lf 12148170899) (lf 1062977070778040516) (lf 3473751)) (node (lf 4228128799) (lf 96114251527134608856825886) (lf 1135037413527748780) (lf 1409068)) (node (lf 29140078338083) (lf 14832771277) (lf 1153060609606910172) (lf 29140078338083)))) (node (node (node (lf 2483200005) (lf 8412526040113556504708) (lf 14832787605) (lf 17249059068)) (node (lf 14161191059) (lf 3154468903) (lf 69825364451415) (lf 3391797)) (node (lf 88520954929289) (lf 34638307581975) (lf 860263) (lf 3457381)) (node (lf 18144022470681) (lf 1581121) (lf 202317522370608) (lf 18144022470681))) (node (node (lf 1677795333) (lf 11208532105) (lf 122610110881943) (lf 3514795)) (node (lf 99516071190675) (lf 35737416622125) (lf 23623073824) (lf 3277119)) (node (lf 120407194837147) (lf 11584834533905444192282) (lf 1941613) (lf 3457393)) (node (lf 88521357631641) (lf 1613893) (lf 137454121795762) (lf 88521357631641))) (node (node (lf 95117487743109) (lf 58827831877675) (lf 8255168603) (lf 3178773)) (node (lf 30238247673875) (lf 1466419) (lf 1876069) (lf 3162443)) (node (lf 10478164982626875768844) (lf 35738356211759) (lf 68726792233005) (lf 3506557)) (node (lf 6644129827) (lf 1477237857080344584) (lf 17114816731) (lf 6644129827))) (node (node (lf 9731940489) (lf 11068532859376786292772) (lf 68725718491165) (lf 3522847)) (node (lf 100615985488019) (lf 12550824099) (lf 1062977070777794724) (lf 3211615)) (node (lf 6375596059) (lf 140200686117051) (lf 7449960495) (lf 1523770)) (node (lf 55528894341157) (lf 15906611405) (lf 140754468831452) (lf 55528894341157))))) (node (node (node (node (lf 141839281831940) (lf 12148056227) (lf 6107619411) (lf 1720444884831944766)) (node (lf 11879587985) (lf 130304007577741) (lf 16980353229) (lf 3227941)) (node (lf 963870386419851410) (lf 169328347856916) (lf 13208337187768711561254) (lf 3408225)) (node (lf 10805829783) (lf 140200686117023) (lf 140203773485287) (lf 1884262))) (node (node (lf 13221568645) (lf 1324087980348203042) (lf 120960776290452) (lf 3195139)) (node (lf 7748434236364146507923) (lf 11879702695) (lf 122610245099679) (lf 3359031)) (node (lf 720660063086346376) (lf 11437260579116744491030) (lf 7449976939) (lf 3424615)) (node (lf 4362346527) (lf 1441187619047604256) (lf 1007667) (lf 4362346527))) (node (node (lf 10268778629) (lf 15637815433) (lf 999917878962176150) (lf 3227913)) (node (lf 86321931657349) (lf 3288702993) (lf 7181492323) (lf 3473729)) (node (lf 120409073901723) (lf 855786745484361882) (lf 59930565189677) (lf 3391859)) (node (lf 106113677893777) (lf 13758931077) (lf 8389615675) (lf 106113677893777))) (node (node (lf 918828891648401540) (lf 129204227498147) (lf 14967070875) (lf 3375385)) (node (lf 30238650327059) (lf 3959873587) (lf 130307766132963) (lf 3342667)) (node (lf 990879889489084564) (lf 34638576148527) (lf 139104127590573) (lf 3441023)) (node (lf 15235063971) (lf 1925325) (lf 1711436586065690716) (lf 15235063971)))) (node (node (node (lf 10872832132) (lf 12148121765) (lf 1794259) (lf 141304358887615)) (node (lf 1812111379) (lf 8707655931444491223180) (lf 1135028616763637916) (lf 3309867)) (node (lf 1261025489527685140) (lf 99517816152213) (lf 1071984270166999206) (lf 3514795)) (node (lf 12819095707) (lf 140200551866543) (lf 139654017663150) (lf 12819095707))) (node (node (lf 11074183301) (lf 15503515811) (lf 1761367) (lf 3285391)) (node (lf 29139004465171) (lf 12819226795) (lf 139652943790238) (lf 3506487)) (node (lf 972865490711117960) (lf 105015642742935) (lf 16040960235) (lf 3359083)) (node (lf 2214830097) (lf 141300197630113) (lf 1666398938913718322) (lf 2214830097))) (node (node (lf 24740152582149) (lf 127554490237064) (lf 14564384921) (lf 3211535)) (node (lf 12147957909) (lf 106114751783085) (lf 15504023779) (lf 3227973)) (node (lf 981886983952629915) (lf 1126002723126591642) (lf 7315693613) (lf 3187075)) (node (lf 864779649745617040) (lf 6912925767) (lf 8255266875) (lf 864779649745617040))) (node (node (lf 1433745) (lf 129205167022243) (lf 1810525) (lf 3490073)) (node (lf 10256777044239291965458) (lf 12282405043) (lf 130307497681061) (lf 3359063)) (node (lf 1302559) (lf 69823216705567) (lf 1135037413930598572) (lf 1245208)) (node (lf 12013887651) (lf 6241755205) (lf 208915598770268) (lf 12013887651)))) (node (node (node (lf 4630585349) (lf 15369412773) (lf 14698569875) (lf 1153061709118423230)) (node (lf 10134659219) (lf 3288719399) (lf 8523604055) (lf 3522863)) (node (lf 88520954929301) (lf 99517749035156) (lf 1908841) (lf 3375461)) (node (lf 14966841503) (lf 7084410014100092207262) (lf 202317522370664) (lf 14966841503))) (node (node (lf 1122313) (lf 127005875364007) (lf 1540278906820018198) (lf 3416479)) (node (lf 29139004465157) (lf 16040583343) (lf 193520355475488) (lf 3440955)) (node (lf 50031738724379) (lf 104465886920854) (lf 16040943787) (lf 3375473)) (node (lf 4362346521) (lf 1153027620231053472) (lf 1859795) (lf 4362346521))) (node (node (lf 9887797121270329483268) (lf 32438747504683) (lf 6241869907) (lf 3326223)) (node (lf 12147925125) (lf 106114751766673) (lf 15504007331) (lf 3457353)) (node (lf 51129505521691) (lf 35738356244527) (lf 68726792429645) (lf 3416479)) (node (lf 2885984291) (lf 4765294601) (lf 16980599003) (lf 2885984291))) (node (node (lf 3288473609) (lf 1053944579064422562) (lf 8389369933) (lf 3391773)) (node (lf 100615985504407) (lf 12550856883) (lf 1062977070778040484) (lf 3490135)) (node (lf 6375612447) (lf 106115691405495) (lf 1957999) (lf 1474612)) (node (lf 55528357404707) (lf 14832738501) (lf 140754468946156) (lf 55528357404707)))) (node (node (node (lf 78582687194285503361908741) (lf 1368103) (lf 14832836805) (lf 17249059008)) (node (lf 10403111059) (lf 7449468971) (lf 69825364451359) (lf 3424565)) (node (lf 119307817394327) (lf 1396149973036711974) (lf 860261) (lf 3506533)) (node (lf 35736342749213) (lf 1441187619047604256) (lf 202317522337840) (lf 35736342749213))) (node (node (lf 1677860873) (lf 15637733541) (lf 119311441649815) (lf 3522821)) (node (lf 10268876947) (lf 3288719405) (lf 1859683) (lf 3350935)) (node (lf 102814874558611) (lf 11585104751532957909034) (lf 7315742821) (lf 3482023)) (node (lf 106113677910173) (lf 6778626117) (lf 2056315) (lf 106113677910173))) (node (node (lf 95118293082253) (lf 58827831861283) (lf 6376087579) (lf 3227925)) (node (lf 47830433718291) (lf 3691421747) (lf 13134568226422340206660) (lf 3195211)) (node (lf 88521223397517) (lf 35738356211743) (lf 139104127639781) (lf 3539325)) (node (lf 87650737709102135901454371) (lf 180326886850568) (lf 17114816699) (lf 87650737709102135901454371))) (node (node (lf 10805715085) (lf 11068532859376786243596) (lf 12839492372788972978204) (lf 3178785)) (node (lf 118209782145171) (lf 12550824083) (lf 1892455) (lf 3244383)) (node (lf 6375596055) (lf 106115691372719) (lf 8523735143) (lf 139650460008506)) (node (lf 55528357404677) (lf 14832738445) (lf 2089087) (lf 55528357404677))))) (node (node (node (node (lf 1204357) (lf 15369281699) (lf 5839151123) (lf 1720444884026638398)) (node (lf 7674638256168252833928) (lf 130303739076749) (lf 14832738461) (lf 3211559)) (node (lf 1253401) (lf 1387137825643986964) (lf 131407277777123) (lf 3440993)) (node (lf 12819112095) (lf 105015911309487) (lf 140203773485231) (lf 2064508))) (node (node (lf 10000375941) (lf 1324114368627269666) (lf 118761350267028) (lf 3227907)) (node (lf 1220629) (lf 12819243183) (lf 140202699612319) (lf 3408183)) (node (lf 972865490711134356) (lf 105015642841255) (lf 7315742763) (lf 3457383)) (node (lf 35736342732825) (lf 175926222913568) (lf 811091) (lf 35736342732825))) (node (node (lf 10268844169) (lf 96768164659336) (lf 972895731106496662) (lf 3178765)) (node (lf 10537345173) (lf 4362477585) (lf 6913024035) (lf 3506497)) (node (lf 120409073868947) (lf 1126004372998078634) (lf 68726792478765) (lf 3424627)) (node (lf 106113677861009) (lf 15369543813) (lf 8523833451) (lf 106113677861009))) (node (node (lf 918828892453707908) (lf 129205167038635) (lf 14698569883) (lf 3408153)) (node (lf 47832446984211) (lf 3691405347) (lf 128108474425541) (lf 3227987)) (node (lf 990879889489084556) (lf 34638576148511) (lf 130307497500845) (lf 3473791)) (node (lf 11476983971) (lf 1925339) (lf 208915598884972) (lf 11476983971)))) (node (node (node (lf 1089541) (lf 11611185285) (lf 1728659) (lf 140204578824383)) (node (lf 5570207763) (lf 1062946280693907596) (lf 1826911) (lf 3391789)) (node (lf 1261021641035644936) (lf 12148162724) (lf 1044962122311188646) (lf 3539297)) (node (lf 14966579355) (lf 140200551866527) (lf 139654017630382) (lf 14966579355))) (node (node (lf 13221666949) (lf 12282355879) (lf 52232641470535) (lf 3293443)) (node (lf 15944596496389) (lf 16040452267) (lf 139652943757470) (lf 3522871)) (node (lf 1269787) (lf 104465887019174) (lf 15906726115) (lf 3441003)) (node (lf 4362346525) (lf 106115624206496) (lf 2056419) (lf 4362346525))) (node (node (lf 24740957921293) (lf 127555161342088) (lf 14564376728) (lf 3244303)) (node (lf 99516339626117) (lf 12953460911) (lf 15772459235) (lf 3227975)) (node (lf 981886983818403986) (lf 9224227823600260169882) (lf 8389501005) (lf 3219847)) (node (lf 864779649611399312) (lf 179227241136199) (lf 8255135803) (lf 864779649611399312))) (node (node (lf 1433759) (lf 837765199746654370) (lf 8389369947) (lf 3522841)) (node (lf 87421443301523) (lf 12550840499) (lf 130307766132933) (lf 3408215)) (node (lf 2214846491) (lf 69823216672815) (lf 1067481769849749676) (lf 1277980)) (node (lf 8338730055520019054755) (lf 5167947789) (lf 141304224768237) (lf 8338730055520019054755)))) (node (node (node (lf 2483134469) (lf 15369281669) (lf 14832836819) (lf 1148555359906676926)) (node (lf 10403094675) (lf 4228259887) (lf 6376054815) (lf 3178801)) (node (lf 84122774184073) (lf 12148048020) (lf 7047274597) (lf 3391845)) (node (lf 8191210140627843104918) (lf 9371810785588751483038) (lf 1657385143260479536) (lf 8191210140627843104918))) (node (node (lf 13745036271621) (lf 1035927981531652258) (lf 1540282755446259734) (lf 3449251)) (node (lf 10182728842672787832836) (lf 8781505959783715651750) (lf 193520355475488) (lf 3506491)) (node (lf 10404368998033204142098) (lf 855784546461073558) (lf 15772442795) (lf 3408241)) (node (lf 4362346513) (lf 1153027620231053472) (lf 1859763) (lf 4362346513))) (node (node (lf 9887797121271134789636) (lf 32438613270563) (lf 6241869851) (lf 3457297)) (node (lf 6641530511650192507012) (lf 12953460881) (lf 15772442787) (lf 3490121)) (node (lf 10477894764999764770828) (lf 35738356244511) (lf 68726792429613) (lf 3441021)) (node (lf 2886000675) (lf 180326886850628) (lf 16980598971) (lf 2886000675))) (node (node (lf 3288604689) (lf 1417261) (lf 6241755165) (lf 3490077)) (node (lf 118208171548823) (lf 12282388643) (lf 1044961022799544484) (lf 3539287)) (node (lf 2080595991) (lf 106115691405487) (lf 7449960551) (lf 102266795671606)) (node (lf 55528894275619) (lf 15906480325) (lf 140754468946140) (lf 55528894275619)))) (node (node (node (lf 9463472261) (lf 30239724199971) (lf 14564237461) (lf 17249042624)) (node (lf 12013723795) (lf 4228243495) (lf 69825364418591) (lf 3473717)) (node (lf 119307280507017) (lf 1396149973036711958) (lf 15638257893) (lf 3539301)) (node (lf 2214846493) (lf 175926223028272) (lf 202317388120112) (lf 2214846493))) (node (node (lf 1188963496839159812) (lf 11879637129) (lf 118211661586583) (lf 3547567)) (node (lf 99516339626131) (lf 4362477615) (lf 6913040483) (lf 3375425)) (node (lf 120407060603027) (lf 11585104751532957909018) (lf 8389501035) (lf 3506545)) (node (lf 106113677910169) (lf 6778560517) (lf 8523849851) (lf 106113677910169))) (node (node (lf 95118293049477) (lf 10994736874783114616866) (lf 14967087323) (lf 3211543)) (node (lf 30238650343447) (lf 3959857203) (lf 13134568226422340206628) (lf 3244363)) (node (lf 121506572230805) (lf 69823350956087) (lf 130307900350637) (lf 3359103)) (node (lf 11208532131) (lf 180326886834184) (lf 16846250171) (lf 11208532131))) (node (node (lf 11879456909) (lf 130304007577771) (lf 16980353243) (lf 3359011)) (node (lf 118209782210711) (lf 6863008549520194945170) (lf 61029942616135) (lf 3318163)) (node (lf 6375858207) (lf 106115691372703) (lf 7449927727) (lf 1572928)) (node (lf 55528894275589) (lf 15906480269) (lf 69826438225983) (lf 55528894275589))))) (node (node (node (node (lf 1335429) (lf 99517413499043) (lf 1522266157846519826) (lf 141304358985967)) (node (lf 1204243) (lf 792728653582860428) (lf 16980353181) (lf 3227943)) (node (lf 18143619768341) (lf 1387137825643986964) (lf 128108608643239) (lf 3473761)) (node (lf 14966595743) (lf 105015911309471) (lf 140203773452463) (lf 2080894))) (node (node (lf 11074117765) (lf 11745419427) (lf 120960373522580) (lf 3252619)) (node (lf 15944596496403) (lf 16040468655) (lf 140202699579551) (lf 3424567)) (node (lf 972861642219094152) (lf 105015642841239) (lf 7449960491) (lf 3506535)) (node (lf 2214830105) (lf 141300197744817) (lf 811059) (lf 2214830105))) (node (node (lf 83572548509828) (lf 127555161342116) (lf 999917878962077846) (lf 3195149)) (node (lf 99516071190661) (lf 11215908654132681342992) (lf 7181459491) (lf 3522881)) (node (lf 837756402579759250) (lf 1126004372998078618) (lf 8389501029) (lf 3252619)) (node (lf 725166411895472272) (lf 125358017388676) (lf 8523833435) (lf 725166411895472272))) (node (node (lf 148437157003280) (lf 102816082649251) (lf 16846119067) (lf 3424537)) (node (lf 47832447049751) (lf 3691405331) (lf 128108474425509) (lf 3277139)) (node (lf 990878240020267148) (lf 69823216705591) (lf 139104127393965) (lf 3506559)) (node (lf 12013854883) (lf 15705260236) (lf 208915598884956) (lf 12013854883)))) (node (node (node (lf 872488965) (lf 15369347237) (lf 14698602707) (lf 1153061709118554334)) (node (lf 1812127763) (lf 1062944631225090188) (lf 6376087639) (lf 3522861)) (node (lf 1261025489527685128) (lf 12148162708) (lf 1071984270166769830) (lf 3309923)) (node (lf 12819095703) (lf 140200551833775) (lf 7449976937) (lf 12819095703))) (node (node (lf 13221798021) (lf 15503581351) (lf 1540282755446358086) (lf 3326211)) (node (lf 29139004497941) (lf 12819226791) (lf 23623090268) (lf 3359035)) (node (lf 32437673631771) (lf 104465887019158) (lf 15906726059) (lf 3211631)) (node (lf 35736342700049) (lf 140750441922736) (lf 2056403) (lf 35736342700049))) (node (node (lf 24740957888517) (lf 127555161325704) (lf 1794139) (lf 3260687)) (node (lf 10537312389) (lf 12953460909) (lf 15369789603) (lf 3375433)) (node (lf 981886983952621714) (lf 1564735) (lf 8389500973) (lf 3375485)) (node (lf 1335331) (lf 1753287) (lf 17114833147) (lf 1335331))) (node (node (lf 11678236816) (lf 1053937981860438178) (lf 6241869853) (lf 3244315)) (node (lf 100615582834835) (lf 12148170915) (lf 130307497435301) (lf 3424599)) (node (lf 2214846487) (lf 69823216672799) (lf 1135037413930401964) (lf 102266124582956)) (node (lf 1351717) (lf 7315628109) (lf 141304224653533) (lf 1351717)))) (node (node (node (lf 4630618117) (lf 125905692565637) (lf 14564352149) (lf 141304359002305)) (node (lf 12013707411) (lf 7449485359) (lf 8523603999) (lf 3375413)) (node (lf 119307280507029) (lf 1499191) (lf 7047274597) (lf 3424613)) (node (lf 1318945) (lf 9371810785588483047582) (lf 1657385143260479536) (lf 1318945))) (node (node (lf 1140924421) (lf 11879637157) (lf 12617996332616565440534) (lf 3482023)) (node (lf 86321931657363) (lf 1450033) (lf 23623090208) (lf 3522875)) (node (lf 102815008792731) (lf 1531963) (lf 9224444023324234498218) (lf 3441009)) (node (lf 87045020344130017658339344) (lf 140750441808032) (lf 1728691) (lf 87045020344130017658339344))) (node (node (lf 86321394720901) (lf 58826892337187) (lf 6376087635) (lf 3490065)) (node (lf 1237015) (lf 864788446912544912) (lf 1053968771944571042) (lf 3539273)) (node (lf 10478164982626875818004) (lf 69823350956091) (lf 59930162339885) (lf 3473789)) (node (lf 6644097059) (lf 180324605132808) (lf 17114816747) (lf 6644097059))) (node (node (lf 10035244966473436856328) (lf 59926672416811) (lf 8389369885) (lf 3522845)) (node (lf 118209782161559) (lf 12282388627) (lf 1062975421309026468) (lf 3277149)) (node (lf 4228112411) (lf 106115691405471) (lf 8523735147) (lf 1490998)) (node (lf 29140078338053) (lf 13758931085) (lf 139105000063196) (lf 29140078338053)))) (node (node (node (lf 10000343173) (lf 56628540137507) (lf 14832672917) (lf 3162371)) (node (lf 14161207443) (lf 91277957943850287122169894) (lf 12913288357382577635358) (lf 3506485)) (node (lf 88520954912905) (lf 1396146124410372118) (lf 15638249700) (lf 3359079)) (node (lf 35736342749209) (lf 175926223028256) (lf 1007715) (lf 35736342749209))) (node (node (lf 84122371432581) (lf 15637815463) (lf 122609976533143) (lf 3383707)) (node (lf 10537312403) (lf 35737416605713) (lf 7181475939) (lf 3408193)) (node (lf 120409073885339) (lf 11585104749883086422042) (lf 7315742765) (lf 3539313)) (node (lf 88521223381137) (lf 1459221259950268420) (lf 8389615723) (lf 88521223381137))) (node (node (lf 112711552966797) (lf 102816082665643) (lf 14832853203) (lf 3277079)) (node (lf 47830836387863) (lf 3557187619) (lf 13134550210374361710628) (lf 3260747)) (node (lf 720662262378037388) (lf 69823350956079) (lf 139104127639725) (lf 3383707)) (node (lf 11476967587) (lf 181426532859980) (lf 16846119099) (lf 11476967587))) (node (node (lf 10805715081) (lf 130303739125925) (lf 14832853149) (lf 3391779)) (node (lf 819742003801809042) (lf 1482805) (lf 13208364209916567371846) (lf 3342687)) (node (lf 86441664369572614550798358) (lf 140200686117047) (lf 8523735087) (lf 1753174)) (node (lf 10773348923200854310916) (lf 1712332) (lf 1720444884832075870) (lf 10773348923200854310916))))))
set_option maxRecDepth 524288 in
private def p2468334 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24a617981e98bba09941a241e783d2079c2dc467b808a048a24ec149068d126624e8499100906de03381b70c921d2c33d46b98b061842327c5730b350dc61b886b900cd0d26398864e86870d242d88342924f124c47e4925841a093a3f2c75f0fc9248e2de85e692430174106828e923f03c4221491d841e214242ec32f065a03cc42e491b845a0cb20e6c5bd039924660c7806e88bf117c22e8440922f0df41bd806e922b0b544154913871e0e44037491181ae0652487c0450109243626684f29217153c2f549098046091234dc2b70b39073634d81cd0bcd241e06b848d08852416299826e920708041308286920309840f648ff8806123c21748fd8b7a180a47dc74b0c3e000a365c7470d950a4e149859491f3035c21946438e8e190a47bc4d30b71207e2228447081e12aa3a8c81f0ea123d616783ae91e71ee43a748f1884e10a4477c409089923b62e188eb88ee179a371c6e307bd23a6176831291cf043c31b83a491cb14e42fb48e3822219ae335870b0d3e0c0a470c2db063d237e243842291bb02bc18148db88fa11a2417c331065e0abc41748d985d60c4246bc023008d1c6638c84dc87370d44171839b0f6e232a46ac0dd01b21ec2469c0d711a3123422448cf8bca23363f9859c9197038418e48c98796140a34ac22910050b2e16982cb00dd0b1e163869500cd210e0d384b88e33210c38c46678cce1d2438284b8906720cc33548c78a8e1792336c7490ccd18f631e866c918b173c3c3464b8c96019a351c7d5022118fe351863f0d7a0e7a461c0d1061d0a861508270861b084c18648c18ffa12e236ec6dd07bd22fe0d2839e917b03dc22248af813622ba45dc2c1074922e60d9839e916f035c19748b5835a0e92459c0fb0661046608c82448dbf08a4196462b87be18ac36f48b18552079413948af8312053a3d9c70b0cd518de3d986668c6b1a6c34e86350c6e1d5438c85e90b3e1372456c265051d224e265851d112522ae07b8330914f0b042a788a69153147412348a78b860d442f288a58f820e72451c4dd0b3e1792450c1b30ffe179244dc47d11351bae3af86ea812b02542308148913f071416a83b48d73193c39886b8913b061c041806e8cb3000c05a861f0e96196244dc40b084d22661e083e6912f08541e284f4912b03cc03747d38fa61aba449c20509e51d763ae875f0d2d224629885b8911f032421246d981060a9c03746218c421b641ef488d868e118c30a488b8b7a1792444c2dd060e1f1c2f241cd8e921d520e4c1c900d207320c6c18d08c612aa443c4bd0a0122162e4833a9107168c3014881859e21c243fc367063921f62d185e6870f19d40378137070e0d1a33ac25f0ce921ee157824c90f315ec2c948778b5a17da36dc6db07bd19d61c283448c7318e433a487585ba0c1a439c38b071a01ba438c201048921be130834a90db0314243840908450dde1ba837690d7124c3014869859201ba433c389065d21962d9842290c702f418744b588b6115425a48618fd61d3a42fc24d03ba093a404c46b09711c7e404871e90bb08b4037485b84c20a2242cc4cb09e1215e2b184f290ab081c18646738ea619ca429c8170611214626584f4909f14e423585f0909b0e44197484b87ea0fcc2f848498462092a34cc3090c6718cc34c47f781720c421a6c5db069918ce31987f6908f16f42aa85e4908b170c2f348438e761d5a420c22905ea0cc241fc229048920f616d8304905b20b438c483b86fe184241cc3050f5a137a41bc2eb06190dde1bb806e906b08b41bd833290671c2c3ac4831854a20be0c2806e905b0c1c31b869c8cef18f433b482b859a01ba414c4e1104f1cd438ac7530e292096127824d03ba0862411c25106952086101830c903f18cc38184b8903b102c211481b8d7e1a363a9868c9033158c2f948178f2e1afa344c74d0d1120562d885f690270bb41864811881a028a38bc7490e2d203e3f58700901b138c2dc480b831a0522404c75f0e65201e1b38602900b019c1ef864b0e9a1b6a401c32d0662063c0804801890e17d23ffc7c107491ff636287098e161c223fdc4b30ff31d443a987028fef1afc1d247f5881211123f9c7bf0e691fc63f587328fdf0bc4060830e8fb71f6c3ae47238e921c8a356c63d0d591fb61e284f68fd71d7c3ae47e9861a0c3c06087928fcf17542dc47e58e3e14023f1c4cb0a3a142a07fc189013603fa3f0c49309651f7e24385f68fbb1d8c353c7490d4d1bbe3b187490ddd1f6e3af86bc8fb30c0c350c63d0d411f5e20484408fab1a643a986648fa71d7c3a747d18176103421147418e8216aa3e7c0d10625194e02d82908c63019c31886528f9b07e418047cb83ca08d23e4c2dd0bd20c0c3e3c79d0ea91f1616e830283bf0a4414681df04e51f0e1cf87c18d7e1efe3a987508f7b104c2dc47bb8e261ee63af871e8f6f1af43dac75f0d451ece3a486c08f63000c03386230e9a192a313c0030c4b189c31247af89ba1eb634e87ab8e761c623d4c2dd06011e9e16d83008f4b0b6c18146c78c7a1b1a3d1c47d09060f9a3d0c00307be18943a386dc8f3f1b0416d83010f3b18d434d479b800618c431747998b8617923cbc7530d311a56324874b0d291e56105830c8f27080c108800a8f23169c18d478f844215f4280478d88ea12e23c5c46f091e12ca3c4c2c10739) (ReplayFast.packedGroup 6 0x289e2df85e4944b15fc2bb88048ff71fec2f34a23803e00ac1254a21804600bc1254a1f8a3221e250ec20d00ba0a44143852f04e5286e159839494331afc3df85ea942f15ec4dd4a158a8e146c46748f391e6222a509c51907960f6a508c709095d283e2f187f98ff212ba443c515110d2836445835d0f8524ae495832e94170b2c1d749f393e622e240fc6ab0d4e1b543b189f68ffb1ff425b4447888e111440f85b7032624b2028c63b0c8a0142504c2c5074928162e28a048a9314ec2a44a0788121082502c5c71009280e26885b8940311f421149ff8b8e17fa4fec0e1119616a421849fb81c20d744fcc8b90d7a1bac3f589f78862168443549f5879210d2335c66b02151c7e38f859a8f6f1edc37243a38c1e1844246834f096e1ff41d149f3902e0c0a4f8c5d308fa17d23b7c8db0edd1c7e38f84fe93df1c743508308936313fc39387230daa1d8c21785a1137920ae4f789b1122e06ec41583ae93df070c16a83b693db1c4434b495d8862257408549eb848e092c040804693d3069c08549e7899614324f2c5b70845278e1e2889a93c3109c27785f693bf0d6c4eec1a3073d276e1d0859d0d261b0a4ecc2af0562184231bc0b10d320e94008863683cb0aa40f2430583fa0c1249bc2f9126d275e17d813b068d07960f2826e93ab0b6c1ae831c9027082c40949d385d60cb2354c6910d51274621089cf8846273601683c6939702740814233922e0cb419782331129272617a82f70015271e06f80db0f61271617282e70c451ffe3ff85ea938717fc3f885928fe7222c2cac7f30b2927063368704937f1eac3ab85e4937b124c2ff49bb8bca1fcc2c949b98bca1f1c18049b7867a023c4dac33b067a149409a86710dc526ce17882ef00151f761b382e312b21f7446549b1922e0ec24d7c36506c618b2209c41305e216e20b6c355073e05b419e49ad897e136a4cac2e301ba26524d5c5a50a0526a636e84c10c4d269e02e81688d131a2432546538ca60eb21a0c2e306812696178800a93470d9c300434186ce0d020bbc33f067605dc09a49a18aee18024cfc37f065d26760ba833c9337103c2dc46538ca6245a4ccc1af0c59265e0cf839e932b0d9418e49938ba2174c1f3499186de0db4325498f835612e24c6c1ad073d262e311868493130d3c4a84987833e0d541cf49858ac617da4c1c19f02f6042a4c0c17102e6180a4bac5c9092e25d24bfc5c906d215fc300487790ee13da4bec5730a1515262a486dc92f715ec2ff49798a7612fc26e497781ae042a4bac36b0c0525ce096848d08d125c62e8855b0bed22fe1ab88be92df0edc1d8837d059525ae3e2835712d518ce31987c492db1f140d9896b902e0e7a4b4c35f06c218b24b3c71d09bd25962e4835710d5258e295858892c30cb4198818f12bf024c080495d8dd6198a4adc09f0b7125662e4886a92af17244a849558bfe1bbc21749538e1212e24a8c57b0c01253e0c5819308d1076e12a84c503b525363ee8600817b033405e800a929719fc334486385e2218a47dc5270007000c345825c91b717d42fc85d10ba6159c1f3488984a61ec23afc2c10b3918de31b81108ea70134324474d8312026c081474b80b60a1a3a4c5af08451d1e15e853d10091d1631886fe8e87160c26885368e770b3c1d6473984c224d41f341e985f607a41f347318bbe11a2396c4cd0b710d36179838906991cae17d82f900151c9616f82e10c4d0fee38783fb051a0fdc213470f87f20fd4213470b85e60e242ed8344810b010404246fd8922124c371862b0caa1e6c26087108de70be41a546e98256048c22581028dcf16dc21346e585b60c72370c2db063505160a2800a8d0323ec31386810dba154c0ff46db8b86222235dc5d311b519c635d86708cc31aec33043df8dfa0f7a033c6fd00cd000e37e80028c531cc431444078e8e101a343c7470d0d1a0e3a386828cb71d1c32d46cd8e8e1b32364c74d0db5188e3a686228c8f1d34323463b8e9618ea14fc6c9053d05fe364817e80371b2400d468f8d921a3a2d5c7490b551b463a486d08cfb1d4c33e464d8ea61932358c7530d61192638586488dab1c2c37946d38e161b52328c73b0ca101de39d80768d271cec39c46918e761c9233fc73b0da519e63af867883b71d7c0ed45ab8e8a16aa33ec7430b5514a639685288cf31cac29444c98e1e1322203c6e5080d195e37484068cab1b9c20343df8dc20f7a14fc693053d1946348829e83b719f40ed464d8cfe076a0bfc67902fd01de32a80768c93195c03b40678ca2019a31dc64900cd18b63268066803718ec00d40038c5a000a314c62900052526295858a870f0bcc1c3488d8bbe223246dc40b11b522b62af88ac8ceb0bcc33a487f85c621fa482c3891291215617788548f970aa43e5415d855a241204ac15d0129221e2bd888686930d2403349498bb61852428c51d10a1251e26584f2928b08bc15a46238c46000a4a1c273050d25060208244927f098c14446b78d921ada357c75f0d5d20c6041883090d30b44434493d899e07b249dc5a709b924e607d832e8c3f000c0ff861f0e961a023a0c4dd0b4e0c12388c75f0e8118be00184c90c5e1aec388493784c20d1249ac5dd068924ce13181ec92630b440374625826a000c312866e925f010c094492d81fa0cba495c5b10c250fee1fc83fb0519)) (q (ReplayFast.packedGroup 6 0x202640485f6963f0bcc1a24a09836a282258ec0af0f492c6e05480b10f35285e2de8a168fe7170c545430d8af61fca0ffc2eb061902d60ff800101692c661e5842e819b033402e8166962f153458ac4790bd52c4e2a785e491cb11ac4724b1183820eb257acaf5061125ee2d0897a961f17542fb4b0d88d6248a56ec6bf0f7e2b72585c40d00152c2606b8434960f03bc1984b05841623a2581c35113190dd610683749603082c18a4af785c62bda57fc44b0fad0c7e044831e957f0afc402493185ce036418f49018a2a2afa439c39d0f82211a40bc8170f4921be34e879d0f561d5445147d58faa042a3a5c7550b4e1c5c26e4739920e180a379c22b12010a96130800710de0a9439c834300be04dc4348902872f1e042a3878485571fac49342a585561d2c41882a5072e062c498439784c2001c43781650de612141f342ab84c2001c43782f900be016c1f3837710e6135437985dd03160e1c1cb82ab05660a1429b474b84c2001c43782f90402240c3a5805f07ce135437982ab031601ba57ec5670abe0f9a34cc0af034a1a6257dc5f307f217d240ac81506252be60b1816700f6018a57bc367063521f63cb87bf10fa0c0a57ac0b30e492bce3ea830890df04fc2ef872b10dd2bc61fe85f695df0f143734aed87a21122575c26b0de52a363ce8a8c95530b74554437580ba0a42134c37504d20d12379c5dd0de52ba612f8286926b177c09f8346923f14bc49a49198386015c0b44081876e0ec415280811231197e208891e86930d2432f80ea9597154c23985ea94631e5c3df8309060228c45584a29869e0d4430985db0ef1240617c84d3040224024bec21b12f91cc609f87308e4f231423e85f08ae31454393456b8ad60f8c2b84a1d858a28a2495c00714391d4e0d587528e730be439c4391872224aa0edc2e903b508262ae8208927f0b4456547438bae1d0a104c209127d2b9e1ce83a506a606d431642a3849e0a8c11a4ae584ca0d2a571c55f0be52b8607089e895bf0f2c56d4add88ee17aa56dc51907a918fe31f86e0812b062c04a4ad98f8e17aa56bc069008a040c0944ad588121dfa569c23113cd2b462b1829092830b544a04acf819e002a566c37305e60cb2565c20d12812b2654d82470402002a563c3c509ee21dc26687a293cf14744f34ac58ba2156c2f949c38b7a151c239846d144a270a561c5b706521122560c48d13852afe2a58ab9104e21e255ec917125a01ba1c2c2f3045a0e141964abb8e1212da55cc1f90a9628424aac5190af6255255bc86112ad2ad6269822b0a151a560048694872b062c1ca4ab38276059a464c517097a2322558ca7714812abe1dd83bd0f412ab6198818f065919362de85fe83e70b8c25e821f04aa07cc281864d0e4114a62ba82590a512aae068831493b706cc4ed482d8a9607e44168a10955307e418349bf8b8626fa52fc477035a297a54bc897078a2a5c2668aa7890a11fc1f34aa5878600c21f9c42508460fcc1e34aa3834e11dc52f4aa181360d3254fc247150a0b5a54ec22d071e0cb2393c547097a140c39087270f7e1b542f285a108652a2e2a389bf15152a6e123802104991a5617a869495330b4402089248dbf0bd436f4a97912e033c2d98426952b10340498426935726ac21949a580b605920c4c54f1115026e04d8188861f0c54187820304222692410c2ef10412a4e1b3895895132a243b04a9194ca0eb2547c36712ad2a363aa88469517151c50849919322192c24b8602942312f428a84dc937b16f42498a11137a16445074a1194221d9a07cc2f7122e03e4037410990660422544c7bf108d23ce2a3857b11e6140625e85150a0103e607c832e831306240804a87816200e40884a85848e02041254a8389262a060d68a7f8b7a11dc3fd48eb8b7a23aa4fcc49313f12246448858a91670bdc4594a7d842a081400549b18b4217fa4aac3cb092626c42cf85a512a929ee2ad8a798ac20f9a155c2ab055e07b24cdc5d9133529de2df85410bc929d623784910965195636e86550b8a1c424d4c4bf135129ce16a82cd122e01bc538c0f306651fd607b844b0fe9291638c884688e311c45224a6f88de12442574a6d83522822535c231065929a60fa81fd0e4a188c055830294cf07d43134a65838606ec037407380e6167236cc37f07620ebc49586d894c7004c1df4a61827211a252fc7510bd529763508a2e94b71a943da87bf0d7a1d1c1cf4a4983e228ba3a3c35b0e8e11b45244a598b7e15142f247478bce17ac2e0874694af06cc1d24a558a8e222a529c06b008d294647e8a4f8fb622e2526c6a103ea0c0251ac2c50e8f15343a346a98dd610d2348c303146a179a2d4c0e107961a4421985a90b4a0c7c35485028d231bd437886ad0d220c7c2d385029497180c40784b2929b1434284821b0ae625343704a3b8b8223fc51d85e6949311cc5144a4788da29162e085e6948711cc2a685ea9483179c2f283ef08da1b7251fc59d119a233c39f846d08e616fc3638a3d873a0e944ef8359036a201251dc7bf0dd928e624a848f100928de2b989bc8d471a8c1844a35814a11ac2114a3386120c04518c0b10e4928be325862d0c461c940548302927724ec1804a2d8a8e1672495c183030e24aa505c1c30376245c50548cd919a17aa515c35f06c22012513c53d144d28a615e8747100a) (ReplayFast.packedGroup 6 0x220a1cac2a501790abe2448ae481470bac188821104061e4c5aa80fb082222cc05182af072920be162882e8edf17d42ea876e8f2b0bac3ca448189022c9a063c0c70ed52d362a68a2495cb15842fb4abf8baa17d2084c10911d52a3652c8abe94d31c94203871081d707d40fe86810e4a02a44f94001800203aa500c55f04ca0a224eac489139f159c2fb47418e2a1d02490c55f04ca24822e3c5c70922180a354c9df01ce125435486bc818f031c3c348c18aaa2832436c19b13852106100822b04911fde17887f6899b13345a64691951a1f3232ec40b1401031e063877c85571e6c32b41278abe0994456828905a20182063c30f018e049c32e82ab0ee519763b98409024e031c32e877706ba0b6c3c288410b7a0b6c34b874f0d2119763b9844b055704143bb835d05b61e143bf85a11181031e0638b9081d3273c50340c785562b941ae80c70efe124c5bf85e10eda2c940628b94818f0d74082842b081221b43b681ad0c7e0d744c686bd0f6a275436287090d7e1e5c3d387a503a2006405280ab0c46108c32e846b018e03a2155cae508961dfc155835d09262dfa155c44b0efe17843b68b25018a111c15549c38c9618b453489c29183249c3b486a10d5a1e94180831b118227525c8c30f0ee52dfe0d687fd13191d7e28d854b0ebd2d9e35e8788818f125c063430f904202e41874b398f260c5257ac61b136d2ba60f881f70cb12b96093877695030b245744a1b858220ba483c72503e20c0246fc2fb0b71236e24984ae918307440728b3882930d140a4834a90b7134c17c87e690831ed43f5831d120e23f22d0c1ad08ee16823edc98d0fb6255a417c8c1074105260c581488f7b0bec3de481785f604ec57283e6840f081c42d47c3902e0e7a2d0c7c31245111e4de89710b5e174c44c8426805300a41e3443785f610da03ac075096d10de2088b7e870b0fcc0178424824f1e1c3be844711b61e142de8127046221043bf8af50ec21efc44583cf13ce0e5a093c7850f062e443bf8493024e2a043b641278f0a049c06b80c509260e140958043008a272442e83cb069e10d43778926870b1e1409380f301ae124c2de8197037e1fec03783850ef225943b386d5086d049e0628127024a2dac02189c9105d111e3be88df11b6111c420876d035a1dfc249823116ce035c2d08701096d168624986eb0fd610c42d08af4925f147453e884891bf236c2238841046217840a88b6701e62c9406288df170a21942db8b5314360cb2420c23101ee22cc5ba8841125e002a46fc0c511bd17ce30d85f2971303240054099813216e2223c8db07a2111c3d7cb890efd167e2d1859f0f5d2c2626685368b4b1bac58485a4888f03dc2234b958e9226f25c9c47710f92e4607b83d1088d2d660e7825c886f2d6420083cb086d236e46d8786971f101404484328a0707442814b8d840221a41224b8b845a0912111c6230d0a088a2d2c7eb0b492ce600c86588b4b1bac3dc842f0b4216943018b390a05236e225877f11b62e264aa8782970f19dc386497b8dd61fac4bd8430970b175430d880096d701140df8122964306e45b546898d5e1c4419e833f097e0d4c344825c95eb124c118886b0bfe0d3c2b9832d0b6a2d4a4fbc1ab096d270e57a8300937b186c2fa40c7834612ca05cc0b9018e002a4dbc5d50be5236e118877d0f0e112c3bf83cf0926279c46d876d035a12dc38086eb0fd625943bc82f316420cb406b834f13ed236e06282ab8f021e1c249877d0c36146c46d85bd142a151c16289bd1116270c3a783610555236e3c28151164a200446d85f90b5e1744387856c933b26744db4a038ba2280a5c1c0c101a6002a5c0c1f50c452dfe09d80a296b716d45ad89c8906308c441889c90661223e1e2888e94e708c453946b98bae1ae25bec02b00152dee1188a7304992de602183f28e331c642f24b778bb2128430a4217878a085c27b4b7584620cca5b9c1c5037a01ba5a7cb4f0ed92dc63d185f690af083c42b45658aca15741f34b6f889621b25b6c125025603d4022806e965b0d645964b6b837e01ba3a1c2650e852da60df8123018602dc0054b6786620ccc5b2c92f13912d8e2c38b5290e324fc168887100152d862158ad508962d625afc56309ed2d762ec88989447244c42e403f807e04aa2cac5950bc920c6021823106660cc45a58a231062048a5adc51d112d24be021892f024e20c4015824496b311ac23b842316af03143b64b55939224e40054b2984620cb417b8b2896a70f3c2884acf817e2b3a5a8c58309a2144236cc6170b9e1b625a7c48109120f9a5a6c55b09ed2d2e1188a9b13912d262eb872c968f14742658897139216e2526ca4d0eb5234e46984b6968b058c0b3818300f6072a5a1c61710012d0626785b889f30f042b284f8878712141e14b3f8bea2bec23e83e690cf0bcc433486f90de0c0259ec5db05e616e259dc4850782109a36cc6d91075282e31186f9093d25be505896e9673086c1a78332966f14e44dd4b358582295a599c1b30ffa0e7a598c6d107a92cbe25c8451093d1ebe3d78300965b0af41ce43c3819e0f0c21448a994fa22a2595cac90ee12ca628e8b28805b10840168422939b1084211884b13992ca62658a7d112e27aa0e6c1cd06012c9e2078730964b1db4243878496470d5c1cf4b2185e60cc240fc493103d))) (q (q (ReplayFast.packedGroup 6 0x22e435e86bf0d821b1435787eb0f2e19b4384833d110a25d43008603150e023c29384910972067c0e987a8833f189431384750db900062fd83990002067c3b885d5137a1e8c2af8af4833f00042ea85fb0732067c4de847d14f617ca0cfc0350ee6031c000819f0bf60e643c081f90f3e1ddc0fd834f10a62e143b641fb88120bcc3f385d5068a14d430d8b3e811f02a4047810a806b067c00080c70bf60e640d9840906be1ddc1ae80350f020f6410981fb0ef2172417188bf0d7a1b1435787eb0e721c2419e8603025a123435d84b914f611ac40a841d10ed07ee2ea82ed137a0c4c3d1841f099900d61af87770002178406385fb073207ec3bc81ff0ee2082c01a876d164a1f3c2d889bc806b0b8c2e4835d036622fc35e86c10d8a1ed435787eb0da21c2443f8af70676180453a80d903aa0a642938aaf00061f6c3c6851b133200d41ee41ff86be1ddc1ae83ef03fd0f662f0876d164a0f621f7c6c3079b1a4c3af419f818e1dfc1e6877906ae067a1ecc0d1088d0f36063877f0bf600042f083990baa06cc24989bd08d62c94259870d0d8e263406381b3092612cc3868677069e0d743bb82f3068e04b40ab80af0ee6124c063835f13f61dda1b0c81f119612244fe435f85d61fa20fdc2ed0fd1049e42d8126835f1ed45b3419f949e25920c4c0af0d45049e3f3805585f6002a00bc2c103f21a62000c0010eee0d743c285bd018e07ec0c4842b03fe1af43f5860111fa1b0436886bf0f7e1ed4362888b1246148c1f784510c421b74364857f024e25442c88b4d0b1e1914366819f007619241e681af07b2005c02a418980021ddc1ae81890f090d2622480ff08d107fe45c80c683f700043bb835d018e27e43bf40fb81a21f3c4d389b281470bb43e740018f0a031c00081fb0ee6028c3bc86851171028e0638785014600041a4877103fe1db42a28105054a2b3c07d88b900161afc1e287bf161a23c21a4c785000206220ffc785000216820fdc1ff0145000618b80a30f0a031c1a783570ef20bcc2a2842b15aa06cc2a9877303f61db40008771054a29145678b3a800306cc1af83610dfa0d243ad888b124629642d283ef08da1984546863711ce0004392434983661b1c31e8a570222043c15f83488dfb0d7c1b08039007625a431885a50eb61a845248a328b4b222c491855988da03aa2a9c2130e962d522a2c0a3079e2b4c3d7454192aa1dfa0d7c5a10f0903ae2ac85450dc5028e3c280c70f0206cc051877706ba23042d080eb0ee60e543bc887309222942075c35d036616f416d839f0f3e283452889f30d7a07f42a9854101521bf2051c7850f02031c2fd839901d61de41ab85a5035e16843b9876d01a2028a2d2c78501d61de41ab8813018d03ae06381b30f0a1e042de85a50b421db44618773108e0e7c52886bf09221efc5188ab114ee03ac445481396861dfa2d2c2f3018e06cc3c08785020a0e641a785a5115a1dcc40984090ee207ec3b682a5148a017c2428acf01f6059c0b4800b026e072c03f820d154907ee53f81fb091a035c224849b07a122b61798b5504221d2e06983108b4b0d3c06387850f0204143bf844d150616943b6877310261dc41e1ca45054a121402f83c3115906be1ab86851646261c1ce81af0a8e1d2c15e888b03fa07d452e875a90e70b8c1ab85bd141a0e7c2a98ae4908f211c0fc88730eb60ae451586c7132d2916179892912d724d41f3496783f22912456c00b017e2aca409c35f06c2211c0fc875b14561b1c35083a51466259a2d2c2f3069e29ac3c18517097a0f2c4098771108e1d3c3dc88ad0b4907ee05781fb11d51a164b5868489ff130c27f48c385e6230a4b5c1a5015e25aa342c2dd06ae16f435e86bf0d5e1fac3cb87bf067a23f43e2888b108a05e422d80a90d091e7e1ae879f11711f0e0d280af0f850d2605483489457211c15f875b0c5a1a8451943f3881a0fca392c6dd14561c94313803b0152238a5c8c2c514291d2e2a3851b11161d2c4374853834a02bc429839e8e731fac3da85c90e7221fa4fcc0e113f12d0e2498a50948b15545224b3980520f1c1fa828a947702ec5c449b58baa26124c0c02f001522b62fe84fe91071e7c3c4403f819200fa342c3ef1369126e1188334886f1e943bb40bd9042218c05e8b3881f703ec21b432182de2604172c5a3063905d63f587b502f205d4441831c824f126c0bd831d0642168c172860112a215dc3424025915a0094093485797221daa056c51d10ad006e056801a905f06d441745298a7e14a248ec5cf1685006e1de801a906311b451d412787c6049a2e5c51d106114a62e585288cf7147448e43f7838a19ea014c3f70051215e265885696030b8418149c581fa01ba0d4c1a90749251e4e2831c914b14744a343958ee20e545804189858222940c44b278a5a135a342c6c90d0a08924ccc577144a1b2406e868513320c720cfc19f164d21b636386a1073a0e7c16282bd10d9266619082e50449259e0cf8998906707541124817902e17741f341fb9066042a00dc04f03f600e400d8966972f007c1224b9593ae1e4a5aac6df16a92886230814a85470a8c5104b7f808a04aa24ec3e50bba1272546c2b915192c9e0d7864a92fb1ed43f58af712fa1802572c6bd0f6a1abc4ce887e8ddf14ec2c943958ee20e543b640c7873217ec06344898dde) (ReplayFast.packedGroup 6 0x83c24441618ef20b742e183e7090a017c0b0807100d6192c2c48623168e1e0452688c684b7170c513853d098e096c33c874e82c301bc0e58161115e053c050833485731f141cd86330f3a11cc236858e84af0e1c17983c3125201ac21c849b0b11087616e85c3073e1af435f86af0f2e1efc19d833d0f8a1ea442285e503a61494045845501621a0201ac017006a06962e780db95c62cfa01ac777002e00d43bf80db0ee603840d987850e960d6c0d2876d015e1e943ce86c10eaa0e942388a35162a28720d2c34f06a21de42ed86110f0a005c15289d7159e002c02e820d15020694106805d078a2a5c33d803112c6090c1ba4207869e0d443bc88e9126e2e0a01ac7850eee005c06d8773006a06963c0839703660b6c28d886f147e07f40fa82bd058a087446a874a806b1ddc01a876d015e1f0c3d2879d0d820ae201ac777002e083c1038409073204140d285b5006a13cc54b85650e5627ac23f838f094227641c98612806b06cc00b820f040e144c28e878304ae00d452b425783660b6c1628a5b043a19140fd80b111c508761628a290e8e123455d8758834b081c204872d0b72133c2658acf07a2069427c83e708fe0d22103c5ad0bb2175c2b2889909ed069639685b909ca2a9c47840db8f0a1ddc10580db08ee0694551853909721c343638a57131a0adc1a8877911d2081c5c140db84162aac3b640c786a223b43e0898c806b1b0c3498256802f087401a80c70efe1db40d2877106be1dcc05782c1166a1a6400b86370d821b0c36281f10f0219b43498709021604443c5878d01b61e8429f8598818f00d43b681a50ee2087420480c70b9e2cd436086c30d8a19b4349870905ca1dcc05780170f022d1c08583d111a50e8e46884b685cb173c204877105d616e43af87810426133c172439b908a0c4e3e387c485cb2e0c18842578c9e0e8a10ec2e5006a17ec3b887770eda095c3b980af166a1b043368ae10d8a1c2436181a509721e34237821c84af2cd436186930d8219b416081a50eee095c3bf8ae1073602943bc82ed0626084c2d14257966a1b0c34985a30b9e10242158b350d8a1c24360866d0d8606943bb85fb020a12e43c6846b08de087405288f107820f144d985b90e5a132c33083e6843b12dc16081110216260c2f9803901b2127c1ac86fb0df2189c364821d04ae15e432845a38ebe1e02228c2db0cd510761fc856e85731d5415c42e5806a031a15fc79d0d8222ea063c7710eda1e142a78771034a0b0456e83a480970e7c35e86bf0f6a1efc17285e4806b012c3b882bf083a1e042a5835f0ee610743c081f9006a031c3bc40358e1609441608034883b121c2e785e102a22cd43628709083a1de42d1853f0aa206cc25b84b908a211ee31586f708f5168e1af8773166a1b0c34986bf0f2e06cc1608487020a168c226861a8b331dfc1e7803b15a616644e3857d0f05186e31987a9014a07bc32e886514f613cc289859c8b4710245a387830a32167220ec5cf05e60e24157897112d50afe02587710f0a0d7c15f877281d71b742e08a40818f03ac3d4404b80961dc43bb841d0ee603ac27480c70f0113a60fc87a6818f05442f08b250b9e17ec27487af1106036406e81f1018e0b040d9842b14362ccc31b8451141513a61a783510ef217dc53d893505f21cac56789e2883b06cc0a885e1164a1ddc2e780d10bee14e459a82c10d7e1b0c34686930eea1de430d839b0efe2b5421389db0ebe144c3c08a9714f613a44d9899a857f06cc59a854f05821afc3ff88a10c6e1e5c239846d0b4616fc36e8303015207fa15cca5714121d1a075c79d0d822cd203bc5c31625012e0d987710eee1e14025877305b603ac15f82b914b601dc18e839f01ba1afc3cb87b681d706cc52b86bf0f2e1efc3d387a514b207c40fb80a90c4e1e6c52085c101d61e8423987fe80ef0d6c1ac82bf0e8e1f1c3db404b8366041420e877906a20b8c0d9839f0d7a1ed42e186af0676094c12a82590d7e1efc361854f058217ac239846d132a0c7436e880501b2189c01d804b00ed107606881510732176c17680a30f26084c20e813b10221e041a78b450aaa0e7c2358a188fcf15543edc1f914211ede3d381f10f6d1f561028ace8f6f1e9c0fb8a2e8f5f1edc3c4479f83f22a2a291c5230f491dd617680a303de1e4c13c813b10451d2e3db839e8e8b07f4533472583be016c037438f894a298219ac22d071e0cd237ec805043a1e820ebc1d703a21372366c16700f6058a351c2a507ce205c490800a8d0b010410680308b2316441cf466187a20d22324c2db05ba1dd21a4c40f09420d221aec5c306b9191601d803903f518861c4832c817b02f43b644b38e0612ca2b0c84b0ac221622f9c4b7007617ca30dc77906a21dda2f9c745093d0ab629982ad0b11120625084808aa7170c2a945a5869a026c43345a185e6126a2c8c87d0d7d163e3aa8a1c8aa71d442f3454587ce0fa4402452381c21f5226fc5650ee1122654587808423084446c44478a5614cc145441f88c6202a20ecb950ed90fbe24f84b687b326a426f42e985d20954442436184160c4a113c22703d90d7616e89ed0f890d5e0fb830883ff241c31341fb86360c74110821f11a9067e3e1876c818f03843bf408f81c2124c1b0403594ae206c13c4001818e00d43b980010ef20d5c2e482dd0366)) (q (ReplayFast.packedGroup 6 0x13443c1447989961e0a238c4fb0a3d0f4627d83d0860b02c4182445585460ec416a83768847173c1bf86170c2507462e481d088230dcc58f415594de236c2498475096e27dc0ce8a2502aa166a1f7c20f16bd0fb6102883e82372dcc08d8834878704fc57c439f876e0ec41698376873b11dc3a888ec872b0dcc58843938812112c211438f85ba0cfa1c3c5c108da178a1bac5c9100d066606e819902150d860d38a4a81a7034c18a435d876e0ec41be891486a703bc17b8b6b14450d2619e87d30bc90ce64b883c5063b226c1f342f1818a05a2176c5e70ab217920c4c1a703110b9617782030f9d0b860548b0085bf10440788444857311dc48542a3876e0ebc0e28376852b172419e8885025e04c4444427f9512249a13ec9270ec21efc475427191921eec50841d182f60064442833d0c02149c0e9808b000502260bd801906ce21fc57b88850c0202240e888fa8353289c2388b17100a28740d441dd83ba2d4a135c55704f60fb4270425d900217e42d785d30ba2096e38783e684af21bc2cf85a70e3108762db840111f20cc2103c3670e7107b62e489a283d3170c388410f807606c408741d9815e2b820e5c27103d905e61b5833d02f2180a0e4c57509fd066e238839d073e066c50e41b385ba1f320d2c377123d067e135834482f70da419d829b0c010586350874082b30f841f2856c82ab17fc3028295140905361148b8c828b008c15140fb8aaa228a066c22f16c5029e2138b4916ba16e2051c1830201014e0bd86e4809316d417b8897001501062ae890c804b16c430a401785ee24e200ac7bf11d9003e00b8105002a014c2f085cf004a1dcc020800f014a02bc59285f715fa113432e400f802a014c00b802500821dfc3b9810500921ddc00780a312da1de2051c3890145003e00b801500a600943b980410efe01243bb81b30bc209d4082834f01461de416e835306aa029c2358b250c661f1447182c50d3e192c31c87090c8e05643c6800e814f1dcc16e877f00921ddc0d98105014e11342db802d1391029e3b988b70cd5028e2e782f30cea24a41a387a301362c3c2d08afd0b122232024c1b30a4501063b985cf0bc20e6408284090146010405380a5015e1db459289d5084e26142fb802915fa0f1c0b4838f0091029e3b980a300821de4053896c8183083c26640a78ee6028c0d9877300821de4053835506a617ec215877305ba06cc3e288e30d3e1c2425c846f0be5029e1aa83530856173c2f085fb164a17dc57e844f0c661f14162869f0c621c2437f83ee808310242e782f3071219d43858b3d068e24a449b87a3136a2c3c26b8afd04fe09f411885a116ee05144e2850500820922051c4090bc204143bb80a30ef20d4445c86c10da2029c05280af164a0302053c35112d9028e3bb80a30eda067c0578777081206cc082834f06b20d6c053848308fa1e8c2f781e904ca1d0c1a180ff083e2bb2053c7770856173c2fd85f715fa113c3d2869f0f661c242f981108147173c4ea84810d45009600a80530b9e178400b8399020a1e541058777040e00940528b0506c216d416c85b713660bc400680a3131a1af436087b50da2029c46580c10efd029e3bc898d0d8a1c2435e86af0f6a0e6408281510392029c0d985cf08d611f43d185ef029a1484066825106760ce42e6812f06361e3441786fc819b14dc14486090c161614168806f12220c72060c5cf130a17dc213878115fa0ee41a483c90a360f52051c76d164a03ec06681810093072c03582d11255009600b80530f2a1ddc2e7820b040e06cc1cf86bd0d7e1b0436287b50d5e19cc3368709004a1de417188cb0efe2b5405e80490b9a265418d80a301820c52051c77f0bf6028c096811106720a642f940498b9e0cf419d812d04a2028c57e85f7051e11ac02481588183034c06089b3001616e457e84d516e1028e25086ba804b1e543bb820b0b9e09d40828b0501460e5417680d301820094570800b0f461dfc37982610cc20522029c01507321872007c00f00a503ee10580fa802b005c0d28014806b0f1c44d40158366005c01a81610f0a0d7c3b98275020a08741cf87790d7e1b042ed83890ce61e5c3df866d0c22184c51381d906ba0ae43b680af10a611c4181859105be0b8423c825d0f4214cc00a834d025a05520ecc3890bb6095c3b680af08ee16420b0c1b30f0a0d7c3b9827502c21dfc12d85af0b76176c2ec85d70ef20f9c16e835306aa076405280af016202a43b6848505c9096e1a7878506be1dcc309848d04b61db4057837486bb0bcc12f8aa1066909763b9876d015e18442c489770b41096e1a78613091a18442b981610efe1e141af877304ea0ae43bc85c306a60d540ec80b101521fec239846d04b61ff4504425b8c96201412d862283b30b742e187c5073618cc34b879d058a1abc3aa8067144e17943458a35080611541ae833f03b2097215cc38705e601a449a84a882c31e141af877302c21db405783930bb61de41aa82b887270d3c309848d06eb11dc43e84b282c310243c2835f0ee605842dd85db0bb2175c3bc83e705ba0d4c1aa84850572029405880a905cb109c44c8781072e2e4428d864b170221ba0b0c409069e0d7c3b98399020a184430984a1094e095c3bc85c306a60d5415c80a5016202a40b086b90a6614ac2c2878300de016c168828b03de) (ReplayFast.packedGroup 6 0x2034145403f822e00843be80010f0e00fc17b80ef1446011405d8122822f00843be80010f0e0bd4379814c807f002c021835d10e2086c118835d01ee0f2c54c8513008600fc51d812301ae045c1cf86ce86bb010c10681d100de03cc0648122829b002417a822910e2288a066c23101ee10ac51189130b6a0ccc0668894822f01a40a680ef022e002c02c868507720f52195c0f70856010c06483c5042a0c9c122807d00de288c15386e704660096489802514450c9e1e2821500610c96099812f100903de3bf844b0efe03dc56a88bc81ef1dfc07b88ab07a208c207bc3270efe03dc1928b64864f1dfc07b86610b110b262ed838905e60d141a3841f0231085e3af8827157107461648b8a82330ab408c411d8ac6085a08dc7a903a21f1208cc615120a175c458411380862492042c2dd1059008604286610232021408d80ef01e62454010811d14fa044c005847110bd044e08d80ef023229f43c0877f01e624540f78085041a1dc4238854b1536086c138402180420c9c0e289170236044c1b680ef02321b7c33c402182320084022842e864f0464095802b023603cc48a80ef010a002c42f800b040a11c208dc119106a2dcc08d8123005627244cf832b0f0d046e08c8239008a245c199411982360d743d7811883bb25543c3411b82360774116822914760c9a195c77f12aa0212193cb730d46225409241dd8c9e0914022891703ba217208dc11b122e0e9c022824504520cac51d83f68237046c19380f30c650c9e0ee832e8467117425441dd83ba08cc1228119064a0eb2119c915037a07740798123019227220eec2f705ea010c0054085846216840428245008601144e48232810b16840428045048216341194085883201ac11883270bce22ac1bf808509a607742b9858b0a5614c41f185590a26169c2bc878108ce1e1452a8739118d119e3c287570d26151c2c94415814a0fc63b987790f0a0e5c36d43e38b4610542fb408584620c9c45585e706fe0cc40778419038a01ac2d08981001600ac013808507e2162c1f183fe87e308c429983ff0b660fc4213432785ea0bdc20c81c508ce0c9c5be812288cf10640e285a1075910662d08233122e16dc17b82f50b1226041d6811302361092202c5e30b4e119c29e85910bce0f3c02282b31389087620c822907960872072c40501ca10c23dbc22f048d1ebe1668b728f5b086c18c89f5099515e61188acc82830bec328814100dd0b4e169805905211066118857908ce13fc20c8591155a1034153886914fa2a7a2bfc91712362af2069c7ef10421e4c069800a885f27242bf40df885e10d420180df1449169e29e80ef0b4d1e5603881fa8f0721e43f889568ef71abc14a435586aa27723bac3e107ca15a23a8c7ad0fcd1d2e2e187c88e87170c50a474180fe01ba39cc5c30ef51ca617585b88e3301e4122470b8d961b7237ec2630abe0a22219c3cb0da61b545098433086a00e420284950f6119162f1823111660f3a233c2310b3108ee2e885d3113216b411d8a7909e108ee2e885d3113216b411d8a7909ed08ee27f85d1042a081411d821308ce1e8c37e44678ba21e8c0f785d10ba622642d78427014a23142ea85b10ee61de43b5800b05ba119c04983310eee0c241b386970f6a19140c446fd8ba2174c44c85af084e02ec00544678eda17442e988990b5e1e8c21385ad0faa29ec27b446588ca119c2dc46fb88ce053a2ffc57d0576166a1a4c2130fed03a620480e88643170c1a4417b8b9205ea0bcc5c902f105c60b8832087870f841e142f183820bc2152c1c505490e6e1078608839b0d9c2ff411996e608b408c883481130b742e18845073607343a787b50d5e1fac04446f781de219a379c04514451ae617b8b068abb09942ae828e84070bbc101831083d30b8c0f446a3838a2dfa34cc2f30c411a0628c854f142d19ee23c85b88cf3260421246758266055a339c981121110661188579081a149214ac2e9052910562db841508320db409580450aff245c42e436d8b6e2dcc0e2837b10b90a4e1b6857f05261b82335caf710fe089406c898a8cc30f443fa465186ee0d1a327c3a714e2245206ac02b01a9191e01d83da8c6f1f64394439f8dd61ee44d54267873e0a8c0de82ca844f0be41338226854b0b5448741498012098415281488c6724541d64631881216e2315c6e501ae0fda0d2c6e71232069230dcb73121e0ddc39d44fb815e27a2156c4fb05590336066878283bb07743c14609914a1e0a0a2c4fb0289181627d89628ac315843c14127824e1e0a2ffc97d0f0517e655a87828be713ec59345e794d61e0a2f1cad30f0502b605687828b9b21443c145cb90821e0a2d3c92f0f05168e50187828b4329cc3c145998fc61e0a2c8cb5b0f05163e59487828b1b2d2c3c1458996ea1e0a2c3c6b90f05160e5a887828af32d1c3c145658cf61e0a2accb7b0f0514f62e587828a672d4c3c1452591521e0a291c6f30f05147e4f387828a3b25343c1451190b21e0a287c8490f0508ce11987828a1b25143c1450b91ee1e0a284c8930f0508be1178782845708ac3c145078b0e1e0a282c5830f05134e2698782846308c43c144ff8a3a1e0a272c4fb0f95135e27d8588846b13ec11a44d18a221e0a265c50f0f05131e2858782896714343c1449f8a121e0a24dc4fb0b19122628387828903)))) (q (q (q (ReplayFast.packedGroup 6 0x181405784f3010a1e02041c37d125a1dfc04181dd133e0644211408386fa24b43bf83cb0a321e142a7830d0f0e267c06b839f0e66167203fc059122a01fc11b883680ff0bac55640598efa0054027c00f0ed500c600a876b006200fe007877c806308c400a876b00621dc401f80590ad601fc04188b30812013c3d1856d07ea1c3c040842106620cb42bf843b06fe0dec2c584d109a6002c0158940809f01fc2bc82310ba214b42d187291392013c040802f1211013e3c0877303f2013c36c8786810708c4041852b0a5a14ca041c56b0f4615b41fa808106622a54401408193921b9c0158b9680ff08c448a82cd06fa2ab419985b5032203f429984231291016600a8081106e00c43b8803f0f02152c2bc877904621dac3b981f900b2179c2db89c901061e1403f809f082a109a04fc9410a360ee446b84e1048a1c5c15b87370b39020e3c0877303f201642f385b10bee1e043b981f90af2013c3d180830f0d020600a803f0f0200c43b885790ef208c43b581ef0102274c2f386df0ee616dc17b89c9130200ac213804f0f0e01fc3c287a30107185c2c3407f88d6146c2a586350f51013e3bc8781009e11ac2f0807f164a1a7c0d38952809f17ec3bc87810a36152c3c2804f05861d0a040c1ef002a00fc01887710ed60d7c02cc5790ef20dfc3c3891700e20d3c3c0851b0a961dcc16e804f00fe016434b407f83661dca02cc5c90d5e1fac19d833d02f605e4300860304a209640968573091a116c35d85450ba201462408536809f1e043b9877905ba1e1c3c2805111160fc4260874f016202a435787eb0c4e05ec0bc862c807f08c42c784ff0c8a245c53e8a84806308c4167803f122e179c4e4820d048a0074148803f122e179c4e482cf04620834122801d003e00c446b84ff0b6e013c3ba82870a5e096a027c5e713920b3c118820d048a007c44d8afc807f0b3c118806b127e2724198832d06fe00fc459800b10e20804269893300fe01e42c584d1087a10fc14880810c322bf42f685ef08ca11a201fc579046224fc4e4832d06fe0d3c198806900d600c427f8513059e1dac3bf86950016258404f803f048a013c4488532809f07bc3bc87870b9212ec2d6848104e6013c02887250bee124c3b6846b06c101463c08785072e26fc26e404f87f60f1c1f3889b0ad100fe03582cf048201e401f85330902250a01fc4470b1500c6167823115921634459832d06fe0dec1e784b3099612042c5400f8002003c3c34015802a1dc4010877d00021e1c07b803103de00fc17986f70c4229f410d82310f02152c138403f806207bc00a877100421df416080010f0e03dc18b8779007e0bac17b89c90ee629f400687810a96013c0668ab9010a1c4c38e86eb0d1e09e4129825504e20f2c5c78222809f0bdc53e8781139200ac00682f5130200843be81ef00e2013c1a78050809f00843be82eb0ee6013c10b8588809f00843be82eb0ee6152c16080010f0e03dc21583290dce0f3c23582170a36160c46687a30f0900fe00a877100421df43bc803100021e1c07b8a2300d2011401f800901de1ae41978b6904620d3c02787810eda002416080010f0e06b41d086bf0f7e0ae451d8785081a20442e78a2113c1013e00480ef16d21db435c821b010e00143b881ef058213642a58515043202e4091819707421af435f86c50f72076c34687150e12140413d826b0f1615d402787a0807f00843be80150ee21de401881ef0f2629f43b98781007e002c00682170bce0d3c010877d00021e1c511807100a3152c160851b0ebe1cfc39a86c70d1e1c541d0826b04f209ec0d681a304a6014201fc77114fa1e04010877d0ee6085c010877d00021e1c36f81e3045229f407b842b0a6615cc305860d0a0a1dc43c0854b0efa1de4160851b007e2cfc3c2403f8b861652018c0150062272401f86b9001600843be80010f0e2a7434c80f70856288c022824b079e020c02c84708107134c2c181ca80b303dc51180450d3209142d384cf127a0f2c15085d7169214bc10e84f70de20ee433f8ada807f00843be80010f0e2724511804500d21dc41148231001628ec07786f7081a0d4c46c832f1022048c3b68773069e052c23081970106286c2ec8217049e11dc3c08785014e138c2fb4031802a00843be80010f0e001c02180311446244c0668a3b007e08b419482d700de048c1278181072218740c384710d7629ec563403f8086092c199847101e60caa018c0f7085600541e780430ee200fc11885e30a1e09143c0851300fa152c021800700421df451d821100621dcc1dc81f910521d7a02bc5730b2900fe00a877100421df428c80f7079601a40388043000e0b040008787147608443b982170f020cac193821b00f6015c091876d01ae06b41cf86bd0e021ccc1d084b70f1a1e2c2ce85ff02fa009629f8804802b045c00a800b004a1e0402180210efa08340e8803f022e00043c38a3b078a0c9c02c8a2300de16d41c883ef0c39009626c8043041a074401f80210efa00043c380f702260adc44e82d1004a033428a8573079612f438f411380860834122811308e208c200ac03f022e00843be80010f0e03dc00282f701de1bdc35c8335144621343bc821b04622c8402282d100f61db451d840d1022052c1f083e50bb209cc0a68781078e232444d8721002a1e120a6c20f049e) (ReplayFast.packedGroup 6 0x3fc226844907a21432015c48704b9008e05f80cf00161df448e87710056008c24387810ef208ec1578971099e0be41f3840b0e6224d40c986310959008e06780c505fe24743c0878701e608ec26787df0a72008c3bb83670f0608ac2e484ff0b3207342b987330b2503ce28987810a3208ac10289ea8057073c062891d00561de428d81b30d3a1eac34b87eb0d5e1ed40fc854b01e628441de82dd05fe1e1c3b5817b004619ac3bb402b83f2073c06280a50baa1f7c17c85390a3603e434b869f0d3a1bac3d987ab0d2603cc508859d0b260eec1de84d30c620b0c15d87870ed600ac3bf40f983f220f407bc0150eed03ce0fc84e081df17240e640d181a2109c373840d0f261f3a06fc5dd05f2067a053c7af08a9020e0d0836f0105028e17183670b920cf44b98374813f11dc421409b8356067416340918f721ed43c7822106b21e42041c0dd02ea125c0bf40818d421b1c4368a6d165a0d6c4e1407f81a20b9418a8863130101ee01d88d480eb1a1c3164067899e0be42dc40598b7e170436e405785ce0c7a024c23b0be900ce11d867a805f0bd45a0402b8aee126406f83d3138e043200dc47d0ba6102c4e6401781220384203401586be006c116805900ae00c400a802306fe005c015802f023216943bc84230f0a0dfc1d6819714ca0e743b6402f80d208cc254802f12be113440e402f8816267c4e4844d005900ae00a803100ae016400d8023002e0dfc114822d00de03e4005802b091a061c0c883b5133e219c22686170b6e1de43c2802d08d61fe4422402b8062005402b80590036008c00b8229045a03e4005806f02d60dfc0178215078a00ac4cf85b50b6213dc302861480570dfc015402f802a00c402b80590036008c3c085150ee612f400b877f06fe086c1cc842302321e141cb802f01ae026c2b8834d0ef20b742e1879915161d3c3ab875903f21ee438886930e121404216859d0afa01d4163402f86fe267c43385b10ef218543cc85730fca1d3a00bc37f002e08b436c83ad0f0a065c532876d059211dc2a9877880471e1c00a803100ae016400d822d04361dac01787850066008c47a83ad0092019c5aa854080cf1dcc00a876b003608b402c8a650eda02bc01880570452086c033877f00f616d416c807f023a1e0203fc637110d01ee106857f00f60b4c56885ed0be616e2033c955006101262db840d0812028c1974033843608b4017878509361e1c3b5802315221dc43b982290ed61db405780490ef200cc04285b3081a102c3c0800b14fa29ec3f640498eda069c17985d5068e0eb4208812d0302079424e891f000a17dc5aa846b0efe055c5c387e080671dc43b9876d0ed602bc2bd8229045a1de413685c9010a1e0411d83ad075e012429c85ef0066144c27684e307a210842dc844d15822b0a024c23b0bee2c243d14033847601242dc832f09d6060c3a0824e805f178401783730c320eba017c7730ed61de4017876d015e0c4c4758786805f1e1c47987810b7a2994017874f0bca01dc29c8771041e194a017c5e10fd6027c30c83b4803f083c38c8ad080370d7c02c8057006200543b5801f0f0a008c199801b065a0bdc17a89c9005e03f43398081075a121c0e3402f85ee0ccc015c0a30759006e3b580230ee61e14034807106661dac0198781097a145c566832d0ef20b642db82f71392040449f8941005600bc3b881ef070a020421c846b075a1e8c5928423032e14840578787060e20e400d869f07760da41b586390cea2012019c32d05ee272453e8940803702bc16e84bd03f2145c183801b0ef61a5a011c77306e61de41bf87870b92245c1a78785013e1da43b086a10d6e1c54011877105ba0cf4096803311ba1db2019c48703862692011c3730ef20b741bf87870b92245c038834f15720cf43c0812d00461db459281c302ca1b3403c83ed159d008e16e80af06ae0a5200fc35f0ee6016402b8031002a020c00f834f122e0dfc1b987710bc2008c23b80a680471dc449f80710ef20b743c385bd108a1d3c35787eb02f20cec4ac817b0c02149c3bf806711661a2c5ac800a803f020c3b887730ed60ccc06b8acd0ef2170c19685b10b6e0bdc4e48ac9041a144c1228033003e008c00e8425089a10e403f87870c2a15cc1568b37051501fe2f085fb00fe029e3b6861912dd01fe057807e81072b343bc8083069e0dfc3c38ab700ed020e0418781014e0ccc19685b50b620bdc4e48a7d02020f14036819109ee1a0430280cd8c2a1e1a053c2750bc222cc2048acd14fa1de4122854f0f321d3c3f5809f06662d5419680fd003e0f144a085b500de13dc213841d0a5e14ac15a409f869e0dfc4ab878681071dcc3b584bd0aaa020c566877905ba170c04f87130e3a1c5c35787110d421d5455485e9015e02c4054845314d2195c3378b1b04aa05da04fc7db0ee5020e3b981f901060ccc06b809f0f0e1a643f98778813f155425e849312ce222c3a786eb0fd610d427e864c81070d3c1bf827f0f0d01fe0d3810880af0adc018801500b20b3c48a877106fa01fc3b98083066603f40c88aad0efe146402b842303b9015e17987790b621e142a785c3061a1e1c02b861481070b3c3b882cd122a0adc10d8237047e020c2da85b105e627243bc809f0f0a029c2e1879e813f1dac04f87871202029e44b8780813f185c415883b0eda)) (q (ReplayFast.packedGroup 6 0x24ea13bc7a501ed04ce18f831d00dd01fe1c9877e806f0d9c2e486970d3e1a7435787ab02020cf417482cb04a604c40978133155e13842ab827707b201fc01b875286db07041db407f8c96201403f89ac86d7016c0b2436996ae0e4a1b0c5390a9e044c279435f85a62072107c20f029204fc1a5435d8fd61bac070849306ba10c42b989b086bb1bac3da80e10926023c3d688e086b7197419c4359957200744f7435792f6198a199c44503220ce20e6c05f0399068e19981a30661067e0ae819e82a30544245406582a20192030c15100c1051e0a8814682bf057c3b6416582ca1db20b3c1670ed9058e0b1876c837306e43b641bb83761db202dc05b0ed9017602e876c8187030c3b640cf819e1db20e1c1c30ed906fe0df876c838307043b64355890e1db205bc0b70ed902fe05f876c80bf017c3b64353890a1db209fc13f0ed904e609c876c826f04dc3b6415b82b61db209ec13d0ed904ee09d876c869b17ec30c43398bf612aa19ac5fb0b150cce30787868663184c3c3432f8c221e1a196c5050f0d0cae2528786865316143c3432787161e1a192c38d0f0d0c7e1c18786863b0e043c3431b89421e1a18ac4a70f0d0c4e2838786861b0de43c3430b86fe1e1a17bc6070f0d0bd630b878685e717643c342f18bae1e1a177c5db0f0d05f60fc817c84ff083413f401f841a007a16bc2e305ad0bae28d8a2c8537177c3de40518bba01420a4c2f902910a6614c88328207040c4e5895a82ff0a6c47d40b585ba003c36386a102fe0c0c180865b0d06006405a42a9965a0aa2143c483050d01ee228807b11c50b9e05980ab0f410b965b9844b14762db208dc7eb0d5e0b7408d40d583c228ec06a42d786a20c6a0d5c0750449066e3ce819a80a3088c028401d815e00743b64179886e1dca05cc1ab02f202e418a416982d21db2134c269028103560f08acf012e0c2c06a42d388fe1db2168c4c50a050b3e05881fe859b07e43a887a684b3095412c87a0859712fc2a184dc85930cec19e825306490ad616683ac85670a040e38186855f071c13142ad80021df20b8c05302e212da049c04501262b5a0d4c74d06960d0c0c789ca83371b043aa8b2d162e06a41ad819a82df05bc3724177847605da154c9df0c59093604f824d0e050a8e16e85c3029506de50784b902e606da150c2b104890a4e14982c70b390a5e1778b40828b001c0a2429585b61a42148c66702210a3e395834680b32ac45658058849b02bc5c9410d821a093210ec4d5043a14da146c989075d0a2e0d387e113822b82132c5d104c909d61fa83f9084103ce13a80f2803f007c3b8401d84ea0072144cad10ee10a1e4e78770850b1bf43b842838aba1dc2133c2670ee105260a48770850321a43b8427f8c361dc2138c39b0ee109be2b2877084db172c3b8426b8a461dc2132cae30ee1036e06d877084c72a043b8426195fa1dc2060c0c10ee10106020877084bf2ce43b8425d936a1dc2056c0ad0ee1096e5008770849713e43b8420984121dc2120c9370ee108fe39d8770846f0b2c3b8423592061dc2119c8810ee108c613a882480b7016c3b8422d85021dc2114c2830ee1019613a8064844709943b8421d84c61dc210cc2750add085e1428770842b157c3b8421184ea15b202ec05d0ee1083e1308770841b0b3c3b8406384ea018a105c27504dd077e0ef877084030a3c3b841e5851a1dc202fc05f0ee1078e2b3877083bb09d410c41d185121dc20e6c2910ee1072e2b18770838f08343b841b584021dc20d9c2d10ee106ae1058770834b0d3c3ca837683470acc26b4117822e1dc20d0c06d037a2db20cfc5930d922014397807314261602016c44b0059063612f8770805b10243e8802d0015029e05382a282fb07d40fe800280a705f40294187850e1dc20c1c5c51341024e09480930255060659784b682ff28241aa8ae7057a18b20bcc8550ee105de4c2877082eb151c52f415d8b3a0a5c2c9415987b6298c1ea414f869e0eba0a6c79d0eaa1a5c35787b505b616f41b388450f3221fc239899c8297153c4dc411d8a9e2b643d3411983b202bc579411784762062089c20f0ee1043642f82348213130c294410185c60d9c44240fd87961b4c32385a901c2087c110843281232cb404886bc81e7057413682a9098d034638583be818b1bac201871108b22c6203fc5430aae1b2203ec45708a612ba034c49113fd00ae0d181b50c95008e161859c803b0074243877300fe034200ec77d123a121c17f8023005600743ef85af0baa08ec2e98749084e00a40b4816705e206ec53281c307560634457844d0df61124002800907a2011c10c802f845e091200ec02b090e17b4034801d12e20ce457c80c51132102c09e800b00fa2dbc1788063005e1d341fb407d890e00ac034801d06722be44b880c5113204f400583c3081613bc27685ed01e605a4031807d00f200bc29c891d049208ac28c87790f0e1ddc07cc3670f0503ce243802b00d2031419c84ef09da070c1d58047049d03162438971063901a624383f507fa1c3c21482f111dd00760ac84870ada031421384290812103422682f10382058c00e806300d201f403c814f072a1ba200ec1c102c605640d2801d115e048a062c52b0a5e00ac2f6891d090e00a41e3816902ce0bc400281bb14ca0ea41d5818d029e09a420885b713ca) (ReplayFast.packedGroup 6 0xa543b940bd85620cd205bc2590201024e1db83af03860dda03ac93101b208940878074810b0bcc1c8402b85e60c6c198400581a61dcc049808500561e0400280af034e11dc2a385eb0eb61a8433b8157025a1d2c181877905b20bbc18683468153235405b409b819e002a002c0050056024c042878101361de4053c30d06f608fc0dd81c300de0a840c682fb06860acc005409b8a8e170c16e87990e9e1d6c3ab87590f6a1abc35086930e12029c11f81970376070c11b806f002a03dc16e8179132a02a4058830103de07d404d85130a2a1eda053c34f061604cc190805b038604b40af80a502f1026e2c9817f067d024e053802b000a021423b87810a8e17ac3ac87090eae1a4c2f0839906f2024c0ae809b0971029e002802b0ed6023610681c116ae0eb41c183ff0266016c487408b81ae041c1d140858f0a0014015807185ea23144f8828705ea0992035c45d03450136106836c805f0bd43c2402188960e145bc81a1025624540178b72800b034c002401b83760dfa002c0050f021dcc0fc8785010a1a743ce87ab0eaa146c07d4005803600ac46282f5000a1de418682f1042100163b980f705b600843c081f9000a1dac05783070d3a1eac34f870902321dfc0d3801b0056152c46282f5009a0bc4198848d06360f9c1f4818908a20de401c80d909ba12c423789a8809b1e042a5801b00560d3c099807106f2036a010c02b00130bd405e82d5122a04cc0dd808a800b00ac17a8005014e1de2002c02b011a00843bb83170ee60b743c0854b003600ac46282f503f20de4035844b0efe00141cb889f06620cbc5b9806f091a15cc1da816b056e165c399873f0dd61a8434780e5060e09e413d80b304aa094c02687b0800b112c00d802b063e04cc48a81c5008a00141188009048a08ac2448a3b02060fda004c0050036077400481e10dd2105c2854005800a032437440db85ba07e4180859f05961a5c35987b5025e1b82035c02b118a0bd40358081079e04cc1cb82f106622dcc03787a3076a06444e681290b6608f412184b280d7231401582f508562b5402b89cd0f460bc4035813281ab042439181c8818b0d8c40240c385c626bc0fd40bd875e0edc0e181328037034c00d40b786e2251c325401b8f02006c3b980f7059a1e12042c7730f4e03da00dc01b00560e643c0877303f20d643b5401b861e1dcc3c08ab90e2e1d5405b82b90f0a00ac17a8773016e1e0455c87170e6e1c6c36987130042029c3bc8649010a042405280ab01ee1e0428a854b0d3611c43c08515097a006c225877f07962b7c06281f3155d006e01588c505ea006c3518133076a06f405c8409071102e65bc8385049d02de3c08ab90e2e1cdc3aa854b00560704046878505d61e6415b8779061a0eb2049c2eb0f09023602c802a80d701140358ad50efe0b9422581e709aa1a8c12280d50b71022e17a83b0810300840e2809280af231417a82d5122a04cc02b405983820bd41d8837d06d900ae3be80d30055015e18a8330809f063c0c28122806b21ec086402b806a00ac3c0877303f206b407b82bf0f4d012e177813b0b720d1c1a583270a6a082a01ac0bd00561dcc07b87810efa13a41e6869c805703dc3be804f0efa015c0d6802b118a1e0405c8773006a036c04086d70e1a1c7439f88090f02145425e81ad0a7209842f784db081601641dc889b08420484238869b10bd00d605c87730efa015c0d683170056231414380db006a17dc3d18481065a012c10e877914760d4431f821b0a66112c318831d05f900d605c87730f02020439f871d0e1a1b5c16d81ad0a7209842f78059000e09ac3bc8b030d7e1e5c18180a5006901662278781147600b444d877f07721e341bc89ad096e12540cf40578efa003c02b876b00560c5c4628355050e17dc5ab826111360f1c23881c70289015e01588c506aa17dc10a828704c21dac205805716ae109c02c828100520f1c02181c7005e09ca02cc1b90272058a02bc37b00962d3c02c805704c22c3a02cc0c3016e002a02bc13f011a059c02e872a80a311344e8404b842a0142015c77d001e1e143c0851b0f021df40ba876b0efa1e0419287730a8e095c0fa81fd0056022c3bc402b86f603dc3c0854704ae07d40f78a3f056e0af4162802b0e9e1d6c3da86c70d420aa43d286870e8a015c043821b044a002c2388043049100ae16282bd0a8e0e1c521805914ee1d1c3648a1d0e8a00ac071804a80a30cb4028408d837e0daa045c2dd0b861e643a7875b0d5e1b1c350816d14120c0c32c808d01161a220dfc1bf05410e5e189832e842326dc57d821084cb09941f3427584ea274214cc22b170504be19d833d04a60a640978074872b101c4d742f185e20cb4197439185e20f9a192c0b90ed50a86192834500dd058637a81610dd903361778327019a0a9c150438d865a14da1bdc2ef041d0dae192834506f605a2159c15b05650cfe19f84b50c49083e17c820e839b078c0e64165827e0dac0b28377071708b41a14273800e09cc159438989520cc21c1c35300be05a21c0c651026e01ba1bfc1c300dd0df616a8132864b0bbc192837c868b0bbc193834486fb04dc1a3437b80b601ba013c1e503a2009c03043798a361e021b9c31b08990dbe02e80c302d10d160c6834483bf17dc2e881de863b00141f942e986ce0b22165c79d0e2e))) (q (q (ReplayFast.packedGroup 6 0x1014001416b800a18ba0b4c2970005030606080028227044c00141678396000a056c0ad0005045e08b800282cb137c0014159800a05620b0c2710005055e125800282ab0974001415382ee000a0a6c26f000501260248002803f007c001414994fa000a033c067000505161448002806700cc00140d1800a034209dcac5000504e611d80028263001430f412f8506000a096c4ff000504ae3048002825311e400141258a22000a090c5090005047e2b080028237147c00141198b9a000a020c0410005045626680028223223c001410d9132000a085c209000504265638002820729ec00140ff92e2000a07cc005099103c6396800281d3225c00140e38ab6000a065c4f5000502e62768002816f081400140938782000a041c3c5000501ee278800280e7139c001406d899e000a028c213000500de3b98021804200a600180cb08f213fc44b83490406002a010c00308f20082013c00308962d5c0e081a1024a2db448a80f1045e1492010c4ff112e084c4d98311053227aa002c4d9000700543bb8021000a0ab401b820d004e000c3b5847112aa2b543bf844b017228ec05d81b516560a1427287a30219000e3c08021000a009c28a857b01a61dcc00181a7015e00a402887790106198c34b87010e6613ec543883d14ea1e3450f80d903ea14ec3d0405180061dcc057800503da1d740bc4029800a000c24981d901c20d5a013c0d30ee6000c3c2800511d61d6c3508b1d0ed61d3c3f585bd004201b43bc836712a100863bb800501a61dcc00180270ef20d9c2e4807305b61e14014876b00421dfc2498a930ed21d9c35b8709067a03ec0a984b6804300dc00282ad041a10242258021147602dc0da8285023e04543d1823f088603a40c983e1067100a600280d30ee6000c013877905b6069c05787a50d2e1a7c3da86af0fd61ecc57b817b02022a1c0ea807a804f0014156803701a61dcc03980030f0a083413585d5050e01443b58a3b02060ffc2158029113609841f3822303520fdc0134029800a0ab401b8029078e0abc13f4051800a00dc069877300e61e142ea8287000604140d380af01261dfc24980e105162574235840100a1024e00180d30ee602bc0d3800500e61e143c0842b06f2020c33186970e021ccc085811103322a1c41e878d14ea036401d81f5144a1bbc3d04083800a0ab401b8003015e069c10680010f6a024c25c82910e1a1c1c01d86a101061a4c41e829303de14e412d87a3161d024e3da8003015e069c00282db0f0211ac23a846f161e14e404986650cd219b43cb86930e0a0c1441e8593096e04842fe80d90dc9024e3da8003015e069c00282db0f02000401b810b0222066454380d9007626a4149873f0d42046c41e407385b61e040028003006e17842de88eb0e9e1d6c3da86af0fd61a8458e876b00da1de41b3817b02022a4c0f68375067a149c56a877f091a04c4084844b088602cc06b817f03aa0c8a036c005055a00dc1a682668007001415680150005017e0d884b880071ddc0498037025e0de402f8539000603e40024003806e024c097800506ce0464069837900be08540f185390ee60b743c085e10732000c34b86cf0e021c4c399830502ba01b43b486ad025501b600285930aee16740ae803712ea171c09482c708f601cc1f583dc800700141b385c9006e1e043da86af0fd6265457b887f12fe0dd42e3818301b212341f386bb025a0d040ea8003012a2abc05880e280bf00140498119006e04bc2e4833706aa04142fb87770b5e174c4c987dd041a017c0e6877f03be07940da806d04a2026c1bc8339084e059c1dc812d01fe0d0422486b307922cc2097c3550ef21dbc2ea8b0f041e098404d8165027e0ea41c5816682572bdc0eb866a812700540494129806e12e40ae859d03620b1a08dc1f50e8a18a432a40938f0a024c3bb405d80ba0e0c16983e681271e042a3803701a61dcc00280930ef20d9c044879908da1d3c0a6811a812700dc1068005069a024a08cc1190ed60d5401b81c116ae05a41b78383132617dc130822d042e08a412f889a82331dac01b8005069a013202ec16902c6017c02e813b027e0f9c08c800a82431e040fa80050e8a1e842a485770b2504662ee8148821b00dc210827500520802084c875026205f204dc0bf0135041e10782350bbe177402f83e681cb117c199844081c700ec0d8811112960f7206fc13f051d036e037818d068502de1158232812b2bdc4bf81aa80eb2bac04a80de806f034c06d80d3000a03dc3c283790f02152c3b981f905b6240403a876b01c600dc3bc85d5016e138426e897907760ef425d84c1020e040c249810908de26a4173816101c90426002878103f2152c46d82cb0e09041e0528a3b060e0be434b869f0d3a18c43f587090d2605543bf40b781ee0b6c00283790e261c7438d87170fd61a843848737060e02940aa8102806f1e04002890101ee0b6c0fc83790b9200dc43a8367014a02cc055810310d603ec3b4846f08ea1adc05b4103800a00043be877f15aa008207dc86b101e236a03ac781000a240416d81f90a960c04165859f0d2e1a7c34e87050e6e1d8c3da87b30f56008c0ae817109c213744c883bd098201d431140e38f0a0d5400280010efa00543b581c106d22d5c0b181690e9a00a41fb8123084e010c2d78af100c5036e07b80050f02) (ReplayFast.packedGroup 6 0x69c4aa8ad5005e000428c857b05b6069c05787a508a2238c34b869f0d3a037401d87eb0e121a4c034878d10f217fc012402f800225543bf8153041a044c23587a30972096c06087010ef2106c103402d8002000c09c85e107321dac3b98777164a1464013802f05b6005c00e8539020621e4399873f0f6a1fac350803306121de40fb872b027e0102001c001000615ec1a687850b7a23ac28c874f00361fac106828c800f112c0168a0700da089c086800700dd000e001834d009a07045ab836d0762245416a804f0316010c0b1815f06a6018a001c773006e00041a6857b0f0a1ddc2de85190006006e2a789ba8007000416d85190b7a15ec001877901120d9c01989bb009611cc3b486ad0d6e267437240038226083400181070766026c1bb805d00b604ba001c1130036000c0ad8262806f1e143b580af006d012e2e38861148d012600083e500d501060d28346807f00540bc403791d61d6c350843680672a3c000402980520122018c135071d00a609d8b4e8043014c1b2816f096d001e2ef840f129e06f407a84a302860652001c1c303760ddc06d40018062008400380010006040c01b8139025204b403c812b024a00cc0a4810d05f60192000c0070006102c019800108fa01ec3958779025201441e78777006e015408d877d04360d440d782d6800f1ddc0038003055a040c017877305b600dc096812b024a0524086804b0a421dfc01f84930ef217241b38a9301f61da43b384750d6e1c244fb82c8800f001c1e783e5055a046c05e8040800f000c1f282ad000e00a203dc0c9016901961968537025204b409080f280b30d541b440518812112c23e831b00a20da43e886bb088603d40a3405580060bd401b8139000204a409680e900b20f3c08f84b300ca127c1ff82b1054a0cb4099806f07ce0cac1984029825a00040148139025218c402582fd016e0152025c0010176112c02540558bf208ac19a82a7048d012e32f81a106b500fe094812d01d204e400081210bee01ec23e841b0016043404082fb04d1001e000844b081204440034037815a000a013c35502a5001e0948126800700c400187850eee00fc3bc80770e9e1ed400388a70ef9001e0948037025a03a400082db000e01040138313016e05245b982e514762c2c1e7811b043608e409180d7013a03b419185b900de0d3c17b889e808304b40008129093e131c2fc83cf045e0b9201fc003000e0bbc094812d01d200fc01380b7161601542dc403f8252127c07485f900960f3a002c09302a1000e3bb8785006e001c0208779007e1df40638129025a000c002875b0f310146205829b029a04440054041825204b4074811304d6010414d800a80970154318403f800204a409680e902260834020824f048e102c1798045045e08ac2dc813300de2dcc00580a1013a0cac0ca4007800205b4003402f82720d542fb4001802a000200bc083019e23c2000c001002e1e14028803f005e0bfc094812d01d201e4019804b02061cac03e82fd045605244f5407d88fa028404b86bb06e62072025c139025a047c08b8129024226dc079804a80f304a409680e908162c2c081812080a3005c3c28773027204a409680e900a204ac08c80e3021a102c2098168809704e40948727071a0f9a023c2fb0095000606980070ed600043bb80ad027204a43b9801d025a011c0f7814906121a5c1ae877f0c6203bc17d8778808f000400e8139025204b408c812b01d20ee4081847d008e1dfc1ae80e1011e1f7433184fb069e037c3bc4047881604a4318872b0ef20d9c2e480ef0a3a1a5c36783c906120f5c00881f10076011c08080a304a61da4356866a808f1acc35886a70ec2265404a40178bc21ddc00b803f807e1daa00bc037002e044c0f782db0252052420682a302961de42dd88de802f00dc16d8007002e00dc094812d01d204ac0658093010a009c10c85f9093e14840058b0b079e021c078842b05f61de415185c300ee07c40fb87550eb205ac3cd85ab0e1201f432b40178ed6011c05287a50d2e1a7c3ce87b50f661c243aa809f148e290c513809b0d920f7c07581cf06f603e43bc81e9132a005c08788e10dca0a7432540478ed604a409680e9041a000c0ab804115460214205807f0b7209b40f5804700f2061a03fcb0b05e60b4c1af800b089a04f418d8468800f0ab40038784804f04b4094812b019614ac0498218800f16f40038129025a000c03f81490176222c3a787590fd61c24013847711b61dfc22583930342197c22e8338804f009c0a78a370efd01fe094812d00060d3409580cb012602fc10c888b07ca14ac3ac85f90e1228ec03f814f825204b401383cf093d02fe096804d041a053c123827d045e08ac172877e80ff11dc0a888db00fd010606580410219001e3c28007006e02fc0f787770b7a0b6c0a540bf806e001c3bb82db0ed616f4094854f0296222c0f881f70e9e1d6c3ac812d02561a8438480cb05c2024c10c852102d61c441ae807d0555001e3c28113006e1ddc3b58007163a1e743aa888b0a720582003c007017d05362ef8066800f001c096820d0082053205fc129025a03a405f800a829b04b42fc826d14a60cd205fc0bf029a04b4020810d041a04a407482d3027a058c0dd81c3008e01bc117824882d305a4005400386c2000a05acaef0005001600280b482db)) (q (ReplayFast.packedGroup 5 0x146400986ab0e7a1a7c01085ff04ee0c0405980ab03e2189c3168023109e263a009c0010a320f2c06a86d30daa284c56f88ff0026034423a878d131e067401e86410c8618ec4d782bb04a615f42ff8221053e1cfa00ac2f50272015c00a83b5065e00ac5b9810306521e8c2f8401582660054352879704ee029422586a2802b000400a8133008a00d41a780f7003e1b8410d8245029201cc04b809880130004003800307a21e14004801700360ae200bc00100121e141e880170ef223b400dc74f0eaa1d5c3ac87b90da21a4c384800108ee041428c84b9095e263c0ce801b0796284c56f848f0392004c068803d0a9a19040ae863a8037123457f877e801300043c2808d0a9e14641cc80f700121de403b85c30e9e1d6400d88cf0dd61c242be85750586000408281b716c211b4239877f100a28e41e580e70869005e1068113061a0bbc11f824116e60d140c682fb03a20d0c00581650086118c06640098002070428c830d05de0ad41d682b7122a0b54466813707020504235816305f22e22003c77300060e643b5800700e2002400e81a7001a1de4000877301ee0b6c3b5803f08a2238c34b80d9007600e43da80c303f6189c18c81f103b5003617a8139136e2afc0248102800f00543c287730ed609343bb87850ee61dac0018025002e00343bc80770f8e001a00bc7850ee61dac3ac869f1486289c01f82e1059e03aa006c00105de0cdc3c2876b0a9e14641cc870901fa2b5403380470016003400b846b023a17ac46684af0972017c0f8874f057605cc3da80a8804b000400183d1022608340128779005a1e142e187730eee0b6c3b586ab0d6a1d6434f89951486289c523803f05c20c043718b1b0ce2074c018402d80021e142e187730eee0b6c3b585190e1203f401686970f3a1ed43578755132a1e645218a27148e14e436481d10df209440c0833b03620312016c0010ee61e143b587770a3203f456a877f0e121ecc2e182db007e0b8418080b1011604c4087821f098a074c47086a50d621efc33e833b148e0e52012c003014d007e1a7862b026500161c98aff084a117400240078002170c3b987770f4e05e417081f703e22c6c0ff86ff05da1d3c3ad87590f6a18f43848995018606c408780e10301000e00a8003004a1dcc000857b0eee14644aa801f05b61dfc56a8059000e1de41b385c900661e0c3b487650aa214fc35b869305d20b0c2cd4007805a02ec51d8149000e01d43d14007889604e42fb80ff000e281c16a80450172217a016c00108960f440728392803f000409c8167004e0a1c1068113028a04240e8806109ca007a012c001000600b43b9876b0eee) (ReplayFast.packedGroup 4 0x1c00082ff10ad000600080030efa00240d6800b058200143c28139116a146436186c50d261c242ce88e50971002607b800d00020014592878500b21dfc1e5800b0ee60024001800d16ae1df416081390f120e941a881970ef217dc0b1813f0205002600382db0d7a1afc375879700120c02005c003000a1e143be80270ee603dc007800b0ef1003e0898167004e05543d18483021204bc12d81b300c1002e00082db035a0d44581863f0d7e087c3cb83010f4a00640558130800b034c00680030ee61df400280a516ae03dc0cd87a4800b000c000800d0efa1dcc2f080f707a21464007877f16c20044002800a8023153c16088cc801f00041e5851901220b6c41886a9001e1d3c3ad87550dd61ee436386a10da2282418187a71426192c5c7801105a2188a007c0010a32289c5218a1d0dba28f436586c10da20562005c003000200341e882ad0efe2b5422583930fae04441af835305be0c5400583e70502042a002c00d0efe2b542258004801300243d2400d8ed6001e007800680132e3c57440078efa000e06980010012000c17a80290ee600343bc82dd00e2001c0828519002a1dfc1e580d500261c0438687050dd61a8436888ff04ee0c0456f80a5016607bc1dc80d1113604541f483e68027000407b82dd0272)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2468334 : (runProg 6 (evenMask 217) (s2468334,get4 s2468334 0) p2468334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h36 h44 h48 h56 h58 h59 h60 h64 h84 h92 h94 h100 h106 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u42 := (R u106 Z2117 106)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2468334 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u84 Z891 84),Z2064,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u71 Z366 71),Z1112,Z2365,Z3488⟩,⟨(R Z541 u67 67),(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2616 u59 59),Z3758⟩,⟨(R u71 Z733 71),Z1588,(R Z2832 u39 39),(R (R Z4155 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z64 65),Z935,(R (R u106 Z2164 106) u122 122),Z3318⟩,⟨(R u65 Z430 65),(R u71 Z1158 71),Z2420,Z3570⟩,⟨Z587,(R (R Z1366 u28 28) u59 59),Z2700,Z3786⟩,⟨(R u48 Z765 48),(R (R Z1630 u30 30) u64 64),(R u57 Z2924 57),(R u48 Z765 48)⟩⟩,⟨⟨(R u84 Z179 84),(R u84 Z1012 84),(R Z2217 u123 123),Z3351⟩,⟨(R u106 Z476 106),(R u56 Z1197 56),(R u57 Z2497 57),Z3616⟩,⟨Z637,Z1473,Z2758,Z3833⟩,⟨Z796,(R u106 Z1755 106),(R u57 Z3111 57),Z796⟩⟩,⟨⟨(R Z295 u69 69),Z1054,(R u101 Z2311 101),Z3430⟩,⟨Z503,(R u57 Z1245 57),(R Z2567 u58 58),Z3668⟩,⟨Z700,Z1563,Z2796,Z3882⟩,⟨(R u65 Z845 65),(R u101 Z1891 101),Z3158,(R u65 Z845 65)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z897,(R u121 (R u106 Z2093 106) 121),Z3245⟩,⟨(R u1 Z389 1),(R Z1124 u94 94),Z2375,Z3519⟩,⟨(R Z568 u44 44),(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2641 u123 123),Z3762⟩,⟨(R u71 Z742 71),Z1592,(R (R Z2855 u103 103) u120 120),(R u71 Z742 71)⟩⟩,⟨⟨(R u65 Z68 65),(R u84 Z945 84),(R (R u106 Z2169 106) u122 122),Z3323⟩,⟨Z443,(R u71 Z1167 71),(R (R Z2430 u103 103) u112 112),Z3577⟩,⟨(R Z597 u92 92),Z1381,Z2722,Z3792⟩,⟨Z772,Z1642,(R u57 Z2928 57),Z772⟩⟩,⟨⟨Z247,(R u84 Z1019 84),(R Z2222 u123 123),Z3382⟩,⟨(R u106 Z481 106),(R u84 Z1209 84),(R Z2511 u33 33),Z3620⟩,⟨(R Z647 u69 69),(R Z1497 u94 94),(R u56 Z2765 56),Z3861⟩,⟨(R Z807 u112 112),Z1765,(R u57 Z3118 57),(R Z807 u112 112)⟩⟩,⟨⟨(R u71 Z320 71),Z1064,Z2325,Z3436⟩,⟨(R Z515 u3 3),(R u57 Z1253 57),Z2573,Z3706⟩,⟨(R Z704 u94 94),Z1568,(R Z2800 u120 120),Z3886⟩,⟨(R u65 Z853 65),Z1905,(R (R Z3183 u30 30) u58 58),(R u65 Z853 65)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u84 Z904 84),(R u121 Z2106 121),(R Z3259 u123 123)⟩,⟨(R u1 Z402 1),(R Z1128 u94 94),(R u48 Z2385 48),Z3540⟩,⟨(R (R Z572 u28 28) u44 44),(R (R Z1338 u92 92) u122 122),(R Z2646 u123 123),Z3774⟩,⟨(R u71 Z749 71),Z1598,(R u56 Z2863 56),(R u71 Z749 71)⟩⟩,⟨⟨Z87,(R u84 Z952 84),(R (R Z2193 u44 44) u59 59),Z3328⟩,⟨Z454,(R u71 Z1174 71),(R u48 (R (R Z2457 u40 40) u44 44) 48),Z3591⟩,⟨Z605,(R (R Z1391 u92 92) u123 123),(R u101 Z2740 101),Z3823⟩,⟨(R u48 Z776 48),(R (R Z1655 u92 92) u94 94),(R u121 Z2941 121),(R u48 Z776 48)⟩⟩,⟨⟨(R Z269 u5 5),Z1023,(R u37 Z2278 37),Z3388⟩,⟨(R u106 Z485 106),(R u84 Z1220 84),(R u121 Z2525 121),Z3654⟩,⟨Z652,Z1554,(R u56 Z2769 56),Z3874⟩,⟨(R u1 Z814 1),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u121 Z3136 121),(R u1 Z814 1)⟩⟩,⟨⟨Z334,(R Z1073 u69 69),Z2339,Z3449⟩,⟨Z523,(R u121 Z1271 121),(R Z2588 u122 122),Z3721⟩,⟨(R u7 Z713 7),Z1577,(R Z2805 u120 120),(R (R Z4014 u60 60) u124 124)⟩,⟨Z869,(R u101 Z1933 101),(R Z3205 u122 122),Z869⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z915,(R u106 Z2150 106),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨(R u65 Z422 65),(R u7 Z1141 7),Z2394,Z3564⟩,⟨Z577,Z1358,(R u56 (R u36 Z2653 36) 56),Z3780⟩,⟨Z759,Z1606,(R (R u56 (R Z2883 u40 40) 56) u64 64),Z759⟩⟩,⟨⟨(R u36 Z156 36),(R u84 Z999 84),Z2203,Z3337⟩,⟨Z469,Z1184,(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3610⟩,⟨Z629,(R Z1468 u30 30),Z2753,Z3829⟩,⟨Z785,Z1712,(R (R (R u121 Z2945 121) u122 122) u123 123),Z785⟩⟩,⟨⟨Z285,Z1032,(R u37 Z2290 37),Z3412⟩,⟨Z496,Z1235,Z2541,Z3661⟩,⟨(R Z678 u30 30),Z1558,Z2773,Z3878⟩,⟨(R u1 Z830 1),(R (R u36 Z1841 36) u40 40),(R u121 Z3143 121),(R u1 Z830 1)⟩⟩,⟨⟨(R u71 Z361 71),(R Z1098 u30 30),Z2349,Z3467⟩,⟨Z531,(R u121 Z1279 121),(R Z2593 u122 122),Z3752⟩,⟨(R u7 Z720 7),Z1583,(R u56 Z2810 56),(R (R Z4062 u60 60) u124 124)⟩,⟨Z882,(R u101 Z1939 101),(R (R Z3210 u94 94) u122 122),Z882⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u84 Z892 84),(R u57 Z2076 57),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u71 Z368 71),Z1118,(R u106 Z2372 106),Z3491⟩,⟨(R Z545 u67 67),(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2618 u59 59),Z3759⟩,⟨(R u71 Z736 71),Z1589,Z2843,(R (R Z4159 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z938 u3 3) u20 20),(R (R u106 Z2166 106) u122 122),Z3319⟩,⟨Z436,(R u71 Z1161 71),Z2421,Z3572⟩,⟨(R Z593 u92 92),(R Z1367 u59 59),(R u37 Z2703 37),Z3787⟩,⟨(R u48 Z768 48),(R (R Z1631 u28 28) u64 64),(R u57 Z2925 57),(R u48 Z768 48)⟩⟩,⟨⟨(R u84 Z181 84),(R u84 Z1015 84),(R Z2219 u123 123),Z3353⟩,⟨Z477,(R u56 Z1198 56),(R u57 Z2499 57),Z3617⟩,⟨Z641,(R Z1494 u94 94),Z2760,Z3835⟩,⟨Z798,(R u106 Z1756 106),(R u57 Z3112 57),Z798⟩⟩,⟨⟨(R Z296 u69 69),Z1056,(R u101 Z2317 101),Z3432⟩,⟨Z505,(R u57 Z1248 57),Z2568,Z3670⟩,⟨(R Z701 u94 94),Z1564,Z2797,Z3883⟩,⟨(R u65 Z847 65),(R u101 Z1892 101),(R (R Z3179 u58 58) u64 64),(R u65 Z847 65)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u84 Z901 84),(R u121 (R u106 Z2096 106) 121),Z3246⟩,⟨(R u1 Z392 1),Z1125,(R Z2379 u112 112),Z3524⟩,⟨(R (R Z569 u28 28) u44 44),Z1322,(R Z2642 u123 123),Z3763⟩,⟨(R u71 Z745 71),Z1594,(R (R Z2856 u103 103) u120 120),(R u71 Z745 71)⟩⟩,⟨⟨(R u65 Z69 65),(R u84 Z947 84),Z2170,Z3324⟩,⟨Z446,(R u71 Z1169 71),(R (R Z2432 u103 103) u112 112),Z3578⟩,⟨(R Z598 u92 92),Z1384,(R u101 Z2729 101),Z3801⟩,⟨(R u48 Z773 48),Z1652,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u48 Z773 48)⟩⟩,⟨⟨Z259,(R (R u84 Z1020 84) u92 92),(R u106 Z2253 106),Z3384⟩,⟨(R u106 Z482 106),Z1210,(R u121 Z2516 121),Z3635⟩,⟨(R Z649 u69 69),(R Z1498 u94 94),(R u56 Z2766 56),Z3866⟩,⟨(R Z809 u112 112),(R u36 Z1773 36),(R u57 Z3123 57),(R Z809 u112 112)⟩⟩,⟨⟨(R u71 Z321 71),Z1067,Z2329,Z3437⟩,⟨(R Z519 u3 3),(R u121 Z1265 121),Z2574,Z3716⟩,⟨Z705,Z1569,(R Z2801 u120 120),(R (R Z3957 u60 60) u124 124)⟩,⟨(R u65 Z854 65),(R u37 Z1910 37),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u65 Z854 65)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u84 Z905 84),(R u121 Z2109 121),(R Z3260 u123 123)⟩,⟨(R u65 Z415 65),(R u7 Z1135 7),(R u48 Z2388 48),Z3543⟩,⟨Z573,(R (R Z1339 u94 94) u122 122),Z2647,Z3775⟩,⟨(R u71 Z751 71),Z1600,(R (R u56 (R Z2880 u40 40) 56) u64 64),(R u71 Z751 71)⟩⟩,⟨⟨Z141,Z961,(R (R Z2194 u44 44) u59 59),Z3331⟩,⟨Z457,(R u71 Z1175 71),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3593⟩,⟨Z609,(R (R Z1392 u92 92) u123 123),(R u101 Z2742 101),Z3826⟩,⟨(R u48 Z777 48),(R Z1656 u94 94),(R u121 Z2942 121),(R u48 Z777 48)⟩⟩,⟨⟨(R Z270 u5 5),Z1025,(R u37 Z2281 37),Z3390⟩,⟨(R u106 Z486 106),Z1222,(R u121 Z2529 121),Z3656⟩,⟨Z656,Z1555,Z2770,Z3875⟩,⟨(R u1 Z817 1),(R u36 Z1822 36),(R u121 Z3137 121),(R u1 Z817 1)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1075 u69 69),(R u48 Z2343 48),Z3452⟩,⟨Z525,(R u121 Z1274 121),(R Z2589 u122 122),Z3722⟩,⟨(R u7 Z714 7),Z1580,Z2806,(R (R Z4031 u60 60) u124 124)⟩,⟨Z871,(R u101 Z1936 101),(R (R Z3206 u94 94) u122 122),Z871⟩⟩⟩,⟨⟨⟨Z61,Z917,(R u106 Z2154 106),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨(R u65 Z424 65),(R u7 Z1145 7),Z2398,Z3566⟩,⟨Z579,(R (R Z1363 u28 28) u59 59),(R u56 (R u36 Z2659 36) 56),Z3782⟩,⟨Z761,(R (R Z1627 u28 28) u30 30),(R (R u56 (R Z2884 u40 40) 56) u64 64),Z761⟩⟩,⟨⟨(R u36 Z159 36),(R u84 Z1000 84),Z2205,Z3338⟩,⟨(R u106 Z470 106),(R u56 Z1186 56),Z2488,Z3613⟩,⟨Z631,(R Z1469 u30 30),(R u56 Z2754 56),Z3830⟩,⟨Z787,(R u36 Z1724 36),Z3105,Z787⟩⟩,⟨⟨Z287,Z1041,(R u37 Z2291 37),Z3415⟩,⟨Z497,(R u57 Z1239 57),(R Z2562 u58 58),Z3663⟩,⟨Z680,Z1559,Z2784,Z3879⟩,⟨Z833,(R (R (R u36 Z1843 36) u40 40) u44 44),(R u121 Z3144 121),Z833⟩⟩,⟨⟨(R u71 Z362 71),(R Z1102 u30 30),(R Z2354 u42 42),Z3469⟩,⟨Z535,(R u121 Z1280 121),Z2594,Z3753⟩,⟨(R u7 Z723 7),Z1584,(R u56 Z2811 56),Z4064⟩,⟨Z883,(R u101 Z1940 101),Z3211,Z883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u84 Z894 84),(R u57 Z2080 57),(R (R Z3236 u59 59) u64 64)⟩,⟨Z386,Z1121,(R u106 Z2373 106),Z3500⟩,⟨Z546,(R (R Z1312 u28 28) u58 58),Z2621,Z3760⟩,⟨(R u71 Z739 71),Z1590,Z2847,(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z940 u3 3) u20 20),(R (R u106 Z2167 106) u122 122),Z3321⟩,⟨Z440,(R u71 Z1163 71),Z2424,Z3574⟩,⟨(R Z595 u92 92),Z1378,(R u37 Z2710 37),Z3789⟩,⟨Z770,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2926 57),Z770⟩⟩,⟨⟨(R u84 Z184 84),(R (R u84 Z1017 84) u92 92),(R Z2220 u123 123),Z3372⟩,⟨(R u106 Z479 106),(R u56 Z1202 56),(R u57 Z2503 57),Z3618⟩,⟨Z644,(R Z1495 u94 94),Z2762,Z3837⟩,⟨Z801,(R u106 Z1758 106),(R u57 Z3116 57),Z801⟩⟩,⟨⟨(R Z298 u69 69),Z1058,(R u101 Z2320 101),Z3433⟩,⟨Z509,(R u57 Z1250 57),Z2570,Z3701⟩,⟨(R Z702 u94 94),Z1565,Z2798,Z3884⟩,⟨(R u65 Z849 65),(R u101 Z1901 101),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u65 Z849 65)⟩⟩⟩,⟨⟨⟨Z35,(R u84 Z902 84),(R u121 (R u106 Z2100 106) 121),Z3252⟩,⟨(R u1 Z396 1),(R Z1126 u94 94),Z2382,Z3528⟩,⟨(R (R Z570 u28 28) u44 44),(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2644 u123 123),Z3764⟩,⟨(R u71 Z746 71),Z1595,(R (R Z2857 u103 103) u120 120),(R u71 Z746 71)⟩⟩,⟨⟨(R u65 Z70 65),(R u84 Z948 84),Z2181,Z3325⟩,⟨Z451,(R u71 Z1171 71),(R (R Z2433 u103 103) u112 112),Z3579⟩,⟨Z599,(R (R Z1389 u92 92) u123 123),(R u101 Z2732 101),Z3805⟩,⟨(R u48 Z774 48),(R (R Z1653 u92 92) u94 94),(R u121 Z2939 121),(R u48 Z774 48)⟩⟩,⟨⟨Z261,(R (R u84 Z1021 84) u92 92),(R (R (R Z2274 u100 100) u112 112) u124 124),Z3385⟩,⟨Z483,(R u84 Z1213 84),(R u121 Z2519 121),Z3645⟩,⟨(R Z650 u69 69),Z1499,(R u56 Z2767 56),Z3868⟩,⟨(R Z810 u112 112),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z3124 57),(R Z810 u112 112)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1070 u69 69),(R u48 Z2332 48),Z3439⟩,⟨Z520,(R u121 Z1268 121),Z2579,Z3718⟩,⟨(R u7 Z707 7),Z1571,(R Z2802 u120 120),(R (R Z3977 u60 60) u124 124)⟩,⟨Z859,(R u37 Z1912 37),Z3186,Z859⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u84 Z906 84),(R u106 Z2144 106),(R Z3263 u123 123)⟩,⟨(R u65 Z418 65),(R u7 Z1137 7),(R u48 Z2389 48),Z3545⟩,⟨Z574,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u56 Z2648 56),Z3776⟩,⟨Z754,Z1603,(R (R u56 Z2881 56) u64 64),Z754⟩⟩,⟨⟨Z152,(R Z969 u67 67),(R (R Z2195 u44 44) u59 59),Z3333⟩,⟨(R Z462 u42 42),Z1177,(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3595⟩,⟨(R Z621 u5 5),(R Z1393 u123 123),(R u101 Z2745 101),Z3827⟩,⟨(R u48 Z778 48),(R Z1657 u92 92),(R u121 Z2943 121),(R u48 Z778 48)⟩⟩,⟨⟨(R Z272 u5 5),Z1028,(R u37 Z2285 37),Z3395⟩,⟨Z487,(R u84 Z1225 84),(R u121 Z2532 121),Z3658⟩,⟨(R Z673 u30 30),Z1556,Z2771,Z3876⟩,⟨(R u1 Z823 1),(R (R (R u36 Z1839 36) u40 40) u44 44),(R u121 Z3138 121),(R u1 Z823 1)⟩⟩,⟨⟨(R u7 Z342 7),Z1076,(R u48 Z2344 48),Z3456⟩,⟨Z526,(R u121 Z1276 121),(R Z2591 u122 122),Z3724⟩,⟨(R u7 Z716 7),Z1581,(R u56 Z2807 56),Z4034⟩,⟨Z873,(R u101 Z1937 101),(R (R Z3207 u94 94) u122 122),Z873⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z928,(R u106 Z2158 106),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩,⟨(R u65 Z427 65),(R u7 Z1146 7),Z2401,Z3568⟩,⟨Z581,(R (R Z1364 u28 28) u59 59),(R u84 Z2677 84),Z3783⟩,⟨(R u48 Z762 48),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R u56 (R Z2885 u40 40) 56) u64 64),(R u48 Z762 48)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R u84 Z1002 84),Z2211,Z3339⟩,⟨Z472,(R u56 Z1191 56),(R u57 Z2490 57),Z3614⟩,⟨Z632,(R Z1470 u30 30),(R u56 Z2755 56),Z3831⟩,⟨Z790,(R u36 Z1728 36),(R u57 Z3106 57),Z790⟩⟩,⟨⟨Z290,(R Z1046 u5 5),(R u101 Z2304 101),Z3424⟩,⟨Z499,(R u57 Z1242 57),(R Z2563 u58 58),Z3665⟩,⟨Z685,Z1560,Z2786,Z3880⟩,⟨(R u65 Z840 65),(R (R (R u36 Z1844 36) u40 40) u44 44),(R u121 Z3149 121),(R u65 Z840 65)⟩⟩,⟨⟨(R u71 Z363 71),Z1106,(R u106 Z2361 106),Z3477⟩,⟨Z538,Z1282,Z2600,Z3756⟩,⟨(R u7 Z725 7),Z1585,(R u56 Z2813 56),(R (R Z4076 u60 60) u124 124)⟩,⟨Z884,(R u101 Z1941 101),Z3231,Z884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z895,(R (R Z2086 u33 33) u42 42),Z3239⟩,⟨Z387,(R Z1123 u94 94),(R u106 Z2374 106),Z3501⟩,⟨Z547,(R (R Z1313 u30 30) u58 58),Z2624,Z3761⟩,⟨(R u71 Z740 71),Z1591,Z2850,(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z67 65),(R u84 Z944 84),(R (R u106 Z2168 106) u122 122),Z3322⟩,⟨Z441,(R u71 Z1165 71),Z2427,Z3575⟩,⟨(R Z596 u92 92),Z1379,(R u37 Z2716 37),Z3791⟩,⟨(R u48 Z771 48),Z1641,(R u57 Z2927 57),(R u48 Z771 48)⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R (R u84 Z1018 84) u92 92),(R Z2221 u123 123),Z3373⟩,⟨Z480,(R Z1203 u20 20),(R u57 Z2506 57),Z3619⟩,⟨(R Z646 u69 69),(R Z1496 u94 94),(R u56 Z2764 56),Z3854⟩,⟨(R Z806 u112 112),(R (R Z1761 u97 97) u100 100),(R u57 Z3117 57),(R Z806 u112 112)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1060,(R u101 Z2322 101),Z3434⟩,⟨Z512,(R u57 Z1251 57),Z2571,Z3703⟩,⟨(R Z703 u94 94),Z1566,Z2799,Z3885⟩,⟨(R u65 Z851 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u65 Z851 65)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u84 Z903 84),(R u121 Z2102 121),(R Z3258 u123 123)⟩,⟨(R u1 Z398 1),(R Z1127 u94 94),(R u48 Z2383 48),Z3534⟩,⟨(R (R Z571 u28 28) u44 44),(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2645 u123 123),Z3773⟩,⟨(R u71 Z748 71),Z1597,(R u56 Z2860 56),(R u71 Z748 71)⟩⟩,⟨⟨(R u65 Z71 65),(R u84 Z950 84),(R (R Z2191 u44 44) u59 59),Z3327⟩,⟨Z452,(R u71 Z1172 71),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3589⟩,⟨Z602,(R (R Z1390 u92 92) u123 123),(R u101 Z2736 101),Z3820⟩,⟨Z775,(R (R Z1654 u92 92) u94 94),(R u121 Z2940 121),Z775⟩⟩,⟨⟨Z264,(R (R u84 Z1022 84) u92 92),Z2276,Z3386⟩,⟨(R u106 Z484 106),(R u84 Z1219 84),(R u121 Z2523 121),Z3652⟩,⟨(R Z651 u69 69),Z1553,(R u56 Z2768 56),Z3873⟩,⟨Z811,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u121 Z3132 121),Z811⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1072 u69 69),(R u48 Z2333 48),Z3445⟩,⟨Z522,(R u121 Z1270 121),Z2586,Z3719⟩,⟨(R u7 Z710 7),Z1572,(R Z2803 u120 120),Z4001⟩,⟨Z864,(R u37 Z1913 37),Z3198,Z864⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z909,(R u106 Z2147 106),Z3294⟩,⟨(R u65 Z421 65),(R u7 Z1139 7),(R u48 Z2392 48),Z3563⟩,⟨Z576,Z1341,(R u36 Z2650 36),Z3778⟩,⟨Z758,Z1604,(R u56 (R Z2882 u40 40) 56),Z758⟩⟩,⟨⟨(R u36 Z154 36),(R u84 Z997 84),(R Z2196 u59 59),Z3335⟩,⟨Z467,Z1182,(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3596⟩,⟨Z628,Z1447,Z2748,Z3828⟩,⟨Z779,(R (R Z1658 u92 92) u94 94),(R u121 Z2944 121),Z779⟩⟩,⟨⟨Z284,Z1030,(R u37 Z2287 37),Z3397⟩,⟨Z493,(R Z1232 u120 120),(R Z2537 u97 97),Z3660⟩,⟨(R Z675 u30 30),Z1557,Z2772,Z3877⟩,⟨(R u1 Z827 1),(R (R (R u36 Z1840 36) u40 40) u44 44),(R u121 Z3142 121),(R u1 Z827 1)⟩⟩,⟨⟨(R Z360 u40 40),Z1080,(R u48 Z2345 48),Z3458⟩,⟨Z529,(R u121 Z1277 121),(R Z2592 u122 122),Z3746⟩,⟨(R u7 Z719 7),Z1582,(R u56 Z2808 56),(R (R Z4047 u60 60) u124 124)⟩,⟨Z881,(R u101 Z1938 101),(R (R Z3209 u94 94) u122 122),Z881⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z932,(R u106 Z2161 106),Z3317⟩,⟨(R u65 Z428 65),Z1151,(R Z2408 u39 39),Z3569⟩,⟨Z583,(R (R Z1365 u28 28) u59 59),(R (R (R Z2694 u100 100) u120 120) u124 124),Z3784⟩,⟨Z764,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z2923 57),Z764⟩⟩,⟨⟨Z178,(R u84 Z1003 84),Z2214,Z3341⟩,⟨(R u106 Z473 106),Z1196,(R u57 Z2493 57),Z3615⟩,⟨Z635,(R Z1472 u30 30),(R u56 Z2757 56),Z3832⟩,⟨Z795,(R (R Z1737 u33 33) u42 42),(R u57 Z3110 57),Z795⟩⟩,⟨⟨Z293,Z1051,(R u101 Z2307 101),Z3427⟩,⟨Z500,(R u57 Z1244 57),(R Z2565 u58 58),Z3666⟩,⟨(R Z699 u94 94),Z1562,Z2788,Z3881⟩,⟨(R u65 Z843 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z3150 121),(R u65 Z843 65)⟩⟩,⟨⟨(R u71 Z365 71),Z1109,(R u106 Z2362 106),Z3479⟩,⟨(R Z540 u67 67),Z1288,(R Z2615 u59 59),Z3757⟩,⟨Z728,Z1586,(R u56 Z2815 56),(R (R Z4144 u60 60) u124 124)⟩,⟨(R Z887 u20 20),(R (R (R (R Z2058 u100 100) u103 103) u112 112) u120 120),(R (R Z3232 u59 59) u64 64),(R Z887 u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2468334 ok2468334)
