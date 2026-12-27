import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468971) (lf 14698602707) (lf 1974385)) (node (node (lf 14026940557) (lf 100066027552796) (lf 14026940557) (lf 14026940557)) (lf 12819292339) (lf 136903762026697) (lf 8255135803)) (node (node (lf 7969714099905612644488) (lf 123157516910646) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819325103) (lf 140202699612375) (lf 3211535)) (node (node (lf 29139809902627) (lf 138552693194836) (lf 29139809902627) (lf 29139809902627)) (lf 114912455598217) (lf 66527500738633) (lf 3211591))) (node (node (node (lf 1237127) (lf 12214255623) (lf 1237127) (lf 1237127)) (lf 62125695672337) (lf 1761367) (lf 1007715)) (node (node (lf 46732801122323) (lf 98967321215016) (lf 46732801122323) (lf 46732801122323)) (lf 1531963) (lf 14967070931) (lf 139105000063196)) (node (node (lf 6936696433977169445004) (lf 131953878499386) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1548465) (lf 1013431976714764496) (lf 3195163)) (node (node (lf 56627600613411) (lf 136354743648356) (lf 56627600613411) (lf 56627600613411)) (lf 1053962173398220994) (lf 68726792478821) (lf 3473749))) (node (node (node (lf 1155085) (lf 15301640199) (lf 1155085) (lf 1155085)) (lf 16174686353) (lf 53332287348821) (lf 8121147495)) (node (node (lf 116558702772373) (lf 100067101294636) (lf 116558702772373) (lf 116558702772373)) (lf 33538661785629) (lf 68725718491165) (lf 1148553160883421374)) (node (node (lf 12819095703) (lf 16107044931) (lf 12819095703) (lf 12819095703)) (lf 55530236715013) (lf 13134568224772871192612) (lf 3457321)) (node (lf 10920940892388331929636) (lf 14832738445) (lf 139104127639781) (lf 3391845))) (node (node (node (lf 1433745) (lf 10201096216) (lf 1433745) (lf 1433745)) (lf 1482805) (lf 66526963769417) (lf 16577781975)) (node (node (lf 819742003801809030) (lf 109963242962996) (lf 819742003801809030) (lf 819742003801809030)) (lf 12684992669) (lf 8265136760400524181660) (lf 3293443)) (node (node (lf 123705863954585) (lf 139651399532616) (lf 123705863954585) (lf 123705863954585)) (lf 98530627489893313900199942) (lf 130857387475110) (lf 3522869)) (node (lf 1417261) (lf 123709085556881) (lf 1957999) (lf 3482023)))) (node (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (lf 16040468655) (lf 51133264076869) (lf 132507192107217)) (node (node (lf 14027071633) (lf 109961632350236) (lf 14027071633) (lf 14027071633)) (lf 1499305) (lf 136903761928345) (lf 16980598971)) (node (node (lf 50031738724379) (lf 136351656640566) (lf 50031738724379) (lf 50031738724379)) (lf 12819292319) (lf 9371950412022486253726) (lf 3326223)) (node (node (lf 29140078370853) (lf 126458199326806) (lf 29140078370853) (lf 29140078370853)) (lf 972888033719779464) (lf 66528037642281) (lf 3490121))) (node (node (node (lf 22541666164741) (lf 1105987) (lf 22541666164741) (lf 22541666164741)) (lf 132503030849709) (lf 103367511405016791359471638) (lf 811059)) (node (node (lf 29138736029701) (lf 13087604776) (lf 29138736029701) (lf 29138736029701)) (lf 7010609527555859234970) (lf 53332555817045) (lf 139104060407996)) (node (node (lf 8117414157133615890572) (lf 13423370312) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1597507) (lf 1013430876934635680) (lf 3522845)) (node (node (lf 30239724199971) (lf 138553901154406) (lf 30239724199971) (lf 30239724199971)) (lf 7315497029) (lf 62129722662989) (lf 3473751))) (node (node (node (lf 42334217805837) (lf 16107233392) (lf 42334217805837) (lf 42334217805837)) (lf 3959857203) (lf 53332287348809) (lf 8523800663)) (node (node (lf 17044108140563) (lf 13892943916) (lf 17044108140563) (lf 17044108140563)) (lf 11658900734477227884572) (lf 139103053766869) (lf 8523817073)) (node (node (lf 1318945) (lf 16912449603) (lf 1318945) (lf 1318945)) (lf 55531042021381) (lf 15839568068) (lf 3309867)) (node (lf 96768366002312) (lf 778319) (lf 132507057823949) (lf 3539301))) (node (node (node (lf 927837191354318982) (lf 116558433779736) (lf 927837191354318982) (lf 927837191354318982)) (lf 1387137825643986964) (lf 123709622509781) (lf 8121147497)) (node (node (lf 18143619768341) (lf 126455917625396) (lf 18143619768341) (lf 18143619768341)) (lf 139100905971885) (lf 1826911) (lf 3416479)) (node (node (lf 10805813393) (lf 15034081376) (lf 10805813393) (lf 10805813393)) (lf 7896134315035445444742) (lf 62129454243941) (lf 3473719)) (node (lf 90673421238059478307602444) (lf 132506252353681) (lf 110621361574202983892762670) (lf 3252619)))) (node (node (node (node (lf 4630814725) (lf 10201653272) (lf 4630814725) (lf 4630814725)) (lf 16040452263) (lf 12544182333624451366932) (lf 132507124990128)) (node (node (lf 1812111379) (lf 123155772080156) (lf 1812111379) (lf 1812111379)) (lf 16711606425) (lf 6376104027) (lf 16846250171)) (node (node (lf 102815008792731) (lf 13087752250) (lf 102815008792731) (lf 102815008792731)) (lf 105015911309487) (lf 106389051217826615441096736) (lf 3211543)) (node (node (lf 55528894308389) (lf 139652339056726) (lf 55528894308389) (lf 55528894308389)) (lf 1695949) (lf 7449976939) (lf 3293515))) (node (node (node (lf 40134926016521) (lf 1105999) (lf 40134926016521) (lf 40134926016521)) (lf 11879686313) (lf 122609976533143) (lf 2023635)) (node (node (lf 46731190509573) (lf 117659019165736) (lf 46731190509573) (lf 46731190509573)) (lf 9224227823600260169882) (lf 68725718605853) (lf 69826438225983)) (node (node (lf 2080595991) (lf 14228676692) (lf 2080595991) (lf 2080595991)) (lf 811075) (lf 7181492323) (lf 3359011)) (node (node (lf 127005875314855) (lf 139654083887216) (lf 127005875314855) (lf 127005875314855)) (lf 14027432133) (lf 68726792429645) (lf 3162463))) (node (node (node (lf 112711552966797) (lf 16912539772) (lf 112711552966797) (lf 112711552966797)) (lf 3691405347) (lf 48934106505241) (lf 7986667575)) (node (node (lf 47830836387863) (lf 126455380754476) (lf 47830836387863) (lf 47830836387863)) (lf 16980091067) (lf 123709890928797) (lf 8389599329)) (node (node (lf 18143888220177) (lf 116561655005256) (lf 18143888220177) (lf 18143888220177)) (lf 125907840344261) (lf 1892455) (lf 3244337)) (node (lf 58827831877675) (lf 1827023) (lf 132507057627309) (lf 3539303))) (node (node (node (lf 2214731785) (lf 126454038577176) (lf 2214731785) (lf 2214731785)) (lf 1499191) (lf 123709622509769) (lf 8523849851)) (node (node (lf 10330573011789929414664) (lf 139650057355316) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1564735) (lf 105784551419033653416149022) (lf 3547567)) (node (node (lf 15100813465) (lf 16107823216) (lf 15100813465) (lf 15100813465)) (lf 40136939708425) (lf 66528037642343) (lf 3391803)) (node (lf 1062952877965025450) (lf 5839167571) (lf 140203907735783) (lf 3449251)))) (node (node (node (node (lf 188423) (lf 11275395112) (lf 188423) (lf 188423)) (lf 26941189365801) (lf 990910679573217428) (lf 1007735)) (node (node (lf 29138736029715) (lf 136349911810076) (lf 29138736029715) (lf 29138736029715)) (lf 1384601) (lf 14967087323) (lf 68727732019261)) (node (node (lf 1286173) (lf 117660227125306) (lf 1286173) (lf 1286173)) (lf 9371806279240076607646) (lf 123710025179297) (lf 3408153)) (node (node (lf 55528894275589) (lf 138553498501216) (lf 55528894275589) (lf 55528894275589)) (lf 1794255) (lf 16040943787) (lf 3227987))) (node (node (node (lf 110511187435657) (lf 14362001415) (lf 110511187435657) (lf 110511187435657)) (lf 132503030833297) (lf 9076770979996205891734) (lf 1728691)) (node (node (lf 117108525703317) (lf 131952670539816) (lf 117108525703317) (lf 117108525703317)) (lf 68723570860085) (lf 68725987057693) (lf 1148555360443678942)) (node (node (lf 86441664369572614550798358) (lf 15301640259) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1613893) (lf 59930430971973) (lf 3309863)) (node (lf 22542605918217) (lf 14832738501) (lf 110016824881924623630434348) (lf 3408225))) (node (node (node (lf 385041) (lf 92369177608216) (lf 385041) (lf 385041)) (lf 12282405043) (lf 53332287332377) (lf 16712130743)) (node (node (lf 47832447049751) (lf 100067638165556) (lf 47832447049751) (lf 47832447049751)) (lf 139100906021021) (lf 139103053717709) (lf 3187075)) (node (node (lf 10625756950164884619280) (lf 126457259802696) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 1026932878649893058) (lf 108203214755541699262988326) (lf 3391797)) (node (lf 129205167038635) (lf 101553310987325458780586000) (lf 9298240007368016167084) (lf 3285391))) (node (node (node (lf 5436219409) (lf 139648178307096) (lf 5436219409) (lf 5436219409)) (lf 11437512784544503578662) (lf 136903762043033) (lf 8523833451)) (node (node (lf 88520954912905) (lf 109963377180726) (lf 88520954912905) (lf 88520954912905)) (lf 69823216672815) (lf 140202833862875) (lf 3178765)) (node (node (lf 2885984291) (lf 125358553464916) (lf 2885984291) (lf 2885984291)) (lf 57729259970569) (lf 57731273269289) (lf 3277119)) (node (lf 3288719399) (lf 5839151123) (lf 140203773452463) (lf 3187075))))) (node (node (node (node (node (lf 1589382) (lf 3441021) (lf 1589382) (lf 1589382)) (lf 4228243495) (lf 1744981) (lf 62129856946225)) (node (node (lf 10805715081) (lf 102265050841116) (lf 10805715081) (lf 10805715081)) (lf 9076653868811560468630) (lf 136904298930377) (lf 17114833147)) (node (node (lf 1269787) (lf 125356540198966) (lf 1269787) (lf 1269787)) (lf 12819325087) (lf 140202699612319) (lf 3244303)) (node (node (lf 55528088969251) (lf 139652204838996) (lf 55528088969251) (lf 55528088969251)) (lf 972891882211819716) (lf 66527500738601) (lf 3227975))) (node (node (node (lf 1368199) (lf 12214919222) (lf 1368199) (lf 1368199)) (lf 62125695639569) (lf 48934106488855) (lf 1007699)) (node (node (lf 15944596496389) (lf 100066832859176) (lf 15944596496389) (lf 15944596496389)) (lf 94905178124558541550665770) (lf 14967070875) (lf 139105000063164)) (node (node (lf 8117288054694580748428) (lf 138550948364346) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1548449) (lf 1013431976714764448) (lf 3244315)) (node (node (lf 30239724216359) (lf 138553766936676) (lf 30239724216359) (lf 30239724216359)) (lf 5436448837) (lf 59930565189677) (lf 3490133))) (node (node (node (lf 24740957921293) (lf 15301927012) (lf 24740957921293) (lf 24740957921293)) (lf 8855234388183685070992) (lf 48934106603593) (lf 8121147479)) (node (node (lf 116560313385109) (lf 102266124582956) (lf 116560313385109) (lf 116560313385109)) (lf 68723570810925) (lf 123709890978005) (lf 8523849849)) (node (node (lf 14966579351) (lf 16107724912) (lf 14966579351) (lf 14966579351)) (lf 55531042086981) (lf 13134568226422339960868) (lf 3522857)) (node (lf 10920940888539839889416) (lf 15906480269) (lf 130307900350637) (lf 3424613))) (node (node (node (lf 1302663) (lf 13087473688) (lf 1302663) (lf 1302663)) (lf 11363464594523139899412) (lf 53332287234073) (lf 16577781943)) (node (node (lf 963870386017198214) (lf 116560312827956) (lf 963870386017198214) (lf 963870386017198214)) (lf 16980091053) (lf 9298167940976811344028) (lf 3326211)) (node (node (lf 15100813471) (lf 14228774996) (lf 15100813471) (lf 15100813471)) (lf 98531217785703672605851654) (lf 135255433986214) (lf 3359031)) (node (lf 59927477755949) (lf 132506252353737) (lf 62129856929895) (lf 3359091)))) (node (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (lf 11745452199) (lf 51132995510293) (lf 132507192107185)) (node (node (lf 14027202705) (lf 10469629980) (lf 14027202705) (lf 14027202705)) (lf 1499289) (lf 8265118743802991411352) (lf 17114816747)) (node (node (lf 50029859659795) (lf 138550679928886) (lf 50029859659795) (lf 50029859659795)) (lf 17114325175) (lf 1843297) (lf 3440913)) (node (node (lf 24741763391493) (lf 131955757547606) (lf 24741763391493) (lf 24741763391493)) (lf 972891882211819656) (lf 62129453998121) (lf 3162443))) (node (node (node (lf 40134925950981) (lf 1597575) (lf 40134925950981) (lf 40134925950981)) (lf 11879702697) (lf 103367511432038939215052822) (lf 679987)) (node (node (lf 46730922074117) (lf 109962437656616) (lf 46730922074117) (lf 46730922074117)) (lf 9224227824150620029098) (lf 53332555816989) (lf 2089087)) (node (node (lf 2214846487) (lf 1597519) (lf 2214846487) (lf 2214846487)) (lf 565315) (lf 6913040483) (lf 3440927)) (node (node (lf 88858040197222780681601030) (lf 139653412798566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5167947789) (lf 62129722662957) (lf 3490135))) (node (node (node (lf 9887797112474236461060) (lf 16643981319) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3557187619) (lf 66526963769431) (lf 8523800631)) (node (node (lf 30238247673875) (lf 117659287601196) (lf 30238247673875) (lf 30238247673875)) (lf 12685107381) (lf 139103053766813) (lf 8523817057)) (node (node (lf 18144022470681) (lf 16913031292) (lf 18144022470681) (lf 18144022470681)) (lf 97926090784102505085681668) (lf 1876164) (lf 3440941)) (node (lf 1400875) (lf 909391) (lf 132507057823917) (lf 3359079))) (node (node (node (lf 1187857) (lf 117657945423896) (lf 1187857) (lf 1187857)) (lf 11363464594523139899412) (lf 119311441764553) (lf 1693419988264484952)) (node (node (lf 13745439023113) (lf 131953475846196) (lf 13745439023113) (lf 13745439023113)) (lf 139100905971869) (lf 53332690034775) (lf 3449251)) (node (node (lf 15100813469) (lf 15302516836) (lf 15100813469) (lf 15100813469)) (lf 8486430125394151096454) (lf 66527500755045) (lf 3506487)) (node (lf 97318390292621) (lf 8265082710607389065360) (lf 132507192090855) (lf 3375481)))) (node (node (node (node (lf 78582687194285503361908741) (lf 10469212167) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 16040583343) (lf 12544200348022960848916) (lf 1085498367919390896)) (node (node (lf 1812127763) (lf 125354795368476) (lf 1812127763) (lf 1812127763)) (lf 1482921) (lf 6241869907) (lf 2072701)) (node (node (lf 120409073885339) (lf 109963645616186) (lf 120409073885339) (lf 120409073885339)) (lf 140200551866551) (lf 123710025212121) (lf 3277079)) (node (node (lf 55528088969221) (lf 125359358771296) (lf 55528088969221) (lf 55528088969221)) (lf 1679555) (lf 16040960235) (lf 3342667))) (node (node (node (lf 40134926082057) (lf 1695879) (lf 40134926082057) (lf 40134926082057)) (lf 132503030833321) (lf 9076798002144061571270) (lf 2023603)) (node (node (lf 46732801187861) (lf 123156577386536) (lf 46732801187861) (lf 46732801187861)) (lf 1548349) (lf 53332555767885) (lf 115457101795695841518534718)) (node (node (lf 4228112407) (lf 14362001475) (lf 4228112407) (lf 4228112407)) (lf 1614019) (lf 6913024035) (lf 3522851)) (node (node (lf 127005875364007) (lf 138555109113976) (lf 127005875364007) (lf 127005875364007)) (lf 14832771277) (lf 68726792429613) (lf 3211615))) (node (node (node (lf 112160656195725) (lf 17046683655) (lf 112160656195725) (lf 112160656195725)) (lf 3691405331) (lf 66526426882073) (lf 17114800375)) (node (node (lf 47832447000599) (lf 131952938975276) (lf 47832447000599) (lf 47832447000599)) (lf 139100906021045) (lf 139103322218701) (lf 8389533793)) (node (node (lf 53328528777241) (lf 117661166649416) (lf 53328528777241) (lf 53328528777241)) (lf 125908377215173) (lf 57731273252903) (lf 3309873)) (node (lf 10994736874783114616866) (lf 1958095) (lf 139104127590605) (lf 3195245))) (node (node (node (lf 3288473609) (lf 131951596797976) (lf 3288473609) (lf 3288473609)) (lf 34638307680279) (lf 136904298930391) (lf 8389615723)) (node (node (lf 10330573015638421454856) (lf 102266795671606) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 34638576148527) (lf 105785658228184424664121374) (lf 3178761)) (node (node (lf 15100813457) (lf 17047347326) (lf 15100813457) (lf 15100813457)) (lf 48933166964745) (lf 62129454243881) (lf 3440955)) (node (lf 8707709976289488486540) (lf 6107603027) (lf 132507192058031) (lf 3473785)))) (node (node (node (node (lf 319495) (lf 11543830572) (lf 319495) (lf 319495)) (lf 62125695688745) (lf 972894631594852500) (lf 974947)) (node (node (lf 46730922074131) (lf 138548935098396) (lf 46730922074131) (lf 46730922074131)) (lf 2039977) (lf 14832853203) (lf 8389501021)) (node (node (lf 85837127663781805736280084) (lf 123157785346106) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1564861) (lf 123710025113761) (lf 3473689)) (node (node (lf 1368103) (lf 139653010145376) (lf 1368103) (lf 1368103)) (lf 1794243) (lf 1126030764565946538) (lf 3375445))) (node (node (node (lf 110512261177481) (lf 14362402902) (lf 110512261177481) (lf 110512261177481)) (lf 11879653521) (lf 9076798002144061472918) (lf 137455463973042)) (node (node (lf 117110136316053) (lf 136350717116456) (lf 117110136316053) (lf 117110136316053)) (lf 33539064438813) (lf 68725718556749) (lf 1148555360443678910)) (node (node (lf 14966595743) (lf 15302418532) (lf 14966595743) (lf 14966595743)) (lf 55530505183301) (lf 13134568226422340206660) (lf 3326247)) (node (lf 57727649128487) (lf 15906480325) (lf 132507057873125) (lf 3490145))) (node (node (node (lf 9961593105864873607174) (lf 98966247473176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550840499) (lf 66526426865737) (lf 17114783975)) (node (node (lf 84023517438318590189256710) (lf 102266661453876) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12685058221) (lf 139103053717661) (lf 3195139)) (node (node (lf 10805829789) (lf 131954818023496) (lf 10805829789) (lf 10805829789)) (lf 1026937276964839618) (lf 108203214782563847118569510) (lf 3424565)) (node (lf 102266259734699) (lf 123709085556937) (lf 8855504637150434525356) (lf 3309935))) (node (node (node (lf 82209907429036952849055752) (lf 92369446043676) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11437512784544503578646) (lf 123709622493385) (lf 8523833435)) (node (node (lf 10805780629) (lf 13893025846) (lf 10805780629) (lf 10805780629)) (lf 69823216672799) (lf 140202833862871) (lf 3195149)) (node (node (lf 2886000675) (lf 126458065109076) (lf 2886000675) (lf 2886000675)) (lf 99135164195684672269221896) (lf 66528037642341) (lf 3350935)) (node (lf 4228259887) (lf 102157552558725185994768402) (lf 8855513644349823500462) (lf 3219847))))) (node (node (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (lf 7449468967) (lf 51132995625029) (lf 7584194609)) (node (node (lf 11879456905) (lf 10469531676) (lf 11879456905) (lf 11879456905)) (lf 1499317) (lf 123709622395033) (lf 16980599019)) (node (node (lf 32437673631771) (lf 126456051843126) (lf 32437673631771) (lf 32437673631771)) (lf 17114325179) (lf 140202699579551) (lf 3260687)) (node (node (lf 55528357404707) (lf 123159664394326) (lf 55528357404707) (lf 55528357404707)) (lf 7969930299079227113608) (lf 57731139051561) (lf 3342663))) (node (node (node (lf 1630343) (lf 12483354682) (lf 1630343) (lf 1630343)) (lf 11216124826914795126800) (lf 103367511432038939215151174) (lf 1007667)) (node (node (lf 29139004497941) (lf 102265856147496) (lf 29139004497941) (lf 29139004497941)) (lf 94905178124558541550665754) (lf 16846119067) (lf 139104999932092)) (node (node (lf 8117414157133615939732) (lf 139650460008506) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1450145) (lf 1013431976714698912) (lf 3277083)) (node (node (lf 56628003282983) (lf 139653278580836) (lf 56628003282983) (lf 56628003282983)) (lf 7315529805) (lf 68726792478765) (lf 3539285))) (node (node (node (lf 24740957888517) (lf 15436144742) (lf 24740957888517) (lf 24740957888517)) (lf 1466419) (lf 66526426882133) (lf 8121147447)) (node (node (lf 116560313417877) (lf 13087637548) (lf 116560313417877) (lf 116560313417877)) (lf 68723570810909) (lf 139103322218715) (lf 8523849841)) (node (node (lf 14966841503) (lf 16643981379) (lf 14966841503) (lf 14966841503)) (lf 46734412128261) (lf 15839568068) (lf 3195179)) (node (lf 10920940892388331929608) (lf 663631) (lf 139104127639725) (lf 3457381))) (node (node (node (lf 1433735) (lf 109961363914776) (lf 1433735) (lf 1433735)) (lf 1387141674136125476) (lf 66526963769369) (lf 16577650871)) (node (node (lf 963870386419851398) (lf 117659824472116) (lf 963870386419851398) (lf 963870386419851398)) (lf 16980091037) (lf 9298154428528259072156) (lf 3350935)) (node (node (lf 10805813401) (lf 14362992726) (lf 10805813401) (lf 10805813401)) (lf 98531217821735768159698950) (lf 1108016365720617126) (lf 3408183)) (node (lf 59926403915789) (lf 123709085524113) (lf 69826572574823) (lf 3391859)))) (node (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (lf 12819226795) (lf 12544200349672429731908) (lf 132507191877809)) (node (node (lf 7674638256168252833928) (lf 116558702215196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2039991) (lf 9150562459341049888920) (lf 17114816731)) (node (node (lf 10404368998033204142098) (lf 139650191573046) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 17114325167) (lf 53332690051105) (lf 3358995)) (node (node (lf 55528357437477) (lf 136353804124246) (lf 55528357437477) (lf 55528357437477)) (lf 972891882211803272) (lf 66527500509225) (lf 3195211))) (node (node (node (lf 22541666230281) (lf 13422362631) (lf 22541666230281) (lf 22541666230281)) (lf 132503030849705) (lf 122610110881991) (lf 13651140118577370775602)) (node (node (lf 46732801155093) (lf 13892911144) (lf 46732801155093) (lf 46732801155093)) (lf 9224227824150620029082) (lf 68725718605909) (lf 8523735103)) (node (node (lf 4228128799) (lf 1695939) (lf 4228128799) (lf 4228128799)) (lf 581699) (lf 7181475939) (lf 3178785)) (node (node (lf 88859811084653856798556166) (lf 136355548954736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7315628109) (lf 68727060930605) (lf 3539287))) (node (node (node (lf 9887797121270329483268) (lf 16644104312) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3557187603) (lf 53332287348761) (lf 7986798679)) (node (node (lf 47830433718291) (lf 123156845821996) (lf 47830433718291) (lf 47830433718291)) (lf 12685107373) (lf 123709890928845) (lf 8523751521)) (node (node (lf 53328528793629) (lf 17047249022) (lf 53328528793629) (lf 53328528793629)) (lf 97926681079912863791333380) (lf 15839568068) (lf 3457325)) (node (lf 32438747504683) (lf 1712335) (lf 139104396091597) (lf 3408231))) (node (node (node (lf 1140957193) (lf 123155503644696) (lf 1140957193) (lf 1140957193)) (lf 1387141674136010772) (lf 136903762043093) (lf 16712122584)) (node (node (lf 10330320810210796666888) (lf 136351522422836) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139100905906333) (lf 69825498701911) (lf 3482023)) (node (node (lf 10805780625) (lf 15436734566) (lf 10805780625) (lf 10805780625)) (lf 8486466157489704943750) (lf 57731273498697) (lf 3522871)) (node (lf 130304007577741) (lf 8855378520966094717072) (lf 140203907735787) (lf 3408249)))) (node (node (node (node (lf 1105927) (lf 10470088732) (lf 1105927) (lf 1105927)) (lf 8781505959783715651750) (lf 12544200349672429617172) (lf 132507124760752)) (node (node (lf 82814444134824463330082835) (lf 126454307012636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1482905) (lf 6241869851) (lf 8389615709)) (node (node (lf 119857371906203) (lf 13893058618) (lf 119857371906203) (lf 119857371906203)) (lf 140200551866543) (lf 123710025212113) (lf 3326231)) (node (node (lf 55528894341157) (lf 126458870415456) (lf 55528894341157) (lf 55528894341157)) (lf 1794253) (lf 16846266603) (lf 3539277))) (node (node (node (lf 79791760533807327459983364) (lf 14227767303) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686289) (lf 8191327264458147414166) (lf 2056403)) (node (node (lf 46732801122309) (lf 125355600674856) (lf 46732801122309) (lf 46732801122309)) (lf 33539064504365) (lf 68725987057749) (lf 140204310257855)) (node (node (lf 6375596055) (lf 14362894422) (lf 6375596055) (lf 6375596055)) (lf 1630403) (lf 1876069) (lf 3211559)) (node (node (lf 819750800968704134) (lf 139654889193596) (lf 819750800968704134) (lf 819750800968704134)) (lf 15906513101) (lf 59930162339885) (lf 3244383))) (node (node (node (lf 112161729937549) (lf 17046757502) (lf 112161729937549) (lf 112161729937549)) (lf 3959840803) (lf 53332287332425) (lf 16712130791)) (node (node (lf 30238650327059) (lf 138550008840236) (lf 30238650327059) (lf 30238650327059)) (lf 103916399599773) (lf 123709890863261) (lf 8121098337)) (node (node (lf 53328528744465) (lf 123158724870216) (lf 53328528744465) (lf 53328528744465)) (lf 125908377247941) (lf 108203214782563847118798918) (lf 3326257)) (node (lf 10994736881380318601250) (lf 1712209) (lf 139104127590573) (lf 3211631))) (node (node (node (lf 5435957257) (lf 136349643374616) (lf 5435957257) (lf 5435957257)) (lf 34638307581975) (lf 123709622509721) (lf 8389615707)) (node (node (lf 10330573015638421438472) (lf 12214362166) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 34638576148511) (lf 105785658223678075989245982) (lf 3211529)) (node (node (lf 8264866511433774596240) (lf 117661971955796) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 57729259986953) (lf 66527500755017) (lf 3309885)) (node (lf 1062952877965025420) (lf 5704933395) (lf 140203907735727) (lf 3506553)))) (node (node (node (node (lf 581639) (lf 12080021511) (lf 581639) (lf 581639)) (lf 26941055115281) (lf 990909030104334484) (lf 974931)) (node (node (lf 29139004465171) (lf 139648446742556) (lf 29139004465171) (lf 29139004465171)) (lf 2039961) (lf 16846135515) (lf 8389500989)) (node (node (lf 85837127663780156267462668) (lf 125356808634426) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1564849) (lf 123709890961617) (lf 3490073)) (node (node (lf 25841275035683) (lf 126459138850916) (lf 25841275035683) (lf 25841275035683)) (lf 1925315) (lf 1941613) (lf 3391829))) (node (node (node (lf 110512261243017) (lf 15033171975) (lf 110512261243017) (lf 110512261243017)) (lf 16174686377) (lf 9076798001593970114710) (lf 2023543)) (node (node (lf 117110136348821) (lf 138549740404776) (lf 117110136348821) (lf 117110136348821)) (lf 68723570860077) (lf 51132995575837) (lf 1148555360443547838)) (node (node (lf 10671579287) (lf 15435874371) (lf 10671579287) (lf 10671579287)) (lf 55531042054213) (lf 13134568226422340206628) (lf 3375401)) (node (lf 57727112224777) (lf 13758931085) (lf 139104396091627) (lf 3514795))) (node (node (node (lf 1187975) (lf 100065759117336) (lf 1187975) (lf 1187975)) (lf 12550856883) (lf 48933972287513) (lf 17114783959)) (node (node (lf 84023517546408279781031942) (lf 12080144436) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12685058205) (lf 139103053652125) (lf 3227907)) (node (node (lf 123705863954589) (lf 136352864600136) (lf 123705863954589) (lf 123705863954589)) (lf 1630279) (lf 135255904018630) (lf 3473717)) (node (lf 128654538801323) (lf 132505178579145) (lf 9298226494919463764140) (lf 3441009))) (node (node (node (lf 9731940489) (lf 94568469331996) (lf 9731940489) (lf 9731940489)) (lf 11437512780695877238806) (lf 136904298930389) (lf 8523833403)) (node (node (lf 14563877013) (lf 116560447045686) (lf 14563877013) (lf 14563877013)) (lf 11732696719070832476190) (lf 123710025162911) (lf 3244301)) (node (node (lf 87650737709102135901454371) (lf 131955623329876) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 99135754527523827993837576) (lf 62129454227529) (lf 3547567)) (node (lf 7449485359) (lf 14430150867) (lf 9372026984762365821102) (lf 3375485))))) (node (node (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (lf 7449600047) (lf 46734814781461) (lf 111225344864161882050265136)) (node (node (lf 14026940553) (lf 13087506460) (lf 14026940553) (lf 14026940553)) (lf 16711606453) (lf 136904298930329) (lf 16980599003)) (node (node (lf 32437539397651) (lf 131953610063926) (lf 32437539397651) (lf 32437539397651)) (lf 12819292335) (lf 8265145767599913156766) (lf 3293455)) (node (node (lf 55528894275619) (lf 125358687682646) (lf 55528894275619) (lf 55528894275619)) (lf 936859236700815496) (lf 66528037642313) (lf 3408201))) (node (node (node (lf 1122313) (lf 1597447) (lf 1122313) (lf 1122313)) (lf 11879702701) (lf 103367511432038939215151126) (lf 811091)) (node (node (lf 46731190542357) (lf 11274838056) (lf 46731190542357) (lf 46731190542357)) (lf 94905178115550791936065562) (lf 1810525) (lf 1139548160517701820)) (node (node (lf 8117414157133615939724) (lf 13422362691) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 104466222547104) (lf 1013431976446263456) (lf 3490077)) (node (node (lf 56628540153895) (lf 131956831289446) (lf 56628540153895) (lf 56628540153895)) (lf 6241755205) (lf 68727060930661) (lf 3359063))) (node (node (node (lf 42333143932933) (lf 16107044871) (lf 42333143932933) (lf 42333143932933)) (lf 3691421747) (lf 48934106603545) (lf 8523800679)) (node (node (lf 1237015) (lf 109962706092076) (lf 1237015) (lf 1237015)) (lf 68723570745373) (lf 123709890977949) (lf 8523849825)) (node (node (lf 8191210140627843104918) (lf 16644595832) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 55530505150469) (lf 1933541) (lf 3244331)) (node (lf 10920940892388331913224) (lf 647239) (lf 139104396091621) (lf 3506533))) (node (node (node (lf 1433759) (lf 13892780056) (lf 1433759) (lf 1433759)) (lf 1387141674136125460) (lf 66526426767385) (lf 2039929)) (node (node (lf 1253401) (lf 125356405981236) (lf 1253401) (lf 1253401)) (lf 103915996946589) (lf 9298167940976408625308) (lf 3391749)) (node (node (lf 123705863938201) (lf 15033172047) (lf 123705863938201) (lf 123705863938201)) (lf 127008023060679) (lf 1108016365720617126) (lf 3424567)) (node (lf 90673421238059478307651620) (lf 132505178546321) (lf 110621361578709332567638062) (lf 3539315)))) (node (node (node (node (lf 4630683653) (lf 10200743943) (lf 4630683653) (lf 4630683653)) (lf 16040452267) (lf 12544200349672429731860) (lf 132507124990160)) (node (node (lf 1543675923) (lf 117658213859356) (lf 1543675923) (lf 1543675923)) (lf 16711606441) (lf 1794139) (lf 17114816699)) (node (node (lf 10404369013426501148690) (lf 12482797626) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 17114325151) (lf 53332555735073) (lf 3490067)) (node (node (lf 29139809902597) (lf 138552827412566) (lf 29139809902597) (lf 29139809902597)) (lf 12175328519692063703106) (lf 1925227) (lf 3244363))) (node (node (node (lf 40133852274697) (lf 13422878792) (lf 40133852274697) (lf 40133852274697)) (lf 16174686383) (lf 122610110881943) (lf 2056439)) (node (node (lf 29139004465157) (lf 116559507521576) (lf 29139004465157) (lf 29139004465157)) (lf 9224227824150619963546) (lf 51133398294557) (lf 8523604031)) (node (node (lf 6375612447) (lf 14227767363) (lf 6375612447) (lf 6375612447)) (lf 680003) (lf 6778806307) (lf 3277089)) (node (node (lf 88859811120685952352403462) (lf 138554572243056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 100344827939109294114897932) (lf 62129722466349) (lf 3359067))) (node (node (node (lf 95118293082253) (lf 16912449543) (lf 95118293082253) (lf 95118293082253)) (lf 3959873587) (lf 66526426882121) (lf 7986798647)) (node (node (lf 30238650343447) (lf 125355869110316) (lf 30238650343447) (lf 30238650343447)) (lf 12685107357) (lf 139103322218709) (lf 8389599345)) (node (node (lf 53328528793625) (lf 13893173320) (lf 53328528793625) (lf 53328528793625)) (lf 117111747322053) (lf 15839568068) (lf 3522861)) (node (lf 32438613270563) (lf 1695943) (lf 139104396091565) (lf 3457383))) (node (node (node (lf 3288473613) (lf 125354526933016) (lf 3288473613) (lf 3288473613)) (lf 103366241173652) (lf 119311441764505) (lf 2056315)) (node (node (lf 10330573015638421454868) (lf 138550545711156) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 9298010295745849426076) (lf 53332690001951) (lf 3514795)) (node (node (lf 123705863905425) (lf 16107044943) (lf 123705863905425) (lf 123705863905425)) (lf 1646665) (lf 57731273498665) (lf 3359035)) (node (lf 846773498580123788) (lf 1728595) (lf 132507192090799) (lf 3424633)))) (node (node (node (node (lf 73735) (lf 11274616839) (lf 73735) (lf 73735)) (lf 1450033) (lf 990910679573217476) (lf 132506990543024)) (node (node (lf 1220629) (lf 131951865233436) (lf 1220629) (lf 1220629)) (lf 2039989) (lf 104576584825608357357961242) (lf 8389615677)) (node (node (lf 119859250970779) (lf 116560715481146) (lf 119859250970779) (lf 119859250970779)) (lf 140200551833759) (lf 123710025212065) (lf 3375385)) (node (node (lf 55528357404677) (lf 131956428636256) (lf 55528357404677) (lf 55528357404677)) (lf 1925325) (lf 15906726059) (lf 3244369))) (node (node (node (lf 79791760605864921497911300) (lf 14228185172) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16174686381) (lf 9076798002144061571222) (lf 2056371)) (node (node (lf 99516339658901) (lf 126455112319016) (lf 99516339658901) (lf 99516339658901)) (lf 33539064504349) (lf 53332555767837) (lf 140203773386943)) (node (node (lf 6375858207) (lf 15033983072) (lf 6375858207) (lf 6375858207)) (lf 1728707) (lf 57731139264549) (lf 3227943)) (node (lf 1384489) (lf 14027432077) (lf 68726792233005) (lf 3318163))) (node (node (node (lf 112161730035853) (lf 85772107743256) (lf 112161730035853) (lf 112161730035853)) (lf 3959840787) (lf 66526963769429) (lf 16712130775)) (node (node (lf 47832446984211) (lf 139649520484396) (lf 47832446984211) (lf 47832446984211)) (lf 139100906021037) (lf 139103322218653) (lf 3162371)) (node (node (lf 10625756950164884652048) (lf 125357748158536) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 954875284611965122) (lf 108203214782563847118798886) (lf 3375413)) (node (lf 102816082665643) (lf 62128917192777) (lf 139104127393965) (lf 3244399))) (node (node (node (lf 3288604689) (lf 138548666662936) (lf 3288604689) (lf 3288604689)) (lf 11437260579116744491030) (lf 136903762043081) (lf 8389615675)) (node (node (lf 10268893321) (lf 13087719478) (lf 10268893321) (lf 10268893321)) (lf 69823216705591) (lf 123710025195735) (lf 3227913)) (node (node (lf 2617548835) (lf 123159530176596) (lf 2617548835) (lf 2617548835)) (lf 48933166948361) (lf 66527500754985) (lf 3211583)) (node (lf 1433647) (lf 6107619411) (lf 140203773485287) (lf 3539321)))) (node (node (node (node (lf 1122439) (lf 12080701492) (lf 1122439) (lf 1122439)) (lf 62125695672361) (lf 990910679573102740) (lf 974899)) (node (node (lf 46731190509587) (lf 94569274638376) (lf 46731190509587) (lf 46731190509587)) (lf 1116992775226982552) (lf 14832853147) (lf 14020088513050138345532)) (node (node (lf 85837127663781805736230924) (lf 126456320278586) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1564833) (lf 123709890896033) (lf 3522841)) (node (node (lf 30239321546787) (lf 131956697071716) (lf 30239321546787) (lf 30239321546787)) (lf 1925339) (lf 62129722712165) (lf 3424597))) (node (node (node (lf 756688309946753158) (lf 15033491552) (lf 756688309946753158) (lf 756688309946753158)) (lf 132503030800529) (lf 1777753) (lf 8523817079)) (node (node (lf 98966516727957) (lf 139649252048936) (lf 98966516727957) (lf 98966516727957)) (lf 68723570860061) (lf 68725718556701) (lf 1148555359906676926)) (node (node (lf 14966579355) (lf 15436636262) (lf 14966579355) (lf 14966579355)) (lf 46734143692805) (lf 13134550210374361710628) (lf 3408169)) (node (lf 10920688686960707141640) (lf 15906611405) (lf 132507057873069) (lf 3375461))) (node (node (node (lf 1302673) (lf 102264782405656) (lf 1302673) (lf 1302673)) (lf 102266796671155) (lf 66526426865689) (lf 17114783927)) (node (node (lf 118208171548823) (lf 13087703092) (lf 118208171548823) (lf 118208171548823)) (lf 16980091061) (lf 9298167940976811344076) (lf 3252619)) (node (node (lf 10805829785) (lf 138551887888456) (lf 10805829785) (lf 10805829785)) (lf 56630687899719) (lf 135255904018598) (lf 3506485)) (node (lf 128655344124075) (lf 132506252353741) (lf 9298240007367613317292) (lf 3457393))) (node (node (node (lf 11879456909) (lf 98966515908636) (lf 11879456909) (lf 11879456909)) (lf 11437512784544503480342) (lf 123709622493337) (lf 8255266875)) (node (node (lf 14563877001) (lf 117659958689846) (lf 14563877001) (lf 14563877001)) (lf 12819325111) (lf 140202833862815) (lf 3162383)) (node (node (lf 24741763391523) (lf 136353669906516) (lf 24741763391523) (lf 24741763391523)) (lf 99135754527527676485877768) (lf 62129454227497) (lf 3178821)) (node (lf 3154468903) (lf 14698586323) (lf 9372022478413690945710) (lf 3391869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26de2bd856b134d 0x26dc4ce8571133d 0x109c315827a936f 0x245c19e840c9373) (w 0xc9a4ddc913123a 0xe824dec2e102d6 0x1d624dfc68b0d1a 0x270e3f689c19002)) (q (w 0x1ffc4e2c8010fd9 0x437286e2938f 0x2726375875a8dc7 0x1a8a4e5c39f09c9) (w 0x133c35049cd85be 0x1b743f4878e939f 0xd0c4e8c001071e 0x27562e3854693a7))) (q (q (w 0x15124ebc8010f39 0x31c13d49d98772 0x2776123826693b7 0x1a8a200c4010879) (w 0x1f843e249df8566 0x14f44f1c75d13c3 0x1b7636f86dc93cb 0x41c37e86df8002)) (q (w 0x13608f811b009a 0x16c36d87fb0e01 0x24a400149e78002 0x202c3b149e9905e) (w 0x27b640587ca93d7 0x69c29e85570f7e 0x27be327852b031a 0x14924f8c9eb0fd5)))) (q (q (q (w 0x20043ff49f387d2 0x27d612482668fff 0x200a4fbc6ef0f45 0x1a7c13389f99392) (w 0x64413249fb8492 0x27fe2e5854693fb 0x1d8433586f10fed 0x58c0b980689403)) (q (w 0x28160ca82649407 0x13c0464a078586 0x282e0c482649413 0x1b9602d86e50e11) (w 0x13c0fa47098f0a 0x155c314827c941b 0x1fe43794a0f8c9e 0x1bce02d80370dfe))) (q (q (w 0x254a508c7e30c59 0x27dc3af4a13888a 0x285e4008718942b 0x286e0788a198eb2) (w 0x1d8250ec3fd0865 0x114c4a94a1f8de2 0x135426383a09443 0x7d404086169447)) (q (w 0x155a512c5cb0472 0x16743514a27834e 0x28ae1aa85449453 0x1d9a0d8c1b10ac5) (w 0xff421b47678fe2 0x28be4f687ea945b 0x2022518c7f10fdd 0x1bc43b648099016))))) (q (q (q (q (w 0x28ce1fe84388edb 0x1a8a3ddc7bd0f75 0x136c3524a358d06 0x28e632a866c946f) (w 0xe3c38087fb0f19 0x202c38b4a3b80b6 0x4fc08a4a3d8ec6 0x29064f5873c947f)) (q (w 0x8f430a4a4384fa 0x291e0b888b2948b 0xa524c1710a51 0x1f0a525c911104a) (w 0xf8c29447c38fe2 0x20dc4b18068949b 0x22a440c800292c7 0x29462ea8546949f))) (q (q (w 0x1532529c9d70fd9 0xd4c2a5454d86a2 0x1d163fd874494ab 0x19aa52bc7ed0cd5) (w 0x1fc43a54a5994a6 0x21344a3800294b7 0x21244a18002928f 0x296e52d875a94bb)) (q (w 0x1052390c7fb0e41 0x158a52fc4b708ae 0x197421b4a6186ce 0x29961f1861694c7) (w 0x1042533c5cb046e 0x5c40804a6987e2 0xe241d8835a94d7 0xffc20c4a6d8716)))) (q (q (q (w 0x29c62e786a294df 0xab2539c3330a95 0x296452f4a75860a 0x20043e04a5988ae) (w 0x206c462800294bf 0x8ae115806894ef 0x1d324e2c9c50f81 0x1bc4394474d8fc2)) (q (w 0x29e6376875c8e53 0x29ee3e287e10f41 0x14fa181c30300d1 0xcd41c44a7d93c6) (w 0x197c35d4a7f8666 0x15ac29f4a818616 0x91c1344a838a56 0x2a1e50f8268950b))) (q (q (w 0x2a2640888630005 0xab2402c7e11009 0x195c1b64a8b8c5e 0x29cc0014a8d8caa) (w 0x237e46f800294e7 0x2a3e1b386610871 0x1a82548c6ed0fe5 0x17c435d4a938d06)) (q (w 0x2a5e2fa8068952b 0x2a661dd83b90d41 0x1aa254dc4a70d41 0x2a7e1748a9d8b9e) (w 0xd4c2a7c5c70a9d 0x2a8e329866c9543 0x9aa552c4fb0875 0x20dc0014aa7942a)))))) (q (q (q (q (q (w 0x2aa650a8410906f 0x2aae186830f00d1 0xa556c83f0005 0x12142944aaf902a) (w 0x207c46f4ab187c6 0x2abe4438aae91bf 0x1a9241bc931106d 0xe82498c4db05ca)) (q (w 0x2ad63428ab38d0e 0x2ade41f89370005 0xc0a55cc2d90d49 0x59c08043038602) (w 0x136c1fe841882cf 0x23dc0014abb8172 0x2afe31a8436957b 0x1af2560c11100d1))) (q (q (w 0xa561c4fb0cba 0x1bbc393492d925a 0x1c9e27f86bc8ddf 0xe3a188c3110555) (w 0x16742a2478d8f1a 0xc460eb8310958b 0x59a563c2471145 0xbdc13d4167890a)) (q (w 0x1fc43cf4ac98c96 0x8b430a479f9006 0x6444d04acb8bea 0x278c13248ed91da) (w 0x2b3e33e82a2959b 0x1174133862b0821 0xfc42134ad1815a 0x16f42e68ab295a7)))) (q (q (q (w 0x1b6a559c6a90d4a 0x14ac29e4ad58ff6 0x1b643c5838e95af 0x1e2e1f380688db3) (w 0x2b66120822f00d1 0x2b7627e8adb8c2e 0x1a254ac6831529 0x13e435c422d845a)) (q (w 0x2b862de860e95bf 0x2b6418784ff0d81 0x2b8e2f8865b0c2a 0x127c32f80e3028d) (w 0x58c18785250d7a 0x13ec1b440e389f2 0x196c4df855d0d72 0xb7c35241478be2))) (q (q (w 0x2b9e16f8a3495cb 0x1de638287d90ef1 0x76409f85fb0d7d 0x18cc32d82ab055a) (w 0x127c08a4ae98d1e 0x2bb6161826495d7 0x2bbe12e82ff0559 0x9b2578c80b0f4d)) (q (w 0x270c1324af3815a 0x1a8c1dc8ab495eb 0x15e40e14ab39566 0x69c0e04ab5834e) (w 0x9f257cc56f15ef 0x9e257dc0190036 0x298257ec64f034e 0xf5c1bf4a618caa))))) (q (q (q (q (w 0x9245054aff8b16 0x188429e4b01856a 0x200c3e28b038d3e 0x1d6c3ae86eb0dda) (w 0x15262e585488dd7 0x1fd438ec7bd0e39 0x253442a8002960b 0x68c1798278960f)) (q (w 0x2c2e02881f49613 0x1aa2586c18b038d 0x8f430b4b0f8bae 0x2c4e3418b069623) (w 0x116c58ac5750cd5 0x2b42084b178c82 0x2c6e17186a89633 0x117458ec03301e9))) (q (q (w 0x2c86241866c963f 0x1aa2591c1531639 0xcf420a4b2585ca 0x2ca623b866c964f) (w 0x1042595c455164d 0x2caa596c53f0c4e 0x2cc60598b2f896e 0x2cce19e857d0a85)) (q (w 0x7d2286c50d01dd 0x14ac29d4b358782 0x2ce652f873e966f 0x2cb250bca170f39) (w 0xe3a59dc79d0f82 0x29ec208478f8f1e 0x19ac30d861d0a7e 0x1ba659d86e90fda)))) (q (q (q (w 0x103a59dc0a71645 0xfc459ec66b14a6 0xecc3544b3f8c86 0x27c43354b41876a) (w 0x1bb637687409687 0x45a548ca910e81 0x3f420e4b45827e 0x19aa5a3c635082e)) (q (w 0x278c1354af595ea 0x2d2e29585549693 0x3d25a6c6171361 0x6441318b4f9432) (w 0x1c0402d42638492 0x1bc6378871e96a3 0x1f12591c4631645 0x89c03447c5900a))) (q (q (w 0xd7c2ac4805846a 0x34c328827a96a7 0x1a7c3cf840e96ab 0x1d0653c87408f3f) (w 0x9a453cc62b081d 0x2b1619c8ac496af 0x27d259bc33d166d 0x64454249f58572)) (q (w 0x33c06589e696b3 0x2d761238aec96b7 0x103a5afc623081d 0x14cc4e84b61896a) (w 0x1f1429e4b638a62 0x2d9631286290d3e 0x7d25b3c0ad01e9 0x18e41374b698b86))))))) (q (q (q (q (q (q (w 0x2db6318841696d7 0x99a5b7c24704f9 0x14f25b8c0f51432 0x14ac2b78af91672) (w 0x2dd60ee82b096e7 0x2dde0c8857f038d 0x2de622c80ad16e1 0x2dee1338a1901d9)) (q (w 0x2dc23c9c793071d 0xf040294b7d814a 0x99c50a840e96ff 0x2e0e4f6873c9703) (w 0x3e604180f9007d 0x1a7c367859d1699 0x17343504b4d8cee 0x1aea5c3c62f170b))) (q (q (w 0x1572140c6370502 0x10325c4c65b0be2 0x1fa437b4a5394a6 0x2e2e06980f08def) (w 0x1b5e3fc86d70001 0x13ae1fb84eb0849 0x2e3612482b904d5 0xe325c7c59903b9)) (q (w 0x2d9c20a80270672 0x20043de87190f46 0x52405687590ebe 0x197c3934b918a4e) (w 0x228c03483030d1e 0xf4c40c88a5117e 0x183c11e8241045e 0x24444df4b938c2e)))) (q (q (q (w 0x151c4814b958d1e 0x20940344b978cbe 0x17d4182830f1733 0x2e545cb86b90d7a) (w 0x243414488be972b 0xfa41ef8515172a 0x22e25c9cb93079a 0x1b0c5c989070512)) (q (w 0x6243cf859d0b5a 0x18943158247032a 0x129c133826d13ea 0x2b6c4c545ad8586) (w 0x145427d84ff1076 0x15dc4584adb87a2 0x185c571823d1312 0x26225c9c9651076))) (q (q (w 0xda44a985751712 0x20ec4b28b9307c6 0x17c435c4965926a 0x8419a836b137e) (w 0xf7c28e84370866 0x2e4e32e83cd07c6 0x22d44ab85791339 0x280c29384710a8a)) (q (w 0x84012843c972b 0x8bc1e985f1172a 0x2e4c30b860f047a 0x2e424b2c9650cba) (w 0x15125c8c45f08e2 0x25944cf8b938672 0x2e424b2c33915b6 0x147421b4adb87c6))))) (q (q (q (q (w 0x8f433080c70c2e 0xde445f89ab01e2 0x2b6c4b0858d0aea 0x19ac1f784150e32) (w 0x1d6440087ed0c3a 0x1e8c20783f11322 0x129c056875f0f7a 0x145456e437988be)) (q (w 0x21544d8899106f2 0x16742d9896512e6 0x19ac34f86cf0d86 0xfbc30e862307e2) (w 0x200c3d18415081e 0x20043f887bd0fda 0x16b43ac875b0ebe 0x2b422f82c3094e))) (q (q (w 0x187c30e8b808a3b 0x2b641d9861692cb 0x1406280850509be 0x17c445985771329) (w 0x26ae30b860f047a 0x26541f38b1712a9 0xc3418785f100d2 0xecc4df86bd0d72)) (q (w 0x167432e85011356 0x188c1f8869f130a 0x200c3d1866b081e 0x20043f887bd0fda) (w 0x1a4c3ac875b0ebe 0x25a441f89370806 0x140625386c31336 0x62448082891165)))) (q (q (q (w 0x1404133826d048e 0x259436886cf132e 0x2b428e84a70586 0xe54271450188be) (w 0x17c42af44e389ce 0x17d430844e78cb6 0xa49bc0690a3b 0xe6c26f49ab926a)) (q (w 0xfc42144adb8726 0x2e563688ab695bb 0x2e5e1e983cd0c29 0x272a5cdc5bb0a8d) (w 0x116c59f49cb872e 0x15d426388570166 0x197443883a110d6 0x1afc35e85f10bda))) (q (q (w 0x204443289bf1556 0xf7c28a829910c6 0x129c1e683e907c6 0xefc07183a0973b) (w 0x8f435e865d0c2e 0x26fc26a82ee81c7 0xc9c0718b9f8d1e 0x17d42f68a0300d2)) (q (w 0x18bc35f40e3847a 0x38e07186bf8d82 0x38c27f8acb00d1 0xefc2f683a081c7) (w 0x1b0624c86170c2a 0xbba565c86710c6 0x131c24f863316ea 0xefc4df83a10d7a)))))) (q (q (q (q (q (w 0xc9c35f85ed0c2e 0x984071806102e6 0x2044431823d03c2 0x2cc2d640e390ce) (w 0x131c3be88570ec2 0x17b434f83a1100e 0x185c30a859d077e 0x280c33b8527087e)) (q (w 0x38c182830d10be 0x218c40888671596 0x8f416184a70d26 0x2e542808299173a) (w 0xbbe367897081c7 0x13ec27f883b00d1 0x10fc222852707a2 0x2dd657887ea9597))) (q (q (w 0x21ca5cec6cf120d 0x38c28082990d9e 0x2e8655586bc81c7 0x8aa5d1c6cf1315) (w 0x2cc42b422b8476 0x15dc26a8b3f0477 0x17c42f688710742 0x2b641938b9f0d76)) (q (w 0x21ac22286cf10e6 0x145c27d849909fe 0x784253869304c2 0x2e7e433881110c6) (w 0x1a7c2d9854510dd 0x2c043ad87f11006 0x26fc42f83b9077e 0x2e7c35e866f0d1e)))) (q (q (q (w 0x218c42c88670616 0x2e5428082c3094e 0x2e7e145865f01c6 0x2e9600f80250715) (w 0x121429384ff15b2 0x16344174ba782e2 0x13fc35f4ba99032 0x2ea45d5cad91556)) (q (w 0x2eb630a8241174e 0x149c2c68485129d 0x5c45d683d1115a 0x2ebe55586be975b) (w 0xfa41f185151752 0x25625d6cbad079a 0x22da5d8c8ab0aee 0x2ed62c68bb3962e))) (q (q (w 0x2ede19983350705 0x185c24c83bf0742 0xf8c2428ba70a4e 0x17b42f88bb51762) (w 0x2ed60b88bad07a6 0x219443883e315c5 0x2044433858d0aee 0x19dc488486790b2)) (q (w 0xe84193869f059e 0x1adc2ce83bf09ca 0x2e9c29386170932 0x129c34983e3090a) (w 0x2ee62f683d302e2 0x2ec42c68575116d 0x1fc44018bb91763 0x2eb45da85f10fde))))) (q (q (q (q (w 0x21ea433c40310ce 0xe825d6c8a91446 0xb3c156811309aa 0x23dc44083050d1e) (w 0x282c5ae88f3048a 0xb0c5d681891602 0x99c0c48ac6976b 0xb0c5da80b304da)) (q (w 0x2ece5d988aa958f 0x2c5c33586451209 0x19745524bb588b6 0x10fc22280c712a6) (w 0x69c1b5866b04fa 0x25644948645048e 0x2ecc5da882f11f2 0x202c40087630fda))) (q (q (w 0x17b456387570eb2 0x18d435c4aa587a6 0x254c32e84fb0866 0xdac335843f088a) (w 0x20bc47c89290c8a 0x282a4a7cbb5129e 0x22ac47c8ac7848e 0xfa428a8bae9767)) (q (w 0x16ec5dac60f175f 0x22b440c8bad116a 0x2eee1618a0b140e 0xc1430785150d7d) (w 0x92434f88f30b3a 0x129c5dd8625048e 0x116c2d680b30586 0x1df440187611766)))) (q (q (q (w 0x253c3f787f70fe2 0x16b61618867154a 0xf3c57183df028d 0x157c5c48023066a) (w 0x2b8a0a3c5f10cb6 0x15924a7c5f1175e 0x22d2552c023004a 0x9925d7c1950312)) (q (w 0x16b25d9cb650dd6 0xf3c5c445ad828e 0x196c2f88aa5129e 0x1afc1788afc954b) (w 0xf4447d88ad12da 0x2bdc438496d87a6 0x85c5d3885910ba 0x2ee414f4af787c6))) (q (q (w 0x25b41f18af70c2a 0x1cc10c870892db 0xcb41e383610266 0x156c13e81c10386) (w 0x111457d81a715fa 0x25b257bc6450cd6 0x1fc43b1873f1006 0x1d643ad880b1002)) (q (w 0x100c13082650eae 0x2a9416188670cce 0x14040718b9f0b5a 0x1b04293496d972a) (w 0x22a45238485174e 0x142c0c488ad10b2 0xb3c44046c187c6 0x111459f83270166)))))))) (q (q (q (q (q (q (q (w 0x13ec27f88ff15b2 0x5c424283050a4e 0x217447d882311e6 0x1b044b682470492) (w 0x129c43385ad07c6 0x2e7c07185010586 0xce41c145ad972a 0x1b06212840d06ba)) (q (w 0x13a427d898b088a 0x15dc57b48a98a4e 0x1af42f0865b134e 0x121445485150d7e) (w 0x62432284a706de 0x202c3e587a70ec6 0x20043f6873f0eae 0x1d7c3de87a30eb2))) (q (q (w 0x2bd2456c2471416 0x2e824b6c58d08b6 0x149c1d983e5137e 0x22b2523c65d09f6) (w 0xecc1f289bf1556 0x291c4c583f11152 0x5c44b6895b090a 0x21cc4b889431092)) (q (w 0x1ef43d387a30d9e 0x282c3ab875f1016 0x191416184a70312 0x1b3c45c48a9848e) (w 0x2e7c2d68b9d1152 0x38e2808b9501c6 0xc1e184830700d1 0xc261dc83b30705)))) (q (q (q (w 0x16b624d84990865 0x27a2454c63f160d 0x1b3c52e48ad88b6 0x5940b884e2954b) (w 0x2ab656d8aac82cb 0x185c1df85930741 0x1e8c3604adb8c2a 0x1d7c40587bd0f4e)) (q (w 0xfc42228b5d0eae 0xa2c0c48991121a 0x8f456c88bf09fa 0x149c274849915b6) (w 0x21e40b8848507c6 0x266c4b9894d10aa 0x129c45486d10d86 0x1e9e145890c8d83))) (q (q (w 0x1e9a57bc6c30c8a 0x62457b896d048e 0x22fa3d3c6c30586 0x21e44b087a70532) (w 0xa360c6c10d86 0x208c55e47a7927e 0x25b62638ada927f 0x152a55ec3f1081d)) (q (w 0x2e5620a8af78672 0x38c28086c11549 0x189c203853e81c7 0x14063a081c0880f) (w 0xbc44ed46c184d2 0xb840ad832693b7 0x20fc4cd8aab126e 0x2e5c53383e709c6))))) (q (q (q (q (w 0x24de11b85cb0c2e 0x11c4533cabf0d79 0x291a55fc65d09f6 0x117c4c5887302ca) (w 0x25c4201843f088a 0x99a5cfc8491286 0x225c0568b91058a 0x291c0b8816b10e6)) (q (w 0x91c25384fb08e2 0x1b444cb86c31362 0x1b3c424894312e2 0x1a411383269723) (w 0x24dc5524ba19556 0x1a4c20186d10d86 0x14dc34b862c974f 0x1f8c3af826904ce))) (q (q (w 0x1e6c3d1880b0f7a 0x91c3228b3f081e 0x8d4560453787e2 0x7644de82af044e) (w 0x2bd20ecc2e1060a 0x191434bc5830322 0xa6445c47e3848e 0x76449082b90fc6)) (q (w 0x135426389bf0742 0x2cc056889710e6 0x1b444cb86c31362 0x1b3c424894312e2) (w 0x291c28f8b9083b3 0x76429b898b08e2 0x250c424899f173e 0x1a4c4d8899712e2)))) (q (q (q (w 0x1b0c36786d1094e 0x17d435f41d9974e 0x145c0b98a031556 0x188c29c869e8a3f) (w 0x1e8c335840f082a 0x1fc43de87ed1006 0x1d643ad875f1002 0x14e6123864504ce)) (q (w 0x14e2523c471148d 0x223a560c2c50166 0x184a4b6c3e312da 0x2b6a5c8c5ed0b7e) (w 0x121442b4b9f87c6 0x2e7c24c84c70a4e 0x291c4b68537015a 0x147c2538ac107c6))) (q (q (w 0x77c02781ee8a6f 0x26f4182830d1556 0x2e4429b888705c2 0x129c560823707c6) (w 0x221e11b8b968a6f 0x14dc4158a231029 0x2e442538ac1110e 0x2e0229bc23707c6)) (q (w 0x224c4b6c2c50166 0x291c4c383f11446 0x24ec421896b0a3e 0x2e9c12384a70a6e) (w 0x14de11b83e31722 0x147c293849915b5 0x2b2a4b5c23707c6 0x174032881102ca)))))) (q (q (q (q (q (w 0x24d2565c45f0806 0x147c4b5852709f6 0x10fc2228acb07c6 0x1a4c44383e30a6e) (w 0x2b0422f88788a6f 0x131c293889d02e2 0x24d636184a70932 0x25341f1823715b5)) (q (w 0x227421f8ac092d7 0x26944b584c7126a 0x129c1f188870a6e 0x265229bcba70d86) (w 0x24d62b586150be2 0x2d9c5558149064d 0xa64013803b10da 0xd7419c88b3070e))) (q (q (w 0x2b5c2aa853b0322 0x17842f889950a56 0x20fc30b86150b3a 0x8dc49a82e112d2) (w 0x20043e5871f0f82 0x1fdc3f6880b0efa 0x24d4322866b0fd6 0x1b4411b86c31336)) (q (w 0x2aac07b8a088e3f 0x127424c86bd086e 0x2cd207bc65d0936 0x59407b84df0ba2) (w 0x111422f898510da 0x20fc11b871f087e 0x266c5d3899312d2 0x138c17086d10d86)))) (q (q (q (w 0x2a5a07bc6930806 0x126419386bf02b6 0xecc1f384df1556 0x25a44cd82e101ee) (w 0x8dc29b84e3107e 0x1b44201869303b2 0x231456d40f78d86 0x9045d541659192)) (q (w 0x131c51185ed02ca 0xf8c464881b118a 0x5944b6887c82cb 0x291c46583f1088a) (w 0x232446688d30a3e 0x3dc46b88c51036 0x1b4407184a7048e 0x19aa07bc6c30d9e))) (q (q (w 0x1fb457189050ad6 0x2cc207879d1002 0x220432183f1088a 0x240c5238a2311fe) (w 0x24dc28f83e31722 0x208c47d8901046e 0x2304483890d11ee 0x1b4436786c301ee)) (q (w 0x38c25384030d26 0x5962f8861481ef 0x7664888a231105 0xb3424dc305064d) (w 0x14de178832689bf 0xd6a1cdc39b0005 0x2edc56d435b8666 0x190c32288fe8e3f))))) (q (q (q (q (w 0x127424f82ac8f83 0x232e1238afc8f97 0x233a47dcb930829 0x18dc15449118322) (w 0xd9c5c442a9855e 0x1c163ec8704855f 0x1de617e877900b5 0x13923ecc21b0446)) (q (w 0x10ea1c8c3910732 0x1c9a1ccc4350c62 0x1cb221ac68f15d2 0x10ee02d86ff0ff2) (w 0x2ab249ac5f10c21 0x25a620186930da2 0xab43198b8f0d75 0x8bc56c81110552))) (q (q (w 0x25ae3478305059e 0x2e824b6c4070819 0xc141668435886a 0x72c3b782a29337) (w 0x16fc3084a099016 0x1e8c47d4a978bda 0x1d7c2e588fb8f7a 0x2b2e1828b06955b)) (q (w 0x266c4d84ae3937a 0x8dc11382351092 0x1afa571c16b15c6 0xf4c1e88973060a) (w 0xae43f14ae395c6 0x288c0ec8bad1276 0x2ba608c85bf0b96 0x19ac3f58a0903e1)))) (q (q (q (w 0x22fc33b82b90b1a 0x91c322845b124a 0x28365068aaa9413 0x116c1708ae91412) (w 0x267a504c9bd05e2 0x1f8c574c04f16d2 0x22e415c8a231556 0x282449089431362)) (q (w 0x26f422d8ae305c2 0xae405685389413 0x288c0ec893b10c6 0x46425385bf0b96) (w 0x288c506894c90c7 0x145430b494d85c2 0x2b415c826706f2 0xde61238879124a))) (q (q (w 0xde455583e91721 0xde64de8863129a 0x2b4555853915d1 0x21cc4d882b91446) (w 0xa641bc89211286 0x116c57184a71412 0x288a1bcc2e1137a 0x20ac4248855152e)) (q (w 0x164c2a3437986f2 0x13fc3f186bf133e 0x2e8415c8a231556 0x21244a189b11172) (w 0x8dc11882351242 0x2b8c170816b06f2 0xfa4555437988b6 0x288c11b8b91137a))))))) (q (q (q (q (q (q (w 0x208c483890d0a73 0x14e44b0486391ee 0xde4417892912b6 0x271c34f437990c6) (w 0xde444389708a73 0x99c55689a486f3 0x227416280b31582 0xab2431c45b048e)) (q (w 0x1af431987cb022a 0x1a3c193851702c6 0xb342538863060a 0x75c31982aa910f) (w 0xc9c28b8a030d7a 0x21244d883050d1e 0x147c24d48f7859a 0x23dc443882f12c2))) (q (q (w 0xb3434984030722 0x26c4501899a910f 0x8dc11382351092 0x1a4c2018391110e) (w 0xb1415c8882910f 0x188c33b89ba9107 0x2004401879d0d3e 0x1fbe3f787ed0fe2)) (q (w 0x2c5c2c0894f1339 0x16742e587ef0cd6 0x23de22d84a70806 0x247c494c7ed162d) (w 0x99c3ac81471002 0x25c612381d90166 0xd7c0e2807906fd 0x9f402d80db0062)))) (q (q (q (w 0x1c0438882f305ea 0x22543fd8afd034e 0x60400081470db6 0x215c14c886710f6) (w 0x28405688851116 0x99413380b50166 0x1d0c3b0878915f6 0x202c3be87bd0ec6)) (q (w 0x19143f587f70fea 0x1d7a03cc45b048e 0x253c133899d11f6 0x2c5c55785810166) (w 0x129c47b80790cd6 0x25c422d82470c8a 0x100c4e583911106 0x24a442240798d26))) (q (q (w 0x99c3ac81471002 0x218c03c88150166 0x27a44418247094e 0x2b1420a4079910e) (w 0x1ef440187a30d3e 0x267c3ad875f0fe2 0x116c0598ac104ce 0x24844ad88970cee)) (q (w 0x91c443888300f2 0x253c4824079894e 0x1d6440087ed162e 0x23cc124882304ce) (w 0x8dc16280b309be 0x241c48688810a3e 0xe4403c88f91046 0x1a4c36786c306f2))))) (q (q (q (q (w 0x1e64b480f70806 0xde6167896b0935 0x206c1bc86c311ad 0x25a446988c902d6) (w 0x19aa1bfc0e300f2 0x233c3f7849b8b02 0x2ed4463859d0b76 0xae436188d70bda)) (q (w 0x100c469837f1186 0x2304322881b094e 0x288c07b88c708b6 0x38c03c88c9118a) (w 0x23421bfc6cf12d2 0x1d640a388011252 0x1b3c13388d711a6 0x21f416280b30d86))) (q (q (w 0x2304463824706fe 0x38c07b896900f2 0x3de0c8899e80f3 0x15920a3c2371615) (w 0x644437437f8be2 0x16640f9451f90b2 0x159602783e90c26 0x24840ec83070b7e)) (q (w 0xb8408c8915104a 0x172c0f841d985fe 0x9940e580ad0a3e 0x1dbc3b082a313ea) (w 0x1ff4403880b0efa 0x1c0615c86770492 0xb844a68565060d 0x16744b9830b10aa)))) (q (q (q (w 0xa2c380869f0d86 0xa2418582f1094e 0x76415c867705c2 0x159636189b083b3) (w 0x26f4367830b03b2 0x1c0648a8b9883b3 0xc1a3acc6c310a9 0x1d8e185875905de)) (q (w 0x1c9e32f89bf0e4d 0x26c23f7c68f0d75 0x1a44a186c30e4e 0x1354393c6cf1092) (w 0x89c11a876305de 0x1e44b481d9046e 0xbbe2fa861283b3 0x28022b2c6cf0ac9))) (q (q (w 0x116c2c689f512ca 0x249444e89610166 0x2d323fec883117e 0x27d43ad87f11006) (w 0x249418380ad07d2 0x1b0c2b2885510f2 0xbfc44182ff0616 0x100c1c884e3094e)) (q (w 0x197c141475b8d26 0x1fc6010802310aa 0x75c1df83c103e5 0x1f2c3f88a0309ca) (w 0x138c166825d064e 0x1a5c4d247cb8722 0x2b4124893712ca 0x249445f87fd08be)))))) (q (q (q (q (q (w 0x142c25388790aca 0x1b0c349840309c6 0x29e413346979106 0x20043b0879d0ffb) (w 0x1d863fb87ed0efa 0x1e7624e84990d79 0x21aa40ac7610cd5 0x111422f852709f6)) (q (w 0xe4456d4825887e 0x100c27283b30726 0xfc44c548638d26 0x1e8c4ad840f148e) (w 0x1d7c33587bd0b1a 0x2b413389650ec2 0x21cc45c88490492 0xecc41288631242))) (q (q (w 0x197c3ce84e50726 0x138c25382890d2e 0x1f2c44186cf0722 0x100c145875b0d86) (w 0xc8c0f943938d26 0xefc1e08a03041e 0x1e7431b84e50fe2 0x1a5c32f86bf0d7a)) (q (w 0x1f2c1c985170512 0x138c145875b0d86 0xe4e34984030722 0x1b3c2b288490869) (w 0x89c11a87630722 0x100c2718393046e 0xe4c19282cd0d26 0x160c2a2899e864b)))) (q (q (q (w 0xefc4b287610cd6 0x1c9c22f80ad0772 0x220c36788731172 0x8d41458763064a) (w 0xe4c11b8231044e 0x1a4c0ec84e30722 0x29dc03c84a70806 0x1b74391407981c6)) (q (w 0xaaa071c10d0002 0x8a403441d98d22 0x202c50842398472 0xe4630686be864b) (w 0x19aa1c9c0c30251 0x18a429e43c18b1a 0x138e405876e886b 0x15963f989e10a85))) (q (q (w 0x1a462c18589133d 0x234bc1a70385 0x34c48c46db8db6 0x1c8e069827c8dbb) (w 0x1c460008ad50e21 0x1c4c382c70500b5 0xfc406984268e4f 0x1d8e27d85228eb7)) (q (w 0x155a3b7c93b0005 0x1f2e2f287a38a56 0x2e3a07cc01f01f1 0xcd41b54825841e) (w 0x17fe1e985fe86d7 0xdb21b4c33506d1 0xf44283436d866a 0xf461e885088a0f))))) (q (q (q (q (w 0xd62284c3d30bf9 0x8c0da43598666 0xf4e1e985fa836b 0x392070c02101c1) (w 0xf341f540e58042 0xf361e683ec87d7 0xd5a01fc01f007d 0xcd454643578666)) (q (w 0x36e00c80da87db 0xf6206ec01901b9 0x741b043c5878a 0xd8e00e836286c3) (w 0xd21b2c01d06c9 0x5c01b4035802e 0xd2e195834a806f 0x13c21ecc3c909e5))) (q (q (w 0xf2427a44f18792 0x13ce1e585e88793 0x179a1a6c32b0699 0xcbc1fd44f58796) (w 0x6b600d81ac87f7 0x6ba0d5c01b0355 0x93c56441af8036 0xc4612e83108bcf)) (q (w 0xa022f4c56b15ad 0x5c455842818c66 0x17f611b84de8bf7 0x1bca3adc4470eb5) (w 0x15bc4f746f3802e 0x219e53f8a6c90c7 0x2cfa43ec3331565 0x115459d4887888a)))) (q (q (q (w 0x23061988b629117 0x1c7a461c01916b5 0x17f41bc471f972e 0x6370800086f3) (w 0x16a009c6e70025 0x1bfc02d45fd8e06 0x16e383805a8dc3 0x25203dc70b00f5)) (q (w 0x1c3404a46e78e1e 0x4e63958138812b 0x5f237fc73102f9 0x1e441c7417d8e66) (w 0xebe3ca83ae871f 0x125a1fdc79907f5 0x1f9431644978f5e 0x18b63f3862c8e07))) (q (q (w 0x1bfa04ac80b0129 0x202c24b46ff9016 0x1c1e3f087ce892f 0x1e22385c7e10fbd) (w 0x1ef43d5470d8f7a 0x1b9e3de86e68e1f 0x4a395c8010ee1 0x200438140139002)) (q (w 0x1cc63be874e8e07 0x5f2399c77d0e85 0x1fe43d8417d8efa 0x1b863fc86e08e87) (w 0x1f4a37dc7fb0df5 0x1fec36d474f8ff6 0x1dc63fd878c8db7 0x1cda3bec7e90f05))))))))) (q (q (q (q (q (q (q (q (w 0x1fa41fd47378fd2 0x63db800087f7 0xe3a02dc7b700b5 0x1dec38a438f8f6e) (w 0x1cee3bd873a8e2b 0xa3aac77b0ea9 0xcdc00143338666 0xe761ce8002866f)) (q (w 0xa194c3290005 0x209c0014335866a 0x1e0e49580028ef7 0xe82001c94b0005) (w 0xcb41b043a19056 0xd8e196836286c3 0xd821b2c32d06c9 0xf1c1b14361878e))) (q (q (w 0xd961e3836486c7 0xdaa3c4c8331259 0xf3c1b4436b879e 0xdb61e7836c86d3) (w 0xca21e7c3cf07d9 0x9419a43299052 0xfb600a877a866b 0xe823bdc8310f05)) (q (w 0x210c3b743a19066 0x1e0e42287a68edf 0xa3c6c83b1355 0x19443ad400390a2) (w 0x1e4633181b08eb7 0x10723cac78900d1 0x91c13c47998666 0x1eae123827a8f4f)))) (q (q (q (w 0x1ebe43d81911125 0x106a3d8c6390839 0x44415447b78c6a 0x22e23dec30300d2) (w 0xc923e7c8b50b4e 0x18cc54547d38a5e 0x1f8629683248fbf 0xb3411382350f79)) (q (w 0x1ef63478a74846b 0x10723f2c68f0555 0x1b7a3f3c3bf0776 0x2323f4c24b049a) (w 0xdaa3fcc03907ce 0x10de1cc84370cc2 0x1fee232846110c9 0x1fec436846712a9))) (q (q (w 0x113c233886a8ff7 0x200451088649003 0x23e4233885c9003 0x209e4e087649017) (w 0x20ae12387ab04ce 0x20ce55b84651511 0x2a24462c4530f19 0x232611b8326918f)) (q (w 0x392468c6350831 0x160c45940e5827a 0x1864151413d9326 0x93c0d181cd04f2) (w 0x22ce32582788c33 0xd5a46bc18d038d 0x23de2a585470776 0xd961e3870906c9))))) (q (q (q (q (w 0x1c260cf817f0385 0x179a47dc33f0829 0x230a482c0f1147a 0x7344f34915833e) (w 0x18661798618924b 0x4a48ac1a31229 0x11419f802b0316 0x245413c40138162)) (q (w 0xbdc325824f0bce 0x24a63a481d2867f 0x149455b492b8002 0x24de0568266925b) (w 0x9ba49dc4730cd9 0xfd420749438c6e 0x87402181e89297 0xfd40658094929b))) (q (q (w 0x259601481c2929f 0x25a60e785330dfd 0x3d4077802d1185 0xcc2c581c692d7) (w 0xb40aa80f492e3 0x266e413826892e7 0x24ea4d5c2e31539 0xcf4596493b8cae)) (q (w 0x143420749b18b0a 0x68c1b2450d8eb6 0x2c7c0e18aff029e 0x11644b980330b16) (w 0x1d7438e870d0dda 0x2ad405682690ebe 0x9a43ae86ed0066 0x14ac2ac4365815a)))) (q (q (q (w 0x1c744fb850c9377 0x11643ab875f15e2 0x26ea286c0d307e2 0x26ee32781a70ade) (w 0x26f62fe877d06c5 0xbcc0d38033005a 0x9f421480f105ea 0x27ac578871d16aa)) (q (w 0x194412787570ebe 0x1d0c39649bf81a6 0xb4097815707b2 0x3c4077875b0922) (w 0x275c38e870f081e 0xfc422387650ed6 0xcdc31d472d81a6 0x12a425987928e87))) (q (q (w 0x272e19e853e938f 0x8462ae82110369 0x103a4f7c3390a7d 0x282622c80a7096e) (w 0x2822506caf10e2d 0x195c5944a1193ae 0x288e2c983d29443 0x14f2523c0c701e1)) (q (w 0x275c5954a6d831a 0x297c3c34a758e32 0x222a1bec37d0a7e 0x1e1e05384b714ea) (w 0x29d6295856f0a79 0x282253cc7070eb9 0x5c0784a09942a 0x294453b4a7f8032)))))) (q (q (q (q (q (w 0x24460c4891094a3 0x26c2545c5cf14b9 0xa3449f4a8d88ba 0x41c06486e6952f) (w 0x1e4c36f86e507ea 0x73c0e681d10f1e 0xa0a064c0ad0492 0x11406446e7818e)) (q (w 0x25340f481e70092 0x2bcc3ae874d0ebe 0x41c15340c98312 0x9a43158b188e9b) (w 0x1f243e38a1f13ee 0xbac3524aad8a7e 0xfcc254840e85d7 0x167c296853c9567))) (q (q (w 0x2b0639b81ae8b3f 0x21e1c18087007d 0xd0c3b84ac58712 0xc92564c59f0a86) (w 0x55a56ac32f0662 0x1c4406e41578876 0x103a21dc3f107ea 0x1042248c3f30922)) (q (w 0x125a388c32f0656 0xfcc08484af0922 0x103c1d3841095b7 0x9543e9834c95c7) (w 0x1e4c36c86e30efe 0x60008774869b 0x15623bac5d5133d 0x93c47a47d38a66)))) (q (q (q (w 0xcc0e14ae995aa 0x70400481c495ff 0x2cd60c1853c9653 0x2cee17d82f916a1) (w 0x236259fc2f10d75 0x2c4c3524b4d8c8a 0x2d8e124893696b7 0x233e46985c7119d)) (q (w 0x2b4a5b3c3e30a49 0x173c3ba4ad38c86 0x2da62e38a5c8eeb 0x2e3e016815101e9) (w 0x71a5c9c3df0a49 0x2da43b74b97843a 0x1a825ccc6a916d3 0x16a43b84b9f8b8e))) (q (q (w 0x9ea564c59f1592 0x27fc46a4ba185ea 0x1a045718792974f 0x71a5d5c6230cfe) (w 0x14925d6c0290326 0x245413d4bb589f6 0x67c0e04bb784f2 0xa45864bb982fe)) (q (w 0x2eee5dc86df161b 0x2c622f1c5e30aa9 0x11c42914af795ee 0x29fc3888a3a977b) (w 0x2cd62978b34977f 0x103257dcafb1041 0x25425e0c32f0656 0x33c0794bc388ce))))) (q (q (q (q (w 0x1d4c1124bc5829e 0x2bf25e3c05b0ea7 0x64c5964bc9849e 0x2cb652f89d70692) (w 0x2ef25e5c2750389 0x1dec5df4bbd89f6 0x1e3c29786de977f 0x17b434586b88f1f)) (q (w 0x2f3e3138558979b 0x2e8612780cf1741 0x14ea584c24f1611 0x85c29b4bd18a5a) (w 0x8140fe81c08a6f 0x954297870297a7 0x2f5e2968a6c97ab 0x183a5ecc2f10d7d))) (q (q (w 0xbcc2fe4bdb8d6e 0x11645b04bdd85ea 0x4140a5811a97bf 0x2f8e2238abc97c3) (w 0x29a25f2c6531641 0x1c3c3b54a69888e 0xf8c241852897cf 0x14ec313840c97d3)) (q (w 0x285e50b80f097d7 0x84632a82110ac5 0xc9a5f6c5b314d9 0x2ad25f7c23705c2) (w 0x282c0c4875d0dda 0x178459f827897e3 0x2cfe32781a70aae 0x1b6a5f9c6350865)))) (q (q (q (w 0x2dca128c25104a6 0x2fd60c6821f0b56 0x34606880cd13cd 0x99a5ebc5a317ad) (w 0x3d25fbc0a5056e 0x105a051c0290146 0x1c1c3b44bf986b2 0x69c57e855b17f7)) (q (w 0x2ab60c88aac97fb 0x189c5ffcaa904d1 0x2ab60c88aad0c52 0x2b464e089d715a1) (w 0x1d6a116c23f0459 0x2ffa5f3cb5517ce 0x9a25ffc0090016 0x1e041b04c018332))) (q (q (w 0xb3c08a4c038db6 0x1512158c2b10556 0x3ba602c5c710fa 0x4ec1e84c0782a6) (w 0x2ab60568aac9813 0x302e3e4873312e1 0x1032606c74112e1 0x20aa607c53b14f6)) (q (w 0x87c4b84c11815a 0x1c8e0d387229827 0x2d6260ac70f0ebd 0x3c260bc0ad0a1a) (w 0xb2260cc27d147a 0x60c0818f0002 0x1a8a164c46d0cd9 0x12043364c1b8d0a))))))) (q (q (q (q (q (q (w 0x1a9260fc655183b 0x27f2610c6870992 0x143449b49fd848e 0x29d2611c247015a) (w 0x2945914a758322 0x183c10485fe984b 0x27b42aa4c278c2e 0x30ae26484189853)) (q (w 0xe62616c6270aa9 0x19ec51d4c2f818e 0x30c61fe84168cf7 0x19ea619c3f10849) (w 0x1be402546798cf2 0x71a370c6e10cf7 0x50c07046f98312 0xdfa0a1c4390866))) (q (q (w 0x6044614c358cb6 0x69c55a8c19031e 0x30de01982470c9e 0x2d823e5c5690f95) (w 0x9b261cc3f1015a 0x6440e04aa99552 0xcf45564c3b8afe 0x169c0c88ad6987b)) (q (w 0x10d621a826495af 0x2ddc39f89c114be 0x156261fc5a70322 0x193c0d38ab506e2) (w 0x18c6318841a9883 0x310e27d84730731 0x1bc43998bcb01e5 0x26c05586da9797)))) (q (q (q (w 0x19542b14c4581e2 0x34c1af8adc988f 0x195c0a14c498c9e 0x10a2625c3fd08da) (w 0x126438f4c4d8c56 0x20c0428be90a4e 0x120c1f1838b007e 0x3840a086bc8107)) (q (w 0x13ec21983990c6a 0x9f4314855897d3 0x1eb43d4876d0e0e 0x2fec2ac47a98c9e) (w 0x10a4315862704fa 0x34c228835f0f52 0xd7421c47a98c9e 0x27b413e8559018e))) (q (q (w 0x6e40784c4f93d6 0x68c0cf89e698a3 0xf663d983d893cf 0x91c0568a1b126d) (w 0x156a50dc44701a6 0x1fac58b4c53945e 0x315e310869e98ab 0x17a462cc9c50cd5)) (q (w 0x69c314855698b7 0x2f3c2124c5d95fa 0x1ae40a286ba979f 0x1ae262fc5f10cb6) (w 0x16f460d4c6189f6 0x318e3648b5a9837 0x1e2e0b28c5f0f15 0x157a034c15b00d1))))) (q (q (q (q (w 0x5a4034415b8bd6 0x31960c8854280d3 0x1b7a633c19515e9 0x18a429f4c69830e) (w 0x2741334c6b84ca 0x2a5632d8a9498db 0x31be0fe81f90aad 0x9b2638c7370bf9)) (q (w 0x105c04b833914fa 0x271429e4a7d8832 0x1b5c3bf834a98e7 0xcf422d86e88697) (w 0x1dfe548866a8daf 0x129c3544c758382 0x14b43c74c778b3a 0x91c1608c668f1f))) (q (q (w 0x31cc3354c678c8a 0x14ea639c61f0c52 0x10462088c798c4e 0x2932628cc5104f9) (w 0x2cc4434a4d88f6 0xe8412f874298f7 0x91c3228af484bf 0x31fe0c488a298fb)) (q (w 0xcd4010865d0801 0xa92200c39b0f1a 0x175451a4c818576 0x320e34480028bab) (w 0x3216019846301e9 0x21a20d8c3350361 0x30f2643c0b3014a 0x2f8a61ec45d0b0a)))) (q (q (q (w 0x1a3435e4c89897e 0x19fc1524c8b89f2 0x1c143928a3b021a 0x32362c985fe8e4b) (w 0x1f2a173c2e714ed 0x8ec1354c8f8c8e 0x14f211dc2b305ca 0x169c648c52b0ad2)) (q (w 0xc342fa86ba9927 0x325e1f38616992b 0xd6a64cc333082d 0x129c3524c9b8776) (w 0x327e0138386993b 0xad446a4ca187aa 0x1ae40a285069947 0x6541354ca58d76))) (q (q (w 0x2d246484ca78586 0x1f1a5a4c5ab032a 0x323430a4ca98e1e 0x32a429f4c8d8c2e) (w 0x14ac2b6833d1892 0xcec1a089d09953 0x15b42958b529957 0x32b63ff869e96a7)) (q (w 0x324220ec3590839 0x10ca648c1950b56 0x941b44caf8c72 0x27b4616842886d3) (w 0x13b45f34c2d95e2 0x10c4217838497cf 0xbb42e286a8885f 0x14ac2b6853c8863)))))) (q (q (q (q (q (w 0x32ce3298b069963 0x14fa3d4c5790f51 0x1ea265ac3410332 0x1f1434f47a9834e) (w 0x34c2268c068f8b 0x32de2e286a2980f 0x70265cc3530835 0x1d041324cbb8e66)) (q (w 0x2b44cd827c997b 0xd842f1499b848e 0xfd437187850f26 0x941b545e387e6) (w 0xdb6012836c86d7 0x233a1e7c025079d 0x2dc54447758eea 0x233e05e8836816f))) (q (q (w 0x2b4a545ca8b14ed 0x19746304ad3888a 0x2cde2b68b3698c3 0x25a24a7c253129d) (w 0x9245fb496984aa 0x30e622c8c3897ef 0x10ea221c4431891 0xcac1a5443b8032)) (q (w 0x2b5e2b98ad68697 0x30b2624c4511951 0x1a0456d4c2d8c9a 0x2ffe05a8bfe95b7) (w 0x3425fec64f17f9 0x193c62e40d18032 0x279e00d89e698bb 0x32aa4dcc6511371)))) (q (q (q (w 0x91c5f84ca98656 0x31062bc8c4097e3 0x3221b2c24706c9 0xcac1a640c98582) (w 0x17641cb85de869b 0x8c01285608bb3 0x253e04d894e8bbf 0x10ea1e7c3cf0cd9)) (q (w 0x15fc61f443b865e 0x96612c893e987f 0x2e02655ccb30cd9 0x12dc05983f10882) (w 0x2d6453c8558997f 0x15bc295864f034e 0x1c1c620853e9983 0x1d943b48a5f0dda))) (q (q (w 0x91c32781a704fa 0x235a620c1910a56 0x11d429148d78b0a 0x31645364cc389f6) (w 0x60436f4cc58a56 0x1c4c06e4181831e 0x165c0ec40dd8e0a 0x2e344fc869e83b3)) (q (w 0x288447f47138cee 0x2d5e4eb8b5693f3 0x2e363fb87ed143e 0x20a164c6570591) (w 0x16c3ed4083853a 0x55401680f28fb7 0x331e2f686be82ab 0x1aa2137c7b104dd))))) (q (q (q (q (w 0x2a1c3fb47b18b7a 0xcf422d8410950f 0x332e4f085e89993 0x10f2666c3fd17f1) (w 0x1a3c64a4ccf86d6 0x334e26b8b5a99a3 0x1f9266ac3010551 0x26c4a547e5860a)) (q (w 0x2cb60558b2c99af 0x9b266cc0ad081d 0x2bc3f44cdb9432 0x22ce17b88b299bb) (w 0x337e35183bf0d49 0x256a670c5a70a85 0x255a671c99f0b0a 0x338e671857f0b16))) (q (q (w 0x22d445c8569116d 0x15bc2bf89a68ad3 0x26742b9899e99cb 0x30fa2b4c56919ca) (w 0x91c5aa4ce78066 0x33ae2af836c99d3 0x26844d685a71365 0x22e407b88ea99db)) (q (w 0x33be4e28a8281ef 0x33c65e080a10db5 0x33ce314861b04f1 0x3ba67aca5f14e9) (w 0x30f447c4cf79432 0x9fc30f827699f3 0x64c1a48ce084ef 0x644474427f8afe)))) (q (q (q (w 0x2b443748e9933a 0x4cc0774ce192f2 0x33f623e8caa99f7 0x33fe64881951599) (w 0x34060c88acd14e9 0x340e12980cb04f9 0x1d72682c129155d 0xd4c1c14ccb9996)) (q (w 0x23e047827c9a0f 0x70a684ca0117ed 0x19745f44d0b8322 0xcf42b2866a97d3) (w 0xacc354456588b6 0x22ca686c26d094e 0x69c13b48b3849e 0xd437b85fc9a1f))) (q (q (w 0x135c16c86a89a23 0x34560c4826c9a27 0x10f268bc0b9155d 0x54c5be4d198c6a) (w 0x3c450c8b5896fb 0x31c663881ae9a37 0x45266eccdd04d9 0x69c3e54d1d8232)) (q (w 0x347e4f3827c8f97 0x3042690c35f0849 0x38421e4c1181a6 0x77e0ef81f09a47) (w 0xd82692c6e30f09 0xb443514d278efa 0x34ae19e8b189a53 0x26ca696c4db155d)))))))) (q (q (q (q (q (q (q (w 0x22664bf889909b6 0x3d4697ca1904d1 0x23542e589ae9a63 0x32f40e34d338eea) (w 0x30f44be4cbd8c3e 0x2ce659c853e9a6b 0x20da69bc93b156d 0x2945574d39987a)) (q (w 0x34f61998c309a77 0x34fe2d5857f14d9 0x34fa6a0c57f0a79 0x34d44ad4d3f8c36) (w 0x30f44c34d35933e 0x2f7a6a1c95312ea 0x257c4aa875f13ee 0x187c0568c3d04d2))) (q (q (w 0x268c5efc1910c3a 0x169c4f282689a8b 0x186c30f81910afe 0x35260b580be9a8f) (w 0x2dc258dc59d1635 0x34bc5914d4b856e 0x4ac03b8bc69a5f 0x2a5a5e3c0f101ea)) (q (w 0x353631f89470c96 0xe843a14d4f960e 0x1e0c19a82109aa3 0x22226a9c93f0c9e) (w 0x305c61e888f1442 0xa346a94d559126 0x355e2fb87829aa7 0x240c47e80ad1a8d)))) (q (q (q (w 0x14f26acc8a3120e 0x1e0a6adc1910b4e 0x1a3c5834d5d8422 0x4a424f81169abf) (w 0xa6c6a941218242 0x27964f28264893f 0x280a181c7890605 0x1e2443e4a038f12)) (q (w 0x2b663c48ad890fb 0xde211cc7890471 0x1e2455543798f12 0xc1e3c483069557) (w 0x201211ac7890469 0x1e2411648058f12 0x30163c48c04845b 0x1e2a034c78900d1))) (q (q (w 0x1e24115478b8f12 0x1e262368caa8457 0x227e5d78911113d 0x354e2c2856f12b1) (w 0x354c455856d116d 0x23341718a34916f 0x11746954d539332 0x1bf656086fc9a57)) (q (w 0x2b063af89f715ed 0x23da57bc59d1525 0x4cc0794d619442 0x35962538af69ac7) (w 0x25de4bb84d71119 0x2df251bcb13146d 0x30f44c04b7d8c3e 0x22f44af8d679346))))) (q (q (q (q (w 0x10e26b5ca211ad3 0x251a6b6c021004a 0x2e243484d6f893e 0x35c605f841a8d23) (w 0xda44c48b891315 0x35d6321878c9ae7 0x1c7a6bbc2af135d 0x6d26bcc24107ce)) (q (w 0x32542f8855f1502 0x356e30d8d5a9af7 0xa4e2c9c50a7d 0x174c5494d7d9262) (w 0x248415b8b7c9aff 0x241c44b825d0066 0x18f46bd863b12b6 0x2df41598a349b03))) (q (q (w 0x269c44a80330b8e 0x35cc1fe8d8112b2 0x191432186410daa 0x35bc55b846514aa) (w 0x295636a89ae934f 0x269c4cc89a91af6 0x35bc320863d1afa 0x1b544c549a79a9e)) (q (w 0x190c3e0830b152a 0x54c67b82689ae7 0x1b5407b8897014a 0x11ac1578a8f018e) (w 0x98430f8d7307fa 0x19043c184651262 0x22041858a94951f 0x3dc6974d7b912e)))) (q (q (q (w 0x294130861f12b6 0xcc15b82629afb 0xc1448188f911e6 0x35f42f88a951502) (w 0x98e6bd80a502a6 0xcc05281531a61 0x98c4ac88e9112a 0x187c2328a8f0daa)) (q (w 0x24c4322864104c2 0x14f42ce8d52951f 0x265c3ae89e11a7e 0x2940c88a9504d2) (w 0x22444c9813d0616 0x24c454789951202 0x1914320861b0c3e 0x17c45404a8f9ade))) (q (q (w 0x269c54780029a63 0x269e6b786d11a9e 0xd54547c3a10665 0x269e4d38ab686ab) (w 0x190c3e08d311315 0x35f636789969aa7 0x36064ca89011a62 0x20da6c1c6d11329)) (q (w 0xd542a549a7934e 0x269c345868d1b0b 0x1a0c0014d879a9e 0x362e6a789a71b13) (w 0x36362c6858312ad 0xcc07981b30dcd 0x1fec4aa814900d2 0x265c46682af17de)))))) (q (q (q (q (q (w 0x1c744f08d5b17da 0x1fc4132875f0eba 0x246c18581910572 0x26144808993027a) (w 0x187c31e8d8b0da2 0x190c6a680e70c36 0x1a3c31b8d6f0c8a 0x3ce6c38d4f134e)) (q (w 0x3cc0d9cd831351 0x269c3418d6f0c82 0x35dc4af40f39a9e 0xadc5be80330daa) (w 0x263c491889b08ca 0x6cc34786431332 0x353c4d3868301e6 0x2f1a5becd6f0c82))) (q (q (w 0x2fb465e81c303f2 0x1c7437689e10066 0x1d7c3ae87fb12aa 0x265c4fa8191055e) (w 0x26144c9813d1236 0x1b440528967107a 0x2df43678883155e 0x186c07981b31b0e)) (q (w 0x35bc321864101ce 0x353c4d3868f0d06 0xe8453940f3906e 0x1a9466f85c10996) (w 0x353c00182e5146a 0x14f20d9cd4f1b12 0x27dc4f08cd918ee 0x1fee134875f0eba)))) (q (q (q (w 0x354c157899f01ee 0x187c17286d50cd2 0x2b4130861d0c36 0x353c6b780f308be) (w 0x34c452a483d8366 0x191441e89559216 0x1fea41ecd4f1ade 0x267447482e50cd2)) (q (w 0x187430d861f1352 0x117c056864104c2 0xb940c887fa8cd3 0x187c4cc8993027a) (w 0x117c056861d0c36 0x1fee0d98d6f01e6 0x1b5469a8d31127d 0x19a42018645107a))) (q (q (w 0x35bc0798d4f0366 0xabc52a483d8ff6 0x20f43418d45131e 0x353c0d986690ff6) (w 0x6ce6b780f30c86 0x35f2334cd6f0da2 0x19a44ca8985055e 0x6cc6a786430c82)) (q (w 0x1b446c046699ade 0x1fee6a786450c82 0x1b4448d8ac113e9 0x2b430e87fb0d1e) (w 0x3cc0d98d4f08be 0x1b444c947fb9ade 0x1a4c3fd866917be 0x6ce0798d6f0366))))) (q (q (q (q (w 0xb0436a8d330a8d 0x187c55784b71702 0x3cc22f80ad0c3a 0x19a629a81b31ade) (w 0x248c25b82b71701 0x1fee341868f155e 0x9a2334c669156d 0x3dc6bd883d9412)) (q (w 0x187c6b982af0daa 0x35bc32282610c3a 0x353c0d980f3015a 0x35bc32289550cd2) (w 0x20f444a42af9a9e 0x98430e861f11d2 0x1b54131483d815a 0x100c32282af1ad2))) (q (q (w 0x19a441e8d4f08be 0x35bc32080f30366 0x2b430e861f0ff6 0x6cc6b780f308be) (w 0x2c6c46642639a9e 0x336469f853d094e 0x1d7c3ae89f713c2 0x64454a8269132e)) (q (w 0x26644c9813d0616 0x19a413189951202 0x187430d861f1a9e 0x117c05686450c82) (w 0x2e0209ecd6f01e6 0x2244131c4bf058a 0x117c0d9813d0da2 0x187c6b780f3015a)))) (q (q (q (w 0xb9466940f38c3a 0x6ce2698d7e827b 0x2b0c157c30b127d 0x226a334c6451aea) (w 0x362433447fb856e 0x20f60798d6f1a9e 0x98e30e861f04c5 0x4a409182cf022d)) (q (w 0xc2c18780e09123 0x11a427d8a631586 0xcc523843c919b 0x246e21f8b8091d3) (w 0x23324aacac31ae9 0xc2c3e088fd07fa 0x1b3c6a948cd92aa 0x190c3208ac31312))) (q (q (w 0x20f40798d4f1ade 0x1e544f98b9c92ab 0x1f0441184fb1406 0x2554185830f061a) (w 0x19140798d4f107a 0x1e446649559ade 0x353c41e80e712aa 0x23366b7864501e6)) (q (w 0x30c24aacd751add 0x259e41b846906aa 0x13ec35f85f11549 0x256438e88e8930b) (w 0x27d45de875f06d6 0x13ec44a891f02d6 0x117c131898511d3 0x20f431e8967015a))))))) (q (q (q (q (q (q (w 0x1a3c31a8d6f0c82 0x2554466868d0d16 0x35c248fc0f31a9e 0x20dc268846906aa) (w 0x9844aa891f00f2 0x35bc41e80f301ce 0x2334346868b0c6a 0x35bc32282af1a9e)) (q (w 0x352446842af9a9e 0x35d456184690ec6 0x267a466c0e704c2 0x23464ce85f10d9e) (w 0x34d43f88a031779 0x35342fc85f11ab2 0x18dc27d86bf0c8a 0x35bc4668d751586))) (q (q (w 0x3cc6a7883d055e 0x117c13188e8923f 0x18f46a3891f12f6 0x2b0c34788d10c6a) (w 0x23346ba84fb0d7e 0xabc6a78d6f0c82 0x247a131c0f3107a 0x98c056897b0d9e)) (q (w 0x20f46b78641119a 0x25fa131c0f31a9e 0x2ef4234895d187a 0x280c328898d0ec6) (w 0x127c4d0884d1212 0x27cc2348d58893f 0x13ec5018aab0a46 0x127c32287c11046)))) (q (q (q (w 0x20f4131830b061a 0x98e0798d4f055e 0xabe23483351439 0x25ec2f886cf12f9) (w 0x35d427d86bf055e 0x35bc03c86410c7a 0x23f427d82ae893f 0x1e424f830b0f82)) (q (w 0x353c1318d6f0c8a 0x293c31e80f3107a 0x98e5fb8a4a81e7 0x255a0d8c1b1127d) (w 0xa0a24fc5870af6 0x6c2189c31304ba 0x35bc32280f30c7a 0x267c2c0895a81e7))) (q (q (w 0x278c2a041b1893e 0x20f63208782893f 0x23364c782b91231 0x2f0a2fbc5f70acd) (w 0x13443b148d188be 0x19a2474c46902d6 0x3cc3c146698d06 0x1512079cd6f0c82)) (q (w 0x16144e5435586aa 0x192c42e491f8c36 0x1154206495590f2 0x1e524acc61d067a) (w 0x13a435f49678072 0x14ea4bdc2f10bc2 0x27dc4f0840d1aca 0x187430d875f0eba))))) (q (q (q (q (w 0x264e0458610930b 0x2ada4cac6830d75 0xb5c3514999939e 0x2174328886a85af) (w 0x21743278870933b 0x11be2378aba90e3 0x255614e828d12a9 0x19264da8649131d)) (q (w 0x25524d3ca7b12b1 0x192c485495581e6 0x11b447b49a9936a 0xa3414e899d1442) (w 0x26724e7c0f31472 0x25624cec0f3051a 0x8ec4fb86a5094e 0xcf448f89850f8e))) (q (q (w 0x10fc236886d10d2 0x3cc30f8aa31276 0x288443285850d06 0x21644ce886f12aa) (w 0x3cc4e7829b0a3e 0x12d44d3891e8477 0x2194236886d10d2 0x18f4510866d1276)) (q (w 0x147c42c899d10de 0x8ec43b89cf0536 0x21c211dc29d01e6 0xa74079823b051a) (w 0x5b40af87948477 0x8ee11d894682bf 0x7a230fc2410c2d 0x1e52024c5af0092)))) (q (q (q (w 0xf9c0b245af8a0a 0x1f1e454823a82cb 0x21ca438c01b18e1 0x21744368d310daa) (w 0x247e145893e9153 0x191407986831152 0x226a454c23b0f8e 0x21da46ac8d505c2)) (q (w 0x3cc145886d0da2 0x242a436c23b1152 0x22a443689010da2 0x1f1a436c23b0c8a) (w 0x19a6436823b0cd2 0x22a6079828b1511 0x1d8c03c82af11f9 0x242c27d847502e2))) (q (q (w 0x3cc31e87c110ba 0x1f1c436823b0c8a 0x2e8c4c740f38cd2 0x3ce45480f2855f) (w 0x20f22d7c5af0d79 0x2aa2079c23b01e6 0x153a11dc191067a 0x25b4595435786ae)) (q (w 0x19a619e8a5f13ae 0x20da3b1c6011515 0xef41ac47c78172 0x21b666e8264907b) (w 0x6400e8add1071 0xf1e1e389bc9153 0x2af2436c18110d9 0x259a480c4b70166)))))) (q (q (q (q (q (w 0x742154955803e 0x275c3fe49598032 0x1a2416b47fd9382 0x1e6619b879885af) (w 0x2fb24b3c3a90695 0x31b24b6c52b0ade 0x156a436c86d049a 0x18844f249859706)) (q (w 0x654136499d8c4a 0x26f619e8a82934f 0x273e58b833d19dd 0x1524f2c3490a7d) (w 0xeb42a149f38786 0x280e6928362875b 0x282600c801b04ed 0x2d4a523c0b313b9))) (q (q (w 0x18cc6574a55834e 0x27960c989e494f7 0x1e8a551c1a71165 0xd7461747a3834e) (w 0x69c2bb855b141e 0x2aee1fa8b809553 0x84255eca8b0d45 0xbb454e4ac186d2)) (q (w 0x252e050894a953b 0x2f3a58dc3bb0bb5 0x2cae224857906be 0x2aea5bec0b51801) (w 0x285420a4abb8142 0x285605a834916fa 0x2d2a5bec1770359 0xffc6154b4b8ad6)))) (q (q (q (w 0x2b743c08362973b 0xeb61d383ac9747 0xcac4978b1910c1 0x93455d4bbd865e) (w 0x2d5e4e08b569577 0x2ae2353c5d70d4d 0x61c4e94ab98d12 0x219c1ad808693a7)) (q (w 0x2f0e2e686a8810f 0x19a25e3c9ff14ed 0x150449c4bcf8b0a 0x1b825efc3310656) (w 0x298449e4005800a 0x71a370c933124e 0x261a49ec0330b1a 0x6406e4c0193fe))) (q (q (w 0x30ae008841481bb 0x30be1f88445081d 0x31b6295856f14d9 0x31c619683310aa9) (w 0x104a3c8c7910f05 0x134c3504c7798f2 0x2a6654c835a98f3 0x5c00d89850389)) (q (w 0x1ed42784985803a 0x1ed601981c489e3 0x32be19583310a75 0x2b020d6c17b0359) (w 0x1ea449f4cbd9276 0x33763d4890299a7 0x1aa255cc4d71571 0x2c3a677c4d705da))))) (q (q (q (q (w 0x2a2c3544b0f89a6 0x34ce4ea876e9a4b 0x24da69ac59d14e9 0x173c16b4d3f848e) (w 0x3516222898a85af 0x6d2209c6270825 0x171c001420b8416 0x35262e780029a8f)) (q (w 0x17da694c6891a51 0x197c18945f78cb6 0x265632989948627 0x1e9a6a6c4cf156d) (w 0x3cc3d547a781e6 0x175617185d48f57 0x2d4a041c29b0105 0x741e34b538c9a))) (q (q (w 0x1c4e15c8712878f 0x31024cdc0f31335 0x191c3e54c418af2 0x353e0c88b728f97) (w 0x2952608c6511821 0x15bc3d14a558ca2 0x2bd60798af48f47 0x1e3a415c0f31055)) (q (w 0x1b400243318662 0x1e3e2b78cc4800b 0x178a595c64d1655 0x1a0c49845e38c3a) (w 0x11062208900998b 0x123d1c64f0f45 0x19043c74005802e 0x15962c085648f1f)))) (q (q (q (w 0x33c2334c4550cd1 0x193c5544901816a 0x178e1f885e29553 0x31de1a185a918ed) (w 0x1e0a1a2c3450829 0x25541c245678ace 0x354e617878c99e3 0x243e487867d15d1)) (q (w 0x24e098809301b9 0x356600e801b0ab1 0x356e2ba856b12ad 0x35964fe88271195) (w 0x1a82677c5cf19dd 0x2f45574d698d0a 0x31366268b549adf 0x31326b8c0a51055))) (q (q (w 0x313606989eb15e2 0x312a6b9c6571465 0x351c2a24d75866a 0x16dc2d287929aef) (w 0x35ee3a381d28b4b 0x312a5a7cb4f04d9 0x2945a74d7d86d6 0x22043d48894969f)) (q (w 0x27bc1c44895911e 0x35fe01389ef94be 0x3262562c3531589 0x1bc08f4d81866e) (w 0x105c1a78a8e80df 0x2a3e2408ac4869f 0xe12562cd4d0d49 0x18a42a04d8386ba)))))))))) (q (q (q (q (q (w 0x30a661487ea9b0f 0x27126c4c583149d 0x16044f449c58c52 0x1a1c2628b9e9b17) (w 0x9540e78ace9b1f 0x364e198853e9b23 0x25126cac68f1585 0x40c4a746e18dc2)) (q (w 0xd1605583449b2f 0x219a6ccc65f0e85 0x25c6a9486788ee 0x28fe2518a3e9aa7) (w 0x18bc31a8abf199d 0x32ec3e44abf89f6 0x32ee2b7896d031a 0x1d6a667c47317d1))) (q (q (w 0x22c26cdc75715e2 0x34c67b4d439a86 0x2b469f84471b3b 0x33ee0968cfa9b3f) (w 0x10844548a0d14fd 0x128c2834a0d888e 0x1a3c4914da1827e 0x12dc08d4da38d06)) (q (w 0x5fc0d089689b4b 0x15fc0c681c092d3 0x36a65618ab69b4f 0xf4a6d5c3f3081d) (w 0x3542107c599041e 0x166666f86a30b26 0x1e7635d86a50f3a 0x36b62e684dd1525)))) (q (q (q (w 0x2bd26d7c1e11049 0x36ce0ca8db198e6 0x25826dac247127d 0x9245c04db79442) (w 0x2e4e26a8b929b73 0x12365b3848d0a45 0x26ea6ddc5c90c1d 0x1e0a5fdcafd17f6)) (q (w 0x27fc4ab4dbd9712 0x140e28186bc93ff 0x359a01dc03b070d 0x28843c64ba7974e) (w 0x19446264dbf93d2 0x91c12488f29b83 0x37160ca8b329b87 0x371e0d985c104bd))) (q (q (w 0x31e26e4c56b1b79 0x29c6444c798b9a 0x1c646e5c9d71913 0x28be517866a9b9b) (w 0x1fb2250c4a107a1 0x160419e866b15a2 0xe82568c0f308be 0x2d526e7c4d5098e)) (q (w 0x364a4f8c66b13e2 0x102e25984a90816 0x2772254c19918d1 0x6546584c699b3a) (w 0x1a0c5cf4d938b66 0x37464f58ce89b3b 0x35f62368a391af9 0x27726e9ccb3183a))))) (q (q (w 0x1aac6e94cf799ee 0x375e23e8ab69bab 0xf2e1e587db09e9 0x113c3208a2f16a5) (w 0x4b60968d628fb7 0x15620e3c191038d 0x358e321835f0aea 0x45a6ecc1350f55)) (q (w 0x16cc3c743ff87fe 0xc5278a77128e 0x1e0a6edc7830ede 0x251a6eec76f0ad6) (w 0xddf850e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,168791021361121306320984869707325544480774),(1,2064508),(2,23576857594766550171230217),(9,126033652970105136648265733),(26,9740205143287027277828),(27,9740205152083120300036),(29,7674750867053080813713),(31,92369178460297),(36,742798178566701107933872422941),(38,212522434562944746281378621978594027842483066687766532),(45,14942214005766452543494),(52,95668317429894),(55,703177749821777115434740514833),(60,995364245246484533),(61,126940162754778232313184264),(65,1121528813467541702),(67,564565947730730927420475768984),(71,93696104699460626340290579),(73,25994783057009696403808272),(74,124824616366432827151122451),(81,84628054184646193965113349),(91,99516339626008),(100,9866139701226494640779349021149481066978768789510),(104,1764762774112797123438590556241924),(109,10256777031044749778962),(110,212949262803023434589264822288),(112,100066162573463),(113,1825580282690812405835944039596036),(114,117659959255191),(121,974901),(123,8855464075062946955301),(124,92369782481033),(144,56826376431345803499569292),(150,10330573032681254363144),(156,126940679326662691903455254),(158,139103321694334),(161,74356907868128918665347224),(163,8892393605752623046813),(170,84628386437713650757320721),(171,237708063293524588113074192390),(173,1108018015256764582),(175,95668317397126),(178,9408924972109150945425),(179,68009493651589786521206920),(190,130869835760325128897200163),(192,119988322805682997972582406),(213,10846928735012546469922),(214,10847144907794861588519),(215,10847144912193109418018),(216,1080989268317249641),(217,1148557008570163405),(218,100067236446375),(227,89464348029142593159110664),(236,8744815141316982169778),(239,71335257280268613717442733),(261,100067035119783),(263,131957436235947),(264,1121523314097307816),(277,97318121750662),(278,1085464828318040198),(282,6899879515820582477958),(284,1085464828586475654),(285,2048741273108432201381774658707476),(296,14499438109751106387972),(300,12148170806),(303,619044377214654560521313239220),(305,1387210943368503321),(311,8117526766917590098068),(315,1396149973036613654),(319,107599010140682712871411717),(320,140203705950387),(340,855787295844155546),(343,1135039061854986326),(344,75565907362117206268002462),(356,16711868629),(363,139104395681965),(371,103915996815404),(373,1139548159443640477),(375,9408924974858399776943),(385,105015910989958),(387,105015642554502),(388,995414278663643334),(392,9224218816401341014189),(393,1148520721598955670),(402,15237560108916392214578),(404,67),(408,250093812170447533423001124868),(409,1613958),(410,199),(411,1728646),(415,51510160895823749418672850371321397252),(418,102762089264516544027893765),(421,207996898847158477818741964804),(422,309054435489316316998789229652241035658715513474826244),(423,70730277996751719241498825),(426,1062978170289602773),(427,9335137994715539538120),(428,125358017413317),(429,125358554316997),(432,179226167279687),(433,179227241021511),(434,153823748482210775376052040854374736666630),(436,14362935495),(437,15436677319),(438,15436792007),(444,9408924947917143515270),(446,2109620692289638907222691686940680),(447,9408947495606859382950),(455,14942340130748496445506),(456,9408924967161885606065),(457,544757697290793403921059741836),(460,999917878962077846),(461,1794182),(462,1925254),(464,128657491853447),(470,13134550210374026240036),(471,130567973429475023482552332),(480,13872496543861586862121),(482,12396644407632368042000),(483,3763460089245669244944),(484,12913288357382577635358),(485,311994743918519630106273644550),(486,1080978823225868432),(487,16711876807),(488,1144036915530088606),(489,1080995317913796782),(492,14462814860124271362078),(501,1008921229187940496),(502,7),(509,14647120165776485146642),(511,959382731590189211),(512,140202632503382),(515,107598235323379625314517013),(517,3969674219586561100392815582411545615609675780),(520,7221379650771543236786418746949652),(521,12544231877068844466196),(526,68916889244808478203642004),(535,67405547480326508163293320),(536,1139539913106366621),(538,881506399244266231986502672420),(539,67103352950441143751065734),(541,25692736069540179337207812),(544,12544222867120810532893),(545,103366957998189880329822233),(567,1139528917520195737),(582,5030634336814818517032617809019032),(584,12544213862120780636180),(587,124826092304153396034289690),(589,13872496543862459400265),(591,11400574281844173340708),(592,1144036915261628574),(596,119989614136321549866778630),(623,1148520721129250976),(625,3383611),(627,140203907670182),(629,103367511445551387431854150),(632,14610253704175035269150),(633,13503584176538450182190),(634,13503584177088541573166),(640,11400556238304780271652),(641,9408965512753342562463),(643,1008928926708973726),(644,1144046262788374702),(646,93393098625440303915671572),(654,1148550411969757359),(655,8412471985915394564120),(667,103364830945329),(668,13909408048607881035836),(676,132506520682669),(678,129757741686985),(679,139104396026052),(690,36574359961388218787110948),(691,1108016363505762406),(692,1080990369708310633),(716,76473782570679064679907506),(719,13134590746069945851940),(722,123315045777652445849600045),(726,9076793500193768792262),(727,631424986976036317172239302790),(746,140204712960173),(748,1135039063399366828),(751,15973802119),(753,267897727131297793740453417331652345778334388377927684),(755,1396185707433091094),(756,13134626775416653520932),(763,1148547113099509926),(765,1085491220020011161),(766,14610172612439680614406),(767,1144045712696983726),(780,777520038636113977860575043625),(783,132506990542993),(790,15938536383717355175986),(792,1112507869512106132),(804,1144052858179518583),(820,1032473428561996332260836057124),(828,2576170576490284032236265043787782),(829,14315015690164528848900),(840,77077544423124238513020969),(843,89464348038150891455676424),(851,9335178522163913654445),(863,140203706269886),(864,257507548283359593711190442004),(875,36573843421020160629440532),(876,14352044320389790793794),(877,14499438098204019703812),(878,7896044164967907401751),(879,14647012050793696116740),(880,6124859520507720564803),(881,15089733908562725355524),(882,15089787958356128956422),(883,9076653868811560468503),(884,299612925305010673274476331028),(885,765084727195193116863389728804),(886,3481897),(887,3514653),(888,3547417),(889,193140408490553001469529890820),(891,3252489),(892,89464347812967062064930824),(893,3219725),(894,9924807708507631837218),(895,124825206662251983023669283),(896,837765198806908986),(897,15385134061506068627506),(898,14794640053176776130566),(899,3481959),(900,89464347821972611783745544),(901,3481969),(902,3514697),(903,3514711),(904,1531272257522393108),(905,37782916774040687840886804),(906,3350807),(910,3514649),(911,72845935074565467380719792),(912,3219739),(913,767558491469035524589785260057),(914,1924881752448672614255098183005977527084704378400391954438),(915,10293634499191645536262),(916,3547421),(917,3416379),(918,51676294157459449485172760839238918164),(920,3547437),(921,3547433),(923,3252519),(925,3350823),(928,2531625),(929,137455463710854),(930,3219755),(934,777463219122592087540249108499),(935,3219821),(937,14905473641656705450000),(938,3350833),(940,139647037448313),(941,12617996332616766644249),(944,113944653095951862753304596),(945,139104396091436),(947,3449143),(950,3547447),(951,1867876),(952,14499618272979467206722),(954,1139541005369638956),(956,311984466277949301900057903110),(957,79),(958,3252551),(959,1337635617702215768),(961,1884262),(963,30528955996465789566951449),(964,136903627808894),(965,631424986791640940076630130822),(966,1753174),(967,36573991003988746660323369),(968,108863933456486),(969,15053020595190753755202),(970,95668115996806),(972,120960574455942),(974,77078356178969066445701298),(975,2535603290470436162648534027829268),(977,13208364209366676987945),(979,1396149973036736550),(980,3800421132487614603289),(981,1396149973036736534),(983,8412471988114417819676),(984,1139543212648267964),(986,89464347903039054343880729),(987,1130522268021588116),(989,3514721),(990,1148521271623303322),(992,117659958976631),(993,3449189),(994,13171538285659498971196),(995,86321931657300),(997,108203546837467422882455593),(999,8855464068462991482920),(1001,108203214755541697383677987),(1004,2555863408085367002833756348465158),(1005,36573843430036156917030950),(1007,1112493574183149722),(1008,124826092412248034099478578),(1009,36573732681995178113146921),(1010,1148521271623303338),(1011,1067470223769706644),(1012,14647012061241271173124),(1015,1148553160883159227),(1016,855784546460819582),(1020,72845197015620544632070284),(1021,9297861642865298858037),(1022,126033911292098154500366356),(1023,3416445),(1024,963880281621602393),(1026,97318390186118),(1028,3383679),(1029,7379517368187006689334),(1034,2454463747326589378295915178532884),(1042,16040427691),(1043,2548021),(1045,2287666511357753344020),(1049,123155503849561),(1051,1736788),(1054,125357748953229),(1073,33249445000048514215288873),(1075,75264044954698759288701064),(1078,983017480915942727563469889542),(1080,252563344060155608334577418256),(1086,1139543212715188412),(1089,837755300986986549),(1091,4464580490782332067860),(1093,84628386424220445135052825),(1096,66498963579883554308522124),(1098,569517102317941753621516615705),(1100,9150580424255361155100),(1103,1026915284315185189),(1108,12618536781614682906631),(1110,109959283679317),(1113,1396185707433091110),(1115,1035937876733141093),(1120,255045572327589054522597621764),(1121,1582191373794443236556237485244420),(1122,117655865073689),(1123,117657945710681),(1124,1085471976418812064),(1125,11437445230550093045801),(1126,9298122885730224545845),(1127,99516339626068),(1128,954873080286224409),(1130,1135011018268049436),(1131,89464237222574612355031048),(1135,1474612),(1140,1148541614467752093),(1142,9150611980239077974053),(1147,15369666760),(1149,102762089264516543759417349),(1152,7971828801270361396126752725704710),(1154,314463368523481624088825462792),(1159,15237848374478862467139),(1160,1026915276597567525),(1162,1582191373794258791633498526580740),(1165,537293785480021996466212323348),(1167,1253430),(1170,106179065807071620372715647736749119029252),(1172,14905446618409539559458),(1173,2150098839976533167854894152990724),(1174,999920077515260000),(1176,139104999874717),(1178,1148550411970207920),(1179,11363577188362316300313),(1181,16711950551),(1182,89464975092337560468619289),(1183,1490998),(1185,138001327235220),(1187,2031736),(1189,12544200349672429494291),(1190,742796666782169733297973993489),(1191,15237393441090730926099),(1194,905319193217540233),(1196,12618104422856315822087),(1201,954858789118541908),(1202,89464347758918368374235141),(1203,269896318663066720822047588356),(1204,15237474508084322050083),(1205,3122224120148755144278218918196238449356472324),(1206,13134644787066249257001),(1208,89464679944432381115793433),(1209,84628386437713650757304337),(1211,9335047913369357680668),(1213,140195182403647),(1218,35667370430758766072111111),(1225,1085498367919399057),(1226,1148557009912447166),(1228,1139548160517644384),(1229,25691703047370651400871958),(1230,37178453918299658996064292),(1235,11363649245956354187284),(1236,1144052856032034935),(1237,139104395952301),(1240,7221379648655332684584615657373716),(1243,1080990369707925609),(1244,846844682090604492249562013718),(1245,13208332683067693391913),(1246,107598862521694126921556004),(1247,420603628787006256175701531918310716899334),(1248,3416373),(1249,3088693),(1250,13909313461468149473316),(1251,123314344747336099095494722),(1252,3449141),(1253,107598235323386772274618404),(1254,139105000063157),(1255,4464575992130372706340),(1256,2150158270771006118228631549427716),(1257,1182076984553898236176748768062234628299210756),(1258,16980517093),(1259,3416405),(1260,129757741818061),(1261,11437841596249796960306),(1262,1387141674270367764),(1263,139105000063037),(1264,3481957),(1265,2924853),(1266,107598235323386772274356229),(1267,1582191373794258791636246970105860),(1268,1638472),(1269,3383607),(1270,3383655),(1271,8458299655575545809899795925188644),(1272,2454463747326441799827081155461145),(1273,130303671795853),(1274,1387177408666705940),(1275,3514709),(1276,1121506820348362806),(1277,309521886043754398990899519508),(1278,11363649245956488470569),(1279,1085477472969719880),(1280,1391678813230661720),(1281,252561531298705554139634515972),(1282,11363649245956354228269),(1283,11363757354887399489581),(1284,170428463505415),(1285,11363464594523139973161),(1286,4353823461293957480455),(1287,886458763938104537794700689430),(1288,15385021453372368330777),(1289,7896107249999589056584),(1290,30528771542542449228791813),(1291,12581075788782494711816),(1292,2531609),(1293,26297272793356932942602248),(1294,9076798002144061595846),(1295,3547445),(1296,16711868617),(1297,1080995318115123374),(1298,1085493416895553681),(1299,886400735498763035597200613417),(1300,139104999669869),(1301,129757741752525),(1302,9076798002144061595798),(1303,1616858794599186520),(1304,3449209),(1305,9076770979996407218326),(1306,140204713017532),(1307,1139527816330846334),(1308,16711999704),(1309,2150158270771006118235229424582662),(1310,2547993),(1311,14966554779),(1312,2548009),(1313,10957897434779428896790),(1314,132507124760745),(1315,11363577188362450542621),(1316,1013430876934635673),(1317,1523770),(1318,8892344074404737130656),(1319,1376296),(1320,16980418604),(1321,13909259411126936551492),(1322,108202661339699891323461673),(1323,1873563973359304792),(1324,299617156656100321315491389460),(1325,2531629),(1326,1966192),(1327,3416421),(1328,1121523315238314150),(1329,9408839395470833500310),(1330,1085497267669508272),(1331,77078097798434753948926102),(1332,12544177830023884120084),(1333,8302007694811517321352),(1334,107598382910851810972770345),(1335,990912329042010260),(1336,1139548160852983981),(1337,1876102),(1338,13134568225872584024105),(1339,1409068),(1340,2941237),(1341,999917878962077875),(1342,36558151411985504444145716676734132260),(1343,1261056275853246471),(1344,140204511707319),(1345,13134626772667739963428),(1346,1387138925356941332),(1347,1697886199932551188),(1348,1245208),(1349,139104126631980),(1350,7221379648655221950059385349939220),(1351,75264081839173659937538200),(1352,3088681),(1353,140204713017564),(1354,1148557009375518910),(1355,2039862),(1356,1139548159980765381),(1357,139105000063069),(1358,1139543211641249949),(1359,1139543211641315501),(1360,1139543212245557449),(1361,11437553339481406758953),(1362,16107151481),(1363,12580949703387970306068),(1364,59489240908062784699889769356160589865),(1365,140200551514246),(1366,257522056795314166893839196185),(1367,1277980),(1368,8892344074403931488409),(1369,12544222869320035377172),(1370,89464311009554755215458312),(1371,1835104),(1372,139103321940125),(1373,3394597273063037247507),(1374,1139548157295591468),(1375,77078282301909235865731222),(1376,9187518997882446725288),(1377,1148555359034204350),(1378,1139548158973935712),(1379,11363464595622852927529),(1380,65305546110558776927524043133746167844),(1381,12819325054),(1382,1607818055877279780),(1383,94905362591999278646181930),(1384,36573732668491526392160281),(1385,12618117933655130808342),(1386,1860053724232704050),(1387,107599010140683813456879657),(1388,132503030710406),(1389,1022641234502095135462077472788),(1390,103367511405016791560798230),(1391,9408965512754617917659),(1392,1139543212849717456),(1393,12544182333624451440660),(1394,139104999932085),(1395,140204713017525),(1396,15237830327094399754299),(1397,121506639347867),(1398,11363757328498919055396),(1399,1126003273486491802),(1400,3383639),(1401,11363577188362316185625),(1402,36573843362459620236214308),(1403,140204712886381),(1404,89464311135655545251635236),(1405,1396215947962236935),(1406,11437445230550093021225),(1407,89464347903035205851840537),(1408,1387141124380270633),(1409,7708197100478522779962659396091940),(1410,3088665),(1411,2080894),(1412,11437512782895236112425),(1413,8707786544080424902813),(1414,89464347790447414392070149),(1415,1139534414541717677),(1416,132506990543017),(1417,16980598910),(1418,13872496543862593617993),(1419,1693419987257696329),(1420,102761941677051505598177305),(1421,8855504637150434468012),(1422,84628054328766330044620820),(1423,84627943648301887787311124),(1424,136905708282057),(1425,84628386370159656615223316),(1426,139104060407965),(1427,102762421323925919114010644),(1428,10920940892388331929605),(1429,7261949420227588158694346490978342),(1430,1032473428561955796012945842181),(1431,102762421346442267177754644),(1432,102762421346442267177951261),(1433,107598567396306945705582628),(1434,13134568226422339739683),(1435,13134568225872584286281),(1436,10957834409676634619940),(1437,118479416146543790589607942),(1438,299617156656077804967763263508),(1439,487335862188254038473221401601543793688617),(1440,139102248345788),(1441,1400686012485402712),(1442,122610177753243),(1443,1130524467044843673),(1444,279805582444863566835836362772),(1445,108203325499060384929980486),(1446,819754096349077556),(1447,217895582757038166813796671496),(1448,14462598659850004201478),(1449,13208332683068834390054),(1450,11437373172956055093273),(1451,126033911292098154030465044),(1452,11363649243207575085076),(1453,139102986403966),(1454,11363757329598632009764),(1455,12544339963460102823956),(1456,102763306790159455309414420),(1457,11363577188362718978073),(1458,309517654655852345188011106340),(1459,8892344075504718520480),(1460,139104126632036),(1461,116011094679700),(1462,1112510068736827588),(1463,11437512780696078565398),(1464,217895582757101217208311382024),(1465,32644797613767974040444964),(1466,3088727),(1467,89464680070535919931039752),(1468,240186059508878591315727818760),(1469,148568824826174063128862687240),(1470,10847144907794660253733),(1471,121506505031821),(1472,227807566732857313112256561172),(1473,2941225),(1474,1139548160853246157),(1475,1139546511585804493),(1476,140203907670214),(1477,84628054391824420939399176),(1478,113944653095951862283403284),(1479,84628054184644544429195281),(1480,9408924974308643963053),(1481,8892344075503711551645),(1482,12544817345020604096532),(1483,89464347776934416151093256),(1484,1139531664621174884),(1485,16175161573),(1486,1139531116745236628),(1487,1139548160853319900),(1488,11437512782895235981337),(1489,7951551351285401217082552576704534),(1490,118761216090247),(1491,5111763971296800061024747739488281),(1492,900812293511520361),(1493,8276064954694311554513083642109972),(1494,89464348029139843910148101),(1495,1026913077574344741),(1496,1035937876733272169),(1497,309517654655852345188011122724),(1498,9408852908468738850976),(1499,421969742677092898114105378711087295365124),(1500,89464347821974261319671843),(1501,540417582215828345356596821566431277760518),(1502,12544740816812287483957),(1503,3791507817615253964057754444230164371015368720),(1504,1531274456747122755),(1505,1139543211641512124),(1506,84628386437721347741392904),(1507,16175112236),(1508,11437445230550361497641),(1509,71946574860353840919886549875855400968),(1510,1148553161084854494),(1511,8458014897930527936529354805551140),(1512,13134568228071808999492),(1513,10920972448372451778596),(1514,126035018231859363464044579),(1515,13134563722822712401961),(1516,140203706269759),(1517,9408924974859406672063),(1518,119686534117683002794442758),(1519,1603406818917769252),(1520,703177749821822150881258446868),(1521,12544200349122673451028),(1522,140204444491977),(1523,314466089639728553464204509209),(1524,77077323008161509486805144),(1525,7221379650771543236788617971671108),(1526,107599010100150317097525289),(1527,1085471975412072605),(1528,255037713202853319576387919880),(1529,9261373532570816012486),(1530,4169428086949006385193),(1531,1387141124380139545),(1532,68916889258320926755881160),(1533,31133566412665653045903401),(1534,272378244514438206082985115689),(1535,26599504347338682325344261),(1536,1085485169551114326),(1537,212947450041573385342862540804),(1538,139104396026044),(1539,84628386433217747979804692),(1540,1144036915530088609),(1541,107900798693555476030062617),(1542,93393688858179925933588505),(1543,2190757759251544686370865824809028),(1544,26297272802366881110859801),(1545,89464679944430731848351769),(1546,2810165),(1547,250093207596888775321025060889),(1548,2393542227302386202213211216969736),(1549,139104396075196),(1550,136905708183753),(1551,136904701550793),(1552,139102919499964),(1553,29319661241962540315353113),(1554,84628386370166254490329113),(1555,9372031486712725946576),(1556,113945612425733335698653254),(1557,102762089264516541343498245),(1558,1022571721747150195846537592854),(1559,12544330956260780974100),(1560,990910679707459780),(1561,103367511432038939215175750),(1562,1148550411634393254),(1563,27038928898791782923768526340054144094597372084240),(1564,102763306790158905553362969),(1565,89464680070535919931039782),(1566,3726625148993387438105),(1567,309519165702261730006217859080),(1568,31133566426172603503026198),(1569,9408960997608574730390),(1570,65304004585526153747135320181203599366),(1571,136904701427878),(1572,255046176679849920945535090713),(1573,9187446939738518765720),(1574,1022574139008421547254860931097),(1575,4605438757239141006403171110384577788753887270),(1576,421996660355358394052522362193109764456468),(1577,113945612425733335698423846),(1578,1855549573843034185),(1579,14020088505352952971324),(1580,1607851595344445528),(1581,299617156803705809000379121700),(1582,886458763938104537795170590761),(1583,1148555360108077215),(1584,1148555359906701527),(1585,1139531664621248625),(1586,107598382910851808959569961),(1587,299612925305010656780795355165),(1588,217903743264660562530653118484),(1589,881506399096678750456002289700),(1590,13134568225872583958569),(1591,108203214755541699262816303),(1592,13208400242012188368963),(1593,36573991008492346287743012),(1594,299617156656059768576068075556),(1595,7221379652282700511306904238661652),(1596,1139548160853287117),(1597,36573843380488864300179485),(1598,36573843362459620370456612),(1599,6715371477258046119973),(1600,777463219196379063835288641562),(1601,16845856892),(1602,84628386370159656816549908),(1603,954846687443263509),(1604,12544348967910376710169),(1605,1148553160010981566),(1606,9372031483412445790382),(1607,13208440776058035019814),(1608,13134590743870720876589),(1609,13134644792563942072356),(1610,1148555360443703471),(1611,1085497266058690705),(1612,990910679573217414),(1613,130307430449349),(1614,139104999669853),(1615,936859236700815369),(1616,905332389906620425),(1617,9297933700459336785973),(1618,77078245480485829914345686),(1619,93091900251237576618647572),(1620,2150185509078721673959301611405318),(1621,16711876734),(1622,15385147574504645165116),(1623,1603340847951945795),(1624,13134568225872584187940),(1625,16712130686),(1626,107598235323386771469148165),(1627,1139548160450330797),(1628,8449581680390569533588),(1629,37782732347126299540922406),(1630,9187519003929760678056),(1631,29319661241962540181110813),(1632,31133566412661804620914708),(1633,9408852908468738457753),(1634,140204712829085),(1635,1148550411903025342),(1636,7221379654700699738004498948890644),(1637,11400632832487955669028),(1638,68916889258322026468835528),(1639,77078208492409444191617176),(1640,1148553161084461231),(1641,6715078761425551040537),(1642,846779546028294298),(1643,12544200349672429264915),(1644,102762089264516544363667481),(1645,1265544484197007380),(1646,564555667839405557962009550873),(1647,139104999809212),(1648,8412670144302153113621),(1649,1080989268317118505),(1650,1080990361453371433),(1651,2535581005433407739084799790620697),(1652,11437373172956055117849),(1653,1108016364579774630),(1654,9298276037813899034733),(1655,1139543211976794269),(1656,534852968530387177594783252633),(1657,1396170314471628838),(1658,15385071002865149321257),(1659,217895582830901704302031716372),(1660,495231025565569714135125794841),(1661,10330573032681254363156),(1662,136904298897534),(1663,34155954888289009623515181),(1664,32644797613770723155132457),(1665,11437512780695071825939),(1666,8117414157133011845148),(1667,8449581680390435315910),(1668,299617156656059774624187260953),(1669,89464348029142592689324040),(1670,93096623225728386392686612),(1671,11437445230550092947478),(1672,1582206226354241226135316910358532),(1673,1139540463197839517),(1674,11363464594522804396052),(1675,117108257234972),(1676,9261373532570748764310),(1677,2048741264040418498981349084528648),(1678,119857371897885),(1679,3456776132010745004018079223040450416768843780),(1680,846786653983331405525146026057),(1681,609133602644441523650286567576),(1682,1139531664621174828),(1683,218258830065735),(1684,16980476091),(1685,102762421292397422382063641),(1686,139103053717532),(1687,1967574486820059665611604044750868),(1688,1148555360108077239),(1689,16980516964),(1690,13135149190224514818089),(1691,16711868512),(1692,7821874390950945824793),(1693,85765463941141),(1694,990910679707459718),(1695,11363577188362450542617),(1696,107598567396306946577735716),(1697,564565343267803087557919940633),(1698,8855400992228812464213),(1699,132507057823868),(1700,132507057365116),(1701,1784998138066094600612136402190344),(1702,139103053717600),(1703,32644797613767974376046633),(1704,9224480051020600803506),(1705,12544749822364489580629),(1706,41376846144461750969346174900471300121),(1707,140203773485158),(1708,13208400238713586335751),(1709,1026930674324283495),(1710,1121505171081592934),(1711,16845856894),(1712,136904567349460),(1713,108203325431499792375685158),(1714,31133566376635756515336233),(1715,623990696393527666154492207129),(1716,139104060530908),(1717,5111783783176489839052653454598169),(1718,1108004270019068039),(1719,117110136283164),(1720,18740564061042715864014870),(1721,9187451444438664528022),(1722,1121514519010918552),(1723,132506520682620),(1724,8892326058906917347473),(1725,14610298713230186733602),(1726,9187446939738652983448),(1727,8458299655575545665782958380056585),(1728,120960776315014),(1729,7969930299079092404295),(1730,128658230165717),(1731,13134568224770857787428),(1732,92367097765989),(1733,109959283810405),(1734,1026930674324283433),(1735,1139543212245655771),(1736,94905362591999278646140963),(1737,107599010095646715792498733),(1738,1148541614467563707),(1739,15237708709559267434515),(1740,1148555356215328902),(1741,11400511223751936237593),(1742,1148557009375502556),(1743,26297272793356932942659609),(1744,123160269340827),(1745,140204577882170),(1746,703179261901438377002587602964),(1747,89464680070533170950643750),(1748,1148555358362910816),(1749,12544200351321898524692),(1750,1148557009375305885),(1751,16040419373),(1752,299614134341569300789794873380),(1753,299614134341569300789794873389),(1754,12214247475),(1755,1144051208979202120),(1756,227807566732857313112659238932),(1757,1085498367449628877),(1758,140203907399782),(1759,16710811720),(1760,124824837894019089818902553),(1761,102266795630643),(1762,881447464110546499220133027885),(1763,347130056165935469746673129943061117714612),(1764,9408924953961839796325),(1765,15385147555261647659033),(1766,10367633167212649619481),(1767,1053966022695166087),(1768,15237402452140222750745),(1769,9187446939737444778110),(1770,9408960992110882242712),(1771,136903762026592),(1772,11437409201753074081823),(1773,76171477256735468108972120),(1774,126459139006569),(1775,12282404984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d452f840b0cd1 0x19ac37487ed0142 0x3cc19e84550b02 0x19a62338af488ab) (w 0x69c50746e98b02 0x27b44f585e50ae6 0x369e10f8da68ae7 0x280a6f0c4cf082d)) (q (w 0xfc4569842501ae 0x11b46184de3888a 0x379e34486a49bcb 0x37a61ca839f0bb5) (w 0x35026f5c73315f1 0x37b613587c30c52 0x37be3d1860315f1 0x19aa24dc4670935))) (q (q (w 0xf3c5474df188ca 0x29c6034df38902 0x328e15c8ca29beb 0xb5403481d719a9) (w 0x65415a826499ab 0x1a3456f4df78492 0x32f61468cbc95bf 0x91c0d3850115d9)) (q (w 0xf9c30a45018312 0x88c10d8a3a9bf3 0x37366e68df49bf7 0x10aa221cc150885) (w 0x14fa60acc4d0d5e 0x14ac6608ab506e2 0x278437685850322 0x10aa626cb590eba)))) (q (q (q (w 0x2bc46e08c2d12f6 0xbdc415497b81a6 0x1841f38c8c985b 0x1c40ab4c8d810a) (w 0x18b43b6827c9bfb 0x1ed62bc87b48c5b 0x1c62613c3dd184d 0x28461f88df51422)) (q (w 0x1a7c38185b71181 0x2ac47d45b78ffe 0x26c404d840a91f7 0x2cb452f89d7179e) (w 0x2e8468f409b8b0a 0x26c39f440b849e 0x26e0198459156a 0x2d624d8c5830cd5))) (q (q (w 0x2cb632285831402 0xd8c0168c450f01 0x69c0d18137078e 0x27ac13e8b55033e) (w 0x10a43ad87f70de2 0x34c1f887eb15e2 0xf1e216836886c7 0x15e45a98b830385)) (q (w 0x2f3e0528c06885b 0xc92071c4ef01c5 0x2ce455a4c078cee 0x2ce6295833d0b0a) (w 0x18b629581a70c59 0x712622c1890381 0x37d60188d1f8446 0x150a0dcc1b916f9))))) (q (q (q (q (w 0xeae2da81e90756 0x29da5bec3a11b01 0x15ec6d94d8185d2 0x3cc32188e49b67) (w 0x35c60698d709bff 0x27f44c48dd10ead 0xafc43f49899aca 0x220c3fd4dd191de)) (q (w 0x2f944a347fb9ba2 0x2f966e182649107 0x26226e8c6531839 0x20645448a4b0572) (w 0x207c42188511046 0x26261788aab060a 0x9f413c813301b5 0x38061718a7081b7))) (q (q (w 0x1dac383870f1655 0x16cc3e24b2b8ed2 0x2fee1af8bfa8f8b 0x2b3c08281071249) (w 0x25b2492c67d054a 0x296c0f447c58f8a 0x296e0c4821f04d6 0x16c1af87390371)) (q (w 0x314400480710de6 0x3c40778cfb0406 0x33a413e8add04d2 0x27ac5788a1f0de2) (w 0x91c079879b0f4a 0x2d12004c0d3015a 0x3345d141b98946 0x5fc0c589d08e73)))) (q (q (q (w 0x2e8e2f58610968b 0x2c0e52f87ff1605 0x19042ba835f12f5 0x10940668a0292f7) (w 0x335409340cd884e 0x197435d442585aa 0x31462348be89407 0x3ba6cac3051b29)) (q (w 0x26e2701c0cf0296 0x27ac0778cfb025e 0x1fdc37887eb15e2 0x2afc35e412f819e) (w 0x341a55fc65d09f6 0x253a702c3e308f6 0x2c242fe86df020e 0x6e4093494f93d6))) (q (q (w 0x38262c18df09c0f 0x2c323f2c25b0fc9 0xcc5a74b0d843e 0xb8c6024b4f88c6) (w 0x136c2e38b249c17 0xa9e12482a6964b 0x1ba612481950dd1 0x16be32e8aab0b5d)) (q (w 0x383612482b904c9 0x383e34482d10d49 0x1af265bc2e3196d 0x384632f86830616) (w 0x36ac4a5819913a5 0x6664eb8b57082a 0x2ec2114c2290a39 0x1844307823307c6)))))) (q (q (q (q (q (w 0x28fc41282a88467 0x147634786bb0d7a 0x16cc3758b651415 0xf0622d83c0904b) (w 0x2d5441d88e90eb1 0x1b2c426475993d6 0xc4c42a8ab70cb2 0x18c02e80650e02)) (q (w 0x23a641180210046 0x2ae44e9c6c310a1 0x84011831310aa 0x1c044748659109a) (w 0x208c031805d00ca 0x1a9457587de91d3 0x23a4361885105a2 0x194380831310aa))) (q (q (w 0x84011806300ba 0x208c32c884d0c5e 0x174032870105fe 0xa0a189c82300c6) (w 0x1c0412e831305fe 0x18c02e80230042 0x2afa189c82300ca 0x2124583830b186a)) (q (w 0x1b4436786c3107e 0x23a601280230042 0x23a451fc28d1099 0x208a474c8511046) (w 0x151c4214bb1850a 0x385661e88429c27 0x1e0c33585771031 0x270461a87ed0512)))) (q (q (q (w 0x1b0c4248b0704ce 0x2b4146884d0d9e 0x940118a89088e 0x28aa70bc0f31076) (w 0x6244218a770b96 0x15dc1d08af50322 0xa043c188190bda 0x1fc46458c350512)) (q (w 0x20fc4248b070616 0x1b4436786c3118e 0x385c4b1828d109a 0x207c12482b90516) (w 0x8c42888e91762 0x194031805d004a 0xe82140c3131046 0x164c05f86390fce))) (q (q (w 0x331454087f11916 0x2c1c589830b1526 0x126c41747e7899e 0x2e7c1918843149a) (w 0x2f0a3f8c4cf0d4a 0x1a1414183a10636 0x1fb43f886370d0e 0x26ac40d8b011382)) (q (w 0x2a243f386c91092 0x84144828b1032 0x133c18988230046 0x2ec440f80f30502) (w 0x1fc62bb8d088fcf 0xa2c40c8a891066 0x2abc3c180f30512 0x2ec46628d31103e))))) (q (q (q (q (w 0x1b2c4248b071626 0x208c3f38ab70daa 0x208c51f82810626 0x27042c48a568fcf) (w 0xadc05982671032 0x924144828b118e 0x207c5618aaf01e6 0x21345d8830b027a)) (q (w 0xa041898823051a 0x4f658387e7106e 0x208c09e86c9147d 0x206470a881e827b) (w 0x377c544882f13aa 0x199c1488b21051e 0x2fdc557428f906e 0x644543866a8b13))) (q (q (w 0x9244ea88430b06 0x20dc22f881f015a 0x23a4144881891d3 0x21345d8863f0626) (w 0x1f9c09e8849051e 0x2042147c8230502 0xa3e411828f0516 0x17b46458c790741)) (q (w 0xa3c5838a810616 0xa04411813d1092 0x1b242e68848827b 0xc6c269884d0d52) (w 0x1a1414183a1051a 0x4f431b8b130d0e 0xa0441180230042 0xa0e3658a3e827b)))) (q (q (q (w 0x2adc14088231626 0xa0c411428f827a 0x29da141c13d156e 0x2c04159863794e2) (w 0x37c43fb8a1f16c6 0x212469887830aee 0x2064544884d0daa 0x2c1c144828b051a)) (q (w 0x2ec440f80f30506 0x20dc14083131046 0xa3c09e8ab70fce 0xa0626c83a0827b) (w 0x1fc2141c2e5155d 0x207c40c8a89118e 0xc4c14282890516 0x198c3c186650c7a))) (q (q (w 0x208c09e8659109a 0x135c41f428f955e 0x213431786cb0d4a 0x4f432f88550cb2) (w 0x274c14782e51046 0x197c42a8659109a 0x210a09ec823027a 0xb8453b428f93aa)) (q (w 0x19665b584188627 0x7c331c23d0391 0xcc34b47e78046 0x1fc632e843c8d2f) (w 0x1662411cb1315c9 0x100421e86b90c72 0x845838b130cba 0xe822ccc83b004a))))))) (q (q (q (q (q (q (w 0x4a409280510226 0x31d403981c28227 0x28ae14a881e91d3 0xfbc1f887f11075) (w 0xf323f8c0250042 0x11d45354a3f876e 0x1662526c01f0042 0x166641d8b0709f6)) (q (w 0x2062538cde710a1 0xa541498a890e46 0xb8402a4723827a 0x2e7e15b8a4696d7) (w 0x258c408847f14d5 0x7c01080b3014a 0x25c032806300ba 0x2ec62568daa94d7))) (q (q (w 0x8c61938231053d 0x540778dfd01e1 0x1ea440c4bc39062 0xb540894c79905e) (w 0xb562e683a08227 0x30d411e85451bb5 0x2ae442886cf1092 0x940118305064e)) (q (w 0x21522a2c2cf0cce 0x10fc2a28d1313a6 0xf0c1db83bd0a52 0x174167812900aa) (w 0x6242bb8c7c876f 0xef45888818877b 0x4f40128b890f06 0x10fc16e83c3103e)))) (q (q (q (w 0x45c29481250246 0xaf4031839507be 0x21243618b071496 0x17c456f45458d9e) (w 0xef440c49d38cb6 0x1fac4bd88110532 0x274c3c185750cd6 0xb7421f882f103e)) (q (w 0x484200852316ce 0x15141d0805509f2 0xaf43678b071092 0x1914031805d0d86) (w 0xedc525881b027a 0x1aa44f981208a8b 0x1742a2885105ca 0xa7a1dbc3b700c6))) (q (q (w 0x28fc0f681670392 0x8467786a915ca 0x9c402e8023003e 0x14940908667027a) (w 0x44c08b84a50372 0xedc170812500c6 0xa9415c881e82cf 0x1fac4f584e30e46)) (q (w 0x20bc3c185750cd6 0x23245b389d305e2 0x1b3c58388490802 0x59c42886c30cee) (w 0x6e408b8523087e 0x93c17081250206 0x18c1db81131496 0x45a089c13d0c8a))))) (q (q (q (q (w 0xb844648125060a 0x154448416780c6 0x1b3c583884902ce 0xe5c031805d0d86) (w 0x45a0b3c113073e 0x154094812305b2 0xe7c0b388510862 0x18c02e8113072e)) (q (w 0x2c5c5c488448227 0x943e38ab1105e 0x2f0a094c16b0226 0x20ec46382f301a6) (w 0x30c5d08c510eb2 0x1c743f681291512 0x1d5c3af89c113d6 0x212416e881f13ba))) (q (q (w 0x214436186cf160e 0x94525824f05ca 0x46409e864504e2 0x5ac08980970a16) (w 0x2d12094c2cf0566 0x12ec256858f04a6 0x221c0ee8c750e46 0x1f9405b88c70e5a)) (q (w 0x140440f8a2b119e 0x1e0c40c81a70aee 0xc9c61a8217047a 0x21246ca83051076) (w 0x5436186cf160e 0x9401188291062 0x46409e864500ca 0x5ac08980970a16)))) (q (q (q (w 0x4a4538881b0252 0x59e0948c62816f 0x2d9c0ca8565105d 0x24c40dc881f106e) (w 0x210c343812705d6 0x17342e383a100aa 0x1740b388490f62 0x206c0b5813d0c8a)) (q (w 0x4a4354859d016e 0x233c1b1866a82cf 0x206414f87a90aee 0x3f411e87831512) (w 0x20a400a8327186a 0x199c13880250046 0x93c09481130c8a 0x212409e80b71496))) (q (q (w 0x2c1c5da883b0d9e 0x10fc0b388510d86 0xf0c5ed816b0a52 0x45c1ef8b93024e) (w 0x4a40b580630742 0x21243618b07016e 0x7260b388510d9e 0xa943b98a310cd5)) (q (w 0x77609e824f0c8a 0x7741788391064d 0x10fc41781030aea 0x14945b38783024e) (w 0x13e44e980550a46 0x4a40b5805d072a 0x2dc52582bd0cee 0x21243618b071036)))))) (q (q (q (q (q (w 0x40e0b388510d9e 0x724093839700a9 0x17405b8103022e 0x2de094816b00c6) (w 0x287c39189f5103d 0x19ac3f587f713d6 0x20bc41d824f089e 0xf8c63082331496)) (q (w 0x2e442f68783060a 0x17dc46482370b7e 0x1b3c58388490d16 0x8c21888510d86) (w 0x25c09e8645004a 0x2dc094816b0226 0x212418288c88207 0x1b0c3678117160e))) (q (q (w 0x2c3c0288851024e 0x4a40b580630742 0x2142028c103016e 0x1b24361884919de) (w 0x12343ac87ea8207 0x15d4127866b1512 0x1e0c4178a4b01fa 0x2d9c42882f1060a)) (q (w 0x199c54e88c913a6 0x4a4089813d0c8a 0x10840b58523087e 0x40c58384f90802) (w 0x30a08bc051016e 0x11ec242885105d6 0x45c42483cd0d9e 0x1a3427c85230a4a)))) (q (q (q (w 0x1441ca8103160e 0x1740b58113016e 0xa4c1f18c7880a3 0x1e0c09e82371722) (w 0x20ec01280230bee 0x2de34585ed18c2 0x40e22f897b18a9 0x13a40908305198d)) (q (w 0x2bc44eb875b1aa6 0x4f403187eb0fda 0x20ec16e816b094e 0x15434585ed18c2) (w 0x207c5158a89016e 0x2124268883700f2 0x21443618b070d9e 0x135402e8dcf09ae))) (q (q (w 0x16ec307405580a2 0xf8c02a866b1bba 0x117c41d8103105e 0x17b4544878318c2) (w 0x2124515868b0bee 0x1b0c3678079160e 0x135c2688851106e 0x9401180511b9e)) (q (w 0x177a028c13d0c8a 0x2de6ee80558be2 0x2c1c36a8849180a 0x1b4442882e50d96) (w 0xe82089c051156e 0x2a1208bc4cb09ba 0x210c40f80ad032a 0x26ac6ce82eb1036))))) (q (q (q (q (w 0x4866628837027a 0x45c094c5bd1469 0x19ac3fb8a1f0242 0x1b54424813d0c8a) (w 0x20dc22b82e51626 0x2c1c3688851198a 0x44c0288ab70d96 0x16740ca85e88243)) (q (w 0x3674354881b1086 0x297c09481171356 0x2044515866b0fda 0x44c02a87830242) (w 0x3314172883708ae 0x1b2c4288849160e 0x14455b86d10daa 0x2112028c13d0c8a))) (q (q (w 0x940118d01186a 0xb0457b813d048e 0x26ac40d8051155e 0x2b9440f8d9d1086) (w 0x1f9c40c41138d06 0x6cc1d041138226 0x324435f884309f2 0x2124032878307a6)) (q (w 0x10fc52488c6822f 0x371c1da88431b66 0x45c32d8c8b0742 0x167416882711586) (w 0x2784171881b1526 0x1a9415989dd0eba 0x1445578a6b027a 0x2b9440f86d5107e)))) (q (q (q (w 0xc6c34181131092 0x2062089c6830d4a 0x8c00f85830cc6 0x1aa2090c28f022f) (w 0x2b9416f868705aa 0x20ec52688108253 0x1fdc335844508be 0x48406289dd143e)) (q (w 0x29ac09e8645106e 0x26ac40d881f0582 0xe820b3c051155e 0x28cc1cc8b8709ee) (w 0x20ba0d9c0250042 0x20ec463844f0bf6 0x4a40b3843f0366 0x1b2442486cb107e))) (q (q (w 0xd520d9c11310aa 0x45c42185c71b1e 0x27043f681b30cd6 0x29ac160816713ba) (w 0x26ac40d8129103e 0x1b243658849107e 0x4f4322811310aa 0xa02089c051155e)) (q (w 0x8f45d441678992 0x9400f83870c2e 0xb7c0c4881e8367 0x20640d38a3518ea) (w 0x8dc11e87831036 0x183c30b85f1042e 0x2c1c0d9813d0c8a 0x134c55b86cb08ae)))))))) (q (q (q (q (q (q (q (w 0x20dc1d983b9077e 0x2e020e4c11302ce 0x207c12380b313be 0x129c557813d15ce) (w 0x1fc422b849d00a2 0x131455b86cb160e 0x44c0b388370932 0x207c08b8c7a83bb)) (q (w 0x204208bc051155e 0x8ce05381ed852a 0xa060288aaf110e 0x171c4218117016e) (w 0x1b2c583840103ba 0xe842628499156e 0x59c41b84a70392 0x134c1d041178226))) (q (q (w 0x45c4244167898a 0x44c0b38ab70daa 0x34a40ed859a8227 0x2c1c2de85ed196e) (w 0x19436a86cb1092 0x29da08bc1130d0a 0x66416088431c16 0x117c33587ed0ec2)) (q (w 0x31ec41d8a4d1512 0x207c0628a6b0242 0x19144148831002a 0x163c0288aaf027a) (w 0x133c41b84a70226 0x16f44e68117107e 0x1662062c1130d0a 0x20dc25382df0502)))) (q (q (q (w 0x15c408b883f099e 0x1b2458385f70f06 0x212408980250046 0xadc48d4121818a) (w 0x13ec52587f10732 0x29ac63d883b1b2a 0x15c4090881f048e 0x1b2458385f70f06)) (q (w 0x8c01080c51092 0x144557813d004a 0x133c41b84a70226 0x1a82062c117107e) (w 0x44c34281178b7a 0x35a40894121818a 0xb0467f4167818a 0x17142e0881b1086))) (q (q (w 0x2c1c2fb878302ce 0x91c09088490d92 0x1a140628ae5103e 0x4f401280230226) (w 0x332a062c051155e 0x44e1238a05032a 0x19143df89eb0e45 0x2062090c83b027a)) (q (w 0x44c40f8c6d0526 0x2abc0628851058e 0xac20b3c13d00a2 0x9141278701060a) (w 0x4f4032806300ba 0x31442886c3160e 0x44c40f81670242 0x165c3c18c611086))))) (q (q (q (q (w 0xe7c2fb85ed0b76 0x2c1c09e80250046 0x2124368883f0d86 0x2144163859d0d9e) (w 0x4860288aaf018a 0x21243618055160d 0x66606288510d9e 0x9421f8be9118d)) (q (w 0x1b0c583813d04e2 0x31442886d1107e 0x20bc70289628393 0x13e420087a91912) (w 0x1fb42e489d70742 0x15dc0e4866b1bb6 0x206454481990f06 0x1740128293052a))) (q (q (w 0x1914333806500c6 0x2c1c0288aaf027a 0x2124368883f0d86 0x48406288510d9e) (w 0x113c41d41dd9036 0x20bc66183bd0503 0x6642fd81710f06 0x199c1388819053e)) (q (w 0x1b4441f86c3160e 0x214416386cf1092 0x207c0288aaf018a 0x8c00f8663027a) (w 0x214440d86cf1092 0x7220eec1dd018a 0x27043f6866b0532 0x29ac68089dd1032)))) (q (q (q (w 0x4f43228247058a 0x1b4441f8051155e 0x20da147c0c510a2 0x19ac23d87ed1b96) (w 0xf8c54481c90a42 0x69c3ed882f0bf6 0xa3c40f82931032 0x13e44e984010f06)) (q (w 0x172c1d08843016e 0x4f432285bf0ba2 0x1b0c5838051155e 0x1b3c42486d1107e) (w 0xa3e2ce80c510a2 0x20fc21f8a490391 0xac606288510da2 0x2c1c012802306fd))) (q (q (w 0x214436788490d86 0x59a16ac62f018a 0xb543c1816798b2 0x172442180b70562) (w 0x1a3434583a107be 0x1674147881b03ba 0x1b0c583813d0c8a 0x1b3c42486d1107e)) (q (w 0x59a0eec0c510a2 0x191442180b70b66 0x21243618b07027a 0x59e06288510d9e) (w 0x2064417823d14c9 0x1b4441f85770aea 0x31442886cf1092 0x1b3c3f38848851f)))))) (q (q (q (q (q (w 0x2f22158c0c510a2 0x365455f8a4b05e2 0x1b0c583813d0042 0x31442886d1107e) (w 0x1ea40f642d58f06 0x322441b41ed827a 0x20bc2fd8e051512 0x207c16a883b03da)) (q (w 0x275c1588819077a 0x19ac3f587ed13d6 0x4f4322802502ce 0x1b3c42486d1107e) (w 0x2abc0628851058e 0x7743c1828f00a2 0x20bc661828082cf 0x2c1c0e485fb02e2))) (q (q (w 0x2124368883f0d86 0x7b606288510d9e 0x940118c3502cd 0x1b3c42486c3160e) (w 0x59e0f680c510a2 0x2c1c14789351089 0x29dc11b81dd0d86 0x2144367884902ce)) (q (w 0x29ac1334281818a 0x2abc09e8247058a 0x2144368883f00a2 0x1c8c3c142b1818a) (w 0xa4c40c82d51076 0x1fdc50f82b1103e 0xa0433587eb13d6 0xb660f6813d0c8a)))) (q (q (q (w 0x178441783e30c25 0xb6431485571ac6 0x1e0c0d382d51076 0x8dc0ee86d1107e) (w 0x27b44f586cf1092 0x207c14988190fd6 0x19ac3fb8a1f0562 0x7b409e86450502)) (q (w 0x59c53b80c510a2 0x184c1ef83a083db 0x7b42fb85f113a6 0x7740b38a77046e) (w 0x1b0c58380250046 0x1b3c42486d1107e 0x36ea0b3c0c510a2 0x32ec42181670766))) (q (q (w 0x6643c1813d034e 0x206410b82371036 0x21443678849047a 0xc7435f41dd818a) (w 0x59c3618b070932 0x1ef20f6c0c510a2 0x166a140c25b0596 0x7b41d0868b0b76)) (q (w 0x69c65d884303ba 0x140440f828103b6 0x20642bb881b027a 0x85c0cc8783047a) (w 0x18c028816715d6 0x8dc03286c3160e 0x31442886cf1092 0x210c4ec816683b7))))) (q (q (q (q (w 0x1e0c09e81a71976 0x85c11b881b0332 0x76c305823d1032 0x31442886cf1092) (w 0x2c42db87ec83bb 0x1114443866b013e 0x126441b84010fe2 0x7741d0848f0986)) (q (w 0x93c33b81db0bda 0x140440f82811496 0x206c40c82c70aee 0x5410b8237047a) (w 0x2abc09e86451062 0x1b4441f86c3160e 0x31442886cf1092 0x1440b38aeb094e))) (q (q (w 0x76e0cc878300c6 0x207c0288233155d 0x314428816700f2 0x1e7c2ce828e83bb) (w 0x19dc15f81dd110e 0x111440f82811496 0x20dc20087f100f2 0x2c1c55784c30932)) (q (w 0x2144368883f0d86 0x59c57584a7018a 0x6643c1806300a2 0x2dc2dd828e83db) (w 0x1b3c42486c3160e 0x6643c180c510a2 0x16fc090881a816f 0x2c1c34586cf1092)))) (q (q (q (w 0x48606288510d86 0x72c3f584e30545 0x19ac1278677057e 0xc142278a4b0b36) (w 0xf8c663882f05e2 0x2dc09086130a2a 0x1a2c2f68c611076 0x144557813d0c8a)) (q (w 0x1b4441f86c3160e 0x31442886cf1092 0x2cf2028c1db02ce 0xa5427d81c90fe2) (w 0x77440f88871076 0xefc41b81b300f2 0xe8426683b30772 0x59c25381ed00a2))) (q (q (w 0x1b3c583883f1092 0x31442886c30da2 0x310a028c13d0c8a 0x14442680250042) (w 0x31614d8818816f 0x20bc02a87830f52 0x4f424384831512 0x2dc41d8051109a)) (q (w 0x14442686ab1956 0x312c3d4883a80ab 0x4f413880251512 0x2142090c051109a) (w 0x284465d8aaf1b5a 0xd4441d881b1086 0xe1c23b8217046e 0x2e9454488370c2e))))))) (q (q (q (q (q (q (w 0x7c14e8c1d07ba 0x2e243c181a70ca6 0x4f40128051109a 0x29da0b3c7e71032) (w 0x207c0c682dd028e 0x1e1c61e809b155e 0x26e09e8831002a 0x8dc40d81890d81)) (q (w 0x51e09e8247042e 0x374c41b809b1c25 0x1aac54487a91076 0x21341388b890f06) (w 0x206409e802500a2 0x2adc0b3882f0fce 0x144426829d00aa 0x14414b884c80ab))) (q (q (w 0x6661cb8c268137 0x4f40d381470c21 0x20420a3c7e71032 0x207c0a380ad053a) (w 0x1942a885ff0136 0x1444268055072e 0x51e62388448137 0x213401280230136)) (q (w 0x8c623409b80a2 0x6ce028884d004a 0x1f9c40c81210f05 0x20bc028884d053a) (w 0x26c4b181b30332 0x194031805d00aa 0x8c2bc814680ab 0x26e028884d004a)))) (q (q (q (w 0x207c363812910a1 0x210c0b38c1710aa 0xee41a88837156e 0x1204241883b1512) (w 0x2e9423b8489070e 0x206404d882f07ba 0x9400f80550fce 0xe5c028884d027a)) (q (w 0x48614b881e80ab 0x1c04694885115ae 0x194031805d1166 0x1f443b68051109a) (w 0x69c64787cd14be 0xa744264129827a 0x4a4709414780a2 0x9401185610f06))) (q (q (w 0x1941cb850910aa 0x21420b3c0551092 0x22cc36287011a52 0x194031805d13d6) (w 0x86c61b4199827a 0x66439e87b51bea 0x117414b881f015a 0x20c40108a33106e)) (q (w 0x21540d380251052 0x4f43d4883b0cae 0x21120ccc051109a 0x2dc41d87a91472) (w 0x2de028884d027a 0xc7418d81df14ed 0x1aec0c483050393 0x10e441b863506ca))))) (q (q (q (q (w 0xf4c3d4883b1466 0x2dc55b8a390f06 0x540108297103e 0xe5c09e8065004a) (w 0x59c32980551092 0x280a0edc051109a 0x2c2a0eec3050d1e 0x87c5578a7705c2)) (q (w 0x1c743da888b042e 0x21243b4876b0dda 0x77e09e81a700aa 0x26540f6c6d310a1) (w 0x93c0ef8afd05e2 0x1e0c1e981dd1496 0x11b455b88370422 0x9c40328025199e))) (q (q (w 0x6dc02a8849072e 0x39c028884d02ce 0x21120edc1db027a 0x76c41d87a91582) (w 0x144426813d04e2 0x1aea0edc36f036e 0x18d45fa81dd0392 0x298421c878307a6)) (q (w 0x94011802108ee 0x194c424813d00ca 0x482011c051109a 0x1444268ab7182e) (w 0x76c41780231076 0xe5c02a8167027a 0x207c19c8aac8393 0x120c1ed8297071a)))) (q (q (q (w 0x8c41d81c9088e 0xe5c028884d003e 0x15fc0ed882f02ce 0x2622011c0551092) (w 0x141c65286bf0d06 0x120451983d31106 0x8c4b18c1f052e 0x17401280210a6a)) (q (w 0xe54138806500c6 0x194c0db8055072e 0x39c028884d02ce 0x8e0ed882f027a) (w 0x20bc011854d1085 0x51c408402383b6 0x2132011c02300ab 0x3120a3c0510536))) (q (q (w 0x8e028884d0046 0x2112062c1471031 0x940db87a90422 0x144426813d04e2) (w 0x8c2e981ec82cf 0x278c6e241c9956e 0x1b34411881f1bee 0x175c707881b1496)) (q (w 0x72442186d310a2 0x2adc01183bf0b3a 0x210c61e81208393 0x21243f385c91032) (w 0x8c028884d0392 0x1ea4062412180aa 0x20ec09e81b30f06 0xefc1dd8de50367)))))) (q (q (q (q (q (w 0x18c09089630046 0x144426805d00ca 0xe1c417405580aa 0xeec012801f00aa) (w 0xe1202ac023076a 0x2134012801f0906 0x8c1da83bb00a2 0x352c525412180aa)) (q (w 0x29c40f82ad048e 0xa5c18f832308ba 0x35b441b86390c6a 0x2dc1e886571466) (w 0x20bc09e80250066 0xa7454485210242 0x45455781490042 0x144426852902d6))) (q (q (w 0x15401183b5077e 0x8e0628063072a 0x2a2205bc1671031 0x8c24384730366) (w 0x20bc02a8051109a 0x15441b540238242 0x3162a8836c80ab 0x26da08ac5f10f05)) (q (w 0x15743c141218aa2 0x6ce2b1878282cf 0x1e0a0e4c55f0f05 0x15441e941db8ac2) (w 0x7b632a878283bf 0x1e0a108c6610f05 0x17ac3c142338cb6 0xa3e2fc87828503)))) (q (q (q (w 0x1e0a158c5f30f05 0x28e43c142d586ce 0xb8662f878285b3 0x1e0a175ca950f05) (w 0x56c3c14355983e 0xd9e3c5878282b7 0x33921b5c5510ad1 0x1a443c1436d8aa2)) (q (w 0x5960b2878286ff 0x22521c6c551116d 0x154451143918aa2 0xede2738782873f) (w 0x1e0a1e6ccbd0f05 0x154410743d39746 0xf762a88c8c841f 0x220a200c0511099))) (q (q (w 0xa5c46f405180a2 0x1f3452f8a750863 0x100409487cb0b3a 0x2458c4129827a) (w 0x111c1f8833911be 0x1e344b18389052e 0x20c400a8a21151e 0x194031805d004a)) (q (w 0x100400f829d1512 0xd540434389827a 0x2c1c1c4876f0252 0x293c011802500a2) (w 0x2aba028c401053a 0x25c052841f09a2 0x1e3406984511a36 0x237c61e89631896))))) (q (q (q (q (w 0x943b78359052e 0x8c032806300ba 0x27a4019813d04e2 0xa745448a4f00a2) (w 0x87c28040878802 0x17042e1800314ee 0x13dc0cc88df0742 0x1e341cc8be9052e)) (q (w 0x26c04383cd0f52 0x8c012805113d2 0x2a24527813d04e2 0x8e2008021053a) (w 0x24ec1e687a90f19 0xa745448a4f027a 0x94200808313d2 0x8e0a3802314ba))) (q (q (w 0x2469588f70edd 0x20c400a829311be 0x1e341f8843f027a 0x258c24189e908e6) (w 0x174032806308fa 0x100401184871512 0x1e344f48a89016e 0x8c2398483090e)) (q (w 0x62452840238802 0x14345b082690006 0x91c056876f0012 0xfc414b88df182e) (w 0x293c2008831002a 0x8c55b8459027a 0x174032806312c6 0x1e346b08400802b)))) (q (q (q (w 0x219c4f44023802a 0x237c011876f187a 0x1004012801f052e 0x1940318963149e) (w 0x5600a878d00ba 0x29da011c6d314b9 0xa7454440518a92 0x56200801500bb)) (q (w 0x94010846d1ae5 0x2dc3c640218802 0x100402e80150042 0x6444f7876480c7) (w 0x1dbc13e852b0ade 0x7c5448a8f01a6 0x843c68651004a 0x100403189e90902))) (q (q (w 0x91c52781a7002a 0x10c4200829d027a 0x18c4f483550802 0x560a38401002a) (w 0x7e312862b0f3d 0x1afa010cb5f0d3d 0x20da012c5f5061a 0x10fc22f88331bc2)) (q (w 0x545448333066e 0x178427486b280c7 0x31c2b3878d087a 0x179c57e8b550336) (w 0xcd44f588091166 0x19f417b824f066e 0xf9c01d4065802a 0x20e1698de68077))))))))) (q (q (q (q (q (q (q (q (w 0x5449f82591b31 0x3cc32288df010f 0x120420d409b8d06 0x6242c68668816f) (w 0x1ba2094c2b50492 0x136c5cc413d856a 0xb0468a414785ca 0x9661b087d28333)) (q (w 0x1592169c45f0cd5 0xaec4924389831a 0xf362278b148743 0xc0a200c0150f29) (w 0x5456c4303802a 0x8e600a823888ef 0xde21cdc0150735 0x545554379802a))) (q (q (w 0xc1e00a830688fb 0x8d221bc015086d 0x5419b4235802a 0xe7600a839c866f) (w 0x2012199c0150665 0x543a14487802a 0x8b600a822c8913 0xd9a034c01500d1)) (q (w 0x5464c4367802a 0x8ae00a822a891b 0x1e620afc01502bd 0x54539448f802a) (w 0x132600a8d3c894b 0x1092265c01519a9 0x542d74425802a 0x265c2678de6802b)))) (q (q (q (w 0xff4108863a899f 0x13760f085d889ab 0x31bc685802d0dc9 0xd844f686ed0f0a) (w 0x34c06787570eba 0x266c5428cc10d82 0x14ac12380f3015a 0x19e41e544e7834e)) (q (w 0x1cc2c883a9064a 0x342c53a853f080e 0x250437689e115f2 0x14d407b896f108e) (w 0x4cc1b6852b04c2 0x69c12380f304fa 0x232c4f687a3040e 0x3442284c8b913d6))) (q (q (w 0x2be468581fb00e6 0x3cc13e88cb0266 0x26ba292c1a7048e 0xc9433786990d46) (w 0x297c53a84070b3a 0x1da4292873d0e7e 0x3dc079896f108e 0x14ac12382610a6a)) (q (w 0xacc05a88b906da 0x1bd43a785b88a8b 0xea438180350d32 0x78c03987650b22) (w 0x29d429f84070f46 0x1c1c57c8d0b0a4a 0x211c2a286ed13c2 0x14d407b80f312de))))) (q (q (q (q (w 0xdb4295824704c2 0x2d605a88b9034e 0x4cc0fd872701b5 0x1ccc4658a5515f2) (w 0x1efc3e489eb13da 0xcf459c853f0062 0x14ac12380f31882 0x14243ae43a9834e)) (q (w 0xea405a89fd0eae 0x3dc4b788470142 0x22e41b682610a6a 0x27844f285248143) (w 0x1d5c3ae89eb0dda 0x211c0508a85189a 0x98429a80f712de 0x28645c836d0a56))) (q (q (w 0xdb40508c3d09cd 0x3dc45c896f108e 0x9aa050c2610a6a 0x87c62240b5856e) (w 0xdb623e86bc81ef 0x34a21d4c19b0365 0xb044d345098b3a 0xab618182ac8a8b)) (q (w 0x2d5a2a4c6af0eb5 0x1fdc50f87ed1a1a 0x92415b82648a9b 0x15766a689aa8aa3) (w 0xf4e11e85bd07a5 0x379a2afcb691a51 0x158e16885619a9a 0x15a634282810b35)))) (q (q (q (w 0x10022b8cd4d069d 0x2cca281c47d0a06 0x1bac13545919816 0x7ac08884248b2f) (w 0x44a0f5c235090e 0x2e0211ac2c30b66 0xde2212c0b3097e 0x11dc1b3459980d2)) (q (w 0x301a170cc9505c2 0x166428e4367849e 0xb42fe451d99a2 0x8522cccbbb038a) (w 0x9e4151819b0396 0x72e27189eb049e 0x5210ac68d0a05 0x2d942cb4015992a))) (q (q (w 0x165e16a8d5c8a07 0x26ea2cdc119017d 0x8922d7cab506e2 0x123203bc0770ea2) (w 0x113c69045b7866e 0x16ee2338b148b73 0x3da2dfc2c11409 0x2dd41e645c18e82)) (q (w 0x29e43d145b98b72 0x120c55b45c393fa 0x17265908ab68907 0x15c22e8ccfd156d) (w 0x174e31a86850d0e 0x2b822ecc23d064d 0x7746d045df8502 0xb3c0b482ad0bea)))))) (q (q (q (q (q (w 0x943478c950c66 0x7761bc816b00d2 0x2ada1bcc47b156d 0x11cc55b416b82d6) (w 0x11ee23f8ab688e7 0x2ada23fc513156d 0x134455b44d789ae 0xf6e1ed8ab689a3)) (q (w 0x2ada269c4d3156d 0xf7c55b44cd899a 0x13ee27d8ab687bf 0x2ada27cc4f9156d) (w 0x13f455b44ff89fe 0x144e28a8ab689fb 0x2ada28ac517156d 0xf9455b43e387c6))) (q (q (w 0x145e28d8ab687cb 0x2ada1f4c3e9156d 0x121455b43e187c2 0x11c62388ab6890b) (w 0x2ada23ac475156d 0x146455b446988d2 0x5c60b88ab68a33 0x2ada261c4c3156d)) (q (w 0x131c55b44c5898a 0x13de27b8ab6898f 0x2ada0b1c163156d 0x57455b416182c2) (w 0x5ce0b98ab682bb 0x2ada0b7c16f156d 0x148455b451b8a52 0x148e2918ab68a43)))) (q (q (q (w 0x141a293c527156d 0x142c1f545078a16 0x122e285848a87d7 0x5d2270c50b09c1) (w 0x35344bb41758a16 0x14a615087fa8a17 0x37122e9c3790ba5 0x15b43ed45eb8b56)) (q (w 0xf3632683cc8be3 0x14722b8c3790ae1 0x16ac6d9451d860a 0x17de2bc86968be7) (w 0x16e2212c2c50849 0x1dec22a45b98c9a 0x17e60c4882488ab 0x1922fdc64f0c59))) (q (q (w 0x15bc27340658c96 0x17fe3288de289cf 0x189624281710a35 0x100423b82b10c29) (w 0x146c09d81730563 0x174c562462d8a42 0x76e10581da8c97 0x185a32acdd705b1)) (q (w 0x174c08b465b87c6 0x13ec5e641178ae2 0x22429045718cba 0xfa423e46618a46) (w 0xf7c26685208cc7 0xb541998382899b 0xe0a334c3e306f2 0x19e616a847107c6))))) (q (q (q (q (w 0x1a4616a84710705 0x1a5e1f281730a4d 0x10ca34cc1630801 0x1abe32e84fb08ea) (w 0x662374c04f0605 0x1c0610f8189181a 0x1c8e446893710ad 0x22cc13e86dd10bd)) (q (w 0x220405988fc8dbb 0x18fc5a18aa28e4f 0x1d06191851a8e5b 0x146a3a1ca410bed) (w 0x116c335474f87be 0x2b454382d28ea3 0x1bce3bd86f28eb3 0x23023c1c77b1185))) (q (q (w 0x1dec3ec47878ef6 0xcfe3bd833e8f17 0x17f23cac77b12d5 0x1dec48a45fd8ef6) (w 0x1e7e3bd89be8f33 0x2d4202dc77b00b5 0x1dec38247bd8ef6 0x1b963bd86e48e0b)) (q (w 0x1dc23c9c77b0f25 0x1dec36c47718ef6 0xe3e3bd838e8db3 0xd323e3c77b1591) (w 0x1dec51d434d8ef6 0x3263bd80c88f97 0x2eda3e9c77b1675 0x1dec0ab47d98ef6)))) (q (q (q (w 0x1f6e3bd8bdc82af 0x3423f2c77b1755 0x1dec3bc40d18ef6 0x1f9e3bd89e68ef3) (w 0x271a392c77b0e49 0x1dec65447f18ef6 0x178e3bd85e28ff7 0x12198c77b0661)) (q (w 0x1dec06e40058ef6 0x24e3bd809281bb 0x1692402c77b13a1 0x1dec1d045a58ef6) (w 0x102e3bd840a8743 0x22404c77b1bf5 0x1dec43840098ef6 0x20663bd894e9023))) (q (q (w 0x1492273c77b09cd 0x1dec2cc45258ef6 0x55e03881568b33 0x2d546cf8a1b05e6) (w 0x1d5c4f58ba10a1a 0x1dee079824904ce 0x1c02263c4c7155d 0x12944d24701814a)) (q (w 0x207e3618b069037 0xac2411cb9b1b09 0xd6a158c17302c6 0xac4348851b0612) (w 0xc261f1847105aa 0x1a92412c3e30561 0x114c4ba450b8a16 0x120c23983689053))))))) (q (q (q (q (q (q (w 0x20c61628c68905f 0x27ea116c22d0c29 0x1d0c46548338cee 0x3cc5218d0a8e87) (w 0x16141d4883b848e 0x20be4178d5c907f 0xb3c421c16b064d 0xe2c1ee803e908b)) (q (w 0x1e0a424c3e307bb 0x1c240c58219043a 0x69c01985f70f6a 0x21461f48526909b) (w 0x148242ac3e30715 0x5cc200486789ee 0x8e4309487182c6 0x222e26286a49107))) (q (q (w 0x1af2446c4fb0865 0x139218bc31709fe 0x42440243b98772 0x1a2428544e5820e) (w 0x7045c18b528a17 0x225606b84289123 0x22de29183b30a4d 0x149a45cc23d0e3d)) (q (w 0x13ec34b80250d32 0x13f4293469987c6 0x11c434c48c182c6 0xf341af8c288d33) (w 0x65463e48c38aea 0x177e1f185de9193 0x3e008800f04d9 0x464eb8a5f17d5)))) (q (q (q (w 0x2c420381851009 0x103420a83f307ea 0x1e4a1f9c9d714be 0x103437184af097a) (w 0x189c297800d013e 0x14ec664854317a2 0x101e22d8581067a 0x1322206c3e30e3d)) (q (w 0x1d8416944af88d2 0x3cc25f845f097b 0x347a264c0a5058a 0xa5c47846e3805a) (w 0x2dba47bc191119f 0x33c467891581e6 0x246e0c98964919f 0x1f9a375c6eb13f9))) (q (q (w 0x104c4f24925978a 0x962209c0b10692 0x33c2fe87830efa 0x13cc303425981a6) (w 0x33dc038877889e7 0x1d7c38e8e0301e2 0x9d410180a513ba 0x3bc0ab80f080e3)) (q (w 0x216c14c88a082af 0x18ac1398426926b 0x75e0eb8a76926f 0x227a49dc33502cd) (w 0x227e1688c0505ae 0x35e1fc80d7084d 0x225c46981eb1241 0x234e1f1860e912f))))) (q (q (q (q (w 0x2e429181b90249 0x146a4a7c4d108f6 0x25961bc896387c6 0x25ae0c4858d15e9) (w 0x10024b7c9eb1195 0x164c351497787ca 0x5bc0b0840092f7 0xff432e888c9313)) (q (w 0xb44267488d88d2 0x268436489a4899f 0x269e15a8b48932f 0x261a4dbc4990a0d) (w 0x26fe4c58991191e 0x272a1d0cd910741 0x2d22b6c52b0ada 0x9244d340b58492))) (q (q (w 0x42408287ca934f 0xf42428854938f 0xf663b883d8807b 0x1e4a248cae30922) (w 0xda42b3473b8e76 0x2156268848c8f27 0x272e22080b3154d 0x1d744fb89e10821)) (q (w 0x93c1d049d18ebe 0x274e02280430743 0xb624ecc6c9160d 0x375c33649df8906) (w 0x27961d8851a8cdb 0x24524f3c0091a55 0x2461c49ef834e 0xde42db49f388b2)))) (q (q (q (w 0x934007896693eb 0x99463584350496 0x92e2348c30801f 0x93601288711259) (w 0x2bfa3cec2d10f39 0x15dc513458d8b1a 0x15dc51789678c8a 0x85c0e249fb8c8a)) (q (w 0x23e129808e9407 0x36003800d0385 0x18d43428b1b082d 0x17f2129cac50d52) (w 0x31645414a118e6e 0xf8c2934a238ad6 0x24046158a849457 0x1062480c94b0db6))) (q (q (w 0x259220cc3fd08d2 0x28c66a68a2f904a 0x25da51ac3e90c29 0x21c4291851b09fe) (w 0x128c09f850692ef 0x1e5605187948947 0x11f251cc6850d49 0x11c427d8da90d2e)) (q (w 0x290655988049477 0x2d041e18e071259 0x237a521c4db0d52 0x2f43b78a89027a) (w 0x2df46eb8947091e 0x1a143438a431496 0x2b14252850b129e 0x29dc26d811902d6)))))) (q (q (q (q (q (w 0x123e26d848e827b 0x6542a140bd817a 0x253e36589468a17 0x290e662813d160e) (w 0x2cd40a781f91021 0x32144b981c311ae 0x278463680330b0a 0x293c032871d0dda)) (q (w 0xa6c3ab875f0eba 0x1dbc2318195140a 0xad405c80971512 0x18bc2ce824914ee) (w 0x292c25286a91262 0x136c5218b5b1c1e 0x237a05cc48f027a 0x20dc17280b9017a))) (q (q (w 0x2f621889468173 0x255a09ec35513d1 0xd3a0a7c8ab1a02 0xad409e814f0902) (w 0x18d434286870b3a 0x12943548a4b1b86 0x383c14d828d1262 0x2e426d8a7705ca)) (q (w 0x4f64a380bd106e 0x20dc51b86cb0c95 0xb9405c89e9027a 0xd3e4c983ea829f) (w 0x4721e0c0f30781 0x6142da81e509ca 0x27844de8b37032e 0x10543d287a10e52)))) (q (q (q (w 0x139208ec33d08b6 0xaec33e8c811b22 0x7962bb872c830b 0xfca20ac28d1145) (w 0x275c2c0833d1782 0x22ba1f9c5b50b46 0x22c442c887b08de 0x11a4435448f917a)) (q (w 0x11a450e468790d2 0x268c0a388928e53 0xb8c491414792f2 0x2942a2472d859a) (w 0x264e69686a49263 0x14ac19e83430bc5 0x26f61718a768bc7 0xacc1718cff14ed))) (q (q (w 0x17a419c8690940b 0x29da2f4c3e30a86 0x1a5c1b6469190c6 0x28de69385fc86db) (w 0x1f4a521cd291495 0x1ccc0aa891b04a2 0x343c49b87ad0de2 0x113406981a704fa)) (q (w 0x7ba3d6c56f09da 0x129c29141ef8472 0x24de1668a768473 0x292610b821f064e) (w 0x29da526c4d91709 0x14cc3c14a51846e 0x27ac4f68a27141e 0x1aea513c1a70c9e))))) (q (q (q (q (w 0x722530c68f060a 0x1fec29f41c98416 0x1c2431383f717ae 0x297c37680d7084e) (w 0x1c5c38c871b15e2 0x192a1fbc18d0b0a 0x219c08b471b85a2 0xbdc567411787c6)) (q (w 0x262429347fb849e 0x299626b8aae90cf 0x14dc0df4a6b8006 0x226c3cc87d9059e) (w 0x3094078897311f6 0x1d9438c873f13ee 0x6241348b570ebe 0x237c0798247015a))) (q (q (w 0xcc14682971216 0x275c5ca45379292 0x2b461284b70e32 0x252c0658a1694e3) (w 0x4542494b815a 0x712000c0ad1a7e 0xc9c4d782170b16 0x1f643f382f117de)) (q (w 0x1bb45e2897311f6 0x1d744f5871d13ee 0x252c00087570ebe 0x3cc0198949109e) (w 0x226c53b8247015a 0xe4c37483268b17 0x226c2c584a703d6 0xa8453b82cd14e2)))) (q (q (q (w 0x359c4c0828d1216 0x35da0f5c8df10ee 0x35741ae837b0672 0x1bb458f85f70a1e) (w 0x1d7c3ae871d0e1a 0x6241b28a85135e 0x108421f81eb0a6e 0x242c01981b7109e)) (q (w 0x237c0568d67051a 0x260423c8877052e 0x365c26541eb88da 0x29dc538889b0002) (w 0x1c644e08a850312 0x7ac0a48c850e2e 0x242c46f8d67015a 0xa8421f828d052e))) (q (q (w 0x11e443b8949109e 0x32fa000c46d1302 0x48a0f5c249056e 0x17c09f812516d6) (w 0x107c53783b107a2 0x5ac26885230a36 0x55449241239bae 0xfdc41d80a90132)) (q (w 0x237c48580d31a36 0x25244278297051a 0x369a09fc5850066 0x5560d385730e7a) (w 0xd9641d8d7f0ec9 0xa5c1f188df0f5a 0x14ac0aa89af07ba 0x3140d3818d0ade)))))))) (q (q (q (q (q (q (w 0x34c6f983551346 0x39c45e8949109e 0x12043558649131e 0xa34485415592be) (w 0x4fa0aac15506f7 0x118c6be898f09da 0x1aac4d480e706de 0x193c627413f9346)) (q (w 0x340415c878a8727 0x15fc2958d591a9e 0x169c0d38c8f0c9e 0x33c4f682730862) (w 0x292c347863a84e7 0x9cc57e8245049e 0x27b46478cb313d6 0xc145254273834e))) (q (q (w 0x1fbc52543b1849e 0x9f4687824f05e2 0x32cc4f5864f04e6 0x1e8c2f081a7191e) (w 0x23dc5b9427393da 0x9f4687824f0f16 0x9cc4c888cf01a6 0x27b46478d5913d6)) (q (w 0x15fc295864f034e 0xec459f42738b4e 0x14ac4f58683132a 0x180429a89bf0afe) (w 0x17840d38c8f1966 0x9ca1d8c9ed0f46 0x34c1d8898f066e 0xec614b88e484e7)))) (q (q (q (w 0x1cf40d3821b1876 0xec21eec0d304e6 0x60c0e180eb16b2 0x1b8c48d83dd0f06) (w 0x69c139873d0eae 0x60e2bf80d31266 0x9ce5e780a519b5 0xdb21d8c3b712b5)) (q (w 0x12221b6c68d09f2 0x18921eeccb90c72 0x1edc1ee43f787c6 0xea60f683a887bb) (w 0x118e19a8947034e 0x3c223cc82f05b1 0x261a244c0d3088e 0x126429344cb894a))) (q (q (w 0xf8c24282b107ee 0x8dc16683268563 0xb8611982e0859b 0x160c276c4a50edd) (w 0x1a144bd446388c6 0x14de2af89a28a1f 0x566382872f02b1 0x219a2afc4d91525)) (q (w 0x19045a5457387c6 0x18e624286968b17 0x1fc45598345177d 0x353420e40ab8156) (w 0x13544c6441d86f2 0x1356317863303da 0x263447f87e31161 0x1e9a31dc98711ca))))) (q (q (q (q (w 0x29da0d4c2f30352 0x172c53b4649944a 0x29da374c6170c9f 0x33344004705953e) (w 0x10fc28d896507be 0x1c5e23b86168e1b 0x37da397c2b519fd 0x1d423c5c5eb13c6)) (q (w 0x1e8c3b745878b0e 0x1eb63f5875193da 0x114c4ab8699130d 0x1e0a3dbc66b0b76) (w 0x3a40068bcb03f6 0x300a074c73301d6 0x34623f7c7b51652 0x261c6d4865d09f6))) (q (q (w 0xbc406380d306ba 0x27b4679827d0ab6 0x26943db87eb13d6 0x1914314852b133e) (w 0x267a3f8c1a70aee 0x1a6452e47b78f6e 0x20dc463888d00aa 0x27ec232845f103e)) (q (w 0x1eda34cca890a56 0x1ede2bb881f1be2 0x27b44b386c30fe1 0x1b4432287b70fd6) (w 0x1a663678a890d32 0x119c2dd8b050145 0xc9c1b088930292 0x1e0c171877d1086)))) (q (q (q (w 0x86c1118a770bfa 0x210449c8217043e 0x34c67982f10a66 0x69c314827d019e) (w 0x22344cb40a38c8a 0x1bb43f982d312f2 0x34c4c380a30fde 0x19143338d0304fa)) (q (w 0x210449c81a70aee 0x28e1ae85330c52 0x265c229888d130d 0x1fac169866b12f2) (w 0x199c1ae80a313d6 0x261a051c5770c8a 0x1db46d4827d01a6 0x269458987d105e2))) (q (q (w 0x28c364855b17fa 0x69c2bb86450c52 0x1914229866a8147 0x261a10dc9ed0fd6) (w 0x25e46a6821b095e 0x259c4f687eb05a6 0x15dc32289a30146 0x260c51d88d08147)) (q (w 0x117c1718ac512ea 0x31c20542239626 0x28ec27d8da314c6 0x26044c789d907fa) (w 0x1b24111894912be 0x1ccc681891b0dc6 0x10fc233845f0eda 0x27ec3e8821b14ee)))))) (q (q (q (q (q (w 0x28c29587a317ea 0x1b540d385770c8a 0x2c8c05581468147 0x1bc40748a270dca) (w 0x33c00c87a318ba 0x27b40d389eb141e 0x1b94006897281d3 0x86e3c087850db6)) (q (w 0x185c1718b4107d5 0x3a453b877500d6 0x86c1b0836f109a 0x268c3f7821703f6) (w 0x33c2998531133e 0x1e8c2ad801901a6 0x31745078c7112ce 0x1bc439989d71a06))) (q (q (w 0x1fdc3f689eb13da 0x69c2bb86450fd6 0x19146f884650146 0x191433540e98aee) (w 0x14dc48e421b8aee 0x259c3f888b30447 0x1e8c05181a713d6 0x2a2434c80e913da)) (q (w 0x35341fe811687d7 0x268c4bc8957130e 0xba43544117933e 0x6342ce88df14ee) (w 0x25c541853b16b2 0x353412584190672 0x92e001852b0aee 0x26642ce85cf0d21)))) (q (q (q (w 0x20044c5898f0ba6 0x45c3df87570496 0x86c21f846708a6 0x2a2405180e905a6) (w 0x19141f587eb0d32 0x1fac16988370aee 0x2a242bb864507d6 0x15dc322877e8147)) (q (w 0x28e25280a281d3 0x103c05382df10fd 0x16c3a9411799b2 0x86e3d6821a8497) (w 0xacc1718a0b14ed 0xfae16f88de85d3 0x280a205cd47135d 0x129410d4419804e))) (q (q (w 0x12be32e8b068437 0x91c5ac808f01b5 0x1f444788a1f0eda 0x1c544d287a3052a) (w 0xd8421c87850cba 0xff407381a706ba 0x360068524811f 0x36e0d38cc10322)) (q (w 0x214c06d829511e1 0x36a29bc0e7134a 0x237c138824715f6 0x39c2bb8645052a) (w 0x1fe4171805681b7 0x11dc2af86a302da 0x2da4589846f002a 0x15406d89a3133e))))) (q (w 0x197453185050872 0x1f443b687330a6e 0x15dc322808f0ab6 0x118421f80a3034e) (w 0x1b5410d86d10896 0x47c3fd0d96 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5111783779851943722498241472307241),(1,2064508),(2,2804112281281264459785),(4,844301706370777174356961468422),(6,231996578817230496323003371290387869618612971231158278),(7,59156893052108737706391653046831841286),(8,1032474637598514425730978979908),(9,126033652970105136648265733),(10,9408965512754819162256),(15,309517654213071936775535353876),(16,7708157486397265593743519800328212),(17,16107151457),(18,140203907596463),(26,9740205143287027277828),(27,9740205152083120300036),(29,8892235975917911220369),(30,8892235975916099149920),(31,92369178460297),(36,742798178566701107933872422941),(38,212522434562944746281378621978594027842483066687766532),(40,132506520682540),(42,13423403111),(45,1823983139865886726),(46,2039832),(49,139098422452313),(50,124830667245284319348203545),(52,11678261405),(55,703177749821777115434740514833),(56,171516935714046995026365991337392745947142),(59,14610325736477352624161),(60,995364245246484533),(61,126940162754778232313184264),(65,139102986395829),(67,140204511240246),(71,37887359125342683405314714006175801385),(73,3173083200348500451344),(74,124824616366432827151122451),(77,140204712075383),(80,594261997873940945180517916725),(81,5608355194442667712553),(85,37272083259755639810134888213902205251753863151621),(90,11363460090922572947476),(91,9187437930890198024340),(92,1139505274261504073),(94,983092),(98,14362927207),(100,1204362756497131427831292435307499367887478790),(102,31240913380765589101129951235070679341565734862852),(104,215421515808933400127878594564),(107,103367511432038939214929939),(110,25993897577256564964868112),(112,100066162573463),(113,132045344773406355543796603069479772012548),(114,117659959255191),(116,10957910971969140351017),(121,974901),(123,89464680084046718611824678),(124,92369782481033),(129,631385993842008421816980660249),(137,299614134304675797248877436973),(138,140203907735654),(139,6896645720028947121882940213706777),(142,90552633032897281908797070198822761335526795728027654),(144,1080989263015518311),(145,76775976987965088733495392),(148,36572699533718812222627865),(150,10330573032681254363144),(151,113944505517479178828718100),(156,126940679326662691903455254),(158,1139505274261798996),(159,2810232854139630254307352476902101692002410521),(161,74356907868128918665347224),(163,8412273805544712208412),(167,139099764924500),(170,41875732717118877575120756018417868825),(171,46524927181685356780077201621201879046),(172,29015916919841163460083718),(173,1108018015256232038),(174,88521357631584),(175,11678261401),(176,88521357598816),(177,10805829728),(178,9408924955614798553190),(179,135255903748198),(181,10805813344),(183,88520954880096),(184,10805780576),(185,10805715040),(186,5940563246247708852321),(190,130869835760325128897200163),(192,119988322805682997972582406),(193,5050849863802034966606782434320407),(194,3501389877225516240667385718849260093448437764),(204,11363433064927097757716),(212,11437247068318063779875),(213,10846928735012546469922),(214,10847144907794861588519),(215,10847144912193109418018),(216,1080989268317249641),(217,135253219131494),(218,100067236446375),(220,14966800539),(227,89464348029142593159110664),(228,9076870041043448692838),(229,562186018540358575371365719296923102830647),(235,102816082649132),(236,8744815141316982169778),(237,8781541991879001047142),(238,140203907309725),(239,1080995317913337959),(242,38387859348749458099068969),(245,3579060210200438284317),(246,16712130662),(247,8892177415377115136140),(261,100067035119783),(263,131957435752551),(264,16577650790),(266,1148553159607959696),(269,4464607518427477106729),(273,1026888892278407226),(276,1148550411969749165),(277,11879653534),(278,1085498366040023198),(280,614075690398775837050394640536),(281,17114783846),(282,37783396438949290068844589),(284,999917875270254685),(285,2048741273108432201381774658707476),(293,33851730937318614556082182),(294,9408924967162623950944),(296,14499438109751106387972),(297,5132043909859618858111531434213472),(300,267898183850559455327238934565401592238895234302394372),(303,619044377214654560521313239220),(305,1387210943368503321),(311,8117526766917590098068),(313,240186663971797407479105822745),(315,1396149973036613654),(319,107599010140682712871411717),(320,132507192090726),(321,16980090908),(327,140203772993638),(339,94905178115550792137392154),(340,855787295844155546),(342,9224218816401005297808),(343,1135039061854986326),(344,8892317042357585100896),(356,16711868629),(358,1085471976351703200),(361,13872496543862660702233),(362,118210990497894),(363,139104395681965),(364,16711876710),(368,1148555360107831398),(371,103915996815404),(372,11364333864018214535209),(373,1148557009375182950),(375,9408924974858399776943),(385,12819325072),(387,12819292304),(388,72846193315469500938502240),(392,9224218816401341014189),(393,12684861484),(395,9408965512750926389344),(402,15237560108916392214578),(404,67),(408,30529029805961730265759748),(409,197),(410,199),(411,211),(415,6287861433851449305176072557559812),(418,102762089264516544027893765),(421,207996898847158477818741964804),(422,37726371519691933227391262780672832271979590500356),(423,72846562344924918239002721),(426,136903493492838),(427,9335137994715539538120),(428,125358017413317),(429,125358554316997),(432,179226167279687),(433,4203851097823481878875399682963338270123171846),(434,28410346829720790286834303374325082843377792483350),(435,124826203092707527279206455),(436,14362935495),(437,1080989266169634919),(438,9408947483511224868960),(444,119311307448416),(445,138555176222774),(446,2109620692289638907222691686940680),(447,77077433607509475163160617),(452,299617156803692288304012959785),(454,900812291498106981),(455,1824016129241743426),(456,529893348694783285178199670809),(457,562187348295793579882683085095202246246438),(460,999917878962077846),(461,219),(462,235),(463,1080995318114664551),(464,3501389870579092293152167917558535875079487492),(468,136902486048807),(469,7221280614359363798183568682098724),(470,13134550210374026240036),(471,130567973429475023482552332),(472,9408740288784327557192),(475,140203907137638),(476,9298154428528259014812),(478,299612622593814306417486962729),(480,13872496525718638207017),(482,12396644407632368042000),(483,122610110759111),(484,12913288357382577635358),(485,311994743918519630106273644550),(486,1693419987257712713),(487,16711876807),(488,1144036915530088606),(489,1139543212647850086),(492,311992929976338370547667189790),(493,114912724066400),(494,74357387487980084209942676),(495,132505178579040),(496,114912723607648),(497,132505178546272),(498,114912455172192),(500,132505178087520),(501,16980090932),(502,7),(505,567611094808594342403995099243303550558214),(507,1085488469965480032),(509,14647120165776485146642),(511,959382731590189211),(512,11678236816),(515,59157542131308132142980326755477463046),(517,1135037413594202224),(518,72845935074565466910752864),(520,7221379650771543236786418746949652),(521,7221379649562506696173298448048133),(522,136900472389672),(524,10921269704093625294886),(526,626466576656966763134902763616),(530,37782178872765186451062813),(534,255046176679795860156679749640),(535,67405547480326508163293320),(536,2039860),(538,881506399244266231986502672420),(539,8191327264458147430550),(541,25692736069540179337207812),(544,12544222867120810532893),(545,93393319986369189638496281),(554,299612018463058492315960377350),(561,57728051781671),(564,119311441764448),(568,119311441666144),(569,136903762042976),(570,119311441272928),(571,16174686366),(572,1121496374048505952),(573,119311307055200),(574,17114325136),(575,122610379333728),(577,136903761928288),(578,119310501748832),(579,11879686302),(580,84628017489329074265554952),(581,8006850814871858249825),(582,120960776315090),(583,50779459603700455433273368),(584,462804956503583053925042784675061964193812),(587,124826092304153396034289690),(589,13872496543862459277337),(591,11400574281844173340708),(592,1144036915261628574),(593,122609909063777),(594,229),(596,119989614136321549866778630),(599,16577650814),(606,20106967018099420187000137142541426708),(609,121510733455456),(610,139103053766752),(611,121510732496924),(612,37783396443444093468778521),(613,14362116182),(614,8892330561406831796320),(615,9335133482318140670048),(616,121510330343520),(617,139103053652064),(618,1112506214002770006),(619,139103053258848),(622,1135039063399366701),(623,1148520721129250976),(624,8154442781860312612961),(625,3383611),(626,2150123604822501335320604474130436),(627,17115859179572330054997606062190960646),(629,103367511445551387431854150),(630,100),(632,14610253704175035269150),(633,500956458844291995273170048441107347800110),(634,13503584177088541573166),(635,122610245099616),(636,140202699612256),(637,140202699579488),(638,122609976205408),(639,140202699120736),(640,309516445692932055387276156969),(641,2535568626940742411780187117355028),(643,1004422578033639521),(644,16980074605),(645,107598382910851808959569965),(646,93393098625440303915671572),(647,139104261857468),(649,122610379268192),(650,122610378874976),(651,122609573568608),(652,122610110439520),(653,990910679237263456),(654,9408947495603973611692),(655,8412471985915394564120),(656,999920078052524128),(657,999920078052130912),(658,28319894875150207070679122471971175489453024133124),(659,999917878492004448),(660,1135006072613347387),(667,3457018442302294612487225535379132002641305641),(668,13909408048607881035836),(674,11363649242107526488084),(676,103367843441905417717211161),(678,933483262886526918860158042132),(679,139104396026052),(680,1387141124380196893),(686,1139543211171487840),(688,1139527816331092064),(689,139102516633696),(690,36574359961388218787110948),(691,1108016363505762406),(692,9335137998565373460582),(694,13134545706773861965860),(696,1148550411902967904),(697,72845971959038166925779040),(707,13872496543863264682057),(708,1387194451096936473),(709,13208413752811003355206),(710,89464975092333711976595481),(712,2292179710789637620596498720129049),(715,9187446933140375142502),(716,27038940019215711862439869974381233780620670418950),(717,98966248267805),(719,13134590746069945851940),(722,15053106174029839482925),(726,9076793500193768792262),(727,7261835529744121383076156460572708),(731,14765719765),(732,4464575988282216300617),(733,13872496543862593495065),(735,11363649242107862163485),(736,93393688997794263429619750),(737,33249260523578037876727849),(740,136905708085344),(744,136903492878432),(746,140204712960173),(748,1085471976418779296),(751,9335137998013335388256),(753,3991987215448883090003042157713701515154210820),(755,1396185707433091094),(756,59155534405518206276539250571538595876),(757,107598567364772951415496749),(760,4464575992130506924070),(761,36574175462415135796535341),(763,89464311009554755215458329),(764,309516445619311716127276900393),(765,302088503152099492075334344726),(766,1783450743219552262),(767,3813592142563889999606603900427650984375795716),(780,777520038636113977860575043625),(783,132506990542993),(786,990906280720932960),(790,8892321554207240667232),(792,1112507869512106132),(795,1139548160852983852),(796,999909628463685728),(797,5030602147047775173510061252853820),(804,1085493416895324204),(805,1139527817203515488),(807,132507057823788),(810,136903492681824),(812,8117540287062321045652),(813,1085497266058690656),(816,999920078052008032),(817,1148550410157940832),(820,8892299034559366611040),(822,136905708183648),(828,8892299027961961300064),(829,14315015690164528848900),(835,8006571527915635900440),(840,51987869013570661997010985),(843,999917878022119520),(851,9335178522163913654445),(855,9408807866973765705824),(863,140203706269886),(864,257507548283359593711190442004),(875,36573843421020160629440532),(876,1751958535203815490),(877,14499438098204019703812),(878,6288076871689490968481996604850214),(879,14647012050793696116740),(880,6124859520507720564803),(882,1841997538375368710),(883,9076653868811560468503),(884,1085493418237755436),(885,20771378191898561837303293966025039908),(886,3481897),(887,3514653),(888,3547417),(889,21762362033678585266511876),(891,3252489),(892,89464347812967062064930824),(893,3219725),(894,9924807708507631837218),(895,124825206662251983023669283),(896,34154847867463557793947673),(897,15385134061506068627506),(898,1139543211641315372),(899,3481959),(900,89464347821972611783745544),(901,3481969),(902,4888625281636745818016157822353497),(903,3514711),(904,1531272257522393108),(905,37782916774040687840886804),(907,132506990543006),(909,1139527817203507296),(910,3514649),(911,72845935074565467380719792),(912,3219739),(913,762635143024302555813766381596),(914,234970917024642749074449764047382063738605271225860102),(915,7822239228150562594837),(916,9076798001594171441248),(917,3416379),(918,103915459674170),(919,34155954888288459867701293),(920,3547437),(921,3547433),(923,3252519),(924,65139108669730006770340270708363567123),(925,1328620170230988866),(928,990910679237501024),(929,255037713276640295870957649945),(930,3219755),(934,777463219122592087540249108499),(935,8892321554207039815776),(936,15238037486079182299177),(938,3350833),(940,299617156656046260526568996889),(941,12617996332616766644249),(944,113944653095951862753304596),(945,139104396091436),(947,3449143),(950,3547447),(951,1867876),(952,1769972933713297474),(956,38083487868848175575072774),(957,14457078607547908909280440348271869958),(961,163424709612943488351884935172),(963,31133492715769044853112836),(964,136903627808894),(965,34155881029262267975639085),(966,1753174),(967,36573991003988746660323369),(968,108863933456486),(969,9076870058637580877926),(970,381130873798179934303072853734262124519444),(972,163424709428498565612926271492),(974,77078356178969066445693106),(975,51343216404663848929828644010869293062),(977,13208364209366676987945),(979,1396149973036736550),(980,3800421132487614603289),(981,1396149973036736534),(983,8412471988114417819676),(984,1139543212648267964),(986,89464311009550906924777497),(989,3514721),(990,1765436344710070278),(992,117659958976631),(993,3449189),(994,309521885859327508242703425577),(995,7971868421699069449160649796501540),(997,262470491963644309505084358662),(999,8855464068462991482920),(1001,14462819345579271913478),(1004,51509978324425546537373823031492870148),(1005,14610105065593773359110),(1007,1112493574183149722),(1008,124826092412248034099478578),(1009,36573732681995178113146921),(1010,1010261835289832953430967541780),(1011,163424709428498568361369796612),(1012,14647012061241271173124),(1020,72845197015620544632070284),(1021,11585127268431583174698),(1022,126033911292098154500366356),(1023,3416445),(1024,963880281621602393),(1026,262470491963644302907209203716),(1028,2292174755704602402217194485432326),(1029,7379517368187006689334),(1032,30829600855720030204313616),(1034,2454463747326589378295915178532884),(1036,309054069745890238167290846395433584617615799959470084),(1037,17046683748),(1041,132506520862933),(1042,1085478021920243808),(1043,2548021),(1044,7896161293195117494297),(1045,2287666511357753344020),(1048,2535519104199538987096455640195092),(1049,37782916774041237999493140),(1051,1736788),(1054,125357748953229),(1055,40877777040057982207171216006367592456),(1058,855786745350037600),(1060,5152328791715870583087805275889760),(1062,49183545469678380495379195807093956631),(1064,8892330561403274535008),(1066,972894631594532960),(1073,33249445000048514215288873),(1078,983017480915942727563469889542),(1080,11678261344),(1086,1139543212715188412),(1089,8892402629995650195614),(1091,4464580490782332067860),(1093,1139548159376588896),(1094,1148536116775272544),(1096,2109625644956453519954519305535524),(1098,846786653429897554816791928851),(1099,72543666541468893273489436),(1100,9150580424255361155100),(1103,9335137971622841327653),(1108,12618536781614682906631),(1110,109959283679317),(1113,1396185707433091110),(1115,999917878290677856),(1116,72845935074565467380719785),(1120,972895730971959392),(1121,36574359970396518426009673),(1122,117655865073689),(1124,299612925305010659529708707885),(1125,11437445230550093045801),(1126,9298122885730224545845),(1128,954873080286224409),(1129,1085498367919333472),(1130,1135011018268049436),(1131,89464237222574612355031048),(1135,1474612),(1140,6003892859837550505253113956696081),(1142,9150611980239077974053),(1152,534980379236746088980470570511324378578950),(1154,314463368523481624088825462792),(1159,15237848374478862467139),(1160,1026915276597567525),(1162,1396146124611698710),(1165,89464348029135995418124293),(1167,1253430),(1172,14905446618409539559458),(1173,2150098839976533167854894152990724),(1174,999920077515260000),(1176,11363649242107526488089),(1178,98959536488472),(1179,12685107244),(1181,16510730342),(1182,89464975092337560468619289),(1183,1490998),(1185,138001327235220),(1187,2031736),(1190,742796666782169733297973993489),(1191,16644038753),(1194,905319193217540233),(1196,12618104422856315822087),(1201,8892321554206771380320),(1202,8892321552557503938656),(1203,108203325463027739284398121),(1204,15237474508084322050083),(1205,299608088568588428247082311721),(1206,13134644787066249257001),(1207,15237474509734260678697),(1208,89464679944432381115793433),(1209,84628386437713650757304337),(1211,9408830388270638940256),(1218,35667370430758766072111111),(1220,95668317397088),(1225,1139548158973935644),(1228,1139548160517644384),(1229,25691703047370651400871958),(1230,37178453918299658996064292),(1235,34155954888288459867660308),(1237,139104395952301),(1240,13872496543862459400233),(1243,1004424227301081185),(1244,846844682090604492249562013718),(1245,13208332683067693391913),(1246,16980090924),(1248,3416373),(1249,3088693),(1250,13909313461468149473316),(1251,2150123604822501389363800002658310),(1252,3449141),(1253,240186664894157129163659837469),(1254,139105000063157),(1255,4464575992130372706340),(1256,765079589112872284153543426068),(1257,427415755685924352191426747748844711288838),(1258,16980517093),(1259,3416405),(1261,11437841596249796960306),(1262,1387141674270367764),(1263,136902687375456),(1264,3481957),(1265,2924853),(1266,8117540282664878342240),(1267,16783288514256943777325671297853890566),(1268,1638472),(1269,3383607),(1270,3383655),(1271,11437445226701668032534),(1272,2454463747326441799827081155461145),(1273,309514329482587028516182892550),(1274,120960574890080),(1275,3514709),(1276,1121506820348362806),(1277,36574064790963392231170089),(1278,11363649245956488470569),(1279,1085477472969719880),(1280,1391678813230661720),(1282,76471531468848547030802482),(1283,11363757354887399489581),(1284,170428463505415),(1285,11363464594523139973161),(1286,4353823461293957480455),(1287,886458763938104537794700689430),(1288,1328587180855132166),(1289,7896107249999589056584),(1290,30528771542542449228791813),(1292,2531609),(1293,26297272793356932942602248),(1294,9076798002144061595846),(1295,3547445),(1296,16711868617),(1297,36574359938870220851544100),(1300,139104999669869),(1301,8892330561406026121312),(1302,9076798002144061595798),(1303,8892321552557503463520),(1304,9335137985918707482720),(1305,9076770979996407218326),(1306,1085498363892342880),(1307,25994561772642005755756550),(1308,139103993299132),(1309,1148555358363000928),(1310,2547993),(1311,1080978822956974221),(1312,3791270979592454923379585587350416290236907524),(1313,16980475962),(1314,132507124760745),(1315,11363577188362450542621),(1316,7010605009108461821993),(1317,1523770),(1318,1139548160853188813),(1319,1376296),(1320,16174686252),(1321,13909259411126936551492),(1322,108202661339699891323461673),(1323,1873563973359304792),(1324,299617156656100321315491389460),(1325,2292179698396967274341391570993164),(1326,1966192),(1327,3416421),(1328,140204243271867),(1330,139103052759068),(1331,77078097798434753948926102),(1332,12544177830023884120084),(1333,121504357154844),(1334,107598382910851810972770345),(1336,4644911986203358197663536049791001),(1338,13134568225872584024105),(1339,1409068),(1341,999917878962077875),(1342,36558151411985504444145716676734132260),(1343,1261056275853246471),(1344,140204511707319),(1345,13134626772667739963428),(1346,1387138925356941332),(1348,1245208),(1349,139104126631980),(1350,7221379648655221950059385349939220),(1352,3088681),(1353,140204713017564),(1355,2039862),(1356,1139548159980765381),(1357,139105000063069),(1360,1139543212245557449),(1361,11437553339481406758953),(1362,16107151481),(1363,12580949703387970306068),(1364,59489240908062784699889769356160589865),(1366,257522056795314166893839196185),(1367,1277980),(1369,12544222869320035377172),(1373,3394597273063037247507),(1374,1139548157295591468),(1378,1139548158973935712),(1379,11363464595622852927529),(1381,12819325054),(1382,1607818055877279780),(1383,94905362591999278646181930),(1384,36573732668491526392160281),(1385,12618117933655130808342),(1386,1860053724232704050),(1389,1022641234502095135462077472788),(1390,103367511405016791560798230),(1393,12544182333624451440660),(1394,139104999932085),(1395,140204713017525),(1396,15237830327094399754299),(1398,11363757328498919055396),(1399,1126003273486491802),(1400,3383639),(1401,11363577188362316185625),(1402,36573843362459620236214308),(1404,89464311135655545251635236),(1405,1396215947962236935),(1406,11437445230550093021225),(1408,1387141124380270633),(1409,1032479775680835256241600561188),(1411,2080894),(1412,11437512782895236112425),(1414,89464680084042320296747013),(1416,132506990543017),(1417,16980598910),(1419,1693419987257696329),(1422,84628054328766330044620820),(1425,84628386370159656615223316),(1426,1139543212245557405),(1427,102762421323925919114010644),(1429,770029837854453344186784882726),(1430,36573732681992429199761428),(1431,102762421346442267177754644),(1432,102762421346442267177951261),(1434,13134568226422339739683),(1440,139102248345788),(1443,1130524467044843673),(1446,819754096349077556),(1447,1967574488935790530401647559155737),(1449,13208332683068834390054),(1450,11437373172956055093273),(1451,126033911292098154030465044),(1452,11363649243207575085076),(1454,11363757329598632009764),(1457,11363577188362718978073),(1458,309517654655852345188011106340),(1460,139104126632036),(1462,1112510068736827588),(1464,217895582757101217208311382024),(1465,32644797613767974040444964),(1467,89464680070535919931039752),(1468,240186059508878591315727818760),(1469,148568824826174063128862687240),(1470,8634067138275356352716),(1471,121506505031821),(1472,227807566732857313112256561172),(1477,84628054391824420939399176),(1478,113944653095951862283403284),(1479,84628054184644544429195281),(1483,89464347776934416151093256),(1486,1139531116745236628),(1487,11363577187812694728733),(1488,11437512782895235981337),(1491,5111763971296800061024747739488281),(1494,89464348029139843910148101),(1495,1026913077574344741),(1496,12544348970109601751060),(1497,309517654655852345188011122724),(1500,89464347821974261319671843),(1502,12544740816812287483957),(1504,1531274456747122755),(1507,16175112236),(1511,84628386433217749590450201),(1512,13134568228071808999492),(1513,10920972448372451778596),(1514,126035018231859363464044579),(1515,13134563722822712401961),(1516,140203706269759),(1519,1603406818917769252),(1520,703177749821822150881258446868),(1521,12544200349122673451028),(1522,11364032118995359801380),(1523,314466089639728553464204509209),(1526,107599010100150317097525289),(1527,1085471975412072605),(1528,255037713202853319576387919880),(1529,9261373532570816012486),(1530,4169428086949006385193),(1531,1387141124380139545),(1532,68916889258320926755881160),(1533,255046176679795871702692806697),(1534,272378244514438206082985115689),(1535,26599504347338682325344261),(1536,1085485169551114326),(1538,139104396026044),(1540,1144036915530088609),(1543,2190757759251544686370865824809028),(1544,26297272802366881110859801),(1545,89464679944430731848351769),(1546,68628332180953167347128059459004473366),(1547,250093207596888775321025060889),(1548,2393542227302386202213211216969736),(1549,139104396075196),(1550,136905708183753),(1552,139102919499964),(1553,29319661241962540315353113),(1558,38385608647795939584688148),(1559,12544330956260780974100),(1561,103367511432038939215175750),(1565,89464680070535919931039782),(1566,3726625148993387438105),(1567,309519165702261730006217859080),(1568,31133566426172603503026198),(1572,255046176679849920945535090713),(1573,9187446939738518765720),(1574,31133566426172603503026196),(1577,113945612425733335698423846),(1579,14020088505352952971324),(1581,299617156803705809000379121700),(1586,107598382910851808959569961),(1587,299612925305010656780795355165),(1588,217903743264660562530653118484),(1590,13134568225872583958569),(1591,108203214755541699262816303),(1592,13208400242012188368963),(1593,36573991008492346287743012),(1594,299617156656059768576068075556),(1595,7221379652282700511306904238661652),(1597,36573843380488864300179485),(1599,6715371477258046119973),(1600,777463219196379063835288641562),(1601,16845856892),(1603,954846687443263509),(1604,12544348967910376710169),(1608,13134590743870720876589),(1609,13134644792563942072356),(1610,1148555360443703471),(1611,1085497266058690705),(1613,130307430449349),(1614,139104999669853),(1615,936859236700815369),(1616,905332389906620425),(1617,1135001668191477813),(1619,93091900251237576618647572),(1621,16711876734),(1622,15385147574504645165116),(1623,1603340847951945795),(1624,13134568225872584187940),(1625,16712130686),(1626,107598235323386771469148165),(1627,139105000054957),(1632,31133566412661804620914708),(1634,140204712829085),(1641,6715078761425551040537),(1643,12544200349672429264915),(1644,102762089264516544363667481),(1646,564555667839405557962009550873),(1647,139104999809212),(1648,8412670144302153113621),(1649,1080989268317118505),(1651,2535581005433407739084799790620697),(1652,11437373172956055117849),(1653,1108016364579774630),(1654,9298276037813899034733),(1656,534852968530387177594783252633),(1657,1396170314471628838),(1658,15385071002865149321257),(1660,495231025565569714135125794841),(1661,10330573032681254363156),(1663,34155954888289009623515181),(1664,32644797613770723155132457),(1665,11437512780695071825939),(1666,8117414157133011845148),(1667,8449581680390435315910),(1669,89464348029142592689324040),(1671,11437445230550092947478),(1675,117108257234972),(1677,2048741264040418498981349084528648),(1678,119857371897885),(1681,609133602644441523650286567576),(1682,1139531664621174828),(1683,218258830065735),(1684,16980476091),(1685,102762421292397422382063641),(1686,139103053717532),(1687,1967574486820059665611604044750868),(1689,16980516964),(1690,13135149190224514818089),(1691,16711868512),(1692,7821874390950945824793),(1693,85765463941141),(1695,11363577188362450542617),(1696,107598567396306946577735716),(1697,564565343267803087557919940633),(1698,8855400992228812464213),(1699,132507057823868),(1700,132507057365116),(1702,139103053717600),(1703,32644797613767974376046633),(1704,9224480051020600803506),(1706,41376846144461750969346174900471300121),(1707,140203773485158),(1708,13208400238713586335751),(1709,1026930674324283495),(1710,1121505171081592934),(1711,16845856894),(1714,31133566376635756515336233),(1715,623990696393527666154492207129),(1717,5111783783176489839052653454598169),(1719,117110136283164),(1720,26296424243129542303260697),(1722,1121514519010918552),(1724,8892326058906917347473),(1725,14610298713230186733602),(1726,9187446939738652983448),(1728,139100905971756),(1729,7969930299079092404295),(1731,13134568224770857787428),(1732,92367097765989),(1733,109959283810405),(1734,1026930674324283433),(1737,107599010095646715792498733),(1741,11400511223751936237593),(1745,140204577882170),(1746,703179261901438377002587602964),(1747,10920981453922304860198),(1748,1148555358362910816),(1751,16040419373),(1752,299614134341569300789794873380),(1754,12214247475),(1755,1144051208979202120),(1756,227807566732857313112659238932),(1758,140203907399782),(1759,16710811720),(1760,124824837894019089818902553),(1761,102266795630643),(1764,9408924953961839796325),(1766,37782510923167361879220249),(1768,140204444393673),(1770,9408960992110882242712),(1771,136903762026592),(1772,11437409201753074081823),(1779,139102986404027),(1780,1080994217999425708),(1781,130870020457456594485321764),(1782,69956870540146216128191507422349918228),(1783,7261835532766731215143489757323300),(1784,13872496543862660800537),(1785,9187509990133503164568),(1787,1387164214527172653),(1788,1085498365570318481),(1791,117659824758903),(1792,139105000104109),(1793,84628054247696038992486420),(1796,113643491687321268010688537),(1798,1387177408666705956),(1799,16980345019),(1800,140204712902839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ba06dc29511b5 0x197406d879d052a 0x91412782f11b46 0x9f413b89150a6e) (w 0x156c3e8876d0e66 0x2c54140db834e 0x1ccc52f81930386 0x9443e887cd0446)) (q (w 0x191413e8a0f049e 0x1b5436881a70aee 0x2da4174887c8327 0x20414a842f11ce) (w 0x28740b687f900fa 0x1974589801508ee 0x255c4d289a3133e 0x1c1c4b387a30c52))) (q (q (w 0x64c3b287691382 0xcb41ae83610f02 0x31c06f80db003a 0x28c2bb8645011e) (w 0x1b442258461087e 0x20dc36586d50436 0x1f6252821b08ae 0x2af42ce8863130d)) (q (w 0x23e4c586a3180a 0xacc2e18aa1130d 0x2c4c14a88e5011e 0x25d44a9898f1316) (w 0x1b4436a86cb00fa 0x86c22b84610896 0x1a444c3407d8146 0x23e2ce85c70b9e)))) (q (q (q (w 0x14ac4fd8445106d 0x135c63d889281b7 0x314c1e6416d894e 0x36c276419386be) (w 0x36e03e8b131332 0x29dc2ce886316d1 0x36e3c680db0b9e 0x14845ce816107a1)) (q (w 0x12146a680bb12ca 0xa5447340bb87c6 0x23940c988e082c3 0x28c25281608437) (w 0x23c694891882c3 0x88e14a821a811f 0x28c0d385770c8a 0x20dc222808e865b))) (q (q (w 0xcb403e80a30176 0x111438d88368177 0xcb405d88e511b6 0x27ec3e8876d1166) (w 0x69c0b0852b0f46 0x2ee06d86ab00fa 0x135c5578c7b106d 0x15dc1fb84a71a9a)) (q (w 0x5863c6807d0146 0x132c0c984a512ad 0x19143b487070f46 0x31d2196c1a70aee) (w 0xc9c4a88217088a 0x1a24168889f158a 0x6dc0c9891302e2 0x273c4ba442f8aee))))) (q (q (q (q (w 0xbc4217808e88df 0x58419688cb1166 0x69c32280db0176 0x267a047c07d0146) (w 0x25f405080bb894a 0x23c52e40a1899e 0x1ccc0068b58811f 0x6443e88a1f0eda)) (q (w 0xa006c1a70f46 0xb0c1de408f811e 0xfdc5f7888881b7 0x28c212807902e2) (w 0x91c0d3819300fa 0x232c17889fb0c4e 0x15dc33587eb13d6 0x58606d8a770c8a))) (q (q (w 0xf8c1c584190c2d 0x172c0b08951090a 0x1f405180db14ee 0x19142bb81a70326) (w 0x62410b86e881b7 0xe2c01381c3038a 0x10fc222895107c6 0x69c0c9807d01b6)) (q (w 0x58206dc6450aee 0x36e06d8979088a 0x27b448a84230ab5 0x282c3ab816193d6) (w 0x27ec29580da838b 0x1cf2196ca5d01d2 0x20d400680db02c2 0x28c073832d088a)))) (q (q (q (w 0x19142bb81a70326 0x1a7453a40db94ba 0x1d443df876f0b86 0x28c24283e31a0e) (w 0x344ff432d80fa 0x28c2bb80e7105a 0x15dc0d38193065a 0x36e06d8a5d0c8a)) (q (w 0x29dc16181c50779 0x69c2bb864501b6 0xdcc69340db848e 0x1b0c09987790fb6) (w 0x2454465855b0386 0x1d744f589ed0dda 0x282c10c821d0eae 0xb0c2808189077a))) (q (q (w 0x91c0d385770c8a 0x23342e18c00838b 0x2c1c0b8823709be 0x262c0e28a770d86) (w 0x1f405180db1072 0x23e0478693018a 0x237c06dc2950145 0xa54475408f811e)) (q (w 0x8de367808e838b 0x277404b863107b9 0x58452b432d86a6 0x15dc32287571382) (w 0xcb44c043dd834e 0x344d183dd148e 0x257c46a88ef090a 0xb8c16d884f131e)))))) (q (q (q (q (q (w 0x28c07385770566 0xcb653b823700fa 0xe1402783530771 0x2344bb89a309f2) (w 0x341f286390072 0x23bc242847d061a 0x39c427895f136a 0x11144bc403982e2)) (q (w 0x1fac006866b0996 0x232c5fe89eb003a 0x39c2bb8645048e 0x14ac4fd43538146) (w 0xee647188e7088a 0x1294562835311ca 0xbc414a80391626 0x15dc0b8832d064e))) (q (q (w 0x8dc062807d0146 0x87c53b82170d92 0x6442374039811e 0x64c26582e3158a) (w 0x2c4c1118a770aee 0x263a111c36f0aee 0x87c01c82230326 0x28c0d385770c8a)) (q (w 0x23c364823700fa 0x88e11b80028073 0x3dc39e816101d1 0x5860d385770c8a) (w 0x27b42ad8423141d 0x191439e80e913d6 0x255a074c1a70aee 0x344b08a770baa)))) (q (q (q (w 0x121410d819301ee 0x1f405180e7034e 0xe44c2808f0d92 0x3a411185770c8a) (w 0x29dc0b088de8437 0x5846d388e6846f 0xc9a074c0e9034e 0x5b44bb8227065a)) (q (w 0x255c4d2897905e2 0x29dc1dc800d06a6 0x69c0c984a501d2 0x261404786c901ce) (w 0x88c2bb86450072 0xa5410d807d02e2 0xb8c11b40e98146 0x28c14a80e9158a))) (q (q (w 0x1b241118b1300fa 0x170453b40e9811e 0x132a0b0c2e305d2 0x1e8c265416d9876) (w 0x23940b6873d13da 0x23c01c80e9052a 0x2c1a01cc0a3034e 0x1b24554808f89f6)) (q (w 0x11d439e89eb13da 0x3a6051807d0072 0x204107839f03e5 0xc3418e86b90a4e) (w 0x36a432e84fb08fa 0x2c4c0b084a5134a 0x11d40b880030c02 0x91c01c807d0146))))) (q (q (q (q (w 0x15dc07480f714ee 0x3de36786c9034e 0x30ec3e6860519e9 0x3a40d380f70f46) (w 0x256c1e0897c81d3 0x18d46a88a3b0ae2 0x223453d84330b5a 0x1c1c3f5855b06ba)) (q (w 0x19742bb876913d6 0xbc453340f789f6 0x3dc13e8afd018e 0x13ec29185270766) (w 0x11d40d386450cba 0x5c407482470072 0x248207bc0a300fa 0x28da050c9af0142))) (q (q (w 0x7040e1807306e6 0x1d744f686ed0ab6 0x62456383bd0eae 0x1914159872d14ee) (w 0xe421081a70aee 0x15cc02a839882c3 0xc9c23b822f09fa 0xbc417c80a102c2)) (q (w 0x2bf455180c70266 0x19141388afb04fa 0xe423a81a7036e 0x1f40b880e9048e) (w 0xc9a0b6c6c30146 0xbc417c82fb02c2 0x13a427e86b308ee 0x203405181710072)))) (q (q (q (w 0x744b386210ece 0x5b43b487070ab6 0x2843228577034e 0x6dc03e80e90d86) (w 0x1cb45638a7682c3 0xc0452541938566 0x100423b8193064e 0x149c1cc83e901be)) (q (w 0x11d40db80a102c2 0x1f40b880e90072 0x1d944e086c30146 0x1da4383855b06ba) (w 0x19142bb81a702da 0x1b0c6a481f08143 0x13a41cc80df090e 0x259c31082f70d66))) (q (q (w 0x156c1ae8767101a 0x15dc0d387690e0e 0x28c03e84750c8a 0x2845808a770072) (w 0x206c0b687651382 0x2ee07480bb01ee 0x2354567886d1af5 0x83405d82b305d2)) (q (w 0x91c138831903ee 0x14cc638872b0d86 0x2c04150801d0a62 0xe6406f87651382) (w 0x28417b86b309d2 0x1d9c40689670c42 0x1da4383855b06ba 0x69c07b881b02da))))))) (q (q (q (q (q (q (w 0x1f423a86450aee 0x13c205dc0390146 0xa944368109020a 0xc9c15982e911aa) (w 0xe6406f84870176 0x2c043598a7709d2 0x741ae80a105ee 0x31c44b3855b0c42)) (q (w 0x27043958707101a 0x5b43b287690ece 0x5c407b881b0d86 0x10840d385770c8a) (w 0x28c03e803908ea 0xddc0064039848e 0x297c57d8d0b1506 0x1f443e6876d0e66))) (q (q (w 0x14ac3d1819113f6 0x69c2bb864504e2 0xe412380a301ce 0x1f606d803991be) (w 0x28642b80d3111d 0x28e10f821d0795 0x2ee4c7896d130d 0x26b206dc1371bb1)) (q (w 0x11f419340df853a 0x2fdc4e182d281d3 0x29c44340f781e6 0xbcc5ff86f282c3) (w 0x35c450d81510296 0x29c12782b718d2 0x84c0ef416d87e2 0x77e23a85228327)))) (q (q (q (w 0x7c63ab89eb1229 0x11c416a8bf31475 0x21120f9c23309f6 0x4b42fe420d85e2) (w 0x343c10e82190dbe 0x21343da87090316 0x4b60d380330bee 0x1d6c358813705f9)) (q (w 0x18a4127855906c2 0x4de10387770f02 0x33c3c1821d0b31 0x1b6c103813704fa) (w 0x5fc0d38d030316 0x15640698360840f 0x1e041038cf304ee 0x340c0c5817f0db6))) (q (q (w 0x94409b418b834e 0xa412c8d0f04fa 0x62c0e188e917a6 0x2bc403e845f025a) (w 0x1fdc39986f113da 0xb4c3f589eb1a06 0x4b632281a70aee 0x29da09bc02d172d)) (q (w 0x7d453b418b85b6 0x81e2eb8a7683eb 0x29da10cc1e10485 0x7842ed421b85da) (w 0x89e0f085dc8447 0x15a11bc5c514ed 0x13c53b405783c2 0x90e1888a76809f))))) (q (q (q (q (w 0x29da128c9ab14ed 0x7844884277890e 0xb6e5f78a7685ab 0x29da171c5d514ed) (w 0x380453b42e99a92 0xbce0f08ca285db 0x29da118c23114ed 0x32dc53b42298452)) (q (w 0xbee2ae8a7685f3 0x29da17ec1e10a39 0x1a9c53b42d785ae 0xc464418a768603) (w 0x2e209ec1e10279 0x7840a740b983c2 0xc660f08de8829f 0x29da0f0c1e104a5))) (q (q (w 0xb3453b41ef83de 0xb36069890484a7 0x257a17cc68505f1 0x215a196c98f0f52) (w 0x21da1a9c8890722 0x178a196c90b065a 0x167459a43738692 0xe461cd84e086ef)) (q (w 0xa1ccc6d514b9 0x27c207439f8da2 0x19144f8409f87ea 0x325c64d803a8767) (w 0x261c611886e8077 0x21ec6b888b08773 0x29441843bd90b2 0xc4c02780e88797)))) (q (q (q (w 0x5941b440e980d2 0x5e407141659b7a 0xa8c152842b09d6 0x264395870f17ca) (w 0x1d943b587570152 0x33a46e081191056 0xa7442c83bd01a6 0x3cc455844906be)) (q (w 0xbc454b824704e2 0xae433b847d02ca 0x22c440b83051496 0x27cc42c4099914e) (w 0x2646e8829d106e 0x26654b88171162 0xa741f386e919c1 0x1922054c47d1ba2))) (q (q (w 0x17f2071c47d0636 0x15e42778bfd0402 0x255c595818106be 0x38c4c389391082) (w 0xa8c15280910152 0x1cac56389dd17ca 0x232c0d387651382 0x19dc15c80991aca)) (q (w 0x11f4525806b02ca 0x91c13882f1060a 0x278c5424091952e 0x64427340998ada) (w 0x2b4660801d0153 0x59651088aa81c7 0xb643d383c717b1 0x28841d889eb0336)))))) (q (q (q (q (q (w 0x38c3ab8dbd022a 0x2b4300816516b2 0x5e61388dd5106e 0x20dc0bc8c3d149d) (w 0x237c3b782711baa 0x5e614e8a89052e 0x60622883f113cd 0x5e2100c29b149d)) (q (w 0x2172182c29b0a6a 0x20dc18288a3187a 0xa6c146829d1baa 0x77446689fc860b) (w 0x1cfc1a989c1198a 0x17dc06980a5106e 0xa741468191187a 0x36f454b8c4d1882))) (q (q (w 0xc14100836f06d2 0x1de46fb824a83bb 0x1f440fd8031143e 0x2fec448842d01b2) (w 0x640ee886b14aa 0x2a5c12381a71882 0x6443558601053a 0xda41008dbd0b0a)) (q (w 0x6d2018c36f060a 0x36f41db83c7004a 0x13b2012c6ab1956 0x21ba018c4310062) (w 0x257a0dac98719ba 0x24415b88371326 0x1dbc0bc89fd0152 0xa74432882d036e)))) (q (q (q (w 0xc6c46587651382 0x237c540803111f2 0xbc41878477052e 0x194c35d8a611496) (w 0x193c0c48e0c8153 0x2a4602861112be 0x232c3b289c10636 0xbc4525803111f2)) (q (w 0x237c35d830f08ee 0x194c5308a81052e 0x11dc6fc81b7004a 0x194c35d847d061e) (w 0xa6c45540259502 0x37e401880250153 0x1aec23e830f08ee 0xc44f440258ca6))) (q (q (w 0x11dc0128a3482f3 0x194c35d830f08fa 0xacc0c48648804b 0x7760568d3f150a) (w 0x15bc071880f0019 0xc16611878c83f7 0x185c52582fd0c9d 0x4ec0ba80890a52)) (q (w 0xacc602832700d2 0x32ac2418a89060a 0xa5c46f81fb0ede 0x178464a80310d56) (w 0x20dc14e8025022a 0x194c35e81791ba2 0x25dc1b6840c80d3 0x772044c6530906))))) (q (q (q (q (w 0x30143b288771382 0xc6c048876f1196 0x1a40fd82f108fa 0x4542f08031152e) (w 0x20dc14e81b7004a 0x194c64a80891ba2 0x28840bc829711be 0x327a034c20102f2)) (q (w 0x1bb412f81bf06a2 0x2c040d383b90eba 0xad406281fb0312 0x308c42c40899496) (w 0x292c15a80891162 0xc419082fd152e 0x85c08a85ed0bc2 0x854306823d14a2))) (q (q (w 0xa3427f8015192a 0x11f423b86530d7a 0xa7401280690482 0xa5c46f8dd1106e) (w 0x27cc45e401582f2 0x9640b88b110b2 0x294411480e903e9 0xbcc29489a31a8e)) (q (w 0x305c61182b30572 0x943478a4b1512 0xa745108dd1106e 0x54341829b11be) (w 0xc44f48a210f1a 0x5e42418caa802b 0xa5c54b86ab002a 0x9607d851a802b)))) (q (q (q (w 0x255a006c56f0019 0x7c44fe4031836a 0x255c4a980d3034e 0x2a14451406991f2) (w 0x1f240158007143e 0x1e1a08cb506fa 0x242a015c015160d 0x10c2044c90d0d8e)) (q (w 0x315c2a040918572 0x3a62d883430976 0x3ee0a982c1169d 0x3ea0bac285127d) (w 0x2b43bd40fb8312 0x27846c38ca682f3 0x16cc3d287a1143e 0x127c65341bf832a))) (q (q (w 0x6fc695862b0c4e 0x16cc19e80ad032a 0x1334604851a837f 0x2db41ac839507be) (w 0x19c43e28a4e83bb 0x856241884883f7 0x1740198bf1152d 0xa7400a82148453)) (q (w 0x2b1c0d381f0842b 0x8a44a988f901a6 0x6dc10a805d051a 0x34fa0f8cd37018a) (w 0x2bc460a42298886 0xbce06980f30eae 0x25c052812310f5 0x8a441b82f313ba)))))))) (q (q (q (q (q (q (q (w 0x22fc458845106be 0x7c445182151156 0x34dc02e8015018a 0x22f2091c29b051a) (w 0xb0c09141f1865a 0x275414b81f111be 0xa6c23c80c5042a 0x48e14e8d37051a)) (q (w 0xb0c034896d0369 0x22ac2b688b48453 0x2bcc3ae89e10452 0x22d2114cbaf0586) (w 0x6d20fdc2c303f6 0x129c0fd80690f8a 0x5465581dd0ce2 0x20dc3368dd70586))) (q (q (w 0x48c06282150452 0xa3469b829d00ba 0x26420eec29b0862 0x24344d289610302) (w 0x23e42a48c1083f7 0x8a616181bf12a6 0x240c4c380331435 0x7ec1148957116a)) (q (w 0x277c69b843f1152 0x2bc414680f305b2 0x5441b8af30eae 0xa6c0918baf0caa) (w 0xa5c46f82c300ba 0x6044d141dd83ba 0x23e2114c90b12be 0x22cc20a89030476)))) (q (q (q (w 0x383c52581b30336 0x28345f184a70452 0xa340ee844707e2 0x277c05681ed01e6) (w 0x1d7c4fb875713d6 0xa6c0918baf15e6 0x20dc14b88df00ba 0x29ac6f3423b8caa)) (q (w 0xacc15a82c11496 0x350c506823b0452 0xa34091829b06d2 0x277c02e80ad01e6) (w 0xa5c46f8655106e 0x28340fd422983ba 0xb642398d430452 0x195441b80ad13be))) (q (q (w 0x48c14d805d002a 0xa5c46f80f3051a 0x22fc3d4896083f7 0x334c02e4229921a) (w 0x4f41a9423b851a 0x255c47c82c101c6 0x174333823b00d2 0x7c4091829711be)) (q (w 0xa6c0fd81dd0842 0x292a11dc29d051a 0x383c16080a5185a 0x20dc09e8d4d10f6) (w 0x228c4558c4901a6 0x7c4114823b116a 0xa7400a86670842 0x2ebc14681dd00ba))))) (q (q (q (q (w 0xa6c091829711be 0x2b404c41dd83f6 0x22ac4588d7d106e 0x17414e88b51146) (w 0xa5c46f8baf051a 0x7740fd829b0246 0x20dc05682688133 0xa3402e829d1896)) (q (w 0xa5c46f824700aa 0x26442b186dc8477 0x297c11d80bb1a86 0x1cf439f89eb1382) (w 0x5412381a70bee 0x2ebc079805d053a 0xa6c091829711be 0x2ee04c81dd03f6))) (q (q (w 0x240c47f8d7d1a71 0x48c02e829d0176 0x77414b88df051a 0x312c41b40bb8132) (w 0x255c47c895301c6 0x1540ee80990176 0xa34091805d053a 0x2660fd829711be)) (q (w 0x26410a8a210189 0x128204cc29b03f6 0x5ac29182db028a 0x10a45c780d08177) (w 0x1c740d281a1000e 0x10b4228835f15e2 0x23d447f87570ebe 0xd4c0528c4d04da)))) (q (q (q (w 0x5453e83ef0176 0xa34079829b053a 0x14ac02e80331bae 0xa5c46f81910caa) (w 0x8343a140078132 0xb1449f8a4b06a6 0x313449f40bb8122 0x1c2688353014a)) (q (w 0x1740da81910176 0x7c4528829711be 0x195404c82fb1afa 0x1e14e828d0536) (w 0x17ec1a983ef10a9 0x19c412380d3058a 0x258447c895300d2 0x17400a800712ae))) (q (q (w 0x7c414b88df1bae 0x195404c82fb1afa 0x293c14e828d0536 0xc445a40078536) (w 0x19546be8007071a 0x1e146829b053a 0x34c01983a91831 0x240c4ab82470f52)) (q (w 0xa6c6a1844706d2 0x1c41b80f3015a 0x17414b88df051a 0xc461e89e88063) (w 0xa5c46f8007106e 0x604455403180ba 0x283401888b51146 0xa34079829b1a86)))))) (q (q (q (q (q (w 0x237c0038837015a 0xb62018c05d052e 0xa3461e88f901c6 0xa5c46f8007106e) (w 0x1a6018847300ba 0x1c0c5d88ae30f0d 0x232c0c7876513ae 0x5ac16d82f10e86)) (q (w 0x35ac33884251126 0x10e41f7863505da 0x69c60c80c70196 0xcc22e82d900aa) (w 0x21044818957048e 0xa6c00a8069134a 0x20dc056828d01e6 0x26414b88df000e))) (q (q (w 0xc4239865700ba 0x35ac338832480d3 0x18d469582ed0f36 0x3cc14d805d07de) (w 0x20dc04c829711be 0xb6402a852b0286 0x11cc32b8007053a 0x22d400a88bf0062)) (q (w 0x1a445182471156 0xa5c46f829b051a 0x1c04c8bc6800f 0xa6c1e78214800f) (w 0x1a018c0070906 0x292a003c03113be 0x206421d403185ae 0x80c0494069865e)))) (q (q (q (w 0x73c15186ff033e 0x7d2049c4e3175e 0x24c52889bd0ec6 0x46c5f0804100d2) (w 0x1c6437780ef023e 0x189c00b8029005a 0x1ff43ab875f0c46 0xadc5b18db916f2)) (q (w 0xa6c1468a4b1b86 0x80414b88df01e6 0x1c0a98459096e 0x34a41df8390802f) (w 0x1c08c82d11bce 0x292c0f580168053 0x20dc00384a50052 0xa5c46f829d190e))) (q (q (w 0x21da00bc29d1512 0x257a014c8790d8e 0xa6c6b58a2114e2 0x5c01484590402) (w 0xa74003829711be 0x1102034c837002a 0x213c034898f0012 0x237c00b802908b2)) (q (w 0x1c00a829d052e 0xcc6db4069906e 0x37343638b711322 0x321c1008069058a) (w 0x5c014815308b2 0xa7414b88df106e 0x5c0448007002a 0x91c00a8007051a))))) (q (q (q (q (w 0x1c00a80170112 0x5e14b88df051a 0x2acc25a85a50041 0x1fec0e880aa8043) (w 0x1b9401089b5067e 0x11645d08973177a 0x27dc38e80f3015a 0x18644e488030ebe)) (q (w 0x2c043ab84e313d6 0x1d5c4f58afb0052 0x3cc17283131602 0x12cc1a240218566) (w 0x25cc55987250f32 0x32c0678b091166 0x27ac271871d13ee 0xbdc3ab875f1056))) (q (q (w 0x221439180ad08b2 0x8442b889d1026 0x27a2010c0f30566 0x1dbc3c68c3d1442) (w 0x80414b88df180a 0x23345e38d6a80d3 0xa6c17b8be700d2 0x5c6da893f0042)) (q (w 0xa740038201106e 0xad40488015051a 0x2c1c14b88df1496 0x32c0864021802a) (w 0xac17b85e7054a 0x1ef437287210fca 0x2e844b98ab3177a 0x1c744fb8afb1612)))) (q (q (q (w 0x1d5c3af89eb09c6 0x2b422c80211a7e 0x5c49f8db501e6 0xa5c46f8201106e) (w 0x292c14e8007051a 0x1b1c583402180ba 0x2e9a015c007002a 0x237c02e802105ae)) (q (w 0x1dba034c201052e 0xb642458001180a 0x2a143ae86ed0bee 0xdbc61e80690312) (w 0x1c1468201127e 0x2b401082cf053a 0x20dc14b88df00ba 0x268a000c02b1b7e))) (q (q (w 0x129c0c48e0f00a2 0x29a466c82690672 0xfc460b80090a1a 0x3cc0158001141a) (w 0xa34100893f1b6a 0xa5c46f80ad0042 0x20dc003805d08b2 0xae1688c048003)) (q (w 0x1c01586c71135 0x5c000889d0042 0x442b8d55002a 0xa7441b8017127e) (w 0xa5c46f828d000e 0x15bc1b240018402 0x14ac0d389ef018a 0x4100848106aa))))))) (q (q (q (q (q (q (w 0x20fa00bc29711be 0xda4010c1ed0066 0x28400b83531112 0x215c44088930f5e) (w 0x80414b88df0536 0x414e828d1aea 0x34c0198d1a8057 0x2c8c4a94051814a)) (q (w 0x2d643af871d179e 0x1c14e8a89014a 0x1a614b88df0402 0x3ec16680311345) (w 0x294363844d0066 0x21bc4d2898712ae 0x237c003801500d2 0xa346ba8201052e))) (q (q (w 0xa3449f8001053a 0x2f3c51e89ee8063 0x4dc12c406981a6 0x1bb41768c6f1236) (w 0x1d5c3ae898f13da 0x2d6436380170d82 0x261c0c8852b0ade 0x29403488391266)) (q (w 0xa346ba80f3000e 0x1204655836f053a 0x237c1238c1d0c5e 0xd5454b81a7052e) (w 0xc610080010062 0x2a22034c2f71ac9 0x129414e802b0062 0xc636380068057)))) (q (q (q (w 0xa34018832d1ab9 0xda40158b250402 0xb2414d829d1be6 0x8a46ae40898002) (w 0xa3400a80891322 0xa6c14e8df306d2 0x5401480010592 0xa740158b25000e)) (q (w 0x4fc0aa40298002 0x80414d800710ee 0xa7414680291aea 0x199c0008403027a) (w 0x1e00386c70056 0xda44af832d0041 0x35d44c780d3002e 0x64414e828d127e))) (q (q (w 0x100c0148601028e 0x237c01581190002 0xc402e8201052e 0x5c26d8250802f) (w 0x2c1c0158001000e 0x366c69f4001802a 0x16cc1638b02800f 0x29443084015831a)) (q (w 0x744dd8840802f 0xa63658d4c8043 0x251a015c293149d 0x2c4c38280010052) (w 0xa63b18d810d46 0x19ac3f5806502e9 0x1dbc31f845f0b06 0x18bc00089471496))))) (q (q (q (q (w 0x129401488371626 0xac3b18d810d46 0xc614a8a888053 0x15f445540298052) (w 0x22629e8d4100cb 0x17aa049c001128d 0x84c4c4409993c2 0x2ae09a83d88143)) (q (w 0x1a9205dc65f062d 0x1f82067c69314d6 0x1f9c61d40d18cfe 0x2ae055842881df) (w 0xc9a086c87104a5 0xa54450412384ee 0x6442a841358532 0xb5c014413d9496))) (q (q (w 0x4fe0b58aae8053 0x12610f81890091 0x50e22b80b31565 0xb1425f80b30a05) (w 0x5562688aae828f 0xb040b5c14f155d 0x6d62c088c8831f 0x2aba0eec33d13a1)) (q (w 0x7b652381eb8626 0x8a0f8c00114b9 0xe3c3a440238002 0x80607989b083f7) (w 0x149c24c88b9149d 0x5c421f83f707c6 0xa64455420388ae 0x80e22d8203041b)))) (q (q (q (w 0x22ac0da828b1145 0x1212109c2c10532 0x30bc31d42158d96 0xc2415884a71172) (w 0x85436583f707c6 0x14d41308af50ad6 0x1d7c4fb84030cce 0x654109828b04d6)) (q (w 0xfcc20342138582 0x8a654c8382842b 0x22f211dc1f11175 0x3cc5a642599a9e) (w 0x22f464988b48563 0xe4c39e42c994ba 0x96612c890a85af 0xb6e47786f91179))) (q (q (w 0x2e02176c6370731 0x2b422383f1003e 0xbf663d88de85e7 0xc1635f86091525) (w 0x15ac189c64118b5 0xcb622d8836862f 0xbf44a3432f93d2 0x8be11782ee85fb)) (q (w 0x420080bb053d 0x2b9c30f81b70d06 0x13b205dc3e3045e 0x20dc46f89e9187a) (w 0x2a2457386831332 0xbf43c640bb8176 0x1a4c2538a6b106e 0x27a4081893e845f)))))) (q (q (q (q (q (w 0x20dc3c68e11128e 0xbac6d48a930a26 0x41f483e308fa 0x293a081c6831332) (w 0x2a2408180bb1622 0x40e07b88a48177 0xbbe12684ff0e2d 0x19ac171857706fd)) (q (w 0x293c50f87ed0332 0x30bc58887a513ae 0x2cc357878d088a 0x237c04d8337066a) (w 0x129c5358837128e 0x4573869305de 0x2ee05d86831332 0x237c2ba8c7b0f19))) (q (q (w 0xbac6d489e9128e 0x11f42538a6b106e 0x2ec1f483e31526 0x1a4c000899915ce) (w 0x160c11740bb8d06 0xa643578a4f052a 0x2da400089471a9a 0x2ec19a83370c02)) (q (w 0x29c16084bc85c7 0x1e340f989e885d7 0x293c0b08389025a 0xbac46f8293010e) (w 0x1a4c53584a70d06 0xca404d8d4d106e 0x2a240318dc907da 0x251c5b4833505c6)))) (q (q (q (w 0x1d8c2ce80010c02 0xb844f440878176 0x18045b485810ad6 0x198c182409b8d06) (w 0x63a0f9c087049a 0x36c4639824d8eb2 0xb860ca864308a6 0x113c0da8565031d)) (q (w 0xfdc14589e9127e 0x190c0ca82e11512 0x251c5b488df0136 0x2b940f984fb0f1a) (w 0x2ec2ce8763010e 0x21e00086010d06 0x26e6a6847b16f9 0x27a41f184850705))) (q (q (w 0x2c1c31f81950aca 0x2da43b1859d010e 0x20dc19983350c02 0x237a05dc5cd0136) (w 0x2ee05d81f3852a 0x293c171c29311bd 0x1674189878f032a 0x18c3008b690ec6)) (q (w 0x93457a42eb8176 0x6341428c7311be 0x1d8c2ce8791149e 0xbbe19a860116d2) (w 0xb32126c24d1191 0x1e3404b8a4b0066 0x11a420e808313d2 0xcdc6a6848d06f2))))) (q (q (q (q (w 0x27a4184878c8107 0x20c41b856506c6 0x634639824d11be 0xca43b185c70b3a) (w 0x18045b4866b07da 0x18c17582ef127e 0x18fc05d8a890b9a 0x932041c087160e)) (q (w 0xa4c46f8195048e 0xbbc49f8083149e 0x2ec544806305d6 0x18fc300876316d2) (w 0x20da041c087160e 0x18fc126875905f6 0x21c5838a89048e 0x2dfc0fa40bb80c6))) (q (q (w 0x65412889bd09ae 0x93414c80ba849b 0x1dbc30b893f07d2 0xccc19a854f0f22) (w 0x277205dc23d0106 0x93615982e51a76 0x20dc3b780a7164d 0x30142538a6b1a9a)) (q (w 0x196c4f486930d52 0x162452542cd847a 0x275c16682d105ca 0x16ec3fb87ed143e) (w 0x2ec14c8a8900c6 0x27a40438b070c7e 0x237c11e80830cb6 0x2bd2031c02b149e)))) (q (q (q (w 0x271a05dc2d51b86 0xb361518c81039a 0xb5628d83e313d1 0xb52175cd4d106d) (w 0x4a417586a90646 0x3de031808301ee 0x1d3c22d809b106d 0xc22094c43f05aa)) (q (w 0x116c4f482f71aca 0x353411782eb127e 0x40b8828b0252 0x9840318087160e) (w 0x3dc0b541298a6a 0x21c583863f0eb2 0x3de12480630312 0x3dc54481291a65))) (q (q (w 0x6241248af5087e 0x20c52140f780c6 0xb4c056854c8253 0x3dc094416b88be) (w 0xb0453586a881ef 0x20c34980f70566 0x33c44568b2c81ef 0x11d4030805f127e)) (q (w 0x2a2402980810516 0xd6c19a816b03ea 0xbac3b780b30322 0x135c2698a6b045e) (w 0x129417d89bd14a2 0x413080f704a2 0x21c583863f0d26 0x250a029c0630106))))))))) (q (q (q (q (q (q (q (q (w 0xb7c14a86a30182 0x17e26b8d4d11be 0x1aa2030c0a715b5 0x20c029805f07d6) (w 0x14b42d1853c80a7 0x4029894680bf 0x18e11e865a80a7 0x1ec2041c5bd0a8d)) (q (w 0x2bd2060c4d705ca 0x23fc6e18c7f088a 0x6dc07bc8d911fa 0x1d5c356896e8253) (w 0x7920fac0b30332 0x7d446d88e5088a 0x209c55140398072 0xe44718917158e))) (q (q (w 0x113c0da40398252 0x18c041895112f2 0x266447188af12ea 0x4a62de8685139a) (w 0x1114458806312a5 0x27043f6866b162e 0x24d40598dc304ce 0x26f401c863f0252)) (q (w 0x2abc60d82b305a2 0x1a144cc89cd0182 0x4a60438b070b7a 0x7d604182131205) (w 0x23fc0598dc3088a 0xe409488d911fa 0x26644e68087160e 0x30455785bd0d0a)))) (q (q (q (w 0x306c4de82d10566 0x14c049828b01ce 0x278465a81848073 0x16d43ab875d09c6) (w 0x25e429581131bee 0x92447e82f70106 0x20d4497891712a2 0x1a144e6858f11c6)) (q (w 0x270c58b41138b7a 0x24d4094c0b313ba 0x6140f288da830b 0x19aa0c2c45b0252) (w 0x27ac3f688cb0406 0xbdc4ee87571382 0x61447089130166 0x18fc2de8685139a))) (q (q (w 0x7d446c418581ce 0x116c2de8685139a 0x370c22d896b11f2 0x61446c88f90e4e) (w 0x1a144e6828b0226 0x1fe2089caaf0b7a 0x184c2f7840100ae 0x44c1f188c108ee)) (q (w 0x21c583803908ea 0x16f43428999072e 0x306c4de82d10566 0x5c402980c10126) (w 0xa041e981da8073 0x177c1b485bd0ad2 0x116c4b540578516 0x23f447c88a31b86))))) (q (q (q (q (w 0x82c0ad411391b2 0xf4c02b82110516 0x14c2de80390ad2 0x29c0c68a8c8073) (w 0x228441b88e111ce 0x287c4eb8a5f04c6 0x234433587f70fda 0xe5c1e985df06ae)) (q (w 0x16f43428999139a 0x2c1c31f80c1155e 0x306c4de82d1010e 0x56e0c689ce80af) (w 0x5fc0e7819d02f9 0x18ac313843b01ba 0x129c08b8be319ae 0x2e3c078814b0d42))) (q (q (w 0x4c0538033163a 0x20dc46d88e103ca 0x1bc44688aaf1142 0x664452401393ae) (w 0x287c0098c8717ee 0x234433587f70fda 0x22ba009c63f155e 0x11dc32d40dd8206)) (q (w 0x10fc22989751182 0x5ac4e087ed0cd6 0x321c06e81890332 0x21c5838a890c7e) (w 0x273400988df07c6 0x2abc2de86851332 0x306c4de82d10182 0x21c5838a8900ae)))) (q (q (q (w 0x29c54d811c8027 0x207446d88e111ce 0x18c4e6883711ba 0x280413140dd9332) (w 0x18c04188d101ba 0xe454480570026 0x306c15982d1137a 0x30455780930c7e)) (q (w 0x163c2de86851332 0x4e0438b0700a6 0x15ac5b4806313d1 0xe600986010aea) (w 0x18c2528d8b0edd 0x286424440538026 0x65412380ad04d2 0xe1c544802705c6))) (q (q (w 0xf8c01e878d127e 0x16044f486790f22 0x20dc19983350ec6 0x180401c805316d2) (w 0x362c5b440398026 0x2fc20e403d8c02 0x18d416f8b7d0136 0x185c4cc86a907be)) (q (w 0x4c1e98a31007a 0xbec201814f047a 0xe601c8d4d094a 0x15ac5b4806312ad) (w 0x180425280390aea 0x362400940398026 0x251c252876f0072 0x297c10a40138002)))))) (q (q (q (q (q (w 0x4a01cc45b13ae 0x29447140138736 0x63c4ee403d814e 0x20a2029c8e311fa) (w 0x16c434f405788be 0x13dc0ef40838976 0x74c08481fa810f 0x8c204dc2a3054a)) (q (w 0x20da05fc1d710e2 0x30629083db16fa 0x2b1a06ec46713d1 0x4c4af40f18586) (w 0x4265b4840a8207 0x44ae85851341 0xb2c0ec411799c6 0x53e49888de823b))) (q (q (w 0x5f623884f70a4d 0x111c4cd81bd1831 0x91c23180ad01a6 0x6161a7860e82ff) (w 0x1d320cec6fb0095 0x1f2c36f81d104ae 0x6ec0f341bd8bfa 0x73c12a8b350dfe)) (q (w 0x7b20ddc18d0a5e 0x2bd43fb8189143e 0xacc12386450cd6 0x66605281988313) (w 0x29405680b9155d 0x19dc1248ad48173 0xe942a141d781e6 0x245441041d98746)))) (q (q (q (w 0x22ea00cc0190036 0xa6448488df01e2 0x47a0edc28b052a 0x13920efc0a702a6) (w 0x46e08d811f008a 0x25020f2c4d90601 0x21ca0f6c9450002 0x2c1a0fac8750002)) (q (w 0x24c4d641fb89f2 0x212c00088468407 0x2574000895a8417 0x1a94562822e8423) (w 0x8560098a5c8427 0x48413184531401 0x3534117412181e6 0x9466eb8740845f))) (q (q (w 0x45a12ac081147d 0xa5c4a341179b1a 0x6b60ff81ac84af 0x35a084c5350211) (w 0x119c58e40d78ca2 0x99e528889683ff 0x15ca140c9bd1325 0x30f407142cb890a)) (q (w 0x126160804881c7 0xc220bfc65102fd 0x12dc0ef42d38cd2 0xb56124872e83bf) (w 0xe22004c4470011 0xb0c2fc42e58c8a 0xbbe32688c285d7 0x20ca17dc299113d))))) (q (q (q (q (w 0x7f405142fd8572 0x14622880508147 0x7820fec4530765 0xaec4e941e1894a) (w 0xee11f803a8603 0x55a0b5c0f302d5 0x1c44248415794fe 0xc1615d83a0847f)) (q (w 0x1492066c9590199 0x111c0b643098322 0xb3615d82cc82db 0x2c1a189c46b1459) (w 0x1a2c58343418cbe 0xd3e3468b06868b 0x2c1a119c233160d 0x45458343518d6e))) (q (q (w 0xd4e2fa8b06822b 0x2c1a1abc6b5160d 0xa3c583430b8616 0xd662828b06851f) (w 0x2c1a186c30d160d 0xc54583430f861e 0xd6e6ab8b06862b 0x2c1a1b1c4ff160d)) (q (w 0x1aec58343658d7e 0xdf635e8b0686db 0xf421bfc6b9160d 0x44455743898d56) (w 0xb7616e8aae8223 0x2aba167c2cf155d 0x13c557416982d2 0x5760ae8aae809f)))) (q (q (q (w 0x2aba10dc21b155d 0x49455742e785ce 0x49e0938aae824b 0xbba08cc11909c1) (w 0xe362f081150a56 0x10021c8c35306d9 0x576291866102ba 0x64e1bf819306f9)) (q (w 0x1e0c3d58cfb02ad 0x1f1c39c8330872b 0x27845d88a751a82 0x1d7c3ae8af113ee) (w 0x6442bf80f30eae 0xcc62238c3d015a 0x107a1cbc4511715 0x1baa1cdcd1702aa))) (q (q (w 0x2b3463243a18322 0x12fc63d43a38322 0xea60278126874b 0x12bc0478313086d) (w 0x1aa2189c3fd08d2 0x44a743b18506 0xb0455343b38026 0xede0ca80b3165e)) (q (w 0x23f44818ad110b9 0x237a1dcc8f911b2 0x24ea1deca4b056a 0xf3e08a83c78466) (w 0x1b0c00143b38766 0x4c00083d1928e 0xd04185837c87a7 0xf761a9836487b3))))))) (q (q (q (q (q (q (w 0xdb428981450459 0x29120a2c23306fe 0xc34200422d87c6 0x130c41b43df861e) (w 0xfae009800287cf 0x293c03e83d10229 0xa14149893f128e 0xfbe00980010bc2)) (q (w 0x4c00083d1078d 0x200433543d187de 0xe2c14a803e87e7 0x130c1f183791af2) (w 0xe2e119836c807f 0x11dc46080c5007d 0xde411683e30c2a 0x7f612781fc807f))) (q (q (w 0xfe1f7803f07a1 0xca414a812d1511 0x293c142893f07da 0xfc41b8001128e) (w 0xf441f7864f045a 0x1fb41598cac807f 0x16e41e683270c46 0xc4f4878d08ee)) (q (w 0x14540478363128e 0xfc1e9836509d2 0x4c00083ef07a2 0x293a01fc59d094e) (w 0x113c14c862b12d6 0x106c3c6859b0b72 0xd94274847f011e 0xccc41b86c302aa)))) (q (q (q (w 0xc4f48079066e 0xfc009864f11be 0x14541ee8870807f 0x96c565811c825b) (w 0x22c4047837e823b 0x1ca212dc1450466 0x22521eec08f095e 0x1cdc36f81ab07f2)) (q (w 0x13d40cb8af10fae 0xc5c0bb87eb040a 0x17c41e6835f05de 0x19041ee898f089e) (w 0x22f40a280550a56 0x1804427894912be 0x5de049859d0026 0xd7c19d80ab0b71))) (q (q (w 0x2382055c643089e 0x19d452580ab023a 0x1a7c0ca86230cee 0x1ffc581853b195e) (w 0x1fac3f68af114be 0x65e295858f0b3a 0x65c1e6820d07e5 0xefc11384a71ab6)) (q (w 0x190c21082c70026 0x6d445141978126 0x113c1e8830b1142 0x51411988ab06da) (w 0x164c0bb82c7032e 0xefc113858f0b2a 0x65e0aa80930026 0x14e20d5c1951765))))) (q (q (q (q (w 0xa5448c83f30cee 0xf740d588e5023a 0x96c02a86411ab6 0x129c0bb82c7032e) (w 0x163c0aa80930b3a 0xefc11385930b2a 0x2b2c1b2411d8026 0x16e40bbca4b09d2)) (q (w 0x1ffc34f86230cee 0xf744c383cd0fda 0x255c163814500aa 0x164c08e89a3116a) (w 0x167425382270b2a 0x5540498013077e 0x65e16282e2823b 0x14ec05581150289))) (q (q (w 0x188431186730cea 0x1ffc0cb869f0cde 0x1fac3f68af114be 0x1604321844f0cd6) (w 0x293c1ee83290f1a 0xba43b7833513d2 0x24c2ce84a7023a 0x2ac1e8411d82aa)) (q (w 0x19cc33a88df0a76 0x1a7c0c886210c46 0xca42ce84a71606 0x1ffc52f87eb15e2) (w 0x190c227866b0fda 0x24c19a83dd0f1a 0xf4452a893e8157 0x2ac16288df050a)))) (q (q (q (w 0x113c33587eb13da 0x27a41ee878d0c86 0x36340aa876f066a 0xdfa055c093023a) (w 0xa08ec08f095e 0x19aa055c0130156 0x51632183f114a6 0x187441b833d181d)) (q (w 0x4441b41978c36 0x20da008c59d094e 0x19ac3f68011067a 0x24c2ce84a7032e) (w 0x27a404980ab065a 0x446ad83ce8023 0x237a008c76f0126 0x2ae1f7809300f2))) (q (q (w 0x2ac1f38823106d 0x2ae00886010212 0xfc33b8acb1495 0xf343f687ff0d3e) (w 0x2ac008859d094e 0x1e341e3803f8126 0xcd40aa83dd058e 0x27a4055864f106e)) (q (w 0x4430081090022 0x16e415e81768213 0x2ac32783f1007e 0x4c00180930212) (w 0x382008c01113d2 0x11d41b281410616 0x23c2578433087a 0x441e3403f866a)))))) (q (q (q (q (q (w 0x2ac19b803f0f1a 0x2141ef83648023 0xccc1c1838708fe 0x441f183350c2a) (w 0x21c4186812c807f 0xd941b18476810b 0xde403c88368157 0x4c001871f11be)) (q (w 0x182c00883e30126 0x9f2070c03f07de 0x2b741638553003e 0x239c4f58af10c9e) (w 0x584644856b0f36 0x236442d80d3014e 0x1674253807911ca 0x2466c401f8c82))) (q (q (w 0x242c477887707e2 0x129c00f884f131e 0x5f4293843f106e 0x4541f1808507b2) (w 0x1274049801307de 0x126416584c70986 0xfc1a9801101c2 0x7e04986c30023)) (q (w 0x287c01fc7c30869 0xfa070c8071006 0x7c001403f9392 0xd1c16641098026) (w 0x1842096c2f7060a 0xe452b41418212 0xd4201cc58108b6 0x149c30984990712)))) (q (q (q (w 0x42430b41778212 0x65e41e8d0482fb 0x35bc17381550cb1 0x8162bd8a5c836b) (w 0x19aa106c1970735 0x4541b6422781e6 0x126c54888d684b7 0x15f44ae427d8066)) (q (w 0x6c60d88a5d1342 0x1372171c08f06f9 0xd8c11542e78212 0x17842c5811485d3) (w 0x23c1ee836506ba 0xc2c1a0836c85df 0xca6178836c860b 0x46a68dd703c1))) (q (q (w 0x24b40dc812683c3 0x5a60b48400824f 0xab615681110801 0xd941b684af0945) (w 0xde40cb432d9abe 0x35bc0da815504de 0xdf41078232832f 0x6d66af83650556)) (q (w 0xcee2f0807d0229 0xe0e19385170c25 0xe1e496801f0c25 0xca20bbc1770a35) (w 0x93c19f87d906b6 0xcfe53283b08653 0xdf2004c00917c5 0xf7c19343899596))))) (q (q (q (q (w 0x13140b880868763 0xf1e6758566810f 0xf3630385e10609 0xdb2004c0ad0011) (w 0xa3c43843d19596 0xed4012841e87cf 0x1a043e540258776 0xfb61b182768777)) (q (w 0x32cc565837d064e 0xf941ff8bf887df 0xfd60aa83a907c2 0x55423d8d170419) (w 0x2b2c16782aa841b 0x2b2c16785d887f3 0xd8c16543ff827e 0xf441f383ee8597))) (q (q (w 0xf9e6598d5f126e 0xf8c469801f0c59 0x101e261871e803f 0xc566af83150721) (w 0x1dbc08b806514b9 0x40404780e480cb 0x17841e340e58a46 0x148c1ea808f0c0e)) (q (w 0x29d41198a6b0a36 0x26b2080c5ab0afe 0xdac08b857f13be 0x271457a43918ede) (w 0x160c19e845b0782 0x25c68243c18322 0xc5c59a80cc878f 0x258a066c6430b06)))) (q (q (q (w 0x2841be440b890a 0x2c4c047811d0a46 0x19e03382ca8143 0xd402c807509e5) (w 0xa02cc6f50faa 0x27404a42cb842a 0x160422d8814812b 0x16845e8440d81e6)) (q (w 0x106e0fd837c8833 0x251a0b7c16f10a1 0x2c4c109441d83e2 0xc4c4ed82ee8847) (w 0x13a406b43138c8a 0xd8c119837c884b 0xc9c52482771a9e 0x251a214cd5f1596))) (q (q (w 0x1094435442d853a 0xd342418a210a46 0x1014578886501a2 0x12b4204833d0692) (w 0xe8c3ab8083094e 0x19dc70680e11766 0x169c2148a4b0122 0x203c0fa88690afe)) (q (w 0x216428f887710ea 0x237c0798247085a 0x20e0f5813f0ede 0x38614e828b1211) (w 0x38443a828d10b9 0x8c2041c2570106 0xd366af8acb07de 0x1d9445789c113f9)))))))) (q (q (q (q (q (w 0x5e21f7cce91822 0x5e607980ad141a 0x5e44a88ce7115d 0xfbc1788327042e) (w 0x101615c876f1a86 0x10240ab80cb1009 0x2e8413f8b350b3e 0x6442bf83a31612)) (q (w 0x12ec4f5871d13c2 0x22c44998839095a 0xbf43ab875f0eba 0x3cc0568b6302f2) (w 0x5e62d382b9048e 0xc9c13b83630a45 0xe841f784a705e2 0x22bc4ba84830afe))) (q (q (w 0xae4202817912fe 0x39c138834d1496 0x169c46f813f03d6 0xcf44ae41798ede) (w 0x148c21f84730822 0x1d7425389f713c2 0x2b45b182fd0ebe 0x8e41d043ef8572)) (q (w 0xfbc4bf88af08e6 0x8e615c876f00ca 0x1a5c1ef8a210461 0x5e4047823908e2) (w 0x292c46f876f0b4e 0x7ac0738271069a 0xa7a0bcca5d027e 0x2c240ab42398002)))) (q (q (q (w 0x1c7406984471742 0x1d5c3af898f13d6 0x2b44af8b591442 0x22f44d989811ace) (w 0xd34525823902f2 0x4fc3b788df01e6 0x9c404180e703d6 0x33e4451415784ae)) (q (w 0x22ec61e895c82f3 0x25fa11cc179051a 0x23fa1d0c8fd051a 0xd2451083318662) (w 0x1c4c15c84bb0746 0x15fc5258dc31c1a 0x23d41a685a70322 0xa3448388a31042))) (q (q (w 0x39c0f5813f0002 0x251c46f8239015a 0x1dbc04181570742 0x8e61bd89b28107) (w 0x20c14b82851211 0xec2041c1570472 0x146c1b1827707ea 0xa746eb834d0a46)) (q (w 0x4fc0f5819702aa 0x4941c080e482af 0x345c106839b0a36 0xa7c0aa813f08f6) (w 0x4fc0f5819702ae 0xae401f87dc81cb 0x17841ea8a4b0c0e 0xd94496857f1abe))))) (q (q (q (q (w 0xd8c4d68ced07b2 0x85c13b8a5111da 0xa3411c83271176 0x237c07282710616) (w 0x7ac0418155032e 0x296a041c13f0ede 0x22ac36c81370cf6 0x2b40df84ad0692)) (q (w 0xeb402f850b0dda 0x27842d982c30356 0x4960ca8a070eba 0x4944578c1312a1) (w 0x2f7c376806514ba 0x654503875d13c2 0xe52092c76f0b66 0x2cd409b81a30812))) (q (q (w 0x369c58681ab0a16 0x16cc16181950afe 0x1d7c38e875713d6 0x281c3ae89e10dda) (w 0x8fa0abc0ad048e 0x111c003805f01b6 0x55c4c5817f07e2 0xb0c00081951442)) (q (w 0x1d7c4fb875713d6 0x91c503875d13c2 0xb2416c405f815a 0x27845ef800100be) (w 0x6541238a070eba 0x120c3b780830b66 0x91c0418125106e 0x17e46f805d0002)))) (q (q (q (w 0x66c4f0870b0201 0x2d6436084830eba 0x359c056821f12be 0x22f44c08391135e) (w 0x4fc000805d00be 0x91c3b78083032a 0x45400f405f91be 0x95c02f8946815b)) (q (w 0x40614e885880bf 0x297409286290111 0x2263b785b3032a 0x241c510827f0661) (w 0x3a4044828d1042 0x27244f0880317be 0xb0c2d98af30eba 0xdec000876f032a))) (w 0x237c02e805f0106 0x251c02f8415106e 0x251c2e8805f02ea 0xbf))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040049),(1,2064508),(2,2804112281281264459785),(3,28412966877251568434323481),(4,27808503967441504933453830),(6,2231320102577810059113947012988934),(7,59156893052108737706391653046831841286),(8,1085497817156272224),(9,16980516960),(10,1032479775533247787902085439517),(11,132507124989996),(12,170436516552711),(15,72846562254848522342678624),(16,13208895634119619584007),(17,16711131233),(18,71636972352453842063007840),(20,139104395632684),(21,1482792),(24,1482776),(26,9740205143287027277828),(27,9740205152083120300036),(28,20106967010671779840553351153358970886),(29,72846193301952654541660305),(30,954862078995406869),(31,127243427479589532511674404),(36,90673605782064157847527453),(38,212522434562944746281378621978594027842483066687766532),(39,79724055724060),(40,250090184765695795595082702873),(41,762647536580124115979876016148),(42,13423403111),(43,963886876610732057),(44,35810893623244741595004480414500346161965190684676),(45,1823983139865886726),(46,2039832),(47,76170739107693264246669340),(48,1022641234502095135462077472793),(49,1085497266058633312),(50,1080989268317634665),(51,8892235954474548445280),(52,314467903544854217831882334249),(55,703177749821777115434740514833),(56,171516935714046995026365991337392745947142),(59,14610325736477352624161),(60,995364245246484533),(61,126940162754778232313184264),(62,544996034964021289),(66,1085489017036718176),(67,1139531116677636192),(71,122609975935072),(72,136897586765883),(73,1974392),(74,1022563257384606274704002695187),(76,128452537753125304679178285),(77,28683330122368432716989370272080975888956438888477),(79,12544200349672429297683),(80,626472016933849006952684699744),(81,311994441502340579984106831878),(84,136902620020776),(85,8892402604704801996896),(86,72845750530514053025808480),(90,11363460090922572947476),(91,9187437930890198024340),(92,9334381293209909403669),(93,37886770858703129731698235090246410281),(94,983092),(95,41209921992679064646194120904072233004),(96,579423041886095876483701276756),(98,14362927207),(100,1204362756497131427831292435307499367887478790),(102,2182529576029539434772245727333081180227116807284047683588),(103,1139548157295460380),(104,124825944788752548711850034),(107,12617996333166656675859),(109,1396168114978594847),(110,109959283679257),(111,131951663972464),(112,10268639286),(113,31133566480215799031472153),(114,564565039929399401200904142876),(119,3300664113795222711140600014906880546931081220),(120,11363757329598632009769),(121,974901),(123,291316934399190475856651725782755853123629),(124,92369782481033),(125,29319144589005041095122969),(128,136900472274968),(129,1085477469681352776),(132,132507057758304),(134,8892186430273219199020),(136,102815008776220),(137,35228598830789708346574142234926956589),(138,132507191197798),(139,125357748199465),(140,8154442781860312129565),(141,25942836127355588952794822908137608699918113996806),(142,1126030763155767392),(144,4868342861753830223217382576594969),(145,855787294032117804),(147,544756488365000810888507949084),(148,299612622483192391519298822173),(150,234974297260150668012528830949812091011995997386702854),(151,113944505517479178828718100),(154,10268082216),(155,89464347776934416151158801),(156,126940679326662691903455254),(158,11364032074464669016093),(159,10805313564),(160,1085498366912495712),(161,102763159216208514900205597),(162,36573843380489414190473284),(163,309517654655852341339250524189),(167,11364005052866367823897),(170,121510329843740),(172,29015916919841163460083718),(173,36573806527532013210411049),(174,8191345279403995955228),(175,11678261401),(176,36573843380488864299982873),(177,10805829728),(178,1121514515990118440),(179,135255903748198),(180,95668317437980),(181,626468990966340169152023789593),(182,1764780107087215558121285832908825),(183,8892330561402804772960),(184,10805780576),(185,10805715040),(187,4888595569262229911651664591568992),(188,495231028037505494648741077017),(190,1085489020191244384),(192,250090185208498719257721511942),(193,5050849863802034966606782434320407),(194,8892402629995381981281),(196,467977908693236217276134760489),(197,12685058092),(199,1139456889307177005),(201,75566940604991156847100007),(203,564565040150818895572272250908),(204,11363433064927097757721),(206,14499483130901624365060),(212,11437247068318063779875),(213,309517654655852345188011122733),(214,1324114368425951271),(215,10847144912193109418018),(216,1117024664285675625),(217,135253219131494),(218,72543740387033773367509118),(220,14966800539),(221,68628616563011850228200275941207121955),(222,1924905698787624871766354893517496589961598047575550771204),(226,131951663906868),(227,89464348029142593159110664),(228,9076870041043448692838),(229,562186018540358575371365719296923102830647),(235,1860055370077528117),(236,13134550210373220933668),(237,11364311326233700794413),(238,765079589112872284153543467028),(239,85837312243827926678839308),(240,9335174014714853982253),(242,9335178518315622957100),(245,12683935772),(246,8053981251),(247,8892177413727042240556),(248,2039920),(249,1253428),(250,83570937692184),(253,122610244370528),(254,36573843357957120523165721),(255,84629271813875194875027476),(256,13872496534515737862185),(257,16643981424),(258,131949516365925),(259,139104127393836),(261,8053981191),(263,131957435752551),(264,109959216758856),(265,626473226892677267668744339552),(266,16979460192),(268,8855234388183416438829),(269,139100904849436),(273,8855504637150434525229),(275,1693419987324829749),(276,626473226154816525115636392134),(277,11879653534),(278,1085498365570261088),(279,76473708671099032711266400),(280,614075690398775837049522159660),(281,16576921702),(282,37783396438949290068844589),(283,139104127639596),(285,92367030714408),(287,56494745666941290762334324301154730004),(289,9224218816401341014060),(293,33851730937318614556082182),(294,11364333864018348777497),(296,9187469457737326764128),(297,1085471976351596588),(298,131955422724237),(299,1482872),(300,5111617881073980528044867295027248),(301,9224480054867011813478),(303,619044377214654560521313239220),(305,1387210943368503321),(307,8117364591142791118876),(311,8117526766917590098068),(313,240186663971797407479105822745),(315,11879563308),(318,299617156545311750139668668441),(320,1139548158972755996),(321,16980090908),(327,131403384602726),(339,94905178115550792137392154),(340,855787295844155546),(342,75564800543957036741820444),(343,1135039061854986326),(344,100067638714487),(357,8322416736),(358,3501383071578177821898116451357111458084290566),(359,12685107228),(361,8892357582454034055264),(362,4169428086949274886189),(363,404296330044478132835677267246861796130854),(364,16711876710),(365,6004217218868554824317546430570504),(366,12685058076),(368,5131749243858214186558894144593945),(369,9224480040573360652384),(370,299614134230816770506826817577),(371,9298226491620458233901),(372,1004400035025109088),(373,37782769240638636752740393),(374,9335178504566089719852),(375,7261699390193855538080542301659232),(377,309517654213067433175907999769),(380,16980467756),(381,9335137971621834694693),(382,4612172457768638652436),(384,52174774864004437486456014873999548422),(385,12819325072),(386,137454926880894),(387,12819292304),(388,3457018417376734261557510067379293882184417284),(389,12819292286),(390,12819226750),(391,12819095678),(392,8892402629995650072620),(393,487335861904213638246521765032037177548850),(394,1108018012035080318),(395,4464598511229095051300),(396,1080994217999425581),(402,15237560108916392214578),(404,28319382151312957884245608498753542360732950200324),(406,8781505965829687066721),(407,116561655308377),(409,197),(410,199),(411,211),(413,8892407073116298600489),(415,139104059392028),(416,16577388670),(418,16846250110),(421,207996898847158477818741964804),(423,16846119038),(424,131406606360702),(425,132507191599230),(426,136903493492838),(427,135804652871806),(428,122609976205438),(429,131407411134566),(432,179226167279687),(433,122606217838688),(434,130856783429758),(435,124826203092707527279206455),(436,14362935495),(437,1080989266169634919),(438,1126035162746306686),(441,487303126885849986572636982142785829486598),(443,13135149190774270533667),(444,119311307448416),(445,138555176222774),(446,1126035161672564862),(447,1126035162746568830),(449,596759038729687972911307423840),(451,596759038213111577154568560736),(452,1126035161672540286),(453,1126030761478045798),(454,72846598742968721222590537),(455,1824016129241743426),(457,562187348295793579882683085095202246246438),(459,84628017435285878737109000),(460,16107118689),(461,7969952814325564178460),(462,235),(463,16912425057),(465,267426484283500700389649825833),(466,37783396443445195128086557),(468,66497856775236931906011164),(469,7221280614359363798183568682098724),(470,13134550210374026240036),(471,130567973429475023482552332),(473,16980516966),(475,250093207523047754730945486877),(476,4624914336662244264202323465044022),(477,2494998847509509771397143298441222),(478,102266661478445),(480,36573732668491526392160297),(482,12396644407632368042000),(483,8117414157132474056725),(484,12913288357382577635358),(485,309511609399357786510797807641),(486,7464545759476462741992036085923888),(487,16174268518),(488,1126035162746282110),(489,16174276704),(492,137453853139070),(493,114912724066400),(494,968391031161602144),(495,12818972798),(496,114912723607648),(497,132505178546272),(498,114912455172192),(499,9187320791113753428012),(500,132505178087520),(501,16174252128),(502,1004400032139182124),(505,113646923151042186589421672),(507,1085488469965480032),(508,9224214307853038501916),(509,14647120165776485146642),(511,8892172909575511212060),(512,11678236816),(515,596753900057039821689136218208),(517,8892321545957682651232),(518,299612018278591051579334762516),(521,7221379649562506696173298448048133),(522,136900472389672),(524,13134644789265474297924),(525,9224480042772383907936),(526,983152),(529,626472621175271765349925453920),(534,1253496),(536,2039860),(544,12544222867120810532893),(554,299612018463058492315960377350),(561,57728051781671),(568,119311441666144),(570,119311441272928),(571,16174686366),(572,1121496374048505952),(573,119311307055200),(575,122610379333728),(577,136903761928288),(578,119310501748832),(583,50779459603700455433273368),(587,124826092304153396034289690),(596,119989614136321549866778630),(599,16577650814),(610,139103053766752),(612,37783396443444093468778521),(617,139103053652064),(618,1112506214002770006),(625,3383611),(626,2150123604822501335320604474130436),(643,1004422578033639521),(644,16980074605),(647,139104261857468),(649,122610379268192),(650,122610378874976),(651,122609573568608),(652,122610110439520),(653,990910679237263456),(657,999920078052130912),(659,999917878492004448),(674,11363649242107526488084),(688,1139527816331092064),(691,1108016363505762406),(707,13872496543863264682057),(709,13208413752811003355206),(710,89464975092333711976595481),(712,2292179710789637620596498720129049),(715,9187446933140375142502),(717,98966248267805),(719,13134590746069945851940),(727,7261835529744121383076156460572708),(731,14765719765),(735,11363649242107862163485),(740,136905708085344),(744,136903492878432),(755,1396185707433091094),(756,59155534405518206276539250571538595876),(761,36574175462415135796535341),(767,3813592142563889999606603900427650984375795716),(786,990906280720932960),(796,999909628463685728),(805,1139527817203515488),(812,8117540287062321045652),(813,1085497266058690656),(816,999920078052008032),(822,136905708183648),(835,8006571527915635900440),(843,999917878022119520),(864,257507548283359593711190442004),(875,36573843421020160629440532),(877,14499438098204019703812),(879,14647012050793696116740),(880,6124859520507720564803),(883,9076653868811560468503),(886,3481897),(887,3514653),(888,3547417),(889,21762362033678585266511876),(891,3252489),(894,9924807708507631837218),(896,34154847867463557793947673),(899,3481959),(902,4888625281636745818016157822353497),(910,3514649),(912,3219739),(914,234970917024642749074449764047382063738605271225860102),(920,3547437),(921,3547433),(925,1328620170230988866),(930,3219755),(938,3350833),(940,299617156656046260526568996889),(944,113944653095951862753304596),(945,139104396091436),(951,1867876),(952,1769972933713297474),(964,136903627808894),(965,34155881029262267975639085),(966,1753174),(967,36573991003988746660323369),(969,9076870058637580877926),(970,381130873798179934303072853734262124519444),(975,51343216404663848929828644010869293062),(977,13208364209366676987945),(979,1396149973036736550),(981,1396149973036736534),(989,3514721),(990,1765436344710070278),(992,117659958976631),(993,3449189),(994,309521885859327508242703425577),(997,262470491963644309505084358662),(999,8855464068462991482920),(1001,14462819345579271913478),(1004,51509978324425546537373823031492870148),(1005,14610105065593773359110),(1007,1112493574183149722),(1009,36573732681995178113146921),(1011,163424709428498568361369796612),(1012,14647012061241271173124),(1021,11585127268431583174698),(1024,963880281621602393),(1028,2292174755704602402217194485432326),(1029,7379517368187006689334),(1032,30829600855720030204313616),(1042,1085478021920243808),(1045,2287666511357753344020),(1051,1736788),(1054,125357748953229),(1073,33249445000048514215288873),(1080,11678261344),(1091,4464580490782332067860),(1093,1139548159376588896),(1100,9150580424255361155100),(1113,1396185707433091110),(1115,999917878290677856),(1122,117655865073689),(1135,1474612),(1152,534980379236746088980470570511324378578950),(1159,15237848374478862467139),(1167,1253430),(1172,14905446618409539559458),(1173,2150098839976533167854894152990724),(1174,999920077515260000),(1176,11363649242107526488089),(1179,12685107244),(1182,89464975092337560468619289),(1183,1490998),(1187,2031736),(1190,742796666782169733297973993489),(1194,905319193217540233),(1202,8892321552557503938656),(1204,15237474508084322050083),(1205,299608088568588428247082311721),(1206,13134644787066249257001),(1208,89464679944432381115793433),(1228,1139548160517644384),(1229,25691703047370651400871958),(1230,37178453918299658996064292),(1235,34155954888288459867660308),(1243,1004424227301081185),(1244,846844682090604492249562013718),(1246,16980090924),(1248,3416373),(1252,3449141),(1253,240186664894157129163659837469),(1254,139105000063157),(1259,3416405),(1263,136902687375456),(1264,3481957),(1265,2924853),(1266,8117540282664878342240),(1268,1638472),(1269,3383607),(1270,3383655),(1271,11437445226701668032534),(1274,120960574890080),(1275,3514709),(1276,1121506820348362806),(1278,11363649245956488470569),(1282,76471531468848547030802482),(1284,170428463505415),(1288,1328587180855132166),(1289,7896107249999589056584),(1290,30528771542542449228791813),(1295,3547445),(1296,16711868617),(1297,36574359938870220851544100),(1300,139104999669869),(1301,8892330561406026121312),(1303,8892321552557503463520),(1305,9076770979996407218326),(1306,1085498363892342880),(1308,139103993299132),(1312,3791270979592454923379585587350416290236907524),(1317,1523770),(1318,1139548160853188813),(1319,1376296),(1320,16174686252),(1324,299617156656100321315491389460),(1326,1966192),(1327,3416421),(1330,139103052759068),(1334,107598382910851810972770345),(1338,13134568225872584024105),(1345,13134626772667739963428),(1348,1245208),(1349,139104126631980),(1355,2039862),(1362,16107151481),(1366,257522056795314166893839196185),(1369,12544222869320035377172),(1373,3394597273063037247507),(1374,1139548157295591468),(1378,1139548158973935712),(1379,11363464595622852927529),(1381,12819325054),(1385,12618117933655130808342),(1386,1860053724232704050),(1394,139104999932085),(1396,15237830327094399754299),(1398,11363757328498919055396),(1399,1126003273486491802),(1400,3383639),(1402,36573843362459620236214308),(1404,89464311135655545251635236),(1405,1396215947962236935),(1406,11437445230550093021225),(1408,1387141124380270633),(1409,1032479775680835256241600561188),(1412,11437512782895236112425),(1414,89464680084042320296747013),(1417,16980598910),(1427,102762421323925919114010644),(1432,102762421346442267177951261),(1434,13134568226422339739683),(1440,139102248345788),(1443,1130524467044843673),(1449,13208332683068834390054),(1450,11437373172956055093273),(1451,126033911292098154030465044),(1452,11363649243207575085076),(1454,11363757329598632009764),(1458,309517654655852345188011106340),(1465,32644797613767974040444964),(1467,89464680070535919931039752),(1468,240186059508878591315727818760),(1469,148568824826174063128862687240),(1478,113944653095951862283403284),(1479,84628054184644544429195281),(1487,11363577187812694728733),(1488,11437512782895235981337),(1494,89464348029139843910148101),(1497,309517654655852345188011122724),(1500,89464347821974261319671843),(1504,1531274456747122755),(1514,126035018231859363464044579),(1515,13134563722822712401961),(1519,1603406818917769252),(1520,703177749821822150881258446868),(1522,11364032118995359801380),(1526,107599010100150317097525289),(1530,4169428086949006385193),(1531,1387141124380139545),(1532,68916889258320926755881160),(1544,26297272802366881110859801),(1547,250093207596888775321025060889),(1552,139102919499964),(1561,103367511432038939215175750),(1566,3726625148993387438105),(1567,309519165702261730006217859080),(1574,31133566426172603503026196),(1587,299612925305010656780795355165),(1590,13134568225872583958569),(1592,13208400242012188368963),(1593,36573991008492346287743012),(1595,7221379652282700511306904238661652),(1601,16845856892),(1603,954846687443263509),(1608,13134590743870720876589),(1609,13134644792563942072356),(1614,139104999669853),(1616,905332389906620425),(1623,1603340847951945795),(1624,13134568225872584187940),(1625,16712130686),(1626,107598235323386771469148165),(1632,31133566412661804620914708),(1643,12544200349672429264915),(1647,139104999809212),(1663,34155954888289009623515181),(1664,32644797613770723155132457),(1665,11437512780695071825939),(1666,8117414157133011845148),(1669,89464348029142592689324040),(1678,119857371897885),(1681,609133602644441523650286567576),(1682,1139531664621174828),(1684,16980476091),(1686,139103053717532),(1687,1967574486820059665611604044750868),(1690,13135149190224514818089),(1696,107598567396306946577735716),(1697,564565343267803087557919940633),(1698,8855400992228812464213),(1702,139103053717600),(1704,9224480051020600803506),(1708,13208400238713586335751),(1711,16845856894),(1714,31133566376635756515336233),(1715,623990696393527666154492207129),(1719,117110136283164),(1722,1121514519010918552),(1729,7969930299079092404295),(1737,107599010095646715792498733),(1746,703179261901438377002587602964),(1747,10920981453922304860198),(1751,16040419373),(1754,12214247475),(1761,102266795630643),(1771,136903762026592),(1781,130870020457456594485321764),(1782,69956870540146216128191507422349918228),(1783,7261835532766731215143489757323300),(1784,13872496543862660800537),(1787,1387164214527172653),(1791,117659824758903),(1793,84628054247696038992486420),(1796,113643491687321268010688537),(1799,16980345019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1962041c83d04dd 0x35bc682808306f2 0x324c23c408385ba 0x27f43ae89e10322) (w 0x237c138876f058a 0x22406f81f48113 0xb461f40898002 0x2c245d087bd1012)) (q (w 0xf9c2588a4b0ee2 0x2ecc657859f075a 0x3cc2bf85a71926 0x643ae89e10322) (w 0xb144fe875713d6 0x1dbc0448a5d04e2 0xe22016c8df0002 0x22c4525808f1abe))) (q (q (w 0xa7442c82f305fa 0x22bc3e784bf0166 0xb146598001005a 0x169c0a3402d91be) (w 0x23f2044c1910afe 0x241a074c089051a 0x3a600080e9051a 0x1dbc016841511be)) (q (w 0x49614e8876805b 0x263c1f884470f3d 0xf9c4af8a4b1442 0x2d6409280e3187a) (w 0x2cc42788bd0ede 0xb44c0837b00be 0x11e2016c8df00be 0x1dbc2d982c11a02)))) (q (q (q (w 0x406080824704e2 0x43b7808914b9 0x28844584089906e 0x12fc0a382f300ca) (w 0x40808089115e 0x1dbc2d981950582 0x22407484148113 0xb446f805f0ede)) (q (w 0x359c2e4895e805b 0xb445e829d1512 0x251c14b8cb311be 0x1cc125402d8ba2) (w 0xb6016894680bf 0xea407e81b902b9 0x722039c04f1a0a 0x13c52e81ef0676))) (q (q (w 0x7ac138830f07be 0x294452e40898466 0x1b3c044832701d3 0x1ca044c1eb027e) (w 0x4fc56583df061a 0x2944552407383d6 0x216403c8073064e 0x224080c8af1142)) (q (w 0x2972044c1eb027e 0x9dc14f80730282 0x1ce0168667061e 0x1cc19383ed06c9) (w 0xb4367807d0bc2 0x4040f58271027e 0x39409f802d0112 0x1ce01881eb04e2))))) (q (q (q (q (w 0x27a4044c3e50c49 0x2cc1628079081a 0xb4c43940e5897e 0x1034072886b10ca) (w 0x160c25f80b3074a 0x5da072c2c50ede 0x4061f4816f011e 0x2bd4434897d087e)) (q (w 0xb141238d6501ca 0x5cc36788df0322 0xbc418783df04ee 0xaba072c76f0b06) (w 0x27a4291840b011e 0x1e40c483c1087e 0x4961598583074a 0xc945ea852b0bfd))) (q (q (w 0x1fac3f6833d15e2 0x221c33581450162 0x23c47283f1088a 0x19dc19d836509d2) (w 0x207446d88eb049e 0x191425f812511ba 0x24dc14f88370b06 0x1b3c1388667064e)) (q (w 0xd94047886a8163 0x216c4398353074a 0x4960b8887110d2 0x1b3c09280e90161) (w 0x1cc3b7858301ca 0xfdc45540b1805a 0x1e4367840d14ba 0x216425f80b3058a)))) (q (q (q (w 0x1dbc05888af1142 0x1062058c02d00e6 0x1d240e381d30016 0x5ec02d87e70496) (w 0x1eac58481070262 0xa941518a090f4e 0x27ac27186ed13c2 0x1d5c3ae867703ae)) (q (w 0xb14123813d1496 0x2b2c1ef806b11be 0x2e2c1864505e2 0x7040e182f500bd) (w 0x17e13880190f4e 0x69c119801f0f25 0xcec189805f0336 0x27b43768b0914ba))) (q (q (w 0x292c3ab875d13d6 0x19140c88247027a 0x11ec19389370b06 0x2c46f8667053e) (w 0xa7a005c6cf04e2 0x9c4333800b02e2 0x1dbc039802d0162 0x2e01686cf01d2)) (q (w 0x5c4187810107bd 0xc40058a4e80bf 0xd141ad836c8017 0x2c00140318466) (w 0x4c424a87ca8017 0x6458487ab17ae 0x278456a82a5074e 0x292c1d189eb09c6)))))) (q (q (q (q (q (w 0xb0c3ab875d0d2a 0x9c41238b5d05d6 0x2382039c18d0b66 0x11ec242883705ca) (w 0x1b3c475847700be 0x1cc18785b3052a 0xbc456583df00d6 0x2c63b786450b06)) (q (w 0xeb406c84950e49 0x2c2413d82a501ae 0x138c5788a5f1606 0x19ac3f587ed13d6) (w 0x23c4358177087e 0xfa423b838709d2 0xaf433b88730676 0x203c42f86cf049e))) (q (q (w 0xf7c03580b110c2 0x19141788acb061e 0x1dbc0c685830b66 0x102441b40b1827e) (w 0xbac16187e30746 0x3662c185b3048e 0x11dc20582e70c25 0x23ac19d806707c6)) (q (w 0x20dc17288e10d9e 0x19e3b785b301b2 0x1f2450f80f111bd 0x11ec1cd83390a86) (w 0x160c2d9829500ce 0x4fc3b7818d005a 0x21cc19d80aa81cb 0x216c16e83270d9e)))) (q (q (q (w 0x21ca055c13f01b2 0xb0c36787e30e1a 0x20c42d40d98ede 0x394055815501b2) (w 0x2c016813f0162 0x7c52e40838ede 0x121431c8afd06a2 0x1b3c5b289e90eca)) (q (w 0x20dc25f82e5002a 0xf7c163818d0b66 0x17a00ac58305e2 0x1b3c0e2830f08ee) (w 0x1ac039801508f6 0x160c1788acb07be 0x563b7802d0c8a 0x10fc02fc78f079d))) (q (q (w 0xfa430982e70a36 0x1b3c439833b08ee 0xc3c1ef8173002a 0x1dbc005802d0b66) (w 0xa5403340158106 0x2d1c12d406782e2 0xe8c253833914ba 0x8d412382eb0466)) (q (w 0x1b3c16385830b66 0xb43b7806703e6 0x2c04180151512 0x744166400b949e) (w 0x1dcc3a582a30092 0x16ac0c6803f133a 0x2e0058002802b 0x19e09f81eb064d))))) (q (q (q (q (w 0x2e005891f1511 0x2002039c6cf0059 0x146c29183e3011e 0x34c4dc4083887e) (w 0x13a4047891908a6 0x10fc34b80dc8157 0x262c1f181768163 0x36621f845301ba)) (q (w 0x92c5d68ae90fb1 0x93c33b8ba11612 0x2bc43998a090156 0x19ac3f587f713d6) (w 0xbc42c1808f01b2 0xfa41c340ab8c8a 0x25043ec40e58676 0x2e84584824b175a))) (q (q (w 0x28240728921049e 0x1fac3fb89eb0e66 0x191405580b10cd6 0x9dc56582f10b06) (w 0xf7c0b9806b061e 0x3960be892c8157 0x2ae3b780ab127d 0x199c078c261053d)) (q (w 0xa7a083c0e70203 0x15a092c3270316 0x1e52098c08f0b6e 0xcec1c18bc106ee) (w 0x20dc52e84bf014e 0x275c52f85b70b06 0x19ac3fb87ed0de2 0x41c46f818b0262)))) (q (q (q (w 0x19c04787c10b06 0x7dc28c85150292 0xd8c13b812510e2 0x41e49f866701ce) (w 0xd4c147807d120d 0x3a409241318bc2 0x41c1b2813110e2 0x1dbc07386670156)) (q (w 0x41e04788c48157 0x1fdc50f813d11bd 0xc9c49b81070cd6 0xa140478dff0b06) (w 0xc2c1b1827700ce 0x209469a8310820f 0xfcc229898b06a6 0x27044f087ed0402))) (q (q (w 0xb14052826d0eba 0x37fc2c180e70322 0x9dc0338285011e 0x145c438830b06c6) (w 0x2c03980ab020e 0xa1446f876f005a 0xb400580730156 0x4961f18a5c820f)) (q (w 0x494293808514b9 0x2bd421f80dd0182 0xb142648a4b0492 0xd3c6af85830322) (w 0x1dbc03388df068a 0x2ac1ec830b050a 0xb4039810701d2 0xfa407240738016))))))) (q (q (q (q (q (q (w 0x1ce0398a4e810b 0x2ae4838b551315 0x31cc3f589eb079e 0x16cc06c878f0cd6) (w 0xbc4367818d0b06 0x1f041ef8173061e 0x262a060c30b011e 0x11dc490890703fa)) (q (w 0x1b3c2c1808f0182 0xc3c1858acb05e2 0x45423b83868183 0x2c43c78a5d07d2) (w 0xc3c1ef81730182 0x2fb2058c6cf0b66 0x2bc452f84270c4e 0x34c33587eb0fda))) (q (q (w 0x160c483898b08a6 0x23143c740c18f82 0x16cc19d836d0466 0x357c047876f0162) (w 0x1e3c119825a81b3 0x357c06c88ff08a6 0x23c06080b10b66 0x3663b786cf09d2)) (q (w 0x340c24983fb0fb5 0x8744f5836715fa 0x69c5b987c50f7e 0xaf433b852b12da) (w 0x246441c801f049e 0x10fc229845f01ba 0xcec02f818d0b66 0x114c02f401f8b66)))) (q (q (q (w 0x30406c801f11fe 0x16cc274808f0f82 0x37200fc76f0d9e 0x4543c7843f1456) (w 0xd940988871154a 0x2c436785b3003e 0xa14475401f8ede 0x19ac3fb8a1f15da)) (q (w 0x262c229864318e6 0x3060c685830b66 0x3660d584a70105 0x237c438878f0586) (w 0x357c142831504b6 0xd043b785830b66 0x2c0414288de81cb 0x2b44b687c9143e))) (q (q (w 0x10fc22980dd1232 0x1b3c04780c101ca 0x1cc3b780b1003e 0x17c016800b01ce) (w 0x1b3c2d9808f0182 0x2c039801f0ede 0x494293401f805a 0x21c43c7843f01ba)) (q (w 0xd945528353022a 0xb436780b1003e 0x1dbc03985b30016 0x7e2b583ce8017) (w 0x2e001800b149d 0x9f46a086270199 0x63410f85ab161a 0x1fdc39987eb15e2))))) (q (q (q (q (w 0x114c33587ed14be 0x251a016c6430b06 0x1ce005805f8536 0x24dc05f8d1d0551) (w 0x1f6c254853e815b 0xbc1ba83710c4e 0xe5c06b84270856 0x2c632880d308a2)) (q (w 0xc9a060c3530459 0x2842066c13f059e 0xa940e681ad020a 0x18cc0da40d78546) (w 0x357c16783ff06fa 0x1b3c51a8a5c81cb 0xd441ef830f0456 0x4160dc83a881d3))) (q (q (w 0x3a600580e900e5 0x41e46f8195062d 0x8ac0428aa500e5 0xf7c0b9800b061e) (w 0x1b3c039408581d2 0x18cc20d80ac81d3 0x2fc11882ab02c6 0x237a056cd5f126e)) (q (w 0x41a05fc5b301b2 0x2b41e780d98b66 0x8f406682930532 0x30440541158cce) (w 0x237c05f823510e2 0xa6405682c7022a 0xa4c00f83cf0cce 0x362056c23d019a)))) (q (q (q (w 0xf7443440bf9002 0x18c02a880101ba 0x237c041810900f2 0x15614c8293079e) (w 0xfa411e817d0a35 0x21ac1c6886480c7 0x23841c688e480f3 0x1e63b7807904c6)) (q (w 0x185403c83790075 0x8f420083e900c6 0xf3c06282990526 0x9d4215403b86c6) (w 0x21940e5835f16a6 0x27b4578886b10ba 0x18c13188de80c7 0x13a401d83530182))) (q (q (w 0xa4c14c80671496 0x19ac3fb8a1f0fd6 0x19043b7823d003e 0x44496403b879e) (w 0xd9403c865b07c6 0x19c14c82930076 0x7c33587f7143e 0xf3c320876f047a)) (q (w 0x216c09488648023 0x12fc593403b8d0e 0x98c01e88e1106e 0x10cc23883b90076) (w 0x18d42f0858b06ba 0x23c177837d06ca 0x275c0088421095e 0x1fdc3f689ed143e)))))) (q (q (q (q (q (w 0x7c02a866b0fd6 0xa6414983cf0c82 0x2b452582bf0cee 0x4611e80670ede) (w 0x237c54483cb127d 0xd9404788010f1a 0x52443883530182 0xa4c11e80670022)) (q (w 0x15408340118532 0xee2d98293079e 0x3041b2808f017d 0x4401d887106a6) (w 0xf3c04282930532 0x1cc00580e914ba 0xc00582890ede 0x4600f8a5c8017))) (q (q (w 0x4201dc4af05c5 0xc6c06740118af6 0x337c12f40559626 0xa7c659888b05f2) (w 0x95c18d8acb1626 0x11fc67f82d880c7 0x164c08e837f0156 0x1a9466f89eb0446)) (q (w 0x16fc65986a30eae 0x4c46f829f1b86 0x2a24589831b05e2 0x292c21680630576) (w 0x1dbc00580551596 0x4ac0ac405584ae 0x146c02084a7023e 0x2c244aa83e5011a)))) (q (q (q (w 0x27ac377843f12a6 0x1d7c57a86d71056 0x64415b80b30eae 0x22c441c88e5027a) (w 0x93c15880e700d6 0x2bf42b340419496 0x2e7c0cd835d1142 0x2bc450f82791866)) (q (w 0x19ac3f587f713d6 0x93c1588041088a 0x199c10940419496 0x1ce102876e80c7) (w 0x18e589808f00c5 0x66c450807d0365 0x27ac50f8279173e 0x1e612787eb0fee))) (q (q (w 0x1e433585871425 0x3514335408386d2 0xac441b80790106 0x199c211407986d2) (w 0x21617c825e8107 0x21c2578475116e 0xc7c56580630106 0x1540398b130636)) (q (w 0x18e14a800b0026 0x20e4908bf51149 0x8545fa82d50269 0x20da041c0130106) (w 0x292c15d80f70082 0xd5c1a886a514ca 0xbc43b784e9011e 0xc341ef830f1596))))) (q (q (q (q (w 0xc6c562831d063e 0x2c00980731626 0x1060318055052a 0x24b4043cb410445) (w 0x2ae0098a65067e 0xd6c05580791495 0x20c11981670bc2 0xc7c56582f10ede)) (q (w 0x1cc589831b158a 0x4c02a8063052a 0x10431c83690016 0xad446c407987be) (w 0x1e4055c0f711e6 0x2c4c18d8ac51596 0x2c009805500e6 0x25aa03cc063052a))) (q (q (w 0x27a452788df065e 0x292c15d8113049e 0x12bc23a80a114ca 0x18c020863900f2) (w 0x2b141ef8acb052a 0x1540058b130636 0x23c19b8d228083 0x221c19a878d095e)) (q (w 0x20dc2538a65014e 0x104544829f15ca 0x2b1402a866700e6 0x4c589830f0636) (w 0xdac10940418016 0xd8c1be84af0466 0x2c4c4de832704ee 0x146a02ac00b0026)))) (q (q (q (w 0x18e5328d0501fa 0x1e66948cdf0445 0xb9445040a18a1e 0x167421f89e918ce) (w 0x224354851b106e 0x22c03f8063045e 0x2b1419382090432 0xa7402a8b130ede)) (q (w 0x2c009807302e2 0x18e14a8041085a 0xf8404680ff0a35 0x1004350825f0786) (w 0x20c018828f045e 0x1cc0b8829d00aa 0x7ec1b1842d0026 0x18c16882950642))) (q (q (w 0x2c0208b1306da 0x164c11140638ede 0x26646a6802500ff 0x282012c01308f6) (w 0x9403180ab05a2 0xa7402a8b1306da 0x2c009807302e2 0x9614a8041085a)) (q (w 0x2362031c2950425 0x292c041890705aa 0x2c4c119806305a2 0x18e14a829d0026) (w 0x1dbc031802506f9 0x5c414e80551626 0x10414a842d00e6 0x48a012c00b0026)))))))) (q (q (q (q (q (q (q (w 0x1e32031c3630a2a 0xdac4a3883702c2 0x18c1be8cb30466 0x2b1435284a714ca) (w 0x945448013137a 0x2c58980410076 0x1a8c2c9825e80c7 0x20c03f89cc8107)) (q (w 0x4c35284d30142 0x2944d38a5c8107 0x1c05889508113 0x16746a18bdf16aa) (w 0x134c1f086a104a2 0xc4147825f0802 0xec009808913be 0xdb40fd836309d2))) (q (q (w 0x65405282b31626 0x27843af871d15e2 0x1d5c4f58afb0eba 0x1dbc1418a4b1bee) (w 0x237c07982d11b86 0x23e2003c00b05be 0x228c48385c90e02 0xa0c14f88df000e)) (q (w 0x4c1b6808305be 0x10401d80251512 0x7ec031800b1626 0x22ec01c88aa800f) (w 0x23e201cc8a7102e 0xe40c68bf50b22 0x8a41938a5d042e 0x145423f8513106e)))) (q (q (q (w 0x2b142ce84a714ca 0x31416f89cd15ca 0x18f46598233053e 0x2a24009876f000e) (w 0x2c4c020803b004a 0x1fa003c0630016 0xb7c4e6803999be 0xd941be8cb3053e)) (q (w 0xec0128063000e 0x2c0098b130082 0x237c090878c800f 0x21c4121828f128e) (w 0x4c4de8055027e 0x2c4c185803b060a 0xe435140258016 0x251c039822e8073))) (q (q (w 0x2c4c185803b0026 0x4c01c40418016 0x2a245898305004a 0x27dc03040558016) (w 0x111c3ab875f0192 0x25fc0a7821f0b56 0x212c4d6898d11be 0x2392030c8bb128a)) (q (w 0x2374016c8eb005a 0x1fdc50f8df71142 0x1cc6ff80570cd6 0x2572030c76f00c2) (w 0x22ec4d688df0e02 0x32bc01688a080c7 0x1fb450f8a5f1bee 0x18c6ff866b0fee))))) (q (q (q (q (w 0x146c21f837900ca 0x16742c98223076a 0x292c02080611332 0x15414182d10646) (w 0xec54484e9004a 0xa2c1ec8305050a 0x1dbc003830b051a 0x1e00580131626)) (q (w 0x25fa012c4d30109 0x263446f89090012 0x44117402d9096 0x26f456284a7005a) (w 0xa6c14986a51626 0x26f414c8a890512 0x131401240419626 0x2b2c25782890526))) (q (q (w 0x9658980410076 0x2e7a02ac0c31a09 0x24244bf895d03ba 0x2fdc46f406191be) (w 0xac433587f7143e 0x154525803d00c2 0x10fc23880810362 0x1aa4330892d0b3a)) (q (w 0x2b2c1ef831f004a 0x2b14020808f0076 0x4c589876f137a 0x2a24144829b0526) (w 0x9600580070532 0x10646c81fd11c9 0xb400880570be6 0xb401c811c805b)))) (q (q (q (w 0x129c5328a4b0576 0xa6c0098a5d0ede 0x9414c8a890512 0xa4c0058b13158a) (w 0xb656582f1000e 0x1566fb82e11231 0x287c02a804111b5 0xac402b866b0fee)) (q (w 0x4c52e85ab0022 0x25fc1de8c108023 0x444c688df1212 0x24b42c980868023) (w 0x1aa4008808f023a 0xbc4565831f005a 0xa2414d80130ede 0x2b1401282991512))) (q (q (w 0x1c149800b1626 0x39417480cc805b 0x20ac038899a8083 0x34c22381950582) (w 0x263446f890912fe 0x58202ac03d1096 0x151402988e5193a 0x15c33587f7143e)) (q (w 0xf402a80730562 0x4c3b782a10082 0xa6454482890536 0x1c1498ac5004a) (w 0x2c589802d0076 0x14e58980ce8083 0x24244bf818102d9 0x156425898d11be)))))) (q (q (q (q (q (w 0x4bc030c0d1047d 0x93c06983f115a6 0x239441b8af113ae 0x17cc3f587ed11b2) (w 0x1cc15880570cd6 0x292c01e82bb00aa 0xb401d804100a6 0x6dc589876f158a)) (q (w 0xa6c149801314ba 0x1c14c8a890512 0x2b4a016c0250016 0xbd406983f100c2) (w 0x20dc57889d7049e 0x1fac3f688d911ca 0xac402b866b0be6 0xf4008805500e6))) (q (q (w 0xa6c149801314ba 0x9414c8a890512 0x6dc1418a4b0566 0xec168876f000e) (w 0x2c589802d0636 0x97c1da851a8023 0x17cc1198031087e 0xc644a388df05aa)) (q (w 0x292c00889991a9a 0xacc168831b0646 0xa6c1448025005a 0x1dbc0038a5d0526) (w 0x1e00580131626 0x88a005ca65024d 0xa3c1c54011873a 0x242400089068027)))) (q (q (q (w 0x12dc5c68226804b 0x2af2016c4570166 0x1a01dcb130436 0x2c4c351403d8da6) (w 0xc5c2ce816a8083 0x1b5400340538ad6 0xf2403a851080ab 0xde37a87b3006e)) (q (w 0x4202bc6d31365 0x287c0ed4061877e 0x28a418b40638f92 0x1c60ca82831626) (w 0x63c2478a291a01 0x36d403884570896 0x2c4c34980070ede 0x1ce46f80718506))) (q (q (w 0x78c45e8deb1215 0x19ac57a85b30fee 0x654320856b062e 0x27f40f18a6c80eb) (w 0x1cf43ab87bf15f2 0x69c25783fd0726 0x8d445e8981131e 0x10fc22b844b127e)) (q (w 0x14ac0ca8db500ea 0x1b4447740758ad6 0x1dbc039807500ff 0x1074073828b000e) (w 0xa7448440738532 0x20e36a842c8103 0x28a039c00700e6 0x168c4f78af90266))))) (q (q (q (q (w 0x1d7468089eb0dda 0x27f40068d650eae 0x22ea006c195048e 0xa645274085853a) (w 0x1d5c4f68020810f 0x24fc3b789fd001a 0xdbc46f800d8582 0x1cc07380870516)) (q (w 0xa640424021852a 0x15e14e805680e7 0xf32042c29d1365 0xf5c3e189090fba) (w 0x16ac648821f17ea 0x2c4c14e820312ba 0x15bc46f8021000e 0x364a043c76f00e6))) (q (q (w 0x26ba031c9b300c6 0x18c044c0010046 0x21c02b88df0422 0x15e01080070ede) (w 0x65422a818f15e9 0x205c4508db508c2 0x15ac14c828b1156 0x1dbc003802100ae)) (q (w 0x39c145807080c7 0x142405d4071836e 0xb0400684610f1e 0xa2c003876f0ad6) (w 0x612006c0e700e2 0xcec471859d149a 0xa2c46c815b0f1e 0x3447088eb08c2)))) (q (q (q (w 0x84003876f00c6 0x1c36a8b1300ae 0x1b4445e400d80ae 0xa2c48540638532) (w 0x1fdc4f687330b5e 0x11841008a230fd6 0x63432086d112be 0x15c006807f00c6)) (q (w 0xa5401080070ede 0x861cf8006801b 0x15e05289a71495 0xc9c1be813b02d1) (w 0x357c56582cf062a 0xf441de8be480c7 0x15a038c8df060a 0x1c401c828305a2))) (q (q (w 0x3442c81951626 0x287c45d8cb30002 0x17c11d8c910f92 0x22f202bc8df0ede) (w 0x22ec02b80718046 0xfe202bc00700be 0x292c182825d041e 0x18045fa82d51212)) (q (w 0x340203fcb130406 0xc141e88dc3077a 0x32cc02080390b3a 0x1dbc141807f0002) (w 0x1fe589805711be 0x1d744f08c910405 0x46a043c8750332 0x1a8452584a712d2))))))) (q (q (q (q (q (q (w 0x29b42ce85b51a52 0x1d7437789e117ae 0x54c05287570ebe 0x21cc0f6820b0332) (w 0x237c160856f0a56 0x664544408b8002 0x22c64887c9143e 0x1dbc589807f010e)) (q (w 0x15c46f800d000e 0xc5412082ac80ff 0xd046af82cf00c6 0x9246da89ad1496) (w 0xb0c68086d3048a 0x242a043c9b30b66 0x2245fa828d0046 0x12e41754087810e))) (q (q (w 0x1b4c43b408b9366 0x32443e48a1f0332 0x1fc043808b0112 0x1dbc46f80570ade) (w 0x3a02bc00d000e 0x297c1368d590172 0x1fb40c789ed143e 0x37c402987eb0fee)) (q (w 0x14ac0ca8a8908ca 0x15c46f86410ad6 0x3e3b78007001a 0x12dc053809f1481) (w 0xaac6d7832c80a7 0xb3c03186330fbe 0x2bba031cacb1abe 0x8f423b80750222)))) (q (q (q (w 0x24c44d782cf00c6 0x287c6fb89231abe 0x1b4443b8df10fee 0x237c320856b0daa) (w 0x1c3b78057001e 0x24c008400f801a 0x2c4c16f8cdf139a 0x2fd449f4011801e)) (q (w 0x1fb47048a8880af 0x16740158c6d14be 0x443208b13139a 0x3c3b78007001a) (w 0x4614b89b2801b 0x340498a5d0da6 0x82007c007001e 0x1e9a006c00f001a))) (q (q (w 0x1d5c3b989eb01ae 0x654132899d007e 0x1a92007c2490582 0x59428340219132) (w 0x22bc1878a4b0f16 0x34b41bf836d07a2 0x10435280390632 0x1dbc141805f1176)) (q (w 0x2c4c46f8233000e 0xae00683b314ba 0x1c8436d81a9021d 0x2acc02180370de6) (w 0x2de455d8a151c06 0x11641db81df1b4a 0x91c0528153096e 0x27ac160819504e6))))) (q (q (q (q (w 0x27dc377871d0eae 0x10e498875f0f76 0x2b2c168803100f1 0x22c43c488ae8063) (w 0xa3445182730086 0x229c160876f032a 0xa6c42c8007102e 0x237c039802b128e)) (q (w 0x10e00683ce8057 0x1c02f80711175 0x67402c402b8056 0x7a40e38bd700da) (w 0xd0c1a486ed13c2 0xe8c3ae87dd0e96 0xad46fb878b007e 0x15fc10f85ab032a))) (q (q (w 0x292c01c83d080b3 0xac3b7823300b2 0xecc4d682831626 0x242412380e7001a) (w 0x8202cc8df0516 0xe418240218d26 0xecc0db8059053e 0xa0c010802b001a)) (q (w 0xca447c40219626 0x16619e834910ca 0x25f447e8b0d0fb1 0x27ac376805910d2) (w 0xe8c3ab875d15d2 0x6540798be5133a 0x28840328dc30766 0xf7c4db806b053a)))) (q (q (q (w 0x292c1de82f1061e 0xf441bf836d0446 0x337c2ce8d2d060a 0x8402086a50072) (w 0x1dbc58983b30506 0x237c0068233000e 0xa010c02b036e 0x8400389470046)) (q (w 0x12c5d086fc8043 0x2c3409b81cd000a 0x79c1d582db1b4e 0x1bb44f081bb03d2) (w 0x1d5c3ae874b13d6 0x3cc43b8df7007e 0x16ac15a81b7032a 0x125a002c57f043e))) (q (q (w 0xdf40de84e90956 0x5427282f105ea 0x1244a68773133a 0xfc3a581e9008a) (w 0x87c5dc8757048e 0x369c0d1857f17ae 0x27846a086270dda 0x6541608ac70eba)) (q (w 0x2c4c01840238b56 0x262a018c00d0766 0x28844fb88370882 0x24c4108875f06aa) (w 0xe600081f501f6 0x4cc39a80950db5 0x542728811035e 0x350400d86270046)))))) (q (q (q (q (q (w 0x2b5437689e11b4e 0x7440e687570eba 0x292c09e8249039e 0x7a40f380450062) (w 0x26743a58049129a 0x16ac10f857f007e 0x3411980070072 0xac3b7819501e6)) (q (w 0x2c4c46f80210582 0x14a00ac42d128e 0x260459a8bd708b2 0x1d741aa89f713c2) (w 0x24c4022895f0ebe 0x21dc02481e901f6 0x1b4c3a5884f1292 0x16ac1608195007e))) (q (q (w 0xa74044857f043e 0xac0108947002a 0x34003876f11be 0x861d98398802b) (w 0x1b54011c04314b9 0x5600a802b800e 0x273457283b300c1 0x4400a800d1626)) (q (w 0x8c00386d3002a 0x17c527400d8056 0x2a2407188368023 0x10b44a3828d127e) (w 0x165c3c640158ede 0x20dc60b8c3d13d2 0x251c146893f1512 0x1c3b78015085a)))) (q (q (q (w 0x263a00ac1b711be 0x5400840239442 0x3436a803a802b 0x5600a8003000e) (w 0x1bb44f084130611 0x1d7400e89eb13ee 0x313466087570ebe 0x12dc059856f16b2)) (q (w 0x7414e897e803b 0x39c003876f01c2 0x5341dd401d80e6 0xadc370804d0136) (w 0x1ac0cd819f0346 0x2b2c1ef87a71496 0x91c25b80b305e2 0x9dc1ac898c8057))) (q (q (w 0xdf40af8327053a 0x31dc2cf802b0026 0x6459884410826 0x138c37789f713c2) (w 0x1d5c3af875d13d6 0xa2c4de8b1316b2 0x12dc05982330322 0x2041d980df0afe)) (q (w 0x1cc00e88370516 0x54003876f11be 0xbec52e4013801a 0x103c0c38a4b06e6) (w 0x275c5ab82b70032 0x1d8419589eb13da 0x19ac52c87eb0fda 0x115c059856b0562))))) (q (q (q (q (w 0x22844578021096e 0xa6414580070ede 0x6440168836803b 0x74003876f0b06) (w 0x29743b180168043 0x3403e80550bc2 0xecc36a88ea802f 0x7401088d9002e)) (q (w 0x54003828b0026 0x46424c81928027 0x761468946802f 0x8648480e310e9) (w 0x81c11b80170d49 0x2c4c0008cb30082 0x14441ae8ca0802f 0x1c643dc855501ea))) (q (q (w 0xce42f084e90f9a 0xc141ec8b5712ba 0x54c22c8c3d155a 0x15bc00b88750042) (w 0x344de8b130a56 0x1dbc0c88c8701e6 0x3ba00bc007096e 0x335c559859f1012)) (q (w 0x27dc4f08e03171e 0x1d7438c873f0686 0x2d5c5568a150ebe 0x11642bf824716b2) (w 0x212c43a89ad1212 0x8625b8191128a 0x26741a1852d0135 0x118c0cf83a30a7a)))) (q (q (q (w 0x64407987a71612 0x27e40bc402b856e 0x27845ef802b10ba 0x1d5c3ae89eb09c6) (w 0x370c15b80b51396 0xdf41788acb1496 0x81c35281190932 0x1c01080410b3a)) (q (w 0x321c00689bd1626 0x8cc3b78191036e 0x20dc00e80170766 0x4c00a88df0022) (w 0x26f458982ec8027 0x4e0098007001a 0xb200bc2991179 0x5c010c5830322))) (q (q (w 0x26ca00bc8ef010a 0x24011402b8536 0xa3443b884f1216 0xac45e8d6712be) (w 0x1c43b84b71366 0x50c01b40239302 0x1eec48080f51c06 0x61c50f86f113ae)) (q (w 0x1fdc3f687f5067a 0x3cc3358a590eb2 0x285400481530166 0x7c22c84b7048e) (w 0x252442786d514ba 0x24144890a8013 0x84003876f117a 0x260400b88770046))))))))) (q (q (q (q (q (q (q (w 0x1dbc00a801311de 0x1b544a34009800e 0x2a2c04180068027 0x344de8b130d46) (w 0x293c0c88d2e802b 0x35444f482450536 0xccc19b8cb3016e 0x30840f288df014a)) (q (w 0x2c4c14082f9137a 0x54544859b0026 0x26f414086a31516 0x34003876f1626) (w 0x1e8c3018d408027 0x1d5c3ae89ed13c2 0x15fc0c88b590d82 0x560d3852b048e))) (q (q (w 0x1bb43838def1a81 0x14ac3b2876914be 0xff423682d6802f 0x27bc07581831a16) (w 0x14ac0d38015002e 0x56123857f0322 0x2600480130005 0x1c12b80290731)) (q (w 0xe0048003001a 0xc368841d007a 0xa6c4514003800e 0xc034876e800f) (w 0x107436580028013 0x88a006ca5d07d6 0x32009c3db1472 0x36001841d0d86)))) (q (q (q (w 0x7e001812d0edd 0x8609f815512c9 0x8e00186cd0019 0x2a003c01d000d) (w 0x4c28d400b8786 0x18041418a65067e 0x4e241813f001a 0x87c2d5828d04b1)) (q (w 0x277c006876f117a 0x15c4ef401d8536 0x22f400e88df050e 0x1dbc4a3829b0026) (w 0xc3628023001a 0x27246f64013801a 0x52c06d8138803b 0x1f4c01a80d50216))) (q (q (w 0x1bdc36f805b071e 0x7543a387490e8a 0x27845bb8bd7003e 0x68c0cf89eb0dda) (w 0x26741d187570eba 0xc56382470d82 0x253402487730afe 0x1d2c0f4804503ce)) (q (w 0x634160821f003a 0x763b7800d0b56 0x1bb40248bb90695 0x1d74057809d0e96) (w 0x91c00e803f0746 0x87c0c685ab158e 0xb043b7800d0afe 0x1143f48796803f))))) (q (q (q (q (w 0x25340f4826b078a 0x87c16080b30092 0x2a2414888fc8053 0x181c05e81990052) (w 0x1cc43ee8d5918e2 0x1f243e189ed143e 0x191c63688630f7e 0xdbc2d585e50a56)) (q (w 0x15fc10f818d0026 0xc006876f0022 0x8c4ef89470046 0xd544a34011928e) (w 0x278c49840118022 0x2a2414b88df1922 0x4c006876f0022 0x2a008c947053a))) (q (q (w 0xa6c032400b9682 0x2c11140138c02 0xcfc70786a50d0a 0x180409f8a650506) (w 0x264457400b801a 0xb04132829b0eba 0x65405482470016 0x1dbc0068011128e)) (q (w 0xae14d88bc8053 0x237c4a380230052 0xa400389468053 0x884017807a800f) (w 0x3c18083d502a2 0xbdc12888ab102e 0xa6c3ab877315aa 0x93401f899d1496)))) (q (q (q (w 0x2c0c782d1140a 0x342d581e11a9a 0x1dbc0ca80f30022 0x91c00189470806) (w 0xa60158946801f 0xa414d800f1145 0xa740118a89051a 0x440068013000e)) (q (w 0x3436288df128e 0x72003c2570006 0x249c4a8800b0166 0x1c008895f105a) (w 0x1c0402e400f8046 0x1c4a3800d0016 0x359c02e40138046 0x251c003800f0026))) (q (q (w 0x249c00f800a801f 0x1c008895f105a 0x2e00784030046 0x95416783c716b1) (w 0x1cfc28d8a4b1382 0x25c409f8155000a 0x2a2400580130e02 0x2fd4007829d1bae)) (q (w 0x634008860111be 0x34003821f0ede 0x251c14b89470046 0x23e4009890a800b) (w 0x144a38011051a 0xc36289470862 0xc00686c9001a 0xc366841c800b)))))) (q (q (q (q (q (w 0xc36182ca800f 0xa005c1f1128e 0x1b24005400d8d8a 0x3e02f800b8006) (w 0x251a008c6c90005 0x3c52740138016 0x3c0db8100801f 0x7e43f48076803b)) (q (w 0x24f42c681ff196a 0x1fdc39986f1000a 0x644314853f0656 0x1dbc2c187ed14be) (w 0x8e081895a803f 0x6c50f801f04d1 0x6443fb87330b1a 0xc1c033401b8ede))) (q (q (w 0x7ac09f8d05009e 0x6c04b80a502aa 0x74011893d042e 0x37411387f70e66) (w 0x3c0c88583000a 0x6e0088a890ede 0x90a00fc9bd0c95 0x24dc17f810d1906)) (q (w 0x71c0a882248047 0x31c013875516f6 0xd8451983850f0a 0x155c2c581a506ba) (w 0x167419c86130bc2 0x19942f4852b1506 0x2bd4229898f05a6 0xadc4f686ed13c2)))) (q (q (q (w 0x292c3ab875d0492 0x29400e8023027a 0x6442c180030c7e 0xdbc544876f001e) (w 0x26bc1f18a5106f2 0x6c0088005003e 0x6c00f89af0042 0xc36180050022)) (q (w 0x62c09f81968037 0xf4c4d7401d800a 0x349200fc0110006 0x4400f80239a9a) (w 0x6c00288df0316 0x105c4f28bf88037 0xc361801a803f 0x27d41f184068037))) (q (q (w 0x11c1d7402794a2 0x16a41a383ad03b2 0x32c0cf892b0136 0x179c45987fb1612) (w 0x19f4079800505ee 0x6442cf82b70006 0x35d44c740298ede 0x15844d9895f00a2)) (q (w 0x1400d893f126e 0xae3b78a89001e 0xac525890f0051 0x27ac27189e10032) (w 0x91c3ab875d143e 0x3cc001893f16b2 0x29400781170ede 0x26f401140199512))))) (q (q (q (q (w 0xcdc00f4023935e 0x375c00c8155027e 0x251c0008023051a 0x60a00cc0050036) (w 0x5c4f780150cae 0x1dbc0c8801913be 0xa3449f8a89001e 0x6c4a380010046)) (q (w 0x6c4a38431000a 0xa7a006c00d0003 0x135400781b70cda 0x9462680510036) (w 0x7d410880a504c2 0x3c3b7801b001a 0x3b431786e6802b 0x94c08681490486))) (q (q (w 0xbfc12e828d135a 0x5440374017926e 0x6ba00ccbe10496 0x14f459a852d0e76) (w 0x13043b781910d36 0x24a4153401f8962 0x32d42d084e5071e 0x7c2958cb10342)) (q (w 0x292c00c84c10962 0x7e400a8271002e 0x27840e381c30336 0x138c38e86ef0dda) (w 0x9b43ab875f0eba 0x7d410880a50066 0xb1400681ed0416 0x4338801b000a)))) (q (q (q (w 0x3c0c881170006 0x7c414f40158ede 0x34130800f036e 0xfa4082892c802f) (w 0x294419382ff060e 0x3400b828d135a 0x540aa81eb027e 0x6c05e801b000a)) (q (w 0xa5c01389ac802b 0xde4002801711be 0x5e00d800d002a 0x178407c8d830aa9) (w 0x167419c8613083e 0x14ac2b78a750a7e 0xde40db8a2f12ca 0x101c1f1819101e6))) (q (q (w 0x27b41bc8a5107c6 0x9b43ae89e10eae 0x7d43b78191014a 0x3400082c5001e) (w 0x1400a825711be 0xa344d640198036 0x6c00b800d0032 0xc0c1338326802f)) (q (w 0x2200cc1eb0542 0x9400c8a4b0122 0x146c146835507ca 0x7446f800d135a) (w 0x5c0108155027e 0x6c000801506f2 0x8a000c00f000a 0x1b0c008800507d6))))))) (q (q (w 0x414e89470006 0x1607880bc8003 0x38c00289df13d1 0x3c61e81b704e2) (w 0x1dbc544800b017a 0x1454b8946800b 0xa7400940058016 0x60008837000a)) (w 0x1b2c0004005800e 0xccc2a58003000a 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h64 h66 h73 h81 h82 h92 h96 h113 h116 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1145 7),(R u121 Z2102 121),Z2859⟩,⟨⟨(R u71 Z364 71),Z3963,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u92 Z1368 92),Z2263,(R u57 Z3124 57)⟩,⟨⟨Z594,Z4043,Z594,Z594⟩,(R u96 Z1581 96),Z2420,Z3384⟩,⟨⟨Z866,Z4138,Z866,Z866⟩,Z1857,Z2661,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3905,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1198,Z2170,(R u57 Z2923 57)⟩,⟨⟨Z450,Z3981,Z450,Z450⟩,Z1447,(R u101 Z2313 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z699,Z4061,Z699,Z699⟩,(R u96 (R u92 Z1643 92) 96),(R Z2482 u128 128),Z3443⟩,⟨⟨Z921,Z4155,Z921,Z921⟩,(R u101 (R Z1904 u69 69) 101),Z2758,Z3712⟩⟩,⟨⟨⟨Z247,Z3927,Z247,Z247⟩,(R u96 Z1228 96),Z2224,(R u57 Z3001 57)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4000,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1517,Z2349,(R Z3262 u128 128)⟩,⟨⟨(R u71 Z748 71),Z4095,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1728,(R Z2566 u58 58),Z3512⟩,⟨(R Z992 u28 28),(R u101 Z1940 101),Z2784,Z3776⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3946,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1288,Z2240,(R u121 Z3039 121)⟩,⟨⟨(R Z540 u73 73),Z4022,(R Z540 u73 73),(R Z540 u73 73)⟩,(R u96 Z1540 96),Z2377,Z3325⟩,⟨⟨Z791,Z4113,Z791,Z791⟩,Z1787,(R (R Z2643 u113 113) u116 116),Z3570⟩,⟨Z1076,Z2052,Z2806,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1165 71),Z2128,Z2888⟩,⟨⟨(R u71 Z369 71),Z3968,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u96 (R u92 Z1425 92) 96),Z2269,(R u121 Z3138 121)⟩,⟨⟨Z609,Z4047,Z609,Z609⟩,(R u96 Z1585 96),Z2434,Z3390⟩,⟨⟨Z875,Z4142,Z875,Z875⟩,(R Z1868 u116 116),Z2665,Z3658⟩⟩,⟨⟨⟨Z155,Z3913,Z155,Z155⟩,Z1212,Z2194,(R u57 Z2927 57)⟩,⟨⟨Z454,Z3986,Z454,Z454⟩,Z1494,Z2330,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z704,Z4080,Z704,Z704⟩,Z1659,(R Z2487 u128 128),Z3458⟩,⟨⟨Z928,Z4160,Z928,Z928⟩,(R u37 Z1911 37),Z2765,Z3721⟩⟩,⟨⟨⟨Z267,Z3932,Z267,Z267⟩,(R u57 Z1242 57),Z2228,(R u57 Z3011 57)⟩,⟨⟨Z494,Z4007,Z494,Z494⟩,(R Z1524 u32 32),Z2361,(R u64 Z3269 64)⟩,⟨⟨Z758,Z4099,Z758,Z758⟩,Z1732,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3524⟩,⟨(R (R Z1019 u82 82) u116 116),(R u37 (R u7 Z1973 7) 37),Z2791,Z3783⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3951,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1312 u28 28) u58 58),Z2250,(R u64 Z3057 64)⟩,⟨⟨Z547,Z4029,Z547,Z547⟩,Z1544,Z2382,Z3331⟩,⟨⟨(R u96 Z798 96),Z4119,(R u96 Z798 96),(R u96 Z798 96)⟩,Z1813,Z2648,Z3577⟩,⟨Z1102,Z2057,Z2832,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3896,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1174 71),(R Z2141 u58 58),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨(R u1 Z392 1),Z3973,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u92 Z1430 92),(R u37 Z2278 37),(R u121 Z3149 121)⟩,⟨⟨Z628,Z4052,Z628,Z628⟩,Z1590,Z2457,Z3424⟩,⟨⟨Z879,Z4146,Z879,Z879⟩,(R u101 Z1889 101),(R u37 Z2703 37),Z3668⟩⟩,⟨⟨⟨Z160,Z3919,Z160,Z160⟩,(R u96 Z1219 96),Z2214,(R u121 Z2937 121)⟩,⟨⟨Z458,Z3991,Z458,Z458⟩,Z1499,Z2339,Z3231⟩,⟨⟨(R u7 Z716 7),Z4086,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2499 57),Z3477⟩,⟨⟨Z952,Z4164,Z952,Z952⟩,(R u101 Z1932 101),Z2770,Z3750⟩⟩,⟨⟨⟨Z293,Z3936,Z293,Z293⟩,(R u57 Z1250 57),Z2232,(R u57 Z3015 57)⟩,⟨⟨Z500,Z4012,Z500,Z500⟩,(R u96 Z1530 96),Z2368,(R u64 Z3276 64)⟩,⟨⟨Z769,Z4105,Z769,Z769⟩,Z1750,Z2594,Z3547⟩,⟨Z1032,(R u101 (R u71 Z1999 71) 101),Z2795,Z3792⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3955,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1341,Z2254,(R u57 Z3106 57)⟩,⟨⟨(R Z570 u28 28),Z4033,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1553,Z2404,Z3339⟩,⟨⟨(R u96 Z803 96),Z4125,(R u96 Z803 96),(R u96 Z803 96)⟩,Z1822,Z2652,Z3591⟩,⟨(R Z1124 u82 82),(R u57 Z2067 57),Z2837,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3900,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1183,(R Z2166 u122 122),(R u57 Z2919 57)⟩,⟨⟨Z443,Z3977,Z443,Z443⟩,(R u96 (R u92 Z1437 92) 96),(R u101 Z2304 101),Z3167⟩,⟨⟨Z652,Z4057,Z652,Z652⟩,Z1605,Z2468,Z3433⟩,⟨⟨Z884,Z4151,Z884,Z884⟩,(R u101 Z1895 101),(R u101 Z2742 101),Z3701⟩⟩,⟨⟨⟨Z185,Z3923,Z185,Z185⟩,Z1224,Z2220,(R u121 Z2944 121)⟩,⟨⟨Z479,Z3995,Z479,Z479⟩,Z1507,Z2345,(R Z3258 u128 128)⟩,⟨⟨Z728,Z4091,Z728,Z728⟩,Z1712,Z2553,Z3505⟩,⟨Z973,(R u101 Z1936 101),Z2777,Z3759⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3940,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u121 Z1265 121),Z2236,(R u121 Z3029 121)⟩,⟨⟨Z512,Z4017,Z512,Z512⟩,Z1536,Z2372,Z3318⟩,⟨⟨(R Z783 u32 32),Z4109,(R Z783 u32 32),(R Z783 u32 32)⟩,(R Z1761 u66 66),Z2618,Z3564⟩,⟨Z1058,Z2033,Z2801,Z3823⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3959,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1363 u28 28),Z2259,(R u57 Z3116 57)⟩,⟨⟨Z583,Z4038,Z583,Z583⟩,Z1571,Z2411,Z3372⟩,⟨⟨(R u1 Z817 1),Z4134,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1834,Z2657,Z3610⟩,⟨(R u7 Z1135 7),(R u57 Z2080 57),Z2850,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3876,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,(R u7 Z1146 7),Z2117,Z2863⟩,⟨⟨(R u71 Z365 71),Z3964,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1393,Z2266,(R u121 Z3132 121)⟩,⟨⟨Z599,Z4044,Z599,Z599⟩,(R u96 Z1582 96),Z2424,Z3385⟩,⟨⟨Z868,Z4139,Z868,Z868⟩,(R Z1865 u116 116),Z2662,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3906,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1201,Z2179,(R u57 Z2924 57)⟩,⟨⟨Z451,Z3982,Z451,Z451⟩,Z1469,(R u101 Z2317 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z700,Z4063,Z700,Z700⟩,(R u96 (R u92 Z1644 92) 96),(R Z2484 u128 128),Z3445⟩,⟨⟨Z922,Z4156,Z922,Z922⟩,(R u37 Z1906 37),Z2760,Z3713⟩⟩,⟨⟨⟨Z261,Z3928,Z261,Z261⟩,Z1231,Z2225,(R u57 Z3002 57)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4001,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1518,Z2356,(R u64 Z3265 64)⟩,⟨⟨(R u71 Z749 71),Z4096,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1729,(R Z2567 u58 58),Z3515⟩,⟨(R Z994 u28 28),(R u101 Z1941 101),Z2786,Z3778⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3947,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1309 u28 28),Z2241,(R u121 Z3040 121)⟩,⟨⟨(R Z543 u73 73),Z4025,(R Z543 u73 73),(R Z543 u73 73)⟩,(R u96 Z1541 96),Z2378,Z3327⟩,⟨⟨(R u96 Z794 96),Z4115,(R u96 Z794 96),(R u96 Z794 96)⟩,Z1788,(R (R Z2644 u113 113) u116 116),Z3572⟩,⟨Z1091,Z2054,Z2807,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1167 71),Z2135,Z2889⟩,⟨⟨(R u71 Z370 71),Z3969,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u96 (R u92 Z1426 92) 96),Z2271,(R u121 Z3142 121)⟩,⟨⟨Z612,Z4048,Z612,Z612⟩,(R u96 Z1586 96),Z2435,Z3394⟩,⟨⟨Z876,Z4143,Z876,Z876⟩,(R Z1869 u116 116),Z2666,Z3661⟩⟩,⟨⟨⟨Z157,Z3914,Z157,Z157⟩,(R u96 Z1213 96),Z2195,(R u57 Z2928 57)⟩,⟨⟨Z455,Z3987,Z455,Z455⟩,Z1495,Z2333,Z3211⟩,⟨⟨(R u7 Z710 7),Z4083,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2490 57),Z3463⟩,⟨⟨Z938,Z4161,Z938,Z938⟩,(R u37 Z1912 37),Z2766,Z3722⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3933,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u57 Z1244 57),Z2229,(R u57 Z3012 57)⟩,⟨⟨Z496,Z4009,Z496,Z496⟩,(R u96 Z1527 96),Z2365,(R u64 Z3270 64)⟩,⟨⟨Z759,Z4100,Z759,Z759⟩,Z1734,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3530⟩,⟨Z1023,(R u37 (R u7 Z1974 7) 37),Z2792,Z3784⟩⟩,⟨⟨⟨Z334,Z3952,Z334,Z334⟩,(R Z1313 u58 58),Z2251,(R (R Z3076 u28 28) u58 58)⟩,⟨⟨Z548,Z4030,Z548,Z548⟩,Z1545,Z2383,Z3333⟩,⟨⟨(R u96 Z800 96),Z4121,(R u96 Z800 96),(R u96 Z800 96)⟩,Z1814,Z2649,Z3578⟩,⟨Z1105,Z2059,Z2833,Z3858⟩⟩⟩,⟨⟨⟨⟨Z61,Z3897,Z61,Z61⟩,(R u71 Z1175 71),(R Z2142 u58 58),(R Z2909 u128 128)⟩,⟨⟨(R u1 Z398 1),Z3974,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u96 (R u92 Z1431 92) 96),(R u37 Z2281 37),Z3158⟩,⟨⟨Z635,Z4053,Z635,Z635⟩,Z1592,Z2462,Z3427⟩,⟨⟨Z880,Z4147,Z880,Z880⟩,(R u101 Z1890 101),(R u101 Z2729 101),Z3670⟩⟩,⟨⟨⟨Z161,Z3920,Z161,Z161⟩,Z1221,Z2217,(R u121 Z2938 121)⟩,⟨⟨Z459,Z3992,Z459,Z459⟩,Z1500,Z2340,Z3237⟩,⟨⟨(R u7 Z722 7),Z4087,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2503 57),Z3486⟩,⟨⟨Z961,Z4165,Z961,Z961⟩,(R u101 Z1933 101),Z2771,Z3752⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3937,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u57 Z1251 57),Z2233,(R u121 Z3026 121)⟩,⟨⟨Z503,Z4013,Z503,Z503⟩,Z1533,Z2369,(R u64 Z3278 64)⟩,⟨⟨Z771,Z4106,Z771,Z771⟩,Z1752,Z2604,Z3550⟩,⟨(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),Z2796,Z3811⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3956,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1353,Z2255,(R u57 Z3110 57)⟩,⟨⟨(R Z571 u28 28),Z4034,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1564,Z2406,Z3351⟩,⟨⟨(R u96 Z804 96),Z4131,(R u96 Z804 96),(R u96 Z804 96)⟩,Z1827,Z2654,Z3593⟩,⟨Z1126,(R u57 Z2070 57),Z2839,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3902,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1189,(R Z2167 u122 122),(R u57 Z2920 57)⟩,⟨⟨Z444,Z3978,Z444,Z444⟩,(R u96 (R u92 Z1438 92) 96),(R u101 Z2307 101),(R u64 Z3172 64)⟩,⟨⟨Z675,Z4058,Z675,Z675⟩,(R u96 (R u92 Z1633 92) 96),Z2470,Z3436⟩,⟨⟨Z917,Z4152,Z917,Z917⟩,(R u101 Z1898 101),(R Z2748 u113 113),Z3707⟩⟩,⟨⟨⟨Z186,Z3924,Z186,Z186⟩,(R u96 Z1225 96),Z2221,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z482,Z3996,Z482,Z482⟩,Z1508,Z2346,(R Z3259 u128 128)⟩,⟨⟨(R u71 Z740 71),Z4092,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1724,(R Z2562 u58 58),Z3506⟩,⟨Z977,(R u101 Z1937 101),Z2780,Z3762⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3942,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1268 121),Z2237,(R u121 Z3036 121)⟩,⟨⟨Z515,Z4018,Z515,Z515⟩,(R u96 Z1537 96),Z2374,Z3319⟩,⟨⟨(R u96 Z787 96),Z4110,(R u96 Z787 96),(R u96 Z787 96)⟩,(R Z1763 u66 66),Z2619,Z3566⟩,⟨(R (R Z1070 u69 69) u81 81),Z2048,Z2802,Z3824⟩⟩,⟨⟨⟨Z360,Z3960,Z360,Z360⟩,(R Z1364 u28 28),Z2260,(R u57 Z3117 57)⟩,⟨⟨(R u92 Z584 92),Z4040,(R u92 Z584 92),(R u92 Z584 92)⟩,Z1572,Z2414,Z3373⟩,⟨⟨(R u1 Z823 1),Z4135,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1840,Z2658,Z3613⟩,⟨(R u7 Z1137 7),Z2086,Z2855,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1148 7),Z2122,(R u64 Z2874 64)⟩,⟨⟨(R u71 Z366 71),Z3966,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u96 (R u92 Z1421 92) 96),Z2267,(R u121 Z3136 121)⟩,⟨⟨Z602,Z4045,Z602,Z602⟩,(R u96 Z1583 96),Z2427,Z3386⟩,⟨⟨Z871,Z4140,Z871,Z871⟩,Z1866,Z2663,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3908,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1206 u32 32),Z2191,(R u57 Z2925 57)⟩,⟨⟨Z452,Z3983,Z452,Z452⟩,Z1470,(R u101 Z2322 101),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z701,Z4064,Z701,Z701⟩,(R u96 (R u92 Z1649 92) 96),(R Z2485 u128 128),Z3446⟩,⟨⟨Z924,Z4157,Z924,Z924⟩,(R u37 Z1908 37),Z2762,Z3715⟩⟩,⟨⟨⟨Z264,Z3930,Z264,Z264⟩,Z1235,Z2226,(R u57 Z3003 57)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4004,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1519,Z2358,(R u64 Z3266 64)⟩,⟨⟨(R u71 Z751 71),Z4097,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1730,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3519⟩,⟨(R Z995 u28 28),(R u37 (R u7 Z1962 7) 37),Z2788,Z3780⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3948,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1310 u28 28) u58 58),Z2242,(R u121 Z3041 121)⟩,⟨⟨(R Z545 u73 73),Z4026,(R Z545 u73 73),(R Z545 u73 73)⟩,(R u96 Z1542 96),Z2380,Z3328⟩,⟨⟨(R u96 Z796 96),Z4117,(R u96 Z796 96),(R u96 Z796 96)⟩,Z1791,(R Z2645 u116 116),Z3574⟩,⟨Z1095,Z2055,Z2811,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1169 71),(R Z2138 u58 58),Z2895⟩,⟨⟨Z386,Z3971,Z386,Z386⟩,(R u96 (R u92 Z1427 92) 96),Z2273,(R u121 Z3143 121)⟩,⟨⟨(R Z621 u5 5),Z4049,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u96 Z1588 96),Z2439,Z3401⟩,⟨⟨Z877,Z4144,Z877,Z877⟩,(R Z1870 u116 116),Z2667,Z3663⟩⟩,⟨⟨⟨Z158,Z3915,Z158,Z158⟩,Z1215,Z2201,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z456,Z3989,Z456,Z456⟩,Z1496,Z2335,(R u64 Z3220 64)⟩,⟨⟨(R u7 Z713 7),Z4084,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2493 57),Z3469⟩,⟨⟨Z940,Z4162,Z940,Z940⟩,(R u37 Z1913 37),Z2768,Z3724⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3934,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1245 57),Z2230,(R u57 Z3013 57)⟩,⟨⟨Z497,Z4010,Z497,Z497⟩,(R u96 Z1528 96),Z2366,(R u64 Z3272 64)⟩,⟨⟨Z762,Z4102,Z762,Z762⟩,Z1735,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3531⟩,⟨Z1025,(R u101 (R u71 Z1988 71) 101),Z2793,Z3786⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3953,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1314 u28 28) u58 58),Z2252,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨(R Z567 u28 28),Z4031,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1546,Z2388,Z3335⟩,⟨⟨(R u96 Z801 96),Z4123,(R u96 Z801 96),(R u96 Z801 96)⟩,Z1817,Z2650,Z3579⟩,⟨Z1118,Z2060,Z2834,Z3859⟩⟩⟩,⟨⟨⟨⟨Z88,Z3898,Z88,Z88⟩,Z1177,(R Z2143 u58 58),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z410,Z3975,Z410,Z410⟩,(R u96 (R u92 Z1432 92) 96),(R u37 Z2285 37),(R u64 Z3161 64)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4055,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1594,Z2463,Z3430⟩,⟨⟨Z882,Z4148,Z882,Z882⟩,(R u101 Z1891 101),(R u101 Z2734 101),Z3679⟩⟩,⟨⟨⟨Z163,Z3921,Z163,Z163⟩,(R u96 Z1222 96),Z2218,(R u121 Z2940 121)⟩,⟨⟨Z460,Z3993,Z460,Z460⟩,Z1505,Z2341,Z3256⟩,⟨⟨(R u7 Z723 7),Z4088,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u101 (R u65 Z1698 65) 101),Z2541,Z3500⟩,⟨⟨(R Z964 u81 81),Z4167,(R Z964 u81 81),(R Z964 u81 81)⟩,(R u101 Z1934 101),Z2772,Z3753⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3938,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u57 Z1253 57),Z2234,(R u121 Z3027 121)⟩,⟨⟨Z505,Z4015,Z505,Z505⟩,Z1534,Z2370,(R u64 Z3281 64)⟩,⟨⟨Z776,Z4107,Z776,Z776⟩,Z1755,Z2615,Z3551⟩,⟨(R Z1049 u5 5),Z2011,Z2797,Z3820⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3957,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1358,Z2256,(R u57 Z3111 57)⟩,⟨⟨(R Z572 u28 28),Z4036,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1565,Z2408,Z3352⟩,⟨⟨Z806,Z4132,Z806,Z806⟩,Z1828,Z2655,Z3603⟩,⟨(R Z1128 u82 82),(R u57 Z2074 57),Z2841,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3903,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1194,(R Z2168 u122 122),(R u57 Z2921 57)⟩,⟨⟨Z446,Z3979,Z446,Z446⟩,(R u96 (R u92 Z1439 92) 96),(R u101 Z2310 101),(R u64 Z3173 64)⟩,⟨⟨Z677,Z4059,Z677,Z677⟩,(R u96 (R u92 Z1637 92) 96),Z2472,Z3437⟩,⟨⟨Z918,Z4153,Z918,Z918⟩,(R u101 Z1899 101),Z2753,Z3708⟩⟩,⟨⟨⟨Z187,Z3925,Z187,Z187⟩,(R u96 Z1226 96),Z2222,Z2999⟩,⟨⟨Z485,Z3997,Z485,Z485⟩,Z1509,Z2347,(R Z3260 u128 128)⟩,⟨⟨(R u71 Z742 71),Z4093,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1726,(R Z2563 u58 58),Z3508⟩,⟨Z986,(R u101 Z1938 101),Z2781,Z3763⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3943,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1274 121),Z2238,(R u121 Z3037 121)⟩,⟨⟨Z519,Z4020,Z519,Z519⟩,(R u96 Z1538 96),Z2375,Z3321⟩,⟨⟨Z788,Z4111,Z788,Z788⟩,Z1765,(R (R Z2641 u113 113) u116 116),Z3568⟩,⟨(R (R Z1072 u69 69) u81 81),Z2049,Z2804,Z3828⟩⟩,⟨⟨⟨(R u71 Z361 71),Z3961,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1365 u28 28),Z2261,(R u57 Z3118 57)⟩,⟨⟨(R u92 Z588 92),Z4041,(R u92 Z588 92),(R u92 Z588 92)⟩,(R Z1577 u32 32),Z2415,Z3375⟩,⟨⟨Z833,Z4136,Z833,Z833⟩,Z1842,Z2659,Z3620⟩,⟨(R u7 Z1139 7),(R u121 Z2093 121),Z2856,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1149 7),Z2126,Z2882⟩,⟨⟨(R u71 Z367 71),Z3967,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u92 Z1424 92),Z2268,(R u121 Z3137 121)⟩,⟨⟨Z605,Z4046,Z605,Z605⟩,(R u96 Z1584 96),Z2430,Z3388⟩,⟨⟨Z873,Z4141,Z873,Z873⟩,(R Z1867 u116 116),Z2664,Z3653⟩⟩,⟨⟨⟨Z141,Z3912,Z141,Z141⟩,(R u96 Z1210 96),Z2193,(R u57 Z2926 57)⟩,⟨⟨Z453,Z3985,Z453,Z453⟩,Z1472,Z2329,(R Z3209 u122 122)⟩,⟨⟨Z702,Z4079,Z702,Z702⟩,(R (R u96 Z1656 96) u128 128),(R Z2486 u128 128),Z3456⟩,⟨⟨Z926,Z4158,Z926,Z926⟩,(R u37 Z1910 37),Z2764,Z3716⟩⟩,⟨⟨⟨Z265,Z3931,Z265,Z265⟩,(R u57 Z1239 57),Z2227,(R u57 Z3010 57)⟩,⟨⟨Z493,Z4005,Z493,Z493⟩,Z1520,Z2359,(R u64 Z3267 64)⟩,⟨⟨Z754,Z4098,Z754,Z754⟩,Z1731,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3521⟩,⟨(R Z996 u28 28),(R u37 (R u7 Z1971 7) 37),Z2790,Z3782⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3950,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1311 u28 28) u58 58),Z2243,Z3052⟩,⟨⟨Z546,Z4028,Z546,Z546⟩,Z1543,Z2381,Z3330⟩,⟨⟨Z797,Z4118,Z797,Z797⟩,Z1799,(R Z2646 u113 113),Z3575⟩,⟨Z1098,Z2056,Z2830,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3895,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1171 71),(R Z2140 u58 58),(R (R Z2906 u116 116) u128 128)⟩,⟨⟨(R u1 Z389 1),Z3972,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u92 Z1429 92),Z2276,(R u121 Z3144 121)⟩,⟨⟨(R Z625 u5 5),Z4051,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u96 Z1589 96),Z2450,Z3408⟩,⟨⟨Z878,Z4145,Z878,Z878⟩,(R u37 (R Z1888 u5 5) 37),Z2700,Z3665⟩⟩,⟨⟨⟨Z159,Z3916,Z159,Z159⟩,(R u96 Z1217 96),Z2203,(R u121 Z2935 121)⟩,⟨⟨Z457,Z3990,Z457,Z457⟩,Z1497,Z2336,(R u64 Z3221 64)⟩,⟨⟨(R u7 Z714 7),Z4085,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2497 57),Z3472⟩,⟨⟨Z943,Z4163,Z943,Z943⟩,Z1931,Z2769,Z3733⟩⟩,⟨⟨⟨Z287,Z3935,Z287,Z287⟩,(R u57 Z1248 57),Z2231,(R u57 Z3014 57)⟩,⟨⟨Z499,Z4011,Z499,Z499⟩,(R u96 Z1529 96),Z2367,(R u64 Z3275 64)⟩,⟨⟨Z765,Z4104,Z765,Z765⟩,Z1749,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3534⟩,⟨Z1028,(R u101 (R u71 Z1997 71) 101),Z2794,Z3789⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3954,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1339 u82 82) u122 122),Z2253,Z3105⟩,⟨⟨(R Z569 u28 28),Z4032,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1551,Z2389,Z3337⟩,⟨⟨Z802,Z4124,Z802,Z802⟩,Z1818,Z2651,Z3589⟩,⟨(R Z1123 u82 82),Z2064,Z2836,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3899,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1182,(R Z2164 u122 122),(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z440,Z3976,Z440,Z440⟩,(R u96 (R u92 Z1433 92) 96),Z2299,(R u64 Z3162 64)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4056,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1598,Z2465,Z3432⟩,⟨⟨Z883,Z4149,Z883,Z883⟩,(R u101 Z1892 101),(R u101 Z2736 101),Z3691⟩⟩,⟨⟨⟨Z164,Z3922,Z164,Z164⟩,(R u96 Z1223 96),Z2219,(R u121 Z2941 121)⟩,⟨⟨Z478,Z3994,Z478,Z478⟩,Z1506,Z2342,Z3257⟩,⟨⟨(R u7 Z725 7),Z4090,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u101 (R u65 Z1703 65) 101),Z2545,Z3501⟩,⟨Z970,(R u101 Z1935 101),Z2773,Z3756⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3939,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u57 Z1254 57),Z2235,(R u121 Z3028 121)⟩,⟨⟨Z509,Z4016,Z509,Z509⟩,Z1535,Z2371,Z3317⟩,⟨⟨(R Z782 u32 32),Z4108,(R Z782 u32 32),(R Z782 u32 32)⟩,(R Z1760 u66 66),Z2616,Z3563⟩,⟨Z1051,Z2028,Z2799,Z3821⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3958,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1362 u28 28),Z2257,(R u57 Z3112 57)⟩,⟨⟨(R u92 Z580 92),Z4037,(R u92 Z580 92),(R u92 Z580 92)⟩,Z1566,Z2409,Z3353⟩,⟨⟨(R u1 Z814 1),Z4133,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1833,Z2656,Z3608⟩,⟨Z1129,(R u57 Z2076 57),Z2843,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3904,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1195,(R Z2169 u122 122),(R u57 Z2922 57)⟩,⟨⟨Z447,Z3980,Z447,Z447⟩,(R u92 Z1444 92),(R u101 Z2311 101),(R Z3183 u58 58)⟩,⟨⟨Z678,Z4060,Z678,Z678⟩,(R u96 (R u92 Z1638 92) 96),Z2476,Z3439⟩,⟨⟨Z919,Z4154,Z919,Z919⟩,(R u101 Z1901 101),Z2754,Z3710⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3926,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1227,Z2223,(R u57 Z3000 57)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3998,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1510,Z2348,(R Z3261 u128 128)⟩,⟨⟨(R u71 Z746 71),Z4094,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1727,(R Z2565 u58 58),Z3509⟩,⟨(R Z991 u28 28),(R u101 Z1939 101),Z2783,Z3775⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3944,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1282 u73 73) u81 81),Z2239,(R u121 Z3038 121)⟩,⟨⟨Z526,Z4021,Z526,Z526⟩,(R u96 Z1539 96),Z2376,Z3322⟩,⟨⟨(R u96 Z790 96),Z4112,(R u96 Z790 96),(R u96 Z790 96)⟩,Z1773,(R (R Z2642 u113 113) u116 116),Z3569⟩,⟨(R (R Z1075 u69 69) u81 81),Z2051,Z2805,Z3829⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3962,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1366 u28 28),Z2262,(R u57 Z3123 57)⟩,⟨⟨(R u92 Z592 92),Z4042,(R u92 Z592 92),(R u92 Z592 92)⟩,(R u96 Z1580 96),Z2418,Z3382⟩,⟨⟨Z865,Z4137,Z865,Z865⟩,Z1843,Z2660,Z3632⟩,⟨(R u7 Z1141 7),(R u121 Z2096 121),Z2858,Z3874⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
