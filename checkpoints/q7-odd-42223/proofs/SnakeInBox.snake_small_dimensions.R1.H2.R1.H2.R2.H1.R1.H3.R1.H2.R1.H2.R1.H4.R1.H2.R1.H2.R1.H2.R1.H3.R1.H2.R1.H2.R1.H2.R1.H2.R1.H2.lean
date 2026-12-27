import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2459797 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 70927023743073) (lf 286725) (lf 286725)) (lf 8560118005452542083208) (lf 57729259986953) (lf 108203214755541699262988326)) (node (node (lf 3288473609) (lf 3408153) (lf 3288473609) (lf 3288473609)) (lf 26941189365801) (lf 132505178546321) (lf 68726792478765)) (node (node (lf 10805780617) (lf 3178821) (lf 10805780617) (lf 10805780617)) (lf 12416639127) (lf 123709622395033) (lf 141303419363565)) (node (node (lf 87650737709102135901454371) (lf 3506535) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 17114292399) (lf 1008928926708973726) (lf 16577781975))) (node (node (node (lf 11074117765) (lf 141304224555201) (lf 11074117765) (lf 11074117765)) (lf 102816082665643) (lf 8560262138234951729288) (lf 9076843046387410583718)) (node (node (lf 1812127763) (lf 3457315) (lf 1812127763) (lf 1812127763)) (lf 91882494649641645491191824) (lf 981902380739747986) (lf 139104127639725)) (node (node (lf 1279055281669750796) (lf 3244363) (lf 1279055281669750796) (lf 1279055281669750796)) (lf 12953526441) (lf 1810525) (lf 958515)) (node (node (lf 11611185285) (lf 3506545) (lf 11611185285) (lf 11611185285)) (lf 11806492703664302850080) (lf 141302345474265) (lf 16980598971))) (node (node (node (lf 92919001325701) (lf 3424517) (lf 92919001325701) (lf 92919001325701)) (lf 59926403915789) (lf 7315496973) (lf 128108608659657)) (node (node (lf 1237015) (lf 3326251) (lf 1237015) (lf 1237015)) (lf 132504104607889) (lf 48934106587159) (lf 62129856929895)) (node (node (lf 1302679) (lf 3490133) (lf 1302679) (lf 1302679)) (lf 68723839311931) (lf 8389369933) (lf 2007219)) (node (node (lf 10847144912193109418018) (lf 3539325) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 55530505183301) (lf 15504023779) (lf 139105067180221))) (node (node (node (lf 5167751181) (lf 3211535) (lf 5167751181) (lf 5167751181)) (lf 7449485359) (lf 53331750395921) (lf 7449960491)) (node (node (lf 819742003801809042) (lf 3522871) (lf 819742003801809042) (lf 819742003801809042)) (lf 12550856883) (lf 48934106603593) (lf 140203773452463)) (node (node (lf 53328528744465) (lf 3375457) (lf 53328528744465) (lf 53328528744465)) (lf 16980123837) (lf 53332690001951) (lf 16980549861)) (node (node (lf 57728185999397) (lf 1490998) (lf 57728185999397) (lf 57728185999397)) (lf 125908377182341) (lf 130307766132963) (lf 14093889002893577470046)))) (node (node (node (node (lf 1196164) (lf 70926889525313) (lf 1196164) (lf 1196164)) (lf 32438747504683) (lf 99135754527527676485877768) (lf 128108608643271)) (node (node (lf 82209907429036952849055752) (lf 3522841) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446959) (lf 1728595) (lf 68727060930637)) (node (node (lf 7969822190145161576584) (lf 3211591) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16577388695) (lf 1008925627771322520) (lf 141303419347121)) (node (node (lf 55528357404707) (lf 3391851) (lf 55528357404707) (lf 55528357404707)) (lf 864793395251757214) (lf 1843297) (lf 8523849851))) (node (node (node (lf 13221798021) (lf 1157564758318907584) (lf 13221798021) (lf 13221798021)) (lf 128655344124075) (lf 1794253) (lf 62129454243941)) (node (node (lf 1269907) (lf 3227943) (lf 1269907) (lf 1269907)) (lf 106114751783081) (lf 12544200349672429731908) (lf 139104396091597)) (node (node (lf 1302559) (lf 3440973) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 68725718605909) (lf 974899)) (node (node (lf 1368103) (lf 3424627) (lf 1368103) (lf 1368103)) (lf 12953559201) (lf 9445746397716005191888) (lf 16846250171))) (node (node (node (lf 110512261177481) (lf 3514795) (lf 110512261177481) (lf 110512261177481)) (lf 103915728511147) (lf 15906513101) (lf 128108608430249)) (node (node (lf 30238650343447) (lf 3457325) (lf 30238650343447) (lf 30238650343447)) (lf 8855301943827497320592) (lf 103367511405016791359471638) (lf 69826572574767)) (node (node (lf 2214846489) (lf 3424599) (lf 2214846489) (lf 2214846489)) (lf 4362575917) (lf 123709890928845) (lf 2023603)) (node (node (lf 127005875364007) (lf 3441023) (lf 127005875364007) (lf 127005875364007)) (lf 55530236715013) (lf 1876069) (lf 139104127525053))) (node (node (node (lf 112159850864772) (lf 3326223) (lf 112159850864772) (lf 112159850864772)) (lf 11142328842871013457958) (lf 62127843385361) (lf 15906726115)) (node (node (lf 1253401) (lf 3473723) (lf 1253401) (lf 1253401)) (lf 1548453) (lf 48934106505241) (lf 1974385)) (node (node (lf 123705863954585) (lf 3514795) (lf 123705863954585) (lf 123705863954585)) (lf 12953542839) (lf 69825364418591) (lf 2007269)) (node (node (lf 57728185999369) (lf 1638472) (lf 57728185999369) (lf 57728185999369)) (lf 1630279) (lf 9003074085041039229092) (lf 141304358887647)))) (node (node (node (node (lf 4630585349) (lf 141304359002353) (lf 4630585349) (lf 4630585349)) (lf 32438747488291) (lf 119311039013063) (lf 131407143526567)) (node (node (lf 10805715081) (lf 3375389) (lf 10805715081) (lf 10805715081)) (lf 35737416605713) (lf 5839151123) (lf 68726792429613)) (node (node (lf 6107389979) (lf 3342663) (lf 6107389979) (lf 6107389979)) (lf 35737953558553) (lf 104576584825608357357961242) (lf 8892402629997261095088)) (node (node (lf 55528357404677) (lf 3211631) (lf 55528357404677) (lf 55528357404677)) (lf 1581121) (lf 106389051217826615441096736) (lf 8523833451))) (node (node (node (lf 40133852209157) (lf 3195139) (lf 40133852209157) (lf 40133852209157)) (lf 59926672416811) (lf 1679437) (lf 62129454243881)) (node (node (lf 14161207443) (lf 3408169) (lf 14161207443) (lf 14161207443)) (lf 97318390276241) (lf 12544308438262711230532) (lf 139104127590573)) (node (node (lf 6375596059) (lf 3244369) (lf 6375596059) (lf 6375596059)) (lf 11585104750433446215706) (lf 68725987057749) (lf 811091)) (node (node (lf 56628003282983) (lf 3187075) (lf 56628003282983) (lf 56628003282983)) (lf 17248559289) (lf 9445746397715736690848) (lf 114852675792889672658419772))) (node (node (node (lf 900812294652502148) (lf 3211529) (lf 900812294652502148) (lf 900812294652502148)) (lf 8707709976289488486564) (lf 15906611405) (lf 132506789159081)) (node (node (lf 47832447049751) (lf 3506479) (lf 47832447049751) (lf 47832447049751)) (lf 3959873587) (lf 9076798002144061571270) (lf 13503521126143666995246)) (node (node (lf 53330676293663) (lf 3359067) (lf 53330676293663) (lf 53330676293663)) (lf 11658900736126696767532) (lf 1008927827197329612) (lf 1859795)) (node (node (lf 1384489) (lf 3211649) (lf 1384489) (lf 1384489)) (lf 55531042021381) (lf 64328745918501) (lf 9445872513899808129212))) (node (node (node (lf 1433745) (lf 3358995) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 12396716473473078755344) (lf 16040943787)) (node (node (lf 48932092911641) (lf 3350935) (lf 48932092911641) (lf 48932092911641)) (lf 1499191) (lf 53332287234073) (lf 62129454063665)) (node (node (lf 123708011454617) (lf 3424613) (lf 123708011454617) (lf 123708011454617)) (lf 12953510063) (lf 123710025195735) (lf 8523800663)) (node (node (lf 89464347826474012186542088) (lf 138553498501216) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 179227241136199) (lf 9003074085041038983332) (lf 17114816735)))) (node (node (node (node (lf 1122437) (lf 141304358904001) (lf 1122437) (lf 1122437)) (lf 10994520702001000833058) (lf 128106595147913) (lf 135805189808295)) (node (node (lf 14027071633) (lf 3522845) (lf 14027071633) (lf 14027071633)) (lf 62126769446953) (lf 14295916691) (lf 139104396091627)) (node (node (lf 120409073868947) (lf 3457353) (lf 120409073868947) (lf 120409073868947)) (lf 12416639145) (lf 14832853147) (lf 974965)) (node (node (lf 125905692598437) (lf 3408241) (lf 125905692598437) (lf 125905692598437)) (lf 11806208974138999439392) (lf 123710025212121) (lf 8255135803))) (node (node (node (lf 40134926082057) (lf 3293443) (lf 40134926082057) (lf 40134926082057)) (lf 59926672416805) (lf 5436448781) (lf 57731139051561)) (node (node (lf 1253509) (lf 3522857) (lf 1253509) (lf 1253509)) (lf 132503030833297) (lf 14564368581) (lf 8855504637150434525356)) (node (node (lf 1319071) (lf 3375445) (lf 1319071) (lf 1319071)) (lf 9224218816401005428890) (lf 8389402717) (lf 2023669)) (node (node (lf 56628540137507) (lf 3416479) (lf 56628540137507) (lf 56628540137507)) (lf 141300197695649) (lf 7181475939) (lf 114852675792886373586534460))) (node (node (node (lf 3020038157) (lf 3195149) (lf 3020038157) (lf 3020038157)) (lf 8707709976289488437388) (lf 1712209) (lf 1925227)) (node (node (lf 118209782161559) (lf 3408183) (lf 118209782161559) (lf 118209782161559)) (lf 3959840787) (lf 9076798002144061472918) (lf 140203907735783)) (node (node (lf 4362346513) (lf 3277151) (lf 4362346513) (lf 4362346513)) (lf 12685107373) (lf 1826911) (lf 2007157)) (node (node (lf 57727649128487) (lf 102266124582956) (lf 57727649128487) (lf 57727649128487)) (lf 112713432342661) (lf 107598382910851810972958756) (lf 70927023726687))) (node (node (node (lf 1140957193) (lf 3227927) (lf 1140957193) (lf 1140957193)) (lf 1433767) (lf 123709085556881) (lf 68727060930667)) (node (node (lf 10330573028832560988168) (lf 3473729) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 11437512781245968695318) (lf 123709622509721) (lf 111225898279995991998988336)) (node (node (lf 1008911880453079192) (lf 3359079) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 17114341535) (lf 123710025162911) (lf 7986667575)) (node (node (lf 128104447402149) (lf 1966192) (lf 128104447402149) (lf 128104447402149)) (lf 15436792007) (lf 61029808136231) (lf 2105473))))) (node (node (node (node (node (lf 286739) (lf 70927023743041) (lf 286739) (lf 286739)) (lf 8560118009301034123400) (lf 44535120437257) (lf 108203214782563847118569510)) (node (node (lf 5435957257) (lf 3424537) (lf 5435957257) (lf 5435957257)) (lf 35737416622125) (lf 132506252353681) (lf 68727060930661)) (node (node (lf 14563877001) (lf 3195205) (lf 14563877001) (lf 14563877001)) (lf 101717107859607) (lf 1008925627905638552) (lf 132507192107217)) (node (node (lf 1351717) (lf 3539303) (lf 1351717) (lf 1351717)) (lf 17114292383) (lf 1144037465621479582) (lf 16577781943))) (node (node (node (lf 13221601413) (lf 141303419248833) (lf 13221601413) (lf 13221601413)) (lf 129205167038635) (lf 8560262142083443769480) (lf 9076870068535266164902)) (node (node (lf 5570224147) (lf 3506467) (lf 5570224147) (lf 5570224147)) (lf 97318524526761) (lf 1744981) (lf 139104396091621)) (node (node (lf 1279072873855795212) (lf 3260747) (lf 1279072873855795212) (lf 1279072873855795212)) (lf 12953526425) (lf 53332555817045) (lf 1007735)) (node (node (lf 15369347237) (lf 3539313) (lf 15369347237) (lf 15369347237)) (lf 96718788228420168508112928) (lf 123709890896033) (lf 17114816747))) (node (node (node (lf 110512261111941) (lf 3449251) (lf 110512261111941) (lf 110512261111941)) (lf 90673421238059478307651620) (lf 100344827939109294114897932) (lf 128108608659625)) (node (node (lf 17044108140563) (lf 3375405) (lf 17044108140563) (lf 17044108140563)) (lf 7084346957107568115856) (lf 52232641372183) (lf 69826572574827)) (node (node (lf 14966579351) (lf 3539285) (lf 14966579351) (lf 14966579351)) (lf 4094124077) (lf 123709890978005) (lf 2056439)) (node (node (lf 100617059377319) (lf 3359103) (lf 100617059377319) (lf 100617059377319)) (lf 42336097181701) (lf 15772459235) (lf 139105067049149))) (node (node (node (lf 9887797121270329483268) (lf 3244303) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3154468903) (lf 62127843418129) (lf 7181459499)) (node (node (lf 963857191877664914) (lf 3359035) (lf 963857191877664914) (lf 963857191877664914)) (lf 12282388627) (lf 48934106603545) (lf 1080995317913796782)) (node (node (lf 53330676293657) (lf 3408225) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472877) (lf 69825498701855) (lf 16980549845)) (node (node (lf 57727112224777) (lf 109963645616186) (lf 57727112224777) (lf 57727112224777)) (lf 954875284611965060) (lf 130307497681093) (lf 14093889002893577404510)))) (node (node (node (node (lf 1089541) (lf 70926889394241) (lf 1089541) (lf 1089541)) (lf 32438613270563) (lf 99135754527527676485861384) (lf 131407277777095)) (node (node (lf 10805715085) (lf 3244315) (lf 10805715085) (lf 10805715085)) (lf 35737416605737) (lf 5839167571) (lf 68727060930605)) (node (node (lf 1269787) (lf 3227975) (lf 1269787) (lf 1269787)) (lf 9076626847213796245654) (lf 1794139) (lf 132507057660081)) (node (node (lf 24741763391493) (lf 3457387) (lf 24741763391493) (lf 24741763391493)) (lf 1144019870952046750) (lf 53332690051153) (lf 8389615723))) (node (node (node (lf 1122313) (lf 1157563658807279808) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 1925325) (lf 57731273498697)) (node (node (lf 1728659) (lf 3309863) (lf 1728659) (lf 1728659)) (lf 132503030849705) (lf 12544308438262711230546) (lf 139104396091565)) (node (node (lf 2214846487) (lf 3457357) (lf 2214846487) (lf 2214846487)) (lf 11584825526706189451290) (lf 6241869909) (lf 1007715)) (node (node (lf 30239321546787) (lf 3539315) (lf 30239321546787) (lf 30239321546787)) (lf 17248559293) (lf 8302034753247350751392) (lf 16846119099))) (node (node (node (lf 110512261243017) (lf 3522821) (lf 110512261243017) (lf 110512261243017)) (lf 130303739125901) (lf 14832738501) (lf 132506789388489)) (node (node (lf 47830836387863) (lf 3522861) (lf 47830836387863) (lf 47830836387863)) (lf 8855301943827497287824) (lf 103367511432038939215052822) (lf 69826438324327)) (node (node (lf 4362346527) (lf 3473751) (lf 4362346527) (lf 4362346527)) (lf 68723839311917) (lf 139103322218709) (lf 2056419)) (node (node (lf 100067236446375) (lf 3473791) (lf 100067236446375) (lf 100067236446375)) (lf 55531042086981) (lf 59930430972003) (lf 9445872513900345131228))) (node (node (node (lf 112161729912964) (lf 3440913) (lf 112161729912964) (lf 112161729912964)) (lf 11879702699) (lf 62128917192721) (lf 16846266603)) (node (node (lf 31337759301641) (lf 3506491) (lf 31337759301641) (lf 31337759301641)) (lf 16443220133) (lf 53332287332425) (lf 62129856946257)) (node (node (lf 123708011454623) (lf 3539297) (lf 123708011454623) (lf 123708011454623)) (lf 12953542831) (lf 12913153249393756520478) (lf 2007253)) (node (node (lf 89462576903014139050622984) (lf 1736788) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687899719) (lf 8707908163813707907236) (lf 17249067247)))) (node (node (node (node (lf 2483134469) (lf 141304359002337) (lf 2483134469) (lf 2483134469)) (lf 58827026554915) (lf 128107132035271) (lf 127008828350631)) (node (node (lf 11879456905) (lf 3391773) (lf 11879456905) (lf 11879456905)) (lf 62126769446957) (lf 12470404365078758055954) (lf 59930162339885)) (node (node (lf 50029859659795) (lf 3375433) (lf 50029859659795) (lf 50029859659795)) (lf 31339772715033) (lf 14967087323) (lf 9445818464107209818288)) (node (node (lf 88255274378863047984037892) (lf 3285391) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738222010417) (lf 106390194929471084095537184) (lf 8523833435))) (node (node (node (lf 40134925950981) (lf 3227907) (lf 40134925950981) (lf 40134925950981)) (lf 59926403964965) (lf 5436448837) (lf 57731273269289)) (node (node (lf 1253523) (lf 3424553) (lf 1253523) (lf 1253523)) (lf 132503030833321) (lf 119311307530437) (lf 130307497500845)) (node (node (lf 6375596055) (lf 3293521) (lf 6375596055) (lf 6375596055)) (lf 12685107371) (lf 6510321749) (lf 811059)) (node (node (lf 56628540153895) (lf 3219847) (lf 56628540153895) (lf 56628540153895)) (lf 17248559281) (lf 9445746396616225063072) (lf 114852675792889672658288700))) (node (node (node (lf 1155085) (lf 3227913) (lf 1155085) (lf 1155085)) (lf 8707655931444491223180) (lf 14832738445) (lf 1049465172316979368)) (node (node (lf 10256777031044749778962) (lf 3178801) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3691405347) (lf 8191327264458147414166) (lf 13503584176538450182190)) (node (node (lf 2214797329) (lf 3162463) (lf 2214797329) (lf 2214797329)) (lf 12953559227) (lf 1135030266232520916) (lf 1859763)) (node (node (lf 26940786663461) (lf 92369177608216) (lf 26940786663461) (lf 26940786663461)) (lf 11953940561512800755716) (lf 59930162274341) (lf 9335178535360133824700))) (node (node (node (lf 1433759) (lf 3490067) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 123709085556937) (lf 9224444023324234498218)) (node (node (lf 10330428900450345598984) (lf 3375425) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 30239992635415) (lf 123709622509781) (lf 111225898279995991999184976)) (node (node (lf 123708011454609) (lf 3457381) (lf 123708011454609) (lf 123708011454609)) (lf 12953510047) (lf 140202833862875) (lf 8523800631)) (node (node (lf 89464347826477860678582280) (lf 139653010145376) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 127008023060679) (lf 1892455) (lf 17114783983)))) (node (node (node (node (lf 11074084997) (lf 141304358772929) (lf 11074084997) (lf 11074084997)) (lf 10994736874783114616866) (lf 8560262142083443769540) (lf 9076870068535266394310)) (node (node (lf 14027202705) (lf 3522847) (lf 14027202705) (lf 14027202705)) (lf 62125695639569) (lf 14698602707) (lf 132507057873069)) (node (node (lf 102265185853586) (lf 3539273) (lf 102265185853586) (lf 102265185853586)) (lf 12416639129) (lf 14967070931) (lf 1007733)) (node (node (lf 11342749829) (lf 3441009) (lf 11342749829) (lf 11342749829)) (lf 11806492703664571351088) (lf 123710025212113) (lf 17114833147))) (node (node (node (lf 9740205152083120300036) (lf 3326211) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 59927477755949) (lf 6241755205) (lf 62129453998121)) (node (node (lf 1745049) (lf 3195179) (lf 1745049) (lf 1745049)) (lf 106114751733905) (lf 14832804037) (lf 9298240007368015970476)) (node (node (lf 14966595743) (lf 3391829) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 68725718556749) (lf 2056437)) (node (node (lf 56628540203047) (lf 3441021) (lf 56628540203047) (lf 56628540203047)) (lf 9445602263833815416992) (lf 6778806307) (lf 141304224768237))) (node (node (node (lf 42334217707533) (lf 3244301) (lf 42334217707533) (lf 42334217707533)) (lf 1433647) (lf 53331750395977) (lf 7449976939)) (node (node (lf 118208171532435) (lf 3424567) (lf 118208171532435) (lf 118208171532435)) (lf 1499315) (lf 9076798001593970114710) (lf 132507192058031)) (node (node (lf 6509830161) (lf 3293535) (lf 6509830161) (lf 6509830161)) (lf 16980091067) (lf 53332690034775) (lf 8389566565)) (node (node (lf 57728185999399) (lf 109962706092076) (lf 57728185999399) (lf 57728185999399)) (lf 125908377215173) (lf 107598678058756990325784612) (lf 69827243663455))) (node (node (node (lf 3288473613) (lf 3277079) (lf 3288473613) (lf 3288473613)) (lf 16040452263) (lf 132505178579089) (lf 62129722712109)) (node (node (lf 84628054252200188107210760) (lf 3506497) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93696104703966975552176150) (lf 119311441666201) (lf 111225898279995991730552880)) (node (node (lf 1008911880453030032) (lf 3408231) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 12550856879) (lf 140202833862815) (lf 17114783975)) (node (node (lf 6789194545579406164104) (lf 138554572243056) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1646665) (lf 108203214782563847118798918) (lf 70927023841393))))) (node (node (node (node (node (lf 141839281831940) (lf 70927023611969) (lf 141839281831940) (lf 141839281831940)) (lf 8560118009301034107016) (lf 99135754527527676485877828) (lf 108203214782563297027211302)) (node (node (lf 5436088337) (lf 3473689) (lf 5436088337) (lf 5436088337)) (lf 62125695688749) (lf 1008921229187940496) (lf 62129722662989)) (node (node (lf 119307817394313) (lf 3227973) (lf 119307817394313) (lf 119307817394313)) (lf 12282388631) (lf 977398781112287384) (lf 132507192107185)) (node (node (lf 24741763391523) (lf 3228009) (lf 24741763391523) (lf 24741763391523)) (lf 17114259631) (lf 1144037465621446814) (lf 16577650871))) (node (node (node (lf 1351813) (lf 1157564759124345056) (lf 1351813) (lf 1351813)) (lf 102266259734699) (lf 8560262142083443753096) (lf 9076870067985174806694)) (node (node (lf 10109185075051814371347) (lf 3178789) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 106114751783085) (lf 51133264076869) (lf 132507057823949)) (node (node (lf 1279072875734892570) (lf 3293515) (lf 1279072875734892570) (lf 1279072875734892570)) (lf 106115288604825) (lf 68725987057755) (lf 974947)) (node (node (lf 15369281669) (lf 3359091) (lf 15369281669) (lf 15369281669)) (lf 12953559225) (lf 123709622460577) (lf 17114816731))) (node (node (node (lf 92919001391241) (lf 3482023) (lf 92919001391241) (lf 92919001391241)) (lf 90673421238059478307651596) (lf 14027432133) (lf 132506789404873)) (node (node (lf 30238247673875) (lf 3391789) (lf 30238247673875) (lf 30238247673875)) (lf 8855301943827497320616) (lf 103367511432038939215151174) (lf 69826572574823)) (node (node (lf 1826975) (lf 3359063) (lf 1826975) (lf 1826975)) (lf 68723570860077) (lf 139103322218715) (lf 2023651)) (node (node (lf 127005338443943) (lf 3383707) (lf 127005338443943) (lf 127005338443943)) (lf 55531042054213) (lf 15772475619) (lf 141304224653533))) (node (node (node (lf 95117487743109) (lf 3260687) (lf 95117487743109) (lf 95117487743109)) (lf 7449468971) (lf 62128917192777) (lf 109412288176133265261609002)) (node (node (lf 963870386419859607) (lf 3391803) (lf 963870386419859607) (lf 963870386419859607)) (lf 12550824083) (lf 53332287348809) (lf 1144046262788374702)) (node (node (lf 53330676293649) (lf 3440993) (lf 53330676293649) (lf 53330676293649)) (lf 16980091053) (lf 69825364451415) (lf 2072821)) (node (node (lf 57728186064937) (lf 1523770) (lf 57728186064937) (lf 57728186064937)) (lf 1026932878649892996) (lf 130307497681061) (lf 14093889002893308969054)))) (node (node (node (node (lf 872488965) (lf 70926084087873) (lf 872488965) (lf 872488965)) (lf 58826892337187) (lf 114912455614661) (lf 128108608413863)) (node (node (lf 11879456909) (lf 3277083) (lf 11879456909) (lf 11879456909)) (lf 26941055115281) (lf 6107603027) (lf 62129722466349)) (node (node (lf 3959676955) (lf 3260743) (lf 3959676955) (lf 3959676955)) (lf 1515577) (lf 6376104027) (lf 9445818464107210014928)) (node (node (lf 55528357437477) (lf 3506539) (lf 55528357437477) (lf 55528357437477)) (lf 1144019870683611294) (lf 53332689952801) (lf 8389615707))) (node (node (node (lf 13745036271621) (lf 3162371) (lf 13745036271621) (lf 13745036271621)) (lf 26941055131685) (lf 1925339) (lf 57731273498665)) (node (node (lf 10403111059) (lf 3326247) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 12544308436063486623812) (lf 132507057627309)) (node (node (lf 6375612447) (lf 3178833) (lf 6375612447) (lf 6375612447)) (lf 11585104750433446281258) (lf 8389369947) (lf 1007699)) (node (node (lf 56627600613411) (lf 3252619) (lf 56627600613411) (lf 56627600613411)) (lf 12953526449) (lf 9445746397716005191840) (lf 2072701))) (node (node (node (lf 756688309946753156) (lf 3547567) (lf 756688309946753156) (lf 756688309946753156)) (lf 103915728511141) (lf 15906480325) (lf 132506789388457)) (node (node (lf 47832447000599) (lf 3359023) (lf 47832447000599) (lf 47832447000599)) (lf 8855301943827363070096) (lf 119311441748119) (lf 69826438324271)) (node (node (lf 35736342749209) (lf 3490135) (lf 35736342749209) (lf 35736342749209)) (lf 8389140541) (lf 139103322218701) (lf 2056403)) (node (node (lf 126455515512999) (lf 3506559) (lf 126455515512999) (lf 126455515512999)) (lf 46734412128261) (lf 57731139264581) (lf 9445872513900345131196))) (node (node (node (lf 148437157003280) (lf 3457297) (lf 148437157003280) (lf 148437157003280)) (lf 11879702695) (lf 12396644407632368042000) (lf 15906726059)) (node (node (lf 48929945346057) (lf 3522875) (lf 48929945346057) (lf 48929945346057)) (lf 2007229) (lf 53332287332377) (lf 62129856716849)) (node (node (lf 106113677861009) (lf 3375461) (lf 106113677861009) (lf 106113677861009)) (lf 12953542815) (lf 12913288357932669026334) (lf 2023543)) (node (node (lf 89464347826477860678582308) (lf 1753174) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 179226167279687) (lf 9003056068993060733092) (lf 17249067231)))) (node (node (node (node (lf 4630618117) (lf 141304359002305) (lf 4630618117) (lf 4630618117)) (lf 58827831894059) (lf 128107668906183) (lf 135805726941351)) (node (node (lf 14026940553) (lf 3440925) (lf 14026940553) (lf 14026940553)) (lf 62125695672337) (lf 14430150867) (lf 68726792233005)) (node (node (lf 10404369013426501148690) (lf 3408201) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35737953443865) (lf 14832853203) (lf 9445818464106941382832)) (node (node (lf 11611218085) (lf 3342703) (lf 11611218085) (lf 11611218085)) (lf 35738222010401) (lf 106390194929471083827036192) (lf 8523833403))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 22541666230281) (lf 22541666230281)) (lf 33538393350181) (lf 6241787981) (lf 62129454227529)) (node (node (lf 14295441555) (lf 3457321) (lf 14295441555) (lf 14295441555)) (lf 106114751766673) (lf 14832804051) (lf 139104127393965)) (node (node (lf 10551960966121102983190) (lf 3342673) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 12685107355) (lf 68725987057741) (lf 679987)) (node (node (lf 30239724199971) (lf 3375485) (lf 30239724199971) (lf 30239724199971)) (lf 17248559265) (lf 1859683) (lf 114852675792889672121417788))) (node (node (node (lf 1140957189) (lf 3326217) (lf 1140957189) (lf 1140957189)) (lf 8707709976289488486540) (lf 15906480269) (lf 1080992019110232232)) (node (node (lf 10256777044239291965458) (lf 3309873) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3691405331) (lf 9076798002144061571222) (lf 132507192090855)) (node (node (lf 4362346521) (lf 3211615) (lf 4362346521) (lf 4362346521)) (lf 106115557187757) (lf 1135028616763703500) (lf 1728691)) (node (node (lf 22542605918217) (lf 1245208) (lf 22542605918217) (lf 22542605918217)) (lf 117111747322053) (lf 107598678076773038304280644) (lf 9445872510601273245884))) (node (node (node (lf 11678236816) (lf 3522835) (lf 11678236816) (lf 11678236816)) (lf 1433771) (lf 132505178579145) (lf 1941613)) (node (node (lf 10330573015638421454856) (lf 3408193) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11437233557518980268054) (lf 119311441764553) (lf 111225898279995991999184944)) (node (node (lf 864779649745617040) (lf 3506533) (lf 864779649745617040) (lf 864779649745617040)) (lf 17114341559) (lf 123710025195679) (lf 7986798679)) (node (node (lf 89464347826477860678565896) (lf 1867876) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14362935495) (lf 61029942616135) (lf 17114718431)))) (node (node (node (node (lf 13221568645) (lf 141304224686305) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318609451) (lf 7969930299079227113608) (lf 9076870068535266394278)) (node (node (lf 7674638256168252833928) (lf 3359011) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 14430134419) (lf 139104127639781)) (node (node (lf 119857371898002) (lf 3162443) (lf 119857371898002) (lf 119857371898002)) (lf 106115288719529) (lf 16846151899) (lf 958563)) (node (node (lf 15369314469) (lf 3457393) (lf 15369314469) (lf 15369314469)) (lf 11806492703664571351072) (lf 141302345490653) (lf 16980599019))) (node (node (node (lf 92918464454789) (lf 3350935) (lf 92918464454789) (lf 92918464454789)) (lf 59926672416781) (lf 7315497029) (lf 13282160193960349040712)) (node (node (lf 1745029) (lf 3244331) (lf 1745029) (lf 1745029)) (lf 132504104607913) (lf 9003002018649834406084) (lf 9298226494919463764140)) (node (node (lf 10671579287) (lf 3424597) (lf 10671579287) (lf 10671579287)) (lf 35738222026797) (lf 6241820749) (lf 2007267)) (node (node (lf 10846928735012546469922) (lf 3473789) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 1613893) (lf 7181492323) (lf 141304224768221))) (node (node (node (lf 3020005381) (lf 3326221) (lf 3020005381) (lf 3020005381)) (lf 3288719403) (lf 62127843418185) (lf 7315742763)) (node (node (lf 118209782145171) (lf 3473719) (lf 118209782145171) (lf 118209782145171)) (lf 1532083) (lf 1777753) (lf 140203907735727)) (node (node (lf 6510092321) (lf 3318163) (lf 6510092321) (lf 6510092321)) (lf 139100906021037) (lf 69825498701915) (lf 8389566549)) (node (node (lf 57727112241161) (lf 1409068) (lf 57727112241161) (lf 57727112241161)) (lf 125907571875973) (lf 107598678076771388835266596) (lf 115457138711704186634747998))) (node (node (node (lf 5435957261) (lf 3326231) (lf 5435957261) (lf 5435957261)) (lf 1958063) (lf 132506252353737) (lf 68726792478821)) (node (node (lf 10330573028833030774792) (lf 3522881) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 11437512781245968597014) (lf 123709622493385) (lf 111225898279994892218925104)) (node (node (lf 2885984291) (lf 3424615) (lf 2885984291) (lf 2885984291)) (lf 12550856863) (lf 140202699612375) (lf 17114783959)) (node (node (lf 8560118009301034123428) (lf 2064508) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 40136939708425) (lf 108203214782563847118798886) (lf 70927023841377))))) (node (node (node (node (node (lf 1204357) (lf 70926889525345) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 99135754527523827993837576) (lf 131407277777123)) (node (node (lf 5436219409) (lf 3490073) (lf 5436219409) (lf 5436219409)) (lf 35737416622121) (lf 1080978823225868432) (lf 62129722662957)) (node (node (lf 119309428072601) (lf 3162439) (lf 119309428072601) (lf 119309428072601)) (lf 12282290327) (lf 1008925627905540248) (lf 132507057856689)) (node (node (lf 55528088969251) (lf 3359083) (lf 55528088969251) (lf 55528088969251)) (lf 17114259615) (lf 1144036915530088606) (lf 2056315))) (node (node (node (lf 1613957) (lf 1157564759124213952) (lf 1613957) (lf 1613957)) (lf 128654538801323) (lf 181426532859980) (lf 1908841)) (node (node (lf 1237139) (lf 3211559) (lf 1237139) (lf 1237139)) (lf 132503030849709) (lf 102762974726248130400632900) (lf 132507057823917)) (node (node (lf 1279072875734892556) (lf 3342667) (lf 1279072875734892556) (lf 1279072875734892556)) (lf 864792845495894168) (lf 6510321755) (lf 974931)) (node (node (lf 1026915284316102788) (lf 3391859) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12953559217) (lf 141302345375905) (lf 17114816699))) (node (node (node (lf 110511187435657) (lf 3490053) (lf 110511187435657) (lf 110511187435657)) (lf 90673421238059478307602444) (lf 14832771277) (lf 132506789404841)) (node (node (lf 47830433718291) (lf 3440941) (lf 47830433718291) (lf 47830433718291)) (lf 8855234388183685070992) (lf 103367511432038939215151126) (lf 62129856897071)) (node (node (lf 1318945) (lf 3408215) (lf 1318945) (lf 1318945)) (lf 8389107771) (lf 139103053766869) (lf 2023635)) (node (node (lf 127005875314855) (lf 3408255) (lf 127005875314855) (lf 127005875314855)) (lf 46734143692805) (lf 128658297356515) (lf 141304224653501))) (node (node (node (lf 112711552868493) (lf 3293455) (lf 112711552868493) (lf 112711552868493)) (lf 7449468967) (lf 53331750363153) (lf 16040960235)) (node (node (lf 963870386419851410) (lf 3440955) (lf 963870386419851410) (lf 963870386419851410)) (lf 1548473) (lf 53332287348761) (lf 1144045712696983726)) (node (node (lf 106113677910169) (lf 3490145) (lf 106113677910169) (lf 106113677910169)) (lf 1135012671898730668) (lf 69825364451359) (lf 16443547861)) (node (node (lf 57727649128457) (lf 1572928) (lf 57727649128457) (lf 57727649128457)) (lf 1026937276964839556) (lf 9003074085041039229124) (lf 14093884496544902529118)))) (node (node (node (node (lf 2483101701) (lf 14167680482237615964224) (lf 2483101701) (lf 2483101701)) (lf 58827831877675) (lf 119310502125765) (lf 131407143526599)) (node (node (lf 14026940557) (lf 3326235) (lf 14026940557) (lf 14026940557)) (lf 62125695672361) (lf 5704933395) (lf 68726792429645)) (node (node (lf 3959644179) (lf 3293511) (lf 3959644179) (lf 3959644179)) (lf 35737953558569) (lf 6376087579) (lf 9445818464107210014896)) (node (node (lf 55528088969221) (lf 3539307) (lf 55528088969221) (lf 55528088969221)) (lf 1144016572148727966) (lf 106390194929471084095537232) (lf 8389615675))) (node (node (node (lf 22541666164741) (lf 3187075) (lf 22541666164741) (lf 22541666164741)) (lf 26941055131661) (lf 15705260236) (lf 62129454243913)) (node (node (lf 12013723795) (lf 3375401) (lf 12013723795) (lf 12013723795)) (lf 106114751766697) (lf 12544308438262509879364) (lf 139104127590605)) (node (node (lf 2080595991) (lf 3211601) (lf 2080595991) (lf 2080595991)) (lf 11585104750433446281242) (lf 53332555767885) (lf 1007667)) (node (node (lf 30239724216359) (lf 3449251) (lf 30239724216359) (lf 30239724216359)) (lf 12953526433) (lf 9445746397716005126304) (lf 114852675792889672658419804))) (node (node (node (lf 900803498022609028) (lf 3178761) (lf 900803498022609028) (lf 900803498022609028)) (lf 6936768500368374268044) (lf 13758931085) (lf 128108474212521)) (node (node (lf 47832446984211) (lf 3457327) (lf 47832446984211) (lf 47832446984211)) (lf 1466419) (lf 122609976631495) (lf 69826438291503)) (node (node (lf 53328528793625) (lf 3539287) (lf 53328528793625) (lf 53328528793625)) (lf 8389107757) (lf 139103053717709) (lf 2056371)) (node (node (lf 126456052433063) (lf 3539327) (lf 126456052433063) (lf 126456052433063)) (lf 55530505150469) (lf 59930430971973) (lf 9445872513900345000124))) (node (node (node (lf 1302673) (lf 3490065) (lf 1302673) (lf 1302673)) (lf 1450159) (lf 12396716465226405969936) (lf 16040943843)) (node (node (lf 48930482233353) (lf 3277117) (lf 48930482233353) (lf 48930482233353)) (lf 1098981675520901284) (lf 48933972287513) (lf 62129722499121)) (node (node (lf 123705863905425) (lf 3391845) (lf 123705863905425) (lf 123705863905425)) (lf 17114341563) (lf 12913288357382577635358) (lf 8523800679)) (node (node (lf 89464347790445215167578120) (lf 1835104) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 179227241021511) (lf 9003074083391570215076) (lf 17114816751)))) (node (node (node (node (lf 9592613182895642705925) (lf 141304358904033) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 58827831861283) (lf 119310502125705) (lf 131407143297191)) (node (node (lf 11879587985) (lf 3490077) (lf 11879587985) (lf 11879587985)) (lf 35737416572945) (lf 14698586323) (lf 132507057873125)) (node (node (lf 120407194820755) (lf 3424585) (lf 120407194820755) (lf 120407194820755)) (lf 12953526455) (lf 16846135515) (lf 9445818463007429755056)) (node (node (lf 95119098552453) (lf 3375473) (lf 95119098552453) (lf 95119098552453)) (lf 70922862534705) (lf 106390194929469984315408416) (lf 8255266875))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 40133852274697) (lf 40133852274697)) (lf 26941055082509) (lf 7315529805) (lf 62129454227497)) (node (node (lf 1745043) (lf 3506473) (lf 1745043) (lf 1745043)) (lf 132504104607917) (lf 14832836821) (lf 9298240007368016167116)) (node (node (lf 10805829783) (lf 3227987) (lf 10805829783) (lf 10805829783)) (lf 12550758555) (lf 6510321741) (lf 111830139851395718072385586)) (node (node (lf 56628003266595) (lf 3391869) (lf 56628003266595) (lf 56628003266595)) (lf 106115288670369) (lf 6913040483) (lf 114852565098911132447113276))) (node (node (node (lf 24740152582149) (lf 3178765) (lf 24740152582149) (lf 24740152582149)) (lf 8707709974640019669132) (lf 8707854109071898083468) (lf 1080992018976014504)) (node (node (lf 100615582834835) (lf 3359031) (lf 100615582834835) (lf 100615582834835)) (lf 3959840803) (lf 9076770979996205891734) (lf 140203907735787)) (node (node (lf 6509830169) (lf 3244383) (lf 6509830169) (lf 6509830169)) (lf 139101174472891) (lf 1135030266232471756) (lf 9224480056518695862450)) (node (node (lf 57727112241189) (lf 1376296) (lf 57727112241189) (lf 57727112241189)) (lf 125907840344261) (lf 107598678076773038304280612) (lf 2089087))) (node (node (node (lf 1187857) (lf 3211543) (lf 1187857) (lf 1187857)) (lf 16040452267) (lf 132506252353741) (lf 62129722712165)) (node (node (lf 10330573028833030774806) (lf 3440961) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 11437512781245968695334) (lf 123709622509769) (lf 111225344864161882050265136)) (node (node (lf 1008894837821472912) (lf 3539301) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 17114341551) (lf 140202833862871) (lf 7986798647)) (node (node (lf 92919941079177) (lf 1884262) (lf 92919941079177) (lf 92919941079177)) (lf 15436677319) (lf 61029942616103) (lf 9445881521099734106334)))) (node (node (node (node (lf 1155205) (lf 141304224686273) (lf 1155205) (lf 1155205)) (lf 10994736881380318601250) (lf 8560226109437932765320) (lf 8781695141208057757862)) (node (node (lf 1204243) (lf 3391779) (lf 1204243) (lf 1204243)) (lf 91882494582086001678942224) (lf 14698569875) (lf 130307900350637)) (node (node (lf 2214813709) (lf 3195211) (lf 2214813709) (lf 2214813709)) (lf 106115288719513) (lf 9224371956933029675162) (lf 958547)) (node (node (lf 125905424130181) (lf 3482023) (lf 125905424130181) (lf 125905424130181)) (lf 11806492703664571285536) (lf 123709890961617) (lf 16980599003))) (node (node (node (lf 110510650499205) (lf 3391749) (lf 110510650499205) (lf 110510650499205)) (lf 59927477723173) (lf 5167947789) (lf 132506789404901)) (node (node (lf 116558434287748) (lf 3309867) (lf 116558434287748) (lf 116558434287748)) (lf 132503030800529) (lf 1761367) (lf 1957999)) (node (node (lf 1302683) (lf 3473749) (lf 1302683) (lf 1302683)) (lf 4362575931) (lf 8389369941) (lf 2007251)) (node (node (lf 10847144907794660253730) (lf 3506557) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 46734412161093) (lf 6913024035) (lf 141304224768189))) (node (node (node (lf 42334217674757) (lf 3162383) (lf 42334217674757) (lf 42334217674757)) (lf 3288719399) (lf 62128917192781) (lf 7449960547)) (node (node (lf 118209782210711) (lf 3506487) (lf 118209782210711) (lf 118209782210711)) (lf 1466515) (lf 53332287348821) (lf 140203773485287)) (node (node (lf 35736342700049) (lf 3342687) (lf 35736342700049) (lf 35736342700049)) (lf 12953559213) (lf 69825498701911) (lf 7852564565)) (node (node (lf 26940786647049) (lf 138550008840236) (lf 26940786647049) (lf 26940786647049)) (lf 125908377247941) (lf 107598678076773038304034852) (lf 14093889002893577470062))) (node (node (node (lf 2214731785) (lf 3375385) (lf 2214731785) (lf 2214731785)) (lf 1450033) (lf 123709085524113) (lf 59930565189677)) (node (node (lf 10805780631) (lf 3547567) (lf 10805780631) (lf 10805780631)) (lf 11437512780695877238806) (lf 123709622493337) (lf 132507192107241)) (node (node (lf 2886000675) (lf 3457383) (lf 2886000675) (lf 2886000675)) (lf 17114292407) (lf 140202699579551) (lf 17114783927)) (node (node (lf 8560081976655523119240) (lf 2080894) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 44535120453641) (lf 108202919607636519910162470) (lf 70927023841345))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x280605980b90011 0xf6c25e4a0393aa 0x149c2ad8592940b 0x117c29b85968ab7) (w 0x6ec36385fc8a6f 0x12a438f84b0940f 0x17f439982f68953 0x1c7e0d9830f0963)) (q (w 0x234a504c19b0011 0xbe2469c85f1362 0xafc38a4a0b91ae 0xd843e64a0d8906) (w 0x28462a587ca941f 0x109c41989ad1241 0x1c41c44a13800a 0x15342174a1580de))) (q (q (w 0x26e449d4a178a8a 0x10ba50dc8f51433 0x23f22a7c5470a9e 0x28761cc88fd909a) (w 0x20ca50fc99f12e5 0x216c419c005106a 0x49c0928063021e 0x20c44d98860906b)) (q (w 0x43442dc00500da 0x49c092805d021e 0x288e4d788f69443 0x1c5a512c007034d) (w 0x193415f8205012a 0x734053830a944f 0x271446b4a298012 0xbdc516c8f31457)))) (q (q (q (w 0xc3c14581b30732 0x27144bc4a2f8eee 0x175c2fe896d1463 0x1ddc2db818d0366) (w 0x28d624185ae9467 0x26da513c19d144d 0x28e647a8a379372 0xe7251dc39d0f66)) (q (w 0x58c51d4a3d9472 0x28fe11482549477 0x12aa520c8491281 0x9fc38b4a1b9436) (w 0x1a9c0d185e89487 0x291e29c8592948b 0x21a6036883d10d1 0xb4417d4a499222))) (q (q (w 0x1ccc17d4a4b819a 0x213a526c7770bfa 0x1b401d885f1362 0x29464d28736949f) (w 0x26d2529c53f0f65 0x26e44404a55938a 0x296624a84d094af 0xae412c808f0e2d)) (q (w 0x2714479408f8d4e 0x29760d985fc94b7 0x297252fc6750f99 0x2522530c71d0e32) (w 0x131c531c9c9135e 0x236e4d788da94cb 0x125426a4a679392 0x29ae0d2800894d3))))) (q (q (q (q (w 0x164a536c1550745 0x2b40704a6f8abe 0xb7c00440ad827a 0x1704321861c827b) (w 0x29ce3d0875694e3 0x29d64be89af1391 0x270a53bc3150741 0x5742c94a79938a)) (q (w 0x21344704a7b8a66 0x25f64d7897c91c3 0x1f7c4e1ca5b1385 0x29f605b800894b7) (w 0x1f7453fca79132d 0x28dc4cc4a818dea 0x2a164dc89629507 0x2a1e2c989b7936e))) (q (q (w 0x23ec4b3c96912cd 0x2a2e3cd87cc9513 0x12ce3a884b30bd9 0x2a36185814101c5) (w 0x2184547c9b3123d 0x21fa548c06d084e 0x265a46bc8d7138a 0x28ac4574a93938a)) (q (w 0x2a5e3a985ec952b 0xe7a54cca7912c1 0x296c1cd4a9b9386 0x1c5252dc71b0e32) (w 0x5c44f74a9d857a 0x2a8605d89ea953f 0x25c2551c02d1405 0x2d40044971935e)))) (q (q (q (w 0x2a960b38074816b 0x1cda280c50113dd 0x27e2553c48b0ebe 0x26cc45d4aa98ca2) (w 0x66432781fe9177 0x1d8435887cc9557 0x2abe44a8126955b 0x7ea558c19513b9)) (q (w 0x2ace15781950642 0x165c542ca851275 0x23164dc88c4956b 0x29aa55bc77d09a9) (w 0x122c2564ab98166 0x1f543ce854e9577 0x210c4b24abd8f9a 0x108422283e69087))) (q (q (w 0x1aac3e644218846 0x25be4dc896e957f 0x1bf42ef8ac19332 0xaa615480749587) (w 0x26f4464c99f1191 0x22664268898958b 0x9bc563c13900e9 0x2b2e4b489be9593)) (q (w 0x2b3615781950409 0x2b3e4b9899f127d 0x17b2568c36d00e9 0xeea569c76707b6) (w 0x267c4de4ad58272 0x91c56287b095af 0x2b6639687b2958b 0x2b6e3c486910f61)))))) (q (q (q (q (q (w 0x2b761f9878109ad 0x1f2a486c9931219 0xd941774adf8f36 0x112c3e54ae18eca) (w 0xacc1024ae3889a 0x4ec0ba4ae5832a 0x17a2573c5a90b66 0x19d43884ae98d46)) (q (w 0x224e4dc889295d7 0x68c576c6b10bd1 0x2bc62e085e695df 0x80a579c27500e9) (w 0x2a4c4bc4af58556 0x201c298859692f3 0xddc1bc80749527 0x2be653c89b495ef))) (q (q (w 0x1e7c2174afb8fc2 0x27f257fc79d15fb 0x4e45794b018eca 0x2c0e2af87e095e7) (w 0x249a568c36b15a1 0xe0c03a483d907a 0x212444b43818702 0x225e48f84269093)) (q (w 0x2a2a582c3f309b5 0x1d2c3e94a8b902a 0x2c2636286f2960f 0x2b32585c3db0bcd) (w 0x9e41014acd8642 0x2c3e24484d4961b 0x1f463e8873b0fa9 0x24f23eac77305f1)))) (q (q (q (w 0x2c464dd893d935e 0x2c4e36e82ab0e29 0x2c56394872f0fc1 0x1f8a58bc7950659) (w 0x17f23f1c7e50e46 0x71c4fb85b70ede 0x1fc1d047e58352 0x1bc0bd4b198102)) (q (w 0x18c438f417982f2 0x18820bdc7730d8a 0x1c7e1f98add0ea2 0x1f3c34c86a915f9) (w 0x4fc08d4afd8fa2 0x2c763c487b09637 0x2c7e1fc864907e9 0x2c8614e846b0df9))) (q (q (w 0x1f8a591c9b31061 0x109a592c6c50abe 0x1d2417c82f123a 0x1d248ec09704e2) (w 0xab403a4b278902 0x71c3104b298582 0x2cb615580749657 0x134252aca5511c5)) (q (w 0x186a597c5710936 0x1c32598c6d50b8a 0x2cd636b8b338d32 0x17b259bc5710b51) (w 0x2ce63b3819f07c2 0x1e7c1efc3df085d 0x17b259dc4bd0f3a 0x2cf62e083db0c82))))) (q (q (q (q (w 0x2cea545c3611515 0x67c1004b3b8e9a 0xd4c16e82ee967f 0x2d0e3b483231683) (w 0x2a45a2c5190239 0x25164e28944968f 0x2bf43e6844b15fd 0x18b40d981ec9693)) (q (w 0x2b6e3ad8ada9697 0x2d362eb872b0f61 0x7f25a7ca390735 0x2bec3d84b518c86) (w 0x2bee3c787fb0ee6 0x2d4e3bb81b305ed 0x1e041f986410c41 0x11942044b558b82))) (q (q (w 0x741f14b578c76 0x8042f485ed089a 0x95a5accb39033e 0x220a5adc35d0446) (w 0x3dc1cc8b5d9446 0x17b25afc30b0182 0x285c3e54b6187ba 0x2d8e3b0874b0b86)) (q (w 0x8a25b2c969110d 0x6bc17b4b6784e6 0x109c41b892296d3 0x248e19e839a906f) (w 0x1c5a5b5c6510e2d 0x55c07e4b6d857a 0x2dc632185e896df 0x13bc5b9c03901f9)))) (q (q (q (w 0x2dde1de84a896eb 0x12a25bcc15716e5 0xf1455d4b7b878a 0x2dee2758b7a96fb) (w 0x176c5bfc7310959 0x16dc34385d69703 0x2e162998b7a9707 0x2e1e276816301ed)) (q (w 0x2e261e286350bbd 0x2a9c49c89c51349 0x16dc2458775095a 0x2a9e2db85d4934b) (w 0x24ea5c5c96f1161 0x5541ce493b94ae 0x2486490842694af 0x295a5c6c79b13fd))) (q (q (w 0x3741854b8f867e 0x2e4e23285969723 0x165a511ca231165 0x18fc2f44b959512) (w 0x67419082ee972f 0x22ce4d788b29733 0xc2a5cdca2303e9 0x1d0c0538a2904f2)) (q (w 0x82c5094a298e9e 0x2d7e0e38b5e973b 0x1b449689b110bd 0x211642288b4973f) (w 0xfac45ac5b70bf5 0x2186430806c9743 0x220a426c84d1111 0x1a0c3d84883935e))))))) (q (q (q (q (q (q (w 0x221a5d1c75b1113 0x13c45bc48879596 0x2e9e1af82ee974b 0x25ca5d4c4f11725) (w 0x55c2cb497395ae 0x2eae4b985d495af 0x1d2469c8d300d9 0x18025d6c2b5054a)) (q (w 0x1de417c4baf87d6 0x2a0c37e4bb1819a 0x12aa5dac7b11767 0x1d743db8bb79622) (w 0x2eee2ac84da9773 0x2a9a5dec7350955 0x6a41854aa7878a 0x324062885a977f))) (q (q (w 0x2e663b48b989783 0x2ec25e1c72d0955 0xb441cc8a2d945a 0x14c42554bc58622) (w 0x16fc5094bc78eba 0x2b3c2ea4bc98b7a 0x122c27083c5095a 0x1edc4b985d69797)) (q (w 0x2f363ad872f0e66 0x18925e7c9650b2d 0x105c26d4bd18ea2 0x9e45634bd389aa) (w 0x151c28f4ac78616 0x2d2c5c585d697ab 0xe8a5c5c5b70c5a 0x109a5ebc0fb16ba)))) (q (q (q (w 0x14e43d94927924e 0x13a5edc78f17b3 0x2f7604880190202 0x24400c81010099) (w 0x164c42189488203 0x210e0668157098e 0x3e2429c9ad10a5 0x3042644949818a)) (q (w 0x2f86025820297bf 0x24125f1c0cd01f1 0x20b40024905935a 0x1ff43f0482d9362) (w 0x26ec3d74be58f12 0x1b64322861c97cf 0x2caa5f4c7390e7a 0x80a595c7390e7a))) (q (q (w 0x2fb615f8beb8092 0x2fbe3b0819f0bd1 0x1fda5f8c671044d 0x10c59f4bf38db2) (w 0x155c2148552967f 0x155e32585e68aa7 0x13225fac4650df9 0x1c9c2554bf78916)) (q (w 0x17c439e85ea97f3 0x1ecc39684a68bd7 0x250456587b88be3 0x2b2e39c87f69283) (w 0x2fee1c2838700e9 0x1d2154c2bb0551 0x106a5fec37306e2 0x13425ffc44b088e))))) (q (q (q (q (w 0x154a600c5150a26 0x199c217417182e2 0x1c5438b84511807 0x301e24584aa980b) (w 0xeea604c3f309a1 0x1b6438a4c0b864a 0x1e243f04c0d8c8a 0x30463568712981f)) (q (w 0x1362432c99310c9 0x1eca4c9c78107e6 0x1d1c26c4c138f12 0x1b1430144d389a6) (w 0x271450544d98366 0x1c4037838e9417 0x305e3c08a70982b 0x175260cc6bf0c49))) (q (q (w 0x15945484c1b878a 0x238c1964c1d8ad2 0x17aa60fc9c5040e 0x11443894c218d4e) (w 0x2edc3d94c23888e 0x309e00f824e984b 0x30a6228845304a9 0x20f6213883d1181)) (q (w 0x1b4448f89b31321 0xa9c03a491f884e 0x271452842a78572 0x11f427b85a894a3) (w 0x25c5644c2b8aee 0x238e4e288e29593 0x2a42476c8ff11d9 0x1bcc37e86c30536)))) (q (q (q (w 0x30be0d981f0985b 0x7ea618c3c5080d 0x20c40024c33807a 0x109c54789549063) (w 0x17ba61ac56b151f 0x27261bc7450e72 0x2c8c43b4c39803e 0x21940364b23800a)) (q (w 0x122c06684c690cb 0x1e041f9861a9877 0x30fe5e187b2987b 0x1b14620c5b70bf9) (w 0x2fc613b8bf09887 0x2cf2622c273039d 0x1da45224b3d8ece 0x1f5616887d4948b))) (q (q (w 0x2d6a59ac8111669 0x125c5ea4b5b8d42 0x2fb63288bec97ab 0x2c92503c777140d) (w 0x1e0438f4b259002 0x2c864068b208e3f 0x30ea5c4c75f1711 0x18b45194c3b89c6)) (q (w 0x311e19e8a2e9467 0x2de25e5c75f1795 0x1d7c5c04b7989d6 0x26963af89a49703) (w 0x12510c3431441 0x20e4002483b9076 0x20e641f8016800b 0x5a41fc847002d)))))) (q (q (q (q (q (w 0x212c00b48419082 0x211e431806c802f 0x1b2425c85f00d9 0x21bc044406d90ce) (w 0x218e436808890bf 0x292044c86b0111 0x21c4052486790e6 0x29643a80a490d7)) (q (w 0x60209ac89b0269 0x22840c0486d913e 0x21c644e818090df 0x9a20c0c8a30301) (w 0x23341344873919e 0x9a6468826890eb 0x110a213c925084d 0x24a4221489b9256))) (q (q (w 0x124e49b84928887 0x1992288c9510a21 0x262c332489d9312 0x22864c78664913f) (w 0x1992451c9870cc9 0x269c39b4665931a 0x233e4d48736919b 0x21aa39bc9ab0e6d)) (q (w 0x2714438486b938a 0x21d64e2887490e3 0x228a288c9c50a21 0x267c48c48a3938a) (w 0x24664cf897e91a3 0x218a492c99f1339 0x267c4374863933e 0x21ce4cf887290df)))) (q (q (q (w 0x227a44dc99f1135 0x25a44a6489f933e 0x20fe4b4883e9253 0x219a42fc96910bd) (w 0x26e4472486792d2 0x20e64dc883891cb 0x2272436c9b910d9 0x26e4466489d9372)) (q (w 0x245e4d78916919b 0x233a420c9af1081 0x23fc46548cf935e 0x22e647f88b89197) (w 0x29200bc8ff002d 0x23fc09a40a591fe 0x23fe4d88906826b 0x212a483c9b112a5))) (q (q (w 0x26cc42c484b9362 0x240e4d9890290b3 0x225a418c9b31061 0x26b448548979366) (w 0x21e64d688789217 0x2612454c9ad1151 0x26b4249492b935a 0x243e4ae890e8927)) (q (w 0x24ca49bc95d12b5 0x2574002493392ba 0x1b64ae806c800b 0x2152213c95d084d) (w 0x23c442e485591e2 0x21f6478887c90bb 0x22b2447c8f1111d 0x23c446048ad91e2))))) (q (q (q (q (w 0x20ee478883a9183 0x30ea478c79f17a9 0xb44623494d8ef2 0x2484347819292a3) (w 0x64e4168833114a 0x187e30f87450c45 0x2942416c7670bdd 0x1d9c50248a58b76)) (q (w 0x11c240809c92a7 0x2576172800892b7 0x25a63b385c30ead 0x134c26a878107ed) (w 0x4642b8851e92ff 0x1eac28f49858f56 0x1b7c2e28672930f 0x257e434895e9313))) (q (q (w 0x262e24188170e2d 0x263614486791521 0x82417b87230659 0xbda4c7c2d1035e) (w 0x6340fa499d8ee6 0x164233885e933f 0xb1e03782c6934f 0x82c17b872510d9)) (q (w 0xb445e081ab030a 0xd44ed89e3131e 0x3dc07e802f0072 0x23dc51588e31106) (w 0x26a61ce88f311ea 0x26a24d5cb5d01f9 0xd244ec49ad82aa 0x11341f149af867e)))) (q (q (q (w 0x274a4d8c5ed0bd2 0x1f824d9c30f0622 0x27fc4dcc7730f2a 0x27fa4e2c5590aee) (w 0x134c40980c10faa 0x27dc1f989c50b5a 0x27a44fe89ed13de 0x13b427184ef12a2)) (q (w 0xe8c4798a791456 0x1bf24e9c28b02aa 0x1d7c5c149d98526 0x29241f849db831a) (w 0x6ac0c281f093c7 0x6bc14081f2940b 0x220c5e74b839782 0x24a42644bd588ca))) (q (q (w 0xf1c2544c3b91be 0x3e446b87d4988f 0x1d7c3438a329893 0x6ac5e04c4b8d8a) (w 0x238c17b898f189b 0xd401782d11456 0x3146104885a989f 0x49c0d580591441)) (q (w 0x238c44982f7131e 0xb4443f88811456 0x2fe638c8bf898a7 0x3dc4f78c4f0a66) (w 0x286444184f701fa 0x23cc47a88f713da 0x5544d6839b178a 0x13744d7828b13ca)))))))) (q (q (q (q (q (q (q (w 0xe462449ad8626 0x7d445c89ce935f 0xe42d7863b138a 0xc4c28289e90a12) (w 0x315e2ac859298ab 0x20e2626c1af1899 0x1741e380330316 0x1e7c35a842e9073)) (q (w 0x31663e787d10f3a 0x27ce4f98c4d1339 0x14cc6268bf905ed 0x3dc017803513e6) (w 0x2b744f449f381fa 0x2ac05389ed13ee 0x220c5d88b5316ea 0x2447988f71456))) (q (q (w 0x27941688155171e 0x2fe64d989eb13aa 0x27bc26d853318ad 0x27a43c084f707e6) (w 0x2ac05389ed13ee 0x259c5d88b5316ea 0x23dc47d8a2b1106 0x5545c7800911e6)) (q (w 0x27ac4ea89e505a2 0x2fe64d98bf909ba 0xc4c3ea8c4d05ed 0x7b262bc77305a2) (w 0x2de262dcb53152a 0x55c29984ed17aa 0x317653c87de97ab 0x2d4a491c28b1245)))) (q (q (q (w 0x239447a4c5f9456 0xa2c19e839b065e 0x318e3a884d098c3 0x86a632c3f30c36) (w 0x134a002c005117e 0x30c2633c55907d2 0x117c5484c318c72 0x31ae3438b8898d3)) (q (w 0x72c1368273049d 0x18dc37a86bf0c4a 0x27e44fa83f30532 0x1ac44f689f713d2) (w 0x2d4c5ba86750d56 0x220c49287d31762 0x1d243a7801f1456 0x23cc47b88f90ea6))) (q (q (w 0x6840aa8b8f15c2 0x27ac4d9836517f2 0xbc41c8832713aa 0x27f43b289e505a2) (w 0x31b6105832c97f3 0xd46278bc10e46 0xb445c380fd005e 0x238c19e8a2b131e)) (q (w 0x134a4c7c4ed02c6 0xfcc06089ef138a 0x274c4d480f7131e 0x27b44fb89ad02aa) (w 0x29e44418bb116a6 0x248c47988f71456 0x26cc5fc89dd067a 0x279416889d513d6))))) (q (q (q (q (w 0xbdc53387de931f 0x26a63b981af0d92 0x7d24d6c48f0955 0xf4462b80350536) (w 0x26ce18986370bbe 0x1624189815713e5 0x16412349c589da 0x14cc2c949d3851a)) (q (w 0x123c062886a93e7 0x7c601781f090d7 0x2fe610585bf10e1 0x148c2b1858b1859) (w 0x1cc44e484ab0fc2 0x177c2eb88db0796 0x26a427687731366 0x1d7c16883130f2a))) (q (q (w 0x25b449c88af0c6e 0xd45e049b3932e 0xc4c07e80f7185b 0x61c0c78c2c98df) (w 0x26cc616c0fd01ee 0x1e544d484ed10fe 0x31c60ab82d10626 0x1e041f98bd109b5)) (q (w 0x3040d485590d7e 0x1f843ef89ed13ee 0x2ec45a987d505ee 0x27a46388a2b14f2) (w 0x19d435889f517aa 0x20844f7831305a2 0x1e543b9881f13f2 0x27744f3881513fe)))) (q (q (q (w 0x158c2358a9097a3 0x15744e487df0d86 0x14dc2c9859711b6 0x21fc49c8961138a) (w 0xc4c4d484ed0ee6 0x2c124e2c53302ae 0x27b44fb80c10ab2 0x2ec45a987d50fc2)) (q (w 0x27a44e28a2b14f2 0x1f4c3a6874317aa 0x27bc18982d117a2 0x1dcc40f89f91042) (w 0x1d9440a89ff0f2a 0x27a25e8c9e706c2 0x189c31d861b07e6 0x16346374c718f02))) (q (q (w 0x7d437e81ab005e 0x27dc2e08c7103da 0x157c35f86c513da 0x1dcc18987e10fbe) (w 0x31c64cb88af10fe 0x31ce01c863b03e9 0x27dc0d48b5513d2 0x2ec45a982f713da)) (q (w 0x27d463889cf11c2 0x26a427687731366 0x22bc16883130f2a 0x1f842c686fc9367) (w 0x236c62489c903c6 0x31bc0b08c571782 0x1dcc4d9818b030a 0xc4c3ca89a909da)))))) (q (q (q (q (q (w 0x265c43f828f05a2 0xf3442084429367 0x249c22f852f00be 0x32462b8869005e) (w 0x284a02fc3130faa 0x2214431805b00ae 0xd40b0846b01fa 0x62c02f4057851e)) (q (w 0x314276805718ae 0x157436183130faa 0xbdc3f087df0356 0x1dcc4d98a2b14f2) (w 0xb4418987951352 0x3dc62780fc80af 0x55c29989c518a6 0x1dcc18982d10686))) (q (q (w 0x3f202dc4ed0f2a 0x2a4202fc03502c2 0x27a21e6c55d0ac6 0xbc4f18b5516ae) (w 0x27b44fb80c90352 0x2d4c3ea82f718ae 0x1f844e788e11762 0x1e544d48773079a)) (q (w 0x244c02f82d10626 0x1352431c31310fe 0x6a42ac8b550a12 0x1f844f689f70182) (w 0x2ec45a987d505ee 0x1d0c4318a2b14f2 0x1a343e989f50e9a 0x15c33a86870cf6)))) (q (q (q (w 0xb443b2836117a2 0x1dcc40f89f90626 0x13b440a89ff0f2a 0x27544f3882113de) (w 0x1d9462c405793d6 0x16c4ee868d86c6 0x236c5d8405b8fae 0x1f8427b89c913da)) (q (w 0x16cc0c6855918aa 0x1abc22489f50b5e 0x1f443ce879f085e 0xb443b283610f9e) (w 0x27bc3ca87730626 0x1a344ee828f00b6 0x1f4202dc9eb13aa 0x1f3a346c3630d56))) (q (q (w 0x10bc3cf88638eca 0xd843e886990d52 0x27d202dc05b13f2 0xd8443148858ec2) (w 0x15c02d8b8d10c7 0x15e4f2898f13ce 0x16e31c83c51701 0x18b44c7c5b70c01)) (q (w 0xfba4d9c7770366 0x27f24e2c8471216 0x1b143ef405780ae 0x1dc45814b578ede) (w 0x2f4636188969607 0x313e233845b0799 0x1e541cd89c316ad 0x1a1c2328ac298a7))))) (q (q (q (q (w 0x298c2624ac3851e 0x9ec0e54c558fba 0x17045aa8c718c36 0x14cc2544c7587e6) (w 0x31e63ca8b5698ef 0x1d5a63dc2790399 0x14cc25540b18162 0x2b0437a4c7d89da)) (q (w 0x320650c84a898ff 0x38a641c94510fd 0x38e1858141014e 0x3e2642c6670dc5) (w 0x7cc0d4830b0182 0x6342eb4c8785b6 0x322e3ca8b029913 0x2dea646c7710fc1))) (q (q (w 0x176a647c8811432 0x25bc48a4c9192ee 0x325620385db1927 0x323e2998c8f16f1) (w 0x325e237882f1259 0x32664798a790fc5 0x219a02dc4ef00b5 0x215a433c10f0186)) (q (w 0x43c4184c9b905e 0x9641358228993b 0x17bc217844f04ae 0x1f4c3a5879d0f3e) (w 0x1d941b281a30d62 0x327e40989ee84d7 0xc544914ca193fe 0x249c06588689947)))) (q (q (q (w 0x5544e9806101ee 0xc5424d89ed09c6 0x14cc5104ca58a16 0x204c0aa8ca793de) (w 0x314c0fa89ff006a 0x1d5c2e089f70c62 0x82c104820f194a 0x1a741238243085e)) (q (w 0x1d9433a87bb0d5e 0x2314449833d062a 0x23dc459888311ea 0x10ba652c2991946) (w 0x1e743cf85e707ae 0x1d9465287d30e96 0x23dc4598c7313d2 0x329618a82991946))) (q (q (w 0x14ac29e82091521 0x12a419680cb006a 0x138c32c80f701fa 0x127424f89ed085e) (w 0x6941de83d70012 0xb6c2f485e70eae 0x329a654c7210e36 0xd40d881ad1026)) (q (w 0x314c0fa81ed13fe 0x224c19e83150c62 0x328c47b88b311ea 0x27b2653c1550532) (w 0x24256849d09c6 0x32a40d283bd0912 0x17042f485e70eae 0x1f1c0aa8ca713ee))))))) (q (q (q (q (q (q (w 0xb6c3b28ca50f7e 0x286447988e3067a 0x31cc4f4888311ea 0xa6465188f71166) (w 0x314c4fb47bf862a 0x1dfc3c189ff194b 0x190465389f69953 0x22cc63989e90f7e)) (q (w 0xcf46548ca311ee 0x9123dfc3150532 0x2ac0044245840e 0x17a401387bb0eae) (w 0xb6c3b285c10bda 0x21a4061883a994f 0x1b1c360850b124e 0x1bf437a842f08be))) (q (q (w 0x1abc34e8b21170e 0x204c3e989ef0cea 0x18c462989ff171a 0x220c3b28ca713ee) (w 0x328c47c892511ee 0xc5414c833d1952 0x1efc0c581850306 0x31da590c9eb13aa)) (q (w 0x27fc40989ef09da 0x17041de89f718a6 0x2c843e385e90bd6 0x286419e83150eca) (w 0x60c14c8ca311ea 0x2c864f589d50f7e 0x31de3ce869d0fa5 0x21d2653c5ab13dd)))) (q (q (q (w 0x28840ea82090d8e 0x13b402f853301fa 0x314c4ff881313de 0x2dd44f4864113ee) (w 0x1efc0c28b2102aa 0x23d447b88931106 0x277419e8ca311e6 0xc544f289eb04d6)) (q (w 0x1bd20eac29913aa 0x1b1463c826b94fe 0x42c2ac851e8f7f 0x31f409285930912) (w 0x2a4243ac4ed0a66 0x12b401a80cb0796 0x27b427180fd01ee 0x142c3af84890936))) (q (q (w 0x86c16c832c9643 0xf2c49388c11076 0x175c2ea8187031e 0x1b2459087570b6a) (w 0x204c4ff87950d86 0x10bc285887513de 0x19d435086b50dea 0x8ac31b875f0fa6)) (q (w 0x286444988f311c6 0x23dc44188f512de 0x23ec4b388f9124a 0xc5419f81550746) (w 0x1dc44f64b218532 0x1afc1f987df1957 0xb2a656c61d0c42 0x60c1288257011a))))) (q (q (q (q (w 0x6a40e481ed0452 0x27b42ac8c8c811b 0xb2e20a83f30b56 0x15644f684f709a1) (w 0x1afc3ef87e30ee2 0x23465682cb0c4a 0x20a42178473194a 0x1e743cf8b8d0f76)) (q (w 0x1d2c3a687870f36 0x22cc5ba89e91642 0x23cc47b8a791106 0xcfc0aa8ca90746) (w 0x1d944f289eb06ca 0x275418a839105b6 0x27d431b82990dd2 0x219c036408d83aa))) (q (q (w 0x70445388ab1062 0x1ccc39885b707a2 0x1bf403e820b0412 0x90c2eb85df03da) (w 0x25bc4598925048e 0x23dc47c88fb118a 0x328c343818d11ea 0x18dc04689dd067a)) (q (w 0xa640ea89f50ebe 0xc544f089e513d6 0x116422b408d93aa 0x165c0eac053077a) (w 0x28644b381270952 0x2e3c47a88fb1126 0x1e7c217833f0a66 0xd9435587d30f3a)))) (q (q (q (w 0x13b40b1876513ca 0x35443e89348597 0x434087806108de 0x17c09281270b2e) (w 0xc542998b79170e 0x322c19e84ed02c6 0x29e4449888312ce 0x23cc47a88f711f6)) (q (w 0x27fc16589dd1946 0x27e440e881113de 0x27544f58315011a 0x16d42eb408d93ca) (w 0x1e144b1875712de 0xdcc2ac85850b26 0x1a8435a842f0a3e 0x60c4f787d30cea))) (q (q (w 0x2a405581a313ea 0xc5c17780250012 0xb2e16d83610eca 0xecc5fe8067147d) (w 0x28a4185842f0392 0x1d0c3ce879f0f76 0x14cc3af86370596 0x244fa80a702ae)) (q (w 0x207c4fc88150346 0x1d9418b82ef004a 0x27bc27682db06c2 0x17943ab42cb9042) (w 0xb6c05f80ab034e 0x1b145404585804a 0x27dc2af85ab8c62 0x1db43c2878313da)))))) (q (q (q (q (q (w 0xbbc3e986750b0a 0x2774147876505b6 0x179c1eb89e88b0b 0x179a2f2c6270c76) (w 0x22da433c3d70c82 0x11940f7859712ce 0x179443389e90072 0x28a40d3830b0352)) (q (w 0x2fc0ab8533014e 0x1e743cf87bb085e 0xa3c2c2874b0e86 0x1e5427682cb13ba) (w 0x27bc4fc8183004a 0x208440f82ef13fe 0x279c1b08317102a 0x27944ea89eb011a))) (q (q (w 0x2364f082db0eca 0x16b42d784110c35 0x1dc43ef89ef0d7e 0x272165c7951916) (w 0x78c22c824700a6 0x1afc16286f50df2 0x27fc3fb838517f6 0x138c07e802b0596)) (q (w 0x1d5c24d851b13da 0x277437485c10c82 0x23144798a791952 0x27a447c892511ea) (w 0xe8c47b888316ea 0x78e4f383150532 0x27b44f784e313e5 0x1fdc2ac857d0ae6)))) (q (q (q (w 0x314c37a89ff0d7e 0x10bc0f189f70c62 0x1f2c33a86af0d3a 0x259c47c89251952) (w 0x55418a83a311f6 0x279c14c87cf0676 0x229c295889683c7 0x83c2db81c11442)) (q (w 0x7b413380610416 0x274c12382430bae 0x1d7c31b818d0dea 0x22cc49281e313ea) (w 0x23e444988c512de 0x5541d188f511ee 0x279c4ee83150532 0xcec1b083650cea))) (q (q (w 0xb6c3b287cf0f96 0x327445341e393c2 0x5439981c118c2 0x175c0f6820b0412) (w 0x22cc12382430bbe 0x23d447b88c512de 0xc5419e87bf1246 0x7060c68637051e)) (q (w 0xc5c1778025034d 0x27d43af81c113ce 0x316433a86af13ba 0x278416d87650fa2) (w 0x1e7c2178b8d0f0e 0x279404681e30f3a 0x177a0e0c9eb13aa 0x63437e824703aa))))) (q (q (q (q (w 0x27d43af86370d0e 0x24945ba89e910ce 0x23e4462896f1106 0x2e3c4fb88f511ee) (w 0xc5414c8c5302aa 0xd943e089e713ba 0x10bc0e0833b06c2 0x1d2c3ce879f171a)) (q (w 0x27944ea89eb03c6 0x3da0e0c08d0eca 0x137441d88690186 0x83c23e85b3124e) (w 0x18402e820b0412 0x91c12189d313de 0x1d7c0c6850b10ea 0x1a6435489f5085e))) (q (q (w 0xcec3e586750d46 0x30e5ba89e915fa 0x27ba0eac3d70aad 0x15643938a3518fa) (w 0x1b6c16187e30fbe 0x1c3438b89f70d7e 0x78e3af86270c5a 0x27ba165c6451959)) (q (w 0x156429985578b5e 0x6c40d687e11442 0xd416589f70ede 0x78c0f681f50352) (w 0x11d40ea89f5031a 0x1e7c5c687c1085e 0x1d2c3a187870f3a 0x259c5ba89e90186)))) (q (q (q (w 0x231450c88831166 0x23dc47d8a791126 0x5541d188f311ea 0x279c4ee83150516) (w 0x2bf419d836106ca 0x1d9404681c113f2 0x2364f289d513d6 0x30e36186770de9)) (q (w 0x70624685230955 0x78e33b85b90bad 0xb2e2ca86ed0fc5 0x1616362876f0fb9) (w 0x2ca202bc0570119 0x15c4fe408d86e6 0x17960d48c1880af 0x17ba02bc05713ad))) (q (q (w 0xf2c44b47bb960e 0x1f7a3dfc1e30bbe 0x248e3ca88758d92 0x1bf437a845f17a1) (w 0x2a062b187e093e7 0x4b43f04b078f2a 0x1e5409987e0825b 0x2c8e59180d49643)) (q (w 0x14425c3c48b091e 0x2f4624685230aba 0x1436246850d0955 0x306635887610fa5) (w 0x31863c0864118e9 0x144263ac50d0ad5 0x1234088852b0a1a 0x12ac21d84ac991b))))))))) (q (q (q (q (q (q (q (q (w 0xf4a64ec8970877 0x20ec48082d7114a 0x12a2452c927105e 0x164a651c4350866) (w 0x5741ce45238a46 0x11ac4304ca5867e 0x14224f9c6fd13e6 0x32a626d84d507e6)) (q (w 0x3f2656c15b0b2d 0xbba657c03502be 0x175a658c2db062e 0x11f42d74cb3830e) (w 0x32de0d485fc996b 0x3f265cc6af085d 0x1f2a65dc03502a6 0xe7265ec7610d46))) (q (q (w 0x1afc61e4cbf82c6 0x330e2ac87e09983 0x1bf41338b9f08d9 0x123c2564cc58dea) (w 0x19dc2e989271076 0x1a1444b46778d0a 0x15ba3dfc1e30f7e 0x7d2480c901120e)) (q (w 0x2942663c02f031e 0x313417c4cc985ae 0x6ac0f64ccb85ee 0x2341dd4ccd830a) (w 0x2c12667c317011b 0x126c3ab4b058f02 0x334e27b85ac99a3 0x33562e086410bd1)))) (q (q (q (w 0x32ca66bcb770bdd 0x24b42364cb38b76 0x336e34487ae99b3 0x1b0c3ef4cdd8a76) (w 0x338636687de99bf 0xa82671c48d094d 0x63c5c042a191aa 0x33964b78a1907a2)) (q (w 0x1da45d3c1a3174d 0x33a6143839a99cf 0x334a43ac8751521 0xfa426d4cd38aee) (w 0x16ec4194ceb8182 0x1e8c3fb4ced9242 0x32417c4cef8dae 0xb445b44cf185a2))) (q (q (w 0x33ce130891e96d3 0x294a67ac12b01f1 0x7b267bc78f068e 0x233267cc26704c2) (w 0x1b4267dc2d70b76 0x33fe45d8cfd9322 0x340609581330b25 0x340e1dd82b515ed)) (q (w 0x129a682c5c11489 0x12a2683c9bb127a 0x2a42684c9bb127a 0x1cfc2f34d0b80c2) (w 0x343e51b87b29a1b 0x344624f82df0ead 0xb445a98a6718f1 0x1d742988a3a9a27))))) (q (q (q (q (w 0x34562768bc69477 0x25c45bfcb7f0ba9 0x245c4dd4d17927a 0x11940ab8a929a33) (w 0x5240924d1b89de 0x5845494d1d821a 0x301a68fc4ed08d6 0x26dc68d4c0789c6)) (q (w 0x29b268dc75d19ee 0x234449f4a6d8532 0x348e68487ae9a43 0x34963ae84ed0a62) (w 0x2b7255dc4e31575 0x2e9a693c0dd093a 0x237a54bc1a3152e 0xd7c6814ba79252))) (q (q (w 0x1a2c1478bb49a07 0xc540aa8b74976b 0x223e44789269a53 0x34ae2ea8731094d) (w 0x3082696c3c50c72 0x24ec07c4c218346 0x3222698c4ad1a5f 0xd7c1dd4d338d22)) (q (w 0xa345e04d35856e 0x14fc6848cf69a6f 0x24f45bd4d398eba 0x14c43ae87b31376) (w 0x1dc42af87dc9a77 0x287c4de87b09a7b 0x350669986911a7f 0x1bd26a1c88312c9)))) (q (q (q (w 0x351e58e8d459506 0xae615c847b1821 0x24a45a987350989 0x18044c1898111c2) (w 0x30463bb81b3061e 0x1cc45a98ba70989 0x1ddc3198c110e66 0x22bc3908c5e9823)) (q (w 0x2d2e0c68b4b1716 0x352616982d51061 0x63414786871715 0x32c063885a9717) (w 0x353617180089a97 0xc6e16d831b0615 0x3f26a7c72f0fbd 0x2bc0734d51805e))) (q (q (w 0x152423b85b29aa7 0xf9601383e49aab 0x246446e4d57897a 0x6cc5a986031ab3) (w 0x357623e84249ab7 0x31f209bc13701c1 0x29241f64d5f8e62 0x35863938c7c9493)) (q (w 0x17f42fd81b11491 0xfb448589209493 0x359623686f69ac7 0x65416e835905dd) (w 0x17ec37584049acf 0x24e449f8a3111a2 0x1dd41f58bcb1576 0xf143af85b709de)))))) (q (q (q (q (q (w 0x32fe4028cbe9ad3 0x2532596c2bf1659 0x177a5d3cbb1174e 0xf1431c8b7b159e) (w 0x24241f64b7b8ebe 0x122c24786011062 0x28ac17b4d6b8e4e 0xe7c51c87b09adb)) (q (w 0x33da6b7c2930d16 0x2ede3ae853f176e 0xe7c37e892511f1 0x35ce0a8839c9ae3) (w 0x32f2574c64d15d1 0x2e6c1d14d75971a 0x3042ac897e9737 0x35e62e086209aef))) (q (q (w 0x31ca6bdc69d1971 0xe626bec3150532 0x24a44c04d7f91ee 0x2d243a585e69b03) (w 0x30425a4c6a30f9a 0x55c07b4c1187d6 0x36161b08b989b07 0x361e2638c8301ed)) (q (w 0x3da6c4c79f0f9d 0x5542558d8b9276 0x25dc45c8c729b1b 0x364656784a69b1f) (w 0x251a6c9ca4111bd 0x12ac2628d959432 0x235c07c4d978916 0x1e743e64d9985f6)))) (q (q (q (w 0x367615d83ba9b37 0x34f2584c8011611 0x24a44e484c50e5a 0x26062fd898112fa) (w 0x1aa42a78d89085d 0x17ea55ecabd0d32 0x58c53b497992f2 0x362650c84aa94ef)) (q (w 0xf8a6cfc6870de9 0x1c9c6654da18052 0x1cb45814da38e6a 0x9c43734da5898e) (w 0x34f26d3c7170e1a 0x28c42fd4da99532 0x36b639885dc9b57 0x139c5d88735098d))) (q (q (w 0x11ac63444c7819a 0x1f763c987dc98d3 0x17526d7c5c50ead 0x1e4c5484db18782) (w 0x1f8c3c883cc9b67 0xe826dac6c516ae 0x122c2624db78512 0x36ce3c88db29b73)) (q (w 0x179a5dfc2cf177d 0x29943f14da19b42 0x2b82532c30b0182 0x27246d24dbb832a) (w 0x369646f88db1252 0x1bb463487910fbd 0x2d5c39585fa9b7b 0x370622583e69b7f))))) (q (q (q (q (w 0x50c6e1c0a701c1 0x32c26e2c4d709a2 0x6840044dc786be 0x1dc43628ba09b93) (w 0x310e3148c429743 0x18a43b786c51169 0x2d5c53a8602916b 0x373636281b11b97)) (q (w 0x102a6c4cd8912c5 0x55c5234d219a42 0x11943178b08948f 0x6401282009b9f) (w 0xe745ae80fa9ba3 0x375633e8a909ba7 0x2a42543ca870f65 0x1ec26ebc6c90d86))) (q (q (w 0xa244c68a910f16 0x37663fd8b1c931b 0x24fa5d9cbb30f71 0x1b146e54ddb9232) (w 0x37762e081ce9b97 0x324e2ea8c930809 0x377e5ab86c504d5 0x25fa135c26b0fbd)) (q (w 0x61c5094de18182 0x2a642c94de38cfa 0x1cd42644a998fc2 0x379e13c81ca9bcb) (w 0x164a6f4cd4910c1 0x58c6f5c4ed0a62 0x368e1898da29bdb 0x12746f7c14101c1)))) (q (q (q (w 0x37c62bb84d109a6 0x246417d87330c01 0x1ddc4a7894b11c2 0xbec6ac86009297) (w 0x252c26487350e62 0x1ddc06684e907d6 0x3041f484d69297 0x28ac51882fb0c02)) (q (w 0x50e0a180e09be7 0x216a6fac9450995 0x345242dc1af0356 0x2864298880b15b2) (w 0x25cc58e4ad9946e 0x37e63148dde9bef 0x1eda6fdc14701f9 0x28dc50c84a70e5a))) (q (q (w 0x37fe39587b69bfb 0x17f2700c4590e29 0x380e5a981b30e66 0x1b643bd81450fed) (w 0x2c2e3b38b0a9c0b 0x381e2bb88170fed 0x2c9e6068e05164d 0x2af2606c7611691)) (q (w 0x23fc4964abd8ec6 0x1b542e2861c91ff 0xaf419081fc9c13 0x1b542e28c3c9c17) (w 0x93c34d82289c1b 0x18fc6824e0f84b2 0x38463b085e69a0b 0x385631f8e138b82))))))) (q (q (q (q (q (q (w 0x385e130825f0bf9 0x7fa508c7631421 0x1b142fe4e198352 0x33b62dc8cec9c37) (w 0x149e293855d0b25 0x1ec270ec7310ba9 0x1eba70fc78b0cfa 0x2a428f4e219786)) (q (w 0xd0c1974e23893e 0x1e943be8cd09c4b 0xe427880fc99a3 0x19241f986229c4f) (w 0x1a6421746238f02 0x314a715c6a91c53 0x152c6ab4c539006 0x355e24a84f30ec6))) (q (q (w 0x2604395873118a9 0xfac3b884e50abe 0x28644b78b8089cb 0x31560cf80089303) (w 0x2f625c8c2e31721 0x14e45434bd98f12 0x7f404982009c5b 0x38c629f8c069c5f)) (q (w 0x26d2719c01d07cd 0x1dbc3628b1d18ba 0x211a71bc7891c6b 0x27b210ac921042a) (w 0x1dfc3c289ff0abe 0x31a437688a29c73 0x38f602482049c77 0x38fe2db86290bf9)))) (q (q (q (w 0x38fa720c2d105fd 0x390e36289b51462 0x3d2421c5331085 0x1dbc7214887910e) (w 0x39045338b029c87 0x33da722c771019a 0x391e51b8cf78eba 0x310a724ca19180d)) (q (w 0x36242c94e4b8ede 0x16dc31485d69b13 0x1dcc54088609c9b 0x1d6c3418e4c9503) (w 0x39463488bb89c9f 0x249a729c275044d 0x27245924e558d1e 0x1b143b88e3f12fa))) (q (q (w 0x1a0c6fb8e4e964b 0x1b140d48a649bef 0x122c3ba855f164a 0x2c9635f861e94cb) (w 0x107c72bc44d07cd 0x30963ae8c249cb3 0x1f3a72dc34b15b5 0x14fc6124e5d8a42)) (q (w 0x14fc4a084aa9cbf 0x2b042eb49418eba 0x37de3ad8df69583 0x1812421c48b1085) (w 0x1bac69e4e619462 0x25944e487af0b1e 0x1d742af87891376 0x37e2375c4df0a62))))) (q (q (q (q (w 0x362269ec7890d06 0x8126c4c15d0a66 0x1f7a6fcc043033e 0x6f2731c76f0d9e) (w 0x228c454860502fe 0x2a44423867d0d96 0x16dc3b78a310f12 0x399654187ae9147)) (q (w 0x399e22c802b083d 0xc2a734c68b1639 0xf7420f4e6b838e 0x1e3c5dc4e6d8086) (w 0x1ee438d87b49cdf 0x7f400d82028f6b 0x1a0c69f8e4e8f73 0x18046c084c89a7f))) (q (q (w 0x36063ba872b0e5a 0xb260fe8e2f0591 0x14e42cb89b70f69 0x25cc3da49b782ae) (w 0x286451b85f09ce3 0x39ce18384da8be3 0x1d6c2988e71154d 0x2a9e3af8aa69ce3)) (q (w 0x26ec49e89711a55 0x6245094d2b8f6e 0x119440389b69ceb 0x11946b849b789e2) (w 0x25d26b8c80d02c6 0x15443e54e779252 0x1b8c215842d0cce 0x39e63cd87f704fa)))) (q (q (q (w 0x2ee268dc8071a35 0x39f62458e7b8a7e 0x136a73fc02707c5 0x286455d4e81828a) (w 0x5041854e8392f6 0x16dc74186009d0b 0xfac1e2875f0c56 0xf143af85da9d07)) (q (w 0xf041e48a129d0f 0x18ac2db8bae8793 0x127406e84da975f 0x3a2e2ac8a989d13) (w 0x1eda746c3bd0bd9 0x28dc3da4e8f946e 0x263e315898e9d23 0x2e12749caf918f1))) (q (q (w 0x2ad60ab8533156a 0x8142f6826d1bb9 0x377600c8dd1004e 0x18bc362880109c9) (w 0xaec01e82049d2b 0x348669084a69d2f 0x12f401380a70011 0x38bc02782009d33)) (q (w 0x25f44e48c788403 0x3a7634e87cc9d37 0x2cfa6bcc6431af1 0x15746b14b3f8c9e) (w 0x105426a4d638abe 0x65c619441589b6 0xfdc74480089867 0x38f201ec049007a)))))) (q (q (q (q (q (w 0x193c5fe82bb8576 0x71c3c18d789d3f 0x17a2750c9f71af3 0x89a751c7450e72) (w 0xce2752c33906d6 0x464172842d1ca6 0x16dc31585d68233 0x27ac24a89ec85cb)) (q (w 0x29b618a8a6c9ca7 0x38ea753c8f70741 0x18cc4a54e3b8dde 0x3aa600785da9297) (w 0x114755c0e70211 0x6cc4a54ead80de 0x3abe5ae80f69297 0x360a4b9c9730f6d))) (q (q (w 0x1ed26c1c0cd09ce 0x1a843e64eb1900e 0x3ad64b685da9d67 0xf143008ddb0959) (w 0x1d7c24583eb09c2 0x29c0844ddb8b6e 0x161e28985869d6f 0x1cda6c6c53f1b19)) (q (w 0x3ae65d8873791c2 0x37a601a802f1bd1 0x3aee318829903d9 0x19ca5a4c3611691) (w 0x1d0c3a2827504fa 0x1a3640f868c9d7b 0x31da4c4c7a31311 0x1a8c70a4c778ec2)))) (q (q (q (w 0x38363228e0c9c2b 0x2e42744c7851d11 0x12744c24b918f0a 0x3afe4018c78930b) (w 0x752645c8051915 0x170443341d58d4a 0x2f463c98bd090cf 0x2e5a574c76115d1)) (q (w 0x1df47034b978b82 0x39063b98e409c0f 0x39b26fcc64f1bf1 0x18ac5534e6d8c9e) (w 0x387e3ad8e1e954f 0x462619c2b11865 0xc4c4a541198f56 0x28a60038a289297))) (q (q (w 0x2fe2435c2d510d5 0xc546574bf985ae 0x1eee3b087ba995f 0x34ca66ec75d19b9) (w 0x1da454b4d338eb6 0x36de4018db6952f 0x2e826f6c80b1bd9 0xd1c5ed4ba18c52)) (q (w 0x37de3fd8df697b7 0x269a59fcb3f16b1 0x74402b415b82b6 0x2d663178d68934f) (w 0x37f256cc75d15b1 0x13bc55a4d698eba 0x37f63ca8e44956b 0x3a622f8c75d0be1))))) (q (q (q (q (w 0x1d6c69f4e458ea2 0x32363cc8c8c9a7f 0x35026a3c7fb1a8d 0x20246b74d418eb6) (w 0x34b63af8d2c9adf 0x356a2d5c76f0b55 0x202c51d4d5b8eee 0x380e3bb8e029477)) (q (w 0x39c2263c779098d 0x1d747104e718c56 0x2dfe3af8b7e9c43 0x2b0a421c4ed1085) (w 0x1d7c3df4ac38c76 0x345e3af8d168f7f 0xb2a6e6c76f1b99 0x1d7469542cb9002))) (q (q (w 0x38de3fd8e369a57 0xf273cc7651cf1 0x1d746c6403d8f0a 0x332e1898cca9b1b) (w 0x3a7a6b5c7311ad5 0x20046da4e99863a 0x29964008a649b6b 0x19da4f9c80113e5)) (q (w 0xa744c645d18ba2 0x26364008dbc8cef 0xb1616280710599 0x26d4166ca791605) (w 0x1d743fe87890f66 0x1cf47224dbd8a62 0x35be1a58d6e9c8b 0x3a0a421c7791085)))) (q (q (q (w 0x6345614e838eea 0x30461878c109587 0x29926e6c8031b99 0x1dcc43a4a6589be) (w 0x19de404867690eb 0x19ca686c7511a19 0x3a7e111869b0daa 0x3b063af89430959)) (q (w 0x35fa4cfc639133d 0x235c17c4d7f9166 0x1a9434b842e91af 0x122c2708c249d87) (w 0x21ec06a4ec58a7e 0x1a5c2f4487b90ca 0x286451b8e209d8f 0x1a441e28d2a9c43))) (q (q (w 0x3b2e34c87d09d93 0x1d6c348818d1589 0x3b3e29884a89d9b 0x10ba768c6d70e25) (w 0x1c3a769c6ad0d36 0x2b0a76ac7150892 0x31fa561c75f078a 0x205c4fc4c7f8d8a)) (q (w 0x1f3a76bc9ff13de 0x177a76cc7cd08a2 0x1e245814edb8d06 0x27e434189fc9607) (w 0x20bc66c4edd93ea 0x1ccc39282f6905f 0x3b7e45c81f299b3 0x3b8650c896f16fd)))))))) (q (q (q (q (q (q (q (w 0xbd617e872905e9 0x1d6c0c783d11db5 0x31fc72642fd8c6e 0x3a141bd807498ff) (w 0x40c00c804c9db7 0x3b8e51c8b1c8207 0x382a5e2c1551789 0x37c2772c64d033a)) (q (w 0x30426d4df18efa 0x3ba618386249dcf 0x2672775c7390f99 0x6e4418499d85a2) (w 0x3bbe00f82589ddb 0x6cc17a4197832e 0x318e63186249de3 0x1eba779c5bb10e1))) (q (q (w 0x1a0c2538ef59622 0x362277bc75d078a 0x31e277cc48b0abe 0x40420e4a9b9536) (w 0x310e0d98c429df7 0xe6a77ec68b0f61 0x1a243da4eff8532 0x13161f584c49e03)) (q (w 0x136a781c67910e9 0x3c5274f0581c2 0x297e52f86f4801f 0x293a656c46b1959) (w 0x1a141e64f078022 0x36962af8da49e13 0x352785c2db1b09 0x10d42ca487990f2)))) (q (q (q (w 0x2d544fa44358b26 0x16564fb89ed13d2 0x22786c4ef13d1 0x11cc20d4f0f87ba) (w 0x1e747594f1187b2 0x31642a68545085e 0x3c5631b8c889e27 0x18dc2eb4f178d0e)) (q (w 0x1c9438c8f169e33 0x17143d48e9e9e2f 0x147628e87569d3f 0x29645ff8513085d) (w 0x3c6e706864507e6 0x3c7604a809b0405 0x80278fcef51a29 0x3c862e08c55167e))) (q (q (w 0xf92791ca1f0ba9 0x12f21f2c4bd15c6 0x3c440044f25804e 0x2cbc31085c5085e) (w 0x192427b8d2707e6 0x126c6bd4f11838e 0x3c863218f209e4f 0x2caa794cf1313b9)) (q (w 0x2d42595c64907e6 0x30cc0044b5198aa 0x3cb6350842e9e57 0x18720a1c14309a1) (w 0x20345c94f2f8db2 0x1c6440488889727 0x201c78f48898e46 0x11d43864f1f8a62))))) (q (q (q (q (w 0x278c2034f318d52 0x1b64322870c9e67 0x1c5c48e870c9e6b 0x302627b8c08923b) (w 0x10ba79bc6d91c0d 0x1d8c3e78ed90a8e 0xb042408c049e73 0x3cf63578ade9e77)) (q (w 0x3cf279fc46f0b1d 0x37c279ec7610a9a 0x13dc2d84f4187e6 0x3d1624e87569e87) (w 0x170459c8d4d0ead 0x1dd44fb4b398c86 0x1a742f74f4793da 0x319e0608c669e93))) (q (q (w 0x3d2e36f85c50c49 0x27e27a6c6df085d 0x2c7c30e4f4f9012 0x204c3fb4f518c4a) (w 0x28345fd4f538f36 0x3d0627b8f40941b 0x2eaa592c3e91649 0x190c59f4f55878a)) (q (w 0x35166a287b0967f 0xe8a7abc04700e9 0x3d544444f599512 0x241e48388569eab) (w 0x2a427adc09b0e1d 0x8544198211042e 0x12ba10bc43f002a 0x1c9438c85d5159e)))) (q (q (q (w 0x1fc426a4f5d8e4e 0xd743e647f18e9a 0x3d86144839a9ebf 0x10ba7b1cd7b19a9) (w 0x2bb234fc6b30d3e 0x12120ccc7610332 0x1c343878ae30136 0x170431f8e15187a)) (q (w 0x1e942be87f68d67 0x3b4e76989dc95db 0x2a925cec20f1739 0xb0438b4aa582da) (w 0x3d9e01280089ecb 0x1aca7b4c50113d1 0xd8c55646b38d46 0x3db601385ec9ed7))) (q (q (w 0x3532359c7610d65 0x1d043a981c7167e 0x2cfe65589fe8e83 0x2dc655c0bd0011) (w 0x6c014841e9edf 0x36be3ce8dae8037 0x2f3a7b8cf6705dd 0x322a5e7c93d08b2)) (q (w 0x33e27b9cca51386 0x288e48f8ce91446 0x2e5a674c7a10f99 0x385435183e30052) (w 0x5460a8859299f3 0x1f3c3e986ab1051 0x3dde2258cf89eeb 0x36e27bcc1871065)))))) (q (q (q (q (q (w 0x243c4554f7b8abe 0x52c0ac8846921f 0x1a8c32585e88297 0x1f3c35188289efb) (w 0x3d7a7bfc7610fa6 0x31ec18d4f5f8f42 0x31ee3af89f48637 0x16dc1e28d910bb5)) (q (w 0x1cac3ed85fc9b23 0x3e0636583cc8fb7 0x3e0e40287df1cc6 0x12243968cc309b5) (w 0x3e162db89f49987 0x239a7c3c7610bd9 0x15742914f89919e 0x2c3e58784aa8a47))) (q (q (w 0x3e2e3b2835b05dd 0x3e362db862d1a65 0x10d621a855b1521 0x27322adc4810845) (w 0x137c53d4f8f9482 0x3e4e2e186729f23 0x156a7cac0ab0ead 0xa24548455b8ca2)) (q (w 0x3e6650481fa9f2f 0x16125bec75f16f9 0x28c453c85fd0e56 0x299653289f89f37) (w 0x227cec4df13d5 0x245420340418082 0x31ee63d89ea9f3f 0x187a7d0c3d10bb5)))) (q (q (q (w 0x3c8a7d1c6bf0352 0x29ca791c93f0e56 0x31c43104a7385ba 0x3e9631989e898e3) (w 0x275c4f3830f13c1 0xd3451e8c129f4f 0x2bba7d4c75d147b 0x2bbe3b286410b82)) (q (w 0x318a7d5c0830b2d 0x2c543ef85590d7e 0xbd417c81a90e5e 0x179417b4c638f02) (w 0x15643a88b150fc6 0x318e0608c628bcb 0x29e451583f31326 0x3e860c78fa09f5b))) (q (q (w 0xa7a7c8c55f1f21 0x21c036898d11aa 0x26366a782f691ab 0x26727d7c25f04c2) (w 0x6cc6204fb18366 0x271c1ca8d0e9883 0x1e244028c0f1532 0x238448c817a872b)) (q (w 0x1b143f189cf1396 0x18c43ed8b5682f7 0x272446e89190366 0x299c3f047db91b6) (w 0x380a687c795133a 0x18c45ab87db14ea 0x1cbc5a94fb38d8a 0xe823edc7db1f66))))) (q (q (q (q (w 0x326614c86c51932 0x2e4a08ec13f0239 0x1e4c6eb4fb389d6 0x1f7a7dac7e30fc2) (w 0x31e27dbcdd71b66 0x32964028ca51386 0x17aa7cdc6c51f35 0x151c1ef4fb987ba)) (q (w 0x2b741f98c629f77 0x201429c8a3c98c7 0x35dc6074a3d82ba 0x3ef65158a7905f2) (w 0x247c4ca846110d1 0x3dca230cc690da2 0xd341ce4c69900a 0x47419c4f7382ba))) (q (q (w 0x35de6bb87e0823b 0x17662ec871d0bbd 0x5ee18787db02f5 0x177e0ae83490739) (w 0xe7a3edc8d50b2d 0xa4c5c98fbf9512 0x3f0e1078c4e9f83 0x5941d080870b2d)) (q (w 0x3f1e12f88d49f8b 0xe842cb826111a9 0x5462b1815091ab 0x3f1e1d08fc70b2d) (w 0x8127e4c3f709a5 0x2aa613f82931552 0x18d4343846513b1 0x24f46d684a693b3)))) (q (q (q (w 0x3f2e4dd8dad92e2 0x160a7e6c64713ed 0x190c4fb413b8276 0x1a27e8c3eb1f9f) (w 0x88c5ad82510562 0x3d227e9c6a106ba 0x29e46df4f498b86 0x23ca6dfc6c51462)) (q (w 0x35cc06885611bea 0x1e4c2ae87e08ac3 0x3f1a6fac8051ae7 0x2d943324fc782a2) (w 0x20c4428803a9fab 0x3f660e781fe9faf 0x375a474c8c911d1 0x158c1654fdb8ac6))) (q (q (w 0x20146db83a11f6e 0x14bc22f85968597 0x3f7e1e584a89fbb 0x94214fc8d3053d) (w 0x3852469c6a10446 0x1bca7bbccbd1eee 0x1cac3f18f091582 0x2d5c6da845f0f22)) (q (w 0x3ea2560c6c50c52 0x3f6c3f04f098a7e 0x215449a4fdb8fbe 0x328c201846f0076) (w 0x12a42cb80fd0106 0x24d479f485589da 0x3be279fc869079a 0x103c1fb4ef9900a))))))) (q (q (q (q (q (q (w 0x2fc0538e8909aa 0x2ba42f58751004e 0x1e143518b970c9a 0x1ef63de89a69fc3) (w 0xc5444188f70739 0xe8414e82ca9fc7 0x3e0c4fb42cb900a 0x1f7c35f87110c7e)) (q (w 0x29042544fe5900a 0x1e446704fe792ea 0x24bc49688971096 0x10dc6d64ce188de) (w 0x6744fa4fe98866 0x2f0e38d8bc29fd7 0x33827f6c3191ee1 0x3f944fa4fef8806))) (q (q (w 0x9fc1438c8f1b66 0x27846b689389b67 0x1f7c18c872f1786 0x275c46a8fc71b76) (w 0x1aac3748ce11b66 0x279416e83a113ba 0x54453d8523171e 0x20142cb84591f8a)) (q (w 0x235627681630a66 0x98412f872b0c09 0x242c4328e6307da 0x2c14445888d13ee) (w 0x48c06080a1022a 0x28c4426889901ee 0x27a449c89430a2a 0x116c21c8ca30aa2)))) (q (q (q (w 0x15644f688d50862 0x3e440a885971f8a 0x14cc276852314f6 0x20145c781630742) (w 0x31ec2eb89f48247 0x33cc682865b0cbe 0x1f7c3748f8313ee 0x308212fc55d100a)) (q (w 0x27a41e589f50c96 0xa7c01c81e704be 0x2a643ef856304c2 0x12a458c83bd1786) (w 0x213450c896f01fa 0x3dd4091896b12c6 0xe845c789e50f42 0x58c27688050eca))) (q (q (w 0x1ba44ee85331406 0x20c6518fee8247 0x3f429181510b2e 0x286444189670952) (w 0x48c47a88f711f6 0x280c0b184ed100a 0x212a091c6e90a66 0x11bc42a892d050e)) (q (w 0x3f140088ca30806 0x3f425481510b2e 0x213450c89670742 0x273c4e389cd11fa) (w 0x13b440286e90246 0x48e2998a0302c6 0x8841c681411951 0x27b44fb83390f02))))) (q (q (q (q (w 0x2b0428985190a2a 0x31ec4fa85511df2 0x36ec5568ed90632 0x27944eb87a105ba) (w 0x2e3c6db8299053a 0x58c27688050742 0x375a12fc76518b2 0x165c7ee87df0106)) (q (w 0x2f0c07e852302a2 0x23ec50c888312ce 0x280412f88f511ee 0x280c0b184ed100a) (w 0x27e441489dd0a66 0xa64783425f8246 0x12a40a88fc51f66 0x259c1d08db701fa))) (q (q (w 0x273447e884d1432 0x27e412f89cf138e 0x58c27688050246 0x3382091c5331406) (w 0x16412fc4031fb6 0x148c0a88597087e 0x49c2548bc301fa 0x224c50c888312ce)) (q (w 0x23d447b88fb14f2 0x100e1a485df11e6 0x58c27688050246 0x2aba091c5331406) (w 0xfec67080611fd2 0x165c2ac8e8907ee 0x20142918a7b02a2 0xa4414983490a66)))) (q (q (q (w 0x10fc7c18a988cb7 0x286409384a91786 0x196c4b589631132 0xd2429988050522) (w 0x10fc02c8f828cb7 0x49c2548bc314f6 0x23ec4498a1912ce 0x201432d839f11ea)) (q (w 0x20c232dc3490a66 0x8bc39a886110de 0x544141829100ba 0x259c1cf81270956) (w 0x272c47e88991432 0x196c4e789c7139a 0x6a40e389f70b6e 0x27d477c89ed1722))) (q (q (w 0x27c0ce834918f6 0x36ec7b882ef13ba 0xc544f089d705b6 0x14cc091830d0622) (w 0x58c27688050eca 0xc646dd41239406 0x328c12f465b85b6 0x13b407e84a91786)) (q (w 0x197e3978a0a84bf 0x29e450c888304bd 0x148c47988f511ee 0x2f0a12fc4ed0b2e) (w 0x54454c89631432 0xea0a8c8050ac6 0x4414c8dd7077e 0x11ac5ca83a09053)))))) (q (q (q (q (q (w 0x3eac07e4855853a 0x23dc47d888312ce 0xa5c4418ea69117 0x97a446c16300be) (w 0x58c276880502a2 0x222c12fc8fb12ce 0x242e2328ab491ab 0x49c7ee80591fb5)) (q (w 0x23ec53c889312ce 0xa4c1cf88f311ea 0x13b40b18533100a 0x100a505c33f0f2a) (w 0x14cc0b184ed100a 0x2abe1b289dd0807 0x2b067428b2d03f5 0x398c5108059024d))) (q (q (w 0x23d453c8bf91126 0x364258cc79511e6 0xfdc31384d10912 0x2aa4102850913d2) (w 0x27dc58c839f04fe 0x2aa656081a9038e 0x3a245e981c707ed 0x2fc05380ab1722)) (q (w 0x31ec4fa8aa90032 0x27b44fc82e91fc2 0x15742af8e391416 0xb6c3ca8a990ab2) (w 0x27844f289dd13ae 0x2abc1868311062a 0x20143b28a010a66 0xcec501816309da)))) (q (q (q (w 0x48e091835b06ca 0x13b440288d5171d 0x15aa554c53302c6 0x48c4f7495f92be) (w 0x2abe75783a08247 0x2fdc58ccc8301f1 0x308c13b8a3e972b 0x22aa13bcc2908a6)) (q (w 0x27f249bc56b126e 0x20140b185331f52 0x30a6500812313aa 0x1d743478fe917cd) (w 0xf147e587ae97cf 0x2f9c548846f0cfa 0x14c43c485230b2e 0x2f9e43489350eba))) (q (q (w 0x1b9a57ccaf90f5d 0x224c4404c838c8e 0x33ce32689f49953 0x35b64fe834d15b1) (w 0xe7c13089630fb5 0x23d44e387df069a 0x2a642b1855d1ada 0x27f429881630f12)) (q (w 0x280c18a84ed100a 0x2f9c679871484c3 0x9fc141829108b2 0x1f7c1cf85970d7e) (w 0x26fc53c88fd12ce 0x158c4fc89b51382 0xd2c54c8d6f1826 0x275c3c485310eba))))) (q (q (q (q (w 0x13b40b1831513fa 0x209c40282611406 0x2baa091c1231852 0x28dc3ef87af0d7e) (w 0x1e2447988f514f2 0x127406e84d484c3 0x2bae5318b148fb7 0x1afc33a8af90fbd)) (q (w 0x2be63c487150e2e 0x2f9e1ac81a305dd 0x1f5c1c884a30245 0x2be47c18fcc8247) (w 0x1bb413f808713f2 0x116465187df073e 0x258c4e3893d0b2e 0x304c56c89bb11ea))) (q (q (w 0x58c3c48805069a 0x13b41ca831513ae 0x209c501875d0a62 0xe563eb87ad0722) (w 0x22340ef825f14ed 0x28f20efc4ed100a 0xf8a1cac75d072a 0xc544ea40238046)) (q (w 0x2be616e8f8a904f 0x30a64f2818313fa 0x35b64fe8af913c9 0x277a6d9cc811101) (w 0x277e1ad83590806 0x273c426800f01f9 0x36dc7d98fdd0596 0x2014276885504be)))) (q (q (q (w 0x20a4254400f82c6 0x213450c87df01fa 0x25844b5896314f2 0xe8454c855d001e) (w 0x97c6db884b109e 0x2014276816310aa 0x2f0c542800e8597 0x27dc68289f4801f)) (q (w 0x27744fc8f83078a 0x165c2c98ca319c2 0x25946fa8bc30952 0x8d414c8a791432) (w 0x29dc43f88811106 0x54412f80fd197e 0x13b4446816303be 0x28044138533100a))) (q (q (w 0x26b20efc1231406 0x28844188895127a 0x8d6141829110c2 0x165c030807d19c1) (w 0x28644b38127170a 0x23d447d8a791126 0x62411a839f11e6 0x3f8463d89f50322)) (q (w 0x15744f68a0b13f2 0x54454c85590abe 0xbbc4ee833b0a66 0x27843ca82db0cb6) (w 0xc446b6876513ae 0x2014251830d13fa 0x8d627681630306 0x1a4110806f0719)))))))))) (q (q (q (q (w 0x65c12c825108a6 0x142c007425f8cb6 0x11444fc842f0596 0x234c7ba825f0d56) (w 0x27944eb89dd0f42 0x100c4fe87650306 0xe540ef82351552 0xe443eb8a010246)) (q (w 0x13b40b1853302a2 0x23541d0400f9406 0x13b4299800f04fe 0x48c1ca81df046a) (w 0x280c40281631402 0x277c55489e4801f 0x77c5008235001e 0x3e09183951406))) (q (q (w 0x57c430412393de 0x640138d5c82a3 0x16dc3168c8883bf 0xb2e50489d6846b) (w 0x351a1c6c68718fd 0x221cac68b0d8a 0x18ac6ed44039d6e 0x2be40558f66904f)) (q (w 0x14a43d9482994e6 0x2fdc59287de909f 0x22364da894514f2 0x377c63f87951851) (w 0x2356149830d0d0e 0x2cb403a827d0e29 0x2d8c57449df9d0a 0x13842624a0b8d46)))) (q (q (q (w 0xe4c6ef4a858916 0x294a1c9c7891c6e 0x39a2529c75d069a 0x1a0c1c94aa98696) (w 0x2a9c4fa43938c52 0x1d743d889bb12e2 0x2c9631989d695d3 0x38aa614c291073d)) (q (w 0xd6c57e87cd0a8a 0x1d943c3879513ca 0x5646144cbf903a 0xd347624c298692) (w 0x263c5df8a5099c3 0x179a4c7ca310b6e 0x207432686a316c6 0x11dc6d34bbf8ec2))) (q (w 0x2d8c5f783e30856 0x27e440e86a3177e 0x189c315862f13ea 0x367a1f1c9f707f6) (w 0x25c4553462f8526 0x2efe72d86911376 0x2fbe55382330bb5 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32038231518424479794610180),(7,8264713367052251471937),(11,15975186632399147565061),(13,8560226109437932511365),(17,954875284611965069),(30,69521425950584441127706761),(32,92919001399433),(43,544757697216952384430357348476),(45,881516070392483148200608563225),(47,84628386437721898168295441),(54,222654191878160),(68,126940162754778232313184264),(70,77380144655277889710121120),(71,633898146455067160037731631249),(82,15975249690491451785235),(86,100065961246871),(88,75566940623001154357485715),(90,14295441540),(97,911162559226249510770317238320),(113,74356833941526190629372056),(128,11275608201),(129,119308287082633),(140,986391685037916307),(142,75565907353110007013261458),(145,1008876143438897217),(150,115457138711704186634117151),(154,15975303723791711158294),(155,819743653069250706),(157,1144037465621479585),(158,1466500),(161,4990007617582793537179848369430674),(165,217707664752673),(168,14462540113055049826329),(173,129660873150808442737401864),(184,9298154425228448768153),(188,123158188531864),(189,316951037805770679633031127081),(192,129358678485806842428817443),(201,20771398479256599329133785817098108932),(203,8707709976289488478341),(204,9335097462319832473769),(224,12544308441011691651157),(234,9003096601389707141321),(239,8892375602351109120133),(241,107598678099292685909925924),(248,732891937394475107832152924165),(256,574464631308560197744541761668),(266,119686976898087566174306320),(267,222850063218666273810692571149),(282,107598678076772488548032553),(290,90675745743992145096056844),(303,345768926414236070837803701725828715192484),(304,436962606825892071978633481232635067793500),(308,15790908349445820465190),(309,2596462902913983739669896105885744),(315,42540184510210216843025164645447368877),(335,33851730937318615227285520),(336,122105640140007374858846224),(339,132503030833310),(340,106114751733918),(348,9445818464105129156753),(349,70125113998062017867710609),(354,1080969475564863656),(355,8855234388183685071007),(356,4868352767089857845237123508388004),(357,11074158632),(358,15237587135463569498199),(370,107598678076772488548261924),(378,1396146674501730326),(382,107599010140682712871411717),(397,9076834012795984093334),(448,17114292368),(454,21270224085814562834603784937945800740),(457,2596462903820604317400724387930169),(458,2576175539736601690325920241811501),(484,32040260867454665727688722),(486,38387305919409498479771664),(495,1053968221517553861),(497,628950013001579505326182178889),(498,42540427933790804335931922703894331592),(513,7969822190145161461892),(522,74357535088955371766227094),(528,574473094970082794893887996036),(531,222658218901580),(538,479138842422789521978100116627850176741392),(541,12544308436063486623821),(545,126941195970631135958433804),(560,274854729019146898384798203934),(585,14647120165776485146642),(596,1531274456747122756),(600,7261870196599025378302320026509350),(601,73753035317186206864400548),(610,846786653983331405525146026057),(611,846844682201311978289180893209),(617,999917878962077846),(620,7261417110544757609586150143877161),(626,316951037510582242059179712585),(640,119310501748832),(646,12544308439912180023381),(648,124826092304153396034289690),(654,74357940935343790536409266),(657,871548477969045275582340440096),(659,106390195064580722116984864),(667,106390195001530327132381216),(679,139103926198485),(681,138553499295956),(683,9445732885816805687392),(685,72845750530553638397550728),(688,174244179944069956100218801765938853503007),(706,115457138711704186299146334),(707,1144036915731415198),(714,747653619948109896),(725,2596462902913799249707311642837033),(744,56494482003045594499138172182635757572),(748,13134568226422339960868),(751,11806492721257092939821),(754,4259864323932777642917659066000509421060816951),(757,1062977070777794724),(760,1032480683002335215376782622780),(783,1071984270166769830),(785,8781690628810659405990),(791,911162558709727164258098618413),(813,139100503253161),(815,15237564612513200791574),(818,129359564199774646644260906),(827,63140865388220205011102408398063673374),(838,1139543211641413805),(847,130307497607341),(857,5192923331761462159491166986043607),(885,1039908323311983105853419610197),(911,70126220906306276448059542),(923,93998484012079937745469490),(928,8523427187535832834217),(986,14020102025498287898684),(988,8560118009301034123397),(989,76473265985273360310304932),(990,42706581435730125942261988743508361257),(991,973128469445687188618243383332),(1000,1153060608667254972),(1002,11437553315291949621270),(1005,9076798002144061350035),(1006,115457138711701987074490459),(1009,1720445434923434078),(1010,886420382720331313990486261861),(1016,9408970016352768811158),(1043,35667112162822141646544934),(1044,9335160520960952983736),(1046,8707894651364685938852),(1047,32040076400018327148757008),(1048,216056316706820),(1049,218255339962372),(1050,47189460020233071477350152784534700036),(1051,220459195646028),(1052,15384967403577287188485),(1053,224852409729028),(1054,164384102629452),(1055,15827612679809471152133),(1056,15532464774630118326277),(1057,38689205319404632676950041),(1058,3481897),(1059,217706389553168),(1060,3514653),(1061,213858098855952),(1062,3547417),(1063,940873120095352198416634126396),(1065,3252489),(1066,2596428233036138033124200505671697),(1068,3219725),(1069,16624242828372074685399044),(1070,3350797),(1071,129660245848911147956273160),(1072,215507366297616),(1073,1153060609606779073),(1074,220455168622608),(1075,9003074084491283243209),(1076,224853215133712),(1077,15237393441090730926099),(1078,126034132481866612198375459),(1079,128451984121095870547787811),(1080,124825206662251983023669283),(1081,15680227885003563155494),(1082,519972726879294642015416156919734819078160),(1084,14647102133782165250066),(1085,25993897577256564964868112),(1086,3350807),(1089,3449113),(1090,16980549732),(1091,14056815318527750881288),(1092,114852565085398683827576892),(1093,6510970424742088986349317564604433),(1094,4248607780741411914591338303330155633081753622),(1095,155588009607244),(1097,3416349),(1099,216061149134924),(1100,3547421),(1101,128452353245149422426816524),(1102,126035018195834416413818922),(1103,128452869835063674763231274),(1104,130568490019389275818967082),(1105,37726427281082337590363286934213750183708812623888),(1106,37726371519693595086924356438105571789191977779204),(1108,3252519),(1110,3350823),(1113,3449129),(1114,13208440776058035019846),(1116,3547433),(1117,3219755),(1120,3350827),(1122,3416365),(1124,3481901),(1125,3547437),(1126,126035018231867610875183154),(1127,127243944051482240049889330),(1128,3481929),(1129,76473228907119484884852900),(1130,174245675873259605930643278542280122114093),(1131,10367601624970814701590),(1133,3449143),(1136,3547447),(1137,3383611),(1138,3416379),(1140,2580781),(1142,3547451),(1144,1139532766214004890),(1150,3547457),(1151,2761031),(1152,11990951153697100054558),(1153,3219781),(1154,3252549),(1155,2875661),(1157,38689795646745686332481561),(1158,3285319),(1159,2679079),(1163,3449161),(1164,3481959),(1166,77380144848956864553296030),(1167,33854018603831622046941230),(1168,217710416576588),(1169,115457138711701987275530287),(1170,3481969),(1171,224307486343244),(1172,3514711),(1173,3252585),(1177,3318097),(1179,10884011401285705842718),(1181,2793753),(1182,3449173),(1184,38690238400123704951062588),(1186,3383639),(1188,84628054252212832490905608),(1189,3800421132487614603289),(1190,12617996332616766644249),(1192,31132238197548901095252000),(1193,8449599696438547857609),(1197,72845197015620544632070284),(1198,12550824068),(1199,29017724957496353558347792),(1203,3514721),(1204,75566940582470409327886514),(1207,3416421),(1208,3449189),(1209,107901241636127014692552764),(1212,111527760786504077349240902),(1214,3449191),(1215,8191327264458147430550),(1216,126034354072504369630707748),(1218,8302025745498272915603),(1219,8191345281055680061594),(1220,1148547663124029610),(1221,77077913394053208400593041),(1222,7748648030109607269866376192778278),(1223,37727754255741582029656846282400960411736119779398),(1225,8523395679932774949014),(1230,11437553315291949621286),(1231,732891031327367254858969456648),(1234,302088503152126531267633643570),(1235,544757697216916351233681227817),(1236,2596462902913799015493739787706409),(1237,11843206042877214007304),(1238,12544308438262711230483),(1239,2576083919175749546769181778845718),(1240,604184865318429938479321612420),(1241,13208332683067693391913),(1243,37783101313559911037632537),(1244,14093889002891697938487),(1249,3137857),(1250,3763460089245669244944),(1257,90673421238057828771725329),(1260,911162558709686628011282538541),(1261,881447463962981562626609618985),(1263,348490022376546554278800224732516908843152),(1265,3763523139640452431888),(1273,61147063951932887628704169165414842398),(1280,153),(1281,24),(1282,732891937394538162075562434568),(1283,108203030288100962167349295),(1284,11342749842),(1285,77380587593330983592861860),(1286,633902378027517761156006994089),(1287,9445872513900345131201),(1288,9445872513899808170197),(1289,3911115109376611991556),(1290,105565600006289),(1291,139103926231261),(1292,3416405),(1293,11843332163461748269138),(1294,15975173134797358104608),(1295,3481957),(1296,703177749784870123635600523280),(1297,11693262091481326353989398326430914470664319868964),(1298,1026915284316102803),(1299,77380144848955213675307153),(1300,9261301454083842179219),(1301,3383607),(1302,11843201539279130345497),(1303,255035295351214088668771065888),(1304,3383655),(1305,287235338559208272290812108841),(1306,77380144799411771899379857),(1307,3416445),(1308,3121473),(1309,309521885637894506920743993369),(1310,4686036008453831925816),(1311,584378427639960483573290868876),(1312,3514709),(1313,9445818463007429754929),(1314,1085495068914892973),(1315,106390195055573523063570457),(1316,487303957775044286251988678992109318160400),(1317,767558490878613613991604568089),(1318,7261870194180952373614738944606230),(1319,21762362033678585266511876),(1320,124826092412252981700476978),(1321,14020102025499227365441),(1322,3121467),(1323,11806492703664571351065),(1324,9076798002144061595846),(1325,316951037768863659795673448496),(1326,886400735498763035597200613417),(1327,500938184535555209020947200148572457467952),(1328,108203177889075699699343401),(1329,3137879),(1330,334877729622493502452318444883589613674581),(1331,3137847),(1332,9076798002144061595798),(1333,15369281682),(1334,96718788444595699669344281),(1335,871548477969045276132096270368),(1336,9076870067985375895718),(1337,9335160520960953172155),(1338,3137895),(1339,96718788372538104826109977),(1340,3383679),(1341,106390194929471083827077185),(1342,1745028),(1343,3137905),(1344,7951650389511781086872685796245520),(1345,3121521),(1346,103367511472574634396393545),(1347,21270183535851542438757256940415844384),(1348,2892097),(1349,1148557009576886465),(1350,609131183648982553635815882898),(1351,192971404951628),(1352,3911115109377417396240),(1353,871547570758171728897123156000),(1354,2548009),(1355,8560320682280992833709),(1356,2596462902913983667603504901062688),(1357,2596462900193347027014495982977056),(1358,77380144857964063808299177),(1359,106113677860960),(1360,1253460),(1361,1140924421),(1362,106114550341785),(1363,13134568225872584286281),(1364,940873120169152685511830675501),(1365,69218419556783805007446152),(1366,9445872513899338105005),(1367,316939248823417829767820550166),(1368,11342749740),(1369,869289847181066376),(1370,38689352906866921388449817),(1371,9408839395470833500310),(1372,15369281689),(1373,12544308435513730695193),(1374,1153060609002741948),(1375,77380587633871627650302125),(1376,4990069505214586489921098472521864),(1377,316946805938140662435689111593),(1378,21270183535851542844432479982553694220),(1379,74355727132375418508853392),(1380,1450145),(1381,9445881521099666997470),(1382,1044941228033253512),(1383,2924885),(1384,12953542800),(1385,8560320698775009566884),(1386,9445602263833815416991),(1387,106390194929469984315408409),(1388,126035128817739416312709145),(1389,114852675801898520173576237),(1390,8523368657784919367830),(1391,9445881522748867313884),(1392,1139511872741286052),(1393,9445872513900344877253),(1394,8892375579808234807432),(1395,633893310309008307953238999184),(1396,4624706340066071268966884618870844),(1397,1544805049455853619),(1398,9445881518900173824215),(1399,1139537714687320237),(1400,9003074085041173471428),(1401,11476934800),(1402,72846340749790159054356616),(1403,17114341520),(1404,139100771778724),(1405,2576175539736601708335370949058615),(1406,9445872510601608790204),(1407,16980598988),(1408,2007164),(1409,14093889002893778624599),(1410,8523395679382683590806),(1411,115457138711701986201788447),(1412,911162256478263253401684680784),(1413,8707908163813708046537),(1414,8560118009301436801160),(1415,56497179843332090279079678533438210133),(1416,3121493),(1417,77380661380308926557708457),(1418,1720445434923302963),(1419,11585127268431583133738),(1420,12654862782119964491784),(1421,12483518610),(1422,114852675801898521180602428),(1423,128107467563177),(1424,115457138711701983651422231),(1425,25993897523213369436422148),(1426,92366024007753),(1427,633902378359572664730294550702),(1428,132504104607902),(1429,9039945045842593243305),(1430,132503030800542),(1431,9076811514592278274246),(1432,9076883580983483097286),(1433,77380587593335932066791632),(1434,9408979020804519690448),(1435,77379554481081765521449168),(1436,5071211541165244436777923411108009),(1437,76473819455154515420578005),(1438,1040457422299799716),(1439,17047404663),(1440,1098984424501346468),(1441,1031430430090625177),(1442,121506639339666),(1443,14832353435),(1444,77380587606848380014993601),(1445,267426182051991750787713048617),(1446,63145550654552837226653139162414678052),(1447,14056995480657136648240),(1448,69823915520289693616095378),(1449,11437445227251558137897),(1450,1040457422434017446),(1451,14093889002893577429095),(1452,34155954888303855178162201),(1453,9335110950025413558412),(1454,2629913),(1455,22473163660511294409256150520151900462967127539737),(1456,73753035317191153861034117),(1457,9445872506202757030113),(1458,3514649),(1459,128655344099495),(1460,93696104717478324525719593),(1461,77380144848943669944123561),(1462,77380144848956864553558185),(1463,10330613578823473766408),(1464,73753182900152593737392292),(1465,84628054328774576985866265),(1466,84627943648310134728556569),(1467,1531332181376041045),(1468,84628386424220446141784089),(1469,267425577441670136964386725924),(1470,12544240882069210308681),(1471,881516070650823149021779632196),(1472,881516070503235678486194061348),(1473,3300651856152882949797695300215089977597427716),(1474,1531279405153427529),(1475,25692736069540179337207812),(1476,107598567396306945705582628),(1477,287236245069096510587331256361),(1478,16980598910),(1479,11806492703664504242201),(1480,968375087236694163),(1481,871543943390394556651951104032),(1482,2393542236975084175347634990661640),(1483,9003096605238333579428),(1484,1031430430157848745),(1485,21269757464107774800830190233114116104),(1486,27203635112165480195047428),(1487,185270796533776),(1488,108203546837467422882717769),(1489,114852675792889672457035836),(1490,10330613570577136689177),(1491,28412966877249369411043353),(1492,871548477452536442067221741593),(1493,115154464449364470646194244),(1494,106114751766686),(1495,108203214751036999385817126),(1496,11437373169657520209945),(1497,21270183520995355678841388287092293680),(1498,21270183535851543029098096696446263337),(1499,4722929481207283073083),(1500,309521886043754414385807376444),(1501,9076766473646993752159),(1502,12544308438262711230515),(1503,2596462903820124648001714927444013),(1504,16624427273292065200537604),(1505,1531291499445813333),(1506,26296534923596183718199321),(1507,12544348973408136634450),(1508,3800475185030400983044),(1509,32644834507279763577151561),(1510,309517654655852345188011106340),(1511,103068637437684032528384032),(1512,15237582615369187237914),(1513,74357129229057803381031049),(1514,316946805790512660052273602585),(1515,21269432945554116374103402128552935432),(1516,114852675801898521180512316),(1517,14020102025498824810555),(1518,13423091849),(1519,103368729025234195102449734),(1520,70125113957525223174881433),(1521,84628054391824972708519944),(1522,14093884498194169864286),(1523,9003042535101615718573),(1524,9408942992007232037030),(1525,70125113957525223174881425),(1526,8892235968219517862033),(1527,484581366410980898208861948566294149570603),(1528,16040427691),(1529,77380661420849022000488670),(1530,911162558709718157058575507504),(1531,103367511405016791560798230),(1532,124825391170226766032961571),(1533,17114259600),(1534,12953510032),(1535,8560284664479895593158),(1536,9076793500193768792262),(1537,131407546106060),(1538,77380144830936419401334960),(1539,12544308438262644121625),(1540,74357461315493724436447433),(1541,77378373745322217379725465),(1542,9445872508951737442492),(1543,14093889002893778796638),(1544,255044061096568090691824443433),(1545,114852675801898521180471356),(1546,139650460467345),(1547,8781690636508180324518),(1548,9335178527112722612397),(1549,881448370804924729788667174985),(1550,38387305910397901178519568),(1551,15237780787494606299186),(1552,1085495068914647213),(1553,9445818464106203160752),(1554,316950433490340241070950596668),(1555,6936768500368374268037),(1556,1441222253865181201),(1557,77380661380305079072645321),(1558,46525028593736398275396635206265077785),(1559,732891939128536614101445804040),(1560,812119194395164532798566768648),(1561,6789181034780523896965),(1562,32040076422541273759055902),(1563,1112518865702125732),(1564,7674638256168252801157),(1565,93998336303003415255498774),(1566,8781695141208057897161),(1567,7708157487304587255841588087791676),(1568,886400735498763035597401940009),(1569,886403455877045606089044189225),(1570,126456052408487),(1571,12544200349672429658117),(1572,314463368523486144181328592904),(1573,314470925933374892578030592041),(1574,16624242828369326241873924),(1575,38387305919409498815537198),(1576,146090526637718666236546646020),(1577,314470925933212749247818432560),(1578,125905424130194),(1579,767561209928672056132652630020),(1580,9445872510600199241901),(1581,2109625631354857354086432249266212),(1582,15237587135463569670254),(1583,15237474506435725770793),(1584,8523427204579471048872),(1585,4259864321440170894869544279908988360843526199),(1586,609138438975003869461706629321),(1587,972895723387936791),(1588,4685909891719199416376),(1589,107598567364772951415431204),(1590,94905178115550791936090147),(1591,5679292583093809250455823604457476),(1592,74357498236005667501949096),(1593,732894658104826098746225098777),(1594,7099685195567189678545216538845214),(1595,1139539913710731452),(1596,14093889002892973367355),(1597,15302557813),(1598,12544308441011288948761),(1599,21270224085814562982182242230318006308),(1600,1878051628054650948),(1601,76775681952661450037510313),(1602,1080995318115123374),(1603,3300891446510976962897089979700700395805548552),(1604,881448370804924729788666847273),(1605,14093884482798926438459),(1606,124834135183648175243829307),(1607,30528955996465790573682713),(1608,130568268631434944645201956),(1609,19275996696640531701773554442528407620),(1610,19275915559573569796012425065751937032),(1611,33853834064321745101848592),(1612,2596462900193347157621633754406944),(1613,147891428212812),(1614,973123633853098195695608438866),(1615,141304359002208),(1616,141304223744096),(1617,1531272257522507853),(1618,38387564200849226951254072),(1619,8191345279406278180960),(1620,2335001),(1621,1745042),(1622,106390195001530327400906769),(1623,10330573033781437079569),(1624,1098984424568447140),(1625,107598678076773038303813667),(1626,77380144799411771899715744),(1627,108205022599515166275854434),(1628,1139541013557977306),(1629,10330573028833634754577),(1630,9445872513900143747292),(1631,1139543211976417403),(1632,8560329705974398525551),(1633,7748489600081334899592928856817747),(1634,4103511359879034376755541690397597659153285136),(1635,732891939054749633958316810245),(1636,1022575349041176426090307477539),(1637,767558489697981452629196275716),(1638,732891937394538163725098360867),(1639,9445818439364976763040),(1640,9408938480160462266546),(1641,77380661308244735919988896),(1642,9003074084491283210404),(1643,6896623451315812193668778406117461),(1644,1396170314068975654),(1645,940873120095352198418110578765),(1646,114852675792889672456904781),(1647,115457138711704186634772587),(1648,38690238463173549978361921),(1649,102762974726249779869425732),(1650,126034354072504369630486533),(1651,1031430429889413293),(1652,9445872510601272983739),(1653,9076798001593969074199),(1654,3726688208735562776580),(1655,9445881518900375281886),(1656,93696104717478324525588505),(1657,132506788896868),(1658,84628054252200738265702408),(1659,1711438235534270523),(1660,626471413245770012428850528456),(1661,1032478869355459469938767912995),(1662,14462751817976563679278),(1663,11031657420266587078702),(1664,106390194929469984315006999),(1665,9445881489759491432608),(1666,132506655170733),(1667,115154464377298079441371204),(1668,1715922041469313092),(1669,32039854840911264733069325),(1670,1062977070777917636),(1671,316951037805685087050251296806),(1672,9224480056518695936147),(1673,316951037621258178709802115113),(1674,12544348973407935283225),(1675,127243427479589534390984772),(1676,3121481),(1677,37783101264013718066782233),(1678,10478164998022051913753),(1679,106390084321065884673318929),(1680,19275915537287626663686616996913905672),(1681,2596457951153752788644606587347012),(1682,316950433490412303612790734873),(1683,8523368657784315240595),(1684,10330559527382212223001),(1685,20771662155537440301522509057554415676),(1686,7221379650771432515789579843346473),(1687,12581075805825126285320),(1688,2352977417163207235220784388685832),(1689,107599010100150317097525289),(1690,9445818439364708245664),(1691,1115653860228999157785186401443844),(1692,4722929481207282958395),(1693,316950433490380778415399182396),(1694,38690312263674938558029872),(1695,316950433490434824910536146980),(1696,2596457951153310035264936822022185),(1697,2892057),(1698,21270183535851543029125133690326188080),(1699,2576175539736601717350269737992240),(1700,216057726263300),(1701,26295833830209098598187012),(1702,12282388612),(1703,14093889002893308969011),(1704,84628054252205136379322373),(1705,963870387829194903),(1706,77380144799408472895103136),(1707,76472970819351034809909448),(1708,2941239),(1709,272378244514438202784450232361),(1710,72846340934460285912645768),(1711,12544308442111605907481),(1712,12544321962256336855065),(1713,38387305919409498479984711),(1714,500951473975629049350865408352281589841936),(1715,1098981125765046441),(1716,1032479775680781205898776838204),(1717,7261360160768445546277880891457540),(1718,101166076624954),(1719,37783433390990830384554016),(1720,2292179711696774707174586754400281),(1721,14093889002893308862555),(1722,9445872508951536042110),(1723,63475018331581814569485806036260405271),(1724,1040457421293019305),(1725,139104127590618),(1726,89464679944441726964629529),(1727,10957658746748360065056),(1728,304564685535939171768556896278),(1729,10330613578273718198297),(1730,1139536612759584937),(1731,2393557092557860895834081910267926),(1732,316947712484917911669084667969),(1733,12581075805825596071958),(1734,309511609325692414004578951190),(1735,883923342897642492283918254105),(1736,19275915564526236795160171968593469476),(1737,2793783),(1738,2810197),(1739,292188911588520834529724375110),(1740,2393542227604802178607948161531912),(1741,9445872510601273368764),(1742,77378373745326615426236561),(1743,911162558709727164258098479149),(1744,4949492321115697447297210518143141),(1745,93694813427370517996896260),(1746,770037394747738671931321933846),(1748,106692426519498124581150807),(1749,124825944802264998271008838),(1750,8539181677871191242982996369244196),(1751,76473634987717077598093490),(1752,881448370804924729788667109449),(1753,1265562078732263492),(1754,945824577578231379250620252176),(1755,96718751551107551981854752),(1756,103367511432038939215175750),(1757,1139511872741286057),(1758,4686035998007800537148),(1759,1022577162761956256807910170694),(1760,1026942225304035460),(1761,100066162573463),(1762,74356907868128918665347224),(1763,1098984424232820900),(1764,11611185298),(1765,2596462902913983739666597235179558),(1766,2576168111189339567418230960414761),(1767,111225861386506744732852297),(1768,1044936279962468485),(1769,2596366326361586471439372642336776),(1770,309517956776577236010113679376),(1771,38387564236874176417480720),(1772,114852638899398226503106620),(1774,604184865318240770800217260165),(1776,8191327264458147430423),(1777,2535571101913720717392102952157188),(1778,103367511405016790554009622),(1779,12215189671),(1780,16624611794784794387357705),(1781,871548477895258300936567914521),(1782,106390084249006641368277017),(1783,100065759912082),(1784,77077323008161509486805144),(1785,37727754299303043124454777736270461246021935972390),(1787,38388006967746293205008420),(1788,8449514110450958409861),(1789,10330901809199625478152),(1790,316951037030890310756991287321),(1791,114852565071885136032399420),(1792,9445818464106941120593),(1793,886458763938104537794767937577),(1794,9445881521099398504607),(1795,9408965510005838848215),(1796,9076883580983483097254),(1797,8892375584755768672420),(1798,1085496718316462281),(1799,596743925312056704696082268300),(1800,9335115478367811158212),(1801,9335115478367945400516),(1802,1139543212379906244),(1803,108203214755541699262816303),(1804,8560081976655388672039),(1805,886403455877045606638934573094),(1806,107598678076773038304157764),(1807,14020102025498220863548),(1808,126035239624317294332280917),(1809,1126021967399051411),(1810,11585104749883086446618),(1811,84628386370167903757795353),(1812,1139543212782469324),(1813,139104396091610),(1814,2596457951153752739106110197694496),(1815,8560118005452542083217),(1816,12544348983853429989401),(1817,1026937276964839561),(1818,2596462903820825691845905812873276),(1819,38388006981262590115373116),(1820,135801967747167),(1821,562166743172481012388667231381406129405982),(1822,70125113957525223174865041),(1823,108203214796077944535818278),(1824,11437553315291882373142),(1825,14056991003448674394150),(1826,1022438076189417623),(1827,1878071421746978875),(1828,15385107025613915070489),(1829,13208440776058035019814),(1830,107598678099293235598630948),(1831,13134644792563942072356),(1832,2535603288354815978322932972093485),(1833,14160674900),(1834,15053106174030913511514),(1835,1067478470241067140),(1836,4807505549160268381303404256886916),(1837,114852675801898520173617197),(1838,9445872513900344737885),(1839,38690238463174099734249532),(1840,124825944802264448179421222),(1841,14093889002893577347119),(1842,111528129788949442427977820),(1843,8560194582591138570249),(1845,74357461130824696754151574),(1846,8449545644995675234437),(1847,309517654213071936777011822651),(1848,2596457946922032773125039213584444),(1849,74357129229057803179974823),(1850,262473817026202119246169915396),(1851,2924887),(1852,5192928284428498142170624722452692),(1853,37783433354948290812723260),(1854,37783433354948290946965564),(1855,116561924391109),(1856,9076766473646993825942),(1857,31133566489239492302782489),(1858,9076626847213796245663),(1859,107598235323386772274618404),(1860,999917328065290387),(1861,4523294292652275871687161158500384),(1862,9003056068993060470853),(1863,126035128930346452313145404),(1864,15385161086952794718268),(1865,14056995514745554264123),(1866,4685981958111478079561),(1867,70124818809616195195641989),(1868,8449514115399230496932),(1869,13245338775502333993019),(1870,77380587633871627247984828),(1871,1085496718316232877),(1872,1031433178601300070),(1873,1112518865903722660),(1874,619040748924427585254398984346),(1876,881448370657337264748827320325),(1877,4381530368342877992108847482945672),(1878,4381530368342878032642343640907921),(1879,11843206042877214007318),(1880,114852565058374337016070204),(1881,77380587633871627247648941),(1882,124523639533361798771671076),(1883,7969822190145161552008),(1884,20273120547284908965784660421227462681),(1885,732894659211671279963491057700),(1886,135805525647535),(1887,14093884491596093202491),(1888,15938441791631633563716),(1889,132507057823962),(1891,73753367385609378811625636),(1892,20771662145633012960815346511126167597),(1893,9445872508951938695356),(1894,2596457951153199170125421045161996),(1895,12544348973408136634436),(1896,77380661380311127393173680),(1897,132507057733676),(1898,9445818464106941358256),(1899,141295700803680),(1900,9445872513900344877244),(1901,74355837817346210313584784),(1902,138554573095021),(1903,130870057148278909912268808),(1904,126034501659974905216278596),(1905,97021019962582740853686332),(1906,1085493417231065254),(1907,9076798001593970114583),(1908,74357719596934552016576663),(1909,9445872513900546457788),(1910,14499604742936513888260),(1911,8707709976289488437381),(1912,11437445227251558064150),(1913,124825317342716425280978979),(1914,103065649051647038205034588),(1915,21270183535850635891957489159732084809),(1917,65289669010057028514939041),(1918,940873120095352198418110316589),(1919,96718788444595699669467177),(1920,114852675792884723245228092),(1921,4259616578595242576904137140858246771178192912),(1922,4990022472863264961743147561582738),(1924,38690312263659542844735520),(1925,1139536612759625897),(1926,109957136162841),(1927,125907571875986),(1928,74357461315489875206004905),(1929,9445872510600534786221),(1930,881448370989410184924271845417),(1931,13134617770966043172905),(1932,881448370989410184924271812644),(1933,609139345632430052991292842185),(1934,8560230603689764896913),(1935,2535603292889062655207477997092889),(1936,4949479940807540128452388091789458),(1937,103065464543666207076425796),(1938,9003002018649834406021),(1939,1139541013222318291),(1940,9445872510600534786092),(1941,6789181034780523905169),(1942,1139541012484030637),(1943,77078097884011944036024486),(1944,77380587593335931865243849),(1945,446467747433240150984278497232619707695112),(1946,77380661380311127124738249),(1947,9408965510005369086167),(1948,9445872513899673854140),(1949,633898146455031147735266369681),(1950,9445881522747860590797),(1951,32154463441854623898315459030581878920089226690576),(1952,77077544409622790849085592),(1953,77379554490086765215948960),(1954,75566940623001156840734867),(1955,15436791927),(1956,9335151508814097318052),(1957,9408947492308324499622),(1958,1148549312122929356),(1959,131950053400641),(1960,74357719596934553090203814),(1961,9408979023553500029150),(1962,1393958568590916431647568037852590652961333308),(1963,905319193217540233),(1964,106692426240240859199438880),(1965,77380144857966264442298513),(1966,35969528098685031969103940),(1967,9445872510601272975533),(1968,96718788444595699669467183),(1969,76473561142190688196698276),(1970,77380144848956864553558161),(1971,1351826),(1972,119307280056392),(1973,9445872513899338145965),(1974,9003056068993060470917),(1975,213),(1976,1098981675520901266),(1977,11806492736652403286072),(1978,5152358512554269436051270160318637),(1979,5192923331761572853466408125366472),(1980,14647169680630219948036),(1981,846789374619841371450957799494),(1982,76473561187226685007274148),(1983,628950013739467289273566757052),(1984,314470321470447076363901190160),(1986,15301664867),(1987,9335097462319832662180),(1988,95207409831694566920175666),(1990,13134644787066249257001),(1991,3137877),(1993,9224444023324234522794),(1994,9224480056518695600275),(1995,279806488733471972377147719696),(1996,6789194545579406016648),(1997,8376952117345945655770400118521894),(1998,116554742833239),(1999,125732122559045669837373448),(2000,881448370657337264749968433157),(2001,1044962120431427623),(2002,109958210052137),(2003,105565331456057),(2006,562184856114998418182146039235721478733879),(2007,7748648030109607269836689311670319),(2008,93696436957031684236566569),(2009,871543943390394555002683662368),(2010,7748197419632743872622535958052880),(2011,63473233261631437804505800170933567504),(2012,8707908163812029923461),(2013,9335106469518751998149),(2014,4605397923188855557510645140457339010356273202),(2015,13023977812529401692192),(2016,21269940085032042767389484289163108384),(2017,2576106208746360424797226668498987),(2020,8486502191785355837590),(2022,132506788896870),(2023,128108473950310),(2024,8597214155577890512967),(2025,626468691797418628885884731524),(2026,84931540328937024473808938),(2027,21762140645721505917902852),(2028,574473698178451860764287598728),(2030,871548477452536439869004161056),(2031,12544240884268300673101),(2033,84931761487177533047963673),(2035,1607835650412421188),(2037,11342749796),(2038,9002857885317467545746)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2459797,get4 s2459797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2459797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ba505c81d1415 0x1e046324da79c3a 0x376e39884ae98cb 0x26ec49e89711b4d) (w 0x1a0c1e28a530a7e 0x11746eb4ddf8c6a 0x1bf4088813108d2 0x29e44928e250fc2)) (q (w 0x9ac47988f911c6 0x38ac6cd4df58f2a 0x2bf42a68545085e 0x1740308a129b37) (w 0x39a613787149c3b 0x38ac217854d0f95 0x25bc5f7832c9d4f 0x2fbe1e285b711ca))) (q (q (w 0x294a505c19d1415 0x2c4455d4ec59d26 0x3c1e68b89ba9df3 0x1d7434183c50f62) (w 0x8066e882009f07 0x27ee3ff880313f5 0x1ffc3ae839313e9 0x3b144f24dd193fa)) (q (w 0x3b1634589dd17ce 0x37443b4834d1c6e 0xc444f082db061a 0x27f43c487ff0eba) (w 0x377c4fa4dd19406 0x27f43c487ff0eba 0x1da40538f209bbf 0x1e0c0e3830b1bbe)))) (q (q (q (w 0xc341fd8dd113ee 0xb6c18a89d701d2 0x3746501831113c2 0x38a1c9c7ff0725) (w 0x27dc3c181c71e22 0x48c4fa83931bbf 0xb6c18a89d7061a 0x27f43ae831113c2)) (q (w 0x280c6e889e901d2 0x1e243ff8ec48727 0x29e45ab4e378ed2 0x38dc71a4ec5936a) (w 0xd343c487ff0eba 0xc3418889e105b6 0x37444f483931bbe 0xc544eb830d0246))) (q (q (w 0x27f418889e105b6 0x27921c9ca0301d2 0x3a0a6e8cd671a72 0xc344f680e30352) (w 0x29e46614ddf81d2 0x29c5298e5f136a 0x65c3c487ff0012 0x1e241768ae90cea)) (q (w 0x27746e887391bbe 0x1ffc27783c5177e 0x27d4186831513ae 0x280c18889e105b6) (w 0xfdc4ee82b3069a 0xc544eb83fb177e 0xe4c4fc89fd0ffe 0xbb650189f713ea))))) (q (q (q (q (w 0x249c41d848f1cbd 0x17540c481910796 0x16dc3c4875d0bae 0x4c44514bbf8d22) (w 0x30a4093812500c2 0x226447e81550a7e 0x26d453c8e631382 0x17d43c487ff1cb6)) (q (w 0x1f84365850d177e 0xc543ae83110fbe 0x29e44dd8971127a 0x1e243ff8e5b136a) (w 0x14364ee8a0313fa 0x15642fac7db0011 0x77c4f687850fc2 0x29e428684dd09c6))) (q (q (w 0x48c4ee8e5b136a 0x1e243ff831113c2 0x275c4f4865113fa 0x280c1c989f9062a) (w 0x49c03d829e8a1b 0x29e444c839f1cc6 0x4a44da89c104c2 0x1d40aa8a530a7e)) (q (w 0x2b940fe80490386 0x143411581950566 0xc444f0830d069a 0x27f43c487ff0eba) (w 0x11f418a89d70ca2 0x280c1c989f913d2 0x38f403a42618246 0x7f2286c651165a)))) (q (q (q (w 0x1944596850d0386 0x27dc17682609147 0x138c446426193ea 0x2e444ee89ed1cb6) (w 0x2cb40fe82cb032a 0x71c1858e850182 0x27d413087830c8e 0xb6c18a89d7061a)) (q (w 0x1e243ff831113c2 0x280c1c989f913fa 0x10bc2b88e7284c3 0xef42f586a50d2e) (w 0x122449e87850952 0x338472f89bb13da 0x71c1fb8a530a7e 0x3a41fd84ef0402))) (q (q (w 0x17d2100c19d0c9a 0x27b427b857903be 0x14fc4dd893d180e 0x228c326875d14a6) (w 0x3be43d842ed833a 0x17b44f68675077a 0xbb43a287851d46 0x19341a6820113d2)) (q (w 0x27e41308769033a 0x1d743ff87890726 0x275c186812313fa 0x280c18889e1062a) (w 0x98600c81fa8403 0x2be41c580bf04de 0xc2c74280a71412 0xcfc54d42ed85b6)))))) (q (q (q (q (q (w 0x31ec1c643939006 0x35b40c1819d13ea 0x27dc0aa839307c6 0x1eb418687d7038e) (w 0x196c4ee82931006 0xc544eb831113c2 0x35b40aa8392871b 0x2d644fa8393833a)) (q (w 0x1e143c189ed13ee 0x128c1c8838d05da 0x1eb4074830d0fae 0x278432d89dd0526) (w 0xe3618a89d70622 0x16dc0c48bf91d69 0x249c36587e48beb 0x123c5f7883b12f6))) (q (q (w 0x12b429e852b0e6a 0xf140d485f50952 0x14ac0878a12911b 0x1a4c12081270242) (w 0x1f9455385db0d96 0x24fc5188899143e 0x16dc44689391286 0x17d61e281a90bea)) (q (w 0x64401880171921 0x3ac20347e580ba 0x24fc4a288d117ee 0x27b41f58b7d1272) (w 0x1f942fa82ed0f0a 0x128c4fb83e30b6e 0x2774074830d0fae 0x3ae1e284ef0cb6)))) (q (q (q (w 0x1e0c2fac1c705d9 0x1f5c25180eb0fcb 0x27940aa80e9061a 0x27d463d833b06b6) (w 0x207465f8a0b1b36 0x128c1c8838d13f2 0x278410087650246 0x280c18a89d70622)) (q (w 0x31ec31488d481d7 0xc341c9880313ea 0x196c4ee82930f5a 0xc544eb831113c2) (w 0xe343f289f6871b 0x1f5c251839113f2 0x278410080e9061a 0x280c18a89d70622))) (q (q (w 0x107c27b83f8871b 0x11f4328804303be 0x1d5c337870c83bf 0x15143e187c9085e) (w 0x2b1c0a28cb50a9a 0x11f440e80a70156 0x9c0ef439380de 0x1c5c34c86e683bf)) (q (w 0x2b8c1f347c38e2a 0x49c2b28e1c8fcb 0x294444c87e705ae 0x250c32c86bf14f2) (w 0x301c217870d1272 0x14842a685450f92 0x122c0a28139196a 0x27c1c9878513da))))) (q (q (q (q (w 0xba445181df017e 0x196c4ee82db01d2 0x31ec23e8651197e 0xd6c4f2833b0946) (w 0x16dc3b2881d1b36 0x275c50589f513ee 0x71c5f689de83bf 0x5540efc1df0f06)) (q (w 0xe3440e865108fa 0xb6c10080eb13d2 0xc5418889d713c2 0x3ae091830d1406) (w 0x29b4100ca3914a5 0x554784438d869a 0x7ce01c81f28727 0x2236196817f037d))) (q (q (w 0x23560aa8fe31a51 0x277e44188b3190d 0xf146be89811161 0x18024c0c63709de) (w 0x1ffc46a4a5399b2 0x2a6e44080f891ab 0x303a563c0c11de1 0x246c4e784070986)) (q (w 0xbd416981be9237 0x28ac4548bb115cb 0x200c0bd4bbf908e 0x34a45ae8b8e82f7) (w 0x28644b7805a990f 0xa2c0c6899f1162 0x47202dc03901d6 0x2e82648c3390152)))) (q (q (q (w 0x6f253acb5714ea 0x13845be41bd9152 0x5460a681509743 0x3244538ae505f1) (w 0x2b963618dd7112e 0x1bcc1e5829d105d 0x2dfa417c5d50dea 0x338627783c50c6a)) (q (w 0xfac4a28bdf131d 0x122c3af8b7d1272 0x2f7e33485c6931f 0x2df26b6c155155d) (w 0x2df627781551b16 0xe326bec6ab1ebd 0x2d3c554438d8f12 0x280a1a5c34b0526))) (q (q (w 0x27ee07589fb0726 0x2aa60af829d0741 0xbe25a7c15501ed 0x27ec4fe4d8b9a92) (w 0x377e06f807493f7 0x11b270ec01500c5 0x10de37a86fb086e 0x27da71ac5211831)) (q (w 0x17040cc4e378f06 0x38f613981ca8333 0x2bb2739c77b1e95 0x204c79e4aed8efa) (w 0x3ad63b08f489d07 0x2c0a3edc7850fb5 0x1ffc72d4b038ffa 0x12ce3b384b29cb7))))))) (q (q (q (q (q (q (w 0x2eba539c76514e5 0x1d847be4baf8eea 0x156e024855a9df3 0x234a542c7751509) (w 0x1da45f3435d86ba 0x1bae3fd86ea91a7 0x209a5a4c7611691 0x1dbc62148278eea)) (q (w 0x2f1619f8bc497cf 0x33e23f8c77f0fe1 0x1dc47bd4c438ec2 0x2f663fe8bd899f3) (w 0x3e82620c62d1881 0x202c7b94f098ebe 0x366e40e8d9a9e7b 0x37726e6c6311b99))) (q (q (w 0x1e0c788419f833e 0x2ce63c18b389bbb 0x20a26dfc76f1b7d 0x10ac7e948298eca) (w 0x3d263b78f9a9e23 0xe4a6d6c75f1b59 0x1d6c5a643938ffe 0xf963b183e4969b)) (q (w 0x364278dc7811e35 0x1c9c6614d918ebe 0x222e0b0888a9987 0x31fa42ac80d10a9) (w 0x1dbc6e54c7f8c52 0x12c63bb84b09b97 0x3f0269ec7fb1a79 0x1de42b04f4b901a)))) (q (q (q (w 0x3ae63bc8eb88ac3 0x2fba7afc7731f59 0x11243e84bef8c56 0xb744694f73888e) (w 0x2d2640f8b4891a7 0x310267cc4df19f1 0x1dbc0bd4c418eee 0x3b6e1708eda82f7)) (q (w 0x343a59cc7671671 0x13d478d4d0f8ee6 0x36463158d909e37 0x2fba0b2c16510a9) (w 0x196c4ee48558ebe 0x666321819897df 0x369e1e586851b4d 0x2d6e5ad801f1e21))) (q (q (w 0x3c46295853d1f6d 0x35ec7bdc11914d5 0xd6c3b28af10bda 0x19d41224f7d8b82) (w 0x148408587d30672 0x9163d081270242 0x4c40978b1505f1 0x29aa7c5ca791456)) (q (w 0x3e463c085c11e8a 0x28ac36481af1319 0x22344ce498d94f2 0xbe2446c2d10f2a) (w 0x4ae095812d0e5e 0x5741cf8a891f65 0xe32544c33f0a66 0xe3650189fd1006))))) (q (q (q (q (w 0x27a4277853f1ded 0x38bc321864913ea 0x3b6e18c81c71db6 0x3b744f486271ea9) (w 0x29c431187b913ea 0xd04004827d04de 0x282476d89e50716 0x71c18c8b911d0a)) (q (w 0x2cfc4fb838d13ae 0x1f5c1c882db13fa 0x1db438c8a031006 0x1dbc39387250e46) (w 0x1dcc4f086e913f6 0x33821c6c6e913f6 0x3db44d846238d06 0xd2447e8a6c8f73))) (q (q (w 0x1ac437a89dd1346 0x17424fdc2990cea 0x25bc2568b7f091a 0x22040c3818f1432) (w 0x13bc1e28d291302 0x130c6df49818c6e 0xe845578c9911e6 0xc5414c880302aa)) (q (w 0x27b450184e30c62 0x23fc21b4edb93ee 0x23e46df892507da 0x5544c083a111e6) (w 0x280c18a82991006 0x31ec4fa86310d8a 0x10de03b85890946 0x29ac00480271d69)))) (q (q (q (w 0x15142d087db085e 0x1f343e985590a9a 0x200c0aa89fb1932 0x18c436283150eca) (w 0x1d421b835b0f42 0x3b6c25f837d06f6 0x27dc091838d1406 0x279419f8c52886f)) (q (w 0xc5414c89f7086e 0x19d441744379406 0x14ac3e986c919da 0x18dc06185211e22) (w 0x31ec4fa8c070876 0x48c2c4838d0946 0x2abc06580c70916 0x25bc50c88f314f2))) (q (q (w 0x34a447c892511ea 0xe8447b88831aa2 0x138c0aa88030532 0x3c42061ca03062a) (w 0x2aec2548a5b0d92 0x27747be8349077a 0x27a40618aef0c82 0x29e450c88831a52)) (q (w 0x23cc47a88f70196 0x200c0aa83a1155e 0x1e8418a82990eca 0x280c271838d06b6) (w 0xdf41bd807500ee 0x89a061c43713da 0xdf6336842f0d6a 0x264c2e286711dd1)))))) (q (q (q (q (q (w 0x1f4c2a6859d085e 0x2cbc08e837d0f9a 0x27a41f984f71a4e 0xe8447b88831a52) (w 0x1e843c1831502aa 0xd6c061811d86f6 0xe343b28a031006 0x10dc09182db0532)) (q (w 0x12a421f81268187 0x32ec2b28f111bae 0x220c49187e10fbe 0x32c53c88931432) (w 0x2abc47988f511ee 0x200c0aa8b8f067e 0x138c3ca83150532 0xdf64f289ed1406))) (q (q (w 0x60c0c68ae113b9 0x18940d4830303da 0x189c320875113ea 0x1afc4c98c6509a2) (w 0x13dc3f087df0ab2 0x27a453c88b307e6 0x2e3c64388f311ee 0xc5414c838d1006)) (q (w 0x1e0c09182db1406 0x30c1be89e50f2a 0xd6c08e40c3886e 0x47616d82990eca) (w 0xc0e3b28a6b1ec5 0x15a1bec5a71df5 0x7c1be82570f8a 0x3c4c6e480bf004e)))) (q (q (q (w 0x27d478b89dd06ca 0x2c5c59782070606 0x25bc1f984f71a4e 0x23cc47a89e911c6) (w 0x128c5c7833f190e 0x7443b287ad01d2 0x2794394876d062a 0x2cfc3b789f7023a)) (q (w 0x1f5c4018a03071a 0x286463e411d8186 0x4744f78a7711ea 0x200c06187190e4e) (w 0x35b2061c2991406 0x30c4f084e3019a 0x200c5018299062a 0x3d7c2f28c62823b))) (q (q (w 0x34a44f483f309ee 0x23dc5158a791106 0x200c0aa83a111e6 0x1e0450183150532) (w 0x4744f6817b13ee 0x278208ec0c313c2 0x30c08e817b8ee6 0x4740bd8122823b)) (q (w 0x22d47f540c38186 0x1f8c4f284c315f2 0x2d7a08ec6c518f2 0x29e408e89f70f06) (w 0x35b41d088f31462 0xb6c40181550692 0x196c4ee82930632 0x138c1c680c313ae))))) (q (q (q (q (w 0x13dc1fb411d9406 0x3dc474487db02f7 0x1f8c4f2855906b6 0x1d944fb86c518f2) (w 0x29e42fa831905b6 0xe844f688f30f0a 0xe440758123023a 0x3a440187d70946)) (q (w 0x55432d89dd0526 0xe3406189d70632 0x17d44fb411d9406 0xc6408e876d0ede) (w 0x1f5c251839113ae 0x30c1c68a0301d2 0x29e46a78bb0823b 0x2d3a181c7731456))) (q (q (w 0x27dc362830310fe 0xc4406684e31006 0x27b408e89e11406 0x21fc2b48bbe86fb) (w 0x2d3c6c3829d0512 0xc4440181551ada 0x33424584e30ee6 0x27b41be85f31406)) (q (w 0xdf608e89e10186 0x31d421bc43b151d 0x1c6c39687910f26 0x29e450c8b570fc6) (w 0xe8406488f311ea 0x162418888031ada 0x55436287730246 0x235c5a745699406)))) (q (q (q (w 0x3244af45a78622 0x1f8c39787930b4e 0x1624501880316ae 0x179636287730246) (w 0xf8c0188eed0961 0x38d44fa44b193ee 0xfb400888b50952 0x21a448884b1149e)) (q (w 0x3f406480c510c2 0x238450c8919169e 0x273c4e389cb109a 0xa2414989dd0bca) (w 0x1f5c2518569053a 0x48c18889d7071a 0x5544fb86c50ee6 0x18a441744b19406))) (q (q (w 0x1f4c60c867513ea 0x17963e2825e8ad3 0x27740ca8f130ad2 0x23cc1d0827f0526) (w 0x2374515896f124a 0x16243b2839111b2 0x23ea2b4c35b0f42 0x118c14e8aa910be)) (q (w 0x20cc44b886500aa 0x15ac4ab895512b2 0x31407681b90376 0x15a417c82f70192) (w 0x1cbc39587910f26 0x1f5c5ab87e30e36 0x30c4eb838d1006 0x1dcc09185890622)))))))) (q (q (q (q (q (q (q (w 0xdf425f811d13c2 0x280c27781550d8a 0x20c40088ea880ab 0x27d42fd83ed1212) (w 0x6a40ff8aab0c4e 0x1ccc16982d50056 0xbe407982f50e42 0x1ac412f401193d2)) (q (w 0xfb445a89f51832 0x4406488691222 0x9fc14989dd032a 0x246455483a11b6e) (w 0x23f442688e112de 0x1544e789c71396 0x1e841ad84b109de 0xe3440187d70722))) (q (q (w 0x1dcc18880c313ae 0x1b141be84bf13c2 0x280c0aa811d13ee 0x3afc4e18b8e8023) (w 0xc44401801113ca 0x4744fb89e11406 0x255c429803a8023 0x3ed463a8ce100ab)) (q (w 0x91402c806100ba 0x162406187650692 0xdf425f87730246 0x1d7c1c6835b05ba) (w 0x23144498d6d0192 0x3f447a896f1432 0x200c1d088f71106 0x4744f0831102aa)))) (q (q (q (w 0x18d460d40ed9406 0x2c1453989e90b6a 0x1ad421785710936 0x19d407689dd0d42) (w 0x1e043b98123071a 0x3043af837d0022 0xe8447a896f1ada 0x55408e89e10622)) (q (w 0x2c3a076c8031406 0x1f4c290859d0b42 0x23d450c80ed0f9a 0x200c6b683a10182) (w 0x1dcc09183110eca 0x443c0811d13c2 0x1e84501815506fa 0x3b63af838d06b6))) (q (q (w 0x136c309860903fd 0x2453980ad0032 0x26142b8849b0a3e 0x1e043e986b5085e) (w 0xd743b2835b0f42 0x65478985e5032a 0xe4413f829313ba 0x17a2122c35b0eca)) (q (w 0x190c0ce8a731e4e 0x97e3c087650b82 0x15643a88cc10fc5 0x27a43248f5f18c6) (w 0x27d407684dd09de 0x23cc5158a7904be 0x200c3eb82450742 0x30c4eb838d01d2))))) (q (q (q (q (w 0x27843b981230622 0x554008837d023a 0x24dc44640ed9406 0xcbc49187e10222) (w 0x28ac4718a7919e2 0x1e545c7833f11e6 0x200c07689e505a2 0x162450183110186)) (q (w 0x4744f087730246 0x442f9837d097e 0xc643c18e6a8023 0x4bc050887a8187) (w 0x192c7c285fa81db 0x1a3c2ea411d8c4e 0x1b444568994848b 0x1f7c1338661111a))) (q (q (w 0x238c53c899d162e 0x36e212fc2d11456 0x25ec4a385fb0fb2 0xf44551884085ab) (w 0x20c4036805d0322 0x28ac44688a71156 0x82c10488f311ee 0x23721c6c2d1162e)) (q (w 0x22340c882471192 0x2a4445488330d26 0xe640ac814b023e 0x43c0868111071a) (w 0xcbc104820b041e 0x2d4a0a5c2d1162e 0x24820acc5b70e6e 0x11a460e41bd837a)))) (q (q (q (w 0x1bec2c286790d12 0x25f44cb89c90dea 0x118e36287891462 0x1c5c258c6ab13b9) (w 0x222b4c27f0516 0x207465e45a18052 0x17d62e18ec68bcb 0x28ac1818fa305e9)) (q (w 0x3b8c5364303819a 0x18263ad87ff0d06 0xa646e684631169 0xfac31687890ffe) (w 0x190e7928a7c88c7 0x2e6a344cde51761 0x35dc3ea46d18516 0x1c6e53c8a2b0f2a))) (q (q (w 0x33451589450d11 0x212c49684708d13 0x31c1e4891a8e6f 0x1ffc1ce8dd311fa) (w 0x13a401c8639062a 0x6b45018155069a 0x28c42fd86cb175e 0x15942db83eb0c72)) (q (w 0x1f5c59f8a79181e 0x27a44fe89f50ffe 0xa5c39b478393da 0x3ec1d080cb050e) (w 0x10241e08155062a 0x21fc4798913080e 0x1ffc23183eb0f06 0xe431c858913fa)))))) (q (q (q (q (q (w 0x27d450189ed09d2 0x34643d8429793d2 0x1d6c1e0868f080e 0x18263048a0288c7) (w 0x387c58e85d31445 0x130c51b891b08c6 0x374c30488f511fa 0x18e418a875b073a)) (q (w 0x1f7c50184e90072 0x2cfc60785650f12 0x270c4f687ff0fae 0x1ffc0aa834d073a) (w 0x27d414b8a03062a 0xa5e4eb89e913fa 0x118e1a688d51405 0x190a261c18d0da1))) (q (q (w 0x23d451b8c130a42 0xd343b587ff073a 0x27ac72984f302aa 0x12fc3ad89e908c6) (w 0x27f45018315052e 0xe4a14bc9d713ea 0x27f4501846381d6 0x6241e081bc8c13)) (q (w 0x2ebc17286cb0baa 0x6f62db862b1cc6 0xb9671b81c701c5 0x1f7c2b281bd13ee) (w 0x28c453c8971181e 0x1a4472d89b51376 0x27ac3b58d6713ba 0x1f5c4f68b3f0c12)))) (q (q (q (w 0x1ffc4f48a0301d2 0x7444fe875b0f12 0x6f618c82e105e2 0x3746ef82cb1c5d) (w 0x74406181c70c8e 0x1dbc23143c18632 0x444fc83c113ee 0xb861bd82e11406)) (q (w 0xb841bdcf6f13d5 0x6f64fa89fd037a 0xe4c4fe4297852e 0x2784170ca030622) (w 0x190a14bc29706f6 0x182624a846389e6 0x37415582cb03f9 0x30c0e386470782))) (q (q (w 0x1dbc59f82db13ee 0x7443eb830d01d6 0x34e2155c01113f2 0x27a450184ef078a) (w 0x3dc21e0c9fd0ffe 0xdea368c76b016e 0x27d414b89e50782 0xc543ad8a3c852f)) (q (w 0x27d414b89ef13ae 0x6f41e0ca0313fa 0x280c1558a3a837b 0x27941a0837b0f12) (w 0xa5c4f789fd037a 0xc4451e41bd8782 0xa5c4f781bd13c2 0x27f450189f50eb6))))) (q (q (q (q (w 0x14a42468c24837b 0x275c1a688d4852f 0x27a450189eb13fa 0xf063d489688683) (w 0x249a1a0cf6f0681 0x118a3c1c6950d02 0x28f460989ef0a42 0x6f43b389fd0ffe)) (q (w 0xaac1bd4793892a 0xdea417c3410fb3 0x27f4501882f0726 0xe40aa8dd2905f) (w 0x33427487ff13ae 0x27f44f0834d0622 0xfac4fb48419406 0x13a43b986890606))) (q (q (w 0x217e4798a568607 0x1dcc3448fd10605 0x210442f830389d2 0x1ffc4f489ed07ea) (w 0xc444fe81bd069a 0x210641789e11406 0x17aa42fcd0513ed 0x295c501488d8d4a)) (q (w 0x136c056851e914f 0x1d2c1fb83df1153 0x2e5c2f58ea30bea 0x19d4290864d0bd2) (w 0xd2c58e8c1313f2 0x23d451b819d01d2 0x23cc53c8c0f0ab2 0x27ac7298767114e)))) (q (q (q (w 0x210425f834105c2 0x6f41a68a030622 0x27844fe87ff0ee6 0x1934746434b905e) (w 0x313c4fc84050e8a 0x2d5c2fc85f709b6 0x305c4fb83f70d96 0x13cc0d4826713de)) (q (w 0x3ef417b80c109ba 0x1afc1a5872105f2 0x245c60787df0ab2 0x23cc47b8a2b14f2) (w 0x1e243ff819d114e 0x280c18889fd069a 0x27ac3b38e530ee6 0x210425f834105c2))) (q (q (w 0x6f44f4882f13c2 0x27f41c98a0284cf 0x23d451b879285c3 0x210417089eb114e) (w 0x1ffc1a68a030622 0xd2e41789e113fa 0x27e43a2864d1489 0x27dc1fb8b5709b6)) (q (w 0xbdc06081a9182e 0x1afc1a5872105f2 0x29e460787df0ab2 0x394c45388f31456) (w 0xd343c487ff05c2 0x280c18889fd037a 0x12fc41789e10ee6 0x99c4ee83411082))))))) (q (q (q (q (q (q (w 0xa2c6bf899e837b 0xb9c22687d084cf 0x12546ab854b097a 0x99e19e826685c3) (w 0x29d2173c66d0671 0xf2420243419006 0x16c4ee434b989e 0x27e43b28d9b06ca)) (q (w 0x280c4f580110246 0x275c4fa89e9037a 0x16e3eb8b3f1ede 0x366c4fc837d06f5) (w 0x1e4e0de876506b6 0xf8c2db83eb05a9 0xb6c0618b8f13ee 0x250c50c89e111fa))) (q (q (w 0x2df45d080c1019a 0x1f5c59f89eb01d6 0x27a450189ed09d2 0x27940de805b13ea) (w 0xc6417242d58f26 0xe7c6fa89e1059e 0xa4c3438155178a 0x3a419d836513ba)) (q (w 0x16c3eb8b3f1406 0x27dc31a8803037a 0x1e544fa89ed0682 0xb6c4f042e593d2) (w 0xd0618683110da2 0xf8e16d83190da1 0x131a16acf6f05a9 0x3346d28bb115d6)))) (q (q (q (w 0x280c1a083e313c2 0x10d2263c55f100a 0x139426586cb0196 0x157c274862b07d6) (w 0x71c7228620886b 0x27dc71b86470186 0xe7c16d8283086a 0x24a44b389e11852)) (q (w 0x27e4188852111fa 0x31a454c89cf139a 0x27743ca8c8b05ca 0xcec1ad836513ca) (w 0x20142af89eb098e 0x27bc283800f02c6 0x2cfc0de80e905aa 0x27b427483f50fae))) (q (q (w 0x16c4fa89e91406 0x27ac1ad83e280b7 0xc5407589e113ae 0xb560de8a030622) (w 0x6f2172cb5713ed 0x68c1ae443586b6 0xe842ef827f13ba 0x153c2c9896b11fa)) (q (w 0x27ac21a8f7f0a42 0x3c0b188050abe 0x1e8416a879313de 0x1f5c59f81bd0722) (w 0x27a450189ed09d2 0x3ac1bd400f80b6 0x2dca075c7d7167e 0x220c4f489ed09d2))))) (q (q (q (q (w 0x554075839d11ee 0x35e417242d59406 0xc0c50589e113f2 0x23cc53c82d513ae) (w 0xfd44f689e9073a 0x3c4f2879500b6 0x6f40aa833b01d6 0x26ac1cc42e59406)) (q (w 0x282c4eb80390516 0x554172880313f2 0x13a419d836513ba 0x16c4f48a0313da) (w 0x2782172c0eb037a 0xb545e289d707c6 0x27ac40189ed1406 0x3c4f2833d06fa))) (q (q (w 0xb946cd89f90526 0xb560de805b0ec2 0x30643dd84b91675 0xb544ee86b10346) (w 0x27e41be89eb0a96 0x16c3b082e51b36 0x31a44f7405b837a 0x3c4f289ed00b6)) (q (w 0x152c231400f81d6 0xaac02dc9eb1ca6 0xc4418a89e113ae 0x1d9400784bf1406) (w 0x82407640eb837a 0xcbc42a8b21071a 0x1cd4393848f065a 0x2d3c07e84ad006e)))) (q (q (q (w 0x31ec27783c5190e 0x3c25f89e913d6 0x238c4fa81550f2a 0x23d450c88f314f2) (w 0x280c5c788f71106 0xb542a5860885ab 0xcec3b2800f01d6 0xd944ee835b13ca)) (q (w 0x1f644eb42d5837a 0x280c188831513c2 0x27e450589d685cb 0x27a45018011190e) (w 0xb940de835b13ca 0x3c25f805b05aa 0x99a16ac1bd0eca 0x9f437342678072))) (q (q (w 0x1c5c38986470607 0x1e7c3e0842f08ee 0x171a1aec7d70f3a 0x1e143ab82ed038e) (w 0xdf63b282db0632 0x48439882370bb9 0x24f44b88849095a 0xb4419788e711d6)) (q (w 0x147c085837d13c2 0x38ac34c849b0ae2 0x9fc1ae87cb0cea 0x277419d87650fae) (w 0xd6c4f2879506ca 0x27d44f583c518f6 0x52c1058b868243 0xcbc42a832d021a)))))) (q (q (q (q (q (w 0x2d3c07e87350062 0x238c50c8883095a 0xe6447988f511ee 0x13bc0aa82670f2a) (w 0xc64176414b878a 0x1dcc4fb89e1038e 0x8de3eb876d0ede 0x226451082d718d9)) (q (w 0x12a449c894311c6 0xa0c14881210a42 0x31ec27783c50296 0x3c074839113d6) (w 0x27e43fc87950676 0x99c4eb82d51006 0x27740aa89f501d6 0x6f41ad89e506ca))) (q (q (w 0x1c4a090ca0313d2 0x1c415f82051906 0x11dc2268bdd15ce 0x355417082e90856) (w 0x12542798d57097a 0x99c4eb81210a96 0x1f5c1c889f501d6 0x1d9400789e901d2)) (q (w 0xd944ee835b13ca 0x1fe450181bd02aa 0x3ae16a880313f2 0x152c2798b3b1421) (w 0x23dc4418d2913d6 0x282c4eb828b0732 0x27e407582e50d46 0x55416a87f91006)))) (q (q (q (w 0x280c19d836513ba 0x6f43b2800f13d2 0x27e4008805a81d7 0x3c25f80eb1b36) (w 0xd2a02dc1bd0eca 0x17e436581b9018a 0x26743ea862b1cc6 0x1f8451584f104be)) (q (w 0x1e5453c88050fbe 0x275c18a8c8681d7 0xe444f58123046e 0x20144f48a0301d2) (w 0xd6c4f2805b13de 0xb5c4184121837a 0x3541048877065a 0x2c54712414b90f6))) (q (q (w 0x97e3ca810d0ac6 0x27aa090cf6f0241 0xd044f089d70556 0x99e5018311062a) (w 0xf14760884d16e9 0x275c4f784f102c6 0x1e8409d805685ab 0x112c5358f910fb6)) (q (w 0x38546218b970852 0xb6c16a89f50d46 0x1dbc3b989f713c2 0x4409189f90e4e) (w 0x3a43eb89eb0a12 0x3c4f487ad1406 0x27bc40281bd0eca 0x4ee090826700b6))))) (q (q (q (q (w 0x324216ac3490985 0x3dd42a3854f0446 0xb863b287a105ba 0x2e3c47b88831c4d) (w 0x277417082e593ca 0x27a401c863905aa 0x58c402826713ae 0x16c090813b13de)) (q (w 0xe443eb8a03037a 0x29ac17742d593ea 0xf043c28327016e 0x1e8416e8f7f0a9e) (w 0xb5417284950eca 0x1f5c1c889d70276 0x3c4f481bd01d2 0x27bc4028a0302c6))) (q (q (w 0x4ee090826700b6 0xe444f582370245 0x16c0de8a0301d2 0x46465542378276) (w 0x8dc3b287d31c56 0xb560de87a10242 0x125425b8de101ed 0xb5429085930ab2)) (q (w 0x24944b389d913f2 0x23dc47c88fb1106 0x20140b1800f0bbe 0x27a402d89ef09e2) (w 0x48411b82671406 0x2d6c2a742d58456 0xb544ee81951eea 0x1d943eb83910f42)))) (q (q (q (w 0x4ec090805b037a 0x157407542d5846e 0x245c49287e113b2 0x23cc47b88f914f2) (w 0x27a4501833d114e 0x99c02d89ef100a 0xf8c4f0877303a2 0x1e5409d8121046e)) (q (w 0x102a170c2d513ca 0x14dc31a8ae5005a 0xf246278005194a 0x5fc131866101d6) (w 0x1f843ef8527018a 0x259c3ea899d065a 0x28ac4718a79122e 0x2e3c47988f711f6))) (q (q (w 0x13c44028163067e 0xb8416887950ee6 0x27a450182d513ca 0x744133805b13de) (w 0x48411b83e313c2 0x12ec75a40058276 0xb63d08f7f0a9e 0x35ec29084b90f75)) (q (w 0x198462788f10b2e 0x1f7c131810b0ab2 0x2674196832f0fc2 0x238c53c871b12ce) (w 0x2e3c47988fb1456 0x27943ca82d1067e 0x144fa819d005a 0x12541f189e10ee6))))))))) (q (q (q (q (q (q (q (q (w 0x484133813b046e 0x27bc0b1880509e2 0x280c3eb839100b6 0x1600789e9037a) (w 0x49a007c7891745 0x216470e402d80f6 0x1ee1ea842e80b7 0x108c00483d91c65)) (q (w 0xfcc69386450836 0x2784188839281d7 0x4ee24589408243 0xaac4eb41bd89c6) (w 0x2211bca03062a 0xe4a133ca6b1f72 0x280c0908a03046e 0x4867b789fd13d6))) (q (q (w 0xd6405b8dc905dd 0x27da155c76b05ba 0x2dc53542d595ba 0xb964fb8b3d05c3) (w 0x275a176cf1b13ed 0x352c4fb80350186 0x229467d86cd0d96 0x279421d852b07a2)) (q (w 0x122c6038abb018e 0x27b459f87df06b6 0x1f5c27b8cbf1b36 0xb6c3b284dd07f6) (w 0xcf60608a1914f2 0xcf44f78d610245 0x286444180fd01ee 0xe7447988f511ee)))) (q (q (q (w 0x4840028a0302aa 0x137411b801113f2 0xcf663d89f513d6 0x246e4827f1ddd) (w 0x1aac47e8e890742 0x36244ee89430ab2 0x27bc0b1834918fa 0xfcc19d87651b36)) (q (w 0x140c393876f13ee 0xcec3b28d9b0246 0x1450180e9067a 0x31ec00889f90242) (w 0xcf626e89eb046e 0x82433f86cd1139 0x31c6a588a519da 0x32345a78caf1aa2))) (q (q (w 0x33ec44184ad0876 0x23cc47a88f71432 0x141fd828b0732 0xd0650181550916) (w 0x275c18c865103bd 0x27944ee81550682 0x366c19d835b06ca 0x280c3b282db197e)) (q (w 0x1423e82370242 0x2cfc0efc01113f2 0x20144f784f713da 0x1f5c26e833d0ff2) (w 0x27ac63d89f5000a 0x18432c8c34867b 0x494093842f0222 0x15342a28c071a3a))))) (q (q (q (q (w 0x16242ac85a90a42 0x27da1a0ca191126 0x1f5c3b78b3f01d6 0x1c5c32889d68697) (w 0xe641aec27f0516 0xd042d488f50f92 0x11f440e81550ab2 0x1e7437343418676)) (q (w 0x25c71587130f96 0x16cc573857100e2 0x342a1bec81d0b52 0x3234367838d80b2) (w 0x28643f381271a3a 0x23cc47a8a791126 0x10bc32c835d0732 0x14842a685450f92))) (q (q (w 0x27b407589f706fa 0x3a43eb839103be 0x32fc40e815513ea 0xd0423e834b0676) (w 0xd6c4f2836513ba 0x8dc19e87651b36 0x27ac00889f918f6 0x77e50180050242)) (q (w 0x347436781110719 0x224c3f38125024e 0xe6447988f514f2 0x1f24217835d0cb2) (w 0xdf4290854d0a8a 0x138c4f680eb13ee 0x27741a5834103be 0xcec1ad836513ca)))) (q (q (q (w 0x207423e8cbf1b36 0x1407487d70722 0x8dc63d801113f2 0x5540908765067a) (w 0x12aa075c9eb1406 0x14cc393834b179e 0x27bc091880509da 0x14501815501d6)) (q (w 0x31ec4f5801113f2 0x3344f640eb867a 0x77e26e84f70b4e 0x207471587c9166d) (w 0x275c4a889f6846f 0x1afc38686510c8a 0xe644798a790fce 0x2e9c4f6823706ba))) (q (q (w 0x277416881df0682 0xcec1ad836513ca 0xc443b28cbf1b36 0x48c23e8121103a) (w 0x444fc80050ee6 0x278411bca0302aa 0x3ae4f58c7b01d6 0xd6c161806f0715)) (q (w 0x9c43eb83911416 0x11f438b824d0e1a 0x20745b18ef91b36 0x444fc864b0d46) (w 0x3ac3b0800513d6 0xfcc74442c38242 0x36244fb855904ce 0x1c64393876f167e)))))) (q (q (q (q (q (w 0x27bc091880509da 0x1a8c50187d70586 0x27e4075864b0242 0xb0e00289eb0022) (w 0x72c5d88a2f0b29 0x8dc505872113ae 0xe644ee88f31456 0x9fc138824d02aa)) (q (w 0x1c5c386833b1df2 0x207423e8d9b16c6 0x278418887730246 0x1d84351864b0586) (w 0x444fc80eb0b92 0x141fd8a0313d6 0x275a002cf6f0242 0x4614c829317de))) (q (q (w 0x227a075c04913ad 0x29ba090c20f0d96 0x6e45e0412389ce 0x8de17b82f90376) (w 0x2232126c52919c5 0x15142f242c387ae 0x36842f4433d8f3e 0x8e22780228683)) (q (w 0x33b42ed8de30ba9 0x1ea4173424d849a 0xd2e18c88a285cf 0x1f321bec0490139) (w 0x82c58b438b8d46 0x1e34427438d85ae 0xf0629d8f008727 0x20da1c9c75d0725)))) (q (q (q (w 0x1ed42f8878b087a 0x28dc1c9875d0f66 0x14ec34787b48793 0xf561c98e1f1522) (w 0x10d656c89631bd5 0x15b221ec7a713fd 0xc444f0444f951e 0x118e26e84a88623)) (q (w 0x272256c7691361 0x3ae13f828b01d6 0x27d21becb2d06f9 0x12de0c1819d1a7e) (w 0x1c4c261c6ad13b9 0x2772263c27f0516 0xa9c38944cb8d3e 0x10bc2188a9089cb))) (q (q (w 0x17f420083ec8a0f 0x365454244018c0a 0x3452745479742 0xff403b89c48a9f) (w 0x15642bd8db900ea 0x177e299812487fb 0x17960c281ad17f1 0x7b22f8cc030f99)) (q (w 0x12aa2fcc637031a 0x3b642f84609891a 0x1b361b28aac8be3 0x58c5a78ca90bbd) (w 0x27dc57789f48da3 0x279238dc6310c6e 0x366c4fc4793867e 0x204c79447a993de))))) (q (q (q (q (w 0x1eee19d89ef0692 0x384a3e0c0a70595 0x2b7a3eccae30d5e 0x3b23ffc54d0d6a) (w 0x2d3c092812700f2 0x3f40aa884d1132 0x55409240ed909a 0x20162448a1a9007)) (q (w 0x2182417c883169d 0x2b644f7405b80b6 0xa4c76b484193fa 0xe4c33b484f93ba) (w 0x3242b743938782 0x259c17c89591bda 0x23d447d8a2b0792 0x1cbc391878d11e6))) (q (q (w 0x58c2988a3b073a 0x13b44f743c9800a 0x215622885ae8cef 0x28ec1ce872f1459) (w 0x5341c9488d82c6 0x16b244ec39d0736 0x15b244fccb50a0a 0x143c0988663086e)) (q (w 0x239450c832f065a 0x277221bceb911b2 0x1c4c217856d8d36 0x198e13f84c70516) (w 0x1a6e352864b0e19 0x1a5c2e182250ce5 0x2236405888c9147 0xb4417c8437174d)))) (q (q (q (w 0x1e3c271848b019a 0x2d4c6ac89b2886f 0xf2627683c8914b 0x10da453c8091dfd) (w 0x276a21bc7790eba 0xc411b48ab8c62 0x22341e44031806e 0x15dc7a143c99016)) (q (w 0x30aa446c81708fa 0x12420f48ad902e 0x17f4330886e9193 0x4e41c448d59792) (w 0x1a263bc868891af 0x22a2475c449090d 0x2e9a454c49b0afa 0x1c0c47549118ab2))) (q (q (w 0x334c50a8f530b5e 0xe222d7c77d0aee 0x16bc09c8f5304fa 0x3f7a2d7c77d0aee) (w 0x8041ce452f8a5e 0x136c06085a68403 0x262a475c4890e6a 0x244e33a869119e6)) (q (w 0xfdc06081df156d 0x122439a88eb0b4e 0x27dc3bb85770efa 0x1cbc02e823691d7) (w 0x1ddc03b89131772 0x1d7425589391456 0x352448449178a7e 0x6ec11b8cd90802))))))) (q (q (q (q (q (q (w 0x49c48b829f001a 0x213444c839901fa 0x250c5158a3111fa 0x363425580c91272) (w 0x2cb403b877711d6 0xe0c1c086bf13ee 0x55425f8e071e6e 0x74429f875d13f2)) (q (w 0x3346c644018f4e 0x10044f6848b122f 0x178e2f18bde8803 0x178c07080af19a1) (w 0x1c5c2128515156e 0xe045648091180a 0x22b432885770706 0x27b423e888d1e82))) (q (q (w 0x137427784e313d2 0x27e44f080e90802 0x27a401880fc815f 0x250c4468a2b109a) (w 0x1ddc25581391272 0x1b744fb88eb0712 0x5541c88e071e6e 0xb4429f875d13f2)) (q (w 0x246e4f689e113ca 0x3b543868ac910a9 0x215623b86d90c8e 0x136c55b81df07ed) (w 0x23ac3bb8d8d0182 0x1e94217885513ee 0x2794168891b0e9a 0x27e42bb8cef13c2)))) (q (q (q (w 0x235a0efc9ed0efa 0x11f444686511626 0x27b40ef84ef13d2 0xe4405789e5086e) (w 0x27e44f08589000a 0x79c07e40af93fa 0x23f44268e030732 0x24e44a18a2b1462)) (q (w 0x27dc0aa88eb0956 0x1ccc73088f283bf 0x1ddc1458a2f0732 0x1a9c4c541e78366) (w 0x356c452862713ea 0x37242e38f94911b 0xb3c1ac88d305de 0x2b240f389dd111a))) (q (q (w 0x13746f885b107d2 0x1afc4fb848303be 0x1e9c7038f370702 0x14fc3ae89e102aa) (w 0x2bc19389d713fa 0x15dc67780e90722 0x12aa0f3c77d13f2 0x27dc4758b531b26)) (q (w 0xe645ae8d28859f 0x1b647a084c713d2 0x1e942178477059e 0x1d740aa80e91236) (w 0x15dc67784bf0a7e 0x2794168877d13f2 0x290c1cc42cf93c2 0x27d447986a70c96))))) (q (q (q (q (w 0x2d4c45289dd1456 0xfcc23e89f712a2 0x13bc6f889e907d2 0x279416882cf09ba) (w 0x27840aa80e903ce 0x2bc4eb89fd13f2 0x122c2718916815f 0x27f405781e793da)) (q (w 0xfdc45440af93c2 0x33bc7538545115a 0xb3e3be85771e6e 0x1de44f282d10b4d) (w 0x27b41ad84e3019a 0x2bc5c687a9059e 0x1407489e113f2 0x5ec26a40af8b12))) (q (q (w 0x28ac5188e0282f7 0x147c19a87ce859f 0x2b7a1acc5450936 0x1a644c445af8b5e) (w 0x31444781148f53 0xbe440183c10192 0x1e3c5158893146e 0x1cbc391878b0f1a)) (q (w 0xe7410088f311ea 0x27844fe853f1012 0xd6c2f8411582aa 0xd660028b8d06b2) (w 0x1e400a8031149d 0x49c25480fd0376 0x224c50c888305ee 0x23cc47a88f71456)))) (q (q (q (w 0x27744a882930732 0x27dc168815506ca 0x1e6414e8f968063 0x25bc46683991b4e) (w 0x260c4bd88fd1432 0x27d431485b70bf6 0x10342448d0d18f6 0x2adc4f483e90826)) (q (w 0x13742778df10b62 0x55425180e90062 0x15dc08a8f530d7e 0x27dc4f082d10efa) (w 0x199c36f89f70eee 0x50421785f10cb2 0x14842a685450252 0x27942d788d70712))) (q (q (w 0x9f41c889e106b2 0x2e343be85771ea6 0xc600280af022a 0x28641ad8e5d180d) (w 0x1c84168888113ca 0x3343bc85a7169e 0x2e344f089ed09c6 0x4540188129800a)) (q (w 0xa0c1cc4031815e 0x12a44a188fd01da 0x115c51f83bd13ba 0x18ac69540af82aa) (w 0x19d435289f5078a 0x24e460f8252853b 0xd9c25483599b92 0xa7422b80af077a)))))) (q (q (q (q (q (w 0xfdc564808b1d12 0xe444568a3513d2 0x33bc25f853f05e2 0x27dc1c2877f0aee) (w 0x1e3c5fd84831e6e 0x2be4fe837f13ca 0xfdc4eb8e891fd9 0x28fc4ee835d0516)) (q (w 0x8521e0c2db04fe 0x12ac4d6848d10f2 0x34745a78a19042b 0x238c4498883065a) (w 0x1d7447988f511ee 0xfda206c78f0a7e 0x94a209c4db082a 0x16be6e484578452))) (q (q (w 0x12aa3ccc41301ba 0x1e64244849d06b2 0x9fc38b83c106ce 0x1144229840d0732) (w 0xbc40aa8391015e 0x33bc25f853f0eba 0xe1479b877f0aee 0x1e3c5fd848300ee)) (q (w 0x27f4018837f13ca 0x3441a40af8862 0x3f4093828306b3 0x213444c80ed0732) (w 0xb5c255894311fa 0x55421880af0e6a 0x27f429f875d05e2 0x27945fd8077097e)))) (q (q (q (w 0x46a057c03106fe 0x22b428f83f71d12 0x21e624d8f370aee 0x49c060882f1129) (w 0xf0438b80530826 0x20be29f815504fe 0x28dc09384410f6d 0x55447a840d1126)) (q (w 0x10363c7853f0eba 0x1e6406e8065017d 0x20bc38b83670826 0x27f4251839101d2) (w 0x974196479984fe 0x26d44e088e301da 0xe643cc86750f6e 0x1d741788155081a))) (q (q (w 0x1e3c03b84bf0a7e 0x136a3ccc9fd13ca 0x3634060817b82f6 0x10bc24d87990e6a) (w 0x15dc67789fd015e 0xdfc1c28f370efe 0x2be0188bfb0906 0xa1c088867d0a0d)) (q (w 0xe6468e88030f6e 0x25ec47e8899146e 0x275c4fa811d1306 0x1074328864b07d2) (w 0x554214844b180a 0x4763c7853f0eba 0x1e6638b864b0b8d 0x1e6437f85e31ab9))))) (q (q (q (q (w 0x2adc18285e399a2 0x24408e842f0936 0x16c42d489e91592 0x279405784dd09de) (w 0x1afc4fb80770906 0x381c79b8bfb06fe 0x1dfc2bb8cef13fa 0x22b44f447998062)) (q (w 0x9fc4178c23053a 0x1e9c3c3874d0a7e 0x33bc3d2842f08ee 0xe144fb877f0aee) (w 0x2ef214ec0310fde 0xe6447a840d1432 0xae41b3829d081b 0xe445fd87ef00ee))) (q (q (w 0x14fc3ae82f102aa 0x1e9c4f284bf13fa 0x15dc67787a5085e 0x103214ec0310efe) (w 0x275c5fd84c700ee 0x55414e86d910aa 0x27f429f875d05e2 0x11dc3d389e5097e)) (q (w 0x15dc67787a5085e 0x47214ec0310efe 0x1dc04b8c230d7e 0x24740ba89f70832) (w 0x27a422880df07e6 0x16c42d48ab709a2 0x11dc14e84dd09de 0x1e9c3d289e5085e)))) (q (q (q (w 0xe4407487990e9a 0x1dfc2bb8cef13fa 0x16bc1b342b98062 0x141a1e0c3910782) (w 0x1edc32e811104c6 0xcb419785ff1a3a 0x238c5188893146e 0xf041cc88f311ea)) (q (w 0x301420e862707d2 0x55421484510896 0x27dc4fe853f0eba 0x10ba131c7db13ca) (w 0x24404582630bc6 0x16c42d489e91592 0x1dc24184dd09de 0x2bc1c2837f0d7e))) (q (q (w 0x33bc7038f3717f6 0x1c8c394877f0aee 0xc415c82db0e4a 0x308c35f8262815f) (w 0x106403b8071012e 0x37c1f9891d02ea 0x13444f4845308a2 0x11dc2d885a9156e)) (q (w 0xa7421784dd09de 0x2bc3a687a70f4a 0xae439487230e4a 0xe44074857719de) (w 0x3322057c0310efe 0x8f422088351792 0x27943c781111772 0xc47a389f706fe)))))))) (q (q (q (w 0x122c6c680c71272 0x23f41cc80811006 0x138c42680fd001a 0x301c4a18899024e) (w 0x1d744fc80af13da 0x2060aa89fd0a7e 0x1e3c38986751771 0xdfc5fd89e50906)) (q (w 0x122c01880810db2 0x23f41cc827f09c6 0x2bc4f68c071286 0x27f429f875d13f2) (w 0x151443c408182aa 0x15dc67783871d4e 0x275a057c37f0efe 0x24fc1a58a1f046a))) (q (q (w 0xef43f28abb0036 0x27742d48505083e 0x1aac37f87030122 0x1fdc1c38bfb0cea) (w 0x2b7c44f8c7b13ea 0x3a42a2833d0ae6 0x27dc4f6877f0946 0x301a06fc0af07f2)) (q (w 0x2864451823598f6 0x9fc153839911ea 0x1bc24185210e26 0x2fec3e586d700e2) (w 0x5542518e2b1d4e 0x2e3405789ed06fe 0x57c031000a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1040449),(7,114852675801898520979218492),(8,1139511318622511153),(11,15975186632399147565061),(13,8560226109437932511365),(17,116561655931021),(22,10478164998021380833297),(24,42540468483748987072496514056656977945),(30,69521425950584441127706761),(32,92919001399433),(42,12949938620908582281220),(43,544757697216952384430357348476),(45,22972136430549900365791245),(47,84628386437721898168295441),(54,222654191878160),(61,1053962173867958469),(64,348491517981178033645546426106143679381529),(68,126940162754778232313184264),(70,77380144655277889710121120),(71,633898146455067160037731631249),(82,15975249690491451785235),(86,100065961246871),(87,2854842515467963990745669125234785323321851929),(88,75566940623001154357485715),(90,14295441540),(97,1040432131183288470),(111,2854842515468085692635767417600515560434212889),(113,74356833941526190629372056),(117,515043810768765031977266323501),(118,589384347414081935706465726825494797877273),(128,11275608201),(129,119308287082633),(138,623976790093971126541447790617),(140,986391685037916307),(142,474338907675080858045085931049723109224296665089183837522124030346169626084450320),(144,8620338555198160893675308820422701),(145,871548477969045276132028710937),(148,5192923329947077053607388419391513),(149,7748648030109607269836689311539231),(150,115457138711704186634117151),(154,15975303723791711158294),(155,819743653069250706),(157,38690238400123705085304892),(158,1466500),(161,4990007617582793537179848369430674),(165,3501383068254783296548589424137339392644743172),(168,1765446791144415257),(172,20273120547286420639568012771563290665),(173,129660873150808442737401864),(178,34155733486843122430705681),(184,9298154425228448768153),(188,123158188531864),(189,74357424422005577017344150),(192,129358678485806842428817443),(201,20771398479256599329133785817098108932),(203,8707709976289488478341),(204,1139537714687090857),(207,73753035317168062841823365),(222,38690238400123155195068441),(224,12544308441011691651157),(234,9003096601389707141321),(239,1563317578670782985637122965303325401764713164185511731225),(241,107598678099292685909925924),(243,64682143418242794447626265),(248,732891937394475107832152924165),(249,732891938021731965830582026265),(256,316950433490308703227497349152),(266,31058203361741736067327199088494327988079598690320),(267,222850063218666273810692571149),(282,102767107337354795782152217),(283,6287839162113195319306949784371204),(290,881451091183166767883663024196),(294,32522202727456799511994850879101747558432737738756),(303,945881095413808771765740347423),(304,6789194545579406164101),(307,1062977070777835666),(308,15790908349445820465190),(309,2596462902913983739669896105885744),(315,42540184510210216843025164645447368877),(331,38690238463175749203042364),(335,33851730937318615227285520),(336,122105640140007374858846224),(339,132503030833310),(340,106114751733918),(341,117110539223213),(349,70125113998062017867710609),(353,8892375604549394178212),(354,1080969475564863656),(355,8855234388183685071007),(356,4868352767089857845237123508388004),(357,11074158632),(358,15237587135463569498199),(359,124825649627337668243677225),(362,7969961829224621981798),(368,15369674917),(370,125908377215078),(371,8744815140217403359386),(374,8892326057257448579174),(378,1396146674501730326),(382,107599010140682712871411717),(385,139654017663206),(392,100059920670745),(397,9076834012795984093334),(416,604186074354943536047022768328),(421,8892235967669762031774),(428,386576056485749321542452451610908262768649),(430,633898146602546544174810144813),(445,84),(446,596749970494525567158262571148),(448,17114292368),(453,77380587633871627650638012),(454,11585127268431583092771),(457,63140926257732844216205995947168505886),(458,2576175539736601690325920241811501),(484,309514329408709982977777917977),(486,38387305919409498479771664),(490,7707632599820350306549337466060816),(495,1053968221517553861),(497,117110606323881),(498,5192923331760982463072209833967816),(510,255938077894672781473487965928669798590467973138595849),(512,23295191433355392887826102432903731805868060499993),(513,7969822190145161461892),(521,74357535124988017411506326),(522,74357535088955371766227094),(528,574473094970082794893887996036),(531,222658218901580),(538,2596457943597154655716294309183513),(539,20937876472523666272624326518625460249),(541,12544308436063486623821),(542,16845856894),(545,126941195970631135958433804),(551,38085074460002242498494494),(555,584378427566128470182600147084),(560,274854729019146898384798203934),(561,1531343176492294212),(585,14647120165776485146642),(596,1531274456747122756),(598,70126147164364328548991108),(600,139104396091436),(601,8560320693827207323812),(603,418473606191447136270220582972),(609,132507057627180),(610,846786653983331405525146026057),(613,130307497607212),(617,999917878962077846),(620,7261417110544757609586150143877161),(626,77380144857966262831390878),(640,119310501748832),(646,72845197051657039306326174),(648,124826092304153396034289690),(654,74357940935343790536409266),(657,871548477969045275582340440096),(659,106390195064580722116984864),(663,12544240887017079742541),(667,106390195001530327132381216),(675,3800484194429417726025),(679,21762362033678585266544649),(681,138553499295956),(683,9445732885816805687392),(685,8892303531561723437201),(688,21269615544193951812132519698879668255),(692,633901773564580919038777368617),(694,132507057872940),(706,115457138711704186299146334),(707,1144036915731415198),(714,747653619948109896),(720,13221798034),(723,35666558598352749239410710),(725,2596462902913799249707311642837033),(744,56494482003045594499138172182635757572),(748,13134568226422339960868),(751,10478187529764151230490),(754,15237474508084322050083),(757,1062977070777794724),(760,77380587633871627516330172),(762,9003096604688644874404),(764,732894659137843766874228465702),(772,12544308438262912581717),(783,1071984270166769830),(785,881516071278052979924349296665),(791,911162558709727164258098618413),(801,1098999269854716114),(813,139100503253161),(815,15237564612513200791574),(817,633898146676378560314212753449),(818,129359564199774646644260906),(827,123151275696153),(836,124824837894019089416249369),(838,1139543211641413805),(845,77380144857962414540955849),(847,130307497607341),(857,5192923331761462159491166986043607),(870,1153060609606852781),(872,1967611634693198271838483537666070),(885,126941897095542867908812885),(909,9334957819937474551849),(911,70126220906306276448059542),(923,33853465088905123471802384),(928,8523427187535832834217),(961,1837537374759501869),(969,12482781245),(980,9408979020804519682218),(986,14020102025498287898684),(988,73753035317191154599526564),(989,9408979022444457631805),(990,42706581435730125942261988743508361257),(991,973128469445687188618243383332),(992,11074199592),(993,5192925808548235067940539735605422),(1000,1153060608667254972),(1002,11437553315291949621270),(1004,633901773896676368766358823117),(1005,999917878961954963),(1006,115457138711701987074490459),(1009,1720445434923434078),(1010,633901773896676366566060236932),(1016,9408969999860027023510),(1023,77380661434358720297017517),(1025,10478165000770898051097),(1026,11843760018620756459605),(1043,3800484190580992712742),(1044,1139545960823087288),(1046,8707894651364685938852),(1048,216056316706820),(1049,218255339962372),(1050,47189460020233071477350152784534700036),(1051,220459195646028),(1052,15384967403577287188485),(1053,224852409729028),(1054,164384102629452),(1055,15827612679809471152133),(1056,126039814862691291214872601),(1057,38689205319404632676950041),(1058,3481897),(1059,217706389553168),(1060,3514653),(1061,213858098855952),(1062,3547417),(1063,9482401142298292789297),(1065,3252489),(1068,3219725),(1069,16624242828372074685399044),(1070,3350797),(1071,132506520494182),(1072,215507366297616),(1073,1153060609606779073),(1074,220455168622608),(1075,9003074084491283243209),(1076,224853215133712),(1077,15237393441090730926099),(1078,126034132481866612198375459),(1079,128451984121095870547787811),(1080,124825206662251983023669283),(1081,15680227885003563155494),(1082,519972726879294642015416156919734819078160),(1085,25993897577256564964868112),(1086,3350807),(1089,3449113),(1090,16980549732),(1091,14056815318527750881288),(1092,114852565085398683827576892),(1093,794796194426524534466469371921),(1097,3416349),(1099,216061149134924),(1100,3547421),(1101,128452353245149422426816524),(1102,517282369436115810439498830739282747392025),(1104,130568490019389275818967082),(1106,31133566412662354511020073),(1107,96718677764131257412157481),(1108,5172633493307874108342654270357656),(1109,107598567373788947568500777),(1113,3449129),(1114,13208440776058035019846),(1116,3547433),(1117,3219755),(1120,3350827),(1122,3416365),(1124,70125372288515545213771921),(1125,3547437),(1126,126035018231867610875183154),(1127,127243944051482240049889330),(1128,3481929),(1129,125906632245421),(1130,318055458698229378802318810305425890917779585531789316),(1131,864793395251757217),(1133,3449143),(1136,3547447),(1137,3383611),(1138,3416379),(1140,2580781),(1142,3547451),(1144,1139532766214004890),(1150,3547457),(1151,2761031),(1152,11990951153697100054558),(1153,3219781),(1154,3252549),(1155,2875661),(1157,38689795646745686332481561),(1158,3285319),(1159,2679079),(1160,67400824559821160295317529),(1161,5172611204038682879823947303329837),(1164,3481959),(1165,23295470244396120058218602124877327623713429323801),(1167,33854018603831622046941230),(1168,217710416576588),(1169,115457138711701987275530287),(1170,3481969),(1171,224307486343244),(1173,3252585),(1177,3318097),(1181,2793753),(1182,3449173),(1184,38690238400123704951062588),(1186,3383639),(1188,84628054252212832490905608),(1189,3800421132487614603289),(1190,12617996332616766644249),(1193,8449599696438547857609),(1197,72845197015620544632070284),(1198,12550824068),(1203,3514721),(1207,3416421),(1208,3449189),(1209,107901241636127014692552764),(1212,111527760786504077349240902),(1214,3449191),(1215,8191327264458147430550),(1219,8191345281055680061594),(1221,77077913394053208400593041),(1222,8376952117345945655744008617844777),(1223,334868425006089551617990884467360276324425),(1225,8523395679932774949014),(1230,11437553315291949621286),(1234,302088503152126531267633643570),(1235,544757697216916351233681227817),(1236,2596462902913799015493739787706409),(1238,12544308438262711230483),(1239,2576083919175749546769181778845718),(1240,604184865318429938479321612420),(1243,37783101313559911037632537),(1244,14093889002891697938487),(1257,90673421238057828771725329),(1263,573076383388147243197018627334410191708168),(1265,3763523139640452431888),(1273,61147063951932887628704169165414842398),(1280,153),(1281,24),(1282,732891937394538162075562434568),(1283,108203030288100962167349295),(1284,11342749842),(1286,633902378027517761156006994089),(1287,9445872513900345131201),(1289,3911115109376611991556),(1290,105565600006289),(1291,139103926231261),(1292,3416405),(1294,15975173134797358104608),(1295,3481957),(1296,703177749784870123635600523280),(1298,1026915284316102803),(1299,77380144848955213675307153),(1300,9261301454083842179219),(1301,3383607),(1304,3383655),(1305,287235338559208272290812108841),(1307,3416445),(1308,3121473),(1312,3514709),(1314,1085495068914892973),(1315,106390195055573523063570457),(1316,487303957775044286251988678992109318160400),(1317,767558490878613613991604568089),(1318,7261870194180952373614738944606230),(1319,21762362033678585266511876),(1320,124826092412252981700476978),(1321,7261870196598804012851693942661158),(1322,3121467),(1323,11806492703664571351065),(1324,9076798002144061595846),(1326,886400735498763035597200613417),(1327,500938184535555209020947200148572457467952),(1328,108203177889075699699343401),(1329,3137879),(1330,334877729622493502452318444883589613674581),(1331,3137847),(1332,9076798002144061595798),(1333,15369281682),(1336,9076870067985375895718),(1337,1139545960823275707),(1340,3383679),(1341,106390194929471083827077185),(1342,1745028),(1343,3137905),(1344,7951650389511781086872685796245520),(1345,3121521),(1347,21270183535851542438757256940415844384),(1348,316946805790512660052877729840),(1349,1148557009576886465),(1350,609131183648982553635815882898),(1352,3911115109377417396240),(1353,871547570758171728897123156000),(1354,2548009),(1355,8560320682280992833709),(1356,2596462902913983667603504901062688),(1357,15348087416881559027720),(1358,77380144857964063808299177),(1359,106113677860960),(1360,1253460),(1362,106114550341785),(1363,13134568225872584286281),(1364,96718788444595699400777745),(1366,9445872513899338105005),(1368,11342749740),(1369,869289847181066376),(1370,38689352906866921388449817),(1371,9408839395470833500310),(1372,15369281689),(1373,12544308435513730695193),(1374,1153060609002741948),(1375,77380587633871627650302125),(1376,4990069505214586489921098472521864),(1377,316946805938140662435689111593),(1378,21270183535851542844432479982553694220),(1379,11437661425872262324265),(1380,1450145),(1381,9445881521099666997470),(1382,1044941228033253512),(1383,2924885),(1384,12953542800),(1385,8560320698775009566884),(1386,9445602263833815416991),(1387,106390194929469984315408409),(1388,126035128817739416312709145),(1389,114852675801898520173576237),(1391,9445881522748867313884),(1396,4624706340066071268966884618870844),(1398,1153061708313092311),(1399,1139537714687320237),(1400,9003074085041173471428),(1401,11476934800),(1402,72846340749790159054356616),(1403,17114341520),(1404,139100771778724),(1405,2576175539736601708335370949058615),(1406,9445872510601608790204),(1407,16980598988),(1408,2007164),(1409,1720444885033295959),(1410,8523395679382683590806),(1411,115457138711701986201788447),(1412,911162256478263253401684680784),(1413,8707908163813708046537),(1414,8560118009301436801160),(1416,3121493),(1419,11585127268431583133738),(1420,12654862782119964491784),(1421,12483518610),(1423,128107467563177),(1425,25993897523213369436422148),(1426,92366024007753),(1427,633902378359572664730294550702),(1428,132504104607902),(1429,9039945045842593243305),(1430,132503030800542),(1431,9076811514592278274246),(1432,9076883580983483097286),(1433,77380587593335932066791632),(1434,9408979020804519690448),(1436,75566387153117803982545065),(1438,1040457422299799716),(1440,1098984424501346468),(1441,1031430430090625177),(1442,121506639339666),(1443,14832353435),(1444,1139543212447015105),(1445,267426182051991750787713048617),(1446,7708197101385844351988185782779940),(1447,10330573033782443712534),(1448,69823915520289693616095378),(1449,11437445227251558137897),(1450,1040457422434017446),(1451,14093889002893577429095),(1452,34155954888303855178162201),(1453,9335110950025413599396),(1456,73753035317191153861034117),(1457,9445872506202757030113),(1458,3514649),(1459,128655344099495),(1460,93696104717478324525719593),(1461,77380144848943669944123561),(1462,77380144848956864553558185),(1463,10330613578823473766408),(1464,73753182900152593737392292),(1466,84627943648310134728556569),(1467,1531332181376041045),(1468,84628386424220446141784089),(1469,267425577441670136964386725924),(1471,881516070650823149021779632196),(1472,881516070503235678486194061348),(1473,3300651856152882949797695300215089977597427716),(1474,1531279405153427529),(1476,107598567396306945705582628),(1477,287236245069096510587331256361),(1478,16980598910),(1480,968375087236694163),(1481,871543943390394556651951104032),(1482,2393542236975084175347634990661640),(1484,1031430430157848745),(1486,27203635112165480195047428),(1487,185270796533776),(1488,1531279404482338889),(1489,114852675792889672457035836),(1490,10330613570577136689177),(1491,28412966877249369411043353),(1492,871548477452536442067221741593),(1493,115154464449364470646194244),(1494,106114751766686),(1496,11437373169657520209945),(1497,21270183520995355678841388287092293680),(1498,21270183535851543029098096696446263337),(1499,4722929481207283073083),(1500,309521886043754414385807376444),(1501,9076766473646993752159),(1504,16624427273292065200537604),(1505,1531291499445813333),(1507,12544348973408136634450),(1508,3800475185030400983044),(1509,32644834507279763577151561),(1510,309517654655852345188011106340),(1512,15237582615369187237914),(1513,74357129229057803381031049),(1514,316946805790512660052273602585),(1515,21269432945554116374103402128552935432),(1516,14020097521899197440060),(1517,14020102025498824810555),(1518,13423091849),(1519,130307564798179),(1520,70125113957525223174881433),(1521,84628054391824972708519944),(1522,14093884498194169864286),(1523,108203546837467422882455593),(1524,9408942992007232037030),(1525,70125113957525223174881425),(1526,8892235968219517862033),(1528,16040427691),(1529,77380661420849022000488670),(1530,911162558709718157058575507504),(1531,103367511405016791560798230),(1532,124825391170226766032961571),(1533,17114259600),(1534,12953510032),(1535,8560284664479895593158),(1536,9076793500193768792262),(1539,12544308438262644121625),(1540,74357461315493724436447433),(1541,77378373745322217379725465),(1542,9445872508951737442492),(1543,14093889002893778796638),(1544,255044061096568090691824443433),(1545,114852675801898521180471356),(1546,139650460467345),(1548,9335178527112722612397),(1550,38387305910397901178519568),(1552,1085495068914647213),(1553,9445818464106203160752),(1554,316950433490340241070950596668),(1555,6936768500368374268037),(1558,46525028593736398275396635206265077785),(1559,732891939128536614101445804040),(1560,812119194395164532798566768648),(1561,6789181034780523896965),(1563,1112518865702125732),(1564,7674638256168252801157),(1565,93998336303003415255498774),(1566,8781695141208057897161),(1567,7708157487304587255841588087791676),(1568,13208364209366676987945),(1570,126456052408487),(1571,12544200349672429658117),(1572,314463368523486144181328592904),(1573,314470925933374892578030592041),(1574,16624242828369326241873924),(1575,38387305919409498815537198),(1576,146090526637718666236546646020),(1578,125905424130194),(1579,767561209928672056132652630020),(1580,9445872510600199241901),(1581,2109625631354857354086432249266212),(1582,15237587135463569670254),(1583,15237474506435725770793),(1584,8523427204579471048872),(1586,71939646596774211337511113),(1587,972895723387936791),(1589,107598567364772951415431204),(1591,5679292583093809250455823604457476),(1592,74357498236005667501949096),(1593,732894658104826098746225098777),(1595,1139539913710731452),(1596,14093889002892973367355),(1597,15302557813),(1598,12544308441011288948761),(1599,2596462901100410520285368350539812),(1600,1878051628054650948),(1602,1080995318115123374),(1604,881448370804924729788666847273),(1606,124834135183648175243829307),(1607,30528955996465790573682713),(1609,19275996696640531701773554442528407620),(1610,19275915559573569796012425065751937032),(1611,33853834064321745101848592),(1613,147891428212812),(1614,973123633853098195695608438866),(1615,141304359002208),(1616,141304223744096),(1617,1531272257522507853),(1619,8191345279406278180960),(1622,106390195001530327400906769),(1624,1098984424568447140),(1625,107598678076773038303813667),(1627,108205022599515166275854434),(1628,1139541013557977306),(1629,10330573028833634754577),(1630,9445872513900143747292),(1633,945860546884928576610464948307),(1634,4103511359879034376755541690397597659153285136),(1635,732891939054749633958316810245),(1637,767558489697981452629196275716),(1638,732891937394538163725098360867),(1639,9445818439364976763040),(1640,9408938480160462266546),(1642,9003074084491283210404),(1643,6896623451315812193668778406117461),(1644,1396170314068975654),(1645,940873120095352198418110578765),(1646,114852675792889672456904781),(1647,115457138711704186634772587),(1648,881516070835308604157183205401),(1650,126034354072504369630486533),(1651,1031430429889413293),(1652,9445872510601272983739),(1653,9076798001593969074199),(1654,3726688208735562776580),(1655,9445881518900375281886),(1658,84628054252200738265702408),(1659,1711438235534270523),(1660,12618144956902162473030),(1662,14462751817976563679278),(1663,11031657420266587078702),(1664,106390194929469984315006999),(1665,9445881489759491432608),(1667,115154464377298079441371204),(1668,1715922041469313092),(1671,38690312124033660141101094),(1672,9224480056518695936147),(1673,316951037621258178709802115113),(1674,12544348973407935283225),(1675,127243427479589534390984772),(1677,37783101264013718066782233),(1678,10478164998022051913753),(1679,106390084321065884673318929),(1680,19275915537287626663686616996913905672),(1681,2596457951153752788644606587347012),(1682,316950433490412303612790734873),(1683,8523368657784315240595),(1684,10330559527382212223001),(1685,20771662155537440301522509057554415676),(1686,7221379650771432515789579843346473),(1687,12581075805825126285320),(1688,2352977417163207235220784388685832),(1689,107599010100150317097525289),(1690,9445818439364708245664),(1691,1115653860228999157785186401443844),(1692,4722929481207282958395),(1693,316950433490380778415399182396),(1694,4686036006804967432240),(1696,2596457951153310035264936822022185),(1697,2892057),(1698,21270183535851543029125133690326188080),(1699,2576175539736601717350269737992240),(1700,216057726263300),(1702,12282388612),(1704,84628054252205136379322373),(1705,963870387829194903),(1710,72846340934460285912645768),(1711,12544308442111605907481),(1713,38387305919409498479984711),(1714,500951473975629049350865408352281589841936),(1715,1098981125765046441),(1716,1032479775680781205898776838204),(1717,7261360160768445546277880891457540),(1719,37783433390990830384554016),(1720,2292179711696774707174586754400281),(1721,14093889002893308862555),(1722,9445872508951536042110),(1725,139104127590618),(1726,9445872510601608519853),(1728,304564685535939171768556896278),(1729,10330613578273718198297),(1730,1139536612759584937),(1731,2393557092557860895834081910267926),(1733,118788399289918562383347716),(1734,309511609325692414004578951190),(1735,883923342897642492283918254105),(1736,255046176864330879080394727460),(1738,2810197),(1739,292188911588520834529724375110),(1740,2393542227604802178607948161531912),(1742,77378373745326615426236561),(1743,911162558709727164258098479149),(1745,93694813427370517996896260),(1747,7221379653189726930926950045884493),(1748,106692426519498124581150807),(1749,124825944802264998271008838),(1750,1042378157802076468892043608100),(1751,76473634987717077598093490),(1752,881448370804924729788667109449),(1753,1265562078732263492),(1754,945824577578231379250620252176),(1756,103367511432038939215175750),(1757,1139511872741286057),(1758,4686035998007800537148),(1760,1026942225304035460),(1761,100066162573463),(1762,74356907868128918665347224),(1763,1098984424232820900),(1764,11611185298),(1765,316951037953344632775013613606),(1767,111225861386506744732852297),(1768,4949363557517741877743395512426564),(1770,309517956776577236010113679376),(1771,38387564236874176417480720),(1772,114852638899398226503106620),(1773,12544308442111270363204),(1774,8523409190180961575081),(1779,12215189671),(1780,16624611794784794387357705),(1781,871548477895258300936567914521),(1782,106390084249006641368277017),(1783,100065759912082),(1785,37727754299303043124454777736270461246021935972390),(1787,38388006967746293205008420),(1788,8449514110450958409861),(1789,10330901809199625478152),(1790,316951037030890310756991287321),(1791,114852565071885136032399420),(1792,9445818464106941120593),(1794,9445881521099398504607),(1795,9408965510005838848215),(1796,9076883580983483097254),(1797,8892375584755768672420),(1798,1085496718316462281),(1799,596743925312056704696082268300),(1800,9335115478367811158212),(1802,1139543212379906244),(1803,108203214755541699262816303),(1804,8560081976655388672039),(1805,886403455877045606638934573094),(1808,126035239624317294332280917),(1809,1126021967399051411),(1810,11585104749883086446618),(1811,84628386370167903757795353),(1812,1139543212782469324),(1813,139104396091610),(1814,2596457951153752739106110197694496),(1815,8560118005452542083217),(1816,12544348983853429989401),(1817,1026937276964839561),(1819,16577388646),(1820,135801967747167),(1821,562166743172481012388667231381406129405982),(1822,100067035119783),(1823,108203214796077944535818278),(1824,11437553315291882373142),(1825,14056991003448674394150),(1826,1022438076189417623),(1827,1878071421746978875),(1828,15385107025613915070489),(1829,13208440776058035019814),(1830,107598678099293235598630948),(1831,13134644792563942072356),(1832,2535603288354815978322932972093485),(1834,15053106174030913511514),(1835,1067478470241067140),(1836,4807505549160268381303404256886916),(1839,38690238463174099734249532),(1842,111528129788949442427977820),(1843,8560194582591138570249),(1844,9445818464106941382831),(1846,8449545644995675234437),(1847,309517654213071936777011822651),(1848,2596457946922032773125039213584444),(1849,1148547113099509926),(1850,262473817026202119246169915396),(1851,2924887),(1852,5192928284428498142170624722452692),(1853,37783433354948290812723260),(1854,37783433354948290946965564),(1855,116561924391109),(1856,9076766473646993825942),(1857,1148557008570163405),(1858,9076626847213796245663),(1859,107598235323386772274618404),(1860,999917328065290387),(1861,4523294292652275871687161158500384),(1863,126035128930346452313145404),(1864,15385161086952794718268),(1865,14056995514745554264123),(1866,4685981958111478079561),(1867,70124818809616195195641989),(1868,8449514115399230496932),(1869,13245338775502333993019),(1870,77380587633871627247984828),(1871,1085496718316232877),(1872,1031433178601300070),(1874,619040748924427585254398984346),(1875,633901773896676373714362441946),(1877,4381530368342877992108847482945672),(1878,4381530368342878032642343640907921),(1879,11843206042877214007318),(1880,114852565058374337016070204),(1881,77380587633871627247648941),(1883,7969822190145161552008),(1884,2474741203356510683298540957351961),(1885,732894659211671279963491057700),(1886,135805525647535),(1889,132507057823962),(1890,14056995514746158325863),(1892,20771662145633012960815346511126167597),(1893,9445872508951938695356),(1894,2596457951153199170125421045161996),(1895,12544348973408136634436),(1896,77380661380311127393173680),(1897,132507057733676),(1898,9445818464106941358256),(1899,141295700803680),(1900,9445872513900344877244),(1902,138554573095021),(1903,130870057148278909912268808),(1904,126034501659974905216278596),(1906,1085493417231065254),(1907,9076798001593970114583),(1909,9445872513900546457788),(1912,11437445227251558064150),(1913,124825317342716425280978979),(1914,103065649051647038205034588),(1915,21270183535850635891957489159732084809),(1918,940873120095352198418110316589),(1921,4259616578595242576904137140858246771178192912),(1922,4990022472863264961743147561582738),(1923,115154169283443242643923012),(1924,107598235323386772274356229),(1925,1139536612759625897),(1926,109957136162841),(1927,125907571875986),(1930,881448370989410184924271845417),(1931,13134617770966043172905),(1932,881448370989410184924271812644),(1934,8560230603689764896913),(1935,2535603292889062655207477997092889),(1936,4949479940807540128452388091789458),(1937,103065464543666207076425796),(1941,6789181034780523905169),(1942,1139541012484030637),(1943,77078097884011944036024486),(1944,77380587593335931865243849),(1945,446467747433240150984278497232619707695112),(1946,77380661380311127124738249),(1947,9408965510005369086167),(1948,9445872513899673854140),(1949,633898146455031147735266369681),(1950,1441220606745387064),(1951,32154463441854623898315459030581878920089226690576),(1954,75566940623001156840734867),(1955,15436791927),(1956,1022577162761933733861903810598),(1957,2292152473388800928571324677595168),(1958,1148549312122929356),(1959,131950053400641),(1960,74357719596934553090203814),(1961,9408979023553500029150),(1963,905319193217540233),(1964,106692426240240859199438880),(1965,77380144857966264442298513),(1966,35969528098685031969103940),(1968,96718788444595699669467183),(1970,77380144848956864553558161),(1971,1351826),(1972,119307280056392),(1973,9445872513899338145965),(1975,213),(1976,1098981675520901266),(1977,1153060606855192764),(1979,5192923331761572853466408125366472),(1980,14647169680630219948036),(1981,8449595177444012556453),(1984,314470321470447076363901190160),(1985,21270183535850636002678485998635655228),(1987,9335097462319832662180),(1988,95207409831694566920175666),(1989,1022577162761956225468539854875),(1990,13134644787066249257001),(1991,3137877),(1993,9224444023324234522794),(1996,6789194545579406016648),(1998,116554742833239),(1999,125732122559045669837373448),(2002,109958210052137),(2003,105565331456057),(2007,7748648030109607269836689311670319),(2008,93696436957031684236566569),(2009,871543943390394555002683662368),(2011,63473233261631437804505800170933567504),(2013,9335106469518751998149),(2015,13023977812529401692192),(2017,2576106208746360424797226668498987),(2020,8486502191785355837590),(2022,132506788896870),(2023,128108473950310),(2026,84931540328937024473808938),(2027,21762140645721505917902852),(2028,574473698178451860764287598728),(2030,871548477452536439869004161056),(2035,1607835650412421188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2459797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc2b98bf301bd 0x144fc8081171a 0x3342040c0310efe 0x46c1718e890c1e) (w 0x30a057c49b0a3e 0xdfc4f2426385b6 0x2024100878f053b 0x1d5a100c15513fa)) (q (w 0xa4c16d8399100a 0x335a15cc77f13ba 0x23d463d8a6b1432 0x1d5c1cc82b9093a) (w 0x148416d801106ca 0x199c33785f10f96 0x1fdc1c286e3085a 0x1dfc0aa84a30aee))) (q (q (w 0x2041008b8d0dd2 0x3f5a19ec0050062 0x393407e83d10312 0x25bc4418abb1156) (w 0x23d447b80c71432 0xa4c2ac83991b0e 0x27d44ee87f716b2 0x3a0c3ff86e318f6)) (q (w 0x1dfc0aa84a30856 0x2041008b8d0dd2 0x122c7a389f7000a 0x1dc1c2833d13da) (w 0x35921e0c03117f6 0x23e4363892f124a 0x14f41cc8a91112e 0x277415c82930a56)))) (q (q (q (w 0x1a84334862916b2 0x32c63d89f50cb2 0x15cc6c38d7b085e 0x16240aa84a30ab2) (w 0x1dc2458005171a 0x1fda206c67517f6 0x19d41e0840d190a 0x2e34374877f15be)) (q (w 0x27dc00280810402 0xe1419e8f4713da 0x84454843c18062 0x1c8421f8a13065a) (w 0x12a40878111002a 0x200c0938c071786 0x238c4498a191a3a 0x441cc88f311ea))) (q (q (w 0x15342a2842f0cb2 0x279403b83c10a42 0xcf44f6837f17f6 0xc4040820102aa) (w 0x8240db8872867b 0x1745488a130783 0x4441b289dd00c2 0x34744018127021e)) (q (w 0xe6447a88f91126 0x148432c87cd0022 0x16a435f86e30cce 0x15dc4f280770fee) (w 0xe141bf8bfb08fe 0x13bc27189e913da 0x5544fb833d09ba 0x8045c686e90efe))))) (q (q (q (q (w 0xcf600280310102 0x23d431a83c51dc1 0xa4c27b839913d2 0x11e44fa89dd0b52) (w 0x19d42bb8e830ffe 0x2bc217440d95be 0x2fec1bf8387081a 0x1dfc2bb87f70dbe)) (q (w 0x15dc3fb86df142e 0x3c544eb40af8efe 0x3040638ced04c6 0x2aec5a7852b07a2) (w 0x28644b78883180e 0xa4c1cc88f511ee 0x27b421887ff13ba 0x2e340aa833d015e))) (q (q (w 0x80456f8675000a 0x128c63d80310102 0x3c5c6dc440d93ea 0x3f41e883ef0076) (w 0x25bc4418abb1742 0x23d447b89451432 0xe64484885111e6 0x14ac29e8293112e)) (q (w 0x171435082b913ba 0x1dc206842f0cb2 0x35ec5fd8c7b13ea 0x17cc25185590ae6) (w 0x55419e80af13da 0x80456f8005171a 0x103215cc0310102 0xc404082011d06)))) (q (q (q (w 0x29ac78785ec881b 0x1d5c4f4849f0c82 0x1ae44eb85c11a52 0x30416d836504c6) (w 0xe6447b8883169e 0x1b7c206842f0022 0x1f3c56f82b90fee 0x2e3419e86e90efe)) (q (w 0xc40408201000a 0x8441fe426382aa 0x1c84196843f1426 0x3f4088800d0e32) (w 0x34742558bc30952 0x28644418803024e 0x27c47189451126 0x128447988f511ee))) (q (q (w 0xb6c0088daf0732 0x1fdc1c2837f13ca 0x151421786590dbe 0x122c13185210a9a) (w 0x55425180af13da 0x2041008b8d0efe 0xcf42f980050062 0x1fdc2a68f4c815f)) (q (w 0x11fc2bb8b2f0b52 0x27a44f68bfb07e6 0x2bc26e84ef09c6 0x8045c6877f067a) (w 0xc600280310102 0x20642088f51e79 0xe22057c9ef13fa 0x147c19a8b1b022e)))))) (q (q (q (q (q (w 0x2bb424d857d0dba 0x45e3e78adf1c56 0x8064f282d1046d 0x1c4c137835b0711) (w 0x15443e684470fea 0x128c2be857f1c56 0x145c68129022e 0x8461c88031015e)) (q (w 0x27741ae85091f91 0xd6c1c4814106ca 0x1b741c880e90946 0x140578b8d0fee) (w 0xd6c10042638efa 0x49c07e800d00f2 0x23dc51588931106 0x98c1cc88f311ea))) (q (q (w 0x55476c86a9088e 0x45c4f785330cee 0x2bc0028b8d0252 0x27843bb83910062) (w 0x1f32100c9f70422 0x145c6826386b6 0x3f6215cc031015e 0x105c075806b0042)) (q (w 0x275c26d84d507ee 0x277408c856901c2 0x1aac3e487030dfe 0x5e41c083830572) (w 0x1b741c8811701d2 0x126c0028b8d0fee 0x8446778201085e 0xc405781290efa)))) (q (q (q (w 0x36b444a42b984fe 0x6e40c883d11442 0xb443bb82f7046e 0x28840dc8604867b) (w 0x236446e88931232 0xa0c14885b7067a 0x1aac35189dd13ea 0xfdc20887170cea)) (q (w 0x136c20984d507d2 0xae44f283890282 0x19dc0aa839104fe 0x27843bb89ef0a66) (w 0x2e343fb86dd0d7e 0x804217849b000a 0x1df44fb821119de 0x6e601880af0252))) (q (q (w 0x8dc390873518f9 0x49c07e800d00f2 0x28ac4498a191106 0xe6447988f511ee) (w 0x5544fb87770372 0xc44f785330cee 0x323c4eb41b993c2 0x308c79a8b2d13d2)) (q (w 0x27d47158551088e 0x1b6470286b315da 0x128c1c881170372 0x4a40028b8d13de) (w 0x3bca08bc031015e 0xec10981b5030e 0x352444b886507a6 0x256448288531066))))) (q (q (q (q (w 0x15bc0dcc95712aa 0x14dc00680c50a1e 0x3f45c985931a02 0x177c09384a9169e) (w 0x224c50c888312ce 0x23cc47a88f711f6 0x27e44068165073a 0x278409484bf022e)) (q (w 0x14cc33b8155000a 0x45e01880af13de 0xb8c094c5c719a1 0x15f428f83351636) (w 0x35d434c8e2b0936 0x308a100c7cf15be 0x128c2be85510fea 0x84613f803113f2))) (q (q (w 0x8f411786651521 0x2f24109c9dd0506 0x444087801506ca 0x49c68e8bc30952) (w 0x2d944498a190bbe 0x27401580fd1102 0x554218844708a6 0x8de13f80770a66)) (q (w 0x104c28484110e2d 0x84a11ecab709b6 0x2f0c254843f06ca 0x16d44498a19024e) (w 0x33444408b65021a 0x3041828b4f0da2 0x10bc285849b047a 0x55425187cd046e)))) (q (q (q (w 0xe4407481790cee 0x1dc4fb89ef0a66 0x33bc13f820117f6 0xdfc4f287f70d7e) (w 0x1401880af171a 0x1812109c1170efe 0x1ac1f480211c32 0x27a402480eb083e)) (q (w 0x31f45c283bd0e4e 0x3b44a189830952 0x15a414185b713ae 0x1bfc4ee8c7b13ea) (w 0x1aac35486a30e06 0x8443fb86bf0426 0x19dc0aa84a304fe 0x14cc1c880e902f2))) (q (q (w 0x27dc3bf82f113de 0x27e41008bfb097e 0xc40578b8d022e 0x52c14e40eb800a) (w 0x35443b885900c6 0x4bc050843f002a 0x49c5e184a9169e 0x224c50c88830bbe)) (q (w 0x23cc47a88f711c6 0x2fec03b80eb0732 0x14cc33b8155097e 0x45c178803113de) (w 0x2a9c065854e81ab 0x287c5a780fd024e 0x250c49f884d1132 0x301c14582830522))))))) (q (q (q (q (q (q (w 0x1aac63d89f513ba 0x128c56f8d750cea 0x14cc33b8155000a 0x32e01880af13de) (w 0x3ae28983870b01 0x275c18c8a270b8d 0x14544ee87570516 0x8dc21782db06ca)) (q (w 0xdfc5fd86bf13ca 0x1f340758cef0fee 0xe4407481790cee 0xc40578b8d13de) (w 0x32c08b877f000a 0x27e44fb80d513da 0x287c55389e88197 0x2fec4eb893f0ab6))) (q (q (w 0x31ec4fa828b180e 0x19d435586a313ba 0x2bc4f785330196 0x140c4fb89f9022e) (w 0x27b401884a301d2 0xcb2065c0d507f2 0x27944ee8111173a 0x1a8c3e6837f06ca)) (q (w 0x10fc00a872118f6 0x2f0c2548b4f0142 0x220c2ef8127180e 0x23dc47188931432) (w 0x32c1cc88f311ea 0x55425180d513da 0x2e344f785330cee 0x45c0028031015e)))) (q (q (q (w 0x38042c840cb93f2 0x24f44eb89650c8e 0x3ddc4fa8b85191e 0x14cc2518b2713d2) (w 0x385411a40d58db2 0x354405083bd0296 0x34745e184a9169e 0x224c50c88830bbe)) (q (w 0x23cc47a88f711c6 0xa9c1cc89d713ba 0x156406a827f165a 0x2fec3fb89e500ee) (w 0x1b64702838506fe 0x55425189f90196 0x2e344f785330cee 0xbc40028031015e))) (q (q (w 0x297a065c1170efe 0x275c16283650e36 0x39e404e86bf0186 0x156422c8bfb0fee) (w 0x44060802b13d2 0x29ec2cb805305b6 0x49c5a780fd1726 0x224c441892512ce)) (q (w 0x23d447b88f911f6 0x32c374880d073a 0x2bc5c681170efe 0x1425189ef0a66) (w 0xc40bc867702aa 0x2d3a018c39101d2 0x308c2a840cb9276 0x27d206ac7f50a26))))) (q (q (q (q (w 0x194432689e9078a 0x2fec4f2898b1a72 0xc4413f839706fe 0x3ae18a89fd13ae) (w 0x64c0be81b704d1 0x43c0888a910026 0x200c0938d1d0bb6 0x1a3c33e8899143e)) (q (w 0x250c49f8a411226 0x16dc1e284a91a56 0x193435f89e913ea 0x1e3c38986270ca2) (w 0x279403b84831316 0xe1c1bf8bfb165a 0x275c188815501d6 0xc544fe853f0eba))) (q (q (w 0x85c25440138062 0x24f419681271a3a 0x123424788e31132 0x26d44e089bb0e6a) (w 0x1dc3c787b71772 0x19d41bf8bfb13ca 0x27f43ae853f0026 0x4e018831102aa)) (q (w 0xafc7158ed11d4d 0x2e345fd80df0906 0xc4400289f70026 0x4e018831513ae) (w 0x4c36c86471419 0xc4188831513ae 0xa2421f805a8027 0x22641cf81271a3a)))) (q (q (q (w 0x34e46b789c111fa 0x279403b878f19ee 0x14fc7a7837f17f6 0x16e4fc81550eba) (w 0x15dc3ab866f1ea5 0x301c25589ed0912 0x15142a6842f0a42 0x284c36383c081bf)) (q (w 0x44402e80611522 0x200c0938d1d021e 0x5544a1893f1132 0x2d8c0ce85ee81d7) (w 0x12a406f83bd18f6 0x1514217865901d6 0x128c3e585210a9a 0x27e400889f70efe))) (q (q (w 0xdfc4f2865b13ba 0x145c68bfb00ee 0xb6c009805b13fa 0xc4188831513ae) (w 0x1d5c05584a081bf 0x15dc2b98d7b17be 0x2e3406f8c850fee 0x14251805b13fa)) (q (w 0xc4416d83850efe 0x2fa02dc0310026 0x27744f68c331722 0x1e3c5db8d6f0916) (w 0x128c074875d1e9e 0xc544eb830d02aa 0x3d4206fc9f90622 0x36bc73987f7099e)))))) (q (q (q (q (q (w 0x16a2075c6df0b8a 0x181c23c8757099a 0xb2c79082c90d72 0x15dc6ee8b911ea6) (w 0x196c5fd80c3070a 0x71c0758a1715be 0x38c4eb877f05b6 0x279406f89fd171a)) (q (w 0x16c0e3837f17f6 0x141c880e90026 0x1dfc18a89d7061a 0x4e018831105b6) (w 0x39c46e8869113b9 0x19344f489f5078a 0x16e4eb830d0ca2 0x49c029803d0139))) (q (q (w 0x27044f6889917f6 0x19d44a087b50916 0x275c188805b0e2e 0x15644fb839102f2) (w 0x23d41cf827f086a 0x21044b1859708b2 0xc544fe880b02aa 0x4c4f7853301d2)) (q (w 0x32dc06f405b8062 0x25044f287270e62 0x1bb4377837f17f6 0x165c02d89f90de2) (w 0x23d44bd8963073e 0x5544fe88411016 0x4c4f785330622 0x2b0202dc03113ee)))) (q (q (q (w 0x134c1658307007a 0x275c28483f70fb6 0x12045b540eb85b6 0x24e41f58daa81db) (w 0x18ac5c289ed1e8e 0x16dc07689e901d6 0x1fdc35f8a2713ea 0xe1c5fd8b2d01aa)) (q (w 0x1dfc25180e90f96 0x3564eb89f713de 0x2f2a075c2db0251 0xfe42ad89e90c56) (w 0x2fec075850313da 0x1a6471589f50b6e 0x3a406a86750d46 0x3564eb89f70946))) (q (q (w 0xa4c2ac8fbf0b25 0x3544fc8e79101a 0x16c5c6865b13ba 0xc340aa80050946) (w 0xc443bf831513ae 0xc400989ef0a66 0x2cb478e871480b7 0x140a06ac6d90c8e)) (q (w 0xef4504842501ba 0x192425482c91e3a 0x23d44f48a190092 0x196c008839f1512) (w 0x27e406f880d13fa 0xdfc5fd89e501aa 0x16c0e380c31d0a 0x3a400989ef0a66))))) (q (q (q (q (w 0x1dfc0aa84a30722 0xc4418682db070a 0x4e018831513ae 0x393408781111ce9) (w 0x25bc34388031b4e 0x25ec4ee88991432 0x17fc32c82531306 0x1afc3718671190a)) (q (w 0x1fc42db83e90fee 0x279463d89f5083a 0x9c0d483070c4e 0x8141bf800b1bf2) (w 0x14844fc80bf03f6 0x16a428680970116 0x1244fb82cb0b62 0x37743ed806f08fe))) (q (q (w 0x27a44f6857717f6 0x137427784e30cee 0x275c3bf83850026 0xc418683150622) (w 0x2102009c4a301d2 0x6e2018c811102e 0x12a4287856f002a 0x28409981271726)) (q (w 0x14cc6c1888b0bbe 0x2d3c07e8a7b0a6e 0x454409867713de 0x220c4b3803113f2) (w 0x23dc47d88931432 0x27841ce88f311ea 0x1fe40aa80050622 0x27f467b829c80b7)))) (q (q (q (w 0x23d451b805b1026 0x25e3fc8155073a 0x6a41e9818917f1 0x2774481883113ca) (w 0x196c428837f0616 0x1dfc4eb803b0632 0x5f4196403b85b6 0x20d40d682d71d76)) (q (w 0x279404e82c50456 0xec0e8837f17f6 0x23cc471839113ee 0x14c01588f71166) (w 0x23d44498127001a 0xee4fc8459073a 0xb5c60382150659 0x8ac577883518f6))) (q (q (w 0x2fec4f2809d058a 0xb6c01d80c306fe 0x14c00689e908b2 0x2e4c2cb84a91786) (w 0x284099802b024e 0x14cc44585df0182 0x2d3c07e8a7b0a6e 0x19dc0bc89ef015e)) (q (w 0x220c4b389f9012e 0x238c4498a190062 0x23cc47a88f711f6 0x128c1c880e9073a) (w 0x16c17887f902aa 0xf420982048063 0x122c4ee89ed0562 0xc1c25b8d6f0912)))))))) (q (q (q (q (q (q (q (w 0x279406f878f176e 0x27dc1bf87ed17f6 0xc343bf87f902aa 0x3b5c40b89d700b6) (w 0x27f43ae80050b12 0x4c01883151026 0x2fec06f89e48077 0x275c01d81c706fe)) (q (w 0x204c4fe881700b6 0xee0098031062a 0x215c4f28d1d1095 0xa4c14480631ace) (w 0xe7c0938da7109e 0x23f444c893d12e2 0x3b743da89c11376 0x1094313864f13ea))) (q (q (w 0x11fc05f800b004e 0x2fec3ed80770092 0x138c4f489ed0aee 0x14fc01d84dd09de) (w 0x205c76b89fd0eba 0x128c07485891026 0xc343fc8155000a 0xc418a89d700b6)) (q (w 0x8bc14f403b8026 0xcb40938d1d04ba 0x270439a88e31132 0x33dc3c78bb7136a) (w 0x165c043829d007b 0x1ba447a8963073e 0xe444fe882b1082 0xc418a87f902aa)))) (q (q (q (w 0x27bc299867700b6 0x15bc02a80f480a7 0x2c7c20e40558296 0x15425f8503084a) (w 0x2fec4f28049021e 0x541de845906fe 0x165c098850f00b2 0x49c2548bc314f6)) (q (w 0x286444189671006 0x23dc47d88e31126 0xe7c4f488f311ea 0x27e44ee80111e96) (w 0x14cc02988110cb6 0x275c01d867713de 0x16c1788031062a 0x55400284a301d2))) (q (q (w 0x25da009c0130ff2 0x1d747184031943a 0x2204029ca190077 0x22043908e4880ab) (w 0x16e0668d830b4e 0x27bc04bc3c913c1 0x25e04b89fc815f 0x4c39d84011235)) (q (w 0x395c6ae40df93c2 0x38438b8049000e 0x11f43288b2d00ea 0x13bc55b89e90282) (w 0x12fc25180df09ba 0x1da440b85770dd2 0x381c36e80e90e7e 0x1d944fe80130e76))))) (q (q (q (q (w 0x2bc4f840df8026 0x4c3b2809701be 0x23845638ab6815f 0x31040ef898309ba) (w 0x27d44f089f713ae 0x1da439f87590a7e 0x1afc4fe85770026 0x1d9439d8f371c0e)) (q (w 0x25c4f780af0026 0x25b2057c0130eca 0x2a9c57480c10cbe 0x1ce41fb89e909b6) (w 0x1ddc3b489f50e7e 0x1cbc5d140df93ee 0x23d45158a3705f2 0xf442ea40eb91e6))) (q (q (w 0x26ec51589711b16 0x5340a88393136a 0x3ac1ce839b1ec2 0x37c27b8ab70182) (w 0x27e431487770b6e 0x27d476e89e113ee 0x1da43b2873f0eb2 0x2bc0098f4f0aee)) (q (w 0x28644b78ce081bf 0x53478383d481d7 0x23d41ce8f611552 0x3ae1e2863501d6) (w 0x45639f87391811 0x27e44f484ef01d5 0x4547a789f51dba 0x4c3b4876501be)))) (q (q (q (w 0x1d944fe8577015e 0x1d9404b89ef0026 0x32c25440978026 0x27a426d83c50182) (w 0x2be39f873907ee 0x275c518862d0bf5 0x36345f6887f0e4e 0x3041808307169e)) (q (w 0x13dc2688ab707d2 0x16dc35f873f015e 0x2fec29f8f3713ee 0x15dc39c873b1c0e) (w 0xa1c2208dd4815f 0xe640938d1d0f6e 0x142c47e8899146e 0x17ec217898312f6))) (q (q (w 0x5543c785b7023a 0x20d2065c62d0a7e 0xf4444c89711966 0x3d744e089bb0796) (w 0x37e29f878f0f6e 0x372406f867508ad 0x3e3206fc9e513ba 0x32c06f828b0062)) (q (w 0x22c5f689d70c5a 0xc041838ac90122 0x16c42d489e907d2 0x13bc3ed84d1156e) (w 0x120c0aa80af09ba 0x27dc4f28bfb00ee 0x1da439f875913ea 0x1ce42bb8cef1e6e)))))) (q (q (q (q (q (w 0xdfc70386dd0d7e 0x25c009873b102e 0x1d9404089ee8063 0x2272018c0130062) (w 0x25dc4b888fd1376 0x25e757839c8103 0x293c4e0884d01f1 0xe6c45382890726)) (q (w 0xe4c6628600815f 0x28c451b89251112 0x2bc47988f511f2 0x2a9c04b814d02be) (w 0x2042ea83d10796 0x295a04bc6290b6e 0x12943da89c111fa 0x2adc1f480c1012e))) (q (q (w 0x17544f484f709a2 0x1ce42db8629154e 0x27d42bb85890e7e 0x2043b487651dba) (w 0x1d640188f4f13f2 0x2c4431140978026 0x18d42ea872b1746 0x27dc08a89e9078a)) (q (w 0x3b744fc8081012e 0x1da43b2875913ea 0x15dc00980311e9e 0xe7451c87b48103) (w 0x3b744f781630a62 0x1d9401880811e9e 0x1d944fe80130ed2 0x1ce40bd40318026)))) (q (q (q (w 0x22144fe40818e7e 0x2be01881e6812f 0xb5c07e8359024d 0x1a3c528884d1132) (w 0x2ee449c89430d22 0x55429f803b0f1e 0x122c3ac837f13ca 0x2fec03b89ed09c6)) (q (w 0xc47a380af13c2 0x1da44fa89f70b6e 0x19d473d40cb8026 0x27b4271848b0e1a) (w 0x1e3c5fd84830062 0x32c36c837f13ca 0x37e05789e1102e 0xe40d48edf1285))) (q (q (w 0x27a433186251742 0x191c32289d707ea 0x27b439e80df0c4e 0x120c3b489f50062) (w 0x15cc05789e117f6 0x205c06586d90fee 0x2be00987390e76 0x202c1ce8ad911e9)) (q (w 0x2be05789ef02c6 0x3d3c01881bd13d9 0x2bc3d687691dba 0xc60098b010026) (w 0x3d2057c76913e9 0xac27783c51b66 0x55429f81fb13d2 0x37418382cb17da))))) (q (q (q (q (w 0x15dc79b80810182 0xafc0578b0113da 0x32e4eb873b17f6 0x3b4328819b1cb1) (w 0xafc037850d0092 0x37c4c789e881bf 0x128c2f9877507f2 0x37e27184bf061a)) (q (w 0x37c4fb81c701a9 0x32c1bf89e50f1e 0x205c5fd806f0906 0x2bc3b48b010e72) (w 0xc3418a89d7070a 0xf41cf40cb8622 0x1e3c3d989c111fa 0x1ba43ac837f13ca))) (q (q (w 0x202c29881630cee 0x1dc58080cb13de 0xc4188831517f6 0x3cac4ee403d8026) (w 0x20431780dd060e 0x275c18685f30c52 0x3e0a040c6bf13f2 0x27a4065c4ef0c6a)) (q (w 0x249404089f7022a 0x27943c78ba3137a 0x2bc39d87f706fe 0xf44fc8b011e9e) (w 0xc4418a873917f6 0x2062bb80130062 0x11b40a686c7173d 0xf2c6b7862f0dfa)))) (q (q (q (w 0x3cac2ea89dd109e 0x27dc18385b70c52 0x13dc5958ab70fb6 0x26f44f48971124a) (w 0x1e3c5d180cb1376 0x1dc040837f13ca 0x144f68bfb0aee 0x275c057873f0eb2)) (q (w 0x3d3c188830d062a 0x1da458087ad1dba 0xc4009803d13f2 0x3d3c09d40818b12) (w 0x1da458087ad1dba 0x4c01e808109c6 0x104c7a38e3e8103 0x6a40e3830713ee))) (q (q (w 0x2fec02481fb040a 0x1bb44f489dd032a 0x2e4c13f82930ab2 0x259c1cf8ded1526) (w 0x27044df8a3111fa 0x58c2988eb1136a 0x27e4040867713de 0x275c01e8f4f1dba)) (q (w 0x2c043d68769015e 0xc418683150622 0x27fc00987390e7e 0x27f41a68013800a) (w 0xf64088abe8063 0x27d455687ed09a5 0x27e44068465156a 0x1eb458087bb007a))))))) (q (q (q (q (q (q (w 0xd244ee8005171a 0x27b2040c0130676 0xfdc06080811b06 0x27d44268199169e) (w 0x20347d98ab512d6 0x142401e89f908ca 0xd24299858913ba 0x3a44f087bb02aa)) (q (w 0x2e34009833b0946 0x2c044f484ef000a 0x1e4c1bf80310f5a 0x17ac2e340818026) (w 0x105458284db081e 0x12740538a73156e 0x1f340cb87ed017e 0x32e3be819516b6))) (q (q (w 0x261c05f8337184d 0x18440ff40d59c46 0x1f143fb8e790c0e 0x126c2be8cd101aa) (w 0x12406586b5085e 0x3a43be83810562 0xf43dd85890946 0xb745ad8005171a)) (q (w 0xd244ee81950676 0x32e009833f13ca 0x32c4f6877900b5 0x13b44ee865b13c2) (w 0x2c043dd83490a66 0x20401887ad0026 0x234c63d84aa80b7 0x3a44f083271b46)))) (q (q (q (w 0x35441bf89d70946 0x23dc5158a191106 0x5941d088f311ea 0x13b42998299101a) (w 0x277401e87bb13f2 0xcfc1a489e51602 0xcec1c889d702aa 0xc45c687ad0026)) (q (w 0x2eea018c05b000a 0xcfc14e403d8912 0x27fc00980310622 0xc61bd8013800a) (w 0x190a02dcb3913ed 0x3acc79c4081892a 0x1ad479640cb8ec6 0x37e352871681ab))) (q (q (w 0x3ae0ce864d0409 0x293208ac6911699 0x28ac36286310366 0xa3c2fc41179462) (w 0x4a65678ba0823b 0x4ee214842d0d79 0x288410482810485 0x270444c88cb13a6)) (q (w 0x1d6c348878f0f6e 0x52e0ab85390686 0x1ae20a6c7a10f9d 0x3cba0a8c429085a) (w 0x9943ef41558ef6 0x8920b2c32d02bf 0xe8a0bcc33304ea 0x33a20bdc15d0692))))) (q (q (q (q (w 0x4c43f0417d86ae 0x120438a4193865e 0x286451b8c3e832f 0x241449841b78eba) (w 0x1e2c33e87ae8373 0x1a2c1a787b4837b 0x79e5d587ae83bf 0x25344a38a191a29)) (q (w 0x360a0ffc55f0916 0x2594091405580aa 0x7ce31981f28403 0x286417d872118f9) (w 0x360c43f88811456 0x3032108c48b019a 0x122426b42138c96 0x14fc69142158182))) (q (q (w 0x8be13a8672842f 0x25e211ac7950fbd 0x1b146a386f50e3a 0x1b1c0d88602846f) (w 0x91c21f85d88363 0x3a3c46c423d8d26 0x3fc053813684a7 0x4de348897281ff)) (q (w 0x2c5c086810f18a1 0x2b4212ec795065e 0x3e320b6c3bb02da 0x77a09bc75b026e) (w 0x284a134c539100e 0x2dc20c2c1850316 0x1b5438742758b82 0x21c0fa42838c8a)))) (q (q (q (w 0xd60b080350b2e 0x1d6c34186350ba9 0x25bc0c68114810f 0x28145c14115946e) (w 0xa2667f821a850f 0xa461978a550f61 0x52a06bc0d70635 0x24f4100414b831a)) (q (w 0xa4e1b982a88403 0x1eb43de42998776 0x14cc56b429d8ff2 0xa9e16e8b98853f) (w 0xae603780931d55 0x3a92162c153024d 0xb741b68b4705ce 0x4a60948c6a85c7))) (q (q (w 0xc0617787530f71 0x326064814901ed 0x3bf20a4c10f10d5 0x14943d7431b868a) (w 0x204456f43278f1a 0xcde1608ad0866b 0x1e3414b433d8776 0xeec15a8ad0852f)) (q (w 0x20347ac8b92867f 0xd761b18eb286b3 0xa6e235829b0df9 0xc6a03fc07f0811) (w 0x15645f2431b8f1e 0x5860b085968707 0x6fe1f7890f037d 0x30ba1c3c77d1151)))))) (q (q (q (q (q (w 0x14a430443898072 0xaf432687168727 0xe6e34b870c872f 0x283a1cec7651515) (w 0x3c8c253439f8eca 0x13ac40385311dee 0x19521d0c3c50ebe 0x18fc4fb43c18be6)) (q (w 0xf562f983f68793 0xfe21fbc5f30dcd 0x17044fb43f98be6 0x10062e289f687fb) (w 0x27da204c61113ed 0x18544fb440d8c26 0x104e36c89f6881f 0x27da20ac61b13ed))) (q (q (w 0x18744fb44178c42 0x10d630f89f68833 0x73a21fc62513ed 0x17cc37141cf8be6) (w 0x7362f981cc8883 0x27da22bc5f31889 0x19044fb44a18c8a 0x12de2f98652894b)) (q (w 0x27da263c64913ed 0x1dec4fb44cd8f02 0x141e30c89f6899f 0x27da28fc60b13ed) (w 0x1b544fb41c7838e 0x14a636f89f68a4b 0x27da2a7c6e113ed 0xfcc4fb45698db6)))) (q (q (q (w 0x15fe30689f687e7 0x27da2c8c61713ed 0x7244fb41c5838a 0x169e5aa89f68393) (w 0x27da2d7c71f13ed 0x2fa44fb45c1967a 0x171e2f98a288b8b 0x27da2efcc6113ed)) (q (w 0x219c4fb45e399aa 0x17ee69389f68bf3 0x27da2ffce0513ed 0x38244fb46019c2a) (w 0x181e70689f68c0b 0x27da305cc3d13ed 0x2c144fb460d964e 0x184674f89f68c1f))) (q (q (w 0x27da309cb5113ed 0x2bc44fb46159326 0x18663a089f68c2f 0x3d1a30dca7113ed) (w 0x2bbc4fb461d8be6 0x188663889f68c3f 0x27da311cf7713ed 0x30c4fb41998332)) (q (w 0x189663289f68187 0x27da317c5f30f85 0x1f644fb463f9662 0x19163d489f68c83) (w 0x27da0aac15513ed 0xa0c4fb427584ea 0x35e2f980d68507 0x79a181c5f30605))))) (q (q (q (q (w 0x1a0c1d0872d0e62 0x201c3ae8635078a 0x1cd45dc41e78a62 0x2f0c3db43a18e5e) (w 0x191e2ac87e68be7 0x19261b083210775 0x23220a1c14309ad 0x53226bc6510902)) (q (w 0x13d4268465386b6 0x158c09685928cab 0xe414380f8825b 0xa1e45c884d1976) (w 0x72a12ec34304b9 0x13343ab426d84da 0x59c5d6465d892a 0x2a9a0b3c33f02da))) (q (q (w 0xfac3ba8bf71cee 0x197e3b08e9c867f 0x2a92046c31f0119 0x105a046c08d06e2) (w 0x54c5e0466387ea 0x972332c0fd01f2 0x1264309466f871a 0x19ca309c1c700b6)) (q (w 0x19c63ce84010a4a 0x1fda33bc4f505a9 0xf245a446938826 0x1d946588025034e) (w 0x363c5c441a786c2 0x1b1e0c68c6a8d67 0x12ce24c8a6b0965 0x3b2207dc87f01f5)))) (q (q (q (w 0x3bd401d46d18a7e 0x3ec236ac75d0a7e 0xc3c45346d98626 0x1b7e1fe87568db7) (w 0x1b861e483fd02a9 0x2ff2371c32517c1 0x1b9e0e3831d17da 0x10fa306cb290c19)) (q (w 0x14fc2f946ed8d7e 0x1bbe51b8a19069e 0x1bc65c883710399 0x1bf626683f31b89) (w 0xf142578731010d 0xac41518074810f 0x59e1aa81668547 0xac622d85350b2d))) (q (q (w 0x105a22dc2bd0dc5 0x17e2371c4cd07e6 0x2cca38cc7610d5e 0x13f44f7471b8a4a) (w 0x1c7641089ee89fb 0x27ba38fc81b13dd 0x152c4f74723903a 0x13fe27f89ee8a97)) (q (w 0x27ba392c82313dd 0x205c4f745998b32 0x11ce23989ee8e53 0x27ba2a6c54d13dd) (w 0x11dc4f745498a92 0x16762ce89ee88ef 0x27ba2bbc57713dd 0x15d44f745738ae6))))))))) (q (q (q (q (q (q (q (q (w 0x15ee2bd89ee8aeb 0x27ba2bcc57913dd 0x11f44f7459b8b36 0x11fe23f89ee88fb) (w 0x27ba241c48313dd 0x16944f7447988f2 0x167e2cf89ee8b4b 0x27ba2d1c5a313dd)) (q (w 0x13e44f744f789ee 0x13ce27989ee89f3 0x27ba2a1c54313dd 0x15c44f745458a8a) (w 0x5ae0b589ee8ae3 0x27ba0b4c16913dd 0x5bc4f7417382e6 0x16ce2d989ee82df))) (q (q (w 0x27ba2d4c5a913dd 0x16c44f745ad8b5a 0x154e2c485528b63 0x160a2c0c5890b01) (w 0x162424245838b12 0x15462c48550890b 0x140a0bbc58902ed 0x162428445038b12)) (q (w 0x16262c488248a13 0x3a396c76f13fd 0x11d434d400f8ff6 0x6f63ad81bc8d37) (w 0x8d214cc31d0531 0x194422d42358ee6 0xdf6037837c88b7 0x13120d8c6310361)))) (q (q (q (w 0x1dcc7c544c58eea 0x8463bc82108e83 0xe223acc7731319 0x1e540c943898c66) (w 0x5963ca81648327 0x562148c78f0521 0x1fec11b41598eee 0x1dd61a1866e846f)) (q (w 0x2352126c75b0499 0x2a7c2d940038006 0x15a438a477b8a02 0x1f3a3c0c0751652) (w 0x15dc3fb478d8a96 0x1e6623e87168f27 0x1c0c1f287470fed 0x152c2d4847d0d46))) (q (q (w 0x1e9e2a687d087cb 0x1ea63be857719dd 0x1ec62d680990b51 0xfcc303807b0835) (w 0x1eee23e84fd0ae2 0x1d47ab847f0845 0x106a3dec4fb0af2 0x16c23e1c3f309ee)) (q (w 0x14723e2c47f02e6 0x1d7478f451b8a36 0xeec1b98bac8a3b 0x1e7c3ce8cb88f93) (w 0x20b40128a7c8fb3 0x1e7c1ef874b0fb2 0x1cc16347db8f3a 0x1fb61b08cb0858f))))) (q (q (q (q (w 0x2e343f7c00513cd 0x1f441dc829c8fe3 0x2bfc4eb85ef0896 0xd8417783231af6) (w 0x1d3c3a587610fe2 0xa763ed879f0f42 0x1d3c14e8d8513cd 0x31ca14ecb8d000a)) (q (w 0x1ffe14783b99162 0x1f443fc83b500ad 0x168421780b30896 0x1e843a587ad1c22) (w 0x1f643ed879f0f3a 0x15e1b0829d033a 0x27aa3ecc3170b8d 0xc4c62d47db8fb6))) (q (q (w 0x2782401c2d10366 0x27e414788030fb2 0x2cc252864b13aa 0x29ac4eb89dd13d2) (w 0x6740c187a113ca 0x15c313829d0346 0x1b0c33d88a08fb3 0x1ccc6468a13041e)) (q (w 0x20e41c687750e42 0x22c445c88e31432 0x1dc14781ef115e 0xd0c5fe81a913f2) (w 0x29c2e3830b0792 0x1e1c3a1874f062e 0xe4277809f0c4e 0x7be4eb80b313aa)))) (q (q (q (w 0x13bc65d88390ee9 0x2d9445788e31162 0x1e844f282d1116e 0x171e05989d50626) (w 0x7d41e4828f13f1 0x278418985c70712 0x10c44ea803903de 0x2bfc4eb89dd0166)) (q (w 0x2e343d089e514d6 0xa740d1819d0306 0x1f643ed80570c4e 0x7be0b98bfc80af) (w 0x186a0fac71d0f4d 0x2e441fa429d838e 0x2e32218cea1038e 0x15c3f845c7800a))) (q (q (w 0x186e1898d1280af 0x36006843900c5 0x1c862a48543085d 0x1a4a3d3cacb0f99) (w 0x14941cd4693899e 0x1f6648689588737 0x1f6e16d8e370ead 0xfcc32a84a10f75)) (q (w 0x254a32ac495099a 0x1e0224bc4970a86 0x1e06392817302d6 0x16cc2118bff1c65) (w 0x13dc1f987810f86 0x1e023ddc47d0942 0x1e3c09b47c388fa 0x4240238bfc8fe3)))))) (q (q (q (q (q (w 0x11e06c831f153e 0xfcc26981c90f79 0x177c28080d90b4e 0xa7671b829c81b3) (w 0x1c4a3ccc6510f31 0xa0469b47bd8906 0xe240f98a050316 0xe2a0c5c1b30072)) (q (w 0x16c21c5c36100ae 0x1da41c548038906 0xd5c2a88eca8717 0x202602b8cbc900b) (w 0x1d2366cb8d0d99 0x59a405c16b02e6 0x149c64b41678646 0x205e27b85a89027))) (q (q (w 0x300240dcbdd0775 0x195a40ec4cd07e6 0x22c579465787e6 0x2bda410c25904a2) (w 0x68c2f1482382e6 0x44450948258ed2 0x5cc14c482b821e 0x5412e429997fa)) (q (w 0x32cc2ec873300fa 0x18dc5da8d411d9a 0x1fec343818d051e 0x97647183450f12) (w 0x20045848a7f18f1 0x1cce2a687ca8bb3 0x111e2d684470b61 0x5ae0b585790b61)))) (q (q (q (w 0x20b62a2854d085d 0x1a4a306c3770c19 0x15c131482f8ae6 0x14842ab42638ed2) (w 0x179c222870c9073 0x1d8c2a587ca9083 0x1fb63b287ec909f 0x34d2428c1c515e9)) (q (w 0x315416448538e4a 0x12641388b2d0546 0x3f3c30986191d0a 0x38dc0e3805b053a) (w 0x1d5416f814280b7 0x9c61fe84188287 0x1d20f8c18f03e1 0xdb45a2429d813a))) (q (q (w 0xf2c509436d8672 0x1ebc39585d51e12 0x3c2224cc1bd1966 0x20c2309c3d11bb6) (w 0x362c17b80c50356 0x6ac33246199a92 0x215e16f8f4490ab 0x27438b845500d5)) (q (w 0x21964038bf490b3 0xa62433c7250531 0x2142c742998e3a 0x207c1c5458f9532) (w 0x21ce1fe85e88717 0x21de27e847d0b65 0x155c2d6847d0a09 0x17dc266827090f3))))) (q (q (q (q (w 0x9c60d486270d7e 0x17de0b7847f0b61 0x2fec1c0827d11ad 0x221639c88838fee) (w 0x1e32444c47f00e9 0x5a403a47638ec6 0x20044ff416982de 0x1fec4fe478d93f2)) (q (w 0x14fc0db488b93fe 0x223e2898580911b 0x27a244ac72513f1 0x18ac7434827904e) (w 0x2fdc73b889d8b6e 0x29944ff489f87d6 0xc14183830917da 0x272182cbfd06ea))) (q (q (w 0x9c00443098906 0xcac39783309147 0x4440868a908657 0x135c014850c8663) (w 0x2cb43e081fc8053 0xb6c18c80c31d0a 0x27e47e68e37038e 0x3534071472f93ae)) (q (w 0xc740e38e371866 0x1f045c880088f83 0x2ff418e81c71866 0x26ec00789fc8f83) (w 0x2dfc0c1893d0fda 0xf1431a868718d6 0x2e441b08f70914f 0x3c4f689fd1602)))) (q (q (q (w 0x25c452089bb1742 0xb6c18e88a712ea 0x71c1ba89ff0686 0x1f044ee836913ca) (w 0x27ac27789d70e5e 0x38ba3e0ca0113aa 0x3f3c2188bfd18aa 0x1f02218c31d038e)) (q (w 0xfec21889f51ede 0xaa45f5443193ae 0x131c18e837317fa 0x9413047c1838e) (w 0x29c54642619a9a 0x71c13080e2914f 0x10c44f442619c6e 0x202218c9d70f82))) (q (q (w 0x35c42a5826109e6 0x16c4fa86870c6a 0x196c008879b13ba 0x1dac18c800513fe) (w 0x4c4f583e30676 0x29f2008c9d513ce 0xdfc00883671866 0x27fc5fd81c70632)) (q (w 0x4c4f583e3000a 0x2faa008c9d513ce 0x71c00889e9098e 0x144ff8bfb0632) (w 0xba4164401193ce 0x229a040c9d7098e 0x327c2a585570aee 0x2044f486351ae2))))))) (q (q (q (q (q (q (w 0x1e6c02d89f50d0e 0x2b2404d89dd06ce 0xcec008827f0546 0x3a141c2837f17f6) (w 0xb6c18c80c307c6 0x1400989ff13d6 0x1cbc374843113ce 0x27544eb81c71c6e)) (q (w 0xc44f340119402 0xa4c02dca0113aa 0xb2c3f6408193ae 0x71e27786d08187) (w 0x9860ab888717b1 0x131458185590b61 0x29e41d589e90a0a 0x1240488095128a))) (q (q (w 0x1ce403a893905de 0xdc4271848b0076 0x2e441b989ed01c6 0xc744ea8019017e) (w 0x27f41ba89ff05b6 0x7ec7b789eb0fda 0xc7404080111402 0xa62071c05b13ae)) (q (w 0x37dc149c9fd06c2 0x27a45f6830513f2 0x2ff40608343113e 0xb6c1b4830b13ca) (w 0x441ba872d13fe 0x27d40ca89dd0306 0x2e444f684e3033a 0x16c18e80e30596)))) (q (q (q (w 0xa8e50089d513ae 0x27f429f87951ca1 0xcec1a9836113ca 0x138c3488e7c8593) (w 0x27a45f6878c860b 0x55c29985471532 0xc144fe82991c72 0x1d44f287950686)) (q (w 0xa8c164837106d2 0x28044ea84e30916 0x441ba872d13fe 0x6744fa819513ba) (w 0xb2c5c889ed06e6 0x275c02d831d01c6 0x37dc4fc40e386f6 0xa6638f872513fe))) (q (q (w 0xa8e1ba8c7913fd 0x1c5438b86670605 0xc6a164c64d0906 0x1c9416443039d26) (w 0xc2e1b489e48593 0xdf218cce43001d 0x26431743678902 0xe161ba805a86fb)) (q (w 0x17f21d5c36900b5 0x1cc465181651f02 0x3094523829f0e6a 0x1e5403b8e970c4e) (w 0x29e451888e309da 0x259c4dd893d136a 0x1ff42988c13137e 0x3a22218c75d068e))))) (q (q (q (q (w 0x27e42ac834b07aa 0x10c400482a317ca 0x1d7460989b514f2 0x3dbc1a389eb0a62) (w 0x1ff418e8bfd00de 0x2a441e788328547 0x157436786cb108e 0x2c1c5f287df0bba)) (q (w 0x26ec53c8bf912e2 0x16dc3ad8691136a 0x27d404f834315b6 0x6540ce82cb13ba) (w 0x27543fe82a30306 0x1cb407181a91402 0x16c5fe80770022 0xeac4f2879513ae))) (q (q (w 0x18ba151c38513fe 0x18a46e5431d903e 0x10441f4831d13f2 0x156426a8e890a12) (w 0x1e1439689ff1532 0x27ac27680dd093a 0xdf432440dd93aa 0x14cc06e87f90f1a)) (q (w 0x27d40fc83e313d6 0x1fb41b080c302ae 0x1e5415189fd1e16 0x27545fe83ab13ca) (w 0x16c04080111402 0x275c07181c30352 0x209a061c38513fe 0xf8c4f585030842)))) (q (q (q (w 0x27d40fb81f90336 0x6a478587ed06c2 0xc2a06ec3f913da 0x27ac6de82a3868e) (w 0x27b406e89fd1ede 0x16c0088a010186 0xe144ff89d701c6 0x13bc31586d08187)) (q (w 0xb241a589f513d2 0x27f43c487fb13f2 0x277403789ff0fda 0xd2c4f440dd86be) (w 0xc6434889f9154e 0x2a443c181208593 0x1cc41df816510d2 0x397c69c82970e6a))) (q (q (w 0x27d474c89e909de 0x22644b88d1d0592 0x26ec4de88e314f2 0x37467b89b51382) (w 0x1cb41af89dd0a7e 0x27fc3c48f6f13d6 0xd1c5fe806f00ee 0x27e206ec7ed13fa)) (q (w 0x2e6443389f50632 0xeac4f2834701ba 0x28044ea87ed13fa 0xb6c0d480810022) (w 0x38c061838513fe 0x216206ec05b13ae 0x37dc4fc8bfd0906 0xd0c18541218532)))))) (q (q (q (q (q (w 0x3740ca89dd00b6 0x484149429993ae 0x6740cd89f50532 0x60c0ca81f703f2) (w 0x27fc061880b01ba 0x16c07181c3070a 0x464eb80110102 0x83c45088ed162d)) (q (w 0xb4433740818d96 0xc0a061c05d00b2 0x25c412e40dd8ff6 0x1d6c00789b51376) (w 0x350c68f40e3868a 0x18c426c412180be 0x66e3b086de832b 0x16ca0e1c7250f31))) (q (q (w 0x2ff404d85f70b0e 0x11c1dd837506e6 0x66a023ca9f0a02 0x1564653409b80ae) (w 0x7de3b483008337 0x1cc424782450499 0x329c3f485b283f3 0x17bc1e486ba848b)) (q (w 0x1eba126c3fd0bda 0xa2212ec1bd1caa 0x59458b866102fe 0xe020bfc2d1046a) (w 0x13f424b42898bee 0xa6639487a88527 0x2222164c7c310ed 0x202c2d685b30af6)))) (q (q (q (w 0xf6c25286168603 0xc2e2a484bc8607 0x2b5a18ecd5118dd 0x15c3e6434b8a72) (w 0x1f3476c86b886fb 0x284a1c2c74b0802 0x444f043ab8382 0xf8e27889d4879f)) (q (w 0x1212208c79d0cbd 0xe3441544219eb6 0x10c61a187951c4a 0x129c247848d1425) (w 0x12f62ae87dc892f 0x2772262c4f314b1 0x9cc20c44d986c6 0x12622a3cbf1044a))) (q (q (w 0x25bc51b89ad064e 0x1b6a193c5311432 0x20c224cceb11472 0x27722c3c861031e) (w 0xadc4ee462f86aa 0x129e0fc84a68cb7 0x28644b78ce503f1 0xf14690840b122a)) (q (w 0x7e601c863909de 0x28644b78ce5094d 0x102e31c84ef078a 0x129e298875d0f5d) (w 0x1e547d88a670fcd 0x188e02b86228cbf 0x7ac1de81ab092d 0x1a5411d823f0c2e))))) (q (q (q (q (w 0x1ebc3d986750d02 0x22bc49c89b5188e 0x386a0f5c75d0072 0x2c5a0d6c5bf035a) (w 0x14d466d423b85a2 0x14d60b485b0892f 0x16fe23e87290b51 0x250203fc08500fd)) (q (w 0x1c40e7466f869e 0x1c5476a84851e3a 0xe561478394890b 0x2772368c7771be5) (w 0x138c5ca46df948a 0x183630689e68e5b 0x27f40b1834d17ad 0x206440884e713ce))) (q (q (w 0x27e43eb87f91dae 0x1a2407d472f93aa 0x3ee06684e702c6 0x13f403d830b085d) (w 0x4c4f580fb0ae6 0x1cbc3fb85ff0c1a 0x27b450089d5019a 0x1d4421a83e907e6)) (q (w 0x104c30285c50e96 0x18e44fc89e902aa 0x189c0d489f50c6e 0x133c0ee81d903b6) (w 0x76c58c407b8366 0x165427380cd03ba 0x6cc37089f90c76 0x3ee0d4807b0b92)))) (q (q (q (w 0x2fdc4f582e115a5 0x105c1f484e701f6 0x27a431384cf07fa 0x18ec2ca80cd0ef2) (w 0x17240d986e113f2 0x10ba07dc1a900f6 0x13f4149830108a2 0x55638f87670606)) (q (w 0x3ec0aa872d13d5 0xfa40ee81db019a 0x10642a78529082e 0x279c31384cf07fa) (w 0x18ec2ca877913d2 0x17240d986e113f2 0x3d5a07dc1a900f6 0x2f1a0aac5b10af6))) (q (q (w 0x280a0b1c9bb127a 0x14c424c40fb81f6 0xc0641289dc85c3 0x1062185c8fd02f5) (w 0x189c26783fd0fd6 0x12660d481b300f6 0x1e6c556834913b9 0x171619d834d13fa)) (q (w 0x14543ab81a50279 0x5425445ff8ec2 0x216c47a88c5048e 0x1634067846b0746) (w 0x36e45fb86f90b16 0xc2c4a1894f1346 0x1f2c33a86b113ba 0x1e6c320842f0bfe)))))))) (q (q (q (q (q (w 0x1de435f81d70ec2 0x3e742e2856113d6 0x14a44f4849905ca 0x16540ed81d90832) (w 0x105c1f485c90c76 0x2034267862707fa 0x6cc03d86e113f2 0xc0200ac0fb0352)) (q (w 0x27ac17086750d16 0x27e431d89e905ca 0x3ec24c85c50dc2 0x33e0d9807b0352) (w 0x36e437c858b0951 0xc2c4a1894f1346 0x19d435883bd13ba 0x25c00a85e30bda))) (q (q (w 0x27ac7ce80cf13fa 0x7640ed880d05ca 0x106435f841707d2 0x3ec31384cf07fa) (w 0x18ec2ca877913d2 0x17240d986e113f2 0x16b200ac1a900f6 0x4c4ea81690a02)) (q (w 0xa4c2b9854513d6 0x1e6c64f8641085e 0x391c47a40cf8ec2 0x15cc14486db13ca) (w 0xa2600989d50a02 0xf5c23981550849 0x10ba0aac50102d2 0x27541a681550512)))) (q (q (q (w 0x27f47a787eb0026 0x18ec4f48015019e 0x153c07d86e113f2 0x1ec1fe84190a52) (w 0x189c0d984cf0352 0x10940808244819f 0xf6c217844908a2 0x1d9c27e82930606)) (q (w 0x27a400a80cf13d6 0x106429489f90c76 0x133c03d83fd0dc2 0x189c0d981a903a2) (w 0x18ec17289e8802b 0x13341fa843480f7 0x185c1ef86050a4a 0x1ec4fc82e51d86))) (q (q (w 0x189c0d981a90ece 0x11f439c8340819f 0xff4215839b0c0a 0x15e4500850481f7) (w 0x185c22585570b66 0x2ca43c085c9015e 0x40639284770e2e 0x10bc08080af03a9)) (q (w 0x27e43928ec301f6 0x172400289e70c4e 0x2cc4ea40fb87fa 0x17b433a8a6b0daa) (w 0x222c3c487690c2e 0x27fc1eb871913fa 0x30743f0410187fa 0x26d4030805914f2))))) (q (q (q (q (w 0xd3c29f81df158a 0x5563ae87890ee6 0x1a7c4fe888b13ba 0x19644ff86751af6) (w 0x122c3ae8d30848b 0xdf2144c4e3019a 0x275414489fd0e3a 0x165400289e70166)) (q (w 0x185c1de81a90b92 0x27a431382670ed2 0x222c34581548513 0x2774144836113fa) (w 0x144f38245104a 0x404217865913fe 0x6a42e4859513d2 0x27ac07d863b0c4e))) (q (q (w 0x6cc0d781a9019e 0x7740ec81d703b6 0x1f4a067c01513fe 0x1c641b080fb8aa2) (w 0x144f3863b13d2 0x25c067801513fe 0x35ec0d980570b92 0x19042a8410193fa)) (q (w 0x4044fc881f1012 0x6cc4fe809700ae 0x27fc00289e70c4e 0x25e06785c9002a) (w 0x2cc4ea8c5d03d5 0x277430b88730b42 0x9c42758a450ed2 0x189c0d489ed0b2a)))) (q (q (w 0x1e241fe85c90ee6 0x27ac04b85310ffa 0x76c00a89ff019e 0x21ca080cec30366) (w 0x1da405986170b42 0x3b0c08081ff13aa 0x33c4f580970c4e 0x4060d9801513fe)) (q (w 0x122c7ce893d0955 0x27e431d85950dd6 0x25c3ae85310202 0x27fc0d981a913d6) (w 0x3dbc06785c9002a 0x12f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,38825129235623703467079932898611558949924265811972),(2,1040449),(6,9887819639268466335753),(7,14020097521898996146236),(8,1499176),(9,5704785945),(10,1148475633031258151),(11,15975186632399147565061),(13,8560226109437932511365),(17,116561655931021),(20,4888558426224462551504320770220165),(22,10478164998021380833297),(24,532505),(26,3925334070533581607396636953800405213100843025),(29,1531292598621872153),(30,9076766467046702309459),(32,92919001399433),(35,633886055757840326213565096032),(41,1878069769929400345),(42,37782510923167361946542105),(43,16980599013),(45,192),(47,84628386437721898168295441),(54,222654191878160),(61,8449568114609058791465),(63,99135754527523827993550865),(64,21103969154484576037927154292200194093),(67,7221379655909920746056704592617545),(68,126940162754778232313184264),(70,9445818439364976763033),(71,633898146455067160037731631249),(75,8449590628205793189927),(77,9335160512713541959782),(82,15975249690491451785235),(86,100065961246871),(87,2007140),(88,75566940623001154357485715),(90,14295441540),(97,94905362582991529367150605),(100,10330573028834574327833),(101,9445872513898264363181),(106,139104127500461),(107,9076622335366153789543),(108,574473397164594652662899458144),(110,38388006981262589779468333),(111,77380144830940816776732848),(113,38388006967745190874685481),(117,8892362069009554022536),(118,77380144848939819975647377),(125,5132068673496698148992555393974369),(127,12215132311),(129,119308287082633),(138,1032480683002389265717458739241),(139,1022576860013924933752968257558),(140,986391685037916307),(142,89464680070537568997154854),(144,2535581004225035434384021384273937),(145,871548477969045276132028710937),(148,34155881038276065239605284),(149,7748648030109607269836689311539231),(150,63477776523861256272513163484960849951),(154,15975303723791711158294),(155,309521885859327508242703425577),(157,1135037413527871660),(158,1466500),(161,74356907868122320521814168),(164,15237393443291700338707),(165,309515538777224425530873626649),(166,9445872510600199241915),(168,1080994217999425708),(172,2474741204868184466650891293179945),(173,129660873150808442737401864),(175,115457138711704186634231851),(176,871548476862218111511825686545),(177,14056981987452319866962),(178,7748657933629921552881087796363311),(179,1153027620029702297),(180,95668317397088),(181,77379222417164391754752096),(182,77378373745328265700442265),(183,88520954880096),(184,9298154425228448768153),(185,106113677795424),(187,725166411626971233),(188,12684984491),(189,96718788372538105363038253),(190,9445872510601273024699),(191,4259869748842425809509452874892519560674902055),(192,129358678485806842428817443),(194,32039854976019254292553746),(197,49183545469678380126444314332902924311),(201,7748657933629921552881087796363295),(202,886403455877045606086963814441),(203,77380144857964063338397841),(204,1139536611417333862),(205,8117540284311662231647),(207,73753035317168062841823365),(211,76473450290564168244592742),(214,886403455877045606638934106147),(216,108203214796074094030086185),(219,126035239624308497970798652),(220,2761029),(222,14020102025498220863580),(223,30830265051100523125858338),(224,12544308441011691651157),(225,72846488400313838470504544),(226,96218610196582),(227,2535603289261842370909834196656153),(228,100617059360870),(230,95668787273831),(231,100067236438119),(234,9003096601389707141321),(239,14020102025498623442989),(241,107598678099292685909925924),(243,4612194980717128228937),(247,106115154321504),(248,732891939054749630109824786437),(249,732891635790277062173288349721),(250,9335115463521987952736),(251,70126147101307335890895012),(252,2535588433074344540246085917286425),(255,38388006895679902000275481),(256,844313797104766910084247978009),(264,29319661241960341291974681),(265,9445872508951535886524),(266,9076770979995399643159),(267,316950433490448338457325117508),(279,9224444023324234498223),(282,14093889002892771680311),(283,21104030026474001351869939550796611632),(285,11585127268431583174698),(286,7221280614359363798183568682098724),(294,5111771405590002187492511458820198),(297,93998594710558779183431740),(302,8276163991409976885168895829966938),(303,945881095413808771765740347423),(304,2576175539736011322434325649211400),(305,1153060608667328699),(307,1062977070777835666),(308,1711436585461620781),(309,2596462902913983739669896105885744),(310,100067437772967),(314,9003074083387744747622),(315,42540184510210216843025164645447368877),(321,77380144848958513351098470),(323,71946574860356863271360601993230098436),(328,316950433269051354385566023706),(329,1031444725486919776),(331,4722929482856751865916),(332,1148550411902967904),(333,911162558709718157058575245329),(334,62870636657588969543925896),(335,106390194929467785090826265),(336,122105640140007374858846224),(337,106115154026557),(339,1031430430157922473),(340,106114751733918),(341,117110539223213),(344,871548477895258297637496496160),(348,4381530368342878068671140659871889),(349,70125113998062017867710609),(353,8892375604549394178212),(354,10478164998019770097676),(355,1080961228892078239),(356,5192893615759578246241156544118880),(357,11074158632),(358,15237587135463569498199),(359,124825649627337668243677225),(362,7969961829224621981798),(369,75566608478006894885560492),(371,8744815140217403359386),(374,8892326057257448579174),(378,1396146674501730326),(382,107599010140682712871411717),(384,1062975419630534700),(386,309521885785477477704791334937),(388,72844274606351017906864224),(392,100059920670745),(396,38388006967746293205008422),(397,114852675792886373921808429),(398,5679292583396372769274654231887897),(403,567612258207646350901282824605550758240297),(405,1414163272302936090),(408,3911052049636785348624),(410,9408979022454189818076),(411,132504104689841),(414,77380144655277889911455904),(415,267426182052135883570458206230),(416,604186074354943536047022768328),(421,106390195055573522660851737),(428,18777313062001057206856291759597944864),(430,77380587633871627247689901),(435,8892235959972576501900),(438,619036819915513837709581172882),(445,84),(448,17114292368),(449,14094316844858378993761),(450,5192923329948036491542877756031078),(451,631424986016823653483358371992),(452,732891635790277066021579030553),(453,139104396026049),(454,11585127268431583092771),(457,12544348983853698449493),(458,2576175539736601690325920241786921),(459,77380144848955215286116521),(461,77380144844453266335596646),(462,140204713017537),(463,1153060609606910145),(464,37782916774056632907169843),(469,56494542842845556218817055704096063492),(476,1030000267533317364722014912537),(480,1080992017096704103),(484,132506789388390),(486,38387305919409498479771664),(487,442408),(490,13423403111),(497,83569393999945),(498,42540468506039465743406384600403583072),(505,118210990497894),(507,1144045712696524903),(508,14362927207),(510,15369789542),(512,15772442726),(513,7969822190145161461892),(516,131406874599526),(517,8458074324795143337359763824779289),(518,124807925784678),(519,135805726416998),(520,1153060608600219836),(521,140203907735654),(522,9076870068534930620518),(523,9076843043636752203878),(524,9076870068534930358374),(528,5192893617573557357046250717380705),(531,222658218901580),(536,777464731977043626750000865284),(538,1071984267951915110),(539,20937876472523666272624326518625460249),(541,12544308436063486623821),(542,16845856894),(543,9076870065234516426854),(544,1080995317913337959),(545,126941195970631135958433804),(547,9445732883617581105248),(551,38085074460002242498494494),(555,100067035111527),(557,8892235973167320187033),(560,274854729019146898384798203934),(561,1531343176492294212),(569,114912724066400),(571,132505178579040),(572,114912723607648),(574,132505178546272),(575,114912455172192),(577,132505178087520),(578,348489191548201957477573004847304990842977),(585,14647120165776485146642),(587,940873120095352198418110619725),(592,132506789159014),(594,128108474212454),(595,114852675792889672121458773),(596,1531274456747122756),(598,70126147164364328548991108),(600,139104396091436),(601,1044961022195704019),(603,1049464070926041191),(606,115457138711701987074515035),(609,132507057627180),(610,9076798001594171441248),(611,128106594902118),(613,130307497607212),(614,16577650790),(615,17114783846),(617,999917878962077846),(619,8892235975917911220369),(620,139101174472748),(626,77380144857966262831390878),(633,119311441764448),(635,119311441666144),(636,119311441272928),(638,119311307448416),(639,119311307055200),(640,119310501748832),(641,977398781111894113),(643,135803042062438),(644,977397680794959969),(646,72845197051657039306326174),(648,124826092304153396034289690),(653,9076897086833958805682),(654,309521886228293917664743145497),(655,131407277514854),(657,871548477969045275582340440096),(658,132507192090726),(659,106390195064580722116984864),(660,140203773485158),(663,12544240887017079742541),(666,77379443782596874621624416),(667,106390195001530327132381216),(673,121510733455456),(674,139103053766752),(675,74357498213465677387620454),(676,121510330736736),(677,139103053717600),(678,139103053652064),(679,140203772993638),(680,995415378645057633),(681,138553297895521),(683,9445732885816805687392),(685,8892303531561723437201),(692,132507191599206),(694,132507057872940),(696,122610245099616),(697,140202699612256),(698,122610244640864),(699,140202699579488),(700,122609976205408),(701,140202699120736),(703,128106460668006),(704,1004422578033639521),(705,1144036915529629793),(706,115457138711704186299146334),(707,250077792095372049689239240720),(708,1157564759124344929),(711,58488628277439212391435114157236224017),(712,131404995551334),(714,747653619948109896),(716,122610379333728),(717,122610379268192),(718,141302211256416),(719,121510599204960),(721,121510061940832),(722,119311038685280),(723,1031442525658071142),(724,9445732885817342951520),(725,2596462902913799249707311642837033),(726,9445732885817342558304),(727,70125667499472766603804774),(728,9445732883617782431840),(729,9445723876418527690848),(735,77077913330996215943864416),(736,1031441426146426982),(739,16980598849),(744,56494482003045594499138172182635757572),(748,314470926117855854012431728699),(751,8449577170191993077862),(753,9003074083389892231270),(754,15237474508084322050083),(757,1062977070777794724),(760,77380587633871627516330172),(761,7708157486397560813708492415868988),(762,9003096604688644874404),(763,77379443782593024921575520),(764,9003074083390160969830),(765,7969961824275611672678),(768,1139543212245418086),(770,9076883580983482564710),(771,1085496717242605670),(772,12544308438262912581717),(773,8781695138458540515430),(775,8191322758109136601190),(776,1085496715363328102),(777,7221379653189394876017876119396357),(778,8191327264457543041126),(779,9003074085041038983270),(780,973114566983012863045659729924),(781,316951037621258178709734891545),(782,14362271847),(783,1139536613296414822),(784,74357498213472275128451174),(785,633901773675301927432419344486),(786,71939646556238516089069670),(791,106115557187628),(799,9076883580983482826854),(800,633901773896676368766224408678),(801,1098999269854716114),(802,9408979020804519182438),(803,14094316844858177667182),(804,9445872482559699787936),(809,1153060609204125883),(810,8892299034559366611040),(811,72544146386555025029922918),(813,132504104607788),(814,75566866754954021261688934),(815,2576158206762293985638467903086633),(817,74357498213481072429416550),(818,5679292583396372769270805337014276),(823,38690238400123704951062573),(824,9335137998565373460582),(827,7933059333877948137574),(838,1139543211641413805),(841,9445881521099398430822),(845,9445818464106740031689),(857,18777536190788711387962550160942465049),(867,107598567364772951415431209),(870,1153060608197107838),(872,4605438757239141006398939833099897351342276646),(874,38690238463185094984769561),(876,93696436957031684169343001),(879,1085495068914892844),(881,8560307181928007909478),(883,8892235973168259735654),(886,9076816006643677257830),(887,126035128903320455160176685),(888,64986884076261718052986983),(894,65289927305008105422782566),(908,1139536613565079654),(909,77380587593334282597826662),(910,141304224292960),(911,141304358510688),(912,128657693253728),(913,141304224686176),(914,141303418986592),(916,141304358903904),(921,77380587633871627314896992),(923,33853465088905123471802384),(928,124826313813681274626498587),(940,1022577162761933707470403133481),(945,9445872513898264363104),(954,94905362578482981266128900),(957,77379369959587935748825184),(960,72846340857886445178503264),(961,1837537374759501869),(969,77380661420849021799030880),(972,77380144848939819975647328),(979,633902378470293665419838079164),(984,9445732885817342435424),(986,14020102025498287898684),(988,73753035317191154599526564),(989,5192893614550467954682190646526048),(990,77380144857966260683677792),(991,973128469445687188618243383332),(994,77379443782593027605930080),(996,77378373745326616365867168),(1000,1153060608667254972),(1002,11437553315291949621270),(1004,2875719),(1005,9224471039422762508390),(1009,1720445434923434078),(1010,633901773896676366566060236932),(1014,139101174423716),(1015,1572991),(1016,309516143387856812470385877033),(1023,1030000267533317363072747470873),(1025,77380144785897670455730272),(1026,42540427911505163176730027970444877921),(1028,1153060609002873052),(1029,106114550341728),(1033,3925105400617019518837336159838599229544333328),(1035,77379443800615123703898208),(1037,77378632022263845526831241),(1038,8154447287659701805158),(1040,8707709976289488437409),(1041,140200685871200),(1042,1062975419631116390),(1044,1139545960823087288),(1045,3911052049635980042244),(1046,139103926198368),(1047,77380661420846271743967328),(1048,216056316706820),(1049,218255339962372),(1050,47189460020233071477350152784534700036),(1051,220459195646028),(1052,9445732879216514170973),(1053,224852409729028),(1054,164384102629452),(1055,15827612679809471152133),(1056,5192901046120561239042211402498253),(1057,38689205319404632676950041),(1058,3481897),(1060,3514653),(1061,213858098855952),(1062,3547417),(1063,9445872513899808071776),(1064,72846340749790159054110822),(1065,8892199939422767284320),(1066,46524764843183085725897970215934820356),(1067,9224480056518695903379),(1069,16624242828372074685399044),(1070,3350797),(1071,132506520494182),(1072,215507366297616),(1073,1153060609606779073),(1074,911161652015353446086694477872),(1076,224853215133712),(1077,15237393441090730926099),(1078,126034132481866612198375459),(1079,128451984121095870547787811),(1080,124825206662251983023669283),(1081,9003074085041038721126),(1082,519972726879294642015416156919734819078160),(1083,77380144776888824685133920),(1084,5192893612737263701714228334493792),(1085,25993897577256564964868112),(1086,3350807),(1089,633902378359595177780024975504),(1090,633902378359590674180397605008),(1093,139654889218161),(1094,15385161086951452483644),(1095,1004424227301081185),(1097,3416349),(1098,141300197097568),(1099,216061149134924),(1100,3547421),(1101,128452353245149422426816524),(1102,13134545706773861965860),(1105,1613970),(1106,31133566412662354511020073),(1114,13208440776058035019846),(1116,3547433),(1117,3219755),(1120,3350827),(1125,3547437),(1126,126035018231867610875183154),(1127,127243944051482240049889330),(1128,3481929),(1129,125906632245421),(1131,864793395251757217),(1133,3449143),(1136,3547447),(1137,3383611),(1138,3416379),(1140,2580781),(1142,3547451),(1144,1139532766214004890),(1151,2761031),(1152,11990951153697100054558),(1155,2875661),(1157,38689795646745686332481561),(1160,67400824559821160295317529),(1164,3481959),(1167,33854018603831622046941230),(1168,217710416576588),(1169,115457138711701987275530287),(1170,3481969),(1171,224307486343244),(1173,3252585),(1177,3318097),(1181,2793753),(1182,3449173),(1184,38690238400123704951062588),(1186,3383639),(1188,84628054252212832490905608),(1189,3800421132487614603289),(1190,12617996332616766644249),(1197,72845197015620544632070284),(1198,12550824068),(1203,3514721),(1207,3416421),(1208,3449189),(1214,3449191),(1215,8191327264458147430550),(1230,11437553315291949621286),(1234,302088503152126531267633643570),(1235,544757697216916351233681227817),(1236,2596462902913799015493739787706409),(1238,12544308438262711230483),(1239,2576083919175749546769181778845718),(1240,604184865318429938479321612420),(1243,37783101313559911037632537),(1244,14093889002891697938487),(1257,90673421238057828771725329),(1263,573076383388147243197018627334410191708168),(1265,3763523139640452431888),(1273,61147063951932887628704169165414842398),(1280,153),(1281,24),(1283,108203030288100962167349295),(1284,11342749842),(1289,3911115109376611991556),(1290,105565600006289),(1292,3416405),(1295,3481957),(1296,703177749784870123635600523280),(1298,1026915284316102803),(1301,3383607),(1304,3383655),(1305,287235338559208272290812108841),(1307,3416445),(1312,3514709),(1314,1085495068914892973),(1315,106390195055573523063570457),(1316,487303957775044286251988678992109318160400),(1317,767558490878613613991604568089),(1320,124826092412252981700476978),(1321,7261870196598804012851693942661158),(1326,886400735498763035597200613417),(1328,108203177889075699699343401),(1329,3137879),(1332,9076798002144061595798),(1333,15369281682),(1340,3383679),(1344,7951650389511781086872685796245520),(1345,3121521),(1347,21270183535851542438757256940415844384),(1352,3911115109377417396240),(1353,871547570758171728897123156000),(1354,2548009),(1355,8560320682280992833709),(1356,2596462902913983667603504901062688),(1357,15348087416881559027720),(1358,77380144857964063808299177),(1359,106113677860960),(1360,1253460),(1362,106114550341785),(1363,13134568225872584286281),(1368,11342749740),(1369,869289847181066376),(1372,15369281689),(1373,12544308435513730695193),(1374,1153060609002741948),(1377,316946805938140662435689111593),(1380,1450145),(1382,1044941228033253512),(1384,12953542800),(1386,9445602263833815416991),(1389,114852675801898520173576237),(1391,9445881522748867313884),(1403,17114341520),(1404,139100771778724),(1405,2576175539736601708335370949058615),(1406,9445872510601608790204),(1407,16980598988),(1408,2007164),(1409,1720444885033295959),(1413,8707908163813708046537),(1414,8560118009301436801160),(1416,3121493),(1419,11585127268431583133738),(1420,12654862782119964491784),(1425,25993897523213369436422148),(1426,92366024007753),(1428,132504104607902),(1430,132503030800542),(1434,9408979020804519690448),(1440,1098984424501346468),(1441,1031430430090625177),(1443,14832353435),(1444,1139543212447015105),(1445,267426182051991750787713048617),(1449,11437445227251558137897),(1451,14093889002893577429095),(1456,73753035317191153861034117),(1458,3514649),(1459,128655344099495),(1460,93696104717478324525719593),(1462,77380144848956864553558185),(1463,10330613578823473766408),(1466,84627943648310134728556569),(1467,1531332181376041045),(1468,84628386424220446141784089),(1469,267425577441670136964386725924),(1472,881516070503235678486194061348),(1474,1531279405153427529),(1477,287236245069096510587331256361),(1478,16980598910),(1480,968375087236694163),(1484,1031430430157848745),(1486,27203635112165480195047428),(1489,114852675792889672457035836),(1490,10330613570577136689177),(1491,28412966877249369411043353),(1492,871548477452536442067221741593),(1494,106114751766686),(1496,11437373169657520209945),(1497,21270183520995355678841388287092293680),(1498,21270183535851543029098096696446263337),(1499,4722929481207283073083),(1500,309521886043754414385807376444),(1504,16624427273292065200537604),(1505,1531291499445813333),(1510,309517654655852345188011106340),(1512,15237582615369187237914),(1513,74357129229057803381031049),(1514,316946805790512660052273602585),(1516,14020097521899197440060),(1517,14020102025498824810555),(1518,13423091849),(1521,84628054391824972708519944),(1523,108203546837467422882455593),(1526,8892235968219517862033),(1528,16040427691),(1533,17114259600),(1534,12953510032),(1536,9076793500193768792262),(1539,12544308438262644121625),(1541,77378373745322217379725465),(1543,14093889002893778796638),(1544,255044061096568090691824443433),(1545,114852675801898521180471356),(1546,139650460467345),(1548,9335178527112722612397),(1552,1085495068914647213),(1554,316950433490340241070950596668),(1558,46525028593736398275396635206265077785),(1560,812119194395164532798566768648),(1563,1112518865702125732),(1564,7674638256168252801157),(1565,93998336303003415255498774),(1568,13208364209366676987945),(1571,12544200349672429658117),(1572,314463368523486144181328592904),(1573,314470925933374892578030592041),(1574,16624242828369326241873924),(1575,38387305919409498815537198),(1579,767561209928672056132652630020),(1580,9445872510600199241901),(1583,15237474506435725770793),(1587,972895723387936791),(1595,1139539913710731452),(1596,14093889002892973367355),(1597,15302557813),(1598,12544308441011288948761),(1599,2596462901100410520285368350539812),(1600,1878051628054650948),(1604,881448370804924729788666847273),(1607,30528955996465790573682713),(1609,19275996696640531701773554442528407620),(1610,19275915559573569796012425065751937032),(1611,33853834064321745101848592),(1613,147891428212812),(1614,973123633853098195695608438866),(1615,141304359002208),(1616,141304223744096),(1617,1531272257522507853),(1622,106390195001530327400906769),(1624,1098984424568447140),(1625,107598678076773038303813667),(1629,10330573028833634754577),(1630,9445872513900143747292),(1633,945860546884928576610464948307),(1635,732891939054749633958316810245),(1637,767558489697981452629196275716),(1638,732891937394538163725098360867),(1639,9445818439364976763040),(1644,1396170314068975654),(1646,114852675792889672456904781),(1647,115457138711704186634772587),(1650,126034354072504369630486533),(1651,1031430429889413293),(1653,9076798001593969074199),(1654,3726688208735562776580),(1658,84628054252200738265702408),(1659,1711438235534270523),(1660,12618144956902162473030),(1662,14462751817976563679278),(1664,106390194929469984315006999),(1665,9445881489759491432608),(1667,115154464377298079441371204),(1668,1715922041469313092),(1671,38690312124033660141101094),(1672,9224480056518695936147),(1673,316951037621258178709802115113),(1675,127243427479589534390984772),(1677,37783101264013718066782233),(1678,10478164998022051913753),(1679,106390084321065884673318929),(1682,316950433490412303612790734873),(1686,7221379650771432515789579843346473),(1687,12581075805825126285320),(1688,2352977417163207235220784388685832),(1689,107599010100150317097525289),(1690,9445818439364708245664),(1692,4722929481207282958395),(1693,316950433490380778415399182396),(1694,4686036006804967432240),(1697,2892057),(1698,21270183535851543029125133690326188080),(1699,2576175539736601717350269737992240),(1700,216057726263300),(1704,84628054252205136379322373),(1705,963870387829194903),(1711,12544308442111605907481),(1713,38387305919409498479984711),(1715,1098981125765046441),(1716,1032479775680781205898776838204),(1717,7261360160768445546277880891457540),(1721,14093889002893308862555),(1725,139104127590618),(1726,9445872510601608519853),(1728,304564685535939171768556896278),(1729,10330613578273718198297),(1730,1139536612759584937),(1736,255046176864330879080394727460),(1738,2810197),(1739,292188911588520834529724375110),(1740,2393542227604802178607948161531912),(1742,77378373745326615426236561),(1743,911162558709727164258098479149),(1745,93694813427370517996896260),(1747,7221379653189726930926950045884493),(1748,106692426519498124581150807),(1750,1042378157802076468892043608100),(1752,881448370804924729788667109449),(1754,945824577578231379250620252176),(1757,1139511872741286057),(1758,4686035998007800537148),(1760,1026942225304035460),(1761,100066162573463),(1762,74356907868128918665347224),(1763,1098984424232820900),(1764,11611185298),(1767,111225861386506744732852297),(1771,38387564236874176417480720),(1772,114852638899398226503106620),(1773,12544308442111270363204),(1779,12215189671),(1780,16624611794784794387357705),(1781,871548477895258300936567914521),(1783,100065759912082),(1789,10330901809199625478152),(1790,316951037030890310756991287321),(1791,114852565071885136032399420),(1797,8892375584755768672420),(1799,596743925312056704696082268300),(1803,108203214755541699262816303),(1808,126035239624317294332280917),(1810,11585104749883086446618),(1811,84628386370167903757795353),(1812,1139543212782469324),(1813,139104396091610),(1814,2596457951153752739106110197694496),(1817,1026937276964839561),(1819,16577388646),(1821,562166743172481012388667231381406129405982),(1822,100067035119783),(1824,11437553315291882373142),(1826,1022438076189417623),(1829,13208440776058035019814),(1830,107598678099293235598630948),(1831,13134644792563942072356),(1835,1067478470241067140),(1839,38690238463174099734249532),(1842,111528129788949442427977820),(1843,8560194582591138570249),(1844,9445818464106941382831),(1846,8449545644995675234437),(1847,309517654213071936777011822651),(1854,37783433354948290946965564),(1855,116561924391109),(1856,9076766473646993825942),(1860,999917328065290387),(1861,4523294292652275871687161158500384),(1864,15385161086952794718268),(1866,4685981958111478079561),(1869,13245338775502333993019),(1874,619040748924427585254398984346),(1878,4381530368342878032642343640907921),(1883,7969822190145161552008),(1884,2474741203356510683298540957351961),(1886,135805525647535),(1889,132507057823962),(1890,14056995514746158325863),(1894,2596457951153199170125421045161996),(1895,12544348973408136634436),(1897,132507057733676),(1898,9445818464106941358256),(1899,141295700803680),(1900,9445872513900344877244),(1902,138554573095021),(1906,1085493417231065254),(1907,9076798001593970114583),(1909,9445872513900546457788),(1912,11437445227251558064150),(1921,4259616578595242576904137140858246771178192912),(1922,4990022472863264961743147561582738),(1925,1139536612759625897),(1926,109957136162841),(1932,881448370989410184924271812644),(1944,77380587593335931865243849),(1945,446467747433240150984278497232619707695112),(1949,633898146455031147735266369681),(1951,32154463441854623898315459030581878920089226690576),(1956,1022577162761933733861903810598),(1959,131950053400641),(1970,77380144848956864553558161),(1971,1351826),(1972,119307280056392),(1973,9445872513899338145965),(1975,213),(1976,1098981675520901266),(1977,1153060606855192764),(1980,14647169680630219948036),(1981,8449595177444012556453),(1987,9335097462319832662180),(1988,95207409831694566920175666),(1990,13134644787066249257001),(1991,3137877),(1993,9224444023324234522794),(1996,6789194545579406016648),(1998,116554742833239),(1999,125732122559045669837373448),(2002,109958210052137),(2003,105565331456057),(2007,7748648030109607269836689311670319),(2008,93696436957031684236566569),(2011,63473233261631437804505800170933567504),(2013,9335106469518751998149),(2017,2576106208746360424797226668498987),(2022,132506788896870),(2023,128108473950310),(2026,84931540328937024473808938),(2030,871548477452536439869004161056),(2035,1607835650412421188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2459797 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218a03dc07b13f1 0x144f3871d0a8a 0x2532067c9fd00ae 0x28044ea80cd1632) (w 0x27ac067855f1f3a 0x27e431d859500f6 0x7740ed81b30352 0x172404b801513fe)) (q (w 0x279c31389fd1692 0x1ee00a89ff000a 0xd3c29c8e911101 0x27ac2e089e9174a) (w 0x19d41de89d51a4a 0x29ac43985ed1686 0x1da41fe83530232 0x30c12340cf93ba))) (q (q (w 0x270447188cb0203 0xd143da8155936a 0x3894097886883d7 0x23b431e815b0faa) (w 0x1f7c4e789cd11c2 0x1a54490891f1256 0x14e40f587830d02 0xb443fe87890ee6)) (q (w 0x29144ee80cf13ca 0x76c31381af0ffa 0x279c0ee81d903ae 0x6cc1fe85c9000a) (w 0x1ec3c480970a16 0x33e374801513fe 0x1eda097c0cd1405 0x1d7433a87031072)))) (q (q (q (w 0x13cc40589eb0682 0x15c420c84d50ad2 0x27b426685a70936 0x10a41fe80c1025e) (w 0x2752097c7690e4a 0x21a41a08cbb09fe 0x1f9c31e813107f6 0x1a54490891f1256)) (q (w 0x172431386750f06 0x13743b4878907fa 0x75c0ed81af0202 0x142c214877303b2) (w 0x83c06786e9012e 0x27741a2832f162e 0x6cc1fe8627148a 0x27fc03d878905a2))) (q (q (w 0x150c3214101802a 0x127c31e83fb0682 0x21cc4908a6b1256 0x30c12386750d2a) (w 0x272458b820f0202 0x1f5446c88db11ca 0x1da44ee8345025e 0x6a443f88c3148a)) (q (w 0x7640eb81db0c4e 0xff42e4800513ce 0x25c28584290366 0x33c374807b0f12) (w 0x40600a89ff05a2 0x144f38345025d 0x1b7c51587d50f12 0x76c31381a90202))))) (q (q (q (q (w 0x1ec04b81b307fa 0x40600a89ff019e 0x185c41d83bd002d 0x30c12386750f06) (w 0x27741a2832f0142 0x232c3ea8a450ed2 0x26d44e08a2b11c6 0x189c0d582d10202)) (q (w 0x7740ec81d703b6 0x25c28581b307fa 0x544ff807b0f12 0xd4c7bd8872802f) (w 0x15d459441018ed2 0x1c943c087170aae 0x4c61158100825f 0x13fc2ba80510539))) (q (q (w 0x1c0c40585b30aae 0x10d403585690e0a 0x10a44ae865d07ea 0x56e2a187ab0e4a) (w 0x56c1f080250bd9 0x56e1fe87670526 0x91611583531ef5 0x122c06684e31a61)) (q (w 0x1ee44ea83fb0b2a 0x9142f683bd1686 0x1d741fe85c9015e 0x8ac098815b13d6) (w 0x27fc00289e70c4e 0x33c00b86df13ca 0x76c31381a903a2 0x6cc1fe801503ba)))) (q (q (q (w 0x275200bc07b012e 0x4f436a8ce70646 0x17b42e083dd13d6 0x1da441281a30cea) (w 0x144f3862713ba 0x222c4ff878907fa 0x2792057c9f90f5a 0x279c29f81eb0202)) (q (w 0x2c2c4f5822b000a 0x2bc115868b0d76 0x222c31d859513d2 0x1ec3d6801713f2) (w 0xff404b8429085a 0x189c0d981a90b92 0x544ff81d903ae 0x1f3439c8604802f))) (q (q (w 0x19dc1768e4480f7 0xdb204bc75109ea 0x154c5f885f10232 0x1eec39e874b086a) (w 0x5b2057c6e307e6 0x5f421a83230e0a 0x253458083e913aa 0x157c6de855319f2)) (q (w 0x128c00289e706a6 0x138c6978c06819f 0xc8c4ea8101819a 0x33c23e8781067a) (w 0x128c3af80af13da 0x279c1a9852113ea 0x2b42057c2dd000a 0x215427385431e76)))))) (q (q (q (q (q (w 0x2134465824700ba 0x1e2434887b71382 0x27544fe89ed0eb6 0x27ac05d8abd05da) (w 0x6cc0d781a9015e 0x7640eb81db0c4e 0x27a431b89f903ba 0x8ac00b89f50c72)) (q (w 0x144f383530a42 0x2152057c01513fe 0x27544f6884d09ce 0x2ec17689c100ba) (w 0x1e2434887b71d9a 0x207c4fe85530eb6 0x6cc0d787f90e4a 0x27e40ee81d903b6))) (q (q (w 0x27d431c89e90c6e 0x144f38521002e 0x1eda067c01513fe 0x4c63ad87890d22) (w 0x90c08c820706d9 0x1e840be86751c56 0x28dc09889fd1602 0x2bc4a789471196)) (q (w 0x27e40ec81d7019e 0x8ac00b89f50c6e 0x144f383530a42 0x2be16e801513fe) (w 0x207c3d082e302f9 0x2bc1a789fd1602 0x27fc00289e706a6 0x27d431b89f9002a)))) (q (q (q (w 0x90a057c22b002e 0x36b2067cb1711d2 0x122c7ce8a510b9a 0x1f54060860f13da) (w 0x1dcc46188c71456 0x56e4f5879505a2 0xf3447289c70fcd 0x91c03080c3123e)) (q (w 0x33c107815b13a6 0x142c2a285150a26 0x6cc0d786751c56 0x1dcc0ec81d703b6) (w 0xb44290863913d2 0x2bc4f283430f2a 0xd8440f8abd18f6 0x544ff800513ce))) (q (q (w 0x5c4fa863713f2 0x33e453187e6819f 0xfa435f815b8abe 0x105c20c81f513da) (w 0x1d2c3a18aff0dc6 0x2af44f580cf0f9a 0x6a43b2881f06c2 0x279c3b986270366)) (q (w 0x27a431b89f9000a 0x1e5400b89f50c72 0x544ff80af13ca 0x1a440aa8130819f) (w 0x27941a180cf13fa 0x27fc0ec81d7015e 0x148400b89f5002a 0x1afc1f98434815f))))) (q (q (q (q (w 0x29e458187df13da 0x1fe439287af136a 0x33e3c4800513ce 0x4c64fe8b0115f9) (w 0x55c2af84e71c59 0xb240aac7890ffa 0x144f3830513d6 0x9161a787890eb6)) (q (w 0x55c0db888101f9 0x1eec27685310ffa 0x27b4371809713d6 0x27d400289e7048a) (w 0x11f43bd4097869e 0x4c404b8a02836f 0x1ff429c81ea8263 0x1a4404b89d5036e))) (q (q (w 0xd841a989fd13ca 0x27fc00289e70262 0x14e4067409793ea 0x27f4348875b0ee6) (w 0x144f38725103e 0x18dc4fc80af012e 0x27a40eb81d903ba 0x27fc00b89f50c72)) (q (w 0x6cc31381db002a 0x29e40bf40978352 0x2f6c1a389b511c6 0x25c0d989e50ee6) (w 0x27f43ad87250ff2 0x27d431b89f9103e 0x27fc00289e7002e 0x163c79f40af802a)))) (q (q (q (w 0x1dcc2af84c101a2 0x124c23185ae8263 0x27a429c813113da 0x27f43c487250ff2) (w 0x144f389f9103e 0x27344b389c71432 0x233405180c11242 0x6cc0d781a905e6)) (q (w 0x27f43c4875b0ee6 0x144f389f9103e 0x1cd417c40a3938e 0x273c470877303b6) (w 0x27f433e868f0146 0x144f389f9103e 0x18dc31c85cb0b9e 0x544ff801713ea))) (q (q (w 0x55c07941318c4e 0x2ec25789ea81e7 0x213429c80f313aa 0x4c44e38a19139e) (w 0x173c33e868f0146 0x7740ed86270b96 0x27f43ad87250c72 0x27d431b89f9103e)) (q (w 0x27fc00289e7002e 0x14e439240a3802a 0x2205dc81f13fa 0x372412c80f3803e) (w 0x279a0bfc3550263 0x75e4ff80050762 0x28c03b83cd0fc1 0x33c568867d0d1e))))))) (q (q (q (q (q (q (w 0x1e243ad87f9035e 0x18e44f480af0176 0x6a40d986270ee6 0x279c392881f13fa) (w 0x27d431b89f9000a 0x28e00a89ff002e 0x27fc00283b513cd 0x256c63e89d48177)) (q (w 0x271c033848d1432 0xaac6078ad113d6 0x142c2ae81d7085e 0x2bc30880bb0146) (w 0x1c9440f89fd0eb6 0x27a43b981b30ff2 0x25c4ee82b70c72 0x544ff800513ce))) (q (q (w 0x5c4fa863713f2 0x21342768b6e80cf 0x1f7c05b89cf13d6 0x1afc4fe87890ffa) (w 0x120438b87150d56 0x275415b877315a2 0x277400289e702ce 0x4044f640a393fe)) (q (w 0x27ac057c7bb0a7e 0x1aac4fe875b016e 0x27d4051847d0e2e 0x279c0b389d5056e) (w 0x28e4ee89ff000a 0x27d43ad84a3015d 0x27ac2a18876815f 0x1ab44fe842f015e)))) (q (q (q (w 0x11f43c087170d56 0x107a057c611056e 0x4c401380190e06 0x2ee00483f3086a) (w 0x7fc4fe8b011af9 0x2f44f580bb13da 0x275405180af0012 0xd7c15b81a902ce)) (q (w 0x27744ff800513ce 0x199427189ea8147 0x237c5b2800b1ede 0x7c70740af9762) (w 0x27b41f984350ad2 0xadc05c89d5015e 0x2be4f282d106be 0x3345d884e31875))) (q (q (w 0x2bc00440bb8916 0x37244ff800513ce 0x27740d581af0352 0x27a404b80670146) (w 0x27d431b89f90c72 0x189c0ed81dd002e 0x27aa057c0150366 0x1dcc1f480bb016e)) (q (w 0x3704026841e819f 0x16c42ab84fd182a 0x15642af847d0f02 0x33c21a86bf0fce) (w 0x3a45d888db1392 0x144f3877305e2 0x27fc4f2879505a2 0x36c74040cf800e))))) (q (q (q (q (w 0x127421a8569071e 0x33c4f684cd07e6 0x28c05780b313aa 0x6cc0d482f103a2) (w 0x27a40ee81db0c4e 0x27e400a80970c72 0x19c00b89f50c6e 0x33427180f8802b)) (q (w 0x19e1608710802f 0x1d844048fbb0c45 0x144c2d840978c02 0x11f42808781036e) (w 0x2be49d80168147 0x199c21f86570831 0x33e20084cd0d32 0x34043a0812b0269))) (q (q (w 0x40653c8a2b0ac6 0x16f41e68d630361 0x117c2af85631492 0x18c4362846508d6) (w 0x20045188a790fc6 0x11f429a412b8d8a 0x4561a781148263 0x3421c850f1935)) (q (w 0x4942c9859700f2 0x21244b380fd024e 0x2772006c15716ca 0x1a9c4ee4079811e) (w 0x4d63c284c4811f 0x1e0a0b3cc1913b9 0x12945b041b190fa 0x68c4ee41b7834a)))) (q (q (q (w 0x1a2c3b485ef0347 0x1a9442041d78cea 0x11f4250878083b7 0x7ae1688a5083bb) (w 0x2772122c28f1b3d 0x6a4376427186ca 0x28ac53c899d0fbe 0xadc13b868c8513)) (q (w 0x9de35a8363103e 0xa82149c28f13b9 0xf643f2429d80da 0x1ac414986f48543) (w 0x1b340bc42938cea 0x1c8c5c686d70ce6 0x192c38b42ab8b86 0x214c4ee42b788fa))) (q (q (w 0xb8654f83230593 0x1edc119823103d9 0x239451b8845065a 0x6cc5a988d911ba) (w 0x8c61a2878f05a2 0x2772119c79119bd 0x8844ee424f849e 0xb9674d8e4a8443)) (q (w 0x1322176c0571ed5 0x43c24880a5129e 0x9f422040a585b2 0xc0e68487b685e7) (w 0x31f2185c18b1de1 0x1df43c9434d9b46 0x12ac3988c8886ab 0x3b3a1b1ca1912de)))))) (q (q (q (q (q (w 0xd7c4ee43659432 0xad615a89dc86bf 0x2772159c2b313b9 0x1ac44ee41a18342) (w 0x96612c89dc86db 0x2772128c25113b9 0x95c4ee425584aa 0x896115822484af)) (q (w 0x2772113c22b044d 0x8ac35c42af855e 0xe8e11586bc86fb 0x1aea1ebc6a113b9) (w 0x88c4ee43db8456 0x1ae115806a8447 0x2772152c2a513b9 0x92c4ee42498492))) (q (q (w 0x19603289dc8497 0x27721efcab313b9 0x31644ee43e1959a 0x10e65d689dc884b) (w 0x2772231cce713b9 0x30844ee4491952e 0x12666b389dc8927 0x277224fcd3513b9)) (q (w 0x36ec4ee44af9a06 0x13566e389dc8983 0x3a9208cc22b0231 0x234c4ee44e78456) (w 0x6660cc89dc8a6b 0x27722a9cdc913b9 0x32c4ee40d581aa 0x15861158a248197)))) (q (q (q (w 0x5e209dc22b0275 0x187c4ee41798456 0x162e42f89dc8aeb 0xb8a1aec35d13b9) (w 0x8ac0d342e38456 0x16363e489dc834f 0x2772163c22b058d 0x35f44ee458f9042)) (q (w 0x139627289dc8b43 0xe12126c22b0499 0x8ac0a843858456 0x8ae115854682a3) (w 0x27720bfc17f13b9 0xbb44ee427784ee 0xc3e187839885db 0x31220e9c1d30631))) (q (q (w 0x1b5218cc313019a 0xd721ccc7fb0d06 0x1fec689435d8f3a 0x169e3ad85da8a8f) (w 0x55c0918d431b05 0x2ea46a18e268b5f 0x17061e88b808b7b 0x323a100c201180d)) (q (w 0xc4c02a45c58626 0x26844b3829e8b97 0x9ac4f986c308c2 0x17ba2e6c80109da) (w 0x37021b6c1a306da 0x17d22edc4bb004e 0xa472b45ff8c9a 0xa603780ed09ae))))) (q (q (q (q (w 0x5b2076c1cf0405 0x37fc2ee416d866e 0x80e34783cb0a76 0x21b20b6c35302d9) (w 0x339448c8d6b0416 0xb4446c88dd02b2 0x1d7c0d983131f62 0x6343ca862d0b6e)) (q (w 0x14ee6ca894c866f 0x552182c34f0609 0xd3c0e34155869e 0x2b440b9833c838f) (w 0x12e625c85ec867b 0x1e0a2eec58f0775 0x884128460190d2 0x37e23b80de8c0b))) (q (q (w 0x11c2099c1330add 0x15c42824085810a 0x1412238c5b30aae 0x16cc2ab8b290af2) (w 0x6d60da886e8af3 0x1e744f3827715fd 0x9c43b287cd0b8e 0x200456142778962)) (q (w 0xc2e189830a8b8f 0x29aa306c32115f1 0x15c3f687db0156 0x1d94329461187fa) (w 0x187e64f884e8c2f 0x200a19ec7250679 0x18ec432463d82e6 0x9de2d082768c87)))) (q (q (q (w 0x1a2c32145a18eca 0x168c38a4643851e 0x59e02b81668ca7 0x1160228eb71d59) (w 0x8b611685631c75 0x1d215cceb70571 0x69c13b44d789ae 0x20bc4ff41a78eca)) (q (w 0x444086860084ef 0xcb419787b70412 0x18063c788e71376 0x106c21182a11c65) (w 0x1e6c1aa89ec8543 0x89412443558e46 0x1e9c3a286730666 0x1a64389826f0fee))) (q (q (w 0x8ba124c79b0e46 0x120c19a80750e7a 0x15ec34c879b0b36 0x195e3b28334845f) (w 0x5e43e6465d8d32 0x8bc3cd84e50eca 0x15ec39186d70d32 0x12dc2ed841c8ccb)) (q (w 0x191433983f90b86 0x24c32e85990cca 0x1c4c1378b2d00ea 0x1c8c2bd822f166a) (w 0x1e6c34c86d70532 0x275400989e6845f 0x245220ec9eb0533 0xf1431584051902)))))))) (q (q (q (q (q (q (q (w 0x14843eb82ab13ea 0x138422c873915be 0x16c423e89e907d6 0xd5475e877f11ae) (w 0x1d14339833313d6 0x1a6430f87a70fee 0x1c8c11786930dae 0x18f457b42ab8f36)) (q (w 0xaae391822f0556 0x2b7c155859f0491 0x1a6411787f70e72 0x8be3cd87230dae) (w 0x20c4f080d10e6d 0x364464a8c930a7a 0x1d7c2db83c5067e 0x27d41f5848b0dd2))) (q (q (w 0x189c25b81fb0306 0x9e41aa87150cea 0x4143f9871304b6 0x220c56488d7020e) (w 0xe0426e8cbd0aae 0x275428089e917f6 0x1c8c34989e70026 0x20e117882d0f36)) (q (w 0x13fc2ab813902e9 0x1c8c04189eb0a96 0x5bc41685568107 0x8bc1bd801313aa) (w 0x20e4f380830e46 0x1d8c1ad80b70235 0x169443c88f1027e 0x10bc391879b0b3e)))) (q (q (q (w 0xe1c0418477045e 0x167c23b822f085e 0x1a4c041847d07aa 0x324a082c79b0e46) (w 0x16dc315875f078a 0xd5433a83eb13ea 0x1a4c39c87f315be 0x41e391879b197a)) (q (w 0x41c3fb87030cad 0x41427f89e913d6 0x120c23e859f17f6 0x1e6c391808308b2) (w 0x166432b408389ba 0x20c2b98e2b0106 0xd5427081068107 0x27a422c87031106))) (q (q (w 0x16a42d687b113d6 0x15cc2a283e50b7e 0x20c3cd87231c56 0x1ec44428334820b) (w 0x1c8c2b985450b5a 0x20e08280830f36 0x20e041822f085d 0x414041854d0cad)) (q (w 0x38aa082c39d0107 0x20c43181050a8a 0xc62041c7230f36 0x82419841058072) (w 0x175a083c32d1c4a 0x7d208dc5b90cfe 0x4fe715842f06c2 0xe7a0baca9f1815))))) (q (q (q (q (w 0x4fc0fac6990f3a 0x20c4ff87ef0e46 0x20c3f789fe827f 0x7ee2b888168107) (w 0x20a117c5690e1d 0x4fc3cf854510c6 0x1fbc76b40838e46 0x20f209fc6e90e4a)) (q (w 0xcb4197821b0222 0x1d443ca82888493 0x2d9c127425b8e8e 0x7c144c3df055e) (w 0xaae0d083610032 0x10ba18cc3530679 0xff43b481d50146 0x28e392847d0736))) (q (q (w 0x16cc026881d1e75 0xfcc27b80d90846 0x36623e81dd0e4a 0x27d2033c48100cd) (w 0x12e2198c9e90c72 0xd144f243338ece 0xcfe71e8672866b 0x14e43fe83130b5d)) (q (w 0x207c1b08abc86ab 0x27e431b89f48703 0xe762408f64870f 0xf9639281ef199d) (w 0x101627b85710b61 0x2d0a211c3fd0fb5 0x6c406944b99572 0x444050810d048e)))) (q (q (q (w 0x389418981e103ca 0x232c4ce82ff0186 0x1dcc00a88e111da 0x69a050c2d10f12) (w 0xd2a069c9fd103e 0x22044b180fd1cce 0x13b410b8e21077a 0x204c1a541a782ae)) (q (w 0x24f442689651976 0x6c62e78ecf1286 0x10d20f0c7250f75 0x10d20f2c56904f2) (w 0x2a941dd870504da 0xc8c0b642478646 0x152e1f9862082db 0x15363bc82d1119d))) (q (q (w 0x25c469e81d31c99 0x12ba007c00f1376 0x1fe4403888b1046 0x27e47a789e70f5a) (w 0x1c5c25b841283a7 0x27fc76b848309ca 0x1c32257c9f900de 0x76412144218842)) (q (w 0x82c16b8cb310e2 0x93a0ecc18d0b76 0x1dd216bc35f055e 0xb1616880c3058a) (w 0x27fa272c57713fd 0x55c09345778e52 0x27f458087cc8b4b 0x218a2d7c6750d22)))))) (q (q (q (q (q (w 0x27fa2ddc71d0f3e 0x354c05845738ae6 0x1a747c940b181ce 0xc4618889e681cf) (w 0xa9a2dfc6990ce1 0x192c16142a786a6 0x16ee2a285ba8587 0x311a073c79d01cd)) (q (w 0x1d741c945cf89de 0x163e564858e8727 0xe6a2edcfcd10a1 0x14042fb439b8792) (w 0x70e15e81c28bef 0xdb20dbc3fd036d 0x2ac416b436d8ec2 0x187e3b0862285af))) (q (q (w 0x190214fc4ed053d 0xc4c1c446218ec2 0x50e3a481428713 0x29720cac76f0329) (w 0xc7c02346238eee 0xc7e4038496808f 0x4c20d6c76f0359 0x18dc12241318a02)) (q (w 0x125e32a81e0848b 0x169231cc2d105ed 0x138c73e45a58a66 0x19063ae86ee8c7b) (w 0xe621c2c73d0709 0x1de405d43998f12 0x29606380a48177 0x197a063c69d019d)))) (q (q (q (w 0x18c41ca40cf8ede 0x80e3ae8202872b 0x369a322c7690f71 0x1dbc11b46558ebe) (w 0x85e3ae8216846f 0x17ca043c75d010d 0x1d7c30945f38eba 0x9763ad825c8c27)) (q (w 0x62a171c35705c5 0x1e5c040418b8c66 0x30e1a180c28103 0x102a1abc75f06c5) (w 0x1dbc09543638eb6 0x7e63af81f88257 0x20a014c2bf0051 0x1dcc08042bf900a))) (q (q (w 0xa1e18982868203 0x41a1a2c3450c01 0x1d6c00741078686 0xc9e3ae8326801f) (w 0x27fa205c4f514d1 0x1df44ff44f58efe 0x195e3d189fe8c03 0x27fa32ec7a513fd)) (q (w 0x20544ff44cf899e 0x199640889fe8cbf 0x27fa338c81913fd 0x1fd44ff437f86fe) (w 0x19de3f989fe8ce7 0x27fa209c41313fd 0xdd44ff467f8dba 0xdbe1b789fe86eb))))) (q (q (q (q (w 0x27fa2a7c54f13fd 0xddc4ff457d8afa 0xde61bc89fe86ef 0x27fa294c52913fd) (w 0x15ec4ff46898e3e 0x1a363fb89fe8af7 0xfda349c7d70dc9 0x1f5c2c143f78fae)) (q (w 0xe3e3eb838e8b07 0x1d22c4c7d70b11 0xbcc346469f8af6 0x1a863ac831c85e7) (w 0x1a3421f84e507e9 0x2dd2353c4010a52 0x1aae277803919ea 0x183a356c4e917c5))) (q (q (w 0x25fa358c5590182 0x13cc30084e50816 0x12840cb440b892a 0x12567e68b6c832f) (w 0x278450085c513a9 0x27d424a80d313ae 0x1eb43548f7313d2 0x27ac1b0861f0106)) (q (w 0x207c0fa842f103e 0x148433a835681a7 0x207c2d08863073e 0x6342d78b7a83eb) (w 0x207c4fa83610b42 0x20c4f585330106 0x34c3cf881f0c3e 0xb8c1c745c593d2)))) (q (q (q (w 0x19245ee81390bb6 0x218c1cf82bd0642 0x207c4eb80110b42 0x34e2e280d30f3e) (w 0xf2431085250841 0x20c02b80970d46 0x83c4188cfc812f 0x59411d838d046a)) (q (w 0x34a210c8e314f2 0x207c55e40d38702 0x1cf43a585f08b8b 0x1b8c3f681ca8bb7) (w 0x6c24a85690bb6 0x10bc23a86a90e1a 0x207c250860707e6 0x140c20d45db81a6))) (q (q (w 0x1c341368591011a 0x1aa41ec84950e2e 0x20c40f871b085e 0x89432d426d8942) (w 0x16fc15f870f04e6 0x11d421785250d32 0x896250881f04da 0x1ee3ce869900f5)) (q (w 0x9b640f86a9073d 0x27ac4f6877102b5 0x1e1c20b83e902b7 0x1afc136874b0e86) (w 0x10bc23a86a90e1a 0x242ed822500f6 0x34c40f84a10106 0xfcc0ad42258b8a))))))) (q (q (q (q (q (q (w 0x1714069808307d2 0x1c3413687870d7e 0x1ec21784750d52 0x1ee06984a1103e) (w 0xa0c15f822b0cb5 0x3cc421786990b7e 0x1ec2c88507081a 0x171406984a1103e)) (q (w 0x1a64775863e80f7 0x1ce420b415b8f3a 0x1d0c20b422b8e7a 0x72c11587cd0e96) (w 0x112c20f804d011a 0xe743e884950ad2 0x10bc23a86a91e62 0x894003807b02b6))) (q (q (w 0x13606984a1103e 0x40c03dc06f071d 0x40e00383e7083e 0x91c6f784db0a05) (w 0x145421480830206 0x15a411383390a26 0x105c3a984b1085a 0x1c0c15087cf0a32)) (q (w 0x171425087cd086a 0x1e7c069881f0426 0x6c3f64103809a 0x2342818e890012) (w 0x1f3c28980830206 0x1f3421a87030542 0x207c10985c50942 0x6e026879f01a6)))) (q (q (q (w 0x1c06d83e709ad 0x140c30780079bde 0xa8400d86e708b6 0x20c21a85690e06) (w 0x171406982130942 0x144c28a87cd0852 0x13440f879f0f9e 0x300427d80068037)) (q (w 0xc9407240078852 0x1d206dc06f0052 0x1e00380db0282 0xaf440f81390c91) (w 0x156c192850281b7 0x136c06d80750052 0x20c37381c5000e 0x14542e280d30426))) (q (q (w 0x207c3cf87cf0a26 0x72a003c01b009a 0xa606984a103ca 0x140c150848117f9) (w 0x20c40f808d0426 0x234183860e811b 0x144c00d80070052 0x128440f87cf0a2a)) (q (w 0x1343cf85c501a6 0xc8401440078eca 0x140c1508703086a 0x84c25080830646) (w 0x38dc26685c501a6 0x1e7c00387390f9a 0x1d200dc04d103e 0xa6240870b15aa))))) (q (q (q (q (w 0x2a941dd82bd048d 0x79401482a10a06 0x133471b87cd0036 0x128404180070e72) (w 0x1714069881f0426 0x365a003c04d0f3e 0x2fa00dc55f1f3a 0x961778561004a)) (q (w 0x14844f687710035 0x31ec04189eb10c6 0x1e7c40f82130b8a 0x1c1f983e9009a) (w 0x8ba003c36101a6 0x11ec389401b855a 0x144c71440298d52 0x1d40148863073e))) (q (q (w 0x1a341bc83771652 0x1c2678b8d0826 0xcd44fe4007903e 0x197432b842e8053) (w 0x275c0fc89d4809b 0x37f2046c9f513d2 0x27944f689d50ffa 0x1e2431e40d393fa)) (q (w 0x36e4fe89ed13aa 0x2d1a072c4e90209 0x2bc01d410380de 0x27f44f689e113aa) (w 0x464125809d0056 0x89c125809c815f 0x14140578009007e 0xeb41d784830b62)))) (q (q (q (w 0xce456889eb06d6 0x144c28b85190a86 0xb741b48083085e 0xcf4186872502da) (w 0x155201fc45106a6 0x20c01f80af885a 0x1c403d410588a2 0x279411889d680f7)) (q (w 0x138c4ea415b93fa 0xd1c06d416d93da 0x19d40f2c9fd13ca 0x4141918083044b) (w 0x3d9c0fb410593d6 0x1c9403981310166 0x1c1c09d822503ef 0x20c09c83bb093e))) (q (q (w 0x89e18c872513d6 0x3b941d18bdd07bd 0x5c4112422b8ca2 0x144c1138b290776) (w 0x1c9404184a30aaa 0x1f6a0b8c31908a2 0x27943c78137096a 0xc4c4f389e10632)) (q (w 0x27541a7876b062a 0x20c4fe89f513ae 0x19ac34b830d0a42 0x10bc2aa86690ada) (w 0x1c52113c4510106 0xdc41d3848307ee 0xff42f0822f97fa 0x4ec3c287690eae)))))) (q (q (q (q (q (w 0xf941ba835f03ca 0x279c4f0831905b6 0x275c4f583150626 0x14542a189d5027e) (w 0x20c113842d0a2e 0x89e500830d0cea 0x9dc05c80d70011 0x108a06bc4f50a2e)) (q (w 0x74400842318ed2 0x120c0274247844e 0x1a32027c715040a 0x1fbc2bd84cf009a) (w 0x114415e8b2d0e12 0x9dc217424b844e 0x25fa136c577009a 0x9ce21783f50a2a))) (q (q (w 0x7402780b51361 0x9cc20a8739049a 0x167c23e80750282 0x20c38a859b0906) (w 0x7f40e2820507fa 0x92c09f830d1f9a 0x11441138697011e 0x89a05ac227033a)) (q (w 0x202c16441419562 0x7f40e287ef0497 0xacc7e6830d0282 0x2d404184510746) (w 0x2d6228826d044e 0x155205ec0bd0aa9 0x20c05e8009016e 0x50621680bd88a2)))) (q (q (q (w 0xc444ea40b5816a 0x11f43928a9c84e7 0xddc03a42838ca2 0x14142d8407586f2) (w 0x1d4300880b0906 0xa86392868d06ee 0xe8c7728279039d 0x8aa159c0830592)) (q (w 0x202c2d1871504f2 0x9cc39282bd0566 0x89c18684510106 0x28040a080b5048e) (w 0x6741d18ab0816b 0x344400e80088457 0xb241d18769049a 0x1fbc3c0840f0812))) (q (q (w 0x9ec102870307ee 0x1c14041822b03fa 0x9ce333842f0dfe 0x145c13981cf0825) (w 0x7f413d8247085e 0x20c22886670456 0xc3437f8705044e 0x2cc02040b5816a)) (q (w 0x150c20e4041840a 0x9f412580b3885e 0x7f6500866708a2 0xa62113c35f07c9) (w 0x150c4f587ef01ae 0xf9206bc01103a2 0x8c406b8375045e 0x145428b83a30dfe))))) (q (q (q (q (w 0x1144333842f0e02 0x1652117c08303fa 0x2d4c16281a90b9e 0x1724139899d13ae) (w 0x28ac16886670746 0x270444c89b511c6 0x1d743db89bb127a 0x27f41a7878f0c7a)) (q (w 0x3b9a118c6750106 0x1ddc20282f907aa 0x19fc20986011016 0x1c0431e89ed0462) (w 0xb44333842f0e06 0x1e3c3db89b51456 0x1d741a7831913ca 0x8c633a808313fa))) (q (q (w 0x280a123c22b0081 0x7f405a85210462 0x27ac28a85170a26 0x1144333842f0a86) (w 0x91a118c22f13c2 0x1c1433386ff0106 0x180c320897a848f 0x91c4eb8b250366)) (q (w 0x137427c89ed07d6 0x4c43bb85b113d2 0xa6433f841302d2 0x8bc4f082310fde) (w 0x10bc289854313d6 0x1c0435f867513fa 0x20c22881fd0e06 0x28dc2f941fd8cce)))) (q (q (q (w 0x1144059422f9432 0x27f2059ca010cce 0xb446cc42318106 0x136c1b780c113ca) (w 0xf5428280390c02 0x91e0d9877713d2 0xec49c8a2b1de1 0x91c20289ed019a)) (q (w 0x275433f880b0b62 0x91c13e83f6848f 0x8c43818667016a 0xc5c4f085150a26) (w 0x2cc191832113ae 0x91e38089eb03fa 0x91c26e83af0b61 0x2cc38085130e06))) (q (q (w 0x2c626424783fa 0xbdc17c8cbb0012 0xe8446c88811a22 0xd3c320876907fa) (w 0x275c4f086750746 0x101c67580f884e7 0xd8c1e28881122a 0x9cc047833113ea)) (q (w 0x133426e89e90072 0x1dcc08285b1080a 0x275c12384130f02 0x145c28a89d513c2) (w 0x114429080830a26 0x1c0c33386ff016a 0x2cc1918321062e 0x1c044f5823103fa))))))))) (q (q (q (q (q (q (q (q (w 0x1c843338451085e 0x7402740b38cce 0x1041028769049a 0x10b424f822b0746) (w 0xa0c38a85550b46 0x11440418321057a 0x1067b787250166 0x9e12680271361)) (q (w 0x10b417483fd0ed2 0x127c1dd85550276 0x1144041870b0b46 0x14120fec7251ede) (w 0x145c68885b1099a 0x1da42aa80bf0a26 0x8ae228808307fa 0x155428982e903ed))) (q (q (w 0x3dbc04181a50456 0x7f438a8b290f02 0x9c22880b30e4a 0x20c34b876907fa) (w 0x1c5432d8f6f08a2 0x9e059872503fa 0x9c0fbc13b0aa9 0x20c0fe87150cb6)) (q (w 0x1c947b780b308a2 0x196c22881f6804f 0x27f20fec0831ede 0x7f438a8459011a) (w 0x27ac05985210106 0xc8c02087251ede 0x379c20c41fd804e 0xff41368105099a)))) (q (q (q (w 0x9c18b81fd0d2e 0x1047b780b308a2 0xfc0518224804f 0x1a5c1fe826d0c16) (w 0x3dbc4f584510106 0x196c0fb84a10166 0x20c23e84a10e2a 0x3dbc39280b308a2)) (q (w 0x10bc28b82768083 0x28e39284510282 0x275c4f289af13d1 0xfc112414193aa) (w 0xb840518f6f13d6 0xf2404184510746 0x3e7a01fc041004e 0x27a41b183c50072))) (q (q (w 0x27f44ea89d713ea 0x7f678689d48147 0xd8c01c80c11535 0x275c4fa89e909b6) (w 0x27f405183e913aa 0x144c28a803f099a 0x148405a8fcd0c4e 0x11441d182e103fa)) (q (w 0x10401383c90106 0x11442178f6f13d6 0x11440418f6f015e 0x2a9c1e28fe6804f) (w 0x19d429089f513d2 0xaca01fc1fd004e 0x4419082bd0ca6 0x1c94059845113ae))))) (q (q (q (q (w 0x9c3138fa5004e 0x13a020c03f0d2e 0x674075804f8032 0x1c9419082bd0c9a) (w 0x1e1470b89de815f 0x32ec4f0887b062e 0x26ec18580f90d56 0x22044588731091e)) (q (w 0x36c31e88d912f6 0xd3c1178bb90f6e 0x275c3ae87890072 0x2bc4fe89d513d2) (w 0x7f401f808f0082 0x2d433a85210106 0xdec013876f0166 0x1d6c0ad403f9402))) (q (q (w 0x1064fe89e113ea 0xbd40f882d31781 0x25dc51588b905ee 0x3e34367828d12da) (w 0x27d40d98a331696 0x27f44f089d51da6 0x1dbc08289d7080a 0x1c9405a86750106)) (q (w 0x2cc141847d004e 0xc8c18b8f6f18f6 0x1062908040815f 0x27b44f28347086d) (w 0x155420289d513c2 0x27ac05a84510106 0x11f419183171ede 0x20c4fe80af0e4a)))) (q (q (q (w 0x2be1d780af06de 0x9c05a80830081 0x10618c80b30506 0x279436c834704a5) (w 0x27f43c489d513c2 0x104170824b06ee 0x3dbc63d80270106 0xa0c05789d70632)) (q (w 0x10629086750166 0x114404181f7044d 0x275c31689f4815f 0xa0c01380af0082) (w 0x5c2013cf6f0166 0x1d40a285b109ee 0x2ca41d68ac9074e 0x9c32587150582))) (q (q (w 0x3dbc4f5847d0166 0x280415040278e4a 0x145c2a180b3007e 0x1060138ec30a26) (w 0x2be46c897b14a5 0x1e2c6c080d1089d 0x28dc6b487b7077e 0x2c940d98c11015e)) (q (w 0x13841f5875d13ae 0x67405c84ac815f 0x27f44f480af0c9a 0x39a2057c9eb0106) (w 0x2bc23e81310c96 0x1d143b6860113da 0x2cc06b868d13c2 0x142c05a86750a42)))))) (q (q (q (q (q (w 0x279c4fe834f0a26 0x9dc2a189eb0532 0x11441d180410fde 0x145c09f842d0106) (w 0x2be50082988083 0x2bc01382e10541 0x145c28986770082 0x2cc346854313d6)) (q (w 0x10628b8513027e 0x1043f78027007d 0x1804262403f817a 0x1804346404189ca) (w 0x39fa05ec4e5016b 0x2f41fa40d18976 0x14a432b80d7882a 0xff4267887307b6))) (q (q (w 0x195c19f843e81f3 0x27a2082c4cf0a52 0x4c64fc89f50c6a 0x954128802100d1) (w 0x56e33285a08043 0x36720a8c1510aa1 0x1154034417182e6 0xae01580f483e3)) (q (w 0x155a0fbcfaf0539 0x207c2d042258ce6 0x7be0f7858c8457 0x1e8430b82e302f9) (w 0x19a4333860a8463 0x53c2b18a98848f 0x4862768120829f 0x16a2125c54f02d1)))) (q (q (q (w 0x65c03a424d807e 0x195c35341978ce2 0x376c2d34253899e 0x1d7c19889e9078a) (w 0x11642d8425593ea 0x1afc13e86f702d2 0x27b427284f9017a 0x1b1c4b8899b0252)) (q (w 0x280a094c687031a 0x9ce4f389eb0026 0x9de4fe808313f1 0x93623e824d0f31) (w 0x1eda0b7c16f1005 0x24c15c427d9a0e 0xace18986b2851b 0x13dc15cc7c500e9))) (q (q (w 0x27a40fe8d2c857f 0x25c415f82c993d6 0x27b44dd84e5127a 0x14fc344863d0f6e) (w 0x1e3c1a389eb01d2 0x196c2578074857f 0x23845a942e180b6 0x128435f8c411306)) (q (w 0xb8423e87170e26 0x19d43418edd0cb6 0xdbc4f282d1057e 0x27d41ba89e10626) (w 0x27f4501805b0d12 0x2792170c9d718f6 0x1a4415f82e386de 0xbe61ba89e0857f))))) (q (q (q (q (w 0x27f450182bf05c1 0x16c4fa89d718f6 0x102c07f85ac857f 0x14a405e42e189ca) (w 0x15242a1842f0cae 0xafa170c4f305c2 0xc9402242bf9ede 0x5cc26e89d5008b)) (q (w 0xb445d3837a860f 0xafc0e889ed079e 0x279450184e50ab2 0x5c2188c05b06de) (w 0x1a24188830d06be 0xc4602d8075057e 0xc561078541020d 0x1e3c4fa830506f5))) (q (q (w 0xdbc4f2831113da 0xc4650184e500b6 0xdea192c67f0505 0x21c55043358c7a) (w 0x1edc4dd893d12e2 0x1ec44fc8edd0a42 0x1e3c3ad84f902de 0x5d419d836f13ca)) (q (w 0x17dc4f483790552 0xafc18880750d12 0xd7a0b7c9f500b6 0xf1429f827d0d22) (w 0x11427f89eb0916 0x27a40b789ed060e 0x27540ba85f70676 0xc44008875b0d12)))) (q (q (q (w 0xde415481d113ea 0x1e3c03a8173057e 0x11602d836f13ca 0x12a40c880ef107d) (w 0x218408f83cb1062 0x83c1048a21020e 0xcb41978d1d0416 0x26fc47181491132)) (q (w 0x1edc49e89b51382 0x1e3c3ad853f068a 0xb82077c69105a2 0x13cc02087c507aa) (w 0xcec1af80ef13d6 0xf3c344832102e2 0x1dc4f281d10022 0xd1418a832c823f))) (q (q (w 0x1e3c46c88db11ca 0x2dc04a8f988293 0x18ac6d840b78aae 0x5be4f482530b6e) (w 0x41c0b784fd0f89 0x25c44da865911c6 0x14841a287b70e42 0x52417f81a9016e)) (q (w 0xd7c348830513d6 0x1de419081710676 0x11408f89ed019a 0x1dc0b9878f05a2) (w 0xde403a89e50552 0xf3c3ad868906de 0x7444fa805b0622 0xf141814045857e))))))) (q (q (q (q (q (q (w 0x2de3ad853f09de 0x16a022c04513f9 0x3541cf411f8646 0x3565c686890b76) (w 0x2f4346891113d9 0xb445c58667099e 0x31ec4fc89e1105a 0xe7c43189eb13ae)) (q (w 0x279408f89d501aa 0xdbc186808313ea 0x16c34483a50ec6 0xdf206ac045171a) (w 0xdf208fc17d1db2 0x5be3e68ed90cce 0xc8402d831701a9 0x4244ea40d580b6))) (q (q (w 0x2c42ac8599174e 0x1d945c584cf0d1a 0x2e3405e875f10c6 0x4a47b440b18d12) (w 0x2c418989d5051a 0x27844f6838705a2 0x27d44f289d713f2 0x27ac1bc837506de)) (q (w 0x19a4049827f0ec6 0x2f41cf8ed906fa 0x5cc1dd82b502de 0x20c06a876500ea) (w 0x16c3448045171a 0x20e022805b06c2 0xd84344817100e9 0x16c02280d50106)))) (q (q (q (w 0x20e00a8638808b 0x3b643e681510f9d 0x2c613880ca8127 0x126c2be83f309b5) (w 0x18044f640cb899e 0x3b658680ec81ab 0x1754120823f0b49 0x24fc44c8a1f113a)) (q (w 0x16dc5c283c51286 0xae060802a8213 0x4a61a185390fe1 0x54629989ad0755) (w 0x2fb4313810913d1 0xddc04881cf01da 0x31ec4f5864900ea 0x1144fa8381057a))) (q (q (w 0xc8450089d506ea 0x24a076c05b0cbe 0x275c07680939ede 0xd8432f8765008a) (w 0x27b2076cb8d00b6 0x28cc10886bf016a 0x27ac28983130366 0xe0471589e118f6)) (q (w 0x3b41cf867510c6 0x2e341ba8a0113aa 0x27d4022805b0cbe 0x27841898b4a816b) (w 0x3b405a89f9051e 0x19d450089f513aa 0x197c1ba8b8d073e 0x16407740b580b6))))) (q (q (q (q (w 0x1edc4e088990b4a 0x14e4348875b0f1e 0x27f41e7837b069e 0x11450089d5016a) (w 0x3b602d82e313ea 0x27f4076812905c5 0x2d402d804513ea 0x1d940498044816b)) (q (w 0x16c32f800706c2 0xb2a049cb8d016a 0x8142c082eb10ae 0x1a34200806f0776) (w 0xe8c03a8099012a 0x3b5438a813b009a 0x104c7e682bd0e1e 0x2d426780450ce2))) (q (q (w 0x16c4eb83210126 0x25640389fc80df 0xfcc307802b083d 0x11644f68559077a) (w 0xec6f584a90912 0x14e427689411526 0xae4db89e902ae 0x24f44b384c706f6)) (q (w 0x26ec4df89e9109a 0xd3c13489b71382 0x25434389fd13aa 0x1bc4fc8a0113ae) (w 0x24c05a804513ea 0x27f400389f880df 0x52a049c0b500b6 0x26ec465897103b2)))) (q (q (q (w 0x14e43db89b51382 0xdbc4f280290f1e 0x2754037805b008a 0x1a443ad87ad1402) (w 0x27f2049c9f50126 0x72c06340958cbe 0x1a341bc8377111e 0x5bc431837506fa)) (q (w 0x2e341cf83611db2 0x2d4267805b008a 0x24c374806f03a2 0x16c580809513fa) (w 0x87c088832e8133 0x1b4c4c888bb112e 0x78c65982650e56 0x25c412282431e32))) (q (q (w 0x266422f88e31196 0x2ecc4da89c11376 0x14e41348115179a 0x2643ad8807069e) (w 0x1a1c0c680b5008a 0x24c14789f50c6e 0x196c0cb406f80de 0x144c17940938826)) (q (w 0x100429484188133 0xaac09e40b5899e 0xc8455884c11682 0xd74063c76513ae) (w 0x1bc02d865f01db 0x84406a40ef8eca 0x35618981b305e6 0x3dc4f680c10195)))))) (q (q (q (q (q (w 0x45627681571b06 0x28ac50c8ce50699 0x1dc08a887f1102 0x323c4f480d500ea) (w 0x144c189863709da 0x27e44f089eb18f6 0x27d4058842f1406 0xd741ba815b008a)) (q (w 0xd7c3b28ed910c6 0x2e3402d865f00de 0x19b414440b181de 0x163c045809105ae) (w 0xd7c1dd836f00ea 0x22e55882af0642 0x24a048c0b113f9 0x16c4fa83310c5a))) (q (q (w 0xf141b240b180de 0x15bc483806281df 0xf4444c8d1d0b4a 0x34e414b863d1382) (w 0x1d6c1a3878f17b6 0x13b47108963148e 0x4567ee82e30a62 0x38844b18d1f02ae)) (q (w 0x14c427689f91dba 0x22c4f587f90ce2 0x1144fa89d71ede 0x16c03780910f5a) (w 0xc844eb41299406 0x339448c8d6a8277 0x56446c88dd01de 0xc4c3ad81b316a6)))) (q (q (q (w 0x80c001889681df 0x25bc51b89191212 0x12341f68001030e 0x229407788d911ba) (w 0x1e3c1688b5302b2 0x1d6c1b789e5068e 0xc4c02a8c8f09da 0x27a404981b30eee)) (q (w 0x24402289f5191e 0xdd44f083130162 0x280c02d806f13f2 0x452000c37b0252) (w 0x13b4090832712c6 0x55c31b88070d06 0x4a4000837b0626 0x11402d80911406))) (q (q (w 0x16c17c806f13ea 0x27e42e289ea8003 0x11633084308007 0x4e41c7807102ed) (w 0x4415e86490462 0x144f3881f13ae 0x37a202ac9fd1602 0xa0417b80fd0192)) (q (w 0x7d45a588d91102 0xcdc4f287a10b5e 0x43b783130366 0x1c3168361103e) (w 0xc5c012405b93ea 0x42402d89e105b6 0x55c02a81d10c5a 0x1c0018c7b09da))))) (q (q (q (q (w 0x27f458083610702 0x400289e713ea 0x1082001ca0113aa 0x1dcc4f2802905a2) (w 0x62410681b480ab 0x24c449688331096 0x17402c846f192e 0x4b41d0852f0e62)) (q (w 0x169414f8523135a 0x1d6c276866f016e 0x27540ab87890d22 0x29e44de85391402) (w 0x24f44e08899136a 0x2b6c4df89671376 0x27d400187fd069e 0xf3c1bd80010ee6))) (q (q (w 0x7a4060826080b3 0xfcc699860f034e 0x122439885590942 0x13b43378deb0592) (w 0x27b40ab86910946 0x25c449e875b02aa 0x2b6c4df89671376 0x1e241a781370ffa)) (q (w 0xdec29c89f50002 0x28044ea800300b2 0x96c358400393f2 0x29e451589b90faa) (w 0x8ea02dc3f300b3 0x8d2037c343173a 0x116168823b008a 0x112048c79503d5)))) (q (q (q (w 0xc13b40458686 0x155c0a2838e8127 0x70c37380b30ad2 0x1c9423e81dd0506) (w 0x2058c3210632 0x1afc3f340b38fde 0x275c12682830ab2 0x1dbc09b8b2914f2)) (q (w 0x125c27b816b136a 0xd3c29f80db0f6e 0x27d4348875b0f5a 0x3a400080930f12) (w 0x11f405987251406 0x2da001c37b0006 0x1e244fa8691069e 0x27a450180010126))) (q (q (w 0xe4fc837b0006 0x1a4a049ca791ae5 0x182c12386e304f6 0x1bcc25e822c8167) (w 0x393c2c28a070dea 0x1a1c36285b70c52 0xc3fd878913ea 0x25c44da8a791462)) (q (w 0x1dcc4de89251376 0x13dc37e40ef8002 0x1419089e681fb 0x6ec1e641098002) (w 0xb9454c846b08be 0xb441a180810bb2 0x20043b986870f2a 0xc31485b70002)))))))) (q (q (q (q (q (w 0x14bc6da411593ea 0x25b44ba8a791482 0x31fc7268285052a 0x4544f2860d0306) (w 0xf3c4eb89f50d0e 0xc400800513ce 0x139a08ac5330002 0x20a450484010152)) (q (w 0xd843d0860d05ba 0x258c14f40a98642 0x8cc2d284611126 0x29e406182351246) (w 0x15740a7834311c6 0x1e5427685331532 0x4a6400877302ae 0x375c47289c70469))) (q (q (w 0x16942978cad0186 0x4a4448893912c2 0xd0c0a78a990aba 0x133405489e50f2a) (w 0x13b410089ed022a 0x27d4400853302ae 0x275c00289e70006 0x2a600083cf0ee6)) (q (w 0x4341f687d90ad5 0xcbc45a87e7091a 0x238c5188a790122 0x1b1416887950ee6) (w 0x2464fa85b70002 0x239c1f4897d1169 0xf2c17784310286 0x39342ea81830322)))) (q (q (q (w 0x12fc27b809112da 0x1a1c040862907f6 0x16dc16883430006 0x10c2048c00113ea) (w 0x269447383d10796 0x27b424584e30a9a 0x1a1c2db80810122 0x280400889f50006)) (q (w 0x275c00289e70642 0xf3c16880010f2a 0x1d341cf40818686 0x1c7400080b301fa) (w 0x32744844091898e 0x15941f785b91432 0x2e9c05d8eb911b2 0x122c00089f51762))) (q (q (w 0x8240df40bb89c6 0x390411d838d0992 0x1dcc51588e3128a 0x33b47c4806e822b) (w 0x1f3c3a78f71013e 0x10ec290852b07a2 0x45449c8c071576 0x27b424584e3019a)) (q (w 0xd0c04083850122 0x8c44f2879505a2 0xc8450180a90e3a 0x31ec3b283611402) (w 0xc37489f513d6 0x27f41fd800513ce 0xf3c3b9801113ae 0x1732037cf6f0002))))) (q (q (q (q (w 0x13b454c814f0aba 0x9ac364853302ae 0x18dc3b98a031002 0xa3c4008c7f13d6) (w 0x634001868718f6 0x43ca89f500de 0x2462b08f668103 0x74404089e10fda)) (q (w 0x400289e713fa 0x313408e408180de 0x22c402f80f71aa2 0x18dc34383571102) (w 0x14cc0ab84ed0626 0x1bc00189eb1406 0x2804012409f93ea 0xb7404f89e1062e))) (q (q (w 0x1bc0e8808113ca 0x279c4fe83610eca 0x92040c001000a 0x1d9416d8317008e) (w 0x27d2012c71d06c2 0x11e00180011896 0xeec163826f071d 0x1c741b08a9f0646)) (q (w 0x47454a899c813f 0x2a6001800113ea 0x10fc0b7874d1b89 0xfcc26680a90352) (w 0xc4c05d89ed09ee 0x1e54168809f13aa 0x31ec3b283fb0652 0x944f08047070a)))) (q (q (w 0xd8403789eb03a2 0x20438e80030dd2 0x27f4000800513ce 0x2b4408182e6804b) (w 0xb740a6817d023e 0x1c7401289e50f42 0x1d9400186e90102 0x144f389fd06c2)) (w 0x12cf6f0002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1867902),(1,15301738541),(2,1040449),(3,139104395731046),(6,71282447684867989272504451210672439321),(7,314474553079800153035829116969),(8,1499176),(9,5704785945),(10,57728051781671),(11,84628017489329626034675720),(13,77380144848956863546777702),(16,71334150475618693183307820),(17,116561655931021),(18,125357815463981),(19,8892398118149216018528),(20,138550947848237),(21,32156827529118415566201917464532866969877464186905),(22,10478164998021380833297),(24,532505),(26,3925334070533581607396636953800405213100843025),(29,1531292598621872153),(30,9076766467046702309459),(31,132507057758304),(32,968391031161602144),(34,7748657933629921363729353422512132),(38,16845996158),(39,2854823457162870435656277834316665657589047392),(41,1878069769929400345),(42,562188344608102703808286380438631649263620),(43,16980599013),(44,562182197233031654535434139237974580592695),(45,68625756498151653152755202346346545207),(47,84628386437721898168295441),(50,79724056453164),(51,72846562344937562421338257),(53,112159649464365),(54,222654191878160),(58,12953190526),(60,633898146455067160037127495724),(61,102266796384383),(63,99135754527523827993550865),(65,93696104924645556719378473),(66,12396716473473078755361),(67,881516071278052979924819157065),(68,126940162754778232313184264),(69,1153027618821357612),(70,564561110403904761448157061200),(71,132507057823788),(72,125355601207341),(73,15237587135463301062747),(74,141300197212284),(75,9445872508951535878246),(76,5192915902912263716086844257976423),(77,9335160512713541959782),(79,42041703622903917811625043678198497325),(80,71947041447394982680282580274173550633),(81,41875306751841278784181130109502791750),(82,35666558697440187982749715),(86,100065961246871),(87,1572949),(88,72845197092186684354510944),(89,594282856272101880658188558438),(90,1058473466921992294),(91,309521886043794945132380782617),(94,9445858996502446194784),(97,11585127267881558843405),(99,1139539361537556520),(100,10330573028834574327833),(101,8080642288715654217830),(103,314470019238978642115173998633),(104,121509726716101),(105,623986464194054453598817280038),(106,2854835707660427207658228397992715461360689177),(107,42540367076656659825509152104693678176),(108,40047699459090163030734400402341281888),(109,76170222526802155291713596),(110,38388006981262589779468333),(111,77380144830940816575168608),(113,38388006967745190874685481),(114,38386604835028513841291289),(115,1139541563380900010),(117,8892362069009554022536),(118,9445872510598386122792),(119,115158596596597625226453037),(121,1196173),(124,23386836423344933210570344888180092230111654051885),(125,5132068673496698148992555393974369),(126,64987511342120867013116000),(127,12215132311),(128,589437688042072946522922381185440081698847),(130,584378731273421983326170759270),(131,777463220819769108463532482576),(132,15302336681),(139,1022576860013924933752968257558),(140,986391685037711405),(141,107598678072269438676475940),(144,309519165554800369056023257105),(145,871548477969045276132028710937),(149,124826276857168573766443049),(150,63477776523861256272513163484960849951),(151,4888645092304410363104644838506592),(152,131956697792617),(153,12913288357382577635351),(154,8191322759758202986592),(157,12953526312),(158,1466500),(159,17248952416),(160,4056942485205441052270080718987286),(161,7969961822626277384344),(164,770036487647284361666171871248),(167,2596462902913983667602405120532505),(168,6896306499370795436867316370128900),(170,38388006981253792612589593),(175,115457138711704186634231851),(176,871548476862218111511825686545),(177,14056981987452319866962),(178,7748657933629921552881087796363311),(179,1139536614571606060),(180,95668317397088),(181,77379222417164391754752096),(182,117657945448533),(184,77378373745326615426113632),(185,106113677795424),(188,12684976173),(189,96718788372538105363038253),(191,8707732500335140421676),(192,129358678485806842428817443),(194,32039854976019254292553746),(197,6003848280393949724850974777090071),(201,7748657933629921552881087796363295),(202,108203546837467420802080809),(203,72846562187290133308358758),(204,1139536611148349484),(205,8117540284311662231647),(207,73753035317168062841823365),(208,11074052140),(209,15369281580),(211,21194015235715449426498269019909793168663503110169),(214,108203546837467972772372515),(216,52662524135973334957112590227680011968406409101283213319994605593),(219,1099004216649752678),(220,2761029),(222,14020102025498220863580),(224,12544308441011691651157),(225,8892393603553935302752),(226,96218610196582),(227,309521885896220992542704246809),(228,100617059360870),(230,95668787273831),(231,100067236438119),(233,1080965074296741932),(234,9003096601389707141321),(235,8449626707035289428077),(237,633899053481513820926045339853),(239,14020102025498623442989),(240,596756015640326151694317305952),(241,107598678099292685909925924),(242,76170222679938287792914517),(243,4612194980717128228937),(247,77378373745326616365236268),(248,130301792723076),(249,732891635790277062173288349721),(251,34896808381026755170255143394740096635061905113104),(252,309515538592874097627690770457),(253,77379370009135229238321248),(254,109961364054101),(255,38388006895679902000275481),(256,2596462901099820152408618440065049),(265,9445872508951535886524),(266,9076770979995399643159),(267,38690238463185095051878468),(272,102816082649132),(273,129205167022124),(274,77380070989909778316116064),(275,1085473625350078508),(277,139104395730988),(279,126035128867282862048190524),(280,9445872510598387294253),(281,14093889002893308993643),(282,14093889002892771680311),(283,2576175538829722858174211936452656),(285,11585127268431583174698),(286,7221280614359363798183568682098724),(290,111225898279995991528939561),(292,52174673550995853648214473627633287202),(293,8818268830894268399712),(295,6936768498718703976492),(296,8707709976289287110700),(297,77379923325862104066211936),(298,7221379687042859708176036301971492),(299,8707709972990349377580),(300,8707709976288884260908),(302,1010273924732663193989337022554),(303,945881095413808771765740347423),(304,2576175539736011322434325649211400),(305,1153060608667328699),(307,1062977070777835666),(308,1711436585461620781),(310,8892384597999451160672),(312,16980090924),(313,1736896),(314,9003074083387744747622),(323,8782540876508406156545663531425796),(328,316950433269051354385566023706),(329,7464553203440997115907107099312169),(331,4722929482856751865916),(332,12886147157),(333,911162558709718157058575245329),(334,33852284353152725176008720),(335,12987084341975846617113),(336,41543263518319662985966077983897665632),(337,106115154026557),(338,106114751782956),(339,125907034923177),(343,106114751733804),(344,871548477895258297637496496160),(345,18777536190788711387958046561315094553),(347,77380144848955214816215136),(348,77379443782593027605774432),(349,70125113998062017867710609),(353,1085493418036633764),(354,52177959353349962572087585893515468804),(358,15237587135463569498199),(359,124825649627337668243677225),(362,7969961829224621981798),(363,869288197913411628),(369,12953043002),(371,8744815140217403359386),(374,1153060608197271596),(377,633900867054719691905198702695),(378,1396146674501730326),(382,107599010140682712871411717),(384,1062975419630534700),(386,37783433323422543665012761),(388,72844274606351017906864224),(389,6288279869071146444598943278243865),(391,96716463916146133651759136),(396,1085473625619234912),(397,114852675792886373921808429),(398,5679292583396372769274654231887897),(399,114852565098911132782698573),(402,72845197092189985708163168),(403,69288605738235661944777556203947073577),(405,1414163272302936090),(408,125357748199465),(409,8560320698775278100644),(410,4612235516961393967129),(416,604186074354943536047022768328),(421,106390195055573522660851737),(426,38388006895679899986894873),(428,18777313062001057206856291759597944864),(430,9445872510601205915692),(431,12953559084),(433,1032479775422526787216770146329),(434,15385147560759407583300),(435,8892235959972576501900),(438,1139536614974324780),(439,12953542782),(442,12953510014),(444,12953313406),(445,84),(447,12550856830),(449,14094316844858378993761),(452,89464311009554755215458329),(453,139104396026049),(454,11585127268431583092771),(457,1531292598890332245),(458,314474553190503135473471692841),(459,77380144848955215286116521),(460,38388006967745192754061337),(461,9445818462457472614502),(463,1153060609606910145),(464,37782916774056632907169843),(476,1030000267533317364722014912537),(480,1080992017096704103),(484,132506789388390),(487,442408),(490,13423403111),(491,139104127639596),(495,869287647956238380),(496,1044941227764547628),(497,83569393999945),(498,1085473625686335584),(505,118210990497894),(507,1076488965479981159),(508,14362927207),(510,15369789542),(513,7969822190145161461892),(514,77379333097628834548940896),(520,1153060608600219836),(521,132507191197798),(522,9076870068534930620518),(530,9445872510600199241772),(531,222658218901580),(539,20937876472523666272624326518625460249),(540,106114751643692),(542,16845856894),(544,1080995317913337959),(545,126941195970631135958433804),(547,9445732883617581105248),(555,100067035111527),(561,1031430429889413164),(568,5192841618348624176098336503431264),(569,114912724066400),(571,132505178579040),(572,114912723607648),(574,132505178546272),(575,114912455172192),(577,132505178087520),(578,348489191548201957477573004847304990842977),(584,8560320682280992833580),(585,1085495068914647084),(587,72846193315463453087678560),(588,1098981125765013548),(592,132506789159014),(594,128108474212454),(595,114852675792889672121458773),(596,1531274456747122756),(598,70126147164364328548991108),(601,1044961022195704019),(603,1049464070926041191),(604,125907034923161),(609,132507057627180),(611,128106594902118),(613,130307497607212),(614,16577650790),(615,16576921702),(617,999917878962077846),(618,1098984424232747052),(620,139101174472748),(626,122609975935072),(635,119311441666144),(640,119310501748832),(644,977397680794959969),(646,72845197051657039306326174),(648,124826092304153396034289690),(653,9076897086833958805682),(654,309521886228293917664743145497),(655,131407277514854),(659,106390195064580722116984864),(660,131407411134566),(663,12544240887017079742541),(666,125906632245292),(667,106390195001530327132381216),(669,12581102844469347541017),(674,139103053766752),(675,314474553079777610845416513577),(677,609136625364841449492237844582),(679,131403384602726),(680,995415378645057633),(681,11074158636),(683,9445732885816805687392),(696,122610245099616),(697,122610244370528),(698,1139536613295833132),(699,141303418437728),(700,348489191183069069428713506585020611100768),(702,122610245099646),(703,128106460668006),(705,1004422574275289185),(707,250077792095372049689239240720),(708,1157563658806485089),(709,132506519912492),(718,141302211256416),(720,140754468872236),(722,10478187529764151173132),(725,2596462902913799249707311642837033),(726,9445732885817342558304),(728,9445732883617782431840),(729,9445723876418527690848),(733,139102919336032),(734,2596428233036137965565257286156313),(736,881516070503235678486193799173),(739,314470925859569901885890863145),(741,37782510923167361879318553),(743,12544200348022356516869),(744,56494482003045594499138172182635757572),(750,633896633858761954218374103084),(751,8449577170191993077862),(753,9003074083389892231270),(754,15237474508084322050083),(757,1062977070777794724),(762,9003096604688644874404),(764,9003074083390160969830),(765,7969961824275611672678),(767,9003096604688443056292),(768,16577650814),(770,71333560175304735185993772),(772,12544308438262912581717),(775,8191322758109136601190),(776,9335151505513146409062),(777,881516070503235680685217095685),(778,8191327264457543041126),(779,140754468700347),(780,973114566983012863045659729924),(781,316951037621258178709734891545),(782,14362271847),(785,108202919607636519910039593),(786,71939646556238516089069670),(791,106115557187628),(798,37783433354947741056729113),(800,15385147566806721536045),(801,111225787599524400567001129),(802,8560320698774942449828),(803,14094316844858177667182),(810,881516070835290589759143583821),(811,16846250110),(813,132504104607788),(814,16846119038),(815,141304224292990),(817,74357498213481072429416550),(818,141304224686206),(824,141303418986622),(831,132507191599230),(836,141300197212256),(838,9445859000902036996222),(845,9445818464106740031689),(847,1004398384079945824),(848,4605485021017749208185569844277485243071725593),(853,84627943648310134728548377),(854,84628017435286430506229768),(872,4605438757239141006398939833099897351342276646),(874,38690238463185094984769561),(876,93696436957031684169343001),(879,1085495068914892844),(888,64986884076261718052986983),(908,1139536613565079654),(910,141304224292960),(914,141303418986592),(921,77380587633871627314896992),(928,124826313813681274626498587),(940,1022577162761933707470403133481),(986,14020102025498287898684),(990,77380144857966260683677792),(991,973128469445687188618243383332),(1002,11437553315291949621270),(1014,139101174423716),(1015,1572991),(1023,1030000267533317363072747470873),(1029,106114550341728),(1037,77378632022263845526831241),(1038,8154447287659701805158),(1045,3911052049635980042244),(1046,139103926198368),(1049,218255339962372),(1050,47189460020233071477350152784534700036),(1051,220459195646028),(1057,38689205319404632676950041),(1062,3547417),(1067,9224480056518695903379),(1069,16624242828372074685399044),(1070,3350797),(1072,215507366297616),(1073,1153060609606779073),(1077,15237393441090730926099),(1078,126034132481866612198375459),(1082,519972726879294642015416156919734819078160),(1084,5192893612737263701714228334493792),(1094,15385161086951452483644),(1098,141300197097568),(1100,3547421),(1101,128452353245149422426816524),(1105,1613970),(1116,3547433),(1120,3350827),(1125,3547437),(1128,3481929),(1133,3449143),(1136,3547447),(1137,3383611),(1138,3416379),(1151,2761031),(1152,11990951153697100054558),(1157,38689795646745686332481561),(1167,33854018603831622046941230),(1168,217710416576588),(1169,115457138711701987275530287),(1170,3481969),(1171,224307486343244),(1177,3318097),(1182,3449173),(1184,38690238400123704951062588),(1186,3383639),(1188,84628054252212832490905608),(1189,3800421132487614603289),(1190,12617996332616766644249),(1203,3514721),(1207,3416421),(1208,3449189),(1214,3449191),(1215,8191327264458147430550),(1230,11437553315291949621286),(1235,544757697216916351233681227817),(1236,2596462902913799015493739787706409),(1238,12544308438262711230483),(1243,37783101313559911037632537),(1244,14093889002891697938487),(1257,90673421238057828771725329),(1265,3763523139640452431888),(1280,153),(1281,24),(1289,3911115109376611991556),(1290,105565600006289),(1292,3416405),(1295,3481957),(1301,3383607),(1304,3383655),(1307,3416445),(1312,3514709),(1315,106390195055573523063570457),(1317,767558490878613613991604568089),(1320,124826092412252981700476978),(1328,108203177889075699699343401),(1340,3383679),(1344,7951650389511781086872685796245520),(1345,3121521),(1347,21270183535851542438757256940415844384),(1352,3911115109377417396240),(1356,2596462902913983667603504901062688),(1359,106113677860960),(1368,11342749740),(1384,12953542800),(1405,2576175539736601708335370949058615),(1408,2007164),(1416,3121493),(1425,25993897523213369436422148),(1426,92366024007753),(1428,132504104607902),(1449,11437445227251558137897),(1451,14093889002893577429095),(1460,93696104717478324525719593),(1466,84627943648310134728556569),(1467,1531332181376041045),(1468,84628386424220446141784089),(1480,968375087236694163),(1484,1031430430157848745),(1489,114852675792889672457035836),(1496,11437373169657520209945),(1498,21270183535851543029098096696446263337),(1499,4722929481207283073083),(1500,309521886043754414385807376444),(1504,16624427273292065200537604),(1505,1531291499445813333),(1510,309517654655852345188011106340),(1512,15237582615369187237914),(1513,74357129229057803381031049),(1514,316946805790512660052273602585),(1516,14020097521899197440060),(1523,108203546837467422882455593),(1534,12953510032),(1543,14093889002893778796638),(1545,114852675801898521180471356),(1554,316950433490340241070950596668),(1558,46525028593736398275396635206265077785),(1560,812119194395164532798566768648),(1563,1112518865702125732),(1564,7674638256168252801157),(1568,13208364209366676987945),(1574,16624242828369326241873924),(1575,38387305919409498815537198),(1579,767561209928672056132652630020),(1583,15237474506435725770793),(1587,972895723387936791),(1595,1139539913710731452),(1596,14093889002892973367355),(1598,12544308441011288948761),(1607,30528955996465790573682713),(1611,33853834064321745101848592),(1616,141304223744096),(1617,1531272257522507853),(1622,106390195001530327400906769),(1624,1098984424568447140),(1625,107598678076773038303813667),(1629,10330573028833634754577),(1633,945860546884928576610464948307),(1635,732891939054749633958316810245),(1637,767558489697981452629196275716),(1638,732891937394538163725098360867),(1644,1396170314068975654),(1646,114852675792889672456904781),(1650,126034354072504369630486533),(1654,3726688208735562776580),(1659,1711438235534270523),(1671,38690312124033660141101094),(1672,9224480056518695936147),(1673,316951037621258178709802115113),(1675,127243427479589534390984772),(1677,37783101264013718066782233),(1678,10478164998022051913753),(1682,316950433490412303612790734873),(1692,4722929481207282958395),(1693,316950433490380778415399182396),(1697,2892057),(1698,21270183535851543029125133690326188080),(1699,2576175539736601717350269737992240),(1700,216057726263300),(1704,84628054252205136379322373),(1711,12544308442111605907481),(1721,14093889002893308862555),(1725,139104127590618),(1730,1139536612759584937),(1739,292188911588520834529724375110),(1740,2393542227604802178607948161531912),(1748,106692426519498124581150807),(1758,4686035998007800537148),(1761,100066162573463),(1762,74356907868128918665347224),(1767,111225861386506744732852297),(1771,38387564236874176417480720),(1772,114852638899398226503106620),(1789,10330901809199625478152),(1797,8892375584755768672420),(1808,126035239624317294332280917),(1819,16577388646),(1822,100067035119783),(1824,11437553315291882373142),(1839,38690238463174099734249532),(1842,111528129788949442427977820),(1846,8449545644995675234437),(1847,309517654213071936777011822651),(1855,116561924391109),(1860,999917328065290387),(1861,4523294292652275871687161158500384),(1866,4685981958111478079561),(1889,132507057823962),(1890,14056995514746158325863),(1895,12544348973408136634436),(1897,132507057733676),(1902,138554573095021),(1906,1085493417231065254),(1921,4259616578595242576904137140858246771178192912),(1922,4990022472863264961743147561582738),(1925,1139536612759625897),(1932,881448370989410184924271812644),(1945,446467747433240150984278497232619707695112),(1956,1022577162761933733861903810598),(1971,1351826),(1975,213),(1980,14647169680630219948036),(1987,9335097462319832662180),(1991,3137877),(2003,105565331456057),(2011,63473233261631437804505800170933567504),(2017,2576106208746360424797226668498987),(2022,132506788896870),(2023,128108473950310),(2026,84931540328937024473808938)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2459797 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bc263802b1405 0x24f44e0884d0d0e 0x2e8c4df89671376 0xc4fa834f0ff6) (w 0x27ac01280010f12 0x2e8a015c3cf13ae 0xc4fa87fb1d8a 0x100a023c0010f12)) (q (w 0x2a7c280804b0172 0x156435f86248097 0x13dc3c48c0f0fbe 0x12c4ea830513da) (w 0x4240158047098e 0x279c4eb83cf0ee6 0x2e8c4da8a79000a 0xc4fa834f0ff6))) (q (q (w 0x944f580010f12 0x44c5e8846c8057 0x20cc499806d084e 0x1b2410f88bd117e) (w 0x914121823d0236 0x2ed44e982fd1966 0x634147863701c6 0xfec34389eb0056)) (q (w 0x270446589b50eb6 0x26f449289bb12e2 0x27d41a787fb1746 0x9400087890006) (w 0x242c50140259ede 0x400189f51002 0xae4f5802513d2 0x11e29e845d0885)))) (q (q (q (w 0xa5401b84690111 0x83c023810702a6 0xb441a180c3065a 0x345c4f288e70f2a) (w 0x280c0b884ef15a2 0xac38e832106c2 0x279c34389d7079e 0x1ba40988001000a)) (q (w 0x27a44f583c50006 0xae4fe89f5004a 0xde38e8231013d 0xbc401b82b313a9) (w 0x144f386870dd2 0x42e3818d03a2 0xa3c4fa802513d2 0x24465840378006))) (q (q (w 0x2c041b0803713c2 0x279c4fe802b03a2 0xae4f58001000a 0x1ba409881c71405) (w 0x27ac01580010f12 0x27d4001802513d2 0x3b1425340039ede 0x43fe87890d06)) (q (w 0xf5c07d402593ea 0x31c215842d0f3a 0x144f384d91602 0xae00089fd0006) (w 0xb5c12884c300d1 0xf8415d84570086 0xd7c55883211c16 0xc15789e90ca2))))) (q (q (q (q (w 0x44000800513ce 0x1cfc6e2403793f2 0xc840a182ef0e72 0xf54284835f1562) (w 0x279c001803707f6 0x7fc4f68011000a 0x28044ea802b079e 0x2f4a01bc00113d6)) (q (w 0x25fa023c50d028a 0x29c02385091d16 0x640ab80bf093a 0xc8470583e1038a) (w 0xdc2668fcd1562 0xc3fe878913f2 0x1dcc298800513ce 0xf3c0ff89ed09da))) (q (q (w 0x27ac50089d50056 0x3fc66140378002 0xd7c19083bb0a3a 0x13344da83f314f2) (w 0x942c484a713d2 0xdc374868303ce 0x444ea81ff13da 0x28044fa89eb079e)) (q (w 0xac3fe87890f5a 0x144f38003055e 0x3a22012c9d70002 0x54c01640378706) (w 0x284a016cd1d053a 0x1772023c0010466 0x2ac4157832106be 0x1d640648a908097)))) (q (q (q (w 0xed44d3406d9976 0x3104250406f86d2 0x11f438987170d7e 0x230410d832a8103) (w 0x8cc7db8927021a 0x4491800300ee 0xd1c2a0852d0113 0xb642c38bcc8123)) (q (w 0x27d404482490ace 0x1dc49183470f12 0x40018233181e 0x1c7407640898122) (w 0x279c0018b0113fa 0x12a048c001000a 0x27d433a8683112a 0x400289e70006))) (q (q (w 0x10c02481f08097 0x81c1ef82d704a2 0x238c4ce823b0352 0x2dc4da89e91456) (w 0xf3c157804b0f6e 0x280c4eb8ab106be 0x1d7c00289e70006 0x14fc000879513ea)) (q (w 0x1092021c091068e 0x27f438e835d105a 0xc024cb0106be 0x246000800513ce) (w 0x2da44ce81ab0491 0x1e540018a2b11c6 0x27e16880010ee6 0x15ac24b86bf019d)))))) (q (q (q (q (q (w 0x11dc4ac82550e26 0x94401088370306 0x8ec19782070222 0xb4432d88950f2a) (w 0x14fc4488d1d12da 0x27c49c803b13da 0x279c1af83e513c2 0x280c1a38001000a)) (q (w 0x32ec5e040218006 0x540d581fd198e 0x1f544ce8081005a 0x239c46d897d16d2) (w 0x21fc44888af0042 0x1ec4f08773013e 0x3b7444a865b07ca 0x19d4341867d0d1e))) (q (q (w 0x14fc3d6804313ea 0xd7c4f28091068e 0x280c000800513ce 0x1fec02c40158006) (w 0x1b640f083f313f2 0x3dbc00289e70ee6 0x865158a030002 0x11fc05f80191871)) (q (w 0x17ec1da83b317fa 0xc5c4fc81ef001e 0x13dc01089e1044e 0x2dc4f689b513d2) (w 0xd7c00a863d0f6e 0x144f380031406 0x1e544fa875f1ede 0xd1c29f80430002)))) (q (q (q (w 0x27a2007c9e50122 0x25c45ab808701fa 0x26d44dd8a79127a 0x27e436a87af13da) (w 0xc6402581d30e7e 0x275c4ea83210932 0x279c00189f50ebe 0x14fc0008789000a)) (q (w 0x244007801585e2 0x21447f83f08043 0x2dd43568c31096e 0x116444089150e2e) (w 0x13bc01c81f906c6 0x1a3c33a81d107f6 0x196c4fa8683112a 0x279c00187ad1dba))) (q (q (w 0x16c2016c001000a 0x27b427b83af0c8e 0x1afc50c89c90076 0x204389897b12fa) (w 0xc6401689e908fa 0x1a0c76e88950cb6 0x279c00189f50cea 0x14fc3c487ad000a)) (q (w 0x202a016c0010ee6 0x400289e706d6 0x16cc23f8ad08087 0x1564607408589ee) (w 0x21440e8555088e 0x21c4f484f70086 0x29e449e897117ce 0x27b44da89bb1462))))) (q (q (q (q (w 0x27e43fd83990f5e 0x144f389f50ebe 0x14fc3c487ad1ede 0x336204fc0010ee6) (w 0x287c4f185d5035e 0x24fc65d80c90d5a 0x12a446c8881096e 0xffc1e283630e2e)) (q (w 0xcc44f480a308b2 0x27d43af808d03fa 0x744048853f0f5a 0xc32d89d50042) (w 0x2a6000800513ce 0x944110822307ed 0x25bc2db85d70306 0x1c5c4bd86270942))) (q (q (w 0x2a423e80810e26 0x27d43af809f0cb6 0x144f380030c5e 0x844ea802d0002) (w 0x66a040c00f0122 0x27e5688c0f08fe 0x11c2ac84890a21 0x2b4435861505aa)) (q (w 0x29e43b982f10216 0x27d40008a3117ce 0xecc24e817e808f 0xfcc04f859d09a2) (w 0x10c26689e909ee 0x24f44b88be7010e 0x26d44dd8a3114f2 0x225436a87af13da)))) (q (q (q (w 0x27d43af80810ff2 0x1e2400289e70006 0xb400087730a7e 0x3c048802113aa) (w 0x1144405809e8087 0x11c17386b706d6 0x21c65989e909ee 0x24f44b886130caa)) (q (w 0x27b44da89bb14f2 0x1fec31b83990f5e 0x18bc4fa875f13f2 0x1eb400289e70006) (w 0x43b9853f0f12 0x37ea023c2dd13aa 0xffc1b184711102 0xcc44f480a308b2))) (q (q (w 0x1eb44fa808d03fa 0x279c39281d10a7e 0xfc0008f6f000a 0x275401680471da6) (w 0xc00780910042 0x51c2ab40818086 0x21344a680f70ab2 0x33449c8943128a)) (q (w 0x7ec0b689ed0076 0xfc769808108fa 0xb402180470e4a 0x400289e70006) (w 0x27540108091001e 0x141b489e68043 0x3c4f0802d8002 0x2eda007ca010042))))))) (q (q (q (q (q (q (w 0x22441a872701e2 0x32cc32a8bfd00ee 0x226449e89710c26 0x26ec1a388e314f2) (w 0x1ebc4f289b51382 0x3b7431b853f005a 0x278411381d313f2 0x144f380030626)) (q (w 0x3c18689f50ebe 0x1e243d68a0113aa 0x1ec034400f8002 0xb5c1288455003e) (w 0x26d4471823b040e 0x14fc4f283470f6e 0xd7c0258ab1002a 0xf3c4eb8011055e))) (q (q (w 0x279c0018789001e 0x27d43af8001000a 0x279c00180491402 0x3dbc4f58001000a) (w 0x562518025001f 0x27d434783cb1a49 0x3c00087fd0f12 0x216c5e082f48043)) (q (w 0x1d6417e829b1966 0x1eb44fc8edd0c6e 0x26f449289711456 0x1d7c4dd893d135a) (w 0x14c43fe810113ea 0x26fc4b380150626 0x28044ea84ed0002 0x9600789c1136a)))) (q (q (q (w 0x12a439a83d11995 0x21345158c2500be 0xc4c3b989bb127a 0x27044da84ed002a) (w 0x27d43af87fd0f66 0x3c29880010f12 0x3b7401284a6805b 0x43fe87890f5a)) (q (w 0x3de44984025801e 0x314626846f03da 0x3dc6a8829f03ee 0x22c44b18cbb0192) (w 0x1400188d91102 0x840ab84ed0ffa 0xc4c64780010ee6 0x10e4fa8015001e))) (q (q (w 0x6ac436815f0439 0x174c39a8a131182 0x7040de825d19da 0xd9419389ad18fa) (w 0x10c50c8a3719ca 0x1e244fa875f0006 0x13b400a85310ffa 0x43b98021001e)) (q (w 0x6f464b829e8087 0x28dc4b38cbb0382 0x271c4e6884d1432 0x43fe875f139e) (w 0x323c01084ed0a62 0x11e4fa8015001e 0xfcc0d3867d0361 0x1e243af86270c5a))))) (q (q (q (q (w 0x13b429880010ffa 0x3c647802102ae 0x10a024c9f5002a 0x11c024802d068e) (w 0x323c4f480250dd2 0x27b400a89e10626 0x27d43af81570402 0x3c00087fd0a62)) (q (w 0x1f7a012ca0113aa 0x271c0968cad1bae 0xc9c393848d12c6 0x27e476e86370a3a) (w 0x13b400a87890f5a 0x1ff429889f50042 0x28044ea800f0002 0x961518024802b))) (q (q (w 0x24d442e83d100c5 0x1694254807d08de 0x258c44c893d053e 0x1ecc44689c11376) (w 0x5437480251a76 0xc4ea84ed0042 0x1ff43c489f50ebe 0x280400785310002)) (q (w 0x343a00aca010532 0x218442d87bf0aba 0x25b401a89ad0b82 0x1d7c457893912c2) (w 0xb444d489f50c6e 0x13b43ca814f0626 0x860008773001e 0x1fe440085a113f1)))) (q (q (q (w 0x7040498938804b 0x27d43af800f0002 0x8740068180805b 0x23bc45f89a906a2) (w 0x20dc21387350356 0x14bc255815119da 0x140018613135a 0x14cc27680150002)) (q (w 0x1d7c0f18313001e 0x2a0201ac9f50c6e 0x250c3ac884d00be 0x43df80351272) (w 0x18dc189800f09da 0x30401e404393ea 0x259c07b84ab0b26 0x25dc4ba884d1482))) (q (q (w 0x2134036403d89da 0x3c6449c89430d0a 0x13b4000872b1786 0x78c189800f0a66) (w 0x11e4fa86370ebe 0x11c0218f8f0069 0x13341f9803c806b 0x44b68a3117ce)) (q (w 0xc4c4fa875f001e 0x8647ea831c807b 0x1cd436188bd1352 0x5442e88ced1066) (w 0x44d6852f0956 0x14cc276875f0006 0x63c189800f02ae 0x1a82021c9f5030e)))))) (q (q (q (q (q (w 0xc4c49c8943109a 0x11c5e18042808f 0x13b40168035030e 0x323c4f4803d0ee6) (w 0x1d7c10089ed0626 0x14cc0ab800113ea 0x128c00a802b1406 0x30b4010402d801e)) (q (w 0x26a41f9805910fe 0xb43ca82d11a26 0x1d7c10089ed09da 0x43b981570a66) (w 0x27841898c8f13d2 0x3c25180150056 0x27e2010ca0313ea 0xc010802d8456))) (q (q (w 0x27f4000800513ce 0x1bc2124021802a 0xdcc30785830a26 0x29c5c88279039a) (w 0x1fb418b85530156 0x74448589e91602 0x544fe84d90056 0xc251800513ce)) (q (w 0x1d7c10089ed01d2 0x55c299800113ea 0xb40108a03001e 0x400289e70006) (w 0x27f4012801513fa 0x3c00a80010006 0x101a000cf6f13d6 0x172400040038066)))) (q (q (q (w 0x3e34589b6800b 0x5632e8d110011 0x15434a83c31135 0x83c087891f189e) (w 0x5944dc8d730c86 0x30c11d832f046a 0x26f44718a79124a 0x1dcc3fe8789136a)) (q (w 0x14e44f282d10052 0x9632780008043 0x2015c7610001 0x674000402d8ed2) (w 0xd635180008067 0x201ec0790001 0x23c00040438c9a 0x12e36f80008093))) (q (q (w 0x202ac5c30001 0x17bc00040598bd6 0x18e2f4800080bf 0x2037c5e70001) (w 0x1a9400040798d5e 0x1600283d280f7 0x2040c3dd0001 0x69400040878c96)) (q (w 0x2362f680008113 0x2047c69d0001 0x30dc00040919732 0x27e6bd80008127) (w 0x2051c1d50001 0x361400040a798ee 0x2ae24880008153 0x2056c4930001))))) (q (q (q (q (w 0x39b400040b7833e 0x2ee77280008173 0x2063cf870001 0x17d400040cf8c8a) (w 0x3a6133800081c7 0x2076c3410001 0x3c2c00040ef8d36 0x3ae075800081f7)) (q (w 0x207ec5f90001 0xf2400040ff9d86 0x40e2ef80008203 0x2083c4a50001) (w 0x178c00041098b16 0x4361fe80008217 0x2087c2750001 0x1c6400041119f9e))) (q (q (w 0x45610980008227 0x208dc4b30001 0xe6c000411d8602 0x4a61318000823f) (w 0x2098c38b0001 0x15c000413783b6 0x4e6208800080af 0x204dc09b0001)) (q (w 0x118c0004143836e 0x52e0b38000828f 0x20a6c1d70001 0xadc000414f8a6a) (w 0x54e265800082a3 0x20acc2ed0001 0x68c000415b8332 0x59e2ba800082bf)))) (q (q (q (w 0x20b7c2930001 0xccc000417186da 0x37e06f800082eb 0x20bbc6110001) (w 0x17fc000417d854e 0x6061cb800082ff 0x2073c0e70001 0x12e400040d981b2)) (q (w 0x6261618000830f 0x207cc0f90001 0x25c000418d895a 0x4345c886628003) (w 0x10c4fc40979c6e 0x63e32f81588087 0x2d2000c6650001 0x10ba0c8c253020e))) (q (q (w 0x15c3e980a700f2 0x4340478104814f 0x434083854a811f 0x95c1528228820b) (w 0x17c216802304b2 0x2ca0cccf6f021a 0x43a059c10d020e 0x22087c02d0066)) (q (w 0x2a405bc2df016e 0xac088819b8642 0x34622580d0833b 0x104c0cb82c100e9) (w 0xb405b8090832f 0x3440a540918642 0x2de086817102ce 0x34633281150001)))))))) (q (q (q (q (q (q (q (w 0x3b3a05bc271016d 0x1edc27689bb127a 0xef43c7834713aa 0x2344f28a010cea) (w 0xb40be8033021e 0x1d74298810d0222 0x4567b789eb13fa 0x52e08480b30239)) (q (w 0x52c0b3cbd513d1 0xc4c0ff89f913da 0x3dbc4f58a030212 0x40c4f6414b8ffa) (w 0x27847b789eb03fe 0x1a2c73241719406 0xc4c5bc419f8c86 0x27a4010818713aa))) (q (q (w 0x304c4e0884d02e2 0x27843fe814b069e 0x27ac4fe875d0a62 0x8608a89d71ede) (w 0x50c08e801502a5 0x59c267802d021a 0x42418989f9100e 0x3dbc4f589e11406)) (q (w 0x58c0ef401593ae 0x40c4f6848b09be 0x14c40cb89f9100e 0x8400a8f6f13d6) (w 0x3fa084c9fd022a 0x134076868d0afa 0x19c420a813707ea 0x3dbc08684130202)))) (q (q (q (w 0x1e3c171414b899e 0x52c4fc8807033e 0x8400a810913d2 0x14c408a89d7005a) (w 0x3dbc4f589fd0eba 0x567b789eb015e 0x40c4f6855f1085 0x27e44008f6f13d6)) (q (w 0x278450089d5000e 0x59c3f78015033a 0x6744ea89d70626 0x1c4fc88011402) (w 0x27847b789eb0fde 0x6741394021802a 0x1bda084c0151ede 0x119431d82871346))) (q (q (w 0x1afc005814313d2 0x13b4688868d0012 0x275433a809f0a26 0x27e4147839f10c6) (w 0x1c0c7865f1402 0xac7b789eb021a 0x1542003c4cf00ae 0x137c5bb41158a2a)) (q (w 0x4147b389ed018e 0x23d450c80a71a22 0x3444fc880d02f6 0x27ac2998057021a) (w 0x2dc4f3828b1f4e 0x4244f089d7000e 0x4f404d8115020e 0x84267802b0286))))) (q (q (q (q (w 0x26e7b780150226 0x5401582e90215 0x20c0b740a78136 0x1a3440687790d7e) (w 0x41428d89f913da 0x29c04f80350f8e 0x23cc47c8a2b124a 0x26c1ad89e5061e)) (q (w 0xac0868143027a 0x5747d384cf00ae 0x2dc4f3828b0692 0x278401089d7000e) (w 0x27e201ac109002a 0x27a400084eb06b2 0x5741a4828b006a 0x1c4f38fa7016e))) (q (q (w 0x84299810913ae 0x3dbc4f589e1002a 0x104c2bb80d68003 0x132003c4cf021a) (w 0x4342098577026e 0x1c5a003c0070e76 0x1c9423e865b0092 0xe1e38002802b)) (q (w 0x284c16981ab05ed 0x3bc08f826c8043 0x4042bb800708fa 0x7407540078826) (w 0x3dbc05882bd031a 0xcc0868111011a 0xaec03a401d805a 0x1a24190808b01f2)))) (q (q (q (w 0xcc046844d000e 0x43c0168111021a 0xac03c8732806b 0x151404f407980ae) (w 0x39a041c1290c2e 0x26e29480b51c7a 0x15cc2d6824b0d19 0x328426780570a8a)) (q (w 0x6442bf809a814f 0x315a047cca1011e 0x1fe277800300fe 0x2c078805b0319) (w 0xb1469c812713da 0x1fec1de87730c7a 0x4190801d13f2 0x238c06189c11132))) (q (q (w 0x43c33a87b7136a 0x14fc1a3875d0f12 0xd7c7b789eb13fa 0x434019808d0122) (w 0x5f44f28111005a 0x2e50189e10fde 0x46406d867501d1 0x27e40258103069e)) (q (w 0x27f47b789eb021a 0x41c3f7800b06a6 0x19d4345811c803b 0x1fec08189ed0daa) (w 0x3dbc4f5801d00b7 0x2c4ea89fd0f12 0x33c08c8f66803b 0x3dbc08681010096)))))) (q (q (q (q (q (w 0x271c119806c811b 0x38844da83bf1102 0x1d743b987af042e 0x13bc29f83130f12) (w 0x39fc0a6406d8ff6 0x27a404689f900da 0x434214850b003a 0x27f44f08f6f13d6)) (q (w 0xd4c4ea800b13ae 0x47c217401d8fde 0x27e444a847d0146 0x27ac02d8001021a) (w 0x27f43c487ef1ede 0x744ea800b005a 0x112c405857880b7 0x1bc00d847701be))) (q (q (w 0x225408080ff01da 0x47b7810d13f2 0x5c65d8f328037 0x1d6442688d10d56) (w 0x12a449c8943127e 0x18ec27780390626 0x1ebc588860880df 0x1bc1de814d00da)) (q (w 0x13bc29f801b0ff6 0x43400e805b13d2 0x27ac3ae87ef13c2 0xb44fe87891ede) (w 0x764ea800b13ae 0x27b45d8805311b1 0x27f47b789eb0206 0x2c4eb89d50626)))) (q (q (q (w 0x278400e89e505a2 0x2841f4807e80a7 0x3044e084db16ea 0x126c46c8881122a) (w 0x5043db84cd0ae2 0x14fc0f280e50c82 0x12c07680290cea 0x408689f90202)) (q (w 0xb44fe87890eba 0x2c4eb89e10626 0x27a4277801d13ca 0x3dbc4f589d500a6) (w 0x57c0cc404b8852 0x29e443a405b805a 0x117423487410d86 0x2ed41488d47136a))) (q (q (w 0xa4345828f0636 0x1fec4f282d10f12 0x33a03fc63b13fa 0x1b2046cf6f021a) (w 0x1fc1af805b0cea 0x1d743f7850b0096 0xc4c7b789eb13fa 0x2c4eb89e113aa)) (q (w 0x12e02989e9003a 0x1fc57d850f0521 0x279416880290d16 0x1ba014c9fd0ff6) (w 0x54c02f853f077a 0x6c3fd802902be 0x7402989e90096 0x278408689d50626))))) (q (q (q (q (w 0x27ac4fe875d0fde 0x2c4eb802d1ede 0x27c1cf400b9402 0x1c7400dc0570b76) (w 0x43f7800b003b 0x1d423c842e8017 0x133c34685570a52 0xa600580010d12)) (q (w 0x1941af8439049d 0x147c114800901f2 0x27b424d80cb09b6 0x27940708347086e) (w 0x153c1b7837900ea 0x15cc688868d1ece 0x434214842d0cba 0x1c2678f6f13d6))) (q (q (w 0xc4c016868913fa 0xd44eb89e113aa 0x132025c0010016 0x1a24014855708e6) (w 0x1d2029c00b0002 0x4029805b82e6 0x14ec01d40538016 0x1962ac84e513da)) (q (w 0x14c2aa845101f9 0x2754032804b005a 0x27ac4f0800b13fa 0x57a029c0011ede) (w 0xd1c11781830ffe 0x11144f2814d00be 0x155c026843d0892 0x1c4fc810d0052)))) (q (q (q (w 0x14fc189802d0d12 0x44f0800b00ca 0xa67b789eb09de 0x57c14786410771) (w 0x112c0a6805f0306 0x16c014855508a2 0x12c02989e909de 0x27ac08689d50626)) (q (w 0x1c4fc89e11ede 0xd44eb802d13fa 0x2bc50080010016 0x56a014cf6f13d6) (w 0x14a404d80e702f2 0x29c04f842f0f9a 0x15c01581070a02 0xa40058ca100f2))) (q (q (w 0x5a42ab40358002 0x1a3450a854f090e 0x1c26785450ae6 0x1e650807900ae) (w 0x27c217810f011d 0x4c4ea8035000e 0x1e400e808313ce 0x27ac00580291942)) (q (w 0x162000cf6f0002 0x12003c0810342 0xda005c46f0372 0x27540048c7d0e4e) (w 0x29e449e8a0107e6 0x36f44da89bb13da 0x3dbc4f5875d17b2 0x51c1a7802d0286))))))) (q (q (q (q (q (q (w 0xdd400082db062e 0x3dbc4f580af0002 0x2c8c07a401393fa 0x13ac0ab80390b9e) (w 0x279412f838d1406 0x213449e89ad06d2 0x27044dd88e314f2 0x1ff45ec8dbd136a)) (q (w 0x14c43ae801105e2 0xd3c7b789eb09d6 0x416d8317028e 0x9a454186428053) (w 0x51c014814b13f2 0xb6c0168011062e 0x4c05789e90002 0x4e7b789eb13fa))) (q (q (w 0x4ba014c3690001 0x2468885170cea 0x47c06c842f03ca 0x27e444a847d0146) (w 0x3dbc4f58e37021a 0x41c009801103a2 0xb40a180290002 0x2cc2fd80e88013)) (q (w 0x1a2c31e89ed09ee 0x27ac4ea80090dd2 0xd3c08380131ede 0x416d8317028e) (w 0xdd450089fd0f12 0x3dbc4f580af0002 0x27406f806a8013 0x202c5fe84830582)))) (q (q (q (w 0x3d9c02880970392 0x40409f808d0112 0x24009801103a2 0x416d8317028e) (w 0x375c47181928027 0x1c9c1df89c708d2 0x2ed46a28297136a 0x250410b8e210742)) (q (w 0xa3c31d87fb1bb2 0x13bc00989f90d16 0x27a43ae801113aa 0x3dbc4f5853f0012) (w 0xb6c18b8147069e 0x1e2401489e50002 0x41ba8a0113fa 0x267b789eb015e))) (q (q (w 0x27ac0168177015d 0x600480011ede 0x6cc4da8a2b05e9 0x52004c0010626) (w 0x31e40004011810e 0x562a380008027 0x17402289010009 0xa7c2d28d1d0866)) (q (w 0x271c47188990156 0x26d44e083bd12c6 0x34e45438297111a 0x1d740ab853919ee) (w 0x163c7834709da 0x279400287fd00e9 0xaec4ea89e113d6 0x94019817d0642))))) (q (q (q (q (w 0x167b784bf07f6 0x1a403883f700cd 0x624024800704b2 0x404380e30cb6) (w 0x70418f8f02800f 0x28dc71089c90192 0x25ec4be884d1432 0x13b43ae85391306)) (q (w 0x11c6af40298f12 0x1b1401481ad0bfa 0x1ddc0ab81210c62 0x13b43ae81b30626) (w 0xd7c00340298002 0x2d4a003c02d02be 0x223472f88d90e6a 0xa44fc8007069e))) (q (q (w 0x427683130f12 0x9640408068800f 0x2b40248189007a 0x57c04386710cb6) (w 0x1b042fe402986be 0x26fc398897b001a 0xd1c67b8bb7111a 0xb8c00084ed0a72)) (q (w 0x401489f90c62 0x4cc30c8954801b 0x258c6a880f7148e 0x223414b88d91102) (w 0x12fc003800d069e 0x6cc189877702ae 0x1e00089eb09da 0x1d45a980770291)))) (q (q (q (w 0x279400082d1069e 0x1ff44fc802906de 0xc4c3ae8007100e 0x27544f089eb13ae) (w 0x2a002cf6f000a 0x12a4651805d00fa 0x226449e834b0b4a 0x22344e089bb12c6)) (q (w 0x14e43fe839517b2 0x4276875d069e 0xbc41e789eb06ea 0x275418b82db028e) (w 0x27f41fd80051ede 0x1e33a8062800b 0x24e4528863d0b6a 0x122c16883470f1e))) (q (q (w 0xf3c4f2875d0076 0x3dbc4ea89eb13da 0x744012803302fa 0x401680050c3a) (w 0x20ac340863c8017 0xdfc4f2878f0bca 0x1694092805d00c2 0xb6c0a3834f02aa)) (q (w 0x22642e589e1062e 0x1d7401d89391286 0x27ac4eb89ed02ae 0x14e40058f6f13aa) (w 0x28044fe8001000a 0x2e3fd89f8800b 0x1ac2ab83670d3d 0x70c05c880b00f6)))))) (q (q (q (q (q (w 0x11f40088689064a 0x9ec1fb400d800a 0x9c0fd80fe8053 0x13dc0b58b290e2e) (w 0x21e2013c08708fa 0x10ac2168555028a 0xab4594880b07ee 0x36c33a81510e1a)) (q (w 0x11f4043834f004e 0x144fc88950022 0x460008f6f13d6 0x13541af80250121) (w 0x65201ac02d02be 0x28c408b8f4918ce 0xde00081b30c62 0x181201ec3b1029d))) (q (q (w 0x10ba022c80b076e 0x2b44229847f080a 0x21412882590446 0x57c1af814f008a) (w 0x11640b54045807a 0x11413f84390df6 0x26d43d78675007a 0x1e2427b8037132e)) (q (w 0x279431887fb0d8a 0x278401a89d7002a 0x4016815f09aa 0x33408b8938802b) (w 0x275c00a89ed0076 0x57c26a89e1006a 0x14fc3ae802d000a 0x3744f240158002)))) (q (q (q (w 0xd3c1ca89d702fa 0xc4c4f040378002 0xd400a84d513ae 0x1d74008803702be) (w 0xb47b789d513d6 0x70c01f800c8023 0x2edc171400d800a 0xbec0178d48802b)) (q (w 0x40d980cd002e 0x27441ba89e10626 0x28ac4268015101e 0x122c4eb89391286) (w 0x27b40b6800d0076 0x27e4013861d07f2 0x1a244f589d50722 0x47b780050022))) (q (q (w 0x13dc27282b8801b 0x5600880050d12 0x27941a7868b1cdd 0x5e29f817d0116) (w 0x278418681b31495 0x28ac4eb837503a6 0x309449c80170d16 0x138c01d848b0c7a)) (q (w 0x1e3c00a861d13da 0x1ba41b789e5068e 0x27ac29f89d5001a 0x147b780110d12) (w 0x164fe8a010002 0x6b42cb8d430639 0x2004518812b0eb2 0x36000863102ae))))) (q (q (q (q (w 0xf44eb861b13c9 0x4c44fc8159006a 0x66a008c001000a 0x56002802b004a) (w 0x1bd4062867b1425 0x3dc66685270a6e 0x22bc4b089971aa2 0xc4c006828f10fe)) (q (w 0x4400a89d70c62 0x13b44f081570a66 0x20043628f6f13d6 0x4002813113f2) (w 0x463788000801b 0x444f68da90245 0x14cc1b489e50f2a 0x3ec3f68f6702ae))) (q (q (w 0x1b14400800d062e 0x27ac002813113f2 0x275a006c0011ede 0x278400a851301aa) (w 0x218c1ba8139013e 0x27ac006865f073e 0xd8409889d51ede 0x74000800500ae)) (q (w 0x10b404c4005800a 0x2804002400d8002 0x5674a89ec800b 0x892012c46702c1) (w 0x120c0c08715007e 0x9e15e868900ea 0xae4de89251b9d 0x3ca017c00513d1)))) (q (q (q (w 0x196c0a3825905be 0xd60af835f0092 0x8ec0b28fc30695 0x236c47289671392) (w 0xb441a788d911be 0x1ff43c485391532 0xde00081570ede 0x46c26d874502e9)) (q (w 0x390406084d30a12 0x34c54c8559006e 0x10c05d81a913ca 0x141ea803302fa) (w 0x1ff43c487ad0ede 0x40ab83e30a72 0xd44eb89e113aa 0xd609d802f13f2))) (q (q (w 0x3dbc2848dc513d9 0xf540a387490eaa 0xd474a813b000a 0xaa01bc001005e) (w 0xd401b81df0d16 0x401787fd0a72 0x22c4185402b9402 0xd6000863311b2)) (q (w 0x9415885271521 0x1b3c29c87fd02ae 0x3712012c0010d96 0x8c049805f0ea2) (w 0x27b412c8f6f0a12 0x27e41aa80490cb6 0x57c1af8a0313c2 0xac016800507aa))))))))) (q (q (q (q (q (q (w 0x9453040238002 0x28dc4b3812d17b2 0x22c445b8a3114f2 0x1ff43c4876f115e) (w 0x427885390c66 0x8e400487b4804b 0x941c481f30316 0x27844ea81b30626)) (q (w 0xbc3fe8023069e 0x2600085390056 0x27840ab83130b79 0xac01787fd1406) (w 0x2650080090a72 0x3ac02780290001 0x10c0bf80bb057a 0x1c944eb80330642))) (q (q (w 0x24016800513f2 0x28dc67b837a8047 0x5f44f28013138e 0x280401187fb13ae) (w 0x2b441fb87bc8047 0x196c12882210446 0x41af804902be 0x2364472823a804b)) (q (w 0x944f286d9068e 0x12432d8251040e 0x22540af835f13f2 0x317c45740258002) (w 0x12ac0c287350712 0x1a5434089ad0726 0x14fc01a822f1432 0x3dbc4f584ef0eba)))) (q (q (q (w 0x144f4834f0626 0x8c4f089d5004a 0x2650080010012 0x173c66e86790041) (w 0x28dc71089490726 0x25ec42688e11432 0x14fc2da86231306 0x3dbc4f580cf09de)) (q (w 0x280c1e083130072 0x7443c4876f000a 0x18c43fd86c50dd2 0x40118009005e) (w 0x22e41c489d48043 0x1a2c14786f51346 0xbc010818302be 0x2431887fb0d8a))) (q (q (w 0x28044f080010046 0x27f409889f88013 0x244fe40218012 0xb7c451805e8047) (w 0x19d401180a90ea6 0x4c4e589251b9e 0xcc010802d1002 0x275c017817d13ca)) (q (w 0x744fe40138002 0x4e0048013003b 0x27541898bd506f5 0x4c00e802f1002) (w 0x28044f080210012 0xc84002881a8013 0x4c1d480268027 0x19c415e832101d6))))) (q (q (q (q (w 0x370c26d40138086 0xf5405e874d06f2 0x18042728689000a 0x370a00ec0010012) (w 0x195c26d844100e6 0x180400283d50e9a 0xdea010c0010012 0x27544fc89e91a36)) (q (w 0x279400480050ce2 0x73a011c9d702fa 0x2ec15e84850cfe 0x27a400789f90086) (w 0xd1c011808b13aa 0x275c09d817d13ca 0x3e0008009000a 0x122439a87310da1))) (q (q (w 0x22043008a1918fa 0x2de428489ed10fe 0x275431983131296 0x6cc004800513d2) (w 0x3dbc4f5875d001e 0x1d24006400f8002 0xe7c43180a9013e 0x2544fe80570262)) (q (w 0x180400640238012 0xe7c43189ed013e 0x27a44a580570262 0x25400289d513fa) (w 0x401189d70012 0xb3a007c00f001b 0x12ac15089390d7e 0x30426d84890e9a)))) (q (q (q (w 0x14fc4f282d11b32 0x27ac1b7875d09de 0x27b402084e50c02 0x6cc18980391296) (w 0x1ba400989d7164a 0x24007877707aa 0x400289e913aa 0x122442b8f048027)) (q (w 0xbcc00b837900aa 0x744f5802109de 0xf5402084e50c02 0x24344802d000a) (w 0xcd44f640178002 0xd3c345878f002e 0x1a240be808b13ca 0x27e44ea8009001e))) (q (q (w 0x5e00289e90026 0x12747b380071771 0x30426d87510912 0xb443c783471b32) (w 0xdbc277853f13ca 0x104272860113d6 0xc4c01c894b13da 0x5c4eb83c10366)) (q (w 0xf544ea89e90026 0x3c3bb802d000a 0x278400680010012 0x85413040079402) (w 0x27ac284875d184a 0xe41ea87851ede 0x2627882f1079e 0x27b409182cd12c1)))))) (q (q (q (q (w 0xc5c0088f66801b 0x1c17883cf03a2 0x1ff43c48008801f 0x144f4834f0a72) (w 0x275416d8317028e 0x14e40068001000e 0x27540ab87890ffa 0x27e400780148013)) (q (w 0x244fe81310fda 0x4003800513d2 0x27e43ae83948013 0xb6c18b814713d6) (w 0x22006c001000e 0x2600383751402 0x27b2007c375000d 0x4405f4013826a))) (q (q (w 0xbc41e781d1062e 0xea41844011800e 0x1c1f28bfd074e 0x4400c801f0012) (w 0xc41940119ede 0x159449085e511a2 0x1a543408939127e 0x36c29f803b1b2e)) (q (w 0x2947b789eb0eba 0x279400889ed07d6 0x1dbc3d680090632 0xb6c18b8147069e) (w 0xbc41e7863313aa 0xe000802f000e 0x16ac1f585590025 0x27e4345828f046e)))) (q (q (w 0x141ea800b001a 0x2416d8317028e 0xbc41e786330f12 0xdea000c001000e) (w 0x2754000800309de 0xc5c0a3802f069e 0x2804007800705b6 0x438e89fc8003)) (q (w 0x2400d40038012 0x279c000800313fa 0xa030062 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h60 h74 h81 h90 h95 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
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
  have good : Claims4 f s2459797 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3272,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1020,Z1828,Z2618⟩,⟨⟨(R u7 Z340 7),Z3433,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1183,Z2056,Z2762⟩,⟨⟨(R u74 Z583 74),Z3632,(R u74 Z583 74),(R u74 Z583 74)⟩,(R u95 Z1373 95),Z2267,Z2887⟩,⟨⟨Z833,Z3791,Z833,Z833⟩,(R u95 Z1594 95),(R Z2430 u103 103),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3306,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1051,Z1868,Z2644⟩,⟨⟨(R u1 Z398 1),Z3483,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1206,(R Z2112 u97 97),Z2788⟩,⟨⟨(R u14 (R Z673 u10 10) 14),Z3665,(R u14 (R Z673 u10 10) 14),(R u14 (R Z673 u10 10) 14)⟩,(R u90 Z1431 90),Z2329,(R u57 Z2918 57)⟩,⟨⟨(R u90 Z907 90),Z3831,(R u90 Z907 90),(R u90 Z907 90)⟩,(R Z1631 u31 31),Z2473,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z181,Z3332,Z181,Z181⟩,Z1095,(R u37 Z1915 37),Z2676⟩,⟨⟨Z493,Z3525,Z493,Z493⟩,Z1228,Z2174,Z2807⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z3713,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,Z1504,(R u14 Z2349 14),(R u121 Z2934 121)⟩,⟨⟨(R Z943 u3 3),Z3879,(R Z943 u3 3),(R Z943 u3 3)⟩,Z1724,(R u121 Z2516 121),Z3193⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3384,(R u14 Z267 14),(R u14 Z267 14)⟩,(R u7 Z1139 7),Z2026,(R u37 Z2716 37)⟩,⟨⟨(R Z540 u67 67),Z3579,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u121 Z1274 121),Z2225,Z2850⟩,⟨⟨Z776,Z3758,Z776,Z776⟩,(R u90 Z1539 90),Z2389,(R u121 Z2977 121)⟩,⟨⟨Z985,(R (R Z4047 u60 60) u124 124),Z985,Z985⟩,Z1758,Z2568,(R Z3234 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3279,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,Z1025,Z1843,Z2623⟩,⟨⟨Z360,Z3439,Z360,Z360⟩,Z1191,Z2064,Z2767⟩,⟨⟨Z597,Z3644,Z597,Z597⟩,(R u95 Z1386 95),(R Z2275 u124 124),Z2900⟩,⟨⟨Z871,Z3803,Z871,Z871⟩,(R u95 Z1600 95),Z2435,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3315 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1075 u69 69) u81 81),(R u101 Z1891 101),Z2648⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3501,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1213,(R Z2139 u10 10),Z2793⟩,⟨⟨Z705,Z3674,Z705,Z705⟩,Z1447,Z2335,(R u57 Z2922 57)⟩,⟨⟨Z917,Z3837,Z917,Z917⟩,(R u95 Z1635 95),Z2482,(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z186,Z3337,Z186,Z186⟩,Z1104,(R u101 Z1934 101),Z2683⟩,⟨⟨Z499,Z3531,Z499,Z499⟩,Z1232,Z2194,Z2815⟩,⟨⟨(R u14 Z759 14),Z3719,(R u14 Z759 14),(R u14 Z759 14)⟩,(R u14 Z1514 14),Z2366,(R u121 Z2938 121)⟩,⟨⟨Z961,Z3883,Z961,Z961⟩,Z1728,Z2541,Z3204⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z3390,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R Z1151 u31 31),Z2030,(R u101 Z2732 101)⟩,⟨⟨Z546,Z3594,Z546,Z546⟩,(R u90 (R u74 Z1331 74) 90),Z2232,Z2859⟩,⟨⟨Z791,Z3763,Z791,Z791⟩,(R u95 Z1580 95),Z2401,(R u121 (R u90 Z2981 90) 121)⟩,⟨⟨Z990,(R (R Z4111 u60 60) u124 124),Z990,Z990⟩,Z1765,Z2589,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3292,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1034,Z1849,Z2633⟩,⟨⟨(R u71 Z365 71),Z3451,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1196,(R u57 Z2080 57),Z2771⟩,⟨⟨(R u14 Z609 14),Z3651,(R u14 Z609 14),(R u14 Z609 14)⟩,Z1400,Z2299,Z2908⟩,⟨⟨Z883,Z3820,Z883,Z883⟩,Z1606,Z2457,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z156,Z3319,Z156,Z156⟩,Z1080,Z1905,Z2654⟩,⟨⟨(R u65 Z428 65),Z3509,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1220,(R Z2143 u10 10),Z2797⟩,⟨⟨(R u7 Z720 7),Z3691,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1471 u31 31),Z2341,(R u57 Z2926 57)⟩,⟨⟨Z924,Z3866,Z924,Z924⟩,(R u95 Z1639 95),Z2486,Z3180⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3352,(R Z191 u67 67),(R Z191 u67 67)⟩,Z1124,(R u101 Z1939 101),Z2692⟩,⟨⟨Z512,Z3542,Z512,Z512⟩,(R u57 Z1248 57),Z2217,(R Z2829 u39 39)⟩,⟨⟨Z768,Z3733,Z768,Z768⟩,(R Z1522 u26 26),(R Z2377 u78 78),(R u121 Z2942 121)⟩,⟨⟨Z970,Z3888,Z970,Z970⟩,Z1732,Z2559,Z3208⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3401,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1165 71),(R Z2035 u39 39),(R u101 Z2742 101)⟩,⟨⟨Z565,Z3613,Z565,Z565⟩,Z1341,Z2241,Z2878⟩,⟨⟨Z803,Z3778,Z803,Z803⟩,(R u95 Z1584 95),Z2409,(R u57 Z3011 57)⟩,⟨⟨Z994,Z4151,Z994,Z994⟩,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2593,(R u95 Z3253 95)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3299,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1044 u5 5),Z1854,Z2640⟩,⟨⟨(R u71 Z369 71),Z3458,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1200,(R u121 Z2100 121),Z2781⟩,⟨⟨Z644,Z3656,Z644,Z644⟩,(R u90 Z1422 90),(R u101 Z2311 101),(R u57 Z2914 57)⟩,⟨⟨Z903,Z3827,Z903,Z903⟩,(R Z1627 u31 31),Z2462,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z161,Z3325,Z161,Z161⟩,Z1089,(R u37 Z1909 37),Z2663⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z3515,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1224,(R u74 Z2158 74),Z2802⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z3707,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,Z1498,(R u14 Z2345 14),(R u121 Z2930 121)⟩,⟨⟨Z932,Z3875,Z932,Z932⟩,Z1651,(R u57 Z2493 57),Z3184⟩⟩,⟨⟨⟨(R u14 Z261 14),Z3373,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1128,Z2011,Z2700⟩,⟨⟨Z529,Z3574,Z529,Z529⟩,(R u57 Z1254 57),Z2221,Z2837⟩,⟨⟨(R u14 Z772 14),Z3754,(R u14 Z772 14),(R u14 Z772 14)⟩,(R u90 Z1531 90),Z2382,Z2946⟩,⟨⟨Z977,Z4001,Z977,Z977⟩,Z1751,Z2564,Z3219⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3425,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u95 (R u71 Z1172 71) 95),Z2052,Z2755⟩,⟨⟨(R Z570 u10 10),Z3617,(R Z570 u10 10),(R Z570 u10 10)⟩,(R Z1364 u31 31),Z2256,Z2883⟩,⟨⟨(R Z807 u78 78),Z3784,(R Z807 u78 78),(R Z807 u78 78)⟩,(R u95 Z1589 95),Z2415,(R u57 Z3015 57)⟩,⟨⟨Z1000,(R (R Z4162 u60 60) u124 124),Z1000,Z1000⟩,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2613,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3273,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1021,Z1831,Z2619⟩,⟨⟨(R u7 Z341 7),Z3434,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1184,Z2057,Z2764⟩,⟨⟨(R u74 Z587 74),Z3633,(R u74 Z587 74),(R u74 Z587 74)⟩,Z1375,(R Z2272 u124 124),Z2888⟩,⟨⟨Z864,Z3792,Z864,Z864⟩,(R u95 Z1595 95),(R Z2432 u103 103),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3310,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1058,Z1869,Z2645⟩,⟨⟨(R u1 Z402 1),Z3485,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1209,Z2117,Z2790⟩,⟨⟨(R u14 (R Z674 u10 10) 14),Z3666,(R u14 (R Z674 u10 10) 14),(R u14 (R Z674 u10 10) 14)⟩,(R u90 Z1432 90),Z2330,(R u57 Z2919 57)⟩,⟨⟨(R u90 Z908 90),Z3832,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1632,Z2476,(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z183,Z3333,Z183,Z183⟩,Z1098,Z1931,Z2677⟩,⟨⟨Z494,Z3527,Z494,Z494⟩,Z1229,Z2188,Z2808⟩,⟨⟨(R u71 Z749 71),Z3715,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u14 Z1508 14),Z2356,(R u121 Z2935 121)⟩,⟨⟨Z948,Z3880,Z948,Z948⟩,Z1725,(R u121 Z2519 121),Z3194⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3385,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1141 7),Z2027,(R u37 Z2719 37)⟩,⟨⟨(R Z541 u67 67),Z3589,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u121 Z1277 121),Z2227,(R Z2855 u103 103)⟩,⟨⟨Z777,Z3759,Z777,Z777⟩,Z1541,Z2392,(R u121 Z2978 121)⟩,⟨⟨Z986,Z4053,Z986,Z986⟩,(R Z1760 u97 97),Z2573,(R Z3235 u31 31)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3280,Z35,Z35⟩,Z1028,Z1844,Z2626⟩,⟨⟨(R u71 Z362 71),Z3445,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1193,(R u57 Z2067 57),Z2768⟩,⟨⟨Z599,Z3645,Z599,Z599⟩,Z1391,Z2276,Z2901⟩,⟨⟨Z876,Z3806,Z876,Z876⟩,(R u95 Z1603 95),Z2437,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z141,(R Z3316 u124 124),Z141,Z141⟩,Z1076,(R u101 Z1892 101),Z2650⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3505,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1215,(R Z2140 u10 10),Z2794⟩,⟨⟨(R u7 Z710 7),Z3675,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1468 u31 31),(R u14 Z2336 14),(R u57 Z2923 57)⟩,⟨⟨Z919,Z3841,Z919,Z919⟩,(R u95 Z1636 95),Z2483,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z187,Z3338,Z187,Z187⟩,Z1112,(R u101 Z1936 101),Z2685⟩,⟨⟨Z500,Z3534,Z500,Z500⟩,Z1233,Z2195,Z2817⟩,⟨⟨(R u14 Z761 14),Z3721,(R u14 Z761 14),(R u14 Z761 14)⟩,Z1515,Z2367,(R u121 Z2939 121)⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z3884,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,Z1729,Z2542,Z3205⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z3394,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u71 Z1158 71),Z2031,(R u101 Z2734 101)⟩,⟨⟨Z554,Z3595,Z554,Z554⟩,(R u90 Z1332 90),Z2234,Z2862⟩,⟨⟨Z794,Z3764,Z794,Z794⟩,(R u95 Z1581 95),(R Z2404 u39 39),(R u121 (R u90 Z2982 90) 121)⟩,⟨⟨Z991,(R (R Z4137 u60 60) u124 124),Z991,Z991⟩,Z1773,Z2590,(R u95 Z3246 95)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3293,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1036,Z1850,Z2636⟩,⟨⟨(R u71 Z366 71),Z3452,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1197,(R Z2086 u33 33),Z2772⟩,⟨⟨Z612,Z3652,Z612,Z612⟩,Z1402,(R u101 Z2304 101),Z2909⟩,⟨⟨Z887,Z3823,Z887,Z887⟩,Z1617,Z2458,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z157,Z3321,Z157,Z157⟩,Z1083,(R u37 Z1906 37),Z2657⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z3510,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1221,Z2145,Z2798⟩,⟨⟨(R u7 Z723 7),Z3694,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u95 Z1475 95),(R u14 Z2342 14),(R u57 Z2927 57)⟩,⟨⟨Z926,Z3868,Z926,Z926⟩,(R u95 Z1641 95),Z2487,Z3181⟩⟩,⟨⟨⟨Z247,Z3353,Z247,Z247⟩,Z1125,(R u101 Z1940 101),(R Z2697 u124 124)⟩,⟨⟨(R Z515 u3 3),Z3545,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u57 Z1250 57),Z2218,(R Z2832 u39 39)⟩,⟨⟨(R u14 Z769 14),Z3750,(R u14 Z769 14),(R u14 Z769 14)⟩,(R u90 Z1527 90),(R Z2378 u78 78),(R u121 Z2943 121)⟩,⟨⟨Z971,Z3940,Z971,Z971⟩,(R Z1735 u33 33),Z2560,Z3209⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3408,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1167 71),Z2048,Z2748⟩,⟨⟨(R Z567 u10 10),Z3614,(R Z567 u10 10),(R Z567 u10 10)⟩,Z1355,Z2250,Z2880⟩,⟨⟨Z804,Z3780,Z804,Z804⟩,(R u95 Z1585 95),Z2411,(R u57 Z3012 57)⟩,⟨⟨Z995,Z4152,Z995,Z995⟩,Z1799,Z2594,(R u95 Z3255 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3300,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1046 u5 5),Z1865,Z2641⟩,⟨⟨(R u71 Z370 71),Z3467,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1201,(R u121 Z2102 121),Z2783⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z3660,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,(R u90 Z1423 90),(R u101 Z2313 101),(R u57 Z2915 57)⟩,⟨⟨(R u90 Z904 90),Z3828,(R u90 Z904 90),(R u90 Z904 90)⟩,(R Z1628 u31 31),Z2463,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3327,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1091,(R u37 Z1910 37),Z2666⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z3519,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1225,(R u74 Z2161 74),Z2803⟩,⟨⟨(R u71 Z740 71),Z3708,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1500,Z2346,(R u121 Z2931 121)⟩,⟨⟨Z935,Z3876,Z935,Z935⟩,Z1658,(R u57 Z2497 57),Z3186⟩⟩,⟨⟨⟨Z263,Z3375,Z263,Z263⟩,Z1129,Z2022,(R u37 Z2703 37)⟩,⟨⟨Z532,Z3575,Z532,Z532⟩,(R u121 (R u90 Z1265 90) 121),Z2222,Z2839⟩,⟨⟨(R u14 Z773 14),Z3755,(R u14 Z773 14),(R u14 Z773 14)⟩,(R u90 Z1533 90),Z2383,(R u57 Z2951 57)⟩,⟨⟨Z979,Z4005,Z979,Z979⟩,Z1752,Z2565,Z3225⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3427,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1174 71),Z2053,Z2757⟩,⟨⟨Z571,Z3618,Z571,Z571⟩,Z1365,Z2258,Z2884⟩,⟨⟨(R Z810 u78 78),Z3786,(R Z810 u78 78),(R Z810 u78 78)⟩,(R u95 Z1590 95),Z2418,(R u121 Z3036 121)⟩,⟨⟨Z1017,Z4163,Z1017,Z1017⟩,Z1818,Z2615,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3274,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1022,Z1839,Z2620⟩,⟨⟨(R u7 Z343 7),Z3436,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1186,(R Z2059 u103 103),Z2765⟩,⟨⟨Z590,Z3635,Z590,Z590⟩,(R u95 Z1379 95),(R Z2273 u124 124),Z2889⟩,⟨⟨Z865,Z3795,Z865,Z865⟩,(R u95 Z1597 95),(R Z2433 u103 103),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z3311 u124 124),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R (R Z1070 u69 69) u81 81),Z1870,Z2646⟩,⟨⟨(R Z410 u10 10),Z3488,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1210,Z2128,Z2791⟩,⟨⟨(R u14 (R Z675 u10 10) 14),Z3668,(R u14 (R Z675 u10 10) 14),(R u14 (R Z675 u10 10) 14)⟩,Z1437,Z2332,(R u57 Z2920 57)⟩,⟨⟨(R u90 Z910 90),Z3833,(R u90 Z910 90),(R u90 Z910 90)⟩,(R u95 Z1633 95),Z2479,(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z184,Z3335,Z184,Z184⟩,Z1100,(R u101 Z1932 101),Z2679⟩,⟨⟨Z496,Z3528,Z496,Z496⟩,Z1230,Z2191,Z2811⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z3716,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,Z1509,Z2358,(R u121 Z2936 121)⟩,⟨⟨Z950,Z3881,Z950,Z950⟩,Z1726,(R u121 Z2525 121),Z3198⟩⟩,⟨⟨⟨Z285,Z3386,Z285,Z285⟩,(R u7 Z1145 7),Z2028,Z2722⟩,⟨⟨(R Z544 u67 67),Z3591,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u121 Z1280 121),Z2228,(R Z2856 u103 103)⟩,⟨⟨Z778,Z3760,Z778,Z778⟩,(R u90 Z1544 90),Z2394,(R u121 (R u90 Z2979 90) 121)⟩,⟨⟨Z988,(R (R Z4062 u60 60) u124 124),Z988,Z988⟩,(R Z1761 u97 97),Z2574,(R Z3236 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3284,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1030,Z1845,Z2630⟩,⟨⟨(R u71 Z363 71),Z3446,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1194,(R u57 Z2070 57),Z2769⟩,⟨⟨(R u14 Z602 14),Z3647,(R u14 Z602 14),(R u14 Z602 14)⟩,Z1394,(R u37 Z2278 37),Z2906⟩,⟨⟨Z877,Z3808,Z877,Z877⟩,(R u95 Z1604 95),Z2444,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z152,Z3317,Z152,Z152⟩,Z1077,(R u101 Z1901 101),Z2651⟩,⟨⟨(R u65 Z424 65),Z3506,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1217,(R Z2141 u10 10),Z2795⟩,⟨⟨(R u7 Z714 7),Z3689,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1469 u31 31),(R u14 Z2339 14),(R u57 Z2924 57)⟩,⟨⟨Z921,Z3854,Z921,Z921⟩,(R u95 Z1637 95),Z2484,Z3158⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3339,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1113,(R u101 Z1937 101),Z2686⟩,⟨⟨Z503,Z3536,Z503,Z503⟩,Z1234,Z2200,Z2821⟩,⟨⟨Z764,Z3722,Z764,Z764⟩,(R u14 Z1516 14),Z2369,(R u121 Z2940 121)⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z3885,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,Z1730,Z2544,Z3206⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3395,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u71 Z1161 71),(R Z2033 u39 39),(R u101 Z2736 101)⟩,⟨⟨Z555,Z3596,Z555,Z555⟩,(R u90 (R u74 Z1333 74) 90),Z2236,Z2869⟩,⟨⟨Z801,Z3775,Z801,Z801⟩,(R u95 Z1582 95),(R Z2406 u39 39),Z2999⟩,⟨⟨Z992,(R (R Z4144 u60 60) u124 124),Z992,Z992⟩,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2591,(R u95 Z3247 95)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3294,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1038,Z1852,Z2638⟩,⟨⟨(R u71 Z367 71),Z3454,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1198,(R u121 Z2093 121),Z2773⟩,⟨⟨(R Z625 u5 5),Z3653,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1411,(R u101 Z2307 101),Z2910⟩,⟨⟨(R u90 Z901 90),Z3825,(R u90 Z901 90),(R u90 Z901 90)⟩,Z1618,Z2460,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z158,Z3322,Z158,Z158⟩,Z1087,(R u37 Z1907 37),Z2659⟩,⟨⟨(R u74 Z470 74),Z3512,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1222,(R u74 Z2150 74),Z2799⟩,⟨⟨(R Z728 u31 31),Z3696,(R Z728 u31 31),(R Z728 u31 31)⟩,(R u95 Z1476 95),Z2343,(R u57 Z2928 57)⟩,⟨⟨Z928,Z3873,Z928,Z928⟩,(R u95 Z1642 95),Z2488,Z3182⟩⟩,⟨⟨⟨(R u14 Z258 14),Z3359,(R u14 Z258 14),(R u14 Z258 14)⟩,Z1126,(R u101 Z1941 101),(R Z2698 u124 124)⟩,⟨⟨(R Z519 u3 3),Z3550,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u57 Z1251 57),Z2219,Z2833⟩,⟨⟨(R u14 Z770 14),Z3752,(R u14 Z770 14),(R u14 Z770 14)⟩,Z1528,(R Z2380 u78 78),(R u121 Z2944 121)⟩,⟨⟨Z973,(R (R Z3957 u60 60) u124 124),Z973,Z973⟩,Z1749,Z2562,Z3210⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3410,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u95 (R u71 Z1169 71) 95),Z2049,Z2753⟩,⟨⟨(R Z568 u10 10),Z3615,(R Z568 u10 10),(R Z568 u10 10)⟩,(R Z1362 u31 31),Z2251,Z2881⟩,⟨⟨(R Z805 u78 78),Z3782,(R Z805 u78 78),(R Z805 u78 78)⟩,(R u95 Z1586 95),Z2412,(R u57 Z3013 57)⟩,⟨⟨Z996,(R (R Z4155 u60 60) u124 124),Z996,Z996⟩,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2600,(R u95 Z3257 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3304,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1047 u5 5),Z1866,Z2642⟩,⟨⟨Z386,Z3477,Z386,Z386⟩,Z1202,(R u121 Z2106 121),Z2784⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z3661,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1425,(R u101 Z2316 101),(R u57 Z2916 57)⟩,⟨⟨(R u90 Z905 90),Z3829,(R u90 Z905 90),(R u90 Z905 90)⟩,(R Z1629 u31 31),Z2464,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z179,Z3328,Z179,Z179⟩,Z1092,(R u37 Z1911 37),(R Z2668 u60 60)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z3521,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1226,Z2164,Z2804⟩,⟨⟨(R u71 Z742 71),Z3710,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1502,(R u14 Z2347 14),(R u121 Z2932 121)⟩,⟨⟨(R Z938 u3 3),Z3877,(R Z938 u3 3),(R Z938 u3 3)⟩,Z1712,(R u57 Z2499 57),Z3187⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3380,(R u14 Z264 14),(R u14 Z264 14)⟩,(R u7 Z1132 7),Z2023,(R u37 Z2710 37)⟩,⟨⟨Z535,Z3577,Z535,Z535⟩,(R u121 (R u90 Z1268 90) 121),Z2223,Z2841⟩,⟨⟨(R u14 Z774 14),Z3756,(R u14 Z774 14),(R u14 Z774 14)⟩,Z1535,Z2385,(R u57 Z2952 57)⟩,⟨⟨Z980,(R (R Z4014 u60 60) u124 124),Z980,Z980⟩,Z1754,Z2566,Z3232⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3430,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u95 (R u71 Z1175 71) 95),Z2054,Z2758⟩,⟨⟨(R Z572 u10 10),Z3619,(R Z572 u10 10),(R Z572 u10 10)⟩,(R Z1366 u31 31),Z2260,Z2885⟩,⟨⟨(R u1 Z817 1),Z3787,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u95 Z1591 95),Z2420,(R u121 Z3037 121)⟩,⟨⟨Z1018,(R (R Z4165 u60 60) u124 124),Z1018,Z1018⟩,Z1822,Z2616,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3278,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,Z1842,Z2621⟩,⟨⟨(R u7 Z344 7),Z3437,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1187,(R Z2060 u103 103),Z2766⟩,⟨⟨Z591,Z3642,Z591,Z591⟩,(R u95 Z1384 95),(R Z2274 u124 124),Z2898⟩,⟨⟨Z868,Z3801,Z868,Z868⟩,(R u95 Z1598 95),(R Z2434 u103 103),Z3105⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3313 u124 124),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R (R Z1072 u69 69) u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2647⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3500,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1212,Z2138,Z2792⟩,⟨⟨(R u14 (R Z678 u10 10) 14),Z3670,(R u14 (R Z678 u10 10) 14),(R u14 (R Z678 u10 10) 14)⟩,(R Z1445 u124 124),(R u14 Z2333 14),(R u57 Z2921 57)⟩,⟨⟨(R Z913 u81 81),Z3835,(R Z913 u81 81),(R Z913 u81 81)⟩,(R u95 Z1634 95),Z2481,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z185,Z3336,Z185,Z185⟩,Z1102,(R u101 Z1933 101),Z2680⟩,⟨⟨Z497,Z3530,Z497,Z497⟩,Z1231,Z2193,Z2813⟩,⟨⟨Z758,Z3718,Z758,Z758⟩,(R u14 Z1510 14),Z2361,(R u121 Z2937 121)⟩,⟨⟨Z952,Z3882,Z952,Z952⟩,Z1727,(R (R Z2537 u81 81) u97 97),Z3199⟩⟩,⟨⟨⟨Z289,Z3388,Z289,Z289⟩,(R u7 Z1148 7),Z2029,(R u101 Z2729 101)⟩,⟨⟨(R Z545 u67 67),Z3593,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u90 (R u74 Z1326 74) 90),Z2230,(R Z2858 u103 103)⟩,⟨⟨Z790,Z3762,Z790,Z790⟩,(R Z1550 u78 78),Z2398,(R u121 Z2980 121)⟩,⟨⟨Z989,(R (R Z4076 u60 60) u124 124),Z989,Z989⟩,(R Z1763 u97 97),Z2588,(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3289 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1032,Z1846,Z2632⟩,⟨⟨(R u71 Z364 71),Z3449,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1195,(R u57 Z2074 57),Z2770⟩,⟨⟨(R u14 Z605 14),Z3649,(R u14 Z605 14),(R u14 Z605 14)⟩,Z1399,(R u37 Z2291 37),Z2907⟩,⟨⟨Z880,Z3809,Z880,Z880⟩,(R u95 Z1605 95),Z2456,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z155,Z3318,Z155,Z155⟩,Z1079,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2653⟩,⟨⟨(R u65 Z427 65),Z3508,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1219,(R Z2142 u10 10),Z2796⟩,⟨⟨(R u7 Z716 7),Z3690,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1470 u31 31),Z2340,(R u57 Z2925 57)⟩,⟨⟨Z922,Z3861,Z922,Z922⟩,(R u95 Z1638 95),Z2485,Z3179⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3351,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1123,(R u101 Z1938 101),Z2689⟩,⟨⟨Z509,Z3540,Z509,Z509⟩,Z1235,Z2207,Z2824⟩,⟨⟨Z765,Z3724,Z765,Z765⟩,(R u14 Z1520 14),Z2372,(R u121 Z2941 121)⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z3886,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,Z1731,Z2553,Z3207⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3397,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u95 (R u71 Z1163 71) 95),(R Z2034 u39 39),(R u101 Z2738 101)⟩,⟨⟨Z564,Z3602,Z564,Z564⟩,(R u90 Z1336 90),Z2238,Z2875⟩,⟨⟨Z802,Z3776,Z802,Z802⟩,(R u95 Z1583 95),(R Z2408 u39 39),(R u57 Z3010 57)⟩,⟨⟨Z993,(R (R Z4150 u60 60) u124 124),Z993,Z993⟩,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2592,(R u95 Z3252 95)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z3298,(R Z61 u10 10),(R Z61 u10 10)⟩,Z1041,Z1853,Z2639⟩,⟨⟨(R u71 Z368 71),Z3456,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1199,(R u121 Z2096 121),Z2780⟩,⟨⟨Z638,Z3654,Z638,Z638⟩,(R u90 Z1421 90),(R u101 Z2310 101),Z2911⟩,⟨⟨Z902,Z3826,Z902,Z902⟩,Z1624,Z2461,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z159,Z3324,Z159,Z159⟩,Z1088,(R u37 Z1908 37),Z2660⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z3514,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1223,(R u74 Z2156 74),Z2800⟩,⟨⟨(R u71 Z736 71),Z3701,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u95 Z1487 95),(R u14 Z2344 14),(R u57 Z2929 57)⟩,⟨⟨Z930,Z3874,Z930,Z930⟩,Z1649,(R u57 Z2490 57),Z3183⟩⟩,⟨⟨⟨Z259,Z3372,Z259,Z259⟩,Z1127,Z1957,(R Z2699 u124 124)⟩,⟨⟨Z522,Z3572,Z522,Z522⟩,(R u57 Z1253 57),Z2220,Z2834⟩,⟨⟨(R u14 Z771 14),Z3753,(R u14 Z771 14),(R u14 Z771 14)⟩,Z1530,(R Z2381 u78 78),(R u121 Z2945 121)⟩,⟨⟨Z974,(R (R Z3996 u60 60) u124 124),Z974,Z974⟩,Z1750,Z2563,Z3211⟩⟩,⟨⟨⟨Z334,Z3424,Z334,Z334⟩,(R u71 Z1171 71),Z2051,Z2754⟩,⟨⟨(R Z569 u10 10),Z3616,(R Z569 u10 10),(R Z569 u10 10)⟩,(R Z1363 u31 31),Z2254,Z2882⟩,⟨⟨(R Z806 u78 78),Z3783,(R Z806 u78 78),(R Z806 u78 78)⟩,(R u95 Z1588 95),Z2414,(R u57 Z3014 57)⟩,⟨⟨Z999,(R (R Z4159 u60 60) u124 124),Z999,Z999⟩,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2601,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3305,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R Z1049 u5 5),Z1867,Z2643⟩,⟨⟨Z387,Z3479,Z387,Z387⟩,Z1205,(R u121 Z2109 121),Z2786⟩,⟨⟨(R u14 Z654 14),Z3663,(R u14 Z654 14),(R u14 Z654 14)⟩,Z1426,Z2325,(R u57 Z2917 57)⟩,⟨⟨Z906,Z3830,Z906,Z906⟩,(R Z1630 u31 31),Z2472,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z180,Z3330,Z180,Z180⟩,Z1094,(R u37 Z1912 37),Z2674⟩,⟨⟨(R (R u74 Z488 74) u78 78),Z3524,(R (R u74 Z488 74) u78 78),(R (R u74 Z488 74) u78 78)⟩,Z1227,Z2170,Z2806⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z3712,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,(R u14 Z1503 14),(R u14 Z2348 14),(R u121 Z2933 121)⟩,⟨⟨(R Z940 u3 3),Z3878,(R Z940 u3 3),(R Z940 u3 3)⟩,Z1723,(R u57 Z2503 57),Z3188⟩⟩,⟨⟨⟨Z266,Z3382,Z266,Z266⟩,(R u7 Z1135 7),Z2025,(R u37 Z2712 37)⟩,⟨⟨Z538,Z3578,Z538,Z538⟩,(R u121 (R u90 Z1271 90) 121),Z2224,Z2843⟩,⟨⟨Z775,Z3757,Z775,Z775⟩,(R u90 Z1537 90),Z2388,(R u57 Z2954 57)⟩,⟨⟨Z982,Z4015,Z982,Z982⟩,Z1755,Z2567,(R Z3233 u31 31)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3432,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1182,Z2055,Z2760⟩,⟨⟨(R u74 Z573 74),Z3620,(R u74 Z573 74),(R u74 Z573 74)⟩,(R Z1367 u31 31),Z2262,Z2886⟩,⟨⟨(R u1 Z823 1),Z3789,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u95 Z1592 95),Z2427,(R u121 Z3038 121)⟩,⟨⟨Z1019,(R (R Z4166 u60 60) u124 124),Z1019,Z1019⟩,Z1825,Z2617,Z3268⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
