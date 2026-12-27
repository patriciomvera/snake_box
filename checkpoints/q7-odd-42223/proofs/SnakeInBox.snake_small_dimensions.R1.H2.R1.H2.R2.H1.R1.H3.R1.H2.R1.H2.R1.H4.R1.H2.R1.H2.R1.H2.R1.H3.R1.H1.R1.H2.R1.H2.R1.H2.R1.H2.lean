import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2268676 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10201096216) (lf 155653) (lf 155653)) (lf 96218610196643) (lf 97926090784102505085681668) (lf 811059)) (node (node (lf 5435957261) (lf 139649520484396) (lf 5435957261) (lf 5435957261)) (lf 4228259887) (lf 12544200349672429731860) (lf 3522821)) (node (node (lf 84628054144109948558278664) (lf 688200) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 105015642742935) (lf 123160135041180) (lf 3522881)) (node (lf 4228112407) (lf 1564735) (lf 66527500738633) (lf 3506547))) (node (node (node (lf 78582687194285503361908741) (lf 102265050841116) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 26940786647049) (lf 99135754527527676485861384) (lf 8389615675)) (node (node (lf 1543675923) (lf 139650191573046) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715651750) (lf 48934106603593) (lf 3522835)) (node (node (lf 7969822186296669536392) (lf 16107823216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023577) (lf 123710025212121) (lf 3293515)) (node (lf 35736342749209) (lf 140200686117023) (lf 68726792478821) (lf 3473789))) (node (node (node (lf 40134926016521) (lf 100066832859176) (lf 40134926016521) (lf 40134926016521)) (lf 58827831877675) (lf 14832771277) (lf 17114579134)) (node (node (lf 10268876947) (lf 12885491776) (lf 10268876947) (lf 10268876947)) (lf 97318390276241) (lf 66526426767385) (lf 3227941)) (node (node (lf 981886983952629915) (lf 126458199326806) (lf 981886983952629915) (lf 981886983952629915)) (lf 94905178124558541550665754) (lf 7181492323) (lf 3490135)) (node (lf 123705863938193) (lf 4362592313) (lf 1957999) (lf 12885426183))) (node (node (node (lf 112711552868493) (lf 139649252048936) (lf 112711552868493) (lf 112711552868493)) (lf 59926403915789) (lf 101553901350691461298487312) (lf 8389402689)) (node (node (lf 118207768879251) (lf 1597524) (lf 118207768879251) (lf 118207768879251)) (lf 3959840787) (lf 68725718605909) (lf 3359031)) (node (node (lf 121508719730843) (lf 131956831289446) (lf 121508719730843) (lf 121508719730843)) (lf 35738221912093) (lf 108203214782563297027211302) (lf 3359079)) (node (lf 24741763391493) (lf 869299194305118368) (lf 132507192107217) (lf 15435874311)))) (node (node (node (node (lf 1335431) (lf 10201235480) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 98530627489893313900199942) (lf 8121147495)) (node (node (lf 3288604689) (lf 13087719478) (lf 3288604689) (lf 3288604689)) (lf 7449468967) (lf 1761367) (lf 3211529)) (node (node (lf 84628054252200188107194376) (lf 15435874376) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101167352037526) (lf 123710025195735) (lf 3342661)) (node (lf 10805829783) (lf 34638576148527) (lf 66528037642281) (lf 3408249))) (node (node (node (lf 319495) (lf 10469572636) (lf 319495) (lf 319495)) (lf 89464347826477860678582280) (lf 1925325) (lf 8389615725)) (node (node (lf 10403094675) (lf 13893058618) (lf 10403094675) (lf 10403094675)) (lf 26941055115281) (lf 66526426882121) (lf 3408153)) (node (node (lf 32437673631771) (lf 1695868) (lf 32437673631771) (lf 32437673631771)) (lf 12416639129) (lf 123710025179297) (lf 3211601)) (node (lf 35736342700049) (lf 140200551866543) (lf 62129722662957) (lf 3408255))) (node (node (node (lf 92919001391241) (lf 13087604776) (lf 92919001391241) (lf 92919001391241)) (lf 102815948431523) (lf 15906480269) (lf 8523849841)) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (lf 132503030833297) (lf 1794139) (lf 3326247)) (node (node (lf 15944730714125) (lf 139652339056726) (lf 15944730714125) (lf 15944730714125)) (lf 104466222637226) (lf 59930162274341) (lf 3162463)) (node (lf 123708011454617) (lf 4362543153) (lf 140203907735787) (lf 589831))) (node (node (node (lf 112161730035853) (lf 11543273516) (lf 112161730035853) (lf 112161730035853)) (lf 90673421238057828838834188) (lf 1008921229322190992) (lf 3162371)) (node (node (lf 100615985488019) (lf 819267) (lf 100615985488019) (lf 100615985488019)) (lf 12617973908) (lf 68725987057749) (lf 3506487)) (node (node (lf 6936696433977169445004) (lf 16107110512) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11658630518499585654812) (lf 15503769766) (lf 3539303)) (node (lf 10773096719422698307588) (lf 565315) (lf 132507124990160) (lf 983047)))) (node (node (node (node (lf 106663500726406) (lf 126454038577176) (lf 106663500726406) (lf 106663500726406)) (lf 127005875298467) (lf 1035941177349128326) (lf 8523800631)) (node (node (lf 14026940557) (lf 12214501430) (lf 14026940557) (lf 14026940557)) (lf 12819243183) (lf 103367511432038939215052822) (lf 3244301)) (node (node (lf 119309428007063) (lf 17046683720) (lf 119309428007063) (lf 119309428007063)) (lf 35737953558569) (lf 123710025162911) (lf 3375433)) (node (lf 12819095707) (lf 106115691405495) (lf 7315742763) (lf 3506553))) (node (node (node (lf 1368199) (lf 123155772080156) (lf 1368199) (lf 1368199)) (lf 828759099802173576) (lf 1925339) (lf 14020088513050138345532)) (node (node (lf 15944596496403) (lf 12483067962) (lf 15944596496403) (lf 15944596496403)) (lf 91882494649641645491191824) (lf 66526963769429) (lf 3375389)) (node (node (lf 10404368998033204142098) (lf 819284) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953526441) (lf 1013431976714764496) (lf 3391829)) (node (lf 123705863954589) (lf 7084410014100092207262) (lf 68726792429613) (lf 10469212167))) (node (node (node (lf 1155085) (lf 11274977320) (lf 1155085) (lf 1155085)) (lf 129205167022243) (lf 909391) (lf 8523817057)) (node (node (lf 47830836387863) (lf 131954281152576) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607889) (lf 6376087579) (lf 3457321)) (node (node (lf 51129237020685) (lf 15033368672) (lf 51129237020685) (lf 51129237020685)) (lf 104466155389082) (lf 13134568226422339960868) (lf 3318163)) (node (lf 2886000675) (lf 106115691421857) (lf 140203907735727) (lf 688135))) (node (node (node (lf 1433745) (lf 11543412780) (lf 1433745) (lf 1433745)) (lf 846773498580123788) (lf 5704933395) (lf 3252619)) (node (node (lf 7895918115861830975622) (lf 16107044931) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 30239992635415) (lf 51132995575837) (lf 3440955)) (node (node (lf 8117414155484147122316) (lf 17046683768) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12685107373) (lf 57731273498665) (lf 3285391)) (node (lf 56627600613411) (lf 1630403) (lf 132506990543024) (lf 17046683655)))) (node (node (node (node (lf 4630585349) (lf 139648178307096) (lf 4630585349) (lf 4630585349)) (lf 8486322024707362447494) (lf 57729259970569) (lf 13872496543862660726840)) (node (node (lf 11879587985) (lf 126456051843126) (lf 11879587985) (lf 11879587985)) (lf 16040452267) (lf 122060287959190) (lf 3260687)) (node (node (lf 119309428007049) (lf 15033172047) (lf 119309428007049) (lf 119309428007049)) (lf 66524279136297) (lf 140202699579551) (lf 3539273)) (node (lf 14966841503) (lf 106115691372719) (lf 15906726059) (lf 3375485))) (node (node (node (lf 40133852209157) (lf 10469965852) (lf 40133852209157) (lf 40133852209157)) (lf 101166882300040) (lf 6241755205) (lf 115457101795695841518534718)) (node (node (lf 46731190542357) (lf 12483264570) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783081) (lf 66526426865689) (lf 3359011)) (node (node (lf 120409073885339) (lf 1015892) (lf 120409073885339) (lf 120409073885339)) (lf 864792845495894168) (lf 1013430876934635680) (lf 3539285)) (node (lf 88521223381137) (lf 9371810785588483047582) (lf 132507057873069) (lf 11543085063))) (node (node (node (lf 9887797112474236461060) (lf 126455112319016) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1417261) (lf 1958095) (lf 8389599329)) (node (node (lf 84023517438318590189256710) (lf 589891) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959873587) (lf 14967070875) (lf 3440941)) (node (node (lf 85837127663781805736230924) (lf 16107044964) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723839311931) (lf 108203214782563847118798918) (lf 3424613)) (node (lf 11409866915) (lf 106115557171361) (lf 9372022478413690945710) (lf 15033171975))) (node (node (node (lf 1695903) (lf 126455380754476) (lf 1695903) (lf 1695903)) (lf 1062952877763674252) (lf 51132995624981) (lf 3416479)) (node (node (lf 13745439023113) (lf 1597564) (lf 13745439023113) (lf 13745439023113)) (lf 93696104730989123407855638) (lf 123709890863261) (lf 3350935)) (node (lf 4228128799) (lf 12953559197) (lf 57731273269289) (lf 3482023)) (node (lf 56628003266595) (lf 46734143692805) (lf 1007715) (lf 94568200896536))))) (node (node (node (node (node (lf 286725) (lf 13087473688) (lf 286725) (lf 286725)) (lf 100616656707747) (lf 97926681079912863791333380) (lf 679987)) (node (node (lf 2214731785) (lf 102266795671606) (lf 2214731785) (lf 2214731785)) (lf 7449485359) (lf 12544182333624451366932) (lf 3547567)) (node (node (lf 84628054252200188107210772) (lf 14362001480) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 855785096552431766) (lf 1826911) (lf 3547567)) (node (lf 6375596055) (lf 35738356244535) (lf 66527500738601) (lf 3539315))) (node (node (node (lf 1105927) (lf 105563585773596) (lf 1105927) (lf 1105927)) (lf 57727649128457) (lf 12175328519692063703106) (lf 8523833403)) (node (node (lf 5570224147) (lf 105565599039546) (lf 5570224147) (lf 5570224147)) (lf 1450033) (lf 66526426882133) (lf 3211543)) (node (node (lf 7969822190145161576584) (lf 983119) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279021593) (lf 123710025212113) (lf 3342667)) (node (lf 18143888220177) (lf 105015911309487) (lf 59930565189677) (lf 3506557))) (node (node (node (lf 40134926082057) (lf 102265856147496) (lf 40134926082057) (lf 40134926082057)) (lf 10994736874783114616866) (lf 15906513101) (lf 140203706269886)) (node (node (lf 10537312403) (lf 12885549120) (lf 10537312403) (lf 10537312403)) (lf 132503030833321) (lf 123709622509721) (lf 3211559)) (node (node (lf 981886983952621714) (lf 131955757547606) (lf 981886983952621714) (lf 981886983952621714)) (lf 94905178124558541550600218) (lf 6913024035) (lf 3539287)) (node (lf 123708011454621) (lf 4362592289) (lf 69826438324327) (lf 12886007872))) (node (node (node (lf 112711552966797) (lf 100067101294636) (lf 112711552966797) (lf 112711552966797)) (lf 90671650296583557193433100) (lf 132506252353741) (lf 8121098337)) (node (node (lf 100615985504407) (lf 14362894422) (lf 100615985504407) (lf 100615985504407)) (lf 1548473) (lf 51133398294557) (lf 3408183)) (node (node (lf 88521223348365) (lf 15436021862) (lf 88521223348365) (lf 88521223348365)) (lf 68723839311917) (lf 15973802182) (lf 3408231)) (node (lf 55528357437477) (lf 869299194305052832) (lf 132507192107185) (lf 15436144742)))) (node (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 98531217785703672605851654) (lf 8121147479)) (node (node (lf 9731940489) (lf 12214403126) (lf 9731940489) (lf 9731940489)) (lf 7449600047) (lf 103367511432038939215151174) (lf 3293449)) (node (node (lf 88520954929301) (lf 16107044936) (lf 88520954929301) (lf 88520954929301)) (lf 855785096552431766) (lf 140202833862875) (lf 3211591)) (node (lf 12819112095) (lf 34638576148511) (lf 66527500509225) (lf 3424633))) (node (node (node (lf 581639) (lf 13892812828) (lf 581639) (lf 581639)) (lf 89464347826477860678565896) (lf 1925327) (lf 8389501021)) (node (node (lf 10403111059) (lf 12482936890) (lf 10403111059) (lf 10403111059)) (lf 62125695672361) (lf 48934106505241) (lf 3490073)) (node (node (lf 32437539397651) (lf 17046683727) (lf 32437539397651) (lf 32437539397651)) (lf 106115288719529) (lf 123710025113761) (lf 3244369)) (node (lf 87046200935750735069642768) (lf 140200551866527) (lf 68727060930637) (lf 3441023))) (node (node (node (lf 83572548509830) (lf 11274879016) (lf 83572548509830) (lf 83572548509830)) (lf 129205167038635) (lf 663631) (lf 8523849825)) (node (node (lf 30238247673875) (lf 123158187999296) (lf 30238247673875) (lf 30238247673875)) (lf 106114751733905) (lf 6376104027) (lf 3375401)) (node (node (lf 51129237069845) (lf 15033204832) (lf 51129237069845) (lf 51129237069845)) (lf 104466222637210) (lf 13134568226422340206660) (lf 3211615)) (node (lf 123708011454609) (lf 96716463925156082222497824) (lf 132507192090799) (lf 1105992))) (node (node (node (lf 9961593105864873607174) (lf 13087637548) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 90673421238059478307602444) (lf 1080978823360118928) (lf 3187075)) (node (node (lf 118209782145171) (lf 1597540) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 53332555767837) (lf 3522871)) (node (node (lf 8117288054694580748428) (lf 16107143280) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953559227) (lf 130857387475110) (lf 3309933)) (node (lf 10773348923200854310916) (lf 581699) (lf 132507124990128) (lf 1106040)))) (node (node (node (node (lf 872488965) (lf 131951596797976) (lf 872488965) (lf 872488965)) (lf 127005875364007) (lf 40136939708425) (lf 7986798679)) (node (node (lf 10805715081) (lf 117659958689846) (lf 10805715081) (lf 10805715081)) (lf 16040468655) (lf 122610110881991) (lf 3162383)) (node (node (lf 119307280490633) (lf 688207) (lf 119307280490633) (lf 119307280490633)) (lf 35737953558553) (lf 140202833862815) (lf 3408201)) (node (lf 14966579355) (lf 106115691405487) (lf 7449960547) (lf 3539321))) (node (node (node (lf 1630343) (lf 10469802012) (lf 1630343) (lf 1630343)) (lf 101166882300070) (lf 1053962173398220994) (lf 2089087)) (node (node (lf 46730922074131) (lf 126456320278586) (lf 46730922074131) (lf 46730922074131)) (lf 97318524526761) (lf 53332287332377) (lf 3440925)) (node (node (lf 87421711769747) (lf 15435874388) (lf 87421711769747) (lf 87421711769747)) (lf 12953526425) (lf 1013431976714764448) (lf 3424597)) (node (lf 106113677910169) (lf 9371810785588751548590) (lf 59930162339885) (lf 10470088732))) (node (node (node (lf 24740957921293) (lf 117659019165736) (lf 24740957921293) (lf 24740957921293)) (lf 1053937981860438178) (lf 1712335) (lf 8523817025)) (node (node (lf 47832447000599) (lf 12885884992) (lf 47832447000599) (lf 47832447000599)) (lf 8855234388183685070992) (lf 104576584825608357357961242) (lf 3506473)) (node (node (lf 51131384569877) (lf 15033401440) (lf 51131384569877) (lf 51131384569877)) (lf 1548349) (lf 1892455) (lf 3514795)) (node (lf 6644129827) (lf 106115691389105) (lf 140203773485287) (lf 1106004))) (node (node (node (lf 1302663) (lf 117659287601196) (lf 1302663) (lf 1302663)) (lf 1062952877965025450) (lf 6107619411) (lf 3260675)) (node (node (lf 7896026205551422750854) (lf 983107) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638307581975) (lf 68725718556701) (lf 3522875)) (node (node (lf 8117414157133615890572) (lf 17046683772) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12685107357) (lf 66528037642343) (lf 3309935)) (node (lf 30239724216359) (lf 46734412161093) (lf 974947) (lf 17046757502)))) (node (node (node (node (lf 1409392645) (lf 92369446043676) (lf 1409392645) (lf 1409392645)) (lf 1384489) (lf 99135754527527676485877828) (lf 8523849851)) (node (node (lf 14027071633) (lf 131953610063926) (lf 14027071633) (lf 14027071633)) (lf 12819226791) (lf 118761685827734) (lf 3293455)) (node (node (lf 6789122479188201341064) (lf 819279) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 9371954918371161129118) (lf 3162443)) (node (lf 8191210140627843104918) (lf 106115691372703) (lf 16040943787) (lf 3391869))) (node (node (node (lf 40134925950981) (lf 10469998620) (lf 40134925950981) (lf 40134925950981)) (lf 1400875) (lf 7315497029) (lf 140203773386943)) (node (node (lf 46730922074117) (lf 139650460008506) (lf 46730922074117) (lf 46730922074117)) (lf 132503030849705) (lf 66526963769417) (lf 3391779)) (node (node (lf 102815008776339) (lf 17046683732) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 6913040483) (lf 3359063)) (node (lf 106113677893785) (lf 9371806279240076607646) (lf 132507057627309) (lf 11543830572))) (node (node (node (lf 9887797121270329483268) (lf 131952670539816) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 59926672416811) (lf 1712209) (lf 8389599297)) (node (node (lf 84023517546408279781031942) (lf 1597512) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405347) (lf 122060556427418) (lf 3522861)) (node (node (lf 88521223397525) (lf 983140) (lf 88521223397525) (lf 88521223397525)) (lf 33539064438813) (lf 108203214782563847118798886) (lf 3457381)) (node (lf 24741763391523) (lf 106115557105825) (lf 1974385) (lf 15033491552))) (node (node (node (lf 927837191354318982) (lf 131952938975276) (lf 927837191354318982) (lf 927837191354318982)) (lf 1062952877965025420) (lf 46734814781461) (lf 3482023)) (node (node (lf 18143619751945) (lf 17046683715) (lf 18143619751945) (lf 18143619751945)) (lf 93696104703966975552176150) (lf 123160135155916) (lf 3375425)) (node (lf 6375612447) (lf 106115557073053) (lf 66528037642341) (lf 3359091)) (node (lf 56628540137507) (lf 55530236715013) (lf 1007699) (lf 100065759117336))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201137176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774371) (lf 1630279) (lf 13651140118577370775602)) (node (node (lf 3288473609) (lf 105565330604086) (lf 3288473609) (lf 3288473609)) (lf 3154468903) (lf 12544200348022960848916) (lf 3383707)) (node (node (lf 84628054252196339615170568) (lf 15033172040) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 104465954168998) (lf 105784551419033653416149022) (lf 3178821)) (node (lf 6375858207) (lf 35738356244527) (lf 57731139051561) (lf 3252619))) (node (node (node (lf 73735) (lf 10469531676) (lf 73735) (lf 73735)) (lf 89464347826477860678582308) (lf 1695949) (lf 8255266875)) (node (node (lf 82814444134824463330082835) (lf 13087752250) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 26941189365801) (lf 48934106603545) (lf 3277079)) (node (node (lf 7969822190145161560200) (lf 1695864) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953526455) (lf 123710025212065) (lf 3440973)) (node (lf 35736342732825) (lf 105015911309471) (lf 68726792478765) (lf 3539325))) (node (node (node (lf 79790579942186610048679940) (lf 105564391079976) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 96218878664867) (lf 15906611405) (lf 140203706269886)) (node (node (lf 10537345173) (lf 13893107776) (lf 10537345173) (lf 10537345173)) (lf 106114751766673) (lf 15034163414) (lf 3227943)) (node (node (lf 1286173) (lf 14362280022) (lf 1286173) (lf 1286173)) (lf 94905178115550791936065562) (lf 59930430972003) (lf 3359067)) (node (lf 106113677861009) (lf 4362575929) (lf 110621361578709332567638062) (lf 1105987))) (node (node (node (lf 112160656195725) (lf 102266124582956) (lf 112160656195725) (lf 112160656195725)) (lf 90673421238059478307651620) (lf 132505178579089) (lf 8121098305)) (node (node (lf 118208171548823) (lf 15033172035) (lf 118208171548823) (lf 118208171548823)) (lf 1515669) (lf 68725718605853) (lf 3424567)) (node (node (lf 121506840682645) (lf 15436054630) (lf 121506840682645) (lf 121506840682645)) (lf 68723839311901) (lf 15973802150) (lf 3457383)) (node (lf 55528088969221) (lf 869299194036617376) (lf 132507191877809) (lf 16107044871)))) (node (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (lf 100617059360931) (lf 98531217821735768159698950) (lf 8121147447)) (node (node (lf 10805715085) (lf 12214460470) (lf 10805715085) (lf 10805715085)) (lf 11879702699) (lf 103367511432038939215151126) (lf 3326217)) (node (node (lf 88520954929289) (lf 983112) (lf 88520954929289) (lf 88520954929289)) (lf 104465886920854) (lf 123710025195679) (lf 3227975)) (node (lf 14966595743) (lf 69823216705591) (lf 1925227) (lf 3449251))) (node (node (node (lf 1122439) (lf 10469670940) (lf 1122439) (lf 1122439)) (lf 97318121824393) (lf 1794243) (lf 8389500989)) (node (node (lf 84672462880915) (lf 117660227125306) (lf 84672462880915) (lf 84672462880915)) (lf 35737416572945) (lf 66526426882073) (lf 3522841)) (node (node (lf 50031738724379) (lf 14362001492) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719513) (lf 123709890961617) (lf 3342673)) (node (lf 87046201075363972919820304) (lf 140200551833775) (lf 68727060930605) (lf 10200743943))) (node (node (node (lf 92368641532038) (lf 11274936360) (lf 92368641532038) (lf 92368641532038)) (lf 102816082649251) (lf 647239) (lf 8523849793)) (node (node (lf 47830433718291) (lf 12885721152) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607913) (lf 6241869851) (lf 3408169)) (node (node (lf 18143888187405) (lf 126458870415456) (lf 18143888187405) (lf 18143888187405)) (lf 855787295844155546) (lf 13134568226422340206628) (lf 3244383)) (node (lf 1335331) (lf 106115691421881) (lf 140203907735783) (lf 1105999))) (node (node (node (lf 1187975) (lf 11543314476) (lf 1187975) (lf 1187975)) (lf 97318390292621) (lf 5839167571) (lf 3195139)) (node (node (lf 118209782210711) (lf 15435874371) (lf 118209782210711) (lf 118209782210711)) (lf 31339772698647) (lf 68725987057693) (lf 3359035)) (node (node (lf 8117414157133615939732) (lf 139654083887216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187757) (lf 66527500755045) (lf 3162479)) (node (lf 1368103) (lf 680003) (lf 1085498367919390896) (lf 1015815)))) (node (node (node (node (lf 1409359877) (lf 10201530392) (lf 1409359877) (lf 1409359877)) (lf 6715398561535624495238) (lf 44535120453641) (lf 7986798647)) (node (node (lf 11879456905) (lf 123157516910646) (lf 11879456905) (lf 11879456905)) (lf 11745452199) (lf 122060287959238) (lf 3211535)) (node (node (lf 119309428007061) (lf 1695828) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023607) (lf 140202699612375) (lf 3457353)) (node (lf 12819095703) (lf 106115691405471) (lf 7181459499) (lf 3187075))) (node (node (node (lf 1122313) (lf 126454307012636) (lf 1122313) (lf 1122313)) (lf 101166412513416) (lf 1679437) (lf 8523735135)) (node (node (lf 46731190509587) (lf 131953878499386) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783085) (lf 66526426865737) (lf 3522845)) (node (node (lf 102815008792731) (lf 16107044948) (lf 102815008792731) (lf 102815008792731)) (lf 12416524441) (lf 1013431976714698912) (lf 3473749)) (node (lf 123705863954585) (lf 9371810785588751548574) (lf 68726792233005) (lf 11274616839))) (node (node (node (lf 24740957888517) (lf 123156577386536) (lf 24740957888517) (lf 24740957888517)) (lf 1053944579064430763) (lf 1695943) (lf 8523751521)) (node (node (lf 47832446984211) (lf 12885917760) (lf 47832446984211) (lf 47832446984211)) (lf 8855301943827497320592) (lf 14967087323) (lf 3522857)) (node (node (lf 85837127663781805736280084) (lf 139653010145376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026797) (lf 57731273252903) (lf 3375461)) (node (lf 87650737709102135901454371) (lf 106115691389089) (lf 140203773485231) (lf 14362001415))) (node (node (node (lf 1433735) (lf 123156845821996) (lf 1433735) (lf 1433735)) (lf 1062946280693907596) (lf 5839151123) (lf 3326211)) (node (node (lf 1253401) (lf 1597560) (lf 1253401) (lf 1253401)) (lf 93694038668630720082395158) (lf 68725718491165) (lf 3244349)) (node (lf 1302559) (lf 103916399599773) (lf 66527500755017) (lf 3342703)) (node (lf 56628003282983) (lf 55530505183301) (lf 974931) (lf 85772107743256)))) (node (node (node (node (lf 2483200005) (lf 94568469331996) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 99135754527523827993837576) (lf 8389615723)) (node (node (lf 14027202705) (lf 12214796342) (lf 14027202705) (lf 14027202705)) (lf 16040452263) (lf 122060220711062) (lf 3326223)) (node (node (lf 7969714099905612644488) (lf 15435874383) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953443865) (lf 9371950412022486253726) (lf 3195211)) (node (lf 1318945) (lf 140200686117047) (lf 130857723322538) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 139648446742556) (lf 22541666230281) (lf 22541666230281)) (lf 32438747504683) (lf 7315628109) (lf 17114710238)) (node (node (lf 46731190509573) (lf 12885450816) (lf 46731190509573) (lf 46731190509573)) (lf 132504104607919) (lf 53332287234073) (lf 3522851)) (node (node (lf 120409073868947) (lf 123159664394326) (lf 120409073868947) (lf 120409073868947)) (lf 94902964506261946789871642) (lf 7181475939) (lf 3408215)) (node (lf 123705863938201) (lf 1581121) (lf 131957302051020) (lf 12214919222))) (node (node (node (lf 95118293082253) (lf 11275272232) (lf 95118293082253) (lf 95118293082253)) (lf 59926403964965) (lf 53331750395977) (lf 8389533793)) (node (node (lf 87421443301523) (lf 1597519) (lf 87421443301523) (lf 87421443301523)) (lf 3691405331) (lf 1810525) (lf 3178801)) (node (node (lf 88521223397517) (lf 1015908) (lf 88521223397517) (lf 88521223397517)) (lf 68723570860077) (lf 108203214755541699262988326) (lf 3506533)) (node (lf 55528088969251) (lf 7121298999747529801888) (lf 62129856946257) (lf 819207))) (node (node (node (lf 1187857) (lf 11543707692) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 51132995510293) (lf 3490053)) (node (node (lf 31337759285257) (lf 17047249022) (lf 31337759285257) (lf 31337759285257)) (lf 93696104730989123407757334) (lf 123160135155868) (lf 3408193)) (node (lf 2080595991) (lf 12684992669) (lf 62129454227529) (lf 3391859)) (node (lf 56628540203047) (lf 55531042086981) (lf 1007667) (lf 102264782405656))))) (node (node (node (node (node (lf 1204359) (lf 10201194520) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 56630687899719) (lf 8523817079)) (node (node (lf 5435957257) (lf 12214362166) (lf 5435957257) (lf 5435957257)) (lf 4228243495) (lf 12544200349672429617172) (lf 3178761)) (node (node (lf 84628054252200188107210760) (lf 819272) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 104465954168982) (lf 105785658228184424664121374) (lf 3227973)) (node (lf 10805829787) (lf 35738356244511) (lf 66528037642313) (lf 3375481))) (node (node (node (lf 188423) (lf 13087506460) (lf 188423) (lf 188423)) (lf 89464347826474012186542088) (lf 1794253) (lf 8255135803)) (node (node (lf 10134659219) (lf 12482838586) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 66526963769431) (lf 3375385)) (node (node (lf 1269787) (lf 1015887) (lf 1269787) (lf 1269787)) (lf 12416639145) (lf 123710025179345) (lf 3178833)) (node (lf 53328528777241) (lf 140200551866551) (lf 68727060930661) (lf 3383707))) (node (node (node (lf 79791760605864921497911300) (lf 11274838056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102816082665643) (lf 14832738445) (lf 8523849849)) (node (node (lf 85772108734610) (lf 12885590080) (lf 85772108734610) (lf 85772108734610)) (lf 132504104607917) (lf 14564376728) (lf 3309863)) (node (node (lf 18143888236557) (lf 14362312790) (lf 18143888236557) (lf 18143888236557)) (lf 105015911211163) (lf 55531981545509) (lf 3490139)) (node (lf 123705863905425) (lf 4362575905) (lf 132507192090855) (lf 1597575))) (node (node (node (lf 112161729937549) (lf 105564659515436) (lf 112161729937549) (lf 112161729937549)) (lf 90673421238059478307651596) (lf 132506252353681) (lf 8120967233)) (node (node (lf 118209782161559) (lf 15033983072) (lf 118209782161559) (lf 118209782161559)) (lf 1548437) (lf 53332555767885) (lf 3473719)) (node (node (lf 121506572181645) (lf 139653412798566) (lf 121506572181645) (lf 121506572181645)) (lf 68723570745373) (lf 130857387475110) (lf 3506535)) (node (lf 55528357404677) (lf 869298094524989600) (lf 132507057660081) (lf 16107233392)))) (node (node (node (node (lf 1597603) (lf 10201366552) (lf 1597603) (lf 1597603)) (lf 127005338427555) (lf 963883583311200390) (lf 8523800679)) (node (node (lf 11879456909) (lf 13893025846) (lf 11879456909) (lf 11879456909)) (lf 11879702695) (lf 103367511405016791359471638) (lf 3178765)) (node (node (lf 119307280507017) (lf 1015880) (lf 119307280507017) (lf 119307280507017)) (lf 1515577) (lf 140202833862871) (lf 3342663)) (node (lf 10671579287) (lf 96114251527134608856825886) (lf 7449976939) (lf 3473785))) (node (node (node (lf 1237127) (lf 117658213859356) (lf 1237127) (lf 1237127)) (lf 101716168335497) (lf 1925315) (lf 68726792364093)) (node (node (lf 1220629) (lf 123157785346106) (lf 1220629) (lf 1220629)) (lf 91882494582086001678942224) (lf 53332287332425) (lf 3277083)) (node (node (lf 10404224882845128286226) (lf 15033172052) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107875993) (lf 123709890896033) (lf 3375445)) (node (lf 106113677910173) (lf 140200551833759) (lf 68726792429645) (lf 10201653272))) (node (node (node (lf 92369178402950) (lf 13892911144) (lf 92369178402950) (lf 92369178402950)) (lf 129205167055019) (lf 778319) (lf 8523817073)) (node (node (lf 30238650343447) (lf 126456722931776) (lf 30238650343447) (lf 30238650343447)) (lf 132503030800529) (lf 6376087635) (lf 3424553)) (node (node (lf 51129505521685) (lf 131956428636256) (lf 51129505521685) (lf 51129505521685)) (lf 103366643761306) (lf 13134550210374361710628) (lf 3277151)) (node (lf 2617548835) (lf 106115691421873) (lf 132507192058031) (lf 1695879))) (node (node (node (lf 1302673) (lf 13892943916) (lf 1302673) (lf 1302673)) (lf 130303739125901) (lf 6107603027) (lf 3227907)) (node (node (lf 6715326495144419672198) (lf 15436636262) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638307680279) (lf 68725718556749) (lf 3391803)) (node (node (lf 8117414157133615939724) (lf 1015928) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187741) (lf 57731273498697) (lf 3244399)) (node (lf 30239321546787) (lf 811075) (lf 132507124760752) (lf 1106044)))) (node (node (node (node (lf 2483101701) (lf 10201563160) (lf 2483101701) (lf 2483101701)) (lf 8486285992611741450374) (lf 57729259986953) (lf 7986667575)) (node (node (lf 14026940553) (lf 12214632502) (lf 14026940553) (lf 14026940553)) (lf 12819226795) (lf 999917878962077846) (lf 3244303)) (node (node (lf 119307817394313) (lf 14362001487) (lf 119307817394313) (lf 119307817394313)) (lf 31339772715033) (lf 140202699612319) (lf 3490121)) (node (lf 14966579351) (lf 140200686117051) (lf 16040960235) (lf 3219847))) (node (node (node (lf 22541666164741) (lf 131951865233436) (lf 22541666164741) (lf 22541666164741)) (lf 828759099802173576) (lf 7315529805) (lf 69826438225983)) (node (node (lf 15944596496389) (lf 12483231802) (lf 15944596496389) (lf 15944596496389)) (lf 132503030849709) (lf 48933972287513) (lf 3178785)) (node (node (lf 102814874558611) (lf 983124) (lf 102814874558611) (lf 102814874558611)) (lf 106115288604825) (lf 1013431976446263456) (lf 3490133)) (node (lf 123708011454623) (lf 9371810785588751483038) (lf 110016382146554406048989228) (lf 11275395112))) (node (node (node (lf 42334217805837) (lf 11275108392) (lf 42334217805837) (lf 42334217805837)) (lf 1053944579064422562) (lf 1827023) (lf 8389599345)) (node (node (lf 47832447049751) (lf 139650862661696) (lf 47832447049751) (lf 47832447049751)) (lf 8855301943827497287824) (lf 14832853147) (lf 3309867)) (node (node (lf 85837127663780156267462668) (lf 15435874404) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 35738222026781) (lf 56631493189671) (lf 3391845)) (node (lf 11476983971) (lf 106115557171377) (lf 140203773452463) (lf 14362402902))) (node (node (node (lf 1433759) (lf 11543543852) (lf 1433759) (lf 1433759)) (lf 8707709976289488486540) (lf 51132995625029) (lf 3350935)) (node (node (lf 18143619768341) (lf 1015875) (lf 18143619768341) (lf 18143619768341)) (lf 93696104730989123407855654) (lf 123709890977949) (lf 3211583)) (node (lf 2214846487) (lf 12953559213) (lf 66527500754985) (lf 3457393)) (node (lf 56628540153895) (lf 55531042054213) (lf 974899) (lf 92369177608216)))) (node (node (node (node (lf 4630683653) (lf 100066027552796) (lf 4630683653) (lf 4630683653)) (lf 57727112241161) (lf 99135754527527676485877768) (lf 8389615707)) (node (node (lf 7674638256168252833928) (lf 12214829110) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 1777753) (lf 3358995)) (node (node (lf 7969822190145161576596) (lf 16107044943) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023593) (lf 1843297) (lf 3244363)) (node (lf 18144022470681) (lf 140200686117039) (lf 1941613) (lf 3441021))) (node (node (node (lf 40133852274697) (lf 94569274638376) (lf 40133852274697) (lf 40133852274697)) (lf 32438613270563) (lf 100344827939109294114897932) (lf 17114710206)) (node (node (lf 86321931657363) (lf 13087801408) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766697) (lf 66526963769369) (lf 3178789)) (node (node (lf 981871590655615122) (lf 14362116182) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124558541550665770) (lf 6778806307) (lf 3473751)) (node (lf 106113677893777) (lf 4362592317) (lf 130307833036972) (lf 12483354682))) (node (node (node (lf 112710479126669) (lf 11275305000) (lf 112710479126669) (lf 112710479126669)) (lf 59927477723173) (lf 53331750363153) (lf 8389533761)) (node (node (lf 100615582834835) (lf 688195) (lf 100615582834835) (lf 100615582834835)) (lf 3959840803) (lf 53332555817045) (lf 3309873)) (node (node (lf 121506572230805) (lf 17046683748) (lf 121506572230805) (lf 121506572230805)) (lf 68723570860061) (lf 108203214782563847118569510) (lf 3539301)) (node (lf 55528357404707) (lf 869299194305118384) (lf 111225344864161882050265136) (lf 1106020))) (node (node (node (lf 3288473613) (lf 11543740460) (lf 3288473613) (lf 3288473613)) (lf 3288719399) (lf 12544200349672429731908) (lf 3514795)) (node (node (lf 48930482233353) (lf 647240) (lf 48930482233353) (lf 48930482233353)) (lf 93696104730988573316399126) (lf 121510666272924) (lf 3440961)) (node (lf 6375596059) (lf 864795044787617948) (lf 62129454227497) (lf 3424627)) (node (lf 88858040197222780681601030) (lf 55531042021381) (lf 811091) (lf 105563317338136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25d62bd856d12c1 0x25d44ab857312b1 0x24b4253892e8ae7 0x123430182f892eb) (w 0x25e61fb847e92ef 0x6c60e081b100f5 0xabc34987950db9 0x1b8417c42af80d6)) (q (w 0x25ee3ce87888dbb 0x196c460497d8f36 0x1433b867492ff 0x119c16785ee8ceb) (w 0x119c0e585369303 0x19bc3c2871e9307 0x1cc24c2c0050846 0x1a0c38049878f3a))) (q (q (w 0x26263bc875a8e03 0x19be00286710cdd 0x55402d812b0d22 0x1e5c34a405b82b2) (w 0x19c6002806b0cda 0x55402a812b0252 0x25c2f8469182b2 0x1b824c5c2cf0472)) (q (w 0x1e9c3b0498d8f4e 0x156c4c7c7550ec3 0x14ec0f181f70a9a 0x24c11c49918c2a) (w 0x265602482389327 0x1e1a4cbc33107bd 0x119c29a4999931a 0x1e6e3ce879a9337)))) (q (q (q (w 0x17c233fc67f0e6d 0x12411b47378b3e 0xb344ca807a933b 0x14d24cfc3370742) (w 0x72c03d49a189ee 0x71403d49a3836e 0x19dc34e49a58366 0x1a76387867780d6)) (q (w 0x1c3e16681b307c9 0x269619989a507c9 0x1aa24d3c77b0c09 0xd8c46049a98f3a) (w 0x26b625689029357 0x26be27c84f70865 0x15a24d8c1f70ab5 0x1e3437245698416))) (q (q (w 0x26ce3b087868dcb 0x1baa3c5c78d0f15 0x1e5c38e46eb8d06 0x26d603584230d2a) (w 0x1b8637087a70d4d 0x17ba4dbc193027d 0xcd442e49b9859a 0xccc19a88449377)) (q (w 0x21140e48854937b 0x22943df8010937f 0x1d663c687589383 0x245403d46d98db2) (w 0x11b430249c38fa6 0x23864708010938b 0x120c4e3c9870f11 0x272e3c486189393))))) (q (q (q (q (w 0x273643382cd10f5 0x273415f82c311a1 0x273e1988230939b 0x11b424149d1857e) (w 0x15424eac4a313a7 0x1b662d8826b0db2 0x275e1b3835b1171 0x1ea4ecc79d0ead)) (q (w 0x25ec3ab49db8572 0x1ad634186b492f7 0x277615c8207046d 0x1ea4efc3990605) (w 0xa4614889e18316 0x1cd24efc20713bd 0x1ea4f1c75b0ef2 0xe7431f49e5872a))) (q (q (w 0x14ec2b6854e93cf 0x27ae101830893d3 0x1e824f6c2bf0471 0x1e3435947a18ef2) (w 0x263c2ae46b38e66 0x27be33d878e931f 0xc1a4f8c5d100f5 0xb0c11c49f3875e)) (q (w 0x27de14b807a93eb 0x1ea4fcc24904e5 0xe4418349fb840e 0xe7c1d0807a93fb) (w 0x28061d3830693ff 0x1ea501c66112dd 0x62c4fb4a058566 0x61c4fbc34b069e)))) (q (q (q (w 0x27961c989e4940f 0x1902504c249069d 0xeac03d4a0b8a1e 0xd8c43a4a0d8752) (w 0xd5445c4a0f92a6 0xe8e1d183489423 0x108a509c3710695 0xcc44f6471d8e3a)) (q (w 0xe8e12383a293db 0x285609a83a50695 0xbe250bc3a300f6 0x1cca50cc611071a) (w 0x286e3cf87338f1a 0x287614e8293046d 0x106a50fc623067d 0x1232043c41d010e))) (q (q (w 0x164c2a54a2188da 0x14ec2a6458f8b1e 0x288e25d88288b27 0x19ae335871b0845) (w 0x1c6e04c829300f5 0x1ea512c6571075 0x19042e883a11306 0x127c41587b30c7a)) (q (w 0x208c32d883a9057 0x20da415c82b1307 0x20ae287882b144a 0x20ae4158a231061) (w 0x288e16882bd00f5 0x20ac41784a91051 0x191c41d482b8c32 0x20ae415883d144f)))))) (q (q (q (q (q (w 0x18f2514c65b1045 0x289428788370b9a 0x182441a8607107a 0x20ae415860b105e) (w 0x20ac41886591075 0x289610585649057 0x1e6215dc2bb00f5 0x142c31e4a2b931a)) (q (w 0x28be071807a945b 0x190a518c5c70ac5 0x288c1d08a338a26 0x18f251ac5cd0bde) (w 0x16044194a378a1e 0xf92415c82b1052 0x28e60e282cb066e 0x1cea51dc3910695))) (q (q (w 0x15e4113473b8f4e 0x7dc1124a3d83ee 0x7dc17b4a3f8ae2 0x39c1844a418c2a) (w 0x18c42fc854c9487 0x291e32d8972948b 0x1e44355c7530d55 0x75c12b4a498206)) (q (w 0xe2417b4a4b852a 0x18c13d4a4d83e6 0x29461fb8910949f 0xc12529c1e10455) (w 0x4341184a558406 0x295e16685f0821b 0x12d452cc5750c31 0x18c0b94a5b8c12)))) (q (q (q (w 0x297e304896694bb 0x12dc530c0430211 0x29960d38a6094c7 0x121a533c0e7060d) (w 0xfdc4e94a6987ee 0x29a62578a6893a7 0x29ae2a785ff0905 0x126a536c4eb14d1)) (q (w 0x1e9c3bd4a6f81ce 0x184c24189c50e5e 0x152a3bdc53b08da 0x276436649c58a76) (w 0x26a64d4873094e3 0x1cc6398875714d5 0x228238fc71f0845 0x3ac18447578c1a))) (q (q (w 0x153c4f1848294e7 0x1e2430c85f30bea 0x299233cc7310cf2 0x1e3436747318172) (w 0x18644e384808d9f 0x29de305846d14eb 0x1862146c28d04a9 0x266430c4a798f0e)) (q (w 0x29f607080ac94f7 0x1b4233dc67b0da1 0x34c36e46d193de 0x50a342c6850c2e) (w 0x14ec2ac46dd8326 0x1a5634a806a93df 0x1ab253fc4c11221 0x12f453246838d06))))) (q (q (q (q (w 0x1ab63d0875a897b 0x1d6e16282b500f5 0xbe23d0c4070ab9 0x1202532c0d30c2e) (w 0x1202540c6311436 0xfdc4e24a838c06 0x2a160f68308938b 0x2a1e06780cb0ce1)) (q (w 0xba2544c5fb0901 0xa6c4f04a8b86f2 0x15324f0c309060e 0x14ec2b88a3f14e2) (w 0x1c8e3918422951b 0x277a547c33105d1 0x17342b149df8656 0x271e4e3847e9523))) (q (q (w 0x123a549c0cb0209 0x1e143834a958192 0x1e5433480048e0f 0x2a5e12481d88cd3) (w 0x94a54cc24904e1 0x1efc03d4a9b8b36 0x140421384fc953b 0x14062e6856489fb)) (q (w 0x16b62d885ad12b1 0x27a54fc46d091d 0xebc03d4aa18092 0xb2c4ed4aa3875a) (w 0x1edc2c587ca93b7 0x212c2bb8908954b 0x162c2ba8858954f 0x288c2f64aa7954e)))) (q (q (q (w 0x1ea554c5230a26 0x297a555c39b0732 0x81c1824a5f8c0e 0x2abe06f811a955b) (w 0xc1c18280e313f5 0x2ac62368a8093f7 0xcfa559c46d0901 0x11ec2a74ab58482)) (q (w 0x32417d4ab78bfe 0x2aee19b83e69573 0x2af62e485b90bd9 0x208255fc14509fd) (w 0xf8a452c8a5135e 0x2b061b689af872e 0x224a561c5bb0bd9 0xd2a562c60b0c1a))) (q (q (w 0x128c49e4ac789ae 0x12e44064ac98962 0x181c3ab4acb8962 0x1a663b886988eaf) (w 0xeea566c5d30c7d 0x1ada567c07100de 0x2412568c6930f2a 0x1aa569c4b50962)) (q (w 0x17342f54ad195a2 0x2b5e0f6823695ab 0xdbc51181350695 0x2adc23f4ad9872e) (w 0x18644be863095b7 0x2b7609f834a92fb 0x26be1b78ad9135d 0x17b256cc5810c31))))))) (q (q (q (q (q (q (w 0x27fc56fc2d108ce 0x17b2554caa90c86 0x18fa570c441088a 0x92c1a44ae38b92) (w 0x2a764548a9c95cb 0x25b2573c0e7092d 0xc32574c6570c8e 0xc1a575c02f0062)) (q (w 0x12e44054aed81da 0x111c0344aef8946 0x1dc1d94af19542 0x9241a443b3876a) (w 0xb2415b807a876b 0x269e3d389a6856f 0x14d4579c5e50c85 0x162c30c4af58a26))) (q (q (w 0x2be6075830695ef 0x1bb2148c0990521 0x1c0c37946ed8f4e 0x1e3c4c485508de7) (w 0x2bf62e0855a95f7 0x16262c1858912b1 0x107257fc1f7044d 0x19b40024b0187ee)) (q (w 0x2c0e06982fa8cdb 0x123234cc69900d5 0xf92582c46d01a6 0x15d44534b07873a) (w 0x14ec2ad4b099166 0x2a6e14c8a9a9617 0x1042027c02d009d 0x11642ec441187e2)))) (q (q (q (w 0x103e1f8840e8bb3 0x146a28ec4570a39 0x2b244ba445788ae 0x85601882148a37) (w 0x86210bc031042d 0xbc07742198062 0x3ce01780f281df 0x11a2078c02f01e1)) (q (w 0x114c235446988a6 0x12e016804a88d7 0x1c6a026c02d0099 0x9c06c471b88b2) (w 0x36e01380da81b3 0x1022230c44b08c1 0xac20544098056 0x1036015840c8817))) (q (q (w 0x11a022c0250089 0xfa42004047804a 0x141e22785068803 0x100a282c44f0a09) (w 0x11442e2440387d2 0x7fe01481fe8b8b 0x28624bac32b13b9 0x15b42c949dd85b2)) (q (w 0x229645488a48b27 0x2c12387c3370e1d 0x15c44c84a19894a 0x1e603c8a069323) (w 0x1cc2503c4a314ed 0x9c5434731895e 0x27ee19789fa94ef 0x12348c35b0d21))))) (q (q (q (q (w 0x19f401040058ce6 0x8634080208ce7 0x1aa33ec69700d5 0x1a6c03546818d26) (w 0x1a4e34f80a480d7 0x752052c6a10149 0x1ae40ea46978d76 0x75635e81d48d37)) (q (w 0x10fa211c7210845 0x1d1c269443f8e4a 0x134e3a284d28d3f 0x1812350c77d0c09) (w 0x1e0c30246b98efe 0x18163c086048d77 0x1a6a349c7a70d25 0x1e9c269469b8f4e))) (q (q (w 0x1af63bc871489a7 0x1dda38ac7790ec9 0x1d4c38b47218ef2 0x1c963a987408e2f) (w 0x1a7a339c7530ce5 0x1e74377469f8ea6 0x1a5e3ce86968ddf 0x1ae2350c79d0d41)) (q (w 0x1c0c36d46b98f1a 0x1b5638186d48db7 0x292010c7030041 0x1c0c0ea40a58e06) (w 0x1c0e3ca874883ab 0x1a023a0c7950ed9 0x1e5c33646818f2a 0x1c763cb871c8cdb)))) (q (q (q (w 0x1b02386c7850e19 0x1e1436246c18f0a 0x163b880048d8b 0x1aa345c7510d15) (w 0x1d44211406b8ea2 0x1a3637c868c8847 0x42364c6f90d91 0xfc4008442f885e)) (q (w 0x10b6216801087e3 0x4237cc8dd0021 0x21ac008474591b6 0x1d2642480108e8f) (w 0x423a8c8fd0021 0x209c008475391d6 0x1db647780108ecb 0x423b8c8e30021))) (q (q (w 0x22240084777917e 0x1df647a80108ef3 0x423bfc8030021 0x239c008478191f2) (w 0x3600684328023 0x10ca007c00f0865 0xfac20444338f8e 0x102e1f5840a8813)) (q (w 0x1022206c3eb0819 0x11342054409889a 0x1036226840c8817 0x103a208c4550821) (w 0xcc1f8440f88aa 0x11563e686f887e3 0x1d12219c7cf0865 0x1eec3a346f98f96)))))) (q (q (q (q (q (w 0x1d1e3db87488e8b 0x1d4a3a4c7f30ea1 0x1ecc3b247518fbe 0x1d963f1876c8ea7) (w 0x23823b6c7d70ee1 0x1f0c3bb47718fa6 0x1de63de87788eef 0x1dfa3bec7eb0ef9)) (q (w 0x1fbc3c0477f8f5e 0x463ed80108f03 0x1e23c1c6171431 0xdd450b407980e6) (w 0x1e361cf899e8f0b 0x1dc23cac00d0eed 0x4f42164797801a 0x1ec09a834c827b))) (q (q (w 0xdb415a82c513ca 0x1e9e1d383488f3b 0xe9609a83a50699 0x181c52f82110e91) (w 0x12a4260880a8f67 0x1f1c4d688048f8f 0x1f3e53f88188f8f 0x1f4e3bf84ad0ed9)) (q (w 0xf8a401cae50019 0x38c1834827858e 0xdb419683dd0eb6 0x8bc08f48498722) (w 0x119c2f8422f823a 0x2226233853890d7 0x22fe1ba805d04e1 0x236e0c780ab01e5)))) (q (q (q (w 0x23764a5858310a9 0x8aa470c61105ed 0x1bc16948e383c6 0x113434e840c91cf) (w 0x7bc0ed82268d3b 0x23be1fc848691d7 0x19c247ac1ef14ed 0x343be48f9847a)) (q (w 0x140c32048fd801e 0x29943c18381133f 0x23d60f988f4935b 0xbda3cbc00f0f2d) (w 0xb6418b89dd11ea 0x1d1250bc38d0c22 0x50a50cc00d001e 0x297e0b9816f0186))) (q (q (w 0x1df253fc5851601 0x2bc1744a878186 0x231400787949593 0x2c0623884808f2b) (w 0x2c16154805304d5 0x1a4e23880cb0d25 0x89a4c8c5c11321 0x150c34d4b0d806e)) (q (w 0xf453b4b0f847e 0x2c4618b81090206 0x2c4e2c283f714d5 0x15c458ac53b0ab9) (w 0x102a58bc61503ee 0x1ada58cc67d0e1a 0x5ec0d685070e06 0x40c3c184cb007a))))) (q (q (q (q (w 0x1aac3928481020a 0xc5c37186e9130e 0x1ade069846d094a 0x1a9a381c987090d) (w 0x343bc4b1b8e76 0x3c23bcc88f001e 0x78c2a64b1d814e 0x1aa44c38a68963f)) (q (w 0x2c8e3af854e9643 0x153c592c9d90e25 0x2c843984b27883a 0x1cb2398c0b909d6) (w 0x412590c4610cea 0x2c4a594c027004a 0x3241864b2b896e 0x19ac3474b2d83da))) (q (q (w 0x9ac13280590482 0x1a3e095834480b3 0x2cbe03b806f05ad 0x2cc623784df0901) (w 0x1d1a599c39b1445 0x1d1e427800f001a 0x213e24183ff0cd9 0x2cd61f683ef134d)) (q (w 0x12020d6cad10359 0x120a265c46f0996 0x134a59bc3ed07d2 0x11bc09684e30996) (w 0x120421c848289a7 0x121a59dc71d1673 0x150c2ae4b3d8876 0x2cd416c8886967f)))) (q (q (q (w 0x2cd60218226910f 0x8a25a0c0c30efd 0x20125a1c225002e 0x7742a64b45896a) (w 0x12340648306968f 0x2d2e3058a209693 0x2d3601e81a30211 0x8aa5a7c4630a69)) (q (w 0x24543cb4b518552 0x245626089008f2f 0x24a4007800d0f01 0xc941ce830496a7) (w 0x2d5e1c582f896ab 0x2d6611581cf0451 0x8aa5adc58b121d 0x14d25aec03703ca))) (q (q (w 0xc941f04b5f8a1e 0x23d417c4b61873a 0x7bc1124b6385ee 0x2bd45114b6583b6) (w 0xdc5294af587c6 0xf82529cb650cde 0x2cce19283e71666 0x11fa5a3c53f168d)) (q (w 0x425b3c3ed07d2 0x20725b4c8310186 0xc1a5b5c37906ee 0x11bc23f4b6d873a) (w 0x16dc211876a96df 0xac636f82b08b6f 0x29aa36fc2d91481 0x27644c383ff03ca)))))))) (q (q (q (q (q (q (q (w 0x324202849c8ed7 0x1c7c29f866e96e3 0x2dd62e4863c96e7 0x2d5a5bbc5ff0ab9) (w 0x29325abc2d9019e 0x14f42a54a4d85b2 0x2dee0bb810496f3 0x8925bec3f71115)) (q (w 0x1a825bfc2890506 0x1dc25c0c2df0a7e 0xb144ff4b838186 0x2c7a162c3e107ce) (w 0x1ccc23f4b858a7a 0x1ccc2434b878f3e 0x162c4834b898f3e 0xe2433e4b8b8b06))) (q (q (w 0x67c0aa4b8d8716 0x12945594b8f8252 0x2e4635e87349567 0x2e4e43a837b1061) (w 0xb125cac7250dd1 0x17fc23f42c586ee 0xfdc2c28b978a96 0x124e24986429733)) (q (w 0xf9a5cdc5b1163d 0x29da5cec2c706ee 0xbec11481e10552 0x18540fb8a3d11d6) (w 0x124a5cfc0430af2 0xf8a249ca910b9a 0x15625d0c2c706f6 0x175431f4ba38b82)))) (q (q (q (w 0x2e7e18b8b9e8bab 0x2b0a571c3a715c5 0xbf2232c2c908ca 0x2b0e06984ad14f6) (w 0x2e9616d82dd0cd9 0x2e9e06880cd0ce1 0x2ea623984751309 0x2e125d5c3290611)) (q (w 0x84c5174b858b46 0xcb45558305060e 0xdc05b8108945f 0x2ebe38a86e6975b) (w 0x25725d8c18901dd 0xb3c15d4bb38e62 0x2ed60eb82528577 0x2e565328b950f05))) (q (q (w 0x2ed25dbc1370695 0x278c2a84bb5852a 0x2ee61fb858514d2 0x1574336870b0811) (w 0x2eee2fa846d08e2 0x2ef614d829d0c7d 0x140c086a501b1 0x4fa5dfc2fb05ee)) (q (w 0x2f061a8834906de 0x2f0e4418621113d 0xf2a5d1cba30c79 0x1c943b34bc58dfe) (w 0x123458d8102978f 0x1e4c34184bc9793 0x12044d48102897b 0x278c23f4bcb834a))))) (q (q (q (q (w 0x2c0a5e6c54b13c7 0x261c39e4b0383ee 0x11b4240848b179f 0xbec370810497a3) (w 0x2f5616583e697a7 0x8742ae4bd7837e 0x1af438a854f083a 0x87639e873f13b2)) (q (w 0x1562384c6750e11 0x14ec10e4bd9880e 0x17d45b1421d8ade 0x2ef41d84bdb8c06) (w 0x2f7e3b0855897bb 0x122a5f0c5ff0ab1 0x29c0774be388da 0x2f9624d8495032e))) (q (q (w 0x15aa5f3c75b07bd 0x2e442104be98b9a 0x6bc5558be69723 0x6241834be7837e) (w 0x2e8e2818ba297d7 0x11fa5f6c7150e69 0x2fc63b18bef930e 0x106a5f9c1ed0465)) (q (w 0x19ba592c54b164a 0x2ec3364bf58162 0x2fe60828bf78166 0x18540698407153d) (w 0x16840ee898497f7 0x2ffe301848e97fb 0x15725edc31717b5 0x1bac38a82fb0c02)))) (q (q (q (w 0x300630a87430e7e 0x17fc17d8baf0ab9 0x101c600848f0c06 0x300630a80d30956) (w 0x19c60f981ef0ce1 0x8d2601c74b0a0d 0xb0c2f54c0583da 0x30260ce8108980f)) (q (w 0x11fc605c5fb0c61 0x131a606c79b130e 0xbe24d2c9a51416 0x1e244c689871506) (w 0x127452d80c90f0e 0x1ff426380b90636 0x22dc30488a7096a 0x303e4d9855e9507))) (q (q (w 0xc640fb840714b6 0x1e342618843115a 0xe041ce88831506 0x14dc26e88a5134a) (w 0x174430489a30a6a 0x2c2420885c10b92 0x1efc51a85ef1166 0x22d432c88af1152)) (q (w 0x22ec32d88a30cae 0x229645388b70c8e 0x229423389ff0c81 0x196445788a90f7e) (w 0x196c4518657116a 0x229645b86471176 0x1ec4d2c5d10c7d 0x22a43df846713fe)))))) (q (q (q (q (q (w 0x2c263c38a5a9507 0xf94245830f0e76 0x174431d84071346 0x2a0c51a85ef1166) (w 0x140c45487bf114e 0x22dc251860b0a26 0x229428788ad08da 0x195c45a8659115e)) (q (w 0x191c45d865b1146 0x17e431848a5916e 0x1e243b0879b0ab2 0x38c4f94a358f0e) (w 0x296c18c888313e7 0x101c2638333146a 0x182429b85c10912 0x22cc2bb88a709ba))) (q (q (w 0x14d416688430b9a 0xb444ff86430bca 0x1efc51181b70a26 0x191c45d88a51152) (w 0x195c45a865b1146 0x28d645b8659115e 0x27fc51a8a0b1159 0x22a43df88a505a2)) (q (w 0x195c45a8659115e 0x191c45d865b1146 0x25ec30c48a5916e 0x22aa541c593146b) (w 0x18042ad48a5914a 0x21aa608ca4103ee 0x1efc1d089ff1446 0x304e2cf88a31152)))) (q (q (q (w 0x144c43589f10bd5 0x167c45487bf0c82 0x16c445847bf9826 0x228c3df82c710ca) (w 0x22d432388bb114a 0x196c32c88af0cae 0x66431f47bf916e 0x1c6a452c5cd0c7a)) (q (w 0xe741f083df17d6 0x22a60d7807a8e37 0x8ca4f8c5c70ac9 0x22a2609c2cd0662) (w 0x16e412b48a9837e 0x156a12bc27b04e2 0x48a13fc28304fe 0x18fa60ac32f01c6))) (q (q (w 0x15322ebc5d7073e 0x1c142004c1792f6 0x12d433c46698cd2 0x1b4430c470587ee) (w 0x38c1854c19844a 0x2dce29e8b728617 0x17dc3008c170c31 0x120c2ff854a982f)) (q (w 0x30761ce83de9837 0x127424a84c301dd 0x3c1f8876d0a1e 0xbc24e40ef801a) (w 0x307e216876d07e2 0x762610c35b0681 0x20f2611c2970536 0x8d2612c8bb06be))))) (q (q (q (q (w 0x2aca613c233012a 0x1340914c2989e6 0x30b610883089857 0x1902617c5c70ad5) (w 0x63c0784c318a16 0x4c43128340831f 0x4c634c86af136a 0x2692619c37d05d1)) (q (w 0xe441ef4c35873e 0x30e654d8644986f 0xc220c7c0ab031d 0x18845404c3b8416) (w 0x2dde5bb848e987b 0x30fe10383ad0609 0xb561198c2705a9 0x310601780310611))) (q (q (w 0x2e5a621c4f709b5 0x18c43cf87330eb2 0x311e392875c988b 0x11b427980b91501) (w 0xf7c1cf88a89893 0x1c943024c4b87ce 0x1d8a627c48f189b 0x8fc0ef855d0d2e)) (q (w 0xb6429d861503f6 0x110c04d846898a3 0x8e2629c5eb0bde 0x6541824c55812e) (w 0x12c11a43098612 0x31661fb854e98af 0xfd61fa83fb1309 0x1082176c2ed0ab9)))) (q (q (q (w 0x14ec3d0445f88be 0x4dc0b847a18ade 0x3ac24e417186ea 0x309e6138c5698b7) (w 0x2c5262bc79b0c61 0x8142b24b158ade 0x317e05c8a6c98bb 0xf7c1f082b91151)) (q (w 0x2e465c8847e98c3 0x318e5558aed00f5 0x25d6038804b12e9 0x2aaa207c033081d) (w 0xc12630cc6117ae 0xfdc2414c658722 0x1d845f0848e98cf 0x15bc2a64be18e76))) (q (q (w 0x15e4600454d8a76 0x12407981229803 0x7dc60040f380de 0x1ab635686309803) (w 0xd3a634c5a30b89 0x2fb42414c6b8496 0x101c25083f70aba 0xd22636c53b08da)) (q (w 0x13cc5e54c6f848e 0x31c637586ba9797 0x13cc61e4c7394ca 0x31d60eb8216987b) (w 0x23f2208c0330821 0x21bc50c48fd924a 0x28660628b4090df 0x1d5a03cc06f00f1))))))) (q (q (q (q (q (q (w 0xac34e47b38f66 0x2d062518b4a8d3b 0x30024e2c56f1389 0xb743494b4b862e) (w 0x2c3e16f8b0e8d27 0x27825fdc4a117f5 0xfb45d449e19882 0x19a61f486689753)) (q (w 0x2f82600c32b18c1 0x189c2694be18c26 0x2e9e0138ba689a7 0x3042561c6171585) (w 0xfb45ed4c118c2a 0x19c6014867097b7 0x2f9a4bbc61712ed 0xfa41fa4be786f6))) (q (q (w 0x2d8e18b8b6287eb 0x2eea529c31714a5 0xcc2b34bbb8bfe 0x2cc3494c618062) (w 0x2b0e18d8ac28d27 0x2eea5e5c0b91795 0x4e426d4bbb87da 0x16e42e3859c89b7)) (q (w 0x16e45a94c778496 0x16144714c798b76 0x2f163678bc491c7 0x6aa370c6e105f1) (w 0x130c29941ab95a2 0xcb41834ad18a1e 0x14ec51a8b1e98f7 0x1a6435280da98fb)))) (q (q (q (w 0x1a962cc834881b7 0x9ea63fc1390695 0x2272640c2c702ce 0x320e44a889f0cb2) (w 0x16e43bc8c8589ee 0x224a640cc81088a 0x167451b859f1562 0x191c4504c878b92)) (q (w 0x227425c8c871913 0x13ec4418bc306ba 0x2bc26e8431069e 0x321e3bc889f1122) (w 0x321c27c86591129 0x1fec44f8c85113a 0x3204431815f018a 0xa3414b83e2990b))) (q (q (w 0x2aa427d425584aa 0x10a421885990b36 0x227464489af04aa 0x5943de888f113e) (w 0x1de20b2cc851902 0x311212ac4f709f2 0x166e2d8828d87ee 0x27fa554c3d305d1)) (q (w 0x32061f383e105a2 0x93e1c9824f0691 0x41a3b9c06b0ee5 0x191c44e4c85807a) (w 0x315a645c89f190f 0x1864431878906ba 0x160c562859f0b72 0x220c5e18a3715be))))) (q (q (q (q (w 0x26bc2e489ff112e 0x227c26e87bd111e 0x210418783e304aa 0xccc3fd84b90662) (w 0x320c0e183e7113a 0x227c44e8c891122 0x2f0e644889e95bf 0x22745e185c91465)) (q (w 0x95456f8a231552 0x1ef444781651906 0x9562e4864282cb 0x2282519c1d70465) (w 0x191c32c889515ea 0x5943de888f113a 0x321c4504aa9913e 0x223c3de8aa913fe))) (q (q (w 0x12d460d488f913e 0x2b7e2c08aa987ee 0xb445e1c2e507cd 0x196444f4c87911e) (w 0x5b426c8535112a 0x59464381730122 0x1e2c30c4c89911e 0x1de42e485ee991b)) (q (w 0x322c450889d1912 0x321c0b9805f0122 0x5960b2888f05a2 0x1272027c04f013d) (w 0x110c2f5488f8822 0x91413844438bde 0x5940e18c82848b 0x320e1c9834c82cb)))) (q (q (q (w 0x227a643c3970691 0x59444d889d0cae 0x2c060598b009913 0x2822645c0bb0ed5) (w 0x2382504c3750272 0x169c2a848e1871a 0x1e1461183b8991f 0x2794506834f0322)) (q (w 0x924004837500ba 0x3246207856a8f0b 0x256c4b485a712dd 0x32564bd89e89927) (w 0x2454c82c11409 0x2a5e1028a96940b 0x1e161ba87850769 0x193c46a8c8712e5))) (q (q (w 0x1e741384c978cca 0x2412487851933 0x31e413c4c9b86ea 0x1e141248a0906ea) (w 0x327464b896a993b 0xbda64bc24906ea 0x5ba64ec6010be6 0x325c4b74c9f888a)) (q (w 0x197c32488d6992f 0x92410881d89943 0x329632f8c969947 0xbd617e85f705e9) (w 0x25a217ec4b51215 0x329464b85f78cb6 0x329e504800f0b72 0x1e141248c9911a1)))))) (q (q (q (q (q (w 0x282400785b906ea 0x234a504cca70012 0x282464b8c998cae 0x24138879d194e) (w 0x9e43c2824906ea 0x1e761ba82490f0a 0x9c40ec828f0431 0x28261ba82490f0a)) (q (w 0x327a653c3750769 0x28245028279026a 0x1e146538a990522 0x1e741ba80090492) (w 0x2ba46508968940b 0x28143d38c971936 0x9da3d3c3750492 0x1e9c504c2b70b76))) (q (q (w 0x1e143ce8a05074a 0xe961ba80090492 0xa3c59783b90769 0x9c413c81d90b76) (w 0x1e741ba82490f0a 0xe946518c9b152e 0xee632b8c96874b 0x326c1dc8ca511a5)) (q (w 0xee42fb88d08773 0xe941a483ab1412 0x9243c28c970f3a 0xe9664d83750012) (w 0xbea1dcc30f0465 0xbea3c2c2dd0196 0x263c4e2479d8142 0x27123d3c53b080e)))) (q (q (q (w 0x196c494498f93b2 0x16fa462c925118a 0x109422c85ef058e 0x2484462842b08a6) (w 0xfdc57d8618884b 0xb64470442b896a 0x238619482e8918b 0x2482502c1f705e9)) (q (w 0x116422984250bd2 0x114e5fb8694884b 0x24a222cc1d70429 0x109649284250cae) (w 0x46a490c67105f5 0xccc5454925809a 0x101c2454929818a 0x2a5e18d8a649413))) (q (q (w 0x40a57dc4b71219 0x13dc26d4b2f833a 0x25c04e823689b7 0x5cc26b8142992f) (w 0x10940d84c9b82d2 0x1ee212807a8363 0x27923c6c4250f19 0x10944fb49e5884a)) (q (w 0x268e21289a293ef 0x2782511c4251445 0x109415b49e1884a 0x27ee21289fa856f) (w 0x27fa4d7c425135d 0x109450649ff884a 0x2a8e2128aa2941b 0x2aaa148c4250521))))) (q (q (q (q (w 0x10944244aab884a 0x3e212800e9093 0x200a3adc4250eb5 0x10940064803884a) (w 0x2cce2128b32801b 0xaea57ac42515e9 0x109451742bb884a 0xb1621282c4945f)) (q (w 0x2f9a454c4251151 0x10946004be7884a 0x318e2128c629803 0x3202077c42501dd) (w 0x10946254c81884a 0x276e21289da9897 0x227a1d2c4250749 0x41a212c9650c2a))) (q (q (w 0x27144a64c9f8302 0xc41814ca19296 0x1c6c4f34ca3805e 0x32962e8807a8e37) (w 0x2a8c320863f0a32 0x32a600786f8994f 0x1d92655c5cd146d 0x279a656c00d001e)) (q (w 0x3c00849e78b9a 0xdbc0a14caf801a 0x241a658c17302d6 0xc32659c5870af6) (w 0x4e46574cb5874e 0x25642c0890a996f 0x184c4b14cb39966 0x182c4a04cb9928a)))) (q (q (q (w 0x25c265cccb90c12 0x174c2b54cbb8eae 0x32f632f89688ad7 0x309a48ac4b91229) (w 0x38c03d4c278416 0x2a8c18283070426 0x140c3214cbf9882 0x8d2660c3810b82)) (q (w 0x2a8c4fd4cc38406 0x103c54849fb9882 0x331e27b8b52998b 0x494072804900f5) (w 0x343bf4cc9823e 0x333628a863c9997 0x21f42dd85b911f9 0x7140d9807a999f))) (q (q (w 0x145628a864499a3 0xc0a669c44311f9 0x25aa66ac32f0416 0x254a66bc65b0cca) (w 0x332a66cc65b0cce 0x17c0b94ccb801e 0x21fc1bd883a99b7 0x1074043804499bb)) (q (w 0x337e060877c808b 0x27644c38adb14d1 0x7b460c4a6987ee 0xac54f87d495b7) (w 0x113458c47d5804e 0x338606087769633 0xc341a48295042d 0xc340eb834899c7))))))))) (q (q (q (q (q (q (q (q (w 0x20e04181aa99cb 0x8720d5c29518e9 0x278c2a7421d87ee 0x46a4f1c53b07ee) (w 0x7fa0dcc0490372 0x1ea361c66d0d86 0x31d611882b30582 0x48408f809313c1)) (q (w 0x15c45cd49e181ce 0x30b466f4ce78a76 0x33a619480e713c2 0x33ae24884071201) (w 0x33aa11bc2bb046d 0x37c0904ceb9442 0x15bc48641218182 0x33be35e878e99db))) (q (q (w 0x27a2678c7130839 0xfdc64a4cf387ee 0xfdc4364c9594b6 0x153a67bc87719eb) (w 0x196442f4cf987fe 0x33f632c88d499f7 0x2a9c4b185791219 0xc4418f889c99ff)) (q (w 0x221418c88d29a03 0xa417a4d019a02 0x79467c4d03804e 0x34160fb88c499f3) (w 0x32683c1f71615 0x125a635c13718d6 0x1cbc23f4d0981ca 0x21fc1ac88649a17)))) (q (q (q (w 0x181633f86049a1b 0x163a4f7c56d13dd 0x1d8c1764d0f8b02 0x15bc29d86a1189e) (w 0x1c2c20542ed880e 0x344638b841e989f 0x1542619c0c51865 0x11a21cc439087a)) (q (w 0x2edc3be443d8d12 0x345601b81089a27 0x156a346c68d0e59 0xa9c4714287850e) (w 0x29a62c28a688e5b 0x56211bc309046d 0x1e02029c69100a6 0xe945434d178186))) (q (q (w 0x345605d8d14950f 0x2052013c02701b5 0x25ba06dc31d063e 0x217a68cc8170642) (w 0x1aa268dc89f064e 0x16e465747038e06 0x347e0d486949a3b 0x4fa690c0df060d)) (q (w 0xd2407181d7085a 0x31418383050696 0x4fe6908ca305d2 0x2c7a651c5851219) (w 0x157a691c53b0ae2 0x12842038a9f178e 0x2b762188adc978f 0x15bc6364d25976a))))) (q (q (q (q (w 0x11b42508a0898db 0xfac1f785589a4f 0x34ae2b689069a53 0x34b627883fd08fd) (w 0x2a163b08a851629 0x217258ac0490249 0xc5444f4d2f9a02 0x222c18a890c9a63)) (q (w 0x1936326896e9a67 0x4cc0564d358ca6 0x8459140e981d2 0x8602a81e70072) (w 0x31aa099c1f508a5 0x27da229c4f709f2 0x17fc2ad49f780ba 0x31fc5a94b238902))) (q (q (w 0x34de021822898d7 0x34e609b845302d9 0x281268bcd171075 0x346544d3b8192) (w 0x34f625089d29953 0x2a1268fc1a11a3d 0x2a16203873b152a 0x1cba54ac59f0bd1)) (q (w 0x274e23689d3150a 0x338e671818f1425 0x20a09fc329027d 0x2cb40834025804a) (w 0x31ac27c8a5c8107 0xdcc1d28ae51a2e 0xcd46194a5d9076 0x31ae1d28d1295cb)))) (q (q (q (w 0x40a689c0c10f01 0xbe269fc1a50172 0x3b403d4d41974a 0xa5422c4d43805e) (w 0x35161bb8a8e88b3 0x322267fc21b19fd 0xdc44fc4c8986f2 0x486194812093f3)) (q (w 0x2c623d0c6130f41 0x184c6934b198056 0x34861948d209a4f 0x31b2229c37508a5) (w 0xcbc4fd4c6d8c26 0x31d60048c7493f7 0x34e2683c5711a0d 0x15bc3d34d3986ea))) (q (q (w 0x2dce1f78b728f4f 0x2f1a675c61319d5 0x15c463e4bc78c26 0x8de620823698fb) (w 0x31ca010c3fb0041 0xdd46354c738c2e 0xbb630982ec9a8f 0x1e9a683c6151a0d)) (q (w 0x182463e47a78c26 0x10ae2c0842a98fb 0x824f1c56f13c5 0x11bc34f4021816e) (w 0x352625a886c8d3f 0x1b8618986e11a7d 0x30ea6a5c327060d 0x39c40b4c3b864e)))))) (q (q (q (q (q (w 0xdc409f4d4d928e 0x16bc2a5413f90fa 0x354627b88fc9a9f 0x2432364c6c90ee9) (w 0xa42ae4d5387ee 0x15d46954d558056 0x14ec6388a409a57 0x1cec5ff8a6498e3)) (q (w 0x11825ffc0d3131a 0x20e2340c6810e4e 0x351e43e87279a8e 0x16d62da85a50e45) (w 0xd541538bc511c5 0xdc440e43558086 0x1fc0ac4bc586e6 0x355e101877c80ff))) (q (q (w 0xbe40fe81fb14ed 0x2f7c3c34d5985ee 0x299e1948a6697bf 0x1e023bfc0070efd) (w 0x13845b74d5b81be 0x357625a88fe96df 0x284668683631421 0x30c0b889f71a71)) (q (w 0x2ff42a54171800e 0x27de5b78b730a9e 0x2ff616f823f143d 0x21fa686cb730a9d) (w 0x282c4394d3994ba 0x2f226afc88110ea 0x1a7a6b0c0d30c2e 0x18fa34fc61f09c2)))) (q (q (q (w 0xdcc41c4d639536 0x35946b183489acb 0x359e50589449ac7 0xc4e19083131139) (w 0x2a40eb842f1769 0xd2c1a482e9060a 0x2a6575830f1aca 0x2edc4318ce50e89)) (q (w 0x1d161b1874499cb 0x357c244818f19c9 0xba2672c3530696 0x358444e43398672) (w 0x11b42528503196a 0x93403d899b031e 0x25a45058d6703ae 0x3d44a8877d0fd6))) (q (q (w 0x2edc057815f02b6 0xdcc1a581350692 0x1ec27c8cda82b7 0x934128800f0362) (w 0x5144a887eb1ac6 0xd2c09a834918fe 0x514393815b06e6 0x1acc559415b8702)) (q (w 0x2e42798d6702aa 0x49c0aac83912a2 0x2b8c5da41d78696 0x324069889d196a) (w 0x11b425283511796 0x25a40aa8d67024e 0x26da0aac83912a2 0xdc40aa424d89b2))))) (q (q (q (q (w 0x196c1c0815b03ae 0xefc1e0865f0cc2 0x196c69a89710786 0x13e402f8a5e82ab) (w 0x13e402f816a82b7 0x2c745e588390362 0x1ec07a80c9031e 0x1dac354416b8fd6)) (q (w 0x2e9c4ad8d150ae2 0x85c0e68bf71792 0xc34183832710ba 0x23f403e869502d6) (w 0x17244b18cb900f6 0x140c28985cd0ba2 0x190431f846d094a 0x25a45058c311ace))) (q (q (w 0x248c3f5889d12a2 0xf041e188f30fd2 0xe141c086610cbe 0x55445b8383070e) (w 0x32920aacd3512e2 0x75e320863f0a26 0xd462268be3122d 0x5521c2c4c71111)) (q (w 0x13e44cd41558cb6 0x16ec43e43878362 0xefe15182a70bda 0x10221e1c0d31791) (w 0x15862b0855b082e 0x1ace69e8bcf1a4d 0x12243ea8b1b1651 0x113c1a84889894a)))) (q (q (q (w 0x293e2dd8a4e936f 0x25ba52fca0b128d 0x5544a98ab38cce 0x297e1c0815514be) (w 0x2b8e41d84f912a5 0x2c3a58dca5b121d 0x1202587c1db03e2 0x5544b74b1d88de)) (q (w 0x1cec2b68a78976b 0x17343c18a7992ca 0x1294320863f0a06 0xe044b58bcf8c16) (w 0x19940aa895d113e 0x32965ad885e9863 0x17042e68b0b12c9 0x18643c387610c7e))) (q (q (w 0xc3468d81ed0b06 0x12941c080c9060e 0x25ac61882eb0c16 0x2882618c15512ba) (w 0x18fc28185cd14f2 0x2574618860b0c82 0x12940aa838112d6 0x297e52f8bb50cca)) (q (w 0x34e253cc383113d 0x160c60c81b103c6 0xc3468d81ed052a 0xd241a5818f060e) (w 0xa5644f81450fde 0x3362186c3c114bd 0x292430c43c19416 0x18644bd8aa89493))))))) (q (q (q (q (q (q (w 0xc344b94a5f8b02 0x25420aacd3502aa 0x196c41c430d8cc2 0x3be2e480ee976b) (w 0x6c44cd84f7070e 0x2d3e27c8b4e9863 0x25423dfc7bf1171 0x2d4a65ac4b90966)) (q (w 0x6c40c88b4f1886 0x18f414f85c90762 0x310e505850f0fde 0x2cea66dc4c70a65) (w 0x74c283874b17ee 0x5fe268817f0b2a 0x32920e9c38500f5 0x1cec3c386191302))) (q (q (w 0xe16281863b091a 0x21f220bc417121d 0xa9c2f688fd0b72 0x56a1dfc2a3077e) (w 0x161c487415b884e 0x161e5fb884e89a3 0xcfc1a087d502fd 0xfbc37789870e4a)) (q (w 0x31cc37186e9089e 0x34c16c82f9172a 0x1884252846d0912 0xfbe1d3830482ff) (w 0x16565208baf162d 0x5c20bfc61702fd 0x11a0b8c13708a6 0xe46ac404780fa)))) (q (q (q (w 0xeac0774039807e 0x122426d8a0b146e 0x196c65e403f8a1e 0x107c1f9868081df) (w 0x145c3204453883a 0x145e30b8bfe89b7 0x74a3a5cb7d112d 0x74e3f58cdb0a26)) (q (w 0x180c24e80c90dc1 0x167c43546e182aa 0x143c20886e0909f 0x3562370c9630c2a) (w 0x213c54085fd00aa 0x185403e88f31246 0x2e4240872f131a 0x2e94385405589e6))) (q (q (w 0x7f46ac8c9d0ac2 0x56402a82af0026 0x1a0c35a83cb0212 0x1ce44c687610e02) (w 0x2f2c24080cf0e5e 0xaec03e86150dc2 0xeac50685c112c6 0x12245058a371956)) (q (w 0x1fa405c81a502aa 0x25a447989230fd6 0x2f2a02ac21b09e6 0x2514157c46d01a6) (w 0xe4084405580aa 0x2634341890d0073 0x1854240872f0e72 0x55465589630dc2))))) (q (q (q (q (w 0x23cc49180b9034a 0x22dc16c84f312d2 0x4222b0c945113a 0x1a0c60883cb0446) (w 0x1ce44c687610e02 0x55437084810e5e 0x88e4b180b9034a 0x1e4c4c686830071)) (q (w 0x183425c8a5b0f0e 0x2e40d28155121e 0x34fa01cc8f7124e 0x1d84341855b05e2) (w 0x15d43c3879305e3 0x180430684b914b6 0x28dc2e08039121e 0x25aa370ccab12ca))) (q (q (w 0x2fa44b2486b81de 0x101430c81ed0aaa 0x263428b879105ea 0x34c69f86a70d56) (w 0x5544a38cd7113e 0x155632d8ac50972 0x16a58bc65f12dd 0x2c6c4b24b3b8026)) (q (w 0x75e55181d69637 0x217c37f8b5b1919 0x1fbc15182bb0796 0x18644bd89c496fb) (w 0x25ee4ae856d121e 0x17ba4d4c9a91a7d 0x2f2e2e682bb192e 0x217a5ffc0b91851)))) (q (q (q (w 0x30c45da4bb39766 0x1274017819500f6 0x174428784890822 0xfc1c38a0c976b) (w 0x2ed441d8c430fde 0x143c51b8a0b0ba2 0x33644a84bb5877a 0x2ace3308ab29823)) (q (w 0x196c44e80550ac1 0x176c244865b15f6 0xe202accab176a 0x18643c3879305e2) (w 0x259425c853b0ada 0x25bc44f842512ba 0x28dc5da85c100aa 0xe65598c111956))) (q (q (w 0x1bac02acd3b0931 0x341c1118769093e 0x256c44e896310ba 0x143c0aa84f30cb6) (w 0xbc64d986188447 0x259425c8b5b1a0e 0x227c212885f12ba 0x2ed42e0822312de)) (q (w 0x304401c8cab146e 0x88e07780399566 0xe41118cd712dd 0xe1c6a8899a8073) (w 0x121a111c7eb0362 0x12741fb80c91352 0x32ac05c8411121a 0x329c111883909e6)))))) (q (q (q (q (q (w 0x2dd451b85d10fd6 0xe44ad8afb0a1e 0x336418684258cb6 0x14d2212c0ef084a) (w 0x20ec0e08387198e 0x101424e80c91a7e 0x1e4c3b086830ab2 0x14ec2b686190f0e)) (q (w 0x17042e884670c12 0x28dc0eb8b7512ca 0x12e43f7850f1956 0x25bc4ae803919b2) (w 0x10944b78cd7084a 0x1ec50689a48073 0x17441118a0c884b 0x1fac5ba863d0c82))) (q (q (w 0x137442786308ac3 0x281442e82bb03a6 0x70403885fd01ea 0x1e6c3f58513084a) (w 0x1cf406987430dd6 0x15842818b950f06 0x34d428f817f116e 0x55425282af1072)) (q (w 0x32424cdc039128a 0x7b44cd89630b9a 0x1e0c3a186eb05ea 0x20e445b85610a06) (w 0x34d4157817f01a6 0x2514252851f02aa 0x7d45d342af8072 0x24320facb590452)))) (q (q (q (w 0x256c4b185030d66 0x2ffa2b0c039128a 0x2cec0ac46b397da 0x1a0c35a82df0212) (w 0x1ce42d885af134e 0x2ffc3108a810e5e 0x20e445b81a509e6 0x2dd43208223074e)) (q (w 0x11b447987e90ac2 0x1c403e8945094a 0x1fac157889d03ae 0x258c29d80391972) (w 0xb8c0b9456192b6 0x5ac02f84f9060e 0x11b431f85c911fa 0x1bc0388945094a))) (q (q (w 0x2e441c81c1015e 0x217202fc7eb03ae 0x24320b5c5711302 0x74c42784dd051a) (w 0x1c43f5885d0576 0x7d20e9c1c100de 0x1cec367848d01f2 0x8a207cc6fb0dfe)) (q (w 0x1cf436a8b810266 0x3ec07b8a210e86 0xefc07c83cb0342 0x22dc310816b03a6) (w 0x142c02f863b074e 0x1fa40aa80f50a06 0x11b44ad88f31246 0x119c03e8945094a))))) (q (q (q (q (w 0x1fac157889d03ae 0x2ec4b180391972 0x17e2b080b91072 0x20e402f8b750445) (w 0x75c03885610172 0x17e3f582af113a 0xc3402f80391989 0x156a02fc96f01de)) (q (w 0x1cec3b0848d165a 0x190431f85030b82 0x3ee32d805e81f3 0x19b420c821f0879) (w 0x275459b86190032 0x261c3c3810505ea 0xb7416d86830dd6 0x1d0c39e873b0352))) (q (q (w 0x5542468bc9172a 0x2224069846d0972 0x336c3418b2e8033 0x281c30c84dd0f26) (w 0x18f42e689650ada 0x12e407a80190a06 0x11c083401981a6 0x1a2445c8d1f141a)) (q (w 0x35045fd82d903fa 0x1a0c53282f5140a 0x1e1c3c9898d0e76 0x12e40aa856d0c32) (w 0x1fbc47b89270fda 0xb6445c404781a6 0x140c1c28b95084a 0x25942e688a50c7a)))) (q (q (q (w 0x2f3c00c80bb008e 0x5543f7889f01a6 0x251c2368ac50972 0x3ec66b801992ba) (w 0x17c66c805f0072 0xe432d8946808f 0x196c4ae40fb80be 0x243a0b5c05f0267)) (q (w 0x1e244c38d3d0cb6 0x182c25c856d0c32 0x68607d816b00be 0xff42ad81cf13d1) (w 0x1894313871d0b8a 0x19dc34a8b810eea 0x182c23680d1174e 0x3464ec853b0ada))) (q (q (w 0x2dd466d8387198d 0xf2a0d4c7ef0362 0xe1407b80d104fe 0x20ec0eb807d0352) (w 0x3d447b87ef1172 0x196c2ed81551a6a 0x1e4c38087610f12 0xe439d87d5136e)) (q (w 0x1e1c07c83a7075a 0x12e42b6853b0c32 0x11c02f860b08da 0x3ec0d080bb0172) (w 0x34f4487403982d6 0x2d6c30c8789130e 0xe140648c3b10be 0x182c23687ef03ae)))))))) (q (q (q (q (q (q (q (w 0x3462e6863d0c7e 0x31e4487835510fd 0x30ec5be885f0bda 0x119c1c280c901ee) (w 0x182c3f788b903ae 0xe9c31e850b114a 0x259406885cd0c7e 0x12e40aa865b0072)) (q (w 0x17c07d846d008e 0x335c02f8cd902d6 0x1c0c080403980be 0x243401a84b707ee) (w 0x69405c84f30462 0x88c06483011072 0x143c655888f16ea 0x256c4b78d67128a))) (q (q (w 0x31040eb82cf187e 0x1c4420e404790ba 0xfdc4e98a8501fa 0x184c48684070ade) (w 0x17e252846d061e 0x17c4b1820b1795 0x31040eb806f008e 0xc74190885d12b6)) (q (w 0x25bc1868313061e 0x25ba023c0390642 0xc84023805f81de 0x34d44b880398072) (w 0x34d401c8a46808f 0x6c41864039808e 0xb0445f834702d2 0x351c1d48a0d00ba)))) (q (q (q (w 0x21f454387eb06a6 0x20e41ac88b706c6 0x11e01c896f06ca 0xce2068c3a718d5) (w 0x34454380f5008e 0x20e443e8359116e 0xd4c4b7836506c6 0xfa023c3bd0072)) (q (w 0x28341d4850f070e 0x243a287ee807f 0x196c68b40d1800e 0x6401f83c081ef) (w 0x66023865b19ae 0x6201fcc390691 0xfa068c03901a2 0x2edc52a80f10a1e))) (q (q (w 0xc9c50083a7142a 0xe41a980f501a2 0xb40188234807f 0x51407b804681f3) (w 0x3ee32d87ee81ef 0x10ca00cc0470032 0x3c207ec4f909ee 0x28041d38a150782)) (q (w 0xfc0b88019064e 0x11c01c835301ea 0xa9c30582948033 0x143c42f895d128e) (w 0xe9c672864106c6 0x34d407a80d105d6 0x11c25c803906a6 0xce201fc0190a3e))))) (q (q (q (q (w 0xe941de80f501ee 0x2972068c03906a6 0xe9c57581b10cb6 0x6401f80d10746) (w 0x514023803906a6 0x11a00cc04719b2 0x310c4b5403f8cb6 0x2a7c20b861881a3)) (q (w 0x1aac3928787020e 0x34c54b86e9131a 0x19941e380d1128e 0x11c30684b902aa) (w 0xfc45c889f05b2 0x34600c8039077a 0x3de30c8999152d 0x34602380d119b1))) (q (q (w 0x139c26f847d1a19 0x2d4c28589a08203 0xb24233815b157a 0x335c0eb806f0382) (w 0x34401f87ef19b2 0xe41a980191422 0x17346714019808e 0xe9c1da8a0b0c7e)) (q (w 0x34c370894681a3 0xfc4b5883b008e 0x32ac58d41558032 0x34fc35587910aaa) (w 0x20ec25c896b02aa 0x11c00c803f113e 0x11c66c80470cca 0x28041e0818e82ab)))) (q (q (q (w 0xe9c50980f5064e 0x20ec5d9890e82b7 0x19944b580d112a6 0xd8443f815502b6) (w 0xd4c07a803f1076 0xfe01c8019008e 0x11e1b283591041 0x11c45c83571075)) (q (w 0x6601c8019007e 0x2a201fc2d9152d 0x3462023c3a70e4e 0x11e02388b706b2) (w 0xc4c02383651a31 0xe407a80190642 0x196c69a89710033 0x6600c8d3512e6))) (q (q (w 0x133c2834039926e 0xfd2023c48f0922 0x24e2054c241047e 0xfb424740d18cb6) (w 0x1dcc2e2415587d6 0xbc43d0415b88a2 0x327a0b5c4a90c12 0xc94182417182f2)) (q (w 0x101c2ba855c831f 0x72c0eb41a18c16 0x1fda0d2c2cd160e 0x1ffa0d4c321063e) (w 0x6a60d488450646 0x6c63b2856d0ea1 0x15420e7c65b10fd 0x16c447181d394e2)))))) (q (q (q (q (q (w 0x7d62c282a703c6 0x21120fec3830dbd 0x87e466886703c6 0x2e6a111c20318e9) (w 0x10c42df42358b0a 0xa94132427f884e 0x1b6c5828691047a 0x188431887a50d6a)) (q (w 0x235214ac35b0b62 0x130456c42af8c8e 0xc3625f8618859f 0x323a128c2510691) (w 0x91c64143398af6 0x1a921aac3751152 0x31fc401435793ca 0xe161c98c6e86b3))) (q (q (w 0x1bc289825505a5 0x2f846608490870f 0xe4e069873b0a2e 0x109432081930695) (w 0x1bac17d4193941a 0x15e469b43a38d76 0xf0605d88ee877f 0x29a458980b30201)) (q (w 0x161464589d9130e 0xb645ab89208203 0xf45fc870a878f 0x7cc0c28b190816) (w 0xbec53281ef03ee 0x1e0c3c98683131a 0x11b43c3873b091e 0xa5c2ce41f381a6)))) (q (q (q (w 0x14ec0fb83a287d7 0x102e1918c7c8747 0x105e08580a71761 0xbec17b818101b1) (w 0x2ea41fa8d4e81b3 0x1ab220cc47508e6 0x8d611a84258b62 0x165221ec1c507cd)) (q (w 0x4ac47c44cf880e 0x188c1a08a1f0252 0xf7c0e289e489bf 0x109467344e787ce) (w 0x141e1ce8a66884b 0x261228bc4d90db9 0x9a2aac1db03c2 0x2912013c69d03ee))) (q (q (w 0xe4a2b0c9d90f36 0xc6c3048575080e 0x169c2be854a8727 0x45c50e8c528afb) (w 0x28e41f2807b0392 0x45e166878d0e1e 0x1082312c4c11211 0xcac52a4689806a)) (q (w 0x1aee1b583488d5b 0xcbc06f81b913f5 0x12be257859a8d9f 0x2aba36ec65912c9) (w 0x196c4b246e18182 0x1bee46789630dd3 0x253237fc41114dd 0x259c37f84c30ca2))))) (q (q (q (q (w 0x1bfe4b186fb0a0e 0x259a381c6591299 0x1d161ce87278c8e 0x1bea3a8ca550ec9) (w 0x1d164b289630e8a 0xc943a28af90ea1 0x18fc4b347518df6 0x85c14e86470ecb)) (q (w 0x1bec3a2818f12ca 0xa523b9c9630ea2 0x2c1c43c819d03c6 0x259c4b083771446) (w 0x31c323865705d2 0x1f840a280b909e6 0x24cc48e88ed0fc6 0x258c1928aed15f2))) (q (q (w 0x1aec45981cd1022 0x6ac37f88590ee6 0x255c37d818f0ea2 0xf8214ac9650e8a) (w 0xa5441a8379037e 0x63c3b9820d1a86 0x1bec1928745060e 0x2c5de8216852b)) (q (w 0x3c40e48b06842f 0x75a078c077051e 0x3c44d183e505a2 0x6940c78307042e) (w 0x259c4a68961073a 0x1f8c32386590cae 0xa5437d832512c6 0xf841cd89da81e3)))) (q (q (q (w 0x3c44b241a587ce 0x7bc11f869a81e3 0xaf41ef41d78a7e 0x2bc5dc8908842f) (w 0x78c4b085a905d2 0x20d40e4894d09d6 0x24cc1f088590376 0xf843f18cd1042e)) (q (w 0xa4c32a8764842f 0x25841ef809905a6 0x242214ac25907c2 0x22a441a82d38e62) (w 0xf843f183df057a 0x24cc0788899062e 0x216410b8811052a 0x2d1c12d8b64852b))) (q (q (w 0x23d429f82db0d2e 0x27645a681031622 0x1e241ff86830daa 0x160c30c86790f26) (w 0xc5c0f1860d0972 0x9f441a89630172 0xa544a689a30386 0x23b43f182171022)) (q (w 0x6740788899123a 0x85e42c893307c2 0x253212dc2b507bd 0x1f8c12d89a305a6) (w 0x85c43c893307c2 0x21640788899062e 0xb4e3818964852b 0x258c14a88350386))))))) (q (q (q (q (q (q (w 0x96c668429587c2 0x85c43c82951022 0x258210bc3e10fc6 0x6dc4a682cd0cc6) (w 0x1f8c1f083df13b6 0x85e4ab8963042e 0x242212dc3f71211 0xe5c4b342958b02)) (q (w 0x1956310861b1166 0x1a5e3f189ff0e4d 0xb4434dc65712c1 0x258c0e483e70d2e) (w 0x20444b289630e06 0x96c2434697842e 0x96e30c8789130e 0x226418d860d052a))) (q (q (w 0x2e427984b901e2 0x183412d42958d2e 0x1a5c564831b0972 0x1c9a12dc0f11132) (w 0x1aee16c88b3072e 0x26141ff80bb0905 0xbe429f853d0196 0x23b43f086bb0d42)) (q (w 0x263432a8381123a 0x18643c489870f0e 0x13bc18d84b90c1a 0x2e744b0448389c2) (w 0x306c2d885a710f2 0x70c241847908ee 0x276412d84e9129a 0x85c30c8789130e)))) (q (q (q (w 0x3c444c831b0c1a 0xa5441a86970972 0x1c0c0e183e6842f 0x160c2b98859059a) (w 0x24cc14a8835042e 0x85e4ab896312ca 0x2dcc1a280a90a95 0x18c427a84e50296)) (q (w 0x1e2437689d90f36 0x18842c082cf0f0e 0x2a605b80b10b62 0x1e244c38a5f1265) (w 0x16c448484c1059e 0x24743f089090152 0x21e41bc883506a6 0x22cc4b282d906ee))) (q (q (w 0xc6c306821706d6 0x2a6078889912c6 0x119c4ff8af307c9 0x2a44ab414b8a6e) (w 0x96e36e89628153 0x128c48485810b35 0xd4c4ab893309e6 0xddc43c8379106a)) (q (w 0xdac45989650c42 0x52a10bc963042e 0x250426187270a1e 0x25340e48963042e) (w 0x1f8c054881104b6 0x258c4b2869b12ca 0x52e32b89628153 0x204210bc3971415))))) (q (q (q (q (w 0x2a44b183330c4a 0x33c0cf810284b7 0x11e60d18c84852b 0x114a241c64712c5) (w 0x282c4ff807d004e 0x293417c82f70196 0x1e444c6871716ae 0x10c57b89330f0e)) (q (w 0x120c4b38909154e 0xc3c48e87e30fc2 0xcc442c83331022 0x2a44b1851f0c1a) (w 0xb64244825b0296 0x9e07888991166 0xe041c68a0b12cd 0x3c444c88b3004e))) (q (q (w 0x9c10b8726804f 0x2a9c30c402792c6 0x114e532898d0f0e 0x259c1cb88b305b2) (w 0x183418783810c8e 0xb6430684528907 0x13e41c38cac88a7 0x2bd415e8a2309ee)) (q (w 0x1f8c1bc81c307c6 0x96c01389410906 0x20444b1814b12c2 0x226405483310666) (w 0xcc455342bd81e2 0x11a1c3c0a912c6 0x11e34c8b190e9e 0x20d40ce8ba10579)))) (q (q (q (w 0xc3c01e8479020e 0x250424180d310b2 0x52c4b0825b004e 0xcc4199881112c6) (w 0xaf607888990152 0x6b405880b7078d 0x11c0218107020a 0x263439d8683057a)) (q (w 0xe1c30c87870f26 0x1f8422983890716 0xc3c1de891d11da 0x147c306833110b2) (w 0x2504069825b12c6 0x2a41998811004e 0x11e4b380f11132 0x268c1f182d10325))) (q (q (w 0x9c4a084830fc6 0x258c0a5896104b6 0x2a419883331022 0xdac4b380f11132) (w 0x258461a80471166 0x258c32389670296 0x11e0958692804f 0xc32013c02712c9)) (q (w 0x9c16940a98b06 0x1ba4467402792c6 0xbe2013c963004e 0x11b44bc40f18702) (w 0x91c0ae82768297 0x27920aec8a906aa 0x96e1f083e705a2 0xd2213bc3910d59)))))) (q (q (q (q (q (w 0xd411842bd8722 0xc3614f85d885a7 0xe1e2f582c3154d 0x936005824d0695) (w 0x19041268a9b0691 0xc94620424d8c7e 0x7243ed43898f7a 0xbc24f84a70246)) (q (w 0x2eac3d7438b805a 0x1dc41c487770032 0xc4004802f000e 0x191c3f743898f7a) (w 0xe2e1c587d288a7 0x243bf84c10f95 0xda637a83688907 0x10ca253c04315fd))) (q (q (w 0x5cc0b680630272 0x3064042822689cb 0x14f6199811a89eb 0x6ec016802f018a) (w 0x1edc18780f88ae7 0x1f5a07cc3890632 0xcc017846d093a 0xda633783688c4b)) (q (w 0x29040fb8cc10abd 0x2a4401384071a4e 0x48a32ac3890066 0xbc26181c90666) (w 0x2c0c3db4693805a 0xc3c19983310efe 0x2c7234bc3890012 0xdd4272469b89c2)))) (q (q (q (w 0x13961b78c8686eb 0x1f0c27284530fe5 0x1d4004825301f6 0x50c1bc816c89cb) (w 0x1a860038073084e 0x8c2356c5cd1459 0xc401682cd066e 0x19c1bc8c9a8d77)) (q (w 0x1394039806d0d42 0x3ec3bb44e5800e 0x1396004800709ca 0x18643c3898d0d2d) (w 0x9c18785750d43 0xb1c35683e70f96 0x195c3a487e7183e 0x14cc24f87ef0c8e))) (q (q (w 0xdec0b685170286 0x270416c80fb0f86 0x2400384e506ea 0xdd61c4860d00e6) (w 0x209c0b683970285 0x1396039800706f6 0x1f9c27280671961 0x191c32b87c30e92)) (q (w 0x1b400480070cb6 0xdd4218842900e6 0x644e143758fde 0x6f40e1877f0eee) (w 0x1cc0368009000e 0xde43e144e580ea 0x155228bc7ef0cb6 0x13bc270858d05ba))))) (q (q (q (q (w 0x281c1298c190d2e 0x321c50c87d30d6e 0x7dc2bb85731706 0xa8c16680270f6e) (w 0xf841f18be9061e 0x1f9c10b83970fae 0x191c32b87c30e92 0x8c00480070cb6)) (q (w 0xcc01887c50f9a 0x5141c4860d00ea 0x13941ba80af0a3e 0x1ab63f787bb0a2e) (w 0x15dc5c181f30c31 0x9c3bf87b71696 0x2fa41878115059a 0x1f1401183e107c6))) (q (q (w 0xdd430680330062 0x1ab44e082d90a2e 0x1f5c32b87e70712 0x1c323874916be) (w 0x1fbc32d87c30012 0x8e2728539093e 0x1124011863b0bd1 0x50c2318b4f02de)) (q (w 0x145c27280730866 0x1c32387490d5a 0x1fbc32b87e70012 0x2a5c2b987ae8047) (w 0xb641a086f10dca 0x2bcc1f141f38712 0x5bc09381f30702 0x142c0338535183e)))) (q (q (q (w 0x145c272806d084e 0x1ab44e0835d0c42 0x1d2432d87c30f76 0x1f9c00480070c8e) (w 0x19a0f9c7ef0cae 0x50c011816f0852 0x1b400386ad03e6 0x8e28b84e500e6)) (q (w 0x1f5c16c84a90d41 0xe1c4e0830f0f96 0x9c1cb83e7146e 0x209c16385b90b92) (w 0x195c3a487e70ad6 0x2400387ef0c8e 0xe2430680330062 0x3ec3e1851709ca))) (q (q (w 0xe5c41340678046 0x195c0a187490fce 0x18c3f7816f0c8e 0x1cc00480070866) (w 0x3ec3e1851709ca 0x336a033c0670046 0xdd416383e7022a 0x14cc07d87c30a2e)) (q (w 0x142c60f848909ca 0x2401184530e92 0x14d4235800700ce 0x109c22987490a16) (w 0x2400384e500ce 0xe4c584402380da 0x1f5c3e584b90636 0x17243bf8027146e)))))))))) (q (q (q (w 0x1d243f385730ad6 0x196c32386570f86 0x8c07e87ef0ee2 0xcc0188009000e) (w 0x173463040238712 0x1fba07dc1b100cf 0x1c01180110cb2 0xb3455240238012)) (q (w 0x1c07d40fd8be2 0x269c3c340fb8012 0x1a5c1c58618822b 0x1d544ec898d0f12) (w 0xe243068009000e 0x1f5c3f7865b0f86 0x1edc16689ce8363 0x1f0c018802d1a46))) (q (q (w 0x1fbc32b87e70cb6 0x2a741cb8bc083e7 0x1d4039806d05b2 0x1d2432d87c30712) (w 0x2400387ef0c8e 0x1ebc35d87b680db 0x1b40d8831b0632 0x28dc3ef80fb03e6)) (q (w 0x15ac2e48599004e 0xe2401980310862 0x191c3a4865b0f86 0x195c3f386590fb6) (w 0x1c00487ef0b3e 0xdb 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(6,128657491853459),(7,128657491853475),(8,123156175143008),(12,5704785945),(16,257522057164194992526507319301),(17,10537197689),(18,237708063293524588113074257929),(19,1884262),(28,8053596185),(31,93696215524046855152787481),(34,54503702640835042062978554688285376516),(35,124824727087445609443172371),(37,10201727113),(38,11275468937),(39,62870636630567371377090700),(41,25942680003081725034168609628322085334605078102022),(42,6288096687799387363312223889317929),(44,224496517633718386492145986908729745885438107503951876),(45,212522434562944746281378621978594027842483066687766532),(47,16107110465),(51,140203907670151),(53,14942214005766452543494),(54,1067482313363759149),(60,103366643687583),(61,95668115996806),(63,703177749821777115434740514833),(65,5679545161548999289758971408359432),(67,99135754527523827993837585),(82,130869245464505973024653331),(84,930967483902535827544567259161),(104,8120860737),(108,51513223638715148482154902050486550546),(109,83567246254121),(116,824246153520513171),(119,16107151425),(120,93698798207825464135139350),(121,4381530368342878032642343640907921),(123,20106967018098211224183449375629262873),(124,9060687929),(126,72846488431839033110241385),(128,567607771495183776313482201483274891763718),(134,55617081717386495095152791),(138,13909394535609304498226),(139,631422265822931945490769715334),(144,972878135094829192),(152,1924881752448672614255098183005977527084704378400391954438),(153,8120991809),(158,986391133604241542),(159,7010605021755530477612),(165,102762421323925919248326729),(170,12618104419557713666070),(173,311994743918519630106273644550),(174,4787126568143371773737453927768198),(178,8892199941622394495030),(181,299612925378856197464317689894),(184,84628054283738580041015304),(191,171523084062913874105412274322123570733081),(199,106115624263846),(201,9408924948468711161990),(208,108203325431499792375685158),(210,58337607600940520563802246),(212,864783497633407033),(213,126455314186407),(214,1947304459941199242945950717706246),(220,55616823408919120069165201),(231,94566120693804),(233,10957852425724612870180),(234,130869835760325128897200163),(235,8376885248029760738274355913719843),(250,2535551286409799707734708096147464),(254,93695551342179360338010153),(255,10846928735012546469922),(266,819750800968704162),(267,1148541614467588283),(268,1035927981531660455),(270,6957158679035360798901875314835497),(271,864785697729937445),(273,55617339989819574940057736),(279,65288230010875998232559764),(282,2535603288355037357259617449910313),(283,8892159406476096749704),(290,6936768501468087214220),(294,9408695264887715496092),(295,1058452027922145455),(296,1058450378654703779),(298,1148550411903025342),(299,596743925312056704696082251916),(301,72844901921773406295163014),(315,869297544702009507),(319,15906594988),(323,886400735498763035597200678959),(326,20771662155537440301522509057554456636),(328,105015240040582),(330,693273020434127527064704851988),(343,105561640083520),(344,122105640140007374858846224),(347,1085464828586475654),(349,1085464828318040198),(350,869298094726373546),(354,9408708773486634729606),(359,113643491687321266400198681),(361,828759099802173449),(362,72542633555360055442088102),(374,20272816273999630697617865738530775090),(376,13245307245356535971896),(378,11437260579666835849238),(382,1080930438539321429),(388,101167352037535),(389,7010591510957521100953),(390,1144045712696983743),(393,100059920670745),(412,107599010176718108034105380),(424,103371053314990781107970127),(426,58337570657900681810362502),(427,71637525651179516816654470),(428,61662227409873643433599123),(436,10967429190486405499030962800263479300),(450,869298094726308013),(452,1105974),(457,8377266552301981898016730900783129),(465,20273120515099374454144949368232681494),(466,102815948365981),(473,1144019871287689398),(474,855787295844180131),(476,96768366002233),(479,732891635790277062173288349721),(480,102762089264516543759458309),(481,19608019702233996458672811653768355860),(483,28317910073432023154060602921871686607079924170756),(501,1071986469458403503),(503,1148520721666203814),(504,13355991186),(506,2150185509078721673959301611405318),(512,11953868503918762827780),(513,11953940561512800755716),(516,179226167279687),(517,299614134304675812641369038873),(518,179227241136199),(519,1753287),(520,1884359),(523,100066363891861),(524,32519805371484503681167478438865655560670323720196),(529,14942340130748496445506),(530,309521885859327508242703425577),(533,299617156803692288304013049892),(534,120407396073606),(535,129203489095814),(537,128657491853447),(540,13134550210374026240036),(542,7121289990348714746001),(543,126941195970631135958433804),(545,132507124736176),(554,10872832079),(555,1144037465621479582),(556,100067035119783),(559,812120101421584147895967424520),(560,12396716473473078755344),(562,1085498365838729361),(564,123159329734800),(572,693273020434064475570141577233),(577,83571944398937),(585,9408924972110225006782),(595,6003850765341599136528846695989273),(599,20771662145633013145300801646731165741),(606,933436108765779240914088304660),(613,12544213862120780636180),(615,2089338279360887780989009563893801),(616,68177842020457),(617,1022641234502095135462077472788),(621,140202430939295),(623,234974296769479821985978733210093401540263387787739140),(627,58337607614451869671432326),(634,49183890307789213739101065177066668049),(638,15034196124),(640,140203907670182),(642,12913153249393756520478),(643,1148536115432972441),(650,1148548761561784510),(653,123159664599129),(654,1144036915530088606),(670,7121163872514973270152),(678,13134568225872584187940),(682,17614096554156082120578501895277133830),(688,1032479775680835256241600561188),(692,127006882062505),(702,107599010140682713744089156),(707,534980375038277396597455464525083279769606),(708,131949516365865),(711,13134581738870691110980),(713,13134626775416653520932),(714,255046176052557030302132092969),(717,20771662145633012960815346511126167597),(726,131949784834093),(730,123315045777652445849600045),(731,2271899778577775274351287710793772),(738,13503584177088541573166),(746,140203504681135),(747,140203236270255),(748,1144045712696983726),(763,131949784858689),(770,12581228962302216781874),(786,122054851076179),(806,8523808833),(810,267918647170665763177176953534000296790936128284147753),(820,207996898847158477818741964804),(821,14352044320389790793794),(822,14499438098204019703812),(823,14647012050793696116740),(824,1582191373794258791636246970105860),(825,129659803073003585993244677),(826,15089733908562725355524),(827,15089787958356128956422),(828,2454429084098647435464511446089748),(829,3481897),(830,14610172612439680614406),(831,3514709),(832,2271867584580155762065474714730502),(833,3547417),(834,124824800887933254664339481),(836,99136972084698533870510148),(837,3318025),(838,2760969),(839,777463219122592087540249108499),(840,25942680003081725013854013281011702741382419578886),(841,1013428126611611783),(842,14462598659850004201478),(844,14794640053176776130566),(845,12544348970109601751060),(846,3763523139640452431888),(847,15827869416879370706970),(850,1067482317055295675),(853,3514649),(857,13245325242711339671577),(858,3547421),(859,423332201737907810182867361245913799663636),(860,15532708014095745040434),(862,3481929),(864,3252517),(865,1338772745269375909803418336673796),(866,3252519),(868,3006759),(871,77075773269958246540673171),(872,3088681),(874,3547433),(876,2535558722512516134796365530431500),(877,3547437),(879,93695551328668561455898665),(880,6789226065828122878088),(882,3449143),(885,3547447),(886,3383611),(887,3416379),(889,3547451),(892,10872832072),(896,3547457),(898,299612925304997155877719146516),(899,3252549),(900,11990680904179520684036),(902,3252551),(903,8892199942721033724057),(906,3481959),(907,3514697),(909,9408708775686396371078),(910,14499618272979467206722),(911,14610298737421724516418),(912,3481969),(913,15053020595190753755202),(914,3514711),(918,732891031327407791653662302216),(920,250093207523047756379608817689),(921,3449173),(923,132505111232621),(925,3383639),(928,3187055),(931,1053962173263708200),(932,139648849559678),(933,100061262946358),(937,89070912028700),(939,139650191532151),(940,3449189),(941,869292046472691846),(944,3383655),(949,1032473428561955796012945801221),(950,117658617004118),(952,10872832084),(955,105563989098560),(956,1053962173263822902),(957,2474709017822220544144454808125460),(958,10872832120),(960,10872832124),(961,12617996332616766644249),(962,93696104703966974746763283),(965,3449209),(966,77077913200375880677007494),(970,1053962173263904832),(971,128657491853396),(973,3416445),(974,767558489734897463723427012627),(976,13208332683068834390054),(979,32644797613785568709779494),(985,1144006124371910775),(991,12482740282),(995,117657945710681),(999,1143997876692525145),(1002,12618536781614682906631),(1025,65893984296366659362726035),(1045,1693439229918904348),(1060,58337570702943275355152518),(1077,16107044929),(1079,1053962173263740972),(1091,15237830327094399754299),(1106,140203907670175),(1108,869290396399935622),(1122,11437553315291949621286),(1133,117659959255191),(1134,1008898683628757088),(1136,103366375186580),(1137,732891031327367254858969456648),(1139,8855234388183685071007),(1141,732891937394538162075562434568),(1146,1582191373794258791633498526580740),(1150,128657491853432),(1162,8120901657),(1170,55616786528941771532173456),(1172,12953297049),(1210,869295345141883032),(1211,6937351635686232000508412083757078),(1213,307045704102735697493482971192),(1214,20771662187728112821619509833729802296),(1215,105561505865800),(1217,105563586240540),(1218,2150158270771006118228631549427716),(1219,3416405),(1220,3481957),(1221,1085497264917782673),(1222,3383607),(1223,15385071002865149583433),(1224,72237302682620305099563049),(1225,828759099802132625),(1226,828759099802067089),(1227,869299194305052841),(1228,3088695),(1230,6789194545579406074001),(1231,17114316895),(1235,15237560108916392214578),(1237,864759852764209197),(1238,6937351684345459337498591089803289),(1239,77077913200373681049804934),(1240,886400735498763035597200613417),(1242,2150158270771006118235229424582662),(1243,12618536781614682906703),(1244,1085498366040219817),(1245,101715094208552),(1246,101715093749800),(1247,6198831172425498492968),(1248,102265454215226),(1250,13134568225872584286281),(1251,13909259411126936551492),(1252,13909241395078958186516),(1253,15348236069759424856120),(1254,797230050293841964),(1256,869289847181066376),(1258,12544330953511867547668),(1259,102258675392541),(1260,3416421),(1261,869292046204256390),(1262,11437553315291949621270),(1263,869295345141883030),(1264,7969961814929762885780),(1265,255046176864330879080394727460),(1266,869299743993495686),(1267,1148550411634352311),(1268,13134626772667739963428),(1269,828762948092846230),(1270,106114483298440),(1271,108203325499060384929980486),(1272,132506923622566),(1273,1148519072331456665),(1274,1085468676877262984),(1275,2182528079817193615768989173198098383392700791180299911172),(1276,1062952328209211555),(1277,1148518521636069520),(1278,869297544769233046),(1279,1148524020670529670),(1280,1148520721666203798),(1281,8053858369),(1282,93695551328666912121233430),(1283,36573843380488864300204052),(1284,846786653983331405525146026057),(1285,140202833797310),(1286,1148522920890466438),(1287,1008900880973963325),(1289,104466155413658),(1291,51510160895823749418672850371321397252),(1293,3121493),(1295,94905362591999278646181930),(1296,103367511432038939215175702),(1297,1085473624947933318),(1298,130857387352233),(1299,85770430783516),(1300,864776898751701020),(1301,3121463),(1303,8523265057397478129798),(1304,132506923622598),(1305,828759099936415907),(1306,13171520269061697765432),(1307,140203706294487),(1308,869299193029795985),(1309,869298094726373530),(1310,732891635790277066021579030536),(1311,732891636823294734149783724068),(1312,93695551328666912121307177),(1313,968375087236694169),(1315,139646433435713),(1316,2454463747326441660198998019063828),(1317,128655344099495),(1318,93696104717478324525719593),(1319,8892253984817520418973),(1320,1143983581363347525),(1321,540417582215828345356596821566431277760518),(1323,1085497266528592041),(1324,113643491687322366918598712),(1325,13872496535615048327224),(1327,56494644284607460445651103933912252436),(1328,693273021061321334668216442900),(1329,693272114366956623696335413268),(1331,118210252169369),(1333,7221379649562506678158901750562836),(1334,102762421346442267177754644),(1336,2924841),(1337,968375087236694163),(1338,2454463747326589378295916654952468),(1339,1582191373794443236556237485244420),(1340,819723306264944699),(1341,11474419814280419016760),(1342,968358592548864147),(1343,812119194395164532798566768648),(1344,2535603290470436162648534027829268),(1345,2454463748535957987331105765130276),(1348,12544339963460102823956),(1349,106115221397652),(1350,267426182051991750787713015844),(1351,106115489931412),(1352,140203907670214),(1353,693273020434127523765565939720),(1354,132507124760685),(1356,6936818041613744103564),(1359,103367511405016791560798230),(1360,62870636635070971071570060),(1361,1148522920622030982),(1363,126455112474729),(1364,7221379654700699738004498948890644),(1365,869299743725060230),(1366,855785096552505513),(1368,2535603290470436162649633740783636),(1369,794689),(1370,777463220856599546766528233517),(1371,107598235323379625314517013),(1372,93697322468299567371010086),(1373,7121289985950198530201),(1374,9408924974308643963053),(1375,121510666272797),(1376,9408708775136103604384),(1377,36573843357957120254591001),(1378,117659958976631),(1379,995415926924345531),(1380,12617973781),(1381,1008889887535603797),(1382,140203505017022),(1383,1144019321196298385),(1384,9408852908468738457753),(1385,123153423212629),(1386,1148550411970207920),(1387,828759099801927719),(1389,3387462020966485020572165549137956),(1390,71031402511887018530930834),(1391,881516071130456509336536031252),(1392,1085498366912733360),(1393,995408225913012252),(1394,95119098486937),(1395,8191327264457341984921),(1396,139654083879033),(1398,968378385838825631),(1399,963853891261898837),(1400,4482927558662444386088048768786577),(1403,113643491687314119574618153),(1405,65976671051801),(1406,108207678930658481849253926),(1408,12544200349672429264915),(1411,9408708773487305949344),(1413,108203214782563847118823462),(1414,732891937394475107832152924165),(1415,15237474508084322050083),(1416,3122224120148755144278218918196238449356472324),(1418,65288783422205408773832849),(1419,8053989441),(1423,107598382910851810972770345),(1424,18611139252880031170941630281695674372),(1425,487340844014201450079562496967700096794644),(1426,2190757759251544668352068463411268),(1427,2109620692289638907222691686940680),(1428,10330573028832560971783),(1429,7221379648655221950059385349939220),(1432,12544222869320035377172),(1433,8892199941622461628550),(1434,732891938021731961982089986073),(1435,1531272257522393108),(1436,12544182333624451440660),(1438,102762716471831098466869268),(1439,108203214755541697383677987),(1440,12618117933655130808342),(1441,89464347826477860678582277),(1442,684613669787181080),(1443,13134568226422339739683),(1444,6937054557281139471574780321914962),(1446,693273020434064475570141560849),(1448,732891937394493123879929782280),(1449,128657491853436),(1450,140200686051494),(1451,93696104717478324525588505),(1454,732891939054749633958316810245),(1456,1148524020469522592),(1457,421969742677092898114105378711087295365124),(1459,1531274456747122755),(1460,1008895386972848156),(1461,106115556016156),(1462,1148524020201087126),(1463,12544348970109601751108),(1464,122060219670551),(1465,250093812170447533423001124868),(1466,140203907703006),(1467,59489889687644719326815724927050891286),(1468,13134568228071808999492),(1469,693273020434028447872634224648),(1471,89464606297072073175277604),(1474,13134563722822712401961),(1475,14056833363716612964420),(1476,14056833363716612849684),(1477,8121032745),(1478,119686534117683002794442758),(1479,703177749821822150881258446868),(1480,2109598406346506581414622848909320),(1481,8265010643660253265948),(1482,232759024658453856363122933785),(1483,7221379650771543236788617971671108),(1484,7221379650771432515789579843346473),(1485,107599010100150317097525289),(1486,1085473625417818272),(1487,3457018417210073632517848702781493931560738841),(1488,8892199942721302167709),(1489,886442141503232741825787453510),(1490,14499438109751106387972),(1492,262469585527588075253608267780),(1493,100616455266454),(1494,693273020434064477219677478917),(1495,2941239),(1501,59485062437015105915108400262820184068),(1503,28317910084321058834680927550398177563272387018756),(1505,869298093987987605),(1506,103916398542876),(1507,272378244514514779922241994774),(1510,2190757759251544686370865824809028),(1512,292182262422707962826025648148),(1513,19607897928538539447156311339269521416),(1514,7121289990348245041297),(1515,7121289990348245016721),(1516,886400735498763035597200875593),(1517,6287752498754880331020211216056324),(1518,77076105410446709979668638),(1519,113945612425733335698653254),(1521,103367511432038939215175750),(1522,7969961822626277163157),(1523,58337460022478833164984454),(1524,1148550411634393254),(1525,855785096552390815),(1527,15384998937023700680772),(1528,13245176624473392693316),(1529,101166882299943),(1530,982944339723124794798035222532),(1531,118780098020886115820675078),(1534,94905362591999278646140963),(1535,12544348967910376710169),(1536,7121289989798489202822),(1537,14462814860124271362078),(1538,101166412267559),(1539,1085498367919104169),(1540,84630747620963331917119496),(1541,14020088505352483135548),(1542,1032479775680781205898776838204),(1543,113945612425733335698423846),(1544,15033172033),(1545,132504104542374),(1546,65288746528717261757423752),(1547,299614134341569300789526421540),(1548,2454463747326441660207795185958948),(1549,7221379650771543236786418746949652),(1550,9408708775686396371120),(1551,999919524672323670),(1552,777463219196379063835288641562),(1553,12819226787),(1554,9371783744745506840637),(1555,1040432681274646680),(1557,65288783417701809146478736),(1558,1040432681274597526),(1559,1085496718316322982),(1561,101166680875161),(1562,140203907358895),(1563,7121289991998519304368),(1565,127005875314838),(1566,2535568622104448792475315841769492),(1567,1148519072331587753),(1570,20771662155537440301522509057554415676),(1571,2924887),(1572,2535603290470288584192343247396889),(1573,77076142290422958602297478),(1574,12655015938597054988338),(1575,215511124738119),(1576,257522661737771761182796259363),(1578,941353489002733713),(1579,15385147574504645165116),(1580,107598235323386772274618404),(1581,999917328065290387),(1582,130857387237539),(1583,102762421346442267177754649),(1585,64986884076261718455615622),(1586,869297544769233062),(1587,102762421305909871135760404),(1588,906210194052786854044901949485),(1590,31133566489239492302782484),(1592,20273120515099374454171971516088336425),(1595,1085496718316232877),(1596,1085497816955330684),(1597,869299193969320086),(1598,299614134304675812642107269161),(1600,77077913200374232416256134),(1603,1148524020469555370),(1604,106115087179830),(1605,1032473428561955796012945842181),(1609,16107110509),(1610,36573806527532013210501156),(1612,105561505800256),(1614,11437427216151650689062),(1616,107602884456841599544631369),(1617,65977744924713),(1620,128657491853384),(1623,1053965472738410592),(1625,16107118697),(1626,123151275696153),(1627,70730425507637967457575008),(1629,139650191573111),(1631,9408879910273145839760),(1633,828762948092846216),(1636,4381532844222661455497714086346886),(1637,1053962173263577112),(1638,140203706245335),(1639,1085497816954896428),(1640,869290396399902854),(1641,8892402628896809681016),(1642,8523251546599669833878),(1643,16107118657),(1644,15033376833),(1646,869298640253190172),(1647,89070710726776),(1648,864780199165861952),(1651,13134644787066249257001),(1652,8523368657783107035256),(1653,12618036868861905264662),(1654,65977744941157),(1655,3088713),(1656,125732122559045669837373448),(1657,107598862521694126921556004),(1658,774674666949746732),(1659,94563704807468),(1660,107598235323386772274356229),(1661,92367097700392),(1662,105561237233728),(1663,15435898921),(1664,105565330546729),(1665,1396149973103861767),(1666,93696436957031684236566569),(1667,13208364209366676987945),(1668,8191327264457341788313),(1669,15200531496286605164612),(1670,484579372508107798630940965591815636959236),(1671,107598862557726223549145156),(1672,129661131472797063147208712),(1673,89070710726780),(1675,89070442086428),(1676,83571205742649),(1678,72846525397398523093557344),(1680,104465886814355),(1682,3854123346672217200685965924073618),(1683,12618036868861838139465),(1684,13208400242012188368963),(1685,8121032807),(1686,102762421305909871135793181),(1687,864791195288535097),(1688,819723310023057465),(1689,100060390498361),(1690,1040449),(1694,12544240881519320178708),(1696,65304613132084923109252828698909917188),(1698,106114483298452),(1700,774685662334591020),(1701,104465886945430),(1702,824241753258901528),(1703,107599010100150317097787460),(1705,65977476358213),(1706,13208400238713586335751),(1707,824251651749724280),(1708,3456776136164825906999493341162072378068566020),(1709,824247802519543932),(1710,66526426865743)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2268676,get4 s2268676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2268676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c32380670e91 0x1fbc32b87e70012 0x1ce25487d680cf 0x304a03ac5750f95) (w 0x1f9c32d87c30062 0x1b7a07dc7ef0cae 0x85c50589c10702 0x1d2432d87c30712)) (q (w 0x1f6c00480070c8e 0x6c601387ef0cb2 0x68430086550ee1 0x1c32387490c1a) (w 0x1fbc32b87e70012 0x1f2c0f9c38903ee 0x3ec3db81b10fae 0x1e1c4c6873b0ec2))) (q (q (w 0x1d41c4860d0c32 0x2b4403940fb804e 0x1f0c24181c90f96 0x1c32387490cb6) (w 0x1fbc32c87db0012 0xc45f480fa80e7 0x1c32387490066 0x1fbc32b87e70012)) (q (w 0x1f5a018c0f900e6 0x1cec3b081b103e6 0x1f2c52d8787131a 0x15dc00480070ee2) (w 0x1edc07c8067004e 0x1f0c32b87e7059a 0x14f2019c7ef0cb6 0x2bc05c87af0392)))) (q (q (q (w 0x8c3a9802d005e 0x1f6c3e180070012 0xb63f7865b0cb2 0x307c0168075140d) (w 0x3e400484d50ee2 0x9c003803109ba 0x1d4013402f80ce 0x1b43dd406780ce)) (q (w 0x1fbc32b87e70b72 0x1e1c376833e80db 0xb64310835f0476 0x12a44e0859d0c32) (w 0x9543e58381072e 0x19c03685ed0a46 0x18342e48a370fae 0x1f0c01187530712))) (q (q (w 0x1c32387490cb6 0x1f9c32c87db0012 0xc407c87ef0cae 0x189453a40238066) (w 0x1f5c349850f0906 0x1dc407e802d140e 0x8c2198441088a 0x3e401884dd005e)) (q (w 0x1f0c3a487db0fce 0x196c32386590cae 0x24003860d0fde 0xe5c31f40078712) (w 0x1e00387ea8013 0x1762011c5530821 0x1734013402d8aa6 0xc62b18026805f))))) (q (q (q (q (w 0x9a019c565004d 0x154c10c40678ace 0x1ce105802680db 0x9a03ac5c7004d) (w 0x173c01340f98ba6 0x3f6108802681f7 0x9a0d8c205004d 0x84c01341f38412)) (q (w 0x8261078026840b 0x2a9a105ca91004d 0x2b54013420f8aa6 0x84e51780268423) (w 0x9a10bc493004d 0x27c40134219914a 0xdd62eb802684ab 0x9a1c3cc2f004d))) (q (q (w 0x154c0d5438998ee 0xe2e4f380268357 0x9a208cacd004d 0x154c650442999aa) (w 0x110661380268867 0x9a229ccbf004d 0x30b4013446b99d2 0x124e2a98cfe8907)) (q (w 0x9a272c569004d 0x289401345179876 0x158e62e80268a7b 0x9a2b2ca31004d) (w 0x154c18640278a02 0x17f43018a80861b 0x154e54486308a03 0x159e2e8839f0c85)))) (q (q (q (w 0x1df22b4c33107cd 0x226a2b5c7810cb6 0x596442881f02ca 0x322c34d8b011309) (w 0x102459f4573930e 0x173625c86188b8f 0x173e18c81e30855 0x296226fc35b09bd)) (q (w 0x19644b545d38952 0x176614782148baf 0x1e3203dc00700f5 0x1c4f24625800e) (w 0x1a4e0038a228cab 0x26ba15bc007056d 0x1c4ff4697800e 0x1ab60038a0c8d43))) (q (q (w 0xa4235dc0071545 0x1c5554291800e 0x1b7e00388488dbb 0x10b2217c007085d) (w 0x1c3ad442d800e 0x4f6003813c8dd3 0xaea37ac0071665 0x1c10942bb800e)) (q (w 0xb1600382c48427 0x2f9a37dc0071151 0x1c60046ff800e 0x1c9e0038c628e07) (w 0x312a3a2c0071901 0x1c4ed4751800e 0x1c6e003871a8ea7 0x33423adc0071991)))))) (q (q (q (q (q (w 0x1c2734765800e 0xd56003835489cf 0x45a1abc00706ad 0x1c0ae4117800e) (w 0x64e003819282bb 0x69212dc00704b5 0x1e41ee4007800e 0x1ea0d2c65500f6)) (q (w 0xf8414781890132 0x1cec3b08b768133 0x2a7c62389c48ee3 0x1ea3b9c4070c26) (w 0x7b4033477581c6 0xf9c16886dc8eff 0xf923c6c32d07c2 0xe643b247af8dba))) (q (q (w 0x1eee3c687b787be 0xd2a3dec56d0421 0x68c53b47c38caa 0x137a084c109020a) (w 0x1cc11944df97fa 0x1a8426d807a8f8b 0x1f2e017863c89b7 0x1a4a3e6c9c90c31)) (q (w 0x1eee3dd87d38366 0x12123ebc4f30b35 0x1d6433f879f1816 0xfdc2c285510eba) (w 0x1f6e0718c2a890b 0x32ba3efc02f0c7d 0x17562ea85d10886 0x1f8619b81bb07c9)))) (q (q (q (w 0x25523f1c6fb0d2d 0xca45b687e78c8e 0x24123f5c95312a2 0x1e7c399847f07ee) (w 0x13cc23685b10c62 0x24f4497851b1296 0xd9c4a887eb01ce 0x21d44a989291062)) (q (w 0xfbc69282bc8a37 0x22bc4aa839106d6 0x24a428d86210c36 0x254c3f580df01c6) (w 0x336446542bd8652 0xaf64a882bd0a37 0x1fae4a9864712a1 0x25443f7c7e712a5))) (q (q (w 0x20462c089048fe7 0x283c41889291195 0x209e43a895306ce 0xe5c52082d9115d) (w 0x173c49748358702 0x225442a860d120a 0x252c2d88951057a 0x24ba424c95310ea)) (q (w 0xdac465484f89e6 0x18c4310865b115e 0x139a42cc95312a2 0x22bc4a788cb059a) (w 0x216431086570cb6 0xcd44a989510c62 0x22261b584e690f3 0x1d141ef81c50d41))))) (q (q (q (q (w 0x146e28d8950911f 0x1a841e880970249 0x223c01787df0bde 0x254c32b894f059a) (w 0x195c08b894e812f 0xcd43f9895112a6 0x2c5208bc51b1092 0x13cc0294899838a)) (q (w 0x9f435c892f08f6 0x20c40ce82d90c42 0x152c0ef88af00f6 0x222438787e107ca) (w 0xb34350853b0b26 0x45c4a78899012e 0x1e7c35a87590cae 0x246447287d90f4a))) (q (q (w 0x2254306895310ea 0x146c4088827057a 0x25443f98849066a 0xde4427883080a7) (w 0x195c4a782cd111e 0x1fcc19a851b12a6 0x2124029887912a2 0x254c4a585b1104e)) (q (w 0x286c43c405390ea 0x173c1fb8855090e 0x2254306890515a6 0x2bc4138951057a) (w 0x24bc062883109e6 0x254c43a85b100a6 0x31c54740539296 0x195c4a7400b8016)))) (q (q (q (w 0x254c063c951012f 0xaf62e78904822f 0x12543218023005d 0x1ae60d880268b27) (w 0x304a387cc13022d 0x16c415e41b18362 0x1f8c12647e19296 0xf433e424d986a)) (q (w 0x21623f1ca530452 0xd4c1bc883109e6 0x1e6c547882792a6 0x24bc65a86190f12) (w 0x254c43a894b0b62 0x20344a8831b0c1a 0x25444a5881100a6 0x204415e88549023))) (q (q (w 0x16c449789510c1a 0xaf64a988751296 0xc8c0f1842b1209 0x14c406892f10aa) (w 0x181c43a894b0b62 0x225408b838b12aa 0x20464a98951057a 0x45c40880731825)) (q (w 0x1f9a408c2bd112a 0x1d643cf8827183a 0x254c43a85b1125e 0x252c15e8895064a) (w 0x10cc48242bd92a2 0x24bc08b82cd057a 0x254c43a894b0b62 0x102c42a42bd9022))))))) (q (q (q (q (q (q (w 0x252c2d88811057a 0x32d44a8887512a6 0xaf6029880d125e 0xd9c205c4f30aa5) (w 0x252a219c79b130e 0x18643c489d919ce 0x24bc65a85770646 0x25443048053101a)) (q (w 0x204643a885512a6 0x752173c2e70579 0x1e945dd823f03be 0x18c4280876307fe) (w 0x10cc622859b1502 0x16c41ae862109e6 0x1bec3a248278a76 0x2da43f5820112aa))) (q (q (w 0x1f640f688271062 0x20344978cb5022e 0xcc415e80af00a6 0x254c43a82e71022) (w 0x2042100c9510ada 0x8064a582010e1e 0x173418d8c371129 0x1824029880d125e)) (q (w 0x20441988117059a 0x25444a5856d05ce 0x2412100c201115e 0x1e244c389d91552) (w 0x252c2d8856d0402 0x24bc4a9895110ea 0x2552100c2bd015e 0xbdc32383810fbe)))) (q (q (q (w 0x1cc44a860d0636 0x14c406895103da 0xb9e4a981170402 0x140421986e31826) (w 0x252c1b384f30b62 0x254c43a81b116d2 0x20344978cb5022e 0x80415e80af00a6)) (q (w 0x204601389548e1f 0x24bc43a87e112a5 0x22544a8860d10aa 0x209e3878c650fc3) (w 0x254c22c8c870fcd 0x209c4a8870f06d6 0xe4412687e688b3 0x25444a9836b08b2))) (q (q (w 0xe2c4aa4459822e 0x80408b89510c8e 0x1b8c173438b92a6 0x2da4108859f0866) (w 0x25543f082cd0362 0xe2c44a864705b2 0x45c4a9895110ea 0x14c406892f196a)) (q (w 0x22bc10082bd015e 0x191c408405388b2 0x80408b895112a6 0x146c15e82e500a6) (w 0x45e06f8a0080a7 0xdec37d81630489 0x17435087e682c7 0xf744a8895304e2))))) (q (q (q (q (w 0x35140a28b6902c6 0x232c1bd82bf0662 0x2da451980531822 0x51415f8d450662) (w 0x58e0298c111196 0xcfc0f6823b0541 0x1bb44c682d905ee 0x16ec2dc8cb68403)) (q (w 0x14c1bd815d06aa 0x69404989ec82bb 0xafc1b68331070a 0xf9c60888cb00a6) (w 0x14c1b682bf0662 0x254a0d2cc111196 0xddc4cb42458c8e 0x232c35082a1857e))) (q (q (w 0xaf63f980531822 0x95a173c2bf1329 0xb140058257811a 0x14c15f82e706ee) (w 0x304446581a502c6 0xcc415e80710fe6 0x254c04b8c111196 0xb044ca409792a2)) (q (w 0x4344ef416393f6 0x1ea086c765040e 0xf9a0d2c2c10566 0x232c02983770f6e) (w 0x6cc1cd83e08567 0x22541bb82b30dd2 0xc7c18c880d1196 0x215402989510646)))) (q (q (q (w 0x2bf20d9c30f012e 0x16842b985eb03e2 0x121c2a9843b0b3e 0x1e243b089870f36) (w 0x182429d86190f0e 0x33342218d1c83e3 0x24f40f8802f0422 0x1f644a588dd140e)) (q (w 0x25c42a891911ca 0x191c4aa8053058e 0x6446581b312a6 0x13cc05c8951196a) (w 0xccc44741f192a6 0x232c16383770567 0x254402989530cb6 0xaf64a9864712aa))) (q (q (w 0xb1c15942c192a2 0x7c4160880c8567 0x170459141f1925e 0x7dc0048761130e) (w 0x173444a87870f12 0x2e43048577064a 0x203456587df07be 0x1fac4aa82b3072e)) (q (w 0xd9445788cb058e 0x25440f8835306be 0x25c42a805309e6 0x7c64a9892f0366) (w 0x1752160c53b1295 0x140c3c1893d0a2a 0x156c37d85c10ace 0x20c441a81f71742)))))) (q (q (q (q (q (w 0x263402982c703e2 0x17343c387610e76 0x25c42a85770c12 0x203400c88cb0366) (w 0xc9446542e7925e 0xb0417343558032 0x20c43a88355112a 0x644658b93058e)) (q (w 0x2034029825903e2 0x293c02942c1925e 0x4432a835885cf 0x4602983a500ba) (w 0x5a40b9813909f5 0x5745b482e70022 0x2e4c1638831074a 0x14c12c81f11196))) (q (q (w 0x254416087ee8023 0x203400c80108273 0x322c5b14011925e 0x2bdc3c38789131a) (w 0xb64482894b11ba 0x1a8444a807d0c1a 0x25541f18381073a 0x215448c88e5048a)) (q (w 0x2e4c16381b3012e 0x7c440680191196 0x44457805304b2 0x232a008c92f1596) (w 0x1bec3f3801906ea 0x232c41889530022 0x7c4497880d0032 0x254415e89510272)))) (q (q (q (w 0x17c2008c953018e 0x12a4504405388b6 0x31e2608a58812f 0x23fa09cc647124d) (w 0x2ebc17d415d94b6 0x33bc30c41b38abe 0x162c2608043083e 0x3c006845483e3)) (q (w 0x1a5c61a86fa848b 0x70e0e18010857b 0x42160c5210021 0x6f400841c18382) (w 0xb9e27c8010837b 0x421aac4630021 0x142c00843598a1e 0xe16286801086eb))) (q (q (w 0x421c5c5130021 0x148c00843a58a22 0x11562928010883f 0x4222cc52b0021) (w 0x14b4008446388ce 0x1306297801088cf 0x4227cc5270021 0x14a400844c38986)) (q (w 0x7260e480108a17 0x4227bc4f70021 0x6dc00845098a12 0x6d60da8010836f) (w 0x420e5c1cb0021 0x14e400841c7838e 0x143e29880108a1b 0x42288c5330021))))) (q (q (q (q (w 0x14dc00845138a6a 0x13f628f84fc8023 0x11a222bc51f08ad 0x147c27d44698a3e) (w 0x131628f84c489f7 0x2faa003c32b000d 0x15bc0b545158316 0x146e30985d282d7)) (q (w 0x1eea28fc6131411 0xe5c1264521865a 0x43619b810c849b 0x75a014c0290d85) (w 0x15e425341d783be 0xe4e2558392894f 0xe8a255c61518e1 0x18546ac43a38c2a))) (q (q (w 0xf1e18b83c68a47 0x17ba26fc35b09bd 0x149603d869301f6 0x1c6a293c35915cd) (w 0x199c1ac4529864a 0x14b61ac8b748a57 0x143e288809b0a1d 0x24aa297c657123d)) (q (w 0x118c35045318c8e 0x14d609c892a8a67 0x7c229bc32314c1 0x7c6226844b0646) (w 0x2db229cc657124d 0xd642984573864a 0x174e32c89268a63 0x248a29cc5391245)))) (q (q (q (w 0x141c44645d38ba6 0x201c18c892b1186 0x2bdc4db81390cb6 0x248c493891303e2) (w 0xfdc54a8b248bab 0x24ac47f802f0b02 0x113422585f30c0e 0x1a5e48d89231226)) (q (w 0x175401789b91099 0x1cec3c888c31256 0x1c4438b865b0c8e 0x112c2c083f70836) (w 0x248c4898927089a 0x175647f86971236 0xd646668b750489 0x245c3058350848b))) (q (q (w 0xd464918913089e 0x174c1aa802f0489 0x1c4439d83510baa 0x244c1fb844d0836) (w 0x248c48d88ff0b02 0x357449185350896 0x249c29789231226 0x1e1c2e642459246)) (q (w 0x1e1c0ae43518ec2 0xc640fb855f0ec2 0x244c228844d0aee 0x57649182450c12) (w 0x14be491865b124d 0x157c01a8d110ecd 0x304c16681ed0472 0x112c1988539123e)))))))) (q (q (q (q (q (q (q (w 0x12d42ba8451089a 0x244c49182450c12 0x22342618ae68897 0x21340f8815d100e) (w 0x8c29788c30896 0x248c122860911fe 0x112e22588fe83e3 0x248c493853103e1)) (q (w 0x14bc22588c283e3 0x22340f68b548897 0x21342bb815d0abe 0x24ac29788c30896) (w 0x2f8c39f87150272 0x11340f889170946 0x1824489844f08a2 0x4e62e982451246))) (q (q (w 0x20da0aec993160d 0x7c605780b91516 0x1252122c6630bad 0x219a225c3590986) (w 0xbea226c7f90032 0x34c4d3848f0aae 0x263430684b908da 0x33f4469444f8e76)) (q (w 0xf9c1cd86e888a3 0x14c637f852f87c2 0x1e32205c35f0815 0x12f42e645218a42) (w 0x239a25ec0b90646 0xc64682453580ee 0x14e6303831914f6 0x281a2abc1cb0db9)))) (q (q (q (w 0xd5428645d38636 0x1a4609c86908bab 0x285a34bc13914ed 0x4e458846c38272) (w 0x19f609c867c8dff 0x23d2387c1390e3d 0x4e403547118272 0x1a5609c869480d7)) (q (w 0x19da34cc1390d31 0x4e439146778272 0x1c7609c871c8e3f 0x108a335c1390cd5) (w 0x4e402c44238272 0x16de09c85b680b3 0x2d8a391c1391369 0x4e40d6478d8272))) (q (q (w 0x1ede09c8b8c835b 0x2ea23ddc139173d 0x4e45ed47d98272 0x19c609c86708fc3) (w 0xfd2098c1390261 0x4e45b943f58272 0x9609c80248fcf 0x3432291c1390a45)) (q (w 0x4e434047eb8272 0x1fbe09c89848d03 0x27da2dac1390b69 0x4e42aa47f38272) (w 0x40609c81008aab 0x10621e3c139078d 0x4e408444198272 0x137e09c84de8213))))) (q (q (q (q (w 0x120209cc1390fc5 0x1c3a3f1c46d0942 0xf8a200c4010e0e 0x1f3a383c1cb05a2) (w 0x24ea403c0f50c8e 0x6dc292480d8c8e 0x8140c745258396 0xde40e186f49023)) (q (w 0x298c0ce8b9c904f 0x1ce40f186831102 0x13cc05c847f0cf2 0x24441fb8827107a) (w 0x17d43ab8659064a 0x235c4af85830b9a 0x201c323893b0032 0x1eca403cae90646))) (q (q (w 0xca452189e10182 0x136422b47b38eae 0x20c625a893a88af 0x228418c891115ee) (w 0x188421248359976 0x20c641889109093 0x182c4a484c30f65 0x21363eb893a8f67)) (q (w 0x20f4310895f1222 0xdac1bc88811176 0x2ba4290835306ee 0x160c418865b11ae) (w 0x20d4403881912be 0x1f6e03787da9063 0x190241ac2bb0bdd 0x196c463484f86b2)))) (q (q (q (w 0x118c32186a110ab 0xa5c03d48598bc2 0x17b42dd879690eb 0x159c1ba8459157a) (w 0xb1c0db807b0ba2 0x16ec2dc879690f3 0x21e41bb83e28f2f 0x144a446c2c70d42)) (q (w 0x2e7244ac1c309ee 0x18844be4899861e 0x22ac304856d06be 0x191c49d8ac10f96) (w 0xb1c4988899126e 0x1374008849f0b3e 0x225441685131272 0x70c1f148958396))) (q (q (w 0x229632c81c89133 0x78415282a90d2d 0x10c25383bf11d6 0x229449c48a983ee) (w 0x42452c33307ca 0xd6424a48af88c6 0x240449b849f0976 0x22ce323893b0c32)) (q (w 0xb744d380a305f5 0x24ec30d85c307ea 0x2d1c2a584c9199a 0xb1c2f5859f0f2e) (w 0x341c5cd85c110e2 0x1e244c6876113b2 0x15dc30487d10f0e 0x24dc480831903ee)))))) (q (q (q (q (q (w 0x24e445989310a76 0x8c18c85770c12 0x1a8440640a3926e 0x24ec32389368b87) (w 0x22fe32b89349167 0x230e0db81cb00f5 0x24e2465c2b70bd9 0x225444648cf8cae)) (q (w 0xdd442c865b118e 0x191c49d86590f2e 0xc942984797926e 0xe6412b453186fa) (w 0x1bd4150800b0dba 0x2e16183770a42 0x16f212bc3770a51 0x22fa1ccc4270862))) (q (q (w 0x109e49c89370f2e 0x234139818b10e9 0x1c1c43c452184f6 0x17c2294c2c707c6) (w 0x1e5e35085bd88c6 0x1964323893b0a52 0xddc4678935058e 0x24e442a8939084e)) (q (w 0x1ba435083de884f 0x24da294c1b70396 0xe2c3204427884e 0x3ec01783b690b3) (w 0x21d62078030876f 0x2d841ce88110df5 0xf840db87528df7 0x1fba408c33107be)))) (q (q (q (w 0x24d243cc12b025a 0x72c003488d919e 0x72c1f348958dba 0x22fe1d086a10ea6) (w 0x48c0648ad705fd 0xbfe1c083d1079e 0x233e1b583971021 0xf7c1f080790ea5)) (q (w 0x223449b40798662 0xc640fb816a911b 0xe0455a841891bb 0x31440f383e505da) (w 0x15340e4862105b2 0x16c432c83531156 0xb3449c888f1112 0x231c40486f313b2))) (q (q (w 0xc5418d87690ec6 0x1f440b581a1061e 0x14ec446842710e2 0x214420384a90ada) (w 0x5ae498893711ba 0x7241f2899d0d41 0x202416689390cb2 0xc3c18a831b118e)) (q (w 0x7b44488937111a 0x22944ce85c28833 0x24dc44682cd1272 0xfec2a746f3866a) (w 0x34446343fb83ce 0xe4c40486f30fa3 0x7b420c851b0f0e 0x224446e885102d6))))) (q (q (q (q (w 0x24e20b5c931126e 0x5ac49d83938c8e 0xe4c49b416b926e 0x34606889368727) (w 0x1d9c392899f19d5 0x3240c781ed0342 0x231c1928b6d073a 0x5ac1c9893b01a2)) (q (w 0x24dc498853b0952 0x72c2b3872682d7 0x2c1c49c865906b2 0x3b65b680ed0d26) (w 0x223407683931275 0x1f440b5892d126e 0x1b4439640ed926e 0x21444048043059e))) (q (q (w 0xc941938329118e 0x109c43880ed061e 0x3b649b86091262 0x12721c9c07d0a45) (w 0xba45f284170a16 0xe041c9441787ce 0x24ec16c884f0d42 0x105c1b586471156)) (q (w 0xcc4166802311be 0x5ac49680a310a2 0x263406888c7111a 0x16c42a681e70f0e) (w 0xb3c3c489d91272 0x24dc404831b0c12 0x21c449880ed1122 0x24dc49c8659084e)))) (q (q (q (w 0x24e432c8936882f 0x142e1ac880c8833 0x142c00884630b85 0x106426181c907ca) (w 0xb3419884171272 0x34446380a310a2 0x5ac49680ed1122 0x28e4808937111a)) (q (w 0x3460db83a50021 0x932076cadb070d 0x1a84208416b86d6 0x110c2f785bf08c6) (w 0x93632c8211005e 0xe8432186590715 0x109c017824d0d26 0x24e40518937111a))) (q (q (w 0x1ea126c9391166 0x104615d8387932a 0x24dc49c824d10a9 0x105e1ba87ca849b) (w 0x1bd461b85150d25 0x144a20cc32506d6 0x101c5ef442789ba 0x1ea285c5750a36)) (q (w 0x37c05f81b901d2 0x3a632d88d6817f 0x6e64c389d9172d 0x2adc28ac1df0fdd) (w 0x121c2378471017a 0x15364c389d908fe 0x20f22e1ca4712e1 0xde444086210fae))))))) (q (q (q (q (q (q (w 0xf9c5ce88bb06a6 0x196416681c91112 0x170c46b897315d2 0x12d44af8581066a) (w 0x1c7a2e1c9711276 0x11fc33a84e309e2 0x17fc29f801d016a 0x152c554855116f2)) (q (w 0x13c625a858107ee 0x14562d985a30a29 0x56a2e1c5c31221 0x60c144858f0bba) (w 0x15644e280870836 0x1c5c6938a9f0f42 0x1e4439d876113b2 0x14ec1fb87870f12))) (q (q (w 0x70c5ce458f880e 0x169c274888112da 0x261c55484870b62 0x25cc564858113b2) (w 0x6446b833106f2 0x25ca2eec5c31032 0x19d605c848709e6 0x19d441e85dd12e1)) (q (w 0x24444c385c31032 0x1d5c16789108bbb 0x20644b888a10636 0x17762ee87890b86) (w 0x19d6310835d0c61 0x25ca2eeca510bb9 0x17744af46f395d2 0x177425c89708bbb)))) (q (q (q (w 0x1f3a2eec5c31032 0x177449d471f8b86 0x257c2c0884c8bbb 0x1c7e38f89111102) (w 0x1c9636e8aad0e4d 0x195c4b6800b0e3d 0x22ec61286210bba 0x2e46b8971107a)) (q (w 0x9dc4fe80ab0e91 0x1774193836b1476 0x2e46b89730016 0x235c00583790e05) (w 0x6449d400b8bba 0x2e00585c31032 0xa4c15d81a505a9 0x1cc29e87c50612))) (q (q (w 0x6960f28b0c8157 0xbdc06581ef0cd9 0x19c213bcba51a82 0x1c440588107033e) (w 0x171a084c1ef0212 0x33c33e86970e1a 0x29c4253419f81a6 0xa4e18b81e319ce)) (q (w 0x20f216acc89103d 0x22541ef45c38c8e 0xf922e3c32b059a 0xbbc24645dd8392) (w 0xcc43fb42ef8c06 0x1d92381c9bd0ffe 0x35424642b98572 0x644349470d88ea))))) (q (q (q (q (w 0x3141f083e702da 0x62c03d416d8666 0x71c0da807a8e23 0x43402487ae8e3f) (w 0x1bca393c32f0462 0x19244b746f38c9e 0x1bce37989710f5f 0x1ea086c2b90219)) (q (w 0xae607183011472 0x1c9c3a983cf0615 0xc2e0868007065e 0xae618582070571) (w 0xae615c832f060d 0xae436e83cf1329 0x1e0868007065e 0x43629d856f18b1))) (q (q (w 0xae62038a9f188e 0x1432185caf10a19 0x330c37c472788c6 0x34d448846f9865e) (w 0x1be43e7c04913f6 0x46a37cc0071182 0x27ec33381c70182 0x23041978d351222)) (q (w 0x1f3c37c80df000e 0x149a37cc0071182 0x34d44a445278986 0x330a3e7c0071192) (w 0x1f464fd8049065e 0x13140e3480d8f9e 0x37c09080c10236 0x27ec024832f0eda)))) (q (q (q (w 0x502090c80d0f9e 0x64426c84571402 0x39c05f80ad18b6 0x2fe19789e10986) (w 0x338410380230eee 0x1c28b8bab1a96 0x48419780e713d6 0x1316533812088af)) (q (w 0x2a26cc02315cd 0x34d4073849d0a56 0x27ac3be84570242 0x115e09080e7065e) (w 0x29cc10380c1017d 0x484262832f08ae 0x8c0398baa817f 0x2fe09080e7017e))) (q (q (w 0x39e19e85fd0685 0x48630085f90681 0xcf609681290e45 0x2ce4265871d1805) (w 0xc2c0b3850c8687 0x71c024809f024a 0x24940c380ac82cf 0xca4071806f0182)) (q (w 0x2f8c2a08342830f 0x261c0d0840708da 0x2524057873b0ec2 0x130c08d87870f12) (w 0x1f6c02684b514b6 0x38c0ba806f1222 0x62c430831f11f6 0x1d22026c1ed0f66)))))) (q (q (q (q (q (w 0x61c071804d0906 0x38c5d5832913e6 0xca407183070cce 0x194c19489f31276) (w 0x1343268970809b 0x2782026c32913e6 0x58a08dc3290986 0x234c3268971065e)) (q (w 0x1e9a0b1c85d000e 0x24344ad85a9180a 0x45c6ab83ee82eb 0x234c3268971065e) (w 0xdfc1744117800e 0xcbc3be8cdf0d9e 0x1c469864d12e2 0x1f444b84117822e))) (q (q (w 0x45c00388d30c9a 0x8ca08bc16310ba 0xcac22041638576 0x2aa0c3c85d022e) (w 0x2ae42e8187064e 0xe640a803911a5 0xcac1844187822e 0x5d449b41a190ba)) (q (w 0x2bb44a281a1045a 0xe6c15f887d0656 0x61c16689690ea6 0x1f5a0bac0ab10ba) (w 0x140c00841a1896e 0xcac0ba82328613 0x3122185c18710ba 0xc32193c4a50b62)))) (q (q (q (w 0x118c2f785f10b2e 0xd0e46183e4861b 0x21740ba832b02b9 0x6241f2415d830e) (w 0xc2c1038b6d00f6 0x21741ce81750656 0x25c20aec15d030e 0x6264b7815d0c96)) (q (w 0xdfe2e386f312d1 0xf944b4898b0db9 0x20e462486490b3e 0x12941bf835306f2) (w 0x25bc30d89370656 0xc344b4437f92e2 0x25bc195864907ca 0xdfc4a2872512e2))) (q (q (w 0x25a2186c32b1186 0xc3440a437f8c92 0x5740ba80ab022e 0x217418582070312) (w 0x20c44b940ab830e 0x5d638d888082bb 0x61e43381cf10f9 0x15642ae828903fd)) (q (w 0x7b458580728313 0x10ec21b842080e7 0x21f4323887e839f 0x61c1ce888103ff) (w 0xc362c5886c8617 0xd0a1f7cc3f0685 0x191c440443792ea 0x115e32c83428883))))) (q (q (q (q (w 0x29221f7c65907dd 0xfbc41f83230aee 0x7fc4408b07033a 0x21c45b586090172) (w 0x7fe0c3887f10fa 0xc8c2bb8a0710e5 0xb34349883f15da 0x21f432b887b03fe)) (q (w 0x2dac05c887f09e6 0x190a0ffc871030e 0x115c0178693032e 0x191c440865710f6) (w 0x3240ff8305040a 0x7fe0c3887f10fa 0x21f40ff8b6d0881 0x1a4a0ffc18710fe))) (q (q (w 0x21ec220c5dd13e6 0x191c32b86591102 0x21fc43e81ff0ff2 0x191c0ba41ff830e) (w 0x21fc0ff818710fa 0x6de0db869282eb 0x121a04cc09907bd 0xc2c0ba41ff99ee)) (q (w 0x21c46a4887c82eb 0xf840db83de8617 0x162c1918b34836f 0x5d6185817488af) (w 0xf8a185c39d0881 0x13bc59e44418d26 0x61c19281748907 0x61e2d0887682eb)))) (q (q (q (w 0x31c41f89cd0421 0x21f418d860d0b16 0x21b443d817510c6 0x173432384c59102) (w 0x16ac24189870f12 0xc6c00c859f0c1a 0x132e0ba886310fa 0x33cc210801703d1)) (q (w 0x156c0fd886d07ee 0x17ac2f885c108b6 0x113441f82cd0d82 0x27643c3876101ea) (w 0x18643c887170f12 0x5d4431860d0636 0xb343de853b10fa 0x21f407a844d107e))) (q (q (w 0x176c16685b70422 0x1c3c07a844d0b3e 0x5e41f84cb10d2 0x5c0f4c65710f5) (w 0x21da00bc88110fa 0x18ac0ff42118b4e 0x18643c4898703ff 0x5c10885b70b06)) (q (w 0x21f418d860d10d2 0x191c265817510c6 0x191c43e401790fa 0x191c32b84c4889b) (w 0x1a6c4c387890b9a 0x6418d8187002e 0x21f40ba88630c1a 0x151443b40178b3e))))))))) (q (q (q (q (q (q (q (q (w 0x442998592830f 0x11b443984c306b2 0x219416c8187134e 0x724199874506d6) (w 0x196c30c862910ce 0x21f40ba88630c1a 0x1cbc43d80170ff2 0xf920c3c9870f12)) (q (w 0x219c4e681c90f2e 0xc3c18c8315107e 0x167c0ba886310fa 0x5e43d80170ff2) (w 0x1d12262c9291039 0x132e0e4833306d6 0x7fa28bc65b10cd 0x19644408017030e))) (q (q (w 0x1604436401790fa 0x21f43238016830f 0x18342bb89b0802f 0x18342bb82f103ff) (w 0x5e108801685e3 0x5b2108c65710f9 0xa8c114416d837a 0x7dc10b85108a57)) (q (w 0x1f411483590d42 0x34c0d6808910e6 0x29345ab81050a6e 0x1e4c4c686830daa) (w 0x162c0218af70f0e 0xc6430687b910da 0x5d4431886710fa 0x15dc0f682548113)))) (q (q (q (w 0x34c35b8a0705f6 0x13dc437852d10e6 0x1fe404484dd05ce 0xb645b587450666) (w 0x5140e182bd10ca 0x218c41f83190c1a 0x1964108887b02ea 0x191c440865b10ce)) (q (w 0xc3443e408990fa 0x102c0b58864842f 0x18643c489870f36 0x2204044881d042e) (w 0x21ec32d864710ce 0x183441f83190422 0x5c43e817510c6 0x261c52f88768113))) (q (q (w 0x5d4431860d0f12 0x5ae436801710fa 0xbc666844310dd 0xb3443e816b14b6) (w 0x59a108c86d0112 0x1fe435084c308c6 0x844187831b07ca 0x21f416685671186)) (q (w 0xd64044817510c6 0x59e43e85170a5a 0x82a108c51710f9 0x21b4207816b14b6) (w 0x21920b5c16710fa 0xe5c1a98b6b187a 0x5ac18783e507ce 0x59c439846d002e))))) (q (q (q (q (w 0x5e0448211059a 0x1fe4281831b0785 0x67446181c90ace 0x21cc2368211002e) (w 0x5d4431860d02ce 0x1134440401790fa 0x2f5c40e4017802e 0x204443286a106be)) (q (w 0x2261988353119e 0x196443e801703d1 0x1cdc622401790fa 0x1a8467b84f308c6) (w 0x21dc44785dd16d6 0x2dac3a841679102 0x61c0b3416b903a 0x18840b580b90ff2))) (q (q (w 0x273404488cf10ca 0x191c32b888110f6 0xef400b887d0cb2 0xda2044c8770662) (w 0x21a43dc82d905b6 0x145a0b3c17510c6 0x2192044c87d0112 0xd4c1b586310c42)) (q (w 0x61e16e879c82d7 0x5600a801d044d 0x1faa0f4cd4f0fe5 0x5b43fc80bb0166) (w 0x13cc43d881d16d6 0xce426e84ef09d2 0x2adc67a8b6f08fe 0x261c10880170f72)))) (q (q (q (w 0x160c30c878913b2 0x1834044883f0632 0x85e43e817510c6 0x9562ff847103d1) (w 0x207405989290ff1 0x11fc27784f30fe6 0x84443487b904aa 0x18643c489d9130e)) (q (w 0x22441f83190b06 0x21f40ba88630c1a 0xaf600b8217003a 0x2cc05a84c50ff1) (w 0x187430f870e85b7 0x269c0b3863085bb 0xccc3fc80b905ba 0xb6c337816b05d2))) (q (q (w 0x11ec1fe85470a92 0x740ee82bd08fa 0x1e1c3c4879b042e 0x21a43dc85830c32) (w 0xc6400b80af0c1a 0x5d44318089107e 0x21dc10883bd10fa 0x191200bc87d096a)) (q (w 0x2dc0844089805e 0x2d5c52682fb035a 0x4143c3898d05b2 0x2de3c98683020e) (w 0x4262b68a3513d1 0x5e43f801710d9 0xbea0b3cbad0dfd 0x2b0c4c6873b05de)))))) (q (q (q (q (q (w 0x5e00b887082d7 0x22720bacb310fdd 0x21e40ab41ad8156 0x79c0ef85b304c2) (w 0x1ad44c48cf3138a 0x12d424387390e6a 0x138c23f421187ee 0x15dc29c421788de)) (q (w 0xfdc5b3854c857b 0x16cc2d189870b02 0x11434586c685b7 0xa2c14342dd8312) (w 0x123c0c18096850f 0xa4363847500d6 0x15641448d550312 0xfea177c609080e))) (q (q (w 0x16cc38e430d8b02 0x34d42c743398b46 0x14ec3c387611aaa 0x18241e4810886d3) (w 0x60c24743c38952 0x16cc3ec86810a3e 0x15642a5841b1a1e 0x1d844ec87171aaa)) (q (w 0x1e1c3c487910e76 0x12a429d86090b02 0x60c28f43c9880e 0x1b1c1f6815500d6) (w 0x3554254818905de 0x101c30485590512 0x27642d4854a82ab 0xc5430c87890792)))) (q (q (q (w 0x78c254866702aa 0x14ec2ac828903be 0x1e8420385810c12 0x1714364818882ab) (w 0x146c3328653062a 0x1c5c4ec87911a1e 0xa240aa80870e26 0x18242c087a10ab2)) (q (w 0x78c20384a90a76 0x1a34022415583be 0x19942d9832108c2 0x152c20d80870a36) (w 0x1d844ec87170f0e 0x14ec2c087630ece 0x21e20384a90cce 0x146c18a832105b9))) (q (q (w 0x1cfc39d86bd0f0e 0x78c0ef808702aa 0x12a429d86090b02 0x1d046344087880e) (w 0x7e432983c504ca 0x156433281d10d0e 0x1c5c16e80450f42 0xc7c19087610db6)) (q (w 0x1d543af875d062a 0x21c1e1854f0212 0x12a429d86090b02 0x16442e24045880e) (w 0xf143b7826304d6 0x199436282890ca6 0x1b6c0c487a10ab2 0xec00983150ec2))))) (q (q (q (q (w 0x2c9c08487550ebe 0xc0f3830d0786 0x14ec3048581008a 0x1d4a001c4070952) (w 0x4e1f083e70742 0xc1201dcce7002d 0xdb400b40458d76 0x5561638016810f)) (q (w 0x1f9a0c1c45b0a25 0x15f405d80b309de 0x276469e847f16de 0x6261fb846d130e) (w 0x1cec3b08ba31a4d 0x11fa0e8c613080e 0x322c12a41f984aa 0x1084389898713b2))) (q (q (w 0x161425b83f71722 0x322c0fc42558086 0x12dc1fb898713b2 0xe3450f41f98b0a) (w 0x5dc4bb426385b2 0x2b8c5a9417782f6 0x216c32b885e82f7 0xa2600c880e84d7)) (q (w 0xb1e007800d07e1 0x17c428983850d25 0x16c431842dd8a4a 0x1ea431c42ef8c36) (w 0x328c4ad430d8dde 0x5ea1c2cb8b06db 0xde40b6417b89ee 0x5b626e84f31066)))) (q (q (q (w 0x1f2a1e1c60913dd 0x119400b43c586b2 0xfb645f88108793 0x1ffa1f8cc4d0915) (w 0xc6417843fb9a6a 0x102e5a2880885e3 0x205a226c53b05e2 0xaa439144658cb2)) (q (w 0x28f411481eb0502 0x405087cd0826 0x19ac35186bf01b2 0x1b5427084ef0e3a) (w 0x7dc17d81810f26 0x18643c3898d1482 0x101c30685770632 0x540c38bbe8003))) (q (q (w 0x7dc20380010902 0x1e4c36a8787131a 0xc6430c8789130e 0x2004402860d0aee) (w 0x15042a185ff0f5a 0x1d842af88090c02 0x102c30c82f10f0e 0xc643068817089a)) (q (w 0x241a000c1f70aee 0x213c49f4015818e 0x327417d838101a6 0x257c00a8787131a) (w 0xc6430686010a76 0x2454178401583ee 0x43238659002a 0x1d84683895c802b))))))) (q (q (q (q (q (q (w 0x17341264015802a 0x183400a878701b3 0x600085770632 0x186200ac06b0561) (w 0x1ae2bb83190c1a 0x1d84683865912b9 0x52035c06b0f0e 0x60611284f50502)) (q (w 0x28a0c3cd07120d 0x146a035c06b0962 0x243c051c407181e 0x15dc18c860d03d7) (w 0x5a140c94703ee 0x72419982b1973a 0x27644648ce70817 0x24fc68387630cb6))) (q (q (w 0xa0403580011286 0x276467389068827 0x15dc0fb80a30ec6 0x2e7400b860d0632) (w 0x1ac00081c90666 0xa0420980a3030e 0x183418c857703ee 0x2764162803a830f)) (q (w 0xccc683876315d2 0x724140818712b2 0x25fa01dc00100d6 0xc642bb81f70146) (w 0xec20982810c1a 0x28e32d88d08077 0x5a01dc6570075 0xccc162418786ee)))) (q (q (q (w 0xec0f589468503 0x183418c857703ee 0x48c05381248077 0x7ae574896a814f) (w 0x12d44888647121d 0xbc629d82f1049a 0x2b3c50280c91855 0xbac2ee88890702)) (q (w 0x104e19981c90436 0xb4434980e51855 0x724261821b0826 0x2ba44ae44138666) (w 0xc641788413089b 0xbc601d806b0002 0x48c07286930899 0xccc1518229006a))) (q (q (w 0x1a641548b4281cb 0x8a63a6874f0cde 0x8a4282863902b9 0x4b40958129047a) (w 0x20ac3df8121067e 0xd4c1bb8379002e 0xf941f388890702 0x17e42a1802b01ca)) (q (w 0x7fc683855f0c02 0x1c543c387ab1a52 0x263437286ef0cf6 0xccc17886e30dce) (w 0x15dc18c860d0392 0xec261848903ee 0x235a015c00100d6 0xaba072c02b148e))))) (q (q (q (q (w 0xac07281218ca6 0x4423188d08057 0xea4356871f0cae 0x426188a3109e) (w 0x1ac01d802b06b2 0x118c32b88b481cb 0x4442786a1072e 0x426180e50392)) (q (w 0x1ac01d802b06b2 0x32420281b281cb 0x7dc16c8499092a 0x3920aec3590986) (w 0xc64306815d0cb6 0xec01580010aee 0x152072c95d00d6 0x1da4375884f0702))) (q (q (w 0xac1ac80e51a0e 0x1ac01d84c30632 0x34c41740018002 0xdec44c402b8fea) (w 0xd641c586e90056 0xaa40ad402b8c86 0x9c400b403b8556 0x1ae123801680ab)) (q (w 0x11d40528743091d 0x296170812b0162 0xba44b483790145 0x28e19a80c512d6) (w 0x28c40980191269 0x5a072c33111a2 0x19640e1412b84e6 0x25a44b585f711a2)))) (q (q (q (w 0x23441bc801282b7 0x28c40989350032 0x25a40f580e502b6 0x28e43588d08027) (w 0x4c41b835f12d5 0x56e32c896881cb 0x174a0aec1eb12d1 0x113c39741b38172)) (q (w 0x22d20ffc31b17fe 0x56c4b540e581ca 0x256465987d682b7 0x242c25a8013106e) (w 0xfb40ae401392d2 0x1884009801706ee 0xcc449a88b512d6 0x4e0ad80e50146))) (q (q (w 0x1442051cb890c61 0xcdc11c40e58986 0xe041c9865482b7 0x8a64fc801682bb) (w 0x196457488cf11a1 0x335c46842478cb6 0x4c123896884e3 0xe5c320401392d6)) (q (w 0x9ce1af8247916a 0x602178caf71215 0x19c42a985490b5a 0x120458084870fc2) (w 0x1dac1398295169a 0x1a0c36a89870f36 0x250c3c9878906b2 0x25642c481b30b9a)))))) (q (q (q (q (q (w 0x12e447887e5131a 0x2344009885b0646 0x13cc05c860d0032 0x60649a8ae90cb2) (w 0x12e40c0878705e1 0x4c42d8323126a 0x12e417841818c1a 0x1834009885b0646)) (q (w 0x91e16c824684e7 0x5c41f186710a55 0x213a14ac78d0702 0x23c414a807d0d42) (w 0x10c30683230972 0xd64123801310b6 0x2a4a14ac01911a2 0x13740c142f18166))) (q (q (w 0xa541fc83c10842 0xde432c81c306b2 0x1e1c4c6801911a2 0x1c5c3c489870daa) (w 0x10c17885890f22 0x1e4c34188371216 0x216c191818104e6 0x60649a84b90026)) (q (w 0x6446882471359 0x6044a187830a06 0x9cc3c3898d0e76 0x24d4009885b0646) (w 0x25642d685ce8303 0x60e306801310b6 0x19f20c0c18103d5 0xaa4152866f02e2)))) (q (q (q (w 0xefc47581e1140a 0x7dc02184a71152 0x18dc0c2838e82e3 0xb642ae84090f06) (w 0x1bdc38580190c02 0xaa409c41858516 0x61417d80cf0d2e 0x1e140f0866d0516)) (q (w 0x1022067c1db03ee 0x327417a855d01a6 0x76c336870b019e 0x33e0fb878503c2) (w 0x281417d8ba50309 0x13d45bf8037033e 0x12e40b880cf044e 0x1a0c3b0873b0002))) (q (q (w 0x26343c287930daa 0x7dc2bb85cd0f0e 0x2ba201bc3230c1a 0x23440c0889b04ae) (w 0x33e00b89350032 0x27640678ce712b1 0x15dc30485cd0f12 0x24d4009885b0646)) (q (w 0xde437d8ae8819f 0x10ca09cc01911a2 0x12e409c88370b5a 0x242a0c2c7890273) (w 0x4e435481050086 0x6144038b6d0192 0x4c42d83230972 0x7c400c88d1064a))))) (q (q (q (q (w 0x4e600c88d1064a 0x33c09c8531002d 0x6446881811136 0x7e44854185926a) (w 0x1e240c2883709e6 0x24d44ac88f10fca 0x201a0c2c01310b6 0x5c1bb81850e36)) (q (w 0x226c19280cf0272 0x2344009885b0302 0x2d42067c9350032 0x33c4b54139807a) (w 0x12042ff8b1e819f 0x242a0c0c98713b2 0x216c4ac85890b36 0x22d427986210026))) (q (q (w 0xd4c1bc836b106e 0x724140801716c2 0x5c0c1890a830b 0x7240c282811136) (w 0x204c2eb896b03d6 0x24d406782fd04e2 0x27f41b58098819f 0x25a20c1c39118ca)) (q (w 0xdf400b4185819e 0x76e1618016833f 0x5a0f0c371002d 0x16e400b41eb8b76) (w 0x89e13d801683e3 0x5a030c061002d 0x9d400b406380c6 0x95e13c8016848f)))) (q (q (q (w 0x5a129c25904a5 0x92400b4271857e 0x9ce12c85be8493 0x1a2125c24b002d) (w 0xad400b406984b2 0x9e6164801684eb 0x5a136c26d002d 0x17400b426f84de)) (q (w 0x9ee4e8801680bb 0x5a140c9f5002d 0x2a6400b428b856e 0xaa636f8016852b) (w 0x5a15ac6e9002d 0xb1400b42b79006 0xb0e5098016857f 0x5a162c3b5002d))) (q (q (w 0x351400b42c998f2 0xbf6619801685eb 0x87a1b8cae5002d 0x88c00b421f84b2) (w 0x9fe12c827e8447 0x5a1bbcc07002d 0xa8400b437b8712 0xace15980168543)) (q (w 0x14d21bec52f002d 0x148400b425984b2 0xe3e46580168713 0x5a1c9c529002d) (w 0xa2446640178056 0x13bc17887ee8057 0x1aac5b78b4716f2 0x261c4ec81f91916)))))))) (q (q (q (q (q (q (q (w 0x10c25b86cd0da6 0x744685428987ee 0x746236853b07ee 0x29aa006c00d0ad5) (w 0x24c205dc3ff0176 0x61c174402b8056 0xefe2cf8b46876b 0x221444880190ff5)) (q (w 0x11c405a848087f3 0x183418d80f687ff 0x36007800c81ef 0x17b2007c01310b5) (w 0x6448044098522 0x15e45ec4413900a 0x205c00c89388867 0xf843e984e6889b))) (q (q (w 0x11d60f58746889f 0x113c27382d10ca9 0x2fcc636444f86d6 0x11f61b3832688f7) (w 0x96a0d0c3670341 0x16d212dc6550396 0x2c408144818cee 0x40e32c89728163)) (q (w 0x14342898509098d 0x322c17887f28917 0x2454247c9d9130e 0xfdc0fc804309de) (w 0x209c450893b1222 0x160c19188fb0fe2 0x1e4c341878912be 0x218432d88d7100e)))) (q (q (q (w 0x12564b889730016 0x1fc427981f91221 0x201c3c4895f11f6 0x25c44b9800b10c2) (w 0x125624a883d1276 0x30940f185b10ac1 0x160c19284190562 0xd9c2b044a792e2)) (q (w 0x25c2258c1e30b62 0x5c2081c4950206 0x5c6021831705e2 0x152c4d384770c61) (w 0x18242b6853b0b62 0x1e243cd89d90f0e 0x20e441584779066 0xb6441d862106ba))) (q (q (w 0x2084199830b103e 0x18942ee44958996 0x125418c881b059a 0x20dc199830b103e) (w 0x125641d88390cae 0x207c166839d07dd 0xc3c191831b1036 0xfba262c83b1072)) (q (w 0xfbe1ce8325059a 0xfbc40d8ce71065 0x20ac3c489d91076 0xb6423b43ef9072) (w 0xfb441083530c42 0xdc40d8331119e 0x131441583ef103e 0x20943d884950fea))))) (q (q (q (q (w 0x20ec41c8657106e 0x2904198881a806f 0x72c40f82d90562 0xe5c350839d1042) (w 0x20ac3c3898d0702 0x2d0441743ed9072 0x17442818359002e 0xc94461881f0ace)) (q (w 0x1cec1f681b707c6 0x1fd4262882b0f0e 0xdc5b582b302aa 0x20ec41c8657106e) (w 0x20ec41c883d0cb2 0x28a441c883b0c8e 0xca437040179072 0x5e00b883a806f))) (q (q (w 0x1f9a1f6c9831071 0x152c05084ef003a 0x2dbc60d8b990856 0xbe425a83f70b3e) (w 0x183416c88290bda 0x1a8440f869308c6 0x1ec41c0839d0742 0x261c3c3898d1076)) (q (w 0x160c415878913b2 0xbc00488211072 0x191c41e87df002e 0x20dc41d80170cb2) (w 0x2641983ed1072 0xb440e28b070b85 0x208c3fa881f0426 0xc3c18f83230632)))) (q (q (q (w 0x20ec00b88390012 0x289c41c4009906e 0x1a8432c8462803b 0x20f401785ef0fbe) (w 0x20ec41c82cd003a 0x5c41b80091036 0x20ec32b88391306 0x136c27f40099072)) (q (w 0x2b7412982a8802f 0x3f40718349038a 0x27f41098d21040a 0x761b5839118ca) (w 0xe3a004c0091059 0x1684391425388c6 0xfb607e80268553 0xd2212dc25b036d))) (q (q (w 0x6ae1c88c650356 0x257a1f7c3bd1379 0x240e484f3094e 0x196408188271032) (w 0x25cc418878915d2 0x1256494800888ef 0x2ba20e1c1c30011 0x129e4b888190206)) (q (w 0x129a262c5b10b9d 0x1fc427880091252 0x1e244ec898711f6 0x257c00588611062) (w 0x129e48889711276 0x40c40c86590815 0x131425385a712da 0x24ec23b88a10eae)))))) (q (q (q (q (q (w 0x21844b9891112be 0x25cc07489710016 0x1243ba400b92e2 0x3a638f8125023e) (w 0xd3a081c6850f31 0x29c079447791b6 0x6f400440a78092 0x6f621186d681e7)) (q (w 0x217a211c4170015 0x83402244a78cb6 0x191c005404580f6 0x3145368008841b) (w 0xb6c27844db815e 0x138632b800e85b7 0x159c2318355002d 0xd6426180110a22))) (q (q (w 0x4b40948480802f 0xcfc1a08631047a 0x120631086f10f3e 0x11fc42583f710ad) (w 0x1a8403e84810e66 0xd4c3da88470702 0x11b425182d909e6 0x216434944e790a6)) (q (w 0x210400b84e707ca 0x61c42e826b0616 0xdac42183790012 0x1a4c2ee426b90be) (w 0x26fc135820c8617 0x1fdc422885f10ba 0x217c42e86590e06 0x12740fd8ab884d7)))) (q (q (q (w 0x68442b44e78fde 0xf120d0c84b0c42 0x195c00781a1041e 0x68632c820d10a6) (w 0x9ac0d0832710ad 0x217c00488430c42 0x21140c3837906d6 0x217432d885d06a6)) (q (w 0x2a0d0c85110be 0x101c3b8420d8416 0xc9e32688d284d7 0x23020bdc14502f5) (w 0xfdc59243c58826 0x2a0a209c53b0ade 0x2142278c56d0c12 0x177227ac8450032))) (q (q (w 0x8f419e43ef87de 0x134a19ec33f1842 0x1bb413144ff8172 0x145e0e48aba8a0b) (w 0x18621f5c5cb07d5 0x78c64a4115822a 0x14865c588568a37 0x14a638f84c30eb5)) (q (w 0x1452295c11b1191 0x276416d451583ce 0x1fba16dc4b5130e 0x9a4296c23f0482) (w 0x11fc05e80b502a2 0x1b6c33f89d51a5a 0x12d42a8875f0eba 0xfa0a8c46d07ee))))) (q (q (q (q (w 0x101c209403f871a 0x14be4ad8945121a 0x14c627785af0c61 0x1f7a072c50901c9) (w 0x1426193800b0702 0xd04121812d0379 0xdac1f041bd867e 0x113446a42438666)) (q (w 0x14d618d888a8a67 0x15229bc32b0e49 0x9ee13d82711496 0x134c2a985310551) (w 0x1e6c5268b57169a 0x1e244c68683130e 0x12e42e687870f26 0x159c4618017100a))) (q (q (w 0x281c005890306b2 0x1964279835f0c8e 0x23643e4890f0c42 0x160c18c860d028a) (w 0xaa64258907121a 0x281c32385770419 0x24344258903081e 0xdac12d44d389e6)) (q (w 0x14e65c5890c8a63 0x150648786471219 0x240c0d984cb1009 0x13cc4868397109e) (w 0x150c38444cb921e 0x18c421d820b0806 0x261c3cd84b108fe 0x18643c38789134e)))) (q (q (q (w 0x128c23680bd016a 0x5c481840f09a6 0x23643e4840b0392 0x86c486860d028a) (w 0xd7c31082d909e6 0x243c29c84cb114e 0x201405c82a8802f 0x132c453821b002e)) (q (w 0x242c2a0800b0a72 0x5ee0bd8008802f 0x1a92154c35d116d 0x155c0db440386d6) (w 0x341221dc3250dea 0x16f2265c6311456 0x19a1e7c6dd079e 0x113a269c0fb0536))) (q (q (w 0x198408d444f8666 0x12840e84539928a 0x13cc29c890d03a3 0x234c00582fd0012) (w 0x15c44b78329064e 0xed449b895b022e 0xca41da45418652 0x5ce0b980088a87)) (q (w 0x94a2a2c66111a5 0x31142cf8c93005e 0xdb448683f70942 0x13cc31085390a8a) (w 0x67c0f08009116e 0x13422988e106a6 0x150c19388d30016 0x45c10d8329126e))))))) (q (q (w 0x94e2a0895b12de 0x16c469819d057d 0x16bc11488b70cc2 0x14ec4e28cf90b3e) (w 0x114145807d07da 0x23cc325800b13e6 0x73405783290fd2 0x31400484f319be)) (w 0x19744b4811706da 0x262439c86b512de 0x24dc48684db0e6a 0x5b84a6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544996034964021289),(1,299612623073551259420485754925),(2,14794586003383372529668),(3,106115154387097),(4,1277980),(5,2080894),(6,128657491853377),(7,16107044904),(8,999917878492004448),(9,16107511920),(10,277317913421027124641863434246),(11,3914782381090928258536990906327069),(12,5704785945),(14,58337570707452372272226406),(16,257522057164194992526507319301),(17,1630311),(18,29015916919841163728584713),(19,140203907137638),(20,163424407381515613989675089924),(21,12886147172),(22,1144045712696524903),(23,140203907735654),(24,15973531750),(25,15973269606),(27,824246703007883400),(28,12886147192),(29,2555858464787174035735602555764742),(31,93696437038111870893350937),(34,9408668240539561476240),(35,124824727087445609443172371),(37,10201727113),(38,824251101457096769),(39,62870636630567371377090700),(41,132506990280785),(42,846773498378551340),(44,27404360062709431466254141568975897514718521327620),(45,55314001491543326997315628),(46,86321394720812),(47,16107110465),(48,112709673787436),(49,112710479093804),(51,130855172620390),(52,112160656171053),(53,102816082649132),(54,819750800968704103),(57,886420382720331309042683936869),(58,132507192090726),(60,869299194305142953),(61,11678236816),(63,703177749821777115434740514833),(65,5679545161548999289758971408359432),(67,106115557187628),(68,1148550411030347878),(75,846787561231138974403494821961),(76,7121298999747529728151),(81,2535603290470436162648533088305172),(82,2393542236974530723470984396062739),(83,534854781291855228594036088977),(84,930967483902535827544567259161),(85,12281905192),(88,693273020434023943173495242771),(91,2311091582478672528854426255300722409159078514342546702342),(93,7221379649562506678158899602989061),(95,100616656592982),(99,113643491687322365911826457),(103,16107118704),(104,7969961828124573556832),(108,13872496543862660464665),(109,83567246254121),(114,8117553798958835507296),(115,11584834534455803985946),(116,534845714311278601930317922400),(118,2687559694748693130134704436667499611173494820),(119,16107151425),(120,93698798207825464135139350),(121,88520954478620),(123,299612924825390811113144598553),(124,140203773485158),(125,132507191599206),(126,100616522457190),(128,69288058043845675819494334707592798214),(129,115153394331016221266690073),(132,299617156619224849215849431076),(134,13134545706773861965860),(138,2474753588802159896548129982840882),(139,100615582580776),(141,968374535467466848),(144,12885942393),(149,1062952877965000748),(152,234970917024642749074449764047382063738605271225860102),(153,8120991809),(156,732891937394493123879929847825),(158,120409073926299),(159,7010605021755530477612),(165,102762421323925919248326729),(168,741808666474515009852708887067441803436170799817081200646),(170,132504104607788),(173,869291496448401544),(174,421982206481765260794455178283709081264132),(177,1085468676608802974),(178,6936795488423919403036),(179,3122224118154710326504808592136288386691571732),(181,4605268599770385954129057959335842446661853206),(182,596745435251616389849626157141),(184,231996580779697435255797483281720234697492899828015110),(185,8117414157133011845148),(186,3791270979592454923379585587350416290236907524),(187,6937351633872806265005031616159775),(189,1053963817161850908),(191,171523084062913874105412274322123570733081),(192,69288200038047991198418368947961536532),(193,106115422945463),(194,1966192),(195,12953559084),(196,69288544861294173836373964811992768518),(199,106115624263846),(201,1148550408748621968),(207,12684861484),(208,12684951592),(210,732891939054749630109824786437),(212,864783497633407033),(213,58337607614451870141317223),(214,8053506088),(216,1085473624411103334),(217,299612924972964776347204558873),(218,88521357598816),(219,8892199942722308997216),(220,1032474637598514425730978979908),(222,28683330122368432716989370272080975888956438888477),(224,88521223315552),(225,106113677393948),(227,88520954880096),(228,106113677860960),(229,106113677795424),(231,99135939067030405934293000),(232,631380855907338113887001813065),(233,10957852425724612870180),(234,130869835760325128897200163),(235,1022569000003632902621381337123),(237,132503030800428),(240,12685107244),(244,266421884743309767550128267707200571510412394715201540),(245,132507057627180),(248,132507057872940),(249,96218610196582),(250,2535551286409799707734708096147464),(252,69288544831580892699687180014222254086),(254,93695551342179360338010153),(255,20771662187723578574947115142087942169),(256,4605427863882617449442227972480394058388668471),(258,100617059360870),(260,96218475946086),(261,140203907399782),(262,132504439734374),(263,92367097765991),(264,90552633032897281908797070198822761335526795728027654),(265,869295343665283174),(266,819750800968704162),(267,12544195846072802246685),(268,140203907080294),(270,6957158679035360798901875314835497),(271,864783491727204389),(273,55617339971801877559967788),(275,1062952877964754988),(276,1062952328209129516),(279,65288230010875998232559764),(282,2535603288355037357259617449910313),(283,8892159406476096749704),(289,869299194237812889),(290,16107118689),(291,1062946280492335148),(292,102815814148140),(293,129205167022124),(294,84),(295,1058452027922145455),(296,1058450378654703779),(297,824242854381420588),(298,20771236185315939186819436293623324678),(299,1062952877562101804),(300,1080961228623568941),(301,8892199941622730260576),(305,11585127268431583174698),(309,8376927351593282970459234548105238),(310,97318255829036),(311,130303604662316),(312,106114751733804),(313,130307833036845),(314,106114751782956),(315,534975390778039690110999172711916677152772),(316,132503030603820),(317,579414275993167908674080931884),(319,15906594861),(320,1085468676608557100),(323,108203214755541699262930991),(324,27130518086549058105626707653042281859200667820038),(325,132503030710316),(326,20771662155537440301522509057554456636),(328,12819243169),(329,309516143387771241327747211289),(330,6936818041613072826412),(336,106115624149036),(340,837738258221211693),(343,105561640083520),(344,1085473625417711660),(345,9408924951217557413932),(346,106114751643692),(347,65893984296366659362512940),(348,2393579379407613862448666138411030),(349,132503030800542),(350,38387859348749458099068969),(351,1148524020200898604),(352,122610379333728),(353,104466155257900),(354,855787295844098092),(355,128657491853511),(356,1085497816954929196),(359,113643491687321266400198681),(361,828759099802173449),(362,106115086336028),(365,69288463701942478093005484225485578246),(366,596758433676464350735444525152),(371,121509793472608),(374,20272816273999630697617865738530775090),(375,114852638899389978756218925),(376,693273021504043200133357264904),(378,106114214690860),(382,101165607100460),(383,3456909541808766084312813264041275620852162610),(388,972891879459520607),(389,72844901930778954537574496),(390,95207594317150802842206270),(393,100059920670745),(403,12885942392),(412,14499631789826468495405),(414,28683330122368432716989370272080975888405676294150),(417,7121298997547969658976),(424,108505556953960742480445465),(426,132505178579040),(427,8744815142966249611408),(428,140202699579488),(436,62642262883220053145554774862628200513),(438,8053923881),(440,92919269892140),(442,140202699612256),(443,1085498367919071276),(445,1085496715362746412),(446,7121289990349184565292),(447,131949919182968),(450,860201),(451,6789194548328386511001),(452,8707723493685641617452),(453,140202699120736),(455,8892402629995650072620),(457,77076142290422957595164716),(460,16108069083),(465,2474709017821999043587487962570774),(466,122609976205408),(473,1144019871287689398),(474,106115221323820),(475,72846599040244785240850534),(476,96768366002233),(479,13135149190774270533667),(480,102762089264516543759458309),(481,13208413752811003355206),(482,12886147144),(483,421969742433686649593598532539770254524420),(484,1085498365838499884),(487,72846488364283942812442720),(501,1085497268340514991),(502,1148550408412880998),(503,7121298993148379004968),(504,2474746155116926106275314494128178),(506,262473817026188621641226010630),(508,105565331324982),(509,105563317854232),(511,12544200349672429297683),(512,262470492258837264976979705860),(513,1067482317256638651),(516,8892402629995650343073),(517,1085473623336812588),(518,179227241136199),(519,1753287),(520,8892159401528294359193),(521,267426182052135882470611034182),(523,1148550410828300384),(524,132504104689847),(527,122610379268192),(529,1085487915176083552),(530,309521885859327508242703425577),(531,999913477223743581),(532,7010586999660439847014),(533,299617156803692288304013049892),(534,14698168466),(535,15771910290),(537,886400735498758529248056123433),(539,477902285929814555622150176864),(540,13134550210374026240036),(541,1085473625686335584),(542,7121289990348714746001),(543,126941195970631135958433804),(544,8892199942722308800670),(545,132507124736176),(549,1148536115768270944),(550,10201563201),(551,132504104689817),(552,12885696576),(554,122610378874976),(555,89464975092333711976595481),(556,122609573568608),(559,812120101421584147895967424520),(560,12396716473473078755344),(561,132505178087520),(562,83571004678168),(563,121510599204960),(564,114912656490593),(565,7969961814377993535590),(570,72846525442434516950286376),(571,7896053243094186147991),(572,693273020434064475570141577233),(573,3732399173046652174771722352402452),(574,309521885785477477703784570905),(576,4683326648162352073037307008824012457335980038),(577,102763306844202650837819412),(578,20771378184468201260301011912183021588),(581,8117553795110544801888),(583,20942127877801342499805418542037062466754122152300100425154566),(585,7047274537),(586,12953264156),(595,92367097438248),(597,2474709017821999070609635818225705),(599,20771662145633013145300801646731165741),(600,1032479775533247787902085439517),(606,2454463747326773832219255046905881),(608,121510061940832),(609,119311441272928),(610,2535600817613004168800486174335017),(613,172884214057992276577132182656278799507497),(615,2089338279360887780989009563893801),(616,68177842020457),(617,1085476374666666086),(620,8191327264456335106151),(623,427415755685924351888863206407067406483460),(624,131949784932392),(626,108863933456486),(627,15568573320699444839655006693706813212773870327685043449806852),(632,36573991003988746660413476),(634,105564390883353),(635,121510732996704),(636,122610110832736),(637,121510666272865),(638,14832336993),(639,1022641234502095135462077472793),(640,309517654213071936775535353876),(642,15237582595026074394666),(643,1148536115432972441),(644,1085473071366455359),(645,299617156877488278945871241272),(646,990910679237263456),(647,999920078052008032),(648,999920078052130912),(649,999920077515260000),(650,269901457261869364899290955782),(651,7121289985950198472800),(653,299612623073542252220425543721),(654,1144036915530088606),(655,103366958029716727928602697),(656,92367097765988),(657,51509674088281491799233474916081860612),(658,8892267498364174385248),(659,9408807860375689306208),(660,64986551989824697419333728),(661,58035191538965291373084736),(662,1825605051164074658084740332044292),(663,64681959054405741650288720),(664,1085473625619234912),(665,12886147196),(666,819721657467215897),(667,968380035039043728),(670,130854166012006),(681,7708157486397265593743519800328212),(682,2150158270166174178968100162125830),(683,869299743725199456),(688,1032479775680835256241600561188),(689,130853226438758),(690,132506923352166),(692,869298093988061344),(697,140200686051478),(707,534980375038277396597455464525083279769606),(711,513166747051290671220402105835452795265030),(714,255046176052557030302132092969),(717,20771662145633012960815346511126167597),(734,1085497264380715104),(739,8892199941622461702240),(742,113643491687322916472946713),(743,2454463748535847225786474837680169),(746,8892321554207039815776),(748,819752450236145826),(750,7121298997547969486944),(770,12581228962302216781874),(806,8523808833),(810,106115691405456),(820,207996898847158477818741964804),(822,14499438098204019703812),(823,14647012050793696116740),(825,129659803073003585993244677),(826,14020088505352482938925),(828,2454429084098647435464511446089748),(830,1783450743219552262),(831,3514709),(833,3547417),(836,99136972084698533870510148),(839,777463219122592087540249108499),(840,3166831053069703132748883200831401373210902534),(841,132504104607902),(842,1765436344710070278),(843,163424709612943488351884935172),(846,3763523139640452431888),(847,15827869416879370706970),(850,1067482317055295675),(854,140200551866512),(857,13245325242711339671577),(858,3547421),(860,1148550407473356902),(862,3481929),(865,6287861433851449305176072557559812),(872,3088681),(874,3547433),(876,2535558722512516134796365530431500),(877,3547437),(878,106115691372688),(882,3449143),(886,3383611),(889,17047617649),(890,1085473625686335648),(892,824251650809995336),(896,3547457),(897,101709120864280),(898,299612925304997155877719146516),(899,8892199942722308677728),(902,103367511432038939214929939),(904,105015038714000),(906,3481959),(907,3514697),(910,1769972933713297474),(911,95668317397088),(912,3481969),(913,262470491963644309505084358662),(915,8892321554204019794016),(918,732891031327407791653662302216),(920,250093207523047756379608817689),(921,3449173),(925,3383639),(931,1053962173263708200),(933,100061262946358),(937,106114751733918),(940,3449189),(944,3383655),(946,106114550341785),(953,267426182052135883570458206230),(956,1053962173263822902),(957,2474709017822220544144454808125460),(958,10872832120),(959,130855172096039),(960,10872832124),(961,12617996332616766644249),(962,93696104703966974746763283),(965,3449209),(966,51509978324425546537373823031492870148),(970,1053962173263904832),(973,3416445),(976,13208332683068834390054),(983,8523808881),(987,14610105065593773359110),(989,421999318507076684953045063958087699079193),(991,12482740282),(993,869298094726135952),(994,828762948562657382),(995,117657945710681),(998,2454463747326441790830877889462292),(1001,1085473624947957913),(1002,12618536781614682906631),(1003,20771662145633012813227876524625338397),(1005,65288783485260202073383065),(1007,140203907334246),(1009,12544200349122673844244),(1011,30529029805961730265759748),(1013,59152755433118627688743013153593409540),(1015,262470491963644302907209203716),(1032,869299194304995424),(1050,1085498366040023198),(1060,309516143387856812470385877033),(1082,15973662822),(1084,2150123604822501335320604474130436),(1091,15237830327094399754299),(1111,8892330561403274535008),(1121,106114550341728),(1122,11437553315291949621286),(1136,103366375186580),(1137,732891031327367254858969456648),(1141,732891937394538162075562434568),(1150,128657491853432),(1162,8120901657),(1211,6937351635686232000508412083757078),(1213,307045704102735697493482971192),(1219,3416405),(1220,3481957),(1222,3383607),(1223,15385071002865149583433),(1224,72237302682620305099563049),(1226,828759099802067089),(1228,3088695),(1235,15237560108916392214578),(1237,864759852764209197),(1245,101715094208552),(1250,13134568225872584286281),(1251,13909259411126936551492),(1253,15348236069759424856120),(1254,797230050293841964),(1259,102258675392541),(1260,3416421),(1262,11437553315291949621270),(1265,255046176864330879080394727460),(1268,13134626772667739963428),(1273,1148519072331456665),(1281,8053858369),(1283,36573843380488864300204052),(1296,103367511432038939215175702),(1311,732891636823294734149783724068),(1318,93696104717478324525719593),(1323,1085497266528592041),(1325,13872496535615048327224),(1327,56494644284607460445651103933912252436),(1329,693272114366956623696335413268),(1331,118210252169369),(1334,102762421346442267177754644),(1340,819723306264944699),(1342,968358592548864147),(1343,812119194395164532798566768648),(1350,267426182051991750787713015844),(1360,62870636635070971071570060),(1366,855785096552505513),(1368,2535603290470436162649633740783636),(1369,794689),(1371,107598235323379625314517013),(1375,121510666272797),(1378,117659958976631),(1379,995415926924345531),(1391,881516071130456509336536031252),(1392,1085498366912733360),(1395,8191327264457341984921),(1399,963853891261898837),(1403,113643491687314119574618153),(1405,65976671051801),(1415,15237474508084322050083),(1419,8053989441),(1423,107598382910851810972770345),(1424,18611139252880031170941630281695674372),(1428,10330573028832560971783),(1429,7221379648655221950059385349939220),(1435,1531272257522393108),(1440,12618117933655130808342),(1442,684613669787181080),(1444,6937054557281139471574780321914962),(1446,693273020434064475570141560849),(1449,128657491853436),(1451,93696104717478324525588505),(1454,732891939054749633958316810245),(1459,1531274456747122755),(1461,106115556016156),(1463,12544348970109601751108),(1464,122060219670551),(1469,693273020434028447872634224648),(1474,13134563722822712401961),(1475,14056833363716612964420),(1477,8121032745),(1479,703177749821822150881258446868),(1482,232759024658453856363122933785),(1484,7221379650771432515789579843346473),(1485,107599010100150317097525289),(1493,100616455266454),(1494,693273020434064477219677478917),(1505,869298093987987605),(1506,103916398542876),(1507,272378244514514779922241994774),(1510,2190757759251544686370865824809028),(1512,292182262422707962826025648148),(1513,19607897928538539447156311339269521416),(1514,7121289990348245041297),(1518,77076105410446709979668638),(1527,15384998937023700680772),(1528,13245176624473392693316),(1530,982944339723124794798035222532),(1531,118780098020886115820675078),(1535,12544348967910376710169),(1540,84630747620963331917119496),(1542,1032479775680781205898776838204),(1546,65288746528717261757423752),(1547,299614134341569300789526421540),(1548,2454463747326441660207795185958948),(1553,12819226787),(1557,65288783417701809146478736),(1570,20771662155537440301522509057554415676),(1572,2535603290470288584192343247396889),(1575,215511124738119),(1578,941353489002733713),(1579,15385147574504645165116),(1581,999917328065290387),(1583,102762421346442267177754649),(1587,102762421305909871135760404),(1590,31133566489239492302782484),(1597,869299193969320086),(1598,299614134304675812642107269161),(1605,1032473428561955796012945842181),(1609,16107110509),(1612,105561505800256),(1614,11437427216151650689062),(1620,128657491853384),(1637,1053962173263577112),(1639,1085497816954896428),(1641,8892402628896809681016),(1643,16107118657),(1646,869298640253190172),(1647,89070710726776),(1651,13134644787066249257001),(1654,65977744941157),(1656,125732122559045669837373448),(1660,107598235323386772274356229),(1661,92367097700392),(1664,105565330546729),(1665,1396149973103861767),(1666,93696436957031684236566569),(1668,8191327264457341788313),(1673,89070710726780),(1675,89070442086428),(1676,83571205742649),(1683,12618036868861838139465),(1685,8121032807),(1686,102762421305909871135793181),(1687,864791195288535097),(1688,819723310023057465),(1689,100060390498361),(1690,1040449),(1694,12544240881519320178708),(1702,824241753258901528),(1705,65977476358213),(1709,824247802519543932)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2268676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234c45b81ab0039 0xca41a9836506be 0x7600481170436 0xe9c1c883270015) (w 0x42c1ee413f827e 0x27cc2b9839d056a 0x16a085c1870652 0x25bc12980c5003a)) (q (w 0x25bc1f680ee80b7 0x1f8c29389448357 0x1e7c399890d0046 0x17c20e6c937015e) (w 0x3bc2cf84630516 0x1140d581cd0c62 0xc9c469800b009a 0x13cc08b821b0652))) (q (q (w 0x337c00e8009126e 0x22dc3108253018a 0x7602d896f027e 0x42c205837f0015) (w 0x25bc129805b003a 0x2f74013401d92b6 0x2512022c7df0432 0x7444a2405b8896)) (q (w 0x8c2b786610896 0x13cc326800b121a 0x2b40c880888217 0x1df403d80e10a32) (w 0x7cc20782810092 0x24dc08580270416 0x337c4ad83710012 0x9e4b7864d0016)))) (q (q (q (w 0x193400583bd0089 0x105c1e488fc8113 0x45e1bd802f0326 0x22409fc1e105d1) (w 0x133c02d41ab803a 0x227416c83830cc2 0x22da0e6c64d0016 0x6ac01181cd027e)) (q (w 0x25bc013885d1a5e 0x337c4ad801d077a 0xed44694027921a 0x222013ccdf004e) (w 0xe0c16c8d010956 0x22dc31088d3113a 0x42e08586b8827f 0x1654236840500b5))) (q (q (w 0x224501813f0357 0xe0c085885d1a5e 0x22dc49b800b05b2 0x61c0f0832711a6) (w 0x25bc00e889d05d2 0x9c17e800912b6 0x4fe0d584aa8217 0xe0c3108ab3008a)) (q (w 0x25bc44e88b705b2 0xef4680864d0016 0x1b43308116808b 0x9241a48c2303b2) (w 0x7410d804503c2 0x9c4b7893712b6 0x1d7a022c64d0016 0x49c4e281570d6a))))) (q (q (q (q (w 0xa541a7859f00a2 0x45e0f082490452 0x49e1fb84a10ef5 0xb64310866100b6) (w 0x24340118117116e 0x11442e81db0d72 0x227432683650016 0x13cc057895b003a)) (q (w 0xbf4004810b126e 0x2a013c02712de 0x61c20582b30c96 0x9e4b7802711a6) (w 0x234a022c65f11a5 0xe4c15f405b81de 0x234c0c3865d0de6 0x25bc085c96901de))) (q (q (w 0x17c4694117804e 0x7404481170666 0x17e08b833311a6 0xb643108661027d) (w 0x17c4b7813f8706 0xc3c00e889d116e 0xc9c00588d31376 0x17e4ad81170666)) (q (w 0x95c047c08f0d59 0x55e12482c50452 0xd2412b808f0255 0x19841ba8010811f) (w 0x23f405681110016 0xd1c04880610efa 0x92c46986ad0712 0xc9c005808f04da)))) (q (q (q (w 0x1df409e82b68223 0x4ec3be406180c2 0x444161806100f6 0x1ac0ab8cdf12de) (w 0xccc193800b011e 0x64c16b4061822e 0x44413c80ee8223 0x23c0358061044e)) (q (w 0x234c19a805f12de 0x45c19983270016 0x1862de896880bf 0x2c5c09f808912d1) (w 0x78445b896f0113 0xc3c00e889d00be 0xc9c00588d31376 0x17e4ad81170666))) (q (q (w 0x7444e833b0111 0x2c46989bb061e 0x256c08b8333064e 0x280c469401d92de) (w 0x25ba044c1170666 0x11608b8333008a 0x2c4b48417199d 0x27c137834e811f)) (q (w 0x44289811909ae 0xdd413c81c708c6 0xb0c162813c813f 0x333c044809f0d5a) (w 0x22dc0f0804512d2 0xccc193800b003a 0x7649b805f022e 0xd74486836d095d)))))) (q (q (q (q (q (w 0x1a3a022c4e90c42 0x1c8c337824105c2 0x9c402a405f8cfa 0x141c44b4089830e) (w 0x182c306800b127e 0xb3428b409f8c0e 0x4661ac800a8223 0x117a09dc3730011)) (q (w 0x69c0ac4085810a 0x74c112413d8172 0x256c486836d07ee 0x63c04c8306827f) (w 0xdd40054099864a 0x64e25082b882af 0x5ae25680d302d5 0x106c389862b17dd))) (q (q (w 0x128c1fb84070826 0x2334460846d1a56 0x6ae46a88c911a6 0x736442831b11a5) (w 0x7320e8c31f094d 0x12dc1e041cd8626 0x82e148838883a7 0x1e20fec31103f9)) (q (w 0x185c386407986d6 0x60e19281828433 0x2a20ebc2df03ad 0x182406340a98646) (w 0x8a62508772818f 0x64a04bc60b012d 0xfa420041938c26 0x3a619780e88497)))) (q (q (q (w 0x4f2129c6130865 0x1294624413d89d6 0x9b630685ce84af 0x142a137c58b0979) (w 0xa0c01d428b8c26 0x29606680a48077 0x9aa066c17902ed 0x183426241778c26)) (q (w 0x3de25680f682f3 0x402135c4b514bd 0xd9c3eb41018966 0x5b6274816c8507) (w 0x163a0b5c61702d5 0x340c13b42918c26 0xa56309836884ef 0xbfa0c4c4a10311))) (q (q (w 0xc5c14442b3879a 0xade1ae84808513 0x84215cc35b0679 0x12dc0b8421186b6) (w 0xafe1d3800a82e3 0x2a161c63b0015 0x1724005402f805e 0xb862e8800a85af)) (q (w 0x2a17ec39d0015 0x146400542ff872e 0xc4e1d7800a8623 0x2a19ec3ad0015) (w 0xe84005434f873e 0xda61d5800a86b3 0x2a1b8c3a90015 0xe2c00540f981f2))))) (q (q (q (q (w 0xdd6321800a86e7 0x2a1bdc63f0015 0x18f4005437f8c82 0xe0e319851c8017) (w 0xb21c4c6330765 0x18cc1dd402d8c66 0x4de09b80088717 0x2209ac1350011)) (q (w 0x18c004416182c2 0x316062800880c7 0x22061c0c30011 0xdbc004437986f2) (w 0x6ee0dd800886df 0x220dfc1bf0011 0x174004415f82be 0x6be0d7800880bb))) (q (q (w 0x221c8c4f70011 0x70400442e785ce 0x67e0cf80088383 0x220b7c16f0011) (w 0x5140a0400982d2 0x1960a280648283 0x13f2034c14500d1 0x10242864145828a)) (q (w 0xdec14b807b08c6 0x1c420b4c2d70b3a 0x143c1bf851105c2 0x14ec14542978016) (w 0xdea145c5c1005e 0x25c018439385c2 0x103c23f872f0e76 0x25e23684a307ee)))) (q (q (q (w 0x23021cbc1f1071d 0x140c26e88cd012e 0x93432c81191192 0x195c468864705ae) (w 0x182c10e88cc812f 0x233210ec4070946 0x5a21cec59f138a 0xaec1ce85ed09f2)) (q (w 0x1cf44ec821d108a 0x128c1b985030a3e 0xb5c08c88c908da 0x25c460840f0062) (w 0x46432b88d105ae 0x25e12686590c8e 0x103c32b820d11a1 0x5a632c86470232))) (q (q (w 0x110c2e083c31199 0x87438a88450576 0x5a428f84070e7e 0x128c1b985031182) (w 0x93408c88c908da 0x191c0ab80970f2a 0x25e32c865711a2 0x5a60e083910a25)) (q (w 0x23340e086b30785 0x131c008818b00f6 0x93432c8489080e 0xbc17085c106fe) (w 0x195c46880970016 0x62e07a88c10c8e 0x1ca4073812d0e39 0x108412384610476))))))) (q (q (q (q (q (q (w 0xafc01a808b1146 0x6a40e68237139a 0x16c42d785a1061e 0x296c0f6859f0c5a) (w 0x26243c4855b0a96 0x261c37687610d7a 0x14ec243872f0e6a 0x13cc05c88cd07ee)) (q (w 0xe042e08659117a 0x93425a860906fe 0x2c01788c10aea 0x191c32b88d1012e) (w 0x1e52045c07d01ea 0x7040b4851305ce 0x12740ca807b0116 0xdfc32c818b1192))) (q (q (w 0xbc01182d705c2 0x195c46880970016 0xfdc5f8408b8c8e 0x11b420388cd0786) (w 0x144c26184dd1192 0x22c3ff871f0022 0xbc17085c10cb2 0x195c46880970016)) (q (w 0x93446084b50c8e 0x65424e81aa8117 0x22c22d846300f6 0xdfc170802f0046) (w 0x234412680970016 0x22e32b86470cb2 0x103a04bc31306fd 0x3e400580670232)))) (q (q (q (w 0x10c5bd8a6281f3 0xafc1bd412d896e 0x62e02e817282d3 0x19e20b7c05d02dd) (w 0xc20e0c3f703c6 0xaa44b7421d858e 0xc4188840e846f 0xbc349835906ea)) (q (w 0xaa627d841e848f 0x2b842f7800b09aa 0x2572123c02f048e 0x95440a43118c8e) (w 0x1fa44ad890d10ba 0x65424c439d91e6 0x1ec55f837907c6 0x13042318467081e))) (q (q (w 0x82401882a909f6 0x13041f142098bde 0xa6c55f84fb06f2 0x8262f78209042a) (w 0x24404d8bc30011 0x17bc0a2837908d2 0x21d2048c20909ae 0xa6c1c581950932)) (q (w 0xb8c1f2409b8caa 0x118c233809b07c6 0x82426a80910982 0x95a048c5ef048e) (w 0x25bc4a288150c36 0x23f43238b528137 0x251c2c18a06828b 0x826323885f12ba))))) (q (q (q (q (w 0xf5423184c70021 0x135426b8ac70f86 0xdac12d844f028a 0xccc2634215888a) (w 0xfc4cc85cc848f 0x217c45c89470b06 0x18443238311102e 0xe3416c8102807f)) (q (w 0x251411b881505de 0xfc4b7895b116e 0xfe26e85db02ca 0x2bbc4a284a51029) (w 0xfc0f881448207 0x26a01fc4450722 0x26e4b788b706be 0x191c10480b9102d))) (q (q (w 0xfa04dc59f0136 0x13741de809b06f2 0xccc1988325061e 0xe0c12380108137) (w 0xd5c461839508c6 0x854218824f0d4a 0x26e126809b06d6 0x1fda0a2c0c505d1)) (q (w 0x2ac2104c3190636 0x25bc4a282370c36 0x40c01f80af0412 0xac4166814505d2) (w 0xef40b281c307ce 0x9342cf84dd0bb6 0xfe04d843b0a62 0xc8c42081a10875)))) (q (q (q (w 0x8561bc843a8207 0xc8c18b88d3113a 0x8240814247863a 0x91e12384f510ba) (w 0x8240d4821505a9 0x111455f8247102a 0x95e17e837e849f 0x8240d487fb0c8e)) (q (w 0x93c26a8817102a 0x82408181a884b7 0x10ec13f81868207 0xc7418b88d3113a) (w 0x93c12d810310ba 0x93e26b8abe8413 0x7212dc19b02c2 0xaa62228abf04fe))) (q (q (w 0x2afa0a2c3790289 0xaa40a242e389aa 0x2afa154c209061e 0x109407c4357888a) (w 0x22dc08f86210602 0xdec00582bf0582 0x165c4ad80f3018a 0xd8c13f88fd06ae)) (q (w 0x234c1938d2f003a 0x13744b7885d0552 0xaa6104830f088a 0x2352180c27f157d) (w 0xaa40e883578116 0x102c18081448553 0x1f6c185439f888a 0xe9e0718c7a8743)))))) (q (q (q (q (q (w 0xaa2171c2e30021 0x8261878209073e 0xdcc2f785970059 0x93c0cd8077083e) (w 0x6d42228c15045a 0xc3c07184290606 0x93c0cd42a98412 0x6d422282a90582)) (q (w 0x57c174424f81c6 0x3a20afc30f02c2 0x140c1608bd1015e 0x93c126815f0336) (w 0x10a437c84070952 0x137403b81b501c6 0x86c05580bf0c16 0x196c3ca40778412))) (q (q (w 0xc3c03b816281d3 0xc3c1c38209040e 0x1de10480770576 0x48419e83130821) (w 0x86c0558007061e 0x1e5203bc0770412 0xb841ba400d801a 0xbf41f2834308aa)) (q (w 0x586166843682bf 0x1e020b1c2cd0771 0x2ac0b182030c8e 0x316c26341638436) (w 0xb340af802302c6 0xf4436e84630022 0x171c187807702c2 0x3ac24d419b8412)))) (q (q (q (w 0x1354160838302c6 0xe6c3e280230336 0xc3c166815f02c2 0x2352075c0770412) (w 0x191c1b941619a32 0x342cb85ef0576 0x2ac22284d5083e 0x3ac0b082090436)) (q (w 0x118c025416380ee 0x2a025c5ef0472 0xc84466419b8c8e 0x165c0cd4203901e) (w 0x8e610d80ab02c2 0x1d8c4ec89c50789 0x66c2e0823300e6 0x8e413981db049a))) (q (q (w 0x11142cf82030ada 0x1dc0758161061e 0x86c055860902c6 0x178c29e40738412) (w 0x82418780730f8a 0x1de418a879480e7 0x3ae211821c80ef 0xac20b0c121064d)) (q (w 0x7cc0b081639186 0x9cc0ed830f0466 0x11140758209088a 0x107c0cc883481d7) (w 0x5820cdc00b06f6 0x19a101c5ef059a 0x38403d840f03e6 0xc3c060811f01ba))))) (q (q (q (q (w 0x158c0e683fb085e 0x7ce55f837881bb 0x118c23380dd07ce 0x66c10185e70982) (w 0x824039830f088a 0x20d206ec0eb0862 0x2052075c1b50982 0x7343ff87fb062a)) (q (w 0x8b40ec842e836b 0x65c08f81230182 0x2a091c30f0022 0x48c16081cd82c2) (w 0x3ac2cc85ef0576 0x107c0e641238412 0x7cc08841238246 0x10c42228123039b))) (q (q (w 0xd3c03d41238412 0x34c446a41d986b2 0xb34187804a83e7 0x1cc091804b836a) (w 0xde41f341238412 0x12c10442038386 0x3ac104404b80e6 0x11ec44b40eb8096)) (q (w 0x6ac18a8d331126 0x2bc1268273003a 0x1ec0ca811f092e 0x107c23184670536) (w 0x1cc2f7823308b6 0x48c187802301d6 0x3740258209088a 0x37413981da81bb)))) (q (q (q (w 0x37622282090246 0xdd426a807711f9 0x48c03980dd02c2 0x9cc2054077888a) (w 0x1114091804b00ee 0x740b181b48097 0xa740398273061e 0x82422285970466)) (q (w 0x1de025830f0bc6 0x7cc06ec65b0115 0x1cc139816300ee 0x11142cb8233053a) (w 0x12c18785e30412 0x31408982e28097 0x14ec64e889680e7 0x1e1c4c687610ab6))) (q (q (w 0xe240178d2b0c32 0x127c087825b0702 0x170402584450022 0x65c11740778bc2) (w 0x78456280770582 0x1ec03982e90a52 0x178422282810092 0x7b438f840b004e)) (q (w 0x1b4090802e80e7 0x1b6205802700e6 0x1ce42f8001113d 0x215c42982911095) (w 0x222c4e2889680ef 0x27643ea80770002 0x18643c387890e76 0x2b14090802f041e)))))))) (q (q (q (q (q (q (q (w 0x170424f84c3049a 0x3ae69a802e80ef 0x4426a80e916a5 0x12c222859f00ee) (w 0x102c01385e10b2e 0x178c38f806d0466 0x1de323807280db 0xa7407d82e10466)) (q (w 0x178c2e0802700da 0xc9c0c381b6804f 0xa7c07d82e100ee 0x64469406d8b82) (w 0x196c2264077902a 0x3ee323802e81d3 0x211446a810f8002 0x9341fc807701d2))) (q (q (w 0x9c2e0806d02c6 0x15b41a8855a80db 0x2354323802f0a76 0x3a403b85c10ffe) (w 0xfe401580770c1a 0x7b414e8163049a 0x12c013806d0466 0x188462b40278bc6)) (q (w 0x1734451878906be 0xdfc304856d057e 0x1ffc46a8647005e 0xe44126802b01d2) (w 0x167c26e800d09aa 0x362cb804b088a 0x12d400884d51951 0x263c487402b893e)))) (q (q (q (w 0xac32d897a80db 0xb84017871f0c12 0x11142cf824d1a6a 0x342f085970096) (w 0x10ea006c357004e 0x7401c40e9830e 0x9cc01380e9001a 0x2112006c597088a)) (q (w 0x1cc00080278cb6 0x48417585c1005e 0x48e55f82028227 0x5864c3879b0aa5) (w 0x93403b80dd0a65 0x65e38f802a82c7 0xca432d81131109 0x44e0b1800d066a))) (q (q (w 0x18c41f9861d0aa9 0x1b543cd8c0d044a 0x3542af87690ec6 0x130c4a28bc7080e) (w 0x444868493093e 0xbc30a871f03ee 0x13541c8836705c2 0x234c44e82a70992)) (q (w 0x26ec47e801d064e 0x93408988f30fd2 0x12c222859f09ba 0xca42f085970b82) (w 0x3aa06ac00d02c6 0x35446a896f00e6 0x17040b18329066a 0x9ac4ae40d5801a))))) (q (q (q (q (w 0x243c57b8789130e 0x1494126802b0172 0x1cc42f83910c1a 0x205c4b78b53113e) (w 0x170402584450b3e 0xcc419285e10b2e 0xae00680d50666 0x3ae38180010ff5)) (q (w 0x5843c4820f0b99 0xf8c17f884306be 0x2e430480010342 0x121a089c4b90c8e) (w 0x17343c489870e96 0x230c08988410aee 0x12e405c864705c2 0x137407d860901d6))) (q (q (w 0x178c2e0804b0b3e 0xccc1988325077a 0xe44015800d01aa 0x22dc16c8bd281d7) (w 0xdfc24e82ff0192 0x243401184c70086 0x230c00881f70c2a 0x3ee40a80b905c2)) (q (w 0x140437186cd0f75 0x24341a9818702c2 0x1b8a089c8f307c6 0x22dc1af8d0502c2) (w 0xa6408983d9069a 0x3ec016827d053e 0x165c025859f09ba 0x135401585e10bc6)))) (q (q (q (w 0x2174192889d09ae 0x3ac40a80b90662 0x93400680d50666 0xd7c265402d8722) (w 0xa6430d834d116e 0xf641ea88c305c2 0x1374016849f0022 0xac2f0804b0b3e)) (q (w 0x22741c884d709aa 0x934075885d064a 0xb600680d50662 0x1c4c20e8b710209) (w 0x256c0fc83f70d52 0x127c4868043070a 0xbc292809b0022 0x205442e80b9005a))) (q (q (w 0xe4407588f30fd2 0x178402584dd09aa 0x3406a83330662 0x1d1a016c24d0056) (w 0xb447e8779021e 0xc942cb85c1088a 0xac00680d50662 0xae3e38618801b)) (q (w 0x242016c3330bb9 0x9cc158409b8bb2 0x17bc55f84c10862 0x111419882cd0406) (w 0xc0415840d5801a 0x11142f384c10406 0x8dc1c2859a81d7 0x191c42e895b121a)))))) (q (q (q (q (q (w 0x9b448740fb8c36 0x25bc082c85f12ba 0x4424f80fb021f 0x5940db81d90332) (w 0x9fc55f83790876 0x14940aa82d10d26 0x176c29880eb0bde 0x34222859f09ba)) (q (w 0x3ae06a824d077a 0x127c04d825101f5 0x137401f80d10066 0xf4c2f38693001a) (w 0x2afc0b2810f04e6 0xf5c2ed844504fe 0x5540758325077a 0xdec2cf824d01aa))) (q (q (w 0xfe075800d07a6 0x35422280910065 0x3401f80eb064a 0xfe48a8b448067) (w 0x9aa048c2c700cd 0x36405c8789130e 0x205c4b7895d121e 0xfdc0218cf08137)) (q (w 0x21744ad890d03f2 0x191c47987e9102a 0x2bec40a40d18136 0x57403c403f807e) (w 0x333c149823710ba 0x10ec05c81650722 0x19fc1a981d3090e 0x1d746228603131a)))) (q (q (q (w 0x27141fb8bcd0eaa 0x256c486861b0a76 0x176c4b788f3102a 0xef4025859f09ba) (w 0x257206ac03f0066 0x1864323878900da 0x183c025859f01aa 0x256a036c03f0066)) (q (w 0xcc0368d2b19da 0x35648a8c7c80db 0xe7a036c06d0499 0x3da036c06d0666) (w 0x12e415e40eb85b2 0x205c4b7889f1172 0x1354006800a81f7 0x57603683268227))) (q (q (w 0xb3409141138226 0x44c222885d0662 0x58617f84028247 0x8dc31082350245) (w 0x243429d8161116e 0x333c4b784dd0066 0x44c4ad844511fa 0x7b407c412382ba)) (q (w 0xe140f182a7044a 0x21720b0c363084a 0x165c02581610336 0x1b540ae844511fa) (w 0xd8c31086310f4a 0x256c667812311a6 0x167c26e896f0226 0xd43964161916e))))) (q (q (q (q (w 0x1b3408f811d1376 0x4ec0628c0d08ee 0x2afc1fb80770942 0x234c1b184dd126e) (w 0xb0408c894512de 0x5a4486800b08aa 0x256c0ae812302c2 0x333c47e85970b32)) (q (w 0x12c222859f0226 0x1de08c800a806b 0x182c23689c70c31 0x17cc2fa8bcc8227) (w 0xfdc0dc87890c32 0x257449c8581096a 0xfdc5e6411d921e 0x48e2f985f5049a))) (q (q (w 0x167c26e81b90499 0x5741fb824c82bb 0x137409186190f12 0x48e01a804b0b3e) (w 0xd409184b50499 0x178417081968247 0xfc48180770b2e 0x111448080350946)) (q (w 0x32a426a800a82bb 0x5860918445001a 0x18c40be835d025d 0x1430f869f0d5e) (w 0x140c24680a10fde 0x1f2446c81df0016 0x7c03b890308da 0x26aa002c73b07fa)))) (q (q (q (w 0x1427885610066 0x44c503859f023a 0x1e443c384dd1202 0x182c30c87890f36) (w 0x57400680771206 0x163401a804b0246 0x5842188abf03e2 0x66c4254005888a)) (q (w 0x34ac2c08b8b005e 0x215a002c035000a 0x1401a8b8b0336 0x196c01988cc803f) (w 0x140c0054033806a 0x1e1c39d80331a4e 0x1dc49f860b0c32 0x7c01a84b50096))) (q (q (w 0x167c0258035023a 0x14498890709ba 0xcf41bd4005801a 0xdd41b98692801b) (w 0x34d403688d4803f 0x1401a8647000a 0xd432380048067 0x44c03b8946800b)) (q (w 0x160425a83f7006b 0x24e44b784dd121e 0x11c428a8ab68097 0x276423f848708de) (w 0xfdc30c8789130e 0x243c08e8581096a 0x1fb426e804b0c0e 0x12e49c896f11ee))))))) (q (q (q (q (q (q (w 0x160425a82db1395 0x181c0bd890f00db 0x24e4025802f00ea 0x25bc47b87ed09ba) (w 0x243c28d89388097 0x40c025885f00eb 0xe8208ec96f102e 0x1d40254123879e)) (q (w 0x48a03ac85f12de 0xae2091c1c90066 0xe0431186010b66 0x57c2a78b850aa2) (w 0xb4437689890616 0x1cbc39a807d00de 0x11b44f1847f0426 0x130c49c894707ee))) (q (q (w 0x13744878123093e 0x78c2c188f70fda 0x51418c889f0876 0x1d422788b9061e) (w 0x1d608e896f10be 0x12640d88127128d 0x734060842d1272 0xd5416c8623015e)) (q (w 0x65400888b9023e 0x243c0cc8359072a 0xcdc1f28007113e 0x4760e48075059a) (w 0x118c03d829f0bd5 0x13541c182c28247 0x4be01980110bda 0x1a4c0aec0330be1)))) (q (q (q (w 0xf94019812302bf 0x48e0e48337059a 0x2574091811d0815 0x24e40a589468247) (w 0x261c091849f0986 0x48e4ae890f09ba 0x52e019846714ad 0x116c0b0c6890565)) (q (w 0x24e40af82d907ee 0x102c227811d1172 0xcdc16683e50222 0x1c44f860d0392) (w 0x1b8c4b7890f0b02 0x4764ae814b0e26 0x25bc08e84b51271 0x1f0a08ec123121e))) (q (q (w 0x19541628781026e 0xd22091ccdd00ba 0x299c4a3406b80d6 0x4de303860b05fa) (w 0x37c0bb80fd0f01 0x31ec4a381ed0192 0x37e17e8a67031e 0x85c0a8414b8e5e)) (q (w 0x25742d481e307ee 0xde46a6890f0296 0xc1c45c8353030e 0x227c17e81830132) (w 0xc8c18c864f102e 0x199430c88d5061e 0x52e26888f70fda 0x1e1c268864f01bd))))) (q (q (q (q (w 0x1c42f81370296 0x4de17e83e481bf 0xf920a5c02f06f5 0x3f46ad415185a2) (w 0x3f617e818f18f6 0xc8c16786d111c5 0x29e445c415f8086 0x1e345fa87b682c7)) (q (w 0x29340eb813902ce 0x1a0c3c3898d03c6 0x2a0b4c7930daa 0x14541354177805e) (w 0x1f343c48471130e 0x160427186790c32 0x257425a806d07ee 0x2bc47b87ed121e))) (q (q (w 0x34220bdc939018a 0x227a0bec4c306e6 0x5ec305860d017e 0x65e2c581c082f7) (w 0x420a5c1d90295 0x4d41a541998392 0xdc4035419b978a 0x66e1b4819a80d7)) (q (w 0xba20d5c33d0609 0x4cc4ad41b58276 0x6e632b89588267 0x256a0e0c1cb17a9) (w 0x1a4c0dc41cd8c8e 0xd640e583e703af 0x4cc46681cd03b2 0x6dc0dc41cd92b6)))) (q (q (q (w 0x256c09988cd039a 0xf8413a88c2839b 0x6fc03d41db87be 0x26617e809883c3) (w 0x7364ad86590399 0x75a104c65912b5 0x256c09988cd06e6 0xdd401781b883af)) (q (w 0x814461813703ae 0x233417e818f12b6 0x95c46641d78266 0x2d0449842058266) (w 0x8142818119127e 0x182430c87870e76 0x256c1918b8b03ae 0xbf418380c90412))) (q (q (w 0x6e20ebc133119a 0x81c4618137059a 0xbf40c781d710ae 0x82409988cd12b6) (w 0x245444b895b0c8e 0x46427341d792b6 0x18c4241893f0b4a 0x7fc0e9804709fe)) (q (w 0x1f7418884f30172 0xb64306862111d2 0x263401189151162 0x1e243cd89870f0e) (w 0x24c418d8907018e 0x61c1a9895b018f 0x8240e6837906d6 0x74e09988cd03ae)))))) (q (q (q (q (q (w 0xbc2f784630295 0xb340e9864703ff 0x82409988cd12b6 0x74e4ad88570372) (w 0x34c30c899905f5 0x81618d860d095a 0x1e4c05b868308f1 0x241c1c2802b0086)) (q (w 0x3d409988e90fba 0x256c256831b0c1a 0x2de458893f01a6 0x31c323802f00ed) (w 0x75c0e981b9016e 0x61c1b583790412 0x4cc46681cd06a6 0x6e44ad40b792b6))) (q (q (w 0x1ec0df83e2818f 0xde4035819b056a 0x4d40e18440839b 0x1704000802e826b) (w 0x256c0ebc37b03a7 0xf8c22c85ec843b 0x215c323821c844b 0x2dc19288970662)) (q (w 0x31c4ad8133119a 0x87632b895a818f 0x8b628980050bd9 0x2564117c1d308c6) (w 0x3dc49f8119043a 0xbfc0ec88b105b2 0x215c192889712b6 0xf541e983810662)))) (q (q (q (w 0x2dc09988cd018e 0x14844ad86470412 0x4cc46680b70662 0xdcc18540b792b6) (w 0x5b415b40c786ea 0x127c30c89310f16 0x2e2c2f680050a1a 0x76403e82d108c6)) (q (w 0x7240a280c70702 0xb640e986590816 0x256c04f88e90fba 0x203c22788b10666) (w 0x27e09988cd016e 0x31ec07186590615 0x203c199895b05fa 0x5b609988cd016e))) (q (q (w 0xccc4ad86590bb9 0x215c16680b7101e 0x23340b68897013e 0x112452b421d8266) (w 0x8242318aa100d2 0x71415883e706f2 0x215c166821d03b2 0xccc0b68897013e)) (q (w 0x4cc46680b7101e 0x17b41618512813f 0x2a840348449088e 0xb44231831910ae) (w 0x256c17e81d9112e 0x4cc46681c90816 0x41d3889682db 0xb342e0802f10ae))))) (q (q (q (q (w 0x256c2ee80c70616 0x71609988cd0666 0x7640b682d10405 0x4cc4668333038a) (w 0xf9c1ac86928267 0xccc1bc81bb07c2 0x27c32c813282db 0x191c05b880f12b6)) (q (w 0x4bc286409f92b6 0x256c04f81b8816f 0x1a4c21e409f92ba 0xdf42ab81da825f) (w 0x6e60ec83e28267 0xad20ddc2ff06f5 0xd6415a41c586e6 0x7fa0edc3e707c2))) (q (q (w 0x2ab44614209859a 0xe4a10ec2fd0656 0xda403d423386e2 0x12840664235853e) (w 0x33403b8944819b 0x142401783cb004a 0x9646980f5151a 0xafc0c983b700cd)) (q (w 0xc140648945081e 0xca40268bab0236 0x9941428025113a 0x263439d87010db6) (w 0x7d42a887550ebe 0x4fc1c283f703da 0xd8c2d880c5121a 0x217407782a703c6)))) (q (q (q (w 0x93404f801d11a6 0x284078837a804b 0x152c0f286010fce 0xfdc2c1842b04d6) (w 0x27644c38787131a 0x12d43068af70f12 0x11c467c81e88143 0x3364ec89870bfe)) (q (w 0x11fc277862f0141 0x1e244c38b6f019a 0x160c30681d315ee 0x2212077c4b507ee) (w 0x1f0407780f191c2 0x13bc05040ef917a 0x1e244c38c0d16de 0xfdc30681d315ee))) (q (q (w 0x3bc3e080f1096a 0x334315847e8143 0x183457b8789130e 0x21142c188bd0f82) (w 0x3c446084b507ee 0x31442288c10142 0x93464c88d1033e 0x14aa050c025013e)) (q (w 0x10ac442860b018a 0x27c46085b102f2 0x2114050821f049a 0x66c03d40a1804a) (w 0x17ba066c19f00d6 0x336066846304f2 0x96012865b0141 0x335c46a40a192de))))))))) (q (q (q (q (q (q (q (q (w 0xd2077c0250142 0x3e4048403589ba 0xbdc031842303da 0x5cc4c681fd05b2) (w 0xd43c388b902c6 0x18340e98af7019a 0x12d41748329113e 0x160c079890f07ee)) (q (w 0x3bc0cf80c5013e 0x28401288d5049a 0x3b2031c02510be 0x251c2078b530c16) (w 0x14442ea811902ae 0x182c3bf8c188123 0x2442618947081e 0x146c25a804b005e))) (q (q (w 0x9340f18583121e 0x27c07788d5054e 0x18c050802501e6 0x2052012c02510be) (w 0x9401c404b8032 0x14ca031c3570073 0x9401c80630cb6 0x1b543bf8456804b)) (q (w 0x18e0af890e8073 0x246469801d01b5 0x34040cf80c511c1 0x24601280910352) (w 0x1ec0928095016d 0x2c00682c1083e 0xb9c47e82d706f6 0x1082005c0f30722)))) (q (q (q (w 0x22dc02c80410102 0x2dbc09d801b09de 0x19fc0b98c6708fe 0x1d7402886db0e2e) (w 0x12842a886d90ebe 0x78c1c2890d07ee 0x11b4479809f0b62 0x251402d800b049a)) (q (w 0x314697804d0236 0x94153830f01e6 0x205404888d306c6 0x25bc4698025063a) (w 0x2c0e8808a8017 0x2c0e888d5004a 0x74442e400b804a 0x2e012800b108a))) (q (q (w 0x2f3200dc08b11a5 0x16c41fb859b0bf2 0x6e00d88d4804b 0x10623684a10049) (w 0x74279804d921a 0x28fc2844059813e 0x53408d83cb113a 0xfdc24286d9015e)) (q (w 0x16c415381e306ca 0x1b3437e865f12d2 0x2434279801d0962 0x27c1b68059128a) (w 0x6c005865b06ca 0x116c0084059849a 0x20602c896e80b7 0xfdc69e81530225))))) (q (q (q (q (w 0x182c30c8789130e 0xdea045c90f0946 0x118421040918702 0x2441e582ad0442) (w 0x1fac0ee866f0e56 0x85c05a80bd029e 0xfdc69e828b0226 0x1e4c38088f70fda)) (q (w 0x34b43c8871713b2 0x182c30c8789130e 0x160c04584a308da 0x22e04f8947121e) (w 0x170401784d900e5 0x22c03b84c30232 0x1640408665019e 0x166126801b0016))) (q (q (w 0xc3c08b804d1289 0x11aa026c96f09e6 0x4642618ae70046 0x45c1b0836d009a) (w 0x1641878d01063e 0x93400d800b013e 0x205432d88168017 0x93400c800b009b)) (q (w 0x9c42e400b8036 0x2e005885f0016 0x92013c2070355 0x13cc1b382830bf6) (w 0x1dc11a837e804b 0x108c16440598232 0x128c145829506ee 0x4c48785810c32)))) (q (q (q (w 0x7cc4a384a30cca 0x1ce00e8ac50cb6 0x2aa040c373012d 0x1e02045c65b0436) (w 0x1ec02480370446 0x22c013871f0102 0x9e1268073065e 0x6440b865b0095)) (q (w 0x22ba013c027049a 0x8c0be4037838e 0xb84017807b0047 0x19940098077006e) (w 0x9c00e84c30232 0x13404f800b0036 0x9e00d824d0032 0x832025c65f0035))) (q (q (w 0x1ce08f80c90452 0x17ba040cb870c61 0x101c1f8408b805e 0xb64310808b0a76) (w 0x13e415d81b5116e 0x22e30b850306e6 0x246020856f02ed 0x144c22d852f02ed)) (q (w 0x1cc045809109ba 0x314486840f0942 0x11b404f85b101e6 0xaec6694073928a) (w 0xdcc0ab802f0aca 0x104048840f0ade 0x1cc279890d128a 0x12c009889d066a)))))) (q (q (q (q (q (w 0x6c005809f06c6 0x2c10d80ab12de 0xc2025c0dd0083 0xc33280130516) (w 0x243c4a383f7081e 0xc272403183e6 0xc448783f7081e 0x2c020804b128e)) (q (w 0xec2001c09f0036 0x164170802f0046 0x4c01b807706fe 0x2fc26181190cbe) (w 0x2c00d896f0912 0x8e12680270006 0x4c1708035052d 0xcd40bd85290cca))) (q (q (w 0x4642c083f7096a 0x122405f81f30986 0xc01180dd121e 0x93400d800b013e) (w 0x93400c804d004e 0x7440a40038036 0x1084281805a8017 0x62439e87130f06)) (q (w 0x2434263804307ee 0x251425287e901ea 0xbfc0e640198afe 0x55403081b88037) (w 0xe8c00c8969011e 0x27c4a280d308da 0xc5c0018b6b0386 0x137412a401990ba)))) (q (q (q (w 0x8e008851108b6 0x9e07a8467009d 0x30c0a18399044d 0x174013817302de) (w 0x70c1ac81d9056a 0x176c001801b16d6 0x70c486802306fe 0x6408c87e911e6)) (q (w 0x6c45b82d90c42 0x25bc0058003049a 0x144a011c85d013e 0x7642318061000a) (w 0x8c4b4815507c6 0xb6431080190232 0x9344b7801b116e 0x2c0018b6b0386))) (q (q (w 0x1404c889c800b 0x2512002c00316d6 0x8dc116817f0232 0xbfc017845b116e) (w 0xf8c4b484210702 0x1d7415182ab0e2e 0x12dc14485510456 0xe1402183f70526)) (q (w 0x1fa44798003121a 0x27c4b785b103c6 0x4d41a54019862e 0x2052011c37905fe) (w 0x93442e84950032 0x1400181c306f2 0xde404c82d4800b 0x90a002c003000a))))) (q (q (q (q (w 0x354c2a8401985fe 0x18c4013c79f0eb2 0xdb400c88b70c42 0x78c2d883670392) (w 0xc04f800b102a 0x7141bf401989e6 0xbfc03588c307c6 0xfc5cc4031830e)) (q (w 0x1ccc3ac8937121a 0x3d427986310f3e 0xd6310835f126e 0x554020c0530739) (w 0xd42cf8c930006 0xc04f8031116e 0x24dc00c80f509e6 0xc6002885d12de))) (q (q (w 0x16c41b384851219 0x6405c803103c6 0x21744b7893709e6 0x262002c005013e) (w 0x55c6654019830e 0x118c1e48397045a 0xdc08c80b68063 0x7241ac81d908c6)) (q (w 0x72419981da806b 0xc40ec4037830e 0xc60aa83e306b2 0x55c0f881eb1995) (w 0x230c1a78375044a 0x204c0e981550062 0x61c01b87f70cae 0x205a018c0050006)))) (q (q (q (w 0xc60018031006e 0x4c2025c4950005 0x86421c80d7099a 0x158452682f90682) (w 0x2634376873b13b2 0x127c30c87870f12 0x140c08c880b016e 0x74c2318693045a)) (q (w 0xb641ae86211026 0x20043d687fd0cae 0xd640ec807d0096 0x16c4306838105fe) (w 0x27c0f185830632 0x7a026c0030386 0xf8c32b881303a6 0x13402581c306f2))) (q (q (w 0x7e01880050006 0x9341368657002d 0xd200bc3190b62 0xa01ac3590d26) (w 0xc404f8005002e 0xccc0634017803e 0x1a4c270401f83a6 0x6841f083e706b2)) (q (w 0x5c3fb81c90666 0x1200bc0050006 0x27c2d48017020a 0x13600b89390062) (w 0x243c49c859f04d9 0x74c34984630bda 0xd640ec804d12d6 0xc40028003013e))))))) (q (q (q (q (q (q (w 0x25aa018c01710be 0x205c018804d003e 0x14001801710be 0x7e01b8002802f) (w 0xc60e18b6b07c5 0xc00f80190ff5 0x94445401f802e 0x226a01bc49f049a)) (q (w 0x125401b80350cae 0x160c00b800305fa 0xd604f801f000a 0x662026c37907c1) (w 0xc2c06383730bca 0x226c01b8333005a 0x38c18580ce805b 0x195c016832d18f6))) (q (q (w 0x27c2c180350096 0xc00f8017000a 0xdcc2f28512805b 0xf8201ac30b018e) (w 0x210417e832d0342 0x5c00181c9005a 0x17942138424805b 0x1a4c1b98375005e)) (q (w 0xb84006403787ca 0x1ff431080371186 0xc9404c818306a6 0x1fec17e86571026) (w 0xc04f802d0fee 0x3600f8017000a 0x128c5a081810e79 0x49426e80af1272)))) (q (q (q (w 0x243a016c5830a1a 0xde24f893901be 0xdc00885030059 0x32403d809d012a) (w 0x299c63d828f128e 0x176c2d48259031e 0xcb40e483e510be 0x1d401a402d85fa)) (q (w 0xcb41f2802d12d6 0x205c44f81c905fa 0x27c00b801f001a 0x25da006c0050006) (w 0x46445684ad01a6 0x195c00240178a06 0x2d74443878c803f 0x18845ab8a4d002a))) (q (q (w 0x1b54681801705b2 0x1e1c3c9898d0e76 0xc8c2c189150c32 0x1e3200bc60d0702) (w 0x293400a8b5d11e2 0x8bc45a82d916ae 0x1e4c4c686d51a06 0x5c48a86190f0e)) (q (w 0xc8c2c183bd0c1a 0xd6415a82ff0702 0x5e0ec81cb00fa 0xb0c1e483970ef1) (w 0x144a016c46302ae 0x118c016803582ba 0xad40e580171136 0x27c001835903b2))))) (q (q (q (q (w 0xb60c383e2802f 0xb4461808700d5 0x2d9c1df8166806f 0x13cc05c81d3044a) (w 0xc8c2c1824d019e 0x1e24341898713b2 0x61c48a86190f26 0x46456283230b06)) (q (w 0x230c13e819d0062 0x12e1b982b5005a 0xe3c1cb81eb0ef1 0x1164025889b05c2) (w 0x55c15a802d1186 0xc00b837f06e6 0xc00f8019013e 0x1d1a00bc00d000a))) (q (q (w 0xb0c23183c9072e 0x7e0ab837303b2 0xb841c7839708e9 0x55c1b988c308b2) (w 0x3c0aa801f005a 0xd200fc0030cae 0xc0ec81cb08c6 0xb84461802c806b)) (q (w 0x55400f803506ea 0xc00b8657001e 0x32744454017800a 0x103c03381ed08ae) (w 0x263436a89d91736 0x18643c387930f12 0x160c2d8891518fa 0xb0c1c0832303c6)))) (q (q (q (w 0x7e17e8119158a 0x118c01786930459 0x7c48a8c7d019e 0x16c41ac81d90396) (w 0x2e6a00fc6570646 0x1cec4ec848d0bfe 0x34c30c87870f12 0x160c44d8943095a)) (q (w 0x240a025cac50646 0x19c0f68457040a 0x18643c9840f0daa 0x74c48a8c7d182e) (w 0xc8c0f185830b62 0x103c01c888a809f 0x31f430c802f0f26 0x12c0278893095a))) (q (q (w 0x16c42818119158a 0x195c19181e30b06 0x27c00f837f013e 0x35401740398006) (w 0x17fc1928b488097 0x1e2439d89d91736 0x12b430586190f0e 0x13e19185831286)) (q (w 0x16e00289150019 0x1a4c02d8c7d03fd 0x140c1b98119009e 0x7c32b83230b62) (w 0x5c01c809f0006 0x33a01cc005001a 0xe41ba804b0cae 0x140018323003e)))))) (q (q (q (q (q (w 0x27c00b85b1001a 0x1cec3c18850803f 0x7fa01cc6190f0e 0x1a4c01c804b8ada) (w 0x214c2568657001e 0x183428183730232 0x1a4c01a40398636 0x92a01ac00306b2)) (q (w 0x6cc21a861f0c3a 0x214c3a386310516 0x8c02c8ac706ce 0x144c26e870705ae) (w 0x152c3cd84f103ce 0x127c30c878913b2 0x6841f185e50022 0x14ec2d882e11186))) (q (q (w 0xe42708375005e 0x210a011c60d0636 0x1e243cd80230cea 0x4426e849f0c32) (w 0x6841f185e50a26 0xb8401788c3041e 0xe4270803506ea 0x16c4001860d0636)) (q (w 0x68404c4023813e 0x5c00f80231082 0x5e00680050006 0x67445c8bad078d) (w 0xc4016803708f2 0x1a0c4bb82190702 0x1e1c3c9898d0e76 0x251c25680d30c32)))) (q (q (q (w 0x140c1b98119056a 0x183442f832311ee 0x2ec49c401f913e 0x261c4ec878d03ca) (w 0x18643c38789131a 0x22e403e891505b2 0x23dc1c082ff03b2 0x8e30683230b06)) (q (w 0xc44f801f06fe 0x5c42f809f0b06 0xc00c800d000a 0xce41fa8c4e803f) (w 0x17fc2398b1f0a9e 0x124424681ef03ee 0x78c069821902d6 0x27645c287870e76))) (q (q (w 0xc8c25686190f12 0x24e2016c5830c16 0xc1c06480359442 0xb444f82fd064a) (w 0x182c30c87870e76 0x140c08c8947095a 0x160c47b87ed0006 0x5c42f8323013e)) (q (w 0xb600f800d000a 0x74c4b582ab00c5 0x227c306802306ea 0x7c016825710be) (w 0x27c002800d002e 0xcdc40a40058006 0x874006c75307ca 0xcdc053401785fa))))) (q (q (q (q (w 0x7e0e5849f102a 0xfdc04084f306f1 0x24dc4a2890d08da 0x27c2d887530a2e) (w 0x1884005835d102a 0x76400f82ff116e 0x1408c8373002e 0x72440a40178006)) (q (w 0x140018017001a 0x2e5449b400d86e6 0x86c4a281ad05b2 0x3408c8503000a) (w 0xc17f88b70702 0x7e0c381c0802f 0x7640028017061e 0x11f449b40238006))) (q (q (w 0xc3c4a28203005b 0x22dc3108023002e 0xc3a9809f05fe 0x341b98119000a) (w 0xc00282a1002f 0xde03c88b68047 0x1d4c0e1837907c5 0xb4001800506e6)) (q (w 0x8c01b8621128a 0x1400680170232 0x80a006c09f0006 0xa3200bc3590ea6) (w 0x8e496890309e6 0xd643a9804902b5 0x2054001800503b2 0x79c07f8672805b)))) (q (q (q (w 0x51c1fe866d090e 0x8f434882b90d2a 0xd045c7823f0482 0x1bb402386b5067e) (w 0x1ccc3cc87a50f46 0x2e427982b70c62 0x24dc2d882d90c42 0x7041a98203030e)) (q (w 0x6b43f488f30662 0xb403e88b70436 0xbfc1ac81d90ea6 0x1404f80030702) (w 0xb4006837e805b 0xc1988004801b 0xde0e1804c805b 0x13cc25b83f70145))) (q (q (w 0x13648680398172 0xc002802d002d 0x14016801e809f 0x1a200fc00303b2) (w 0x131c3a98aa10892 0x4c23185ed016e 0xb0c027801f0cae 0xd643a9800d0232)) (q (w 0xc0ec81cb000a 0x16e32b800c80b3 0x93401285351009 0xc3c1188049004b) (w 0x1e2c2ad861903da 0x18c43cc879f0ec2 0x127c26e87bf0c42 0x14ec00885130b82)))))))) (q (q (q (q (q (w 0x12c231822d0c12 0xd9c02d80130412 0x164027801f0b62 0xd640ec87530396) (w 0x1400182ff05fa 0x1242008c00d013e 0x80420387a105e6 0x1cec40587fb100a)) (q (w 0x7e3fe86210ec2 0x8e45686210045 0x7c0118bff0499 0xac3c38789130e) (w 0xdd4281809f0c12 0x167c15080250f8e 0x46422c87c70bda 0xd4c17081c306ea))) (q (q (w 0x6dc1a185dd07ca 0x8240258079005a 0x27c02d8013059a 0x4400680050006) (w 0xb3402d8012801b 0x34195821d026e 0x4a006c0050006 0x205a008c57b0096)) (q (w 0xe044a380f7132a 0x227c17f88b905b2 0x25bc1ac87530022 0xb6c49c401f83b2) (w 0x144448786e309ba 0x27c02484c30566 0x227c30688f70fda 0x1c12011c1870396)))) (q (q (q (w 0x27c487809b0a2a 0x24e405c88f70fda 0x24e427f8025902e 0x26344c382f90196) (w 0x245430c87870f12 0x46401188170636 0x4400b8187003e 0x22e43a981c105b2)) (q (w 0xe0417f835903b2 0x344b7889f0c1a 0xb404f8003000a 0xc1508004802f) (w 0xdcc1bf401f802e 0x8e0e483e50ea6 0x18643c3873b0069 0x140c1b987530022))) (q (q (w 0x24e2015c96f095a 0x116c28984dd0366 0x18643c787210bbe 0xb34009857b0b52) (w 0x170425683e50546 0xc6c069802b06ea 0x41a009c96f0c1a 0x18643c9868305a6)) (q (w 0x230c1ed829d0022 0xac1ba8013033a 0xc6c30684ad01a6 0xdfa008c81112de) (w 0x205c00889470232 0x5c00f80370046 0x14006889f005a 0x95a006c09f0006))))) (q (q (q (w 0x87409b875306e6 0xc002800d0656 0xc55984508007 0x10c0418456800b) (w 0x9a40a48344801b 0x15c22e843e8023 0x99c042805e8027 0x524094828703be)) (q (w 0x14b41a2833f0022 0x19fc53680bd0026 0x11bc23886ed0db6 0x1d7c3ae87590bf6) (w 0x14ec4e28bcd0eaa 0x1812008c3f709d6 0x4e23782170c4e 0x152c130825f0279))) (w 0x1cd435a8989021a 0x14ec62f83f70e72 0x2f 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,544996034964021289),(1,1032288),(2,1572990),(3,106115154387097),(4,6936696432327499284508),(5,8053424152),(6,3300891437206360556483674089635688362488889369),(7,16107044904),(8,1206592550654937623816935065370807180250115002162650318060336342867974),(9,2393566996984906450592798167416861),(10,277317913421027124641863434246),(11,2109625644956822508892933188722713),(12,106115154034732),(13,869297540875780124),(14,10268639276),(16,257522057164194992526507319301),(18,25257847238321411048373683778123702290),(19,115154612023317060322500644),(20,163424407381515613989675089924),(23,132507191197798),(24,7121298993144553373724),(25,132507057758304),(28,2535603290470768190524463371231257),(29,311994441502340579984106831878),(31,10201276501),(32,4888645075377530125329360933847125),(34,309521281322612706386410577961),(35,124824727087445609443172371),(38,2535603294097803975849573936767001),(41,132506990280785),(42,846773498378551340),(46,79724055724060),(50,112159850864669),(54,164716273751423220453813052654365077381126),(58,596753899208286886129065263149),(60,106115624296617),(61,11678236816),(63,703177749821777115434740514833),(64,2535603290470436162648534027894844),(68,869288197913411628),(76,106115490046078),(77,376371252997081704409269207069),(79,100),(82,292180448849430019954954149907),(84,113643491687321268010688537),(85,12281905192),(88,693273020434023943173495242771),(103,16107118704),(104,1873469509459548299320040397671136539638693917),(108,13872496543862660464665),(114,8117553798958835507296),(115,11584834534455803985946),(116,1085473625350078508),(117,36573843357957120523165721),(125,460568706347336151626936918057),(126,7121267455304791982182),(128,8458014897930269614534136722300934),(129,72843979422403844442103833),(132,299617156619224849215849431076),(133,1080965074028265516),(134,13134545706773861965860),(135,6198664514499535888429),(136,8892199941621522047072),(138,2474753588802159896548129982840882),(142,72845934961949634481586272),(144,12885942393),(145,7121285463106096824348),(147,302088503152122026567689191444),(149,1062952877965000748),(150,693272114366956623696268304404),(151,72844901921771755282833553),(153,7121289990349184041004),(156,732891937394493123879929847825),(160,981886983952621597),(162,106115221364764),(165,1085473622733078630),(168,8892199942722040365201),(170,132504104607788),(176,16473015409773344595667443355354979333324596352433958710337586),(178,6936795488423919403036),(180,155094730749155604711621337397486171028562554580359560281618169860),(182,1085473623337058332),(184,28319895114709159577116284953641639499433720881158),(186,3791270979592454923379585587350416290236907524),(193,12953542839),(194,1966192),(195,12953559084),(197,66497856775233633371127836),(203,2454421652529292074921081639870484),(210,732891939054749630109824786437),(214,8053506088),(215,106113677910044),(216,1085473624411103334),(221,130854837248126),(222,28683330122368432716989370272080975888956438888477),(223,106113677795356),(225,106113677393948),(228,106113677860960),(229,106113677795424),(231,99135939067030405934293000),(234,130869835760325128897200163),(235,8892186396734557446185),(236,106115691053182),(240,869290396399943708),(252,69288544831580892699687180014222254086),(257,869295894964207644),(261,1062954528037675052),(264,11053788212023593983007454858254727097043390726150),(265,869295343665283174),(266,1085473625350078492),(275,1062952877964754988),(281,132503701938302),(283,102262634946605),(290,16107118689),(291,72843979422390097929273369),(292,102815814148140),(294,84),(297,108202919603130170765549609),(298,20771236185315939186819436293623324678),(305,11585127268431583174698),(311,299617156397791854489147514905),(312,106114751733804),(315,65304613132084923109252828700185141252),(317,579414275993167908674080931884),(319,15906594861),(321,2535603289261842384427231020949533),(324,3311830821111945569534510211553012371570237446),(336,106115624149036),(343,105561640083520),(344,1085473625417711660),(350,38387859348749458099068969),(362,106115086336028),(365,69288463701942478093005484225485578246),(366,596758433676464350735444525152),(368,132507191599230),(374,20272816273999630697617865738530775090),(375,114852638899389978756218925),(376,693273021504043200133357264904),(378,106114214690860),(382,106115691372670),(383,106115691405438),(388,972891879459520607),(390,95207594317150802842206270),(403,12885942392),(417,7121298997547969658976),(428,106115691176062),(438,8053923881),(439,106115557187612),(444,12953559068),(445,15973466238),(447,14899724414),(449,1004422578033639551),(450,860201),(453,7047494005754975993983),(457,132503903264894),(462,50780492797028763335041104),(466,122609976205408),(467,869299193969369241),(483,421969742433686649593598532539770254524420),(501,1085497268340514991),(503,7121298993148379004968),(511,12544200349672429297683),(517,1085473623336812588),(518,179227241136199),(519,1753287),(524,132504104689847),(531,999913477223743581),(533,299617156803692288304013049892),(541,1085473625686335584),(551,132504104689817),(559,812120101421584147895967424520),(560,12396716473473078755344),(561,132505178087520),(562,83571004678168),(581,8117553795110544801888),(583,20942127877801342499805418542037062466754122152300100425154566),(609,119311441272928),(617,1085476374666666086),(623,427415755685924351888863206407067406483460),(642,15237582595026074394666),(646,990910679237263456),(648,999920078052130912),(649,999920077515260000),(650,269901457261869364899290955782),(657,51509674088281491799233474916081860612),(662,1825605051164074658084740332044292),(664,1085473625619234912),(667,968380035039043728),(692,869298093988061344),(707,534980375038277396597455464525083279769606),(742,113643491687322916472946713),(746,8892321554207039815776),(820,207996898847158477818741964804),(823,14647012050793696116740),(828,2454429084098647435464511446089748),(831,3514709),(833,3547417),(843,163424709612943488351884935172),(846,3763523139640452431888),(858,3547421),(865,6287861433851449305176072557559812),(874,3547433),(878,106115691372688),(882,3449143),(886,3383611),(890,1085473625686335648),(907,3514697),(915,8892321554204019794016),(920,250093207523047756379608817689),(925,3383639),(937,106114751733918),(940,3449189),(944,3383655),(946,106114550341785),(958,10872832120),(960,10872832124),(961,12617996332616766644249),(962,93696104703966974746763283),(983,8523808881),(987,14610105065593773359110),(994,828762948562657382),(1001,1085473624947957913),(1013,59152755433118627688743013153593409540),(1015,262470491963644302907209203716),(1060,309516143387856812470385877033),(1084,2150123604822501335320604474130436),(1122,11437553315291949621286),(1137,732891031327367254858969456648),(1141,732891937394538162075562434568),(1219,3416405),(1222,3383607),(1224,72237302682620305099563049),(1235,15237560108916392214578),(1250,13134568225872584286281),(1259,102258675392541),(1260,3416421),(1262,11437553315291949621270),(1268,13134626772667739963428),(1318,93696104717478324525719593),(1342,968358592548864147),(1343,812119194395164532798566768648),(1350,267426182051991750787713015844),(1371,107598235323379625314517013),(1391,881516071130456509336536031252),(1415,15237474508084322050083),(1424,18611139252880031170941630281695674372),(1428,10330573028832560971783),(1429,7221379648655221950059385349939220),(1435,1531272257522393108),(1446,693273020434064475570141560849),(1449,128657491853436),(1451,93696104717478324525588505),(1454,732891939054749633958316810245),(1461,106115556016156),(1479,703177749821822150881258446868),(1494,693273020434064477219677478917),(1531,118780098020886115820675078),(1540,84630747620963331917119496),(1548,2454463747326441660207795185958948),(1557,65288783417701809146478736),(1578,941353489002733713),(1587,102762421305909871135760404),(1590,31133566489239492302782484),(1598,299614134304675812642107269161),(1605,1032473428561955796012945842181),(1609,16107110509),(1639,1085497816954896428),(1647,89070710726776),(1651,13134644787066249257001),(1661,92367097700392),(1673,89070710726780),(1675,89070442086428),(1683,12618036868861838139465),(1690,1040449),(1702,824241753258901528)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2268676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1d940a883a700f5 0x7e170832d05fa 0x8e1ac812f03b1 0xae1ad84ed1091) (w 0x1d7a016c89f1106 0x14b408681fb03aa 0x2d405e85150fde 0x442d985a30422)) (q (w 0xb6c00987630e26 0x15b429d84eb07ee 0xb641ad84bb0c12 0xf7c3e983e08023) (w 0x271412640138046 0x1884318879f0eb2 0xd9c27688b70b62 0x5b4227890d12de))) (q (q (w 0xd632e896e8047 0x140118037801e 0x243a011c09f0006 0x4412640498cb2) (w 0x23dc44f88b90023 0x113c02486590fda 0x1c04f800302da 0x198c007404b800a)) (q (w 0x8c001804b009f 0x8e001802319f6 0x5b4227802b116d 0x12e4b7865d12d2) (w 0x7e17e801f06f5 0x22e400f80110059 0x23dc4b5816d089e 0x12433186590fda)))) (q (q (q (w 0x1400180230096 0x6340f04011813e 0xdbc11983e306fe 0xffc0ba401f85fe) (w 0x762011c4eb0172 0x1261ef83e7037e 0x1edc291404b86f2 0x1884026405785b2)) (q (w 0x12c49b83670b62 0x25bc42e8331059a 0x27c0028011102a 0x22dc17f807880b3) (w 0x166002885d00b2 0x22dc587866f00ad 0x1e140d282a3003e 0xc5c0fb8a8d0272))) (q (q (w 0xde404c889d0c2a 0x15c40f187e911e6 0x26441bd4057931a 0x22dc17f8419113a) (w 0x1d7c36a80570056 0x16c402c8ce70eaa 0xc04f881512de 0xf82015c011000a)) (q (w 0xb2c3a981d9035e 0x12e1bc83310096 0xc015803512d1 0x12e0258cfa8057) (w 0x196448780170499 0x4402584650ada 0xc015809f000a 0x7c5ab88b8802f))))) (q (q (q (q (w 0x168c151898d0076 0x2a463e8c190f0e 0x15b43f68817097e 0x418c81e30c12) (w 0x2640b2865903ee 0x61bc83bd0bb6 0x91200fc66312d5 0xb640b440018002)) (q (w 0x32405886688077 0xbf41928307001a 0x2c3c011803b005a 0x78c084856d0676) (w 0x31f42d185b30f0e 0x2eb43c489870daa 0x182405487930d06 0x3619181a7097e))) (q (q (w 0xbfc20c81d7113d 0x205c47b800d1172 0x196400f80010fda 0x27c008802b002e) (w 0x52a000c0050006 0xbc16685ef18aa 0x2174006c3310002 0x460018037000a)) (q (w 0xc027800d0009 0x440018cfb0022 0x6ec02288b6801b 0xc0068937005e) (w 0x25bc0028001013e 0x13ac036401192d2 0x183418c890f1272 0x27c0b680fd113e)))) (q (q (q (w 0x23dc3f6800d0006 0x227a000c001000a 0x1e2404c80a90c1a 0x243c398810106f2) (w 0x1fb404f81e30006 0x1400088170646 0x444b58939001a 0x600180110cb2)) (q (w 0x198c00080350005 0x2432000c0030002 0x166413d400d8e62 0x82c04680930112) (w 0xa841f382ff03b2 0x461388331030e 0x5e000800510be 0xccc0c38013003d))) (q (q (w 0x14001896f102e 0x1a5c1e340138002 0x10c0ee82f108be 0x322c52683f70202) (w 0x160c47b87ed121e 0x26343c48323097e 0x1c5c3c986830f0e 0x24e430680a90f22)) (q (w 0x25bc44f801b1172 0x1834137890e8037 0xbac00d401f9272 0x227a00dc96f003e) (w 0x5c009801b0032 0x40028003013e 0x2dac0aa80488027 0xc32c800a802f)))))) (q (q (q (q (q (w 0x217200dc0010026 0x196400280010022 0x89a008c0130006 0x62a00fc1d900ba) (w 0x5a011c1d907aa 0x135c667402b85ca 0xac00f80230012 0x61c0ec83d500ba)) (q (w 0x1ea00bc01702aa 0xf8c0d781bf0726 0x140aa8187002e 0x27a00bc00112d2) (w 0x227418b8003001a 0x6c00280010032 0x197449b80170022 0x4c32c80030026))) (q (q (w 0x192c4b740018006 0x192c00040038002 0xc3288000800b 0x3632380008007) (w 0x1d744c6871702c1 0x167c1f540118eaa 0xe9403d8011138a 0x144422d846316a6)) (q (w 0x130c072850d0baa 0xb341f781110392 0x1c44f82d90436 0x12d42c0844f1172) (w 0x4608e890f07ee 0x251c23682ed0229 0x227c16c853b0022 0x160422788b9000e)))) (q (q (q (w 0x29f2008c90f096a 0xe943c081410182 0x4e26180e50a22 0x64468980ad0f01) (w 0x103c269838b032a 0xfbc00881b10026 0x474166800706f2 0x181c04f821b0222)) (q (w 0x113c45c86230392 0x1c9c61540078002 0x205c4a38d4d0986 0x349c31a82528023) (w 0x1d5439d87610022 0x14ec15e810d113e 0x12d404f885f0002 0x27643f54013921e))) (q (q (w 0x1e2405e80b509c6 0x186433c806d0b66 0x43038319021e 0x160c0f188f70fda) (w 0x243c1fb84b510be 0x9fc16e4017813e 0x118c24485130706 0x227c109801100de)) (q (w 0x5140f18013002e 0x27c003807510be 0x22e419981c912de 0x34d446a8817089e) (w 0x1e49c80010006 0x11c4d3846f0049 0xc6c16c85cd0f0e 0x431180f50c0e))))) (q (q (q (q (w 0x4604f856d0a76 0x21e42e0830d01cd 0x168c0ef825d0bd2 0x152c4f4859f0b66) (w 0x14ec00086230c0e 0x319a009c09f0ada 0x1bb433f84df0c06 0x404f87550eba)) (q (w 0x140c2138210802f 0x5c2a580130b46 0x72c23183430702 0x15b429d807d00e2) (w 0xa2009c09f07ee 0x31b413e80a505be 0x251c1a18407024e 0x8400985370dba))) (q (q (w 0x15b4008889f121e 0x1fb4303809f0a76 0x188c4eb821b11ee 0x25bc25c85311172) (w 0xb3410180070172 0x469a88d50662 0x97428240118006 0x173433c809b0f0e)) (q (w 0x3d400086070636 0xfdc2c080b90972 0x227a009c09f121e 0x25bc00880130f8a) (w 0x80c4eb88b9000e 0x23541988531059a 0x24e400180011a6a 0x14fc2c387288023)))) (q (q (q (w 0x2cc55b85b308c2 0x65c21584210a9e 0x4e4487804307ee 0x1b544c389d90e2e) (w 0x17343c987890f22 0x1fb400086070972 0x1c07a810311ee 0x4442f858303c6)) (q (w 0x24e44b7809f0006 0x202003c96f019e 0x191c193401188da 0x1df2009c0070002) (w 0x337c261811f01c2 0x25142508010802f 0x1d644e281b1002e 0xfdc27982ef0f3e))) (q (q (w 0x430d809f0b62 0x113c11b83330392 0x24340888379000e 0xbba008c9370006) (w 0x42d884f3004e 0x27c0f1844f046e 0x514003885d06da 0x205449b83330022)) (q (w 0x400386470026 0xcc416682028023 0x22740b8885c802f 0x5c4c686830daa) (w 0xa0c3aa875f042a 0x23cc2d8856f138a 0x2fdc09640198fd2 0x6e206869d0e16))))))) (q (q (q (q (q (q (w 0x12243c184c70611 0x108453f845b0036 0xa9439d86830e2e 0x1d543af875d0272) (w 0x154414488e311d6 0x21740f183850086 0x70c00b8247113a 0x1fa447985b1042a)) (q (w 0x3d401f801907ee 0x186c0088013121a 0x27c00180070002 0xc1b380388007) (w 0x1c30d809f0b62 0x24dc48680110002 0x61400380010c8e 0xc3d780008007))) (q (q (w 0xe00080030c9e 0x193c0004007803a 0x540d1807e8023 0x34d446a4013971e) (w 0x48400040158002 0x6e32780ce8033 0x6400180010816 0x167c10582b0803f)) (q (w 0x217c04d82a10662 0x243c0088581001e 0x61c0008607013e 0x8600f80190006) (w 0x61c150820b07cd 0x227a011c2710662 0xc6c327800f01d2 0x400180190042)))) (q (q (q (w 0x3e006801f102e 0x77400884711641 0x2b7c6338421039e 0x243c1fb80431656) (w 0x1e4438b8c8b13b2 0x1e4c3418b4d1652 0x3643c48987166e 0x160c00086070646)) (q (w 0x2e425c809f001e 0x934006801f102e 0x217c00b801a801f 0x4323800f0002) (w 0x5e0008d35055e 0xf42068a7f121d 0x9dc36180eb0e16 0x1bd41c0816501f6))) (q (q (w 0x22e44b581550062 0xc5b58d3511ee 0x2634008800f0386 0x1c5c3c48c8b0f0e) (w 0x430380d90f22 0x5c2c188170972 0x345c0044019813e 0xc402a8249068e)) (q (w 0x25ac00c81550246 0x3c0e1800316d6 0x102c4b540098022 0x3400480110006) (w 0xc6409982d48013 0xc0078b6b061e 0x191c00a80170012 0x25bc004c24d0002))))) (q (q (q (q (w 0xc2cf8022801b 0x469a800911a6 0x2c42e804d001f 0x188c04f80090006) (w 0x46006835f0002 0x293446281ef0379 0x188c001898d0dda 0xb64000838d0c22)) (q (w 0x98c11d812a802b 0x61c21d889d02aa 0xd7c0008d3511a6 0x1a5a00bc0030012) (w 0x7bc01f8b5d169a 0x27744628013070a 0x5c37886e5149a 0x5435386b10d96))) (q (q (w 0x324c21d889d0c22 0x167c2d385a10b5e 0xd7c2798011013e 0x234c0c388b7001a) (w 0x1fa447980011a6a 0xc004800b0172 0x27c001800b009a 0x341af80010c46)) (q (w 0x42a005c009116e 0xc42e83310a62 0x469a800911a6 0x4e006800b0023) (w 0x1fa4479805304a9 0x324c0aa809f0b3e 0x34d400488d30006 0x13cc004890d0002)))) (q (q (q (w 0x43248184802b 0x342798040802f 0xc0aa80130436 0x469a800911a6) (w 0x302200cc00d002e 0x10540fc848b0d52 0xe1448680d108b6 0x13cc04f839d007e)) (q (w 0x1fa4479821b0c22 0x333c01980010172 0x4c40a8015002e 0x640018009001a) (w 0x240c188d28027 0x2c44e80011a6a 0x15a2005c0130012 0xc5b5885d04e2))) (q (q (w 0x24469800b0386 0x32009c0011a6a 0x1a0c2474015802e 0x108427787190e26) (w 0x86c3f488f3073a 0x10c04f83f7070a 0x14c00bc815121a 0x554009800d007e)) (q (w 0x34d400488d30006 0x116c00b40198002 0x2c0e1803f0916 0x340008d3511a6) (w 0x6466780330026 0x2e00480150006 0xc07483250215 0x240008d3511a6)))))) (q (q (q (w 0x24005889d001a 0x2e0048003003a 0x42a003c009000d 0xc18b889d01d2) (w 0x2c1878d3511a6 0x40048007102a 0x9c41878202800f 0x2c0008d3511a6)) (q (w 0x24003885d0006 0x1bc1c583dc801b 0x564032819d00e2 0x22409580510892) (w 0x1bb435a82630476 0xd7c31887990f4a 0x3400884f3116e 0x61c00782f5015e))) (q (q (w 0x6b442e80ab04e2 0x234c001861b000e 0xc3c0008d350012 0x24dc004896f0016) (w 0x25bc00280038012 0x143288002800b 0x2 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h64 h66 h82 h90 h100 h113 h116 h122
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2268676 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3946,(R u1 Z5 1),(R u1 Z5 1)⟩,Z944,Z1734,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z338 7),Z4016,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1137 7),(R Z2140 u58 58),Z3338⟩,⟨⟨Z568,(R (R Z4105 u100 100) u106 106),Z568,Z568⟩,Z1384,(R (R Z2381 u106 106) u126 126),Z3619⟩,⟨(R u7 Z722 7),Z1553,Z2661,Z3840⟩⟩,⟨⟨⟨Z61,Z3964,Z61,Z61⟩,Z982,Z1844,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z389 1),Z4049,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1177,Z2225,Z3410⟩,⟨⟨Z596,Z4125,Z596,Z596⟩,Z1413,Z2462,Z3668⟩,⟨Z764,Z1589,Z2758,Z3877⟩⟩,⟨⟨⟨Z160,Z3982,Z160,Z160⟩,Z1032,(R u101 Z1933 101),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u90 Z469 90),(R Z4067 u100 100),(R u90 Z469 90),(R u90 Z469 90)⟩,Z1220,Z2243,Z3491⟩,⟨⟨(R Z649 u69 69),Z4142,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1470,(R u57 Z2499 57),Z3722⟩,⟨Z799,(R u64 Z1613 64),Z2806,Z3909⟩⟩,⟨⟨⟨Z289,Z3998,Z289,Z289⟩,Z1095,Z2035,(R u64 Z3280 64)⟩,⟨⟨Z523,(R Z4086 u106 106),Z523,Z523⟩,(R u57 Z1254 57),Z2335,Z3572⟩,⟨⟨Z688,Z4158,Z688,Z688⟩,Z1514,Z2620,Z3784⟩,⟨Z876,(R Z1655 u128 128),Z2888,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3951 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,Z950,Z1787,(R u57 Z3001 57)⟩,⟨⟨(R u7 Z342 7),Z4037,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1148 7),Z2170,Z3352⟩,⟨⟨Z572,(R Z4109 u100 100),Z572,Z572⟩,(R (R Z1391 u89 89) u123 123),Z2409,Z3641⟩,⟨(R u71 Z736 71),Z1564,Z2665,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3968 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z995,(R u101 Z1892 101),(R u64 Z3160 64)⟩,⟨⟨(R u65 Z418 65),Z4055,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1194,Z2231,Z3433⟩,⟨⟨Z602,(R Z4129 u126 126),Z602,Z602⟩,(R u90 Z1423 90),Z2468,Z3690⟩,⟨Z775,Z1594,Z2766,Z3882⟩⟩,⟨⟨⟨Z184,Z3986,Z184,Z184⟩,Z1054,(R u101 Z1941 101),(R u64 Z3266 64)⟩,⟨⟨Z493,Z4071,Z493,Z493⟩,Z1224,Z2276,Z3506⟩,⟨⟨Z657,Z4146,Z657,Z657⟩,(R (R Z1495 u89 89) u125 125),Z2560,Z3750⟩,⟨Z803,(R u64 Z1624 64),Z2834,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4003,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1101,(R Z2059 u100 100),Z3317⟩,⟨⟨Z531,(R Z4091 u114 114),Z531,Z531⟩,(R u90 (R (R Z1335 u82 82) u89 89) 90),Z2341,Z3578⟩,⟨⟨Z699,(R Z4162 u124 124),Z699,Z699⟩,(R Z1521 u26 26),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3792⟩,⟨(R Z885 u26 26),(R u37 (R u1 Z1666 1) 37),(R (R Z2906 u116 116) u128 128),(R Z3933 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3955,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z958,(R Z1814 u100 100),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z364 71),(R Z4041 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1163 71),Z2195,Z3375⟩,⟨⟨Z582,(R Z4113 u100 100),Z582,Z582⟩,Z1399,Z2415,Z3652⟩,⟨(R u71 Z745 71),Z1580,(R u37 Z2710 37),Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3973,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1017 u82 82),(R u101 Z1901 101),(R Z3183 u58 58)⟩,⟨⟨Z441,(R Z4059 u114 114),Z441,Z441⟩,Z1206,Z2235,Z3451⟩,⟨⟨(R Z621 u5 5),(R (R Z4134 u106 106) u114 114),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u90 Z1431 90),(R Z2482 u128 128),Z3708⟩,⟨Z788,Z1600,Z2771,Z3897⟩⟩,⟨⟨⟨Z247,(R Z3990 u106 106),Z247,Z247⟩,Z1067,(R u37 (R u7 Z1974 7) 37),(R u64 Z3270 64)⟩,⟨⟨Z500,Z4075,Z500,Z500⟩,Z1228,(R u37 Z2291 37),Z3512⟩,⟨⟨Z670,(R Z4150 u124 124),Z670,Z670⟩,(R (R Z1499 u89 89) u125 125),(R Z2567 u58 58),Z3756⟩,⟨(R u1 Z823 1),Z1635,Z2841,(R Z3921 u106 106)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4008 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1123 u82 82),(R u57 Z2074 57),Z3322⟩,⟨⟨Z541,Z4095,Z541,Z541⟩,Z1355,Z2347,Z3593⟩,⟨⟨Z703,(R Z4166 u124 124),Z703,Z703⟩,(R u90 Z1531 90),Z2651,Z3823⟩,⟨Z921,(R u101 (R u65 Z1698 65) 101),(R (R Z2911 u116 116) u128 128),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3959,(R u1 Z39 1),(R u1 Z39 1)⟩,Z968,Z1834,(R Z3076 u58 58)⟩,⟨⟨(R u71 Z368 71),Z4045,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1171 71),(R (R Z2219 u105 105) u123 123),Z3386⟩,⟨⟨Z592,Z4118,Z592,Z592⟩,Z1403,Z2427,Z3660⟩,⟨(R u71 Z751 71),Z1584,(R u101 Z2736 101),Z3873⟩⟩,⟨⟨⟨Z156,(R Z3977 u124 124),Z156,Z156⟩,(R (R Z1022 u82 82) u116 116),(R u37 Z1910 37),Z3237⟩,⟨⟨Z453,(R Z4063 u126 126),Z453,Z453⟩,Z1213,Z2239,Z3477⟩,⟨⟨Z635,(R (R Z4138 u106 106) u126 126),Z635,Z635⟩,(R Z1445 u124 124),(R Z2487 u128 128),Z3715⟩,⟨Z795,Z1604,Z2783,Z3901⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3994,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1076,(R u101 (R u71 Z2000 71) 101),(R u64 Z3276 64)⟩,⟨⟨Z515,(R Z4079 u100 100),Z515,Z515⟩,(R u57 Z1248 57),(R u101 Z2317 101),Z3530⟩,⟨⟨Z678,(R Z4154 u114 114),Z678,Z678⟩,Z1504,Z2615,Z3778⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),Z1644,Z2858,Z3925⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4012,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1127 u82 82),Z2124,Z3331⟩,⟨⟨Z548,(R Z4100 u126 126),Z548,Z548⟩,Z1364,Z2370,Z3613⟩,⟨(R u7 Z713 7),(R u90 Z1538 90),Z2657,Z3830⟩,⟨Z930,Z1727,(R u57 Z2923 57),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3947,(R u1 Z6 1),(R u1 Z6 1)⟩,Z945,Z1735,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z339 7),Z4034,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1139 7),(R Z2141 u58 58),Z3339⟩,⟨⟨Z569,(R Z4106 u100 100),Z569,Z569⟩,(R Z1388 u89 89),Z2382,Z3620⟩,⟨(R u7 Z723 7),Z1554,Z2662,Z3841⟩⟩,⟨⟨⟨Z88,Z3965,Z88,Z88⟩,Z989,(R u37 (R Z1888 u5 5) 37),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z402 1),Z4050,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1182,Z2226,Z3424⟩,⟨⟨Z597,(R Z4126 u124 124),Z597,Z597⟩,Z1414,Z2463,Z3670⟩,⟨Z769,Z1590,Z2760,Z3878⟩⟩,⟨⟨⟨Z161,Z3983,Z161,Z161⟩,(R Z1046 u5 5),(R u101 Z1934 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u90 Z472 90),Z4068,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1221,Z2256,Z3500⟩,⟨⟨(R Z651 u69 69),Z4143,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1471,(R u57 Z2503 57),Z3724⟩,⟨Z800,(R u64 Z1616 64),Z2817,Z3910⟩⟩,⟨⟨⟨Z293,Z4000,Z293,Z293⟩,Z1097,Z2051,(R u64 Z3281 64)⟩,⟨⟨Z525,Z4088,Z525,Z525⟩,(R u122 (R u90 Z1327 90) 122),Z2336,Z3574⟩,⟨⟨Z689,(R Z4159 u124 124),Z689,Z689⟩,Z1515,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3786⟩,⟨Z877,(R Z1656 u128 128),Z2889,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,Z1788,(R u57 Z3002 57)⟩,⟨⟨(R u71 Z361 71),(R Z4038 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1149 7),Z2191,Z3357⟩,⟨⟨Z573,(R Z4110 u100 100),Z573,Z573⟩,(R Z1392 u123 123),Z2411,Z3644⟩,⟨(R u71 Z739 71),Z1565,Z2667,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3970,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z996,(R u101 Z1896 101),(R u64 Z3172 64)⟩,⟨⟨(R u65 Z424 65),(R Z4056 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1195,Z2232,Z3437⟩,⟨⟨Z605,Z4130,Z605,Z605⟩,Z1425,Z2470,Z3691⟩,⟨Z780,Z1595,Z2767,Z3883⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z3987 u100 100),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1058,(R u37 (R u7 Z1962 7) 37),(R u64 Z3267 64)⟩,⟨⟨Z496,Z4072,Z496,Z496⟩,Z1225,(R u37 Z2278 37),Z3508⟩,⟨⟨Z659,(R Z4147 u114 114),Z659,Z659⟩,(R (R Z1496 u89 89) u125 125),(R Z2562 u58 58),Z3752⟩,⟨Z804,Z1627,Z2836,(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4004,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1102,(R Z2060 u100 100),Z3318⟩,⟨⟨Z535,(R Z4092 u114 114),Z535,Z535⟩,Z1341,Z2342,Z3579⟩,⟨⟨Z700,(R Z4163 u126 126),Z700,Z700⟩,(R u90 Z1527 90),(R (R Z2646 u113 113) u123 123),Z3816⟩,⟨(R Z889 u26 26),(R u37 (R u1 Z1672 1) 37),(R (R Z2907 u116 116) u128 128),(R Z3934 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3956,(R u1 Z36 1),(R u1 Z36 1)⟩,Z961,Z1822,(R u57 Z3013 57)⟩,⟨⟨(R u71 Z365 71),Z4042,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1165 71),Z2201,Z3382⟩,⟨⟨Z587,(R Z4114 u106 106),Z587,Z587⟩,Z1400,Z2418,Z3653⟩,⟨(R u71 Z746 71),Z1581,(R u37 Z2712 37),Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3974 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1018 u82 82) u116 116),(R u101 (R Z1904 u69 69) 101),Z3211⟩,⟨⟨Z444,Z4060,Z444,Z444⟩,Z1209,Z2236,Z3454⟩,⟨⟨Z626,(R Z4135 u106 106),Z626,Z626⟩,(R u90 Z1432 90),(R Z2484 u128 128),Z3710⟩,⟨Z790,Z1601,Z2772,Z3898⟩⟩,⟨⟨⟨Z261,Z3991,Z261,Z261⟩,(R Z1072 u69 69),(R u101 (R u71 Z1988 71) 101),(R u64 Z3271 64)⟩,⟨⟨Z503,(R Z4076 u124 124),Z503,Z503⟩,Z1231,Z2299,Z3514⟩,⟨⟨Z671,(R Z4151 u126 126),Z671,Z671⟩,Z1500,Z2594,Z3763⟩,⟨(R u1 Z830 1),Z1637,Z2843,(R Z3922 u106 106)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4009,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1124 u82 82),(R u57 Z2076 57),Z3323⟩,⟨⟨Z545,(R Z4097 u124 124),Z545,Z545⟩,Z1358,Z2348,Z3596⟩,⟨⟨Z704,(R Z4167 u126 126),Z704,Z704⟩,(R u90 Z1532 90),Z2652,Z3824⟩,⟨Z922,Z1723,(R u57 Z2920 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3960,(R u1 Z40 1),(R u1 Z40 1)⟩,Z970,Z1839,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z369 71),Z4046,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1172 71),(R (R Z2220 u105 105) u123 123),Z3388⟩,⟨⟨Z593,(R Z4120 u114 114),Z593,Z593⟩,Z1404,Z2432,Z3661⟩,⟨Z754,Z1585,(R u101 Z2742 101),Z3874⟩⟩,⟨⟨⟨Z157,(R Z3978 u126 126),Z157,Z157⟩,Z1023,(R u37 Z1911 37),Z3257⟩,⟨⟨Z455,Z4064,Z455,Z455⟩,Z1215,Z2240,Z3479⟩,⟨⟨Z637,(R Z4139 u106 106),Z637,Z637⟩,Z1447,(R u57 Z2490 57),Z3716⟩,⟨Z796,Z1605,Z2795,Z3902⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3995,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1080,Z2011,(R u64 Z3277 64)⟩,⟨⟨Z519,(R Z4080 u100 100),Z519,Z519⟩,(R u57 Z1250 57),(R (R Z2325 u105 105) u125 125),Z3534⟩,⟨⟨Z679,(R (R Z4155 u114 114) u124 124),Z679,Z679⟩,Z1508,Z2616,Z3780⟩,⟨Z865,Z1646,Z2859,Z3926⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4013,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1128 u82 82),Z2126,Z3335⟩,⟨⟨Z557,Z4101,Z557,Z557⟩,Z1365,(R (R Z2376 u106 106) u126 126),Z3614⟩,⟨(R u7 Z714 7),Z1540,Z2658,Z3833⟩,⟨Z932,Z1728,(R u57 Z2924 57),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3948 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z947,Z1765,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z340 7),Z4035,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1141 7),(R Z2142 u58 58),Z3341⟩,⟨⟨Z570,(R Z4107 u100 100),Z570,Z570⟩,(R (R Z1389 u89 89) u123 123),Z2404,Z3632⟩,⟨(R u7 Z725 7),Z1555,Z2663,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3966,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z992,(R u101 Z1889 101),(R u57 Z3123 57)⟩,⟨⟨Z410,Z4052,Z410,Z410⟩,Z1183,Z2227,Z3427⟩,⟨⟨Z598,(R Z4127 u124 124),Z598,Z598⟩,(R u90 Z1421 90),Z2465,Z3674⟩,⟨Z770,Z1591,Z2762,Z3879⟩⟩,⟨⟨⟨Z162,Z3984,Z162,Z162⟩,Z1050,(R u101 Z1939 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u90 Z478 90),Z4069,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1222,(R (R (R Z2270 u100 100) u106 106) u124 124),Z3501⟩,⟨⟨Z652,(R Z4144 u124 124),Z652,Z652⟩,Z1472,Z2542,Z3733⟩,⟨Z801,(R u64 Z1619 64),Z2830,Z3913⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4001,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1098,Z2053,(R u64 Z3282 64)⟩,⟨⟨Z526,Z4089,Z526,Z526⟩,(R u122 (R u90 Z1330 90) 122),Z2339,Z3575⟩,⟨⟨Z691,(R Z4160 u126 126),Z691,Z691⟩,Z1516,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3789⟩,⟨Z880,(R Z1657 u128 128),Z2895,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,Z954,Z1791,(R u57 Z3003 57)⟩,⟨⟨(R u71 Z362 71),Z4039,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1158 71),Z2193,Z3359⟩,⟨⟨Z577,(R (R Z4111 u100 100) u124 124),Z577,Z577⟩,(R (R Z1393 u89 89) u123 123),Z2412,Z3645⟩,⟨(R u71 Z740 71),Z1566,Z2700,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3971 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1002,(R u101 Z1898 101),(R u64 Z3173 64)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4057,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1199,Z2233,Z3439⟩,⟨⟨Z609,(R Z4132 u106 106),Z609,Z609⟩,Z1426,Z2472,Z3696⟩,⟨Z782,Z1597,Z2768,Z3895⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3988,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1060,(R u37 (R u7 Z1971 7) 37),(R u64 Z3268 64)⟩,⟨⟨Z497,(R Z4073 u114 114),Z497,Z497⟩,Z1226,(R u37 Z2285 37),Z3509⟩,⟨⟨Z663,Z4148,Z663,Z663⟩,(R Z1497 u125 125),(R Z2563 u58 58),Z3753⟩,⟨Z811,Z1633,Z2837,Z3919⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4005 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1105,(R u57 Z2067 57),Z3319⟩,⟨⟨Z538,Z4093,Z538,Z538⟩,Z1349,Z2345,Z3589⟩,⟨⟨Z701,Z4164,Z701,Z701⟩,Z1528,Z2649,Z3818⟩,⟨Z917,(R u37 (R u1 Z1677 1) 37),(R Z2909 u128 128),(R Z3935 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3957 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,Z964,Z1825,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z366 71),Z4043,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1167 71),(R (R Z2217 u105 105) u123 123),Z3384⟩,⟨⟨Z588,(R Z4115 u106 106),Z588,Z588⟩,Z1401,Z2420,Z3656⟩,⟨(R u71 Z748 71),Z1582,(R u37 Z2719 37),Z3866⟩⟩,⟨⟨⟨Z141,Z3975,Z141,Z141⟩,(R (R Z1020 u82 82) u116 116),Z1905,(R u64 Z3219 64)⟩,⟨⟨Z447,Z4061,Z447,Z447⟩,Z1210,Z2237,Z3458⟩,⟨⟨Z628,(R Z4136 u106 106),Z628,Z628⟩,(R u90 Z1434 90),(R Z2485 u128 128),Z3712⟩,⟨Z791,Z1602,Z2773,Z3899⟩⟩,⟨⟨⟨Z264,Z3992,Z264,Z264⟩,(R Z1073 u69 69),(R u101 (R u71 Z1997 71) 101),(R u64 Z3272 64)⟩,⟨⟨Z509,(R Z4077 u126 126),Z509,Z509⟩,Z1232,(R u101 Z2304 101),Z3515⟩,⟨⟨Z675,Z4152,Z675,Z675⟩,Z1502,Z2604,Z3775⟩,⟨Z833,Z1638,Z2847,Z3923⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4010,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1125 u82 82),(R u57 Z2080 57),Z3327⟩,⟨⟨Z546,(R Z4098 u124 124),Z546,Z546⟩,Z1362,Z2349,Z3601⟩,⟨Z705,Z1534,Z2655,Z3825⟩,⟨Z924,Z1724,(R u57 Z2921 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3961,(R u1 Z43 1),(R u1 Z43 1)⟩,Z973,Z1842,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z370 71),(R Z4047 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1174 71),(R (R Z2222 u105 105) u123 123),Z3390⟩,⟨⟨Z594,Z4122,Z594,Z594⟩,Z1411,Z2434,Z3663⟩,⟨Z758,Z1586,(R (R Z2748 u113 113) u125 125),Z3875⟩⟩,⟨⟨⟨Z158,Z3979,Z158,Z158⟩,Z1025,(R u37 Z1913 37),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z458,Z4065,Z458,Z458⟩,Z1217,Z2241,Z3486⟩,⟨⟨Z644,Z4140,Z644,Z644⟩,Z1468,(R u57 Z2493 57),Z3718⟩,⟨Z797,Z1606,(R (R Z2800 u114 114) u126 126),Z3906⟩⟩,⟨⟨⟨Z287,(R Z3996 u124 124),Z287,Z287⟩,Z1083,Z2022,(R u64 Z3278 64)⟩,⟨⟨Z520,Z4083,Z520,Z520⟩,(R u57 Z1251 57),Z2329,Z3545⟩,⟨⟨Z680,(R (R Z4156 u114 114) u126 126),Z680,Z680⟩,Z1509,Z2618,Z3782⟩,⟨Z868,Z1653,Z2862,(R Z3927 u114 114)⟩⟩,⟨⟨⟨Z334,(R Z4014 u124 124),Z334,Z334⟩,Z1129,Z2135,Z3336⟩,⟨⟨Z560,Z4102,Z560,Z560⟩,Z1366,(R (R Z2378 u106 106) u126 126),Z3615⟩,⟨(R u7 Z716 7),(R u90 Z1543 90),Z2659,Z3835⟩,⟨Z935,Z1729,(R u57 Z2925 57),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3949,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,Z1773,(R u57 Z3000 57)⟩,⟨⟨(R u7 Z341 7),Z4036,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1146 7),(R Z2143 u58 58),Z3351⟩,⟨⟨Z571,(R (R Z4108 u100 100) u114 114),Z571,Z571⟩,(R (R Z1390 u89 89) u123 123),Z2406,Z3635⟩,⟨(R u71 Z733 71),Z1556,Z2664,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3967,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z994,(R u101 Z1891 101),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z415 65),(R Z4053 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1193,Z2229,Z3432⟩,⟨⟨Z599,(R Z4128 u126 126),Z599,Z599⟩,(R u90 Z1422 90),Z2466,Z3689⟩,⟨Z771,Z1592,Z2764,Z3881⟩⟩,⟨⟨⟨Z164,Z3985,Z164,Z164⟩,Z1051,(R u101 Z1940 101),(R u64 Z3265 64)⟩,⟨⟨(R (R Z488 u66 66) u106 106),(R Z4070 u106 106),(R (R Z488 u66 66) u106 106),(R (R Z488 u66 66) u106 106)⟩,Z1223,(R (R (R Z2273 u100 100) u106 106) u124 124),Z3505⟩,⟨⟨Z654,(R Z4145 u126 126),Z654,Z654⟩,Z1487,Z2551,Z3739⟩,⟨Z802,(R u64 Z1622 64),Z2833,Z3914⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4002,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1100,Z2057,(R u64 Z3283 64)⟩,⟨⟨Z529,Z4090,Z529,Z529⟩,(R u122 (R u90 Z1333 90) 122),Z2340,Z3577⟩,⟨⟨Z696,Z4161,Z696,Z696⟩,Z1520,(R (R Z2643 u113 113) u116 116),Z3791⟩,⟨Z883,(R Z1658 u128 128),Z2901,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3954 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,Z956,(R Z1813 u100 100),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z363 71),Z4040,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1161 71),Z2194,Z3372⟩,⟨⟨Z581,(R (R Z4112 u100 100) u126 126),Z581,Z581⟩,Z1394,Z2414,Z3651⟩,⟨(R u71 Z742 71),Z1577,(R u37 Z2703 37),Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3972,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1004,(R u101 Z1899 101),Z3178⟩,⟨⟨Z440,Z4058,Z440,Z440⟩,Z1205,Z2234,Z3446⟩,⟨⟨(R Z620 u5 5),(R Z4133 u106 106),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1428,Z2476,Z3707⟩,⟨Z787,Z1598,Z2770,Z3896⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3989,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z1064,(R u37 (R u7 Z1973 7) 37),(R u64 Z3269 64)⟩,⟨⟨Z499,Z4074,Z499,Z499⟩,Z1227,(R u37 Z2287 37),Z3510⟩,⟨⟨Z665,Z4149,Z665,Z665⟩,(R (R Z1498 u89 89) u125 125),(R Z2565 u58 58),Z3754⟩,⟨(R u1 Z814 1),Z1634,Z2839,Z3920⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4007,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1112,(R u57 Z2070 57),Z3321⟩,⟨⟨Z540,Z4094,Z540,Z540⟩,Z1353,Z2346,Z3591⟩,⟨⟨Z702,(R (R Z4165 u124 124) u126 126),Z702,Z702⟩,Z1529,Z2650,Z3821⟩,⟨Z919,(R u37 (R u1 Z1678 1) 37),(R (R Z2910 u116 116) u128 128),(R Z3936 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3958 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,Z966,Z1828,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z367 71),(R Z4044 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1169 71),(R Z2218 u105 105),Z3385⟩,⟨⟨Z590,Z4116,Z590,Z590⟩,Z1402,Z2424,Z3658⟩,⟨(R u71 Z749 71),Z1583,(R u101 Z2729 101),Z3868⟩⟩,⟨⟨⟨Z155,Z3976,Z155,Z155⟩,(R Z1021 u116 116),(R u37 Z1908 37),Z3231⟩,⟨⟨Z451,(R Z4062 u124 124),Z451,Z451⟩,Z1212,Z2238,Z3469⟩,⟨⟨Z631,(R (R Z4137 u106 106) u124 124),Z631,Z631⟩,Z1437,(R Z2486 u128 128),Z3713⟩,⟨Z794,Z1603,Z2776,Z3900⟩⟩,⟨⟨⟨Z267,(R Z3993 u114 114),Z267,Z267⟩,(R Z1075 u69 69),(R u101 (R u71 Z1999 71) 101),(R u64 Z3275 64)⟩,⟨⟨Z512,Z4078,Z512,Z512⟩,Z1233,(R u101 Z2311 101),Z3524⟩,⟨⟨Z677,(R Z4153 u114 114),Z677,Z677⟩,Z1503,Z2610,Z3776⟩,⟨(R u65 Z849 65),Z1643,Z2850,Z3924⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4011 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1126,Z2122,Z3328⟩,⟨⟨Z547,(R Z4099 u126 126),Z547,Z547⟩,Z1363,Z2359,Z3608⟩,⟨(R u7 Z710 7),(R u90 Z1537 90),Z2656,Z3829⟩,⟨Z926,Z1726,(R u57 Z2922 57),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3963,(R u1 Z44 1),(R u1 Z44 1)⟩,Z980,Z1843,(R u57 Z3111 57)⟩,⟨⟨Z386,(R Z4048 u126 126),Z386,Z386⟩,(R u71 Z1175 71),Z2223,Z3401⟩,⟨⟨Z595,Z4124,Z595,Z595⟩,Z1412,Z2435,Z3665⟩,⟨Z759,Z1588,Z2753,Z3876⟩⟩,⟨⟨⟨Z159,Z3980,Z159,Z159⟩,Z1028,Z1931,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z467,Z4066,Z467,Z467⟩,Z1219,Z2242,Z3488⟩,⟨⟨(R Z647 u69 69),(R Z4141 u114 114),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1469,(R u57 Z2497 57),Z3721⟩,⟨Z798,(R u64 Z1610 64),(R (R Z2804 u114 114) u126 126),Z3908⟩⟩,⟨⟨⟨Z288,(R Z3997 u126 126),Z288,Z288⟩,Z1094,Z2029,(R u64 Z3279 64)⟩,⟨⟨Z522,(R Z4085 u106 106),Z522,Z522⟩,(R u57 Z1253 57),Z2330,Z3550⟩,⟨⟨Z685,(R Z4157 u114 114),Z685,Z685⟩,Z1510,Z2619,Z3783⟩,⟨Z871,(R Z1654 u128 128),Z2882,(R Z3928 u114 114)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z4015 u126 126),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1135 7),(R Z2138 u58 58),Z3337⟩,⟨⟨Z564,(R Z4103 u100 100),Z564,Z564⟩,Z1367,(R (R Z2380 u106 106) u126 126),Z3616⟩,⟨(R u7 Z720 7),(R Z1550 u126 126),Z2660,Z3837⟩,⟨Z938,Z1732,(R u57 Z2926 57),Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
