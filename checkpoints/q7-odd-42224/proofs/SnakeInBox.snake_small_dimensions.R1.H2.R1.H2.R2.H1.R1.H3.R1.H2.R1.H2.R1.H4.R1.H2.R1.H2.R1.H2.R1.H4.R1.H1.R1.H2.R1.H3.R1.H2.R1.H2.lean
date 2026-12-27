import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s1862517 : Store4 := (node (node (node (node (node (lf 286725) (lf 12752183462) (lf 16040943791) (lf 126456051843126)) (node (lf 11879456905) (lf 8657575997) (lf 141304358772929) (lf 11879456905)) (node (lf 8117414157133615939724) (lf 1712209) (lf 3318163) (lf 8117414157133615939724)) (node (lf 128104984289445) (lf 140202833862871) (lf 10201235480) (lf 128104984289445))) (node (node (lf 13221568645) (lf 8120606761) (lf 1153052362061512880) (lf 12885590080)) (node (lf 29139004465157) (lf 1613893) (lf 3178761) (lf 29139004465157)) (node (lf 123708011454623) (lf 12544200348022960848916) (lf 3285391) (lf 123708011454623)) (node (lf 59926403964965) (lf 6913024035) (lf 100066832859176) (lf 59926403964965))) (node (node (lf 22541129293829) (lf 12953559227) (lf 8523800631) (lf 13422592072)) (node (lf 118209782210711) (lf 8560262142083443769540) (lf 3457321) (lf 118209782210711)) (node (lf 55528894275619) (lf 48934106603593) (lf 3359103) (lf 55528894275619)) (node (lf 16040452263) (lf 66527500755045) (lf 102266124582956) (lf 16040452263))) (node (node (lf 95117487743109) (lf 140200686117051) (lf 115457138711704186634747998) (lf 15034138710)) (node (lf 32437539397651) (lf 7315497029) (lf 3195211) (lf 32437539397651)) (node (lf 100616656707747) (lf 122060556427418) (lf 1106020) (lf 100616656707747)) (node (lf 11879653521) (lf 7315742763) (lf 14362001460) (lf 11879653521)))) (node (node (node (lf 1597573) (lf 4362526773) (lf 140203773485287) (lf 109963645616186)) (node (lf 14027202705) (lf 141300197744829) (lf 3187075) (lf 14027202705)) (node (lf 12819112095) (lf 15101206729) (lf 3391845) (lf 12819112095)) (node (lf 1044931881915957384) (lf 123710025212121) (lf 10201530392) (lf 1044931881915957384))) (node (node (lf 11074183301) (lf 8120508441) (lf 974899) (lf 126456722931776)) (node (lf 86321931657349) (lf 55531042021381) (lf 3293455) (lf 86321931657349)) (node (lf 123708011454621) (lf 103367511432038939215151126) (lf 3391859) (lf 123708011454621)) (node (lf 90673421238059478307651620) (lf 1892455) (lf 109962437656616) (lf 90673421238059478307651620))) (node (node (lf 79790579942186610048679940) (lf 12953559197) (lf 13872528070710259417176) (lf 14362992726)) (node (lf 84628054144109948558278664) (lf 8560262142083443753096) (lf 3506485) (lf 84628054144109948558278664)) (node (lf 55528894341157) (lf 48933972287513) (lf 10200743943) (lf 55528894341157)) (node (lf 11879702701) (lf 66527500754985) (lf 15033794604) (lf 11879702701))) (node (node (lf 9961593105864873607174) (lf 140200686117039) (lf 140203773386943) (lf 1835108)) (node (lf 120409073868947) (lf 14832738501) (lf 3342673) (lf 120409073868947)) (node (lf 127005875298467) (lf 15101305051) (lf 85772107743256) (lf 127005875298467)) (node (lf 3557187619) (lf 1941613) (lf 983092) (lf 3557187619)))) (node (node (node (lf 1597603) (lf 4362526761) (lf 16040927441) (lf 117660227125306)) (node (lf 10403111059) (lf 1153027620231053472) (lf 3326211) (lf 10403111059)) (node (lf 14966579355) (lf 5839167571) (lf 3539301) (lf 14966579355)) (node (lf 32438613270563) (lf 9445746397716005191888) (lf 100066027552796) (lf 32438613270563))) (node (node (lf 188423) (lf 105016045559979) (lf 811059) (lf 1597524)) (node (lf 85772108734596) (lf 56630687899719) (lf 3490077) (lf 85772108734596)) (node (lf 123708011454609) (lf 122610110881943) (lf 3252619) (lf 123708011454609)) (node (lf 8707709976289488486564) (lf 108203214782563847118569510) (lf 117659019165736) (lf 8707709976289488486564))) (node (node (lf 110511187435657) (lf 69823350956087) (lf 1941693) (lf 15436734566)) (node (lf 119307817394327) (lf 1925325) (lf 3350935) (lf 119307817394327)) (node (lf 95119098552453) (lf 123709622509721) (lf 425991) (lf 95119098552453)) (node (lf 106114751766697) (lf 66527500509225) (lf 12482723892) (lf 106114751766697))) (node (node (lf 1695903) (lf 140200551866543) (lf 1153061708313116862) (lf 983140)) (node (lf 1286173) (lf 663631) (lf 3473749) (lf 1286173)) (node (lf 8486322024707295297670) (lf 14832738461) (lf 100065759117336) (lf 8486322024707295297670)) (node (lf 3557187621) (lf 1941709) (lf 13087719478) (lf 3557187621)))) (node (node (node (lf 78582687194285503361908741) (lf 4362510377) (lf 15638077617) (lf 13087801408)) (node (lf 29139004497941) (lf 680003) (lf 3490053) (lf 29139004497941)) (node (lf 1318945) (lf 48933972369477) (lf 3457383) (lf 1318945)) (node (lf 1053937981860438178) (lf 9445746396616225063072) (lf 126454307012636) (lf 1053937981860438178))) (node (node (lf 1237127) (lf 33539064504365) (lf 8121147479) (lf 1597560)) (node (lf 118207768879251) (lf 8486466157489704943750) (lf 3227943) (lf 118207768879251)) (node (lf 11208532131) (lf 122060287959190) (lf 3506553) (lf 11208532131)) (node (lf 16040468655) (lf 1071984270166769830) (lf 11275272232) (lf 16040468655))) (node (node (lf 7379454313395251101828) (lf 69823216705567) (lf 70927023824991) (lf 17047347326)) (node (lf 972861642219094152) (lf 1925339) (lf 3408201) (lf 972861642219094152)) (node (lf 1368103) (lf 6376104027) (lf 12886007872) (lf 1368103)) (node (lf 12953460909) (lf 15638012073) (lf 13422362676) (lf 12953460909))) (node (node (lf 5435957257) (lf 7084410014100092207262) (lf 17249067233) (lf 5435957257)) (node (lf 103914386137229) (lf 1712335) (lf 3408215) (lf 103914386137229)) (node (lf 97318121824421) (lf 12913148743045081579550) (lf 13087473688) (lf 97318121824421)) (node (lf 1499191) (lf 13503516619794991923246) (lf 12214501430) (lf 1499191))))) (node (node (node (node (lf 9518817198302440767492) (lf 12752183446) (lf 17114718439) (lf 12214796342)) (node (lf 14026940553) (lf 8657575985) (lf 2105569) (lf 14026940553)) (node (lf 2214846491) (lf 44535388905489) (lf 3342687) (lf 2214846491)) (node (lf 792726454291169416) (lf 123710025162911) (lf 15033630744) (lf 792726454291169416))) (node (node (lf 10000375941) (lf 8120606745) (lf 1153051262549885104) (lf 117660629778496)) (node (lf 46731190509573) (lf 55531042054213) (lf 3293449) (lf 46731190509573)) (node (lf 106113677893785) (lf 12544200349672429617172) (lf 3342703) (lf 106113677893785)) (node (lf 59926403964941) (lf 13134568226422340206660) (lf 102265856147496) (lf 59926403964941))) (node (node (lf 40133315338245) (lf 12685107373) (lf 7986798679) (lf 126457259802696)) (node (lf 6715326495144419672198) (lf 7969930299079227113608) (lf 3522861) (lf 6715326495144419672198)) (node (lf 29140078370853) (lf 66526426882133) (lf 3383707) (lf 29140078370853)) (node (lf 16040583343) (lf 57731273498697) (lf 105564659515436) (lf 16040583343))) (node (node (lf 918828891648401540) (lf 106115691372719) (lf 115457138711704186634747966) (lf 126458199326806)) (node (lf 50031738724379) (lf 7315628109) (lf 3244363) (lf 50031738724379)) (node (lf 100617059377319) (lf 1810525) (lf 15436144742) (lf 100617059377319)) (node (lf 12953460881) (lf 7449960547) (lf 1835060) (lf 12953460881)))) (node (node (node (lf 1335431) (lf 3691421737) (lf 140203773485231) (lf 12482895930)) (node (lf 7674638256168252833928) (lf 106115557105825) (lf 3195139) (lf 7674638256168252833928)) (node (lf 14966595743) (lf 123709085524113) (lf 3424613) (lf 14966595743)) (node (lf 1044931881915941000) (lf 123709890961617) (lf 139648178307096) (lf 1044931881915941000))) (node (node (lf 13221666949) (lf 94905178124558541550665770) (lf 1007715) (lf 12885884992)) (node (lf 85772108734610) (lf 97926681079912863791333380) (lf 3326223) (lf 85772108734610)) (node (lf 106113677861009) (lf 103367511405016791359471638) (lf 3424627) (lf 106113677861009)) (node (lf 90673421238059478307602444) (lf 108203214782563847118798918) (lf 11274936360) (lf 90673421238059478307602444))) (node (node (lf 92918464454789) (lf 12684992669) (lf 8523833403) (lf 1835215)) (node (lf 84122774184073) (lf 12175328519692063703106) (lf 3522869) (lf 84122774184073)) (node (lf 55528357404677) (lf 66526426865689) (lf 10201653272) (lf 55528357404677)) (node (lf 106114751783081) (lf 66527500738633) (lf 126455380754476) (lf 106114751783081))) (node (node (lf 1302673) (lf 140200686117023) (lf 140754603065566) (lf 15436873830)) (node (lf 837756402579759250) (lf 13758931085) (lf 3375445) (lf 837756402579759250)) (node (lf 127005875364007) (lf 14832853149) (lf 92369177608216) (lf 127005875364007)) (node (lf 3557187603) (lf 59930565189677) (lf 17046683700) (lf 3557187603)))) (node (node (node (lf 873787397950718084) (lf 8120705079) (lf 17248919785) (lf 15033909306)) (node (lf 1220629) (lf 1153027620096835744) (lf 3350935) (lf 1220629)) (node (lf 12819095703) (lf 6107603027) (lf 3359079) (lf 12819095703)) (node (lf 58827831877675) (lf 9445746397716005191840) (lf 102265050841116) (lf 58827831877675))) (node (node (lf 319495) (lf 104466222637226) (lf 13651140118577370775602) (lf 14362894422)) (node (lf 1237015) (lf 127008023060679) (lf 3522845) (lf 1237015)) (node (lf 8264866511433774596240) (lf 122609976533143) (lf 3375481) (lf 8264866511433774596240)) (node (lf 8707709976289488437388) (lf 131407277777063) (lf 15033761832) (lf 8707709976289488437388))) (node (node (lf 110512261177481) (lf 69823350956079) (lf 1810621) (lf 983119)) (node (lf 720660063086346376) (lf 1794255) (lf 3547567) (lf 720660063086346376)) (node (lf 94569275629730) (lf 119311441666201) (lf 1105972) (lf 94569275629730)) (node (lf 97318390276241) (lf 15638257865) (lf 12885426228) (lf 97318390276241))) (node (node (lf 1695919) (lf 140200551866527) (lf 2105473) (lf 15436021862)) (node (lf 51129237069837) (lf 647239) (lf 3490133) (lf 51129237069837)) (node (lf 1384489) (lf 1826911) (lf 102264782405656) (lf 1384489)) (node (lf 3557187605) (lf 1941677) (lf 109963377180726) (lf 3557187605)))) (node (node (node (lf 9463472261) (lf 4362510361) (lf 1153052362330144976) (lf 109964048269376)) (node (lf 46731190542357) (lf 811075) (lf 3514795) (lf 46731190542357)) (node (lf 106113677910173) (lf 12544200349672429731908) (lf 3506535) (lf 106113677910173)) (node (lf 1053944579064430763) (lf 6913040483) (lf 10469965852) (lf 1053944579064430763))) (node (node (lf 1368199) (lf 33539064504349) (lf 8121147447) (lf 13893173320)) (node (lf 100615985504407) (lf 1646665) (lf 3260711) (lf 100615985504407)) (node (lf 11476983971) (lf 118761685827734) (lf 3187075) (lf 11476983971)) (node (lf 11745452199) (lf 127558852591782) (lf 139649252048936) (lf 11745452199))) (node (node (lf 7379454317793767399558) (lf 106115691405495) (lf 70927023726687) (lf 1835092)) (node (lf 972865490711134344) (lf 1053962173398220994) (lf 3457353) (lf 972865490711134344)) (node (lf 56627600613411) (lf 104576584825608357357961242) (lf 13422878792) (lf 56627600613411)) (node (lf 11879686289) (lf 128108541313192) (lf 647220) (lf 11879686289))) (node (node (lf 5436219409) (lf 9371810785588751483038) (lf 17249067201) (lf 5436219409)) (node (lf 121508719730837) (lf 1695943) (lf 3473751) (lf 121508719730837)) (node (lf 92919941079177) (lf 123710025195735) (lf 109961363914776) (lf 92919941079177)) (node (lf 3691307031) (lf 13503584176538449985582) (lf 117659958689846) (lf 3691307031))))) (node (node (node (node (lf 1204357) (lf 12282282134) (lf 16040911023) (lf 139650191573046)) (node (lf 11879587985) (lf 106115691421873) (lf 2105537) (lf 11879587985)) (node (lf 6375596055) (lf 1513254010252525584) (lf 3514795) (lf 6375596055)) (node (lf 1044931881915957412) (lf 140202833862815) (lf 10201366552) (lf 1044931881915957412))) (node (node (lf 11074117765) (lf 8120705065) (lf 974947) (lf 15033958464)) (node (lf 46732801187861) (lf 55530236715013) (lf 3326217) (lf 46732801187861)) (node (lf 123705863938201) (lf 1761367) (lf 3482023) (lf 123705863938201)) (node (lf 59926403915789) (lf 13134568226422340206628) (lf 105564391079976) (lf 59926403915789))) (node (node (lf 40133852209157) (lf 12685107357) (lf 7986798647) (lf 13422755912)) (node (lf 7895918115861830975622) (lf 8560226109437932765320) (lf 3375413) (lf 7895918115861830975622)) (node (lf 55528357437477) (lf 66526426882121) (lf 3441023) (lf 55528357437477)) (node (lf 97318524526761) (lf 57731273498665) (lf 13087637548) (lf 97318524526761))) (node (node (lf 918828892453732493) (lf 106115691372703) (lf 115457138711704186634616894) (lf 14362280022)) (node (lf 120409073885339) (lf 100344827939109294114897932) (lf 3342667) (lf 120409073885339)) (node (lf 127005338443943) (lf 51133398294557) (lf 983047) (lf 127005338443943)) (node (lf 3691421747) (lf 16040960235) (lf 819252) (lf 3691421747)))) (node (node (node (lf 1335443) (lf 3691421721) (lf 140203773452463) (lf 13893058618)) (node (lf 1543675923) (lf 1153027620231151792) (lf 3227907) (lf 1543675923)) (node (lf 10671579287) (lf 14027399313) (lf 3457381) (lf 10671579287)) (node (lf 1400875) (lf 141302345441489) (lf 92369446043676) (lf 1400875))) (node (node (lf 7231862348606289805445) (lf 94905178124558541550665754) (lf 1007699) (lf 139650862661696)) (node (lf 83572884127876) (lf 112163609419970) (lf 3277079) (lf 83572884127876)) (node (lf 123705863905425) (lf 103367511432038939215052822) (lf 3473779) (lf 123705863905425)) (node (lf 103915460010125) (lf 108203214782563847118798886) (lf 13892911144) (lf 103915460010125))) (node (node (lf 92919001325701) (lf 864795044787617948) (lf 8255135803) (lf 819279)) (node (lf 119307280507029) (lf 1695949) (lf 3359035) (lf 119307280507029)) (node (lf 55528894275589) (lf 66526426767385) (lf 11275395112) (lf 55528894275589)) (node (lf 11879702697) (lf 66527500738601) (lf 11543707692) (lf 11879702697))) (node (node (lf 1433745) (lf 105015911309487) (lf 140754603065534) (lf 1835128)) (node (lf 981871590655615122) (lf 15906611405) (lf 3391829) (lf 981871590655615122)) (node (lf 6715398561535624495238) (lf 15101305037) (lf 94568200896536) (lf 6715398561535624495238)) (node (lf 3959873587) (lf 59930162339885) (lf 102266795671606) (lf 3959873587)))) (node (node (node (lf 872488965) (lf 8120623145) (lf 15906709681) (lf 126456320278586)) (node (lf 46731190509587) (lf 565315) (lf 3457285) (lf 46731190509587)) (node (lf 14966579351) (lf 5704933395) (lf 3408231) (lf 14966579351)) (node (lf 102816082649251) (lf 9445746397716005126304) (lf 105563585773596) (lf 102816082649251))) (node (node (lf 581639) (lf 104466222637210) (lf 8523817079) (lf 1597540)) (node (lf 84022336846697872777953286) (lf 7896134315035445444742) (lf 3359011) (lf 84022336846697872777953286)) (node (lf 2886000675) (lf 122060287959238) (lf 3408249) (lf 2886000675)) (node (lf 7449468967) (lf 130857454854342) (lf 11275108392) (lf 7449468967))) (node (node (lf 110512261243017) (lf 69823216705591) (lf 140753327849660) (lf 1695864)) (node (lf 7969714099905612644488) (lf 1925327) (lf 3178821) (lf 7969714099905612644488)) (node (lf 94569074278532) (lf 123709622395033) (lf 12214919222) (lf 94569074278532)) (node (lf 11879686313) (lf 15638257833) (lf 548916) (lf 11879686313))) (node (node (lf 927837191354318982) (lf 140200551833775) (lf 70927023808577) (lf 139653412798566)) (node (lf 85835946946058649289785356) (lf 778319) (lf 3539285) (lf 85835946946058649289785356)) (node (lf 22542605918217) (lf 69825364451415) (lf 105563317338136) (lf 22542605918217)) (node (lf 3557072917) (lf 1957999) (lf 12214460470) (lf 3557072917)))) (node (node (node (lf 10000343173) (lf 8120705077) (lf 1153052362330144944) (lf 12885549120)) (node (lf 46730922074117) (lf 1614019) (lf 3522821) (lf 46730922074117)) (node (lf 106113677910169) (lf 12544200349672429731860) (lf 3162479) (lf 106113677910169)) (node (lf 1417261) (lf 7181475939) (lf 94569274638376) (lf 1417261))) (node (node (lf 1630343) (lf 33539064438813) (lf 8523800679) (lf 13422461000)) (node (lf 118209782161559) (lf 99135754527527676485877828) (lf 3309863) (lf 118209782161559)) (node (lf 1351717) (lf 122060220711062) (lf 3219847) (lf 1351717)) (node (lf 12819226795) (lf 130857387475110) (lf 11543150636) (lf 12819226795))) (node (node (lf 24740957921293) (lf 106115691405487) (lf 69827243663455) (lf 15435874388)) (node (lf 972865490711117960) (lf 1679437) (lf 3490121) (lf 972865490711117960)) (node (lf 56628003266595) (lf 14967087323) (lf 1106004) (lf 56628003266595)) (node (lf 106114751733905) (lf 1925227) (lf 1695796) (lf 106114751733905))) (node (node (lf 10805715085) (lf 9371806279240076607646) (lf 17249067233) (lf 10805715085)) (node (lf 8117288054694580748428) (lf 1827023) (lf 3490135) (lf 8117288054694580748428)) (node (lf 128104447402149) (lf 140202833862875) (lf 10201194520) (lf 128104447402149)) (node (lf 105015642742935) (lf 16040943847) (lf 15033876534) (lf 105015642742935))))) (node (node (node (node (lf 1335429) (lf 104465886920854) (lf 17114718383) (lf 105565599039546)) (node (lf 14027071633) (lf 106115691421857) (lf 17248821441) (lf 14027071633)) (node (lf 10805829783) (lf 15101206733) (lf 3375461) (lf 10805829783)) (node (lf 1044928033423917192) (lf 9371950412022486253726) (lf 126454038577176) (lf 1044928033423917192))) (node (node (lf 13221601413) (lf 8120705049) (lf 974931) (lf 12885721152)) (node (lf 86321931657363) (lf 55531042086981) (lf 3211535) (lf 86321931657363)) (node (lf 106113677893777) (lf 103367511432038939215151174) (lf 3359091) (lf 106113677893777)) (node (lf 90671650296583557193433100) (lf 13134550210374361710628) (lf 13087604776) (lf 90671650296583557193433100))) (node (node (lf 40134925950981) (lf 12953559213) (lf 7986667575) (lf 1695828)) (node (lf 1253401) (lf 8560262142083443769480) (lf 3473717) (lf 1253401)) (node (lf 55528894308389) (lf 66526426865737) (lf 3506559) (lf 55528894308389)) (node (lf 106114751783085) (lf 66527500755017) (lf 13892943916) (lf 106114751783085))) (node (node (lf 918828892453707908) (lf 140200686117047) (lf 115457101795695841518534718) (lf 139652339056726)) (node (lf 120409073901723) (lf 14832771277) (lf 3440973) (lf 120409073901723)) (node (lf 127005875314855) (lf 51132995575837) (lf 1106040) (lf 127005875314855)) (node (lf 3959857203) (lf 130857723322538) (lf 15435874356) (lf 3959857203)))) (node (node (node (lf 1597587) (lf 8120623157) (lf 9372022478413690945710) (lf 12482936890)) (node (lf 10134659219) (lf 1153027620231151776) (lf 3252619) (lf 10134659219)) (node (lf 12819095707) (lf 15101206673) (lf 3506533) (lf 12819095707)) (node (lf 32438747504683) (lf 123709622460577) (lf 10469408796) (lf 32438747504683))) (node (node (lf 73735) (lf 94905178115550791936065562) (lf 811091) (lf 13423370312)) (node (lf 85771907383428) (lf 112163408068740) (lf 3490073) (lf 85771907383428)) (node (lf 123708011454617) (lf 122610110881991) (lf 3506547) (lf 123708011454617)) (node (lf 130304812884133) (lf 108203214755541699262988326) (lf 11274977320) (lf 130304812884133))) (node (node (lf 92919001391241) (lf 1564735) (lf 1941725) (lf 1695844)) (node (lf 88520954929289) (lf 1794253) (lf 3440955) (lf 88520954929289)) (node (lf 95119098552483) (lf 123709622509769) (lf 11543830572) (lf 95119098552483)) (node (lf 12953460911) (lf 57731139051561) (lf 12214255668) (lf 12953460911))) (node (node (lf 1433759) (lf 140200551866551) (lf 140754602934462) (lf 15435874404)) (node (lf 981886983952621714) (lf 14832738445) (lf 3424597) (lf 981886983952621714)) (node (lf 8486285992611741450374) (lf 15101304989) (lf 10200973336) (lf 8486285992611741450374)) (node (lf 3959840803) (lf 1941739) (lf 105565330604086) (lf 3959840803)))) (node (node (node (lf 2483200005) (lf 8120623129) (lf 15906513073) (lf 12483231802)) (node (lf 15944596496389) (lf 581699) (lf 3482023) (lf 15944596496389)) (node (lf 14966841503) (lf 5839151123) (lf 3424615) (lf 14966841503)) (node (lf 837765199746654370) (lf 9445746397715736690848) (lf 15033663516) (lf 837765199746654370))) (node (node (lf 1122439) (lf 1548349) (lf 8121147495) (lf 983107)) (node (lf 100615582834835) (lf 8486430125394151096454) (lf 3211559) (lf 100615582834835)) (node (lf 87650737709102135901454371) (lf 999917878962077846) (lf 3449251) (lf 87650737709102135901454371)) (node (lf 12819243183) (lf 130857454854310) (lf 126455112319016) (lf 12819243183))) (node (node (lf 7379382255801213173892) (lf 69823216705583) (lf 70927023825007) (lf 17046683727)) (node (lf 972865490711134356) (lf 1794243) (lf 3375433) (lf 972865490711134356)) (node (lf 94569275629700) (lf 119311374549144) (lf 12483354682) (lf 94569275629700)) (node (lf 106114751766673) (lf 128108608430249) (lf 1597492) (lf 106114751766673))) (node (node (lf 1187857) (lf 140200551833759) (lf 2105599) (lf 17046683768)) (node (lf 85837127663780156267462668) (lf 909391) (lf 3359063) (lf 85837127663780156267462668)) (node (lf 89464347790445215167578120) (lf 69825364418591) (lf 10201096216) (lf 89464347790445215167578120)) (node (lf 11363464594523139899412) (lf 69826438291503) (lf 13893025846) (lf 11363464594523139899412)))) (node (node (node (lf 11074084997) (lf 3557105689) (lf 1153052362329948336) (lf 13893107776)) (node (lf 46732801155093) (lf 1630403) (lf 3547567) (lf 46732801155093)) (node (lf 123705863954585) (lf 12544182333624451366932) (lf 3244399) (lf 123705863954585)) (node (lf 59926672416811) (lf 6778806307) (lf 11274715176) (lf 59926672416811))) (node (node (lf 1122313) (lf 33538661785629) (lf 8523800663) (lf 15034024008)) (node (lf 118209782145171) (lf 99135754527523827993837576) (lf 3326247) (lf 118209782145171)) (node (lf 55528357404707) (lf 1777753) (lf 3416479) (lf 55528357404707)) (node (lf 12819226791) (lf 1908841) (lf 100067101294636) (lf 12819226791))) (node (node (lf 24740957888517) (lf 106115691405471) (lf 69826438225983) (lf 983124)) (node (lf 32437673631771) (lf 6241755205) (lf 3162443) (lf 32437673631771)) (node (lf 88858040197222780681601030) (lf 14967070875) (lf 14362402902) (lf 88858040197222780681601030)) (node (lf 12953460905) (lf 7449976939) (lf 688180) (lf 12953460905))) (node (node (lf 11879456909) (lf 1581121) (lf 17249067201) (lf 11879456909)) (node (lf 8117414157133615939732) (lf 1958095) (lf 3359067) (lf 8117414157133615939732)) (node (lf 97318121824393) (lf 123710025195679) (lf 13892780056) (lf 97318121824393)) (node (lf 104465886920854) (lf 17114718443) (lf 12214632502) (lf 104465886920854))))))
set_option maxRecDepth 524288 in
private def p1862517 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x88c2cf44898c8e147216bc3f10a010b2e32783f10022002429b42ab8406173a001c2cb0912000c26a81ef05ae0aaa16fc31d05be0c7a1adc31301c60d942ac835a80931564024455d85320a5418f455b88ee17aa2acc31306b20c7226dc5ad0012004400784da838f091c0e3451d801214720e3c293051e09940e345018c3e14022a7c2bf074e142426c454d89e214341d3454b8a220e9a268c3f309a114c62ee85308a0b17dc0088009001e14122a1c2a3074d14fe1cd83ae8a7b043c08b83608a77091c296452b801214aa1d0c191074204da268c5c707e200242684537801e1372298c011001e002427f45018022003c00485008a5f19dc23c866c8a5b0fcc22a44d1801e0044268451d80221472295c011001e1462247c18f091d14a6028830d01151496025808a85af0e7c0ed40e981d20b5a28ec00f09f905c6134817080370d4c00d40138a96004a28cc5670a3114162aa85048a03156428044ff8aa613fa27ec55d0c61139e2af84fc89bb158427344db8a9a1372268c54f09b50b6e2ad84d082bf0bec0af429f807a0a7a15cc2fb05710ad617d82b4856f0bec15b401180220b6a004c00905b5003e00782da802715e400945198c72004a282c5f10025140630c801289ff175c00944fd8c66004a273c635002513762d3801289b7171400944d18c5e004a16bc2d700250a7e14f80128007134400144bf89a212fa252c4d1094901a628080688947140425144b98a6212e2245c53d0915134e29d851c8033134c00c44c389a6130a248c53709210fee29f83fa85db141417644b58a0a13f2254c50509b90fe629283f8893b149428c44998a4a136a1adc54306b504de2a18136886714b421944958a5e10ca248c52b08650fee294843286b713fc1ad42e589ce0b9209bc4b5026d01a625480688033127400c43f9892a0062176c4990031000e248800281ab1b9c176401b803603521f1c3d90dc10de623b86c6860b0f04356415f853e0f8a05ac03302bd00c601880b485e30bdc1fd42ab852a0aaa156c2f707f1012617a8378805f00bc024416585e20c12085c3d502c9016617e810a806f00dc02c4057806e015a02dc03700b5031601c80c482df00ec0b7416d807605b214ec29d05590e1e17e838685730a7c15c42b5853e0ad2207c2ff081d0ade14f82b6812300e404846a584ce11fc14843ad87360eb2245c48b00051a260258182899b150c2664085810a1a920edc5430d1107260ed81c900e91c1602786e901ba0bbc01180668e0703041014701815e034a37fc407083d1bf611182210ad50cde05e83368df700e401d81fe8df3015406e437586ee0dd425346f780da01ac13e46d7886a1b5a34ec439087617ea176c69d05d91bd610782230ae10abe14e82ae865302cc19446b38406080405d86b28de7058c10042ed8842108c17683e505b51bc601480ae8ceb10d433a42e785d20b9c16046ef84ca098c03a46ed841e08842d041438292050c2da469d853a0a7c160427783ba1a7213ac27504ee01d2375c0bd01b51ba6027808a8dcf0bfc17c84208dcb0c4419546e383be0a420b2c165080a0eda370c1e10dbf014c0c446dd80aa0622272c0b306550ed620183b48597139416546a3840a080c0df86a28d23056410244c185461a420ebc2b1075d071e0eb81c700e904461d583f5083d03be08880ee892f125c26046db82ce080236cc0bf04091b5e21d860489c7138c165469187360e8a293c39b0622110c18f869109d6150c29346d5817a0cea369c3a7085e0c7a34bc2a30d2d19d621b86748da302f410146cf813e0c7a366c0cf03051b2e1ec8422895f1414257468b823e1a2a27bc0bd040908d62a184f682af096c11a415382a6001c0ab46c982560774148410b8216021403a46c787fe1b161f7841a8d8702ec03a46c1870211f4201846a8d7f003405740d58046009c06a83330585137e0f181cf00e9122624484df05951ab61cd83a487c70ae41eb82b487bf0f7c1f183a286530c441944079857e01e415e44ef889608aa258c53709dd126e09786ac84e7126c258427184e209cc03a46bd899607da35dc38108dd1a9e0a7818284bb097435346b988721982135c26904d601d235bc1890272062a35ac25b04051ace0b180748d2b075434a46b184ee080a357c40308d91a0e34183ae8d5b121c14946ab82c20812354c39b07820e9a340c681074d1a9e12f80748d43058c35046a5836e1a8e0848074839b073403a46a184c607fa34fc1cb02c60622259c2f905f60b1a24fc49f09651a760e580748a1314fc284469b8316062409c81548d330d0c34bc311063d1a561f984228d270acc1dd46318c62004a348c31108651a3e18482c68a1714dc2854521890e0e62270c1df084112ee29084ba894f01a416584a70a7a138228bc5370a2d15062a185408d1b145c29b85448187144c2994091821a024406144cb893e132a345c12d00e905c613381708d13149c21944ab83be0474148449380d2124c2554687824204c403a417184d6077c03a804f02e11a160f0804f031113ce24d84f28cff11bc322867f0bb11a0e28385138a86144a247c00300d2122c29e84a6891b000c247848c8d03131c286c5250a1919fe10e820f0c36099c2f944ed8a7e13b233ec0030596123429884e282e306240c5813902e119ee1ea8167031119e610482130bd1) (ReplayFast.packedGroup 6 0x16e204fc09f0446086c10b86770c56099c1a684d10902088c336434d813e088c33b821b0c56085c13386db0a750d2e1a5834c807b0ef401e83b685ff0f5417f411b8492046a268c4d1086e10e433144d18cca110c33944b382c601d2240c4810d75126e004800f0022139a1e8c3d1079a1902213c2670c7910561b6836902bd104e00882da85af0fbc16b432d82b2093c0ff430588060eda17fc403077101c6038872c84ef01c413b42fd80e21c8a17dc0710b810be60388702823701c408d413380e204ca16ac0710d5905ae038816a839b01c40e641c780e2071a004c0710011003e038800e802301c400842d380e21bba042c071010909d6038827484e301c4138426b80e209aa166c0710d65072603881c8852b01c4351425d80e2137a0cdc0710d150666038825c82e301c40b8407580e201d204fc071086a086c315819b0882180c01c843d0ce6087c2dc81670402098c343811304ee10fc33285f10c8a109c21484870cbe19c414981c7013e0d240cc82370b9a13d40a486bc84f7020c044818884c300ac161419b886a19b20ccc2a30d9d05b61588326827704ec0b6415781660cb2076c0b7040901c632a85c500e20be417f861f01da16b40ef8485083d03b6076865480e3195403880ed84421772039c39b05621a0c260407187e616b4323865500e205642e383e905f60be417e82ff00e6187c0ef84210c9e0efc1ea83d90ca218ec1cd84370bba052418285070a260ebc158820f044619242fb857f017a0cf2039c5c50ca901c60768157033201c42fb861f04121772038c19900e601c40cd827b0401066e23b870a8333077c32a84510bba088c2bf849b0c95055e22885dd02ae187c32a823304b60a520abc21d0ca903b6169807305aa0fcc26882cb033606642d3826108e60bf417f865501da0904118861f08e211d432c40ed8caa11cc076861f08ea1c2c32c40ed801a0b4c03882f905fa1774325872f01da055c14ac20f0bed09861f482fd05fe13842d68145059a0a5432884130a1214d420a82610cb210f432a83c50966112220ac5ad0c3e089432a4413860a1952166c415082619542d68225059a090430f44e189c2105432a85dd0c960874111861f0afe090424d44e18caa0be417f84e10b8a187a323c4830c95171610e85dc859b16b416685f7042a1952166c2d305aa0b3438785c50c3d12ce323833f068e12cc31d472f890e04a41b7839484c3098423d84708e5b044c13680748e5717942cf83cd0bd1084621f85e08417082c2e982110b9d1ca604f85888e4f089411085d28e4b0fbc22a472385260a3c0f1826a8e430fbc282470987020d441c9429585f60bfc1dc4003852a000a356c3d50d591136221872086eb0bd41ba435b889a0d6a351c0390d450e860f783a08d13074c34444c187861302259c70909651c3623f870c8a771c5426a452b890a14ea0afc6550a5500f601e815e857300f415c42b7807a0ada317c35d070d0c7e1cd831105620d0415183af0c5e0c7a390c34105620c441cd83c305460e9c283850f046a12a4279832b057e0c7c059803f0126036238fc1f5074d1c761f582f08e370a940a683a68e330e6c1e183a48e2f0a8c18f469384b60802344c1510d1117c60b383d70d25046e08d85f10ddd1c56114821f0bd1135626a85b8803f1a7c0b181cb0e2a007c0c242b5807a0ad238ac06d00ae1a7a381c6ef0e0601d2136c16304da08021b8c24906e2115210bc217041a088c30142178bd2085c2e7411b851a0a3c0e5811a8a7f0f0c29f4713817e0cf20ebc3c30736075a0fdc1fb075d044e102811304011c4621183e5084109be137846c892b0cac25a8494807712d42874039807200ec10243f7830a007c0c44253887a094c1fb84628e1f096c146470d84d2101c236470b85fe0bf423543e587ca103a384c2cd05f20bec01082c08317014c0c546e787fa0ef2363c169040918d601b80da8c23035c00e80da8c1f082c2d282090b41082e10c820b0bdd008601082ae89c31214270460d8caa0fc41f7852a8c1308f411645578aae184a2acc39d0ab117060ee81cb0dde01d4103c0bb040d04ce0ef81670cf60f8c02a86ef0522081c08381328aaf1b0c3038617044615cc097820f0bda1b1c078860d0aae121c0e385c10c220d5430783cb0c111846243812f0c1a155c37382910e121bba307c149047e185c111857306a20d5430886090c1e0a8c052812709ea13c4265850d0c6a07da384c04f01ba1c1e06d81fd011e1bc40c146e78c1a155c0ee81cb0dde01d405d86af0dc305fc0ff46c78c2e08842d146c3843a185a357c0bb01b51ab60b3818901ba036408381cc876b0f541da469982ce13da31ec4770d5d18e624186948c6b10c41d3463382821232093c0a505461a6208dc127023601d223ec12305250ec623e846a8187030c1d8463183aa107208cc119052118be24e84f08ac30dcc2b042e985d20aba30cc2bd0756144c26b41b98a260eaa0bac423083606e420740b187860e6c27c84fb0a12126424e83a7057e05d41d740ab8156001405845f1824e077414945d789da13e22b0c56108d51716298821909b5169e0dd813b033107360f081cc8af30c24164416b8dde0804101816b0d85102e205846c8ac30fd41d5455f87fe11aa2acc4e3073e123229bc3d302d20eda1a6c34d0c791476133820289ab)) (q (ReplayFast.packedGroup 6 0x1a5c27582b1046a13941bb408586821a5a026c00f0012104a022c21b044e17a200cc05f0296011400c854a80630f640e6803102c60612018c3d9039a062c03a401d806211d400e86790c05007601884750ace16241088219003a0214026835500aa0b52026c21902ce159c026408582ce159c10281130196171200ec211006211d410c8589003a023c32280850ce1023e1aa8055063e036405e82b8810b00c423a8673073608442f485890576122c1518085056e07d40f983a70a0e143411a808f087e0d4436a408f8622094422c8432803b024c108803108ea08642b385890ce20214322835500aa0f64184801d0c72109c34d4085806211d4339839b0bd2162415d848b056e021436a843f056207c41a0869708ae06e42754085873600c423a858904220cfc1a8843f05621a5c27582350a26094422d83aa806300c433c80c280e3183c105859e8063023c1088465043200c410e855303d2059c03885d906aa0f5c02a8189010a02ec02a841a810b0bec04280da80e3059c10e855302ae01c405e86d905f61b1c24084fe80e3055c1a382bb02ce08742a98211087e0ad42f283cb061614cc29a84ed0d2e024c0f5844b088a09b4038819b03f3013c06e41eb8a82118c1fa842483d300c410e821908ca08440f485d906aa01540f580bd01b604b414a41eb80aa08441aa832683d300c410e85e708ca0aec1a383c7056e112429981eb03d21b5421f41e9846a07a20f5c031078e0d1c2248533046a0874232821106a210fc0f4c2b10dca02cc1bb85e480630864232803102ce00e40f4864507ae01541028189017607320f4c03902ce0aec026c205017a02dc05d82b507aa17142d3804d0881055e15d821106a207aa018c21908ca00c4322805504220d540ab80bd064d055e2b3820501b6058c0cd403188ca0aec15b85e90ce6122c22386d5087e0d041588157068217a4338821902e600c4275850708b900c61cd82b1062207e4289854103b600c429f825303d212b425d80b482af117c21585130876055a245c67309130f0c3384447842211941a8843f067e17a4223845f89d6141c338845d87360a8c38f8696888f0ac411a86e5016619c41bbc5130d2214fa0f8c341054607c2018c31103f208d40ab81db0dca0ddc01841f1889a07d40f88526887711741d5432785720c7e1ec868e86170d1c224425186220d040b6408f84a2023c061c43b0b9d023e12784650402093c10c86d1087e1bec108815902c2059c0b182b9011e030c10e86730c8a0c2c04982610ce10c2e0b3867305620d0437d8163033605840ac84470a32013406980b30dca13ec24e853f0ce109861e1831e818717a42f385d90686030a047c19b04320d5402a86af01ba036c03a808f0616098422040c3864e0f1c158845f01861122232c56f043a1622223c0b70405111636185d08883146410e84fe887f178410e8664843308640bb85b88433086411285e880570c441a1831c803b00740158578817f02fc19c43b782260eda1fdc3fb0c4910f625284e887f7087433641fb85620f0c1cd83fb092a14540fd43df87960f7a21dc21d0c05039612280e4887313ac18d424b849614b215fc3ef0911039607282be885b0a8c3544427839a078405d82950d5d0c9e1e382b1064d106e0e68188864f11242998157846a055c193408d862e02341954415829e060c0e281d300e90eee0b18182876f07340c1432d891612dc05a43278a8208d42898327085a10bc232832d075d0ec637d84b303fd02c615180b086d70fc429842bf86d603fa108c66d043a178a0f5c2b5015100c60f5803082ef0874112859e8153059c1ea83ba814f029c05484e6813f00f410885ea807b027c0bb8437087600f426886750b0e180415f866a807b05dc20a83b7007a1b0434e403d882a0edc36083b1082a059c201803c87630edc1d8841502ee10e404f856b0b620afe05e841a805f0afc03c802e884b0f541dc43b782ee10ec2fe83b7084a02f426f8426885305242e44427876216ca212c6b902ed10560bb8439086a027c36b858b0cce0ec434c85ba876308840bb434d890e071a17dc16703fd05de04f834d0b1205dc2688673087a111433b860304ce1b420cfc16705f505de0cf809f0b1205dc20a8603088e0ec4332419f869a109c0bbc415013e16242b3834d0cee110421f86030cca02f42d681c70b9a19c42ee8149069a027c2c484410c0610fc33284090c2e08e405e85ad0ace1094214820301b6035c12782d3007e013c04980510b7208140fb864502b2131426383cf099a125c28683a509de067c0bb45ad8ace04ac169820289c3059c17d8188882b0d34243866c881b04ac08e8074881302f435a434d8b5a0d3430184470cca1114339809f0b1213841d8c66d0702159c1d88409081a066c20a87088b8f0f5431844dd8012003c00884dc869b13841a685f1013e16242ee85c68bef02a405385188be3027c2c485c7017a15fc02780db025a19b22eec3510cd9171e04f858909a2159c2ee80bb0b8d177626885670d62171e2bf804f0b8b073433d45c18d12074c353851888370e041a883388113106c044841c8b5b11dc27045a782d20eea2bfc03904ea0b32270c4e10cee110430144e1813e0d3433b8589087a10fc33986990cc9137e0b382048903013430880d9010a00a40c143b7813e160a1a6c62b0432) (q (ReplayFast.packedGroup 6 0xe0e1c180ce870b0e14067437f86fe033a1bec37d019d0e061c080ce860f0c1c067436d86da033a092c125019d0dbe1b780ce87130e2406743b588f2033a094c129019d0da61eb86c4861b120c067430b890e033a17bc369019d0bd6120848503be0c2a179c2f50b56194c1798223041e08742be85f50c3a067e0cf83b485eb088432942f38ca60bcc1cd864c85e70bd417b803d0c9a0f0417985170a8a11dc1108223041e08742d5857d0bea18740ef83270cae1184242830d08e111de23b821d0c3911de239803d0c9a0f0417985170a8a0bd417b82210446083c2d5857d0bea077c1938657061a033c305812f08960a44127846688e3112c305446583be1b72231c34502d90bce17982f70755117e111845d843a15d2089c47f0225116e0e981c500e9111e20181630d9a1a821dac44703a107e609581f88227044c146812b04d5094e12983b500aa0ad222cc16707c60b4c21244578e1a01d2226c0bb05f9033e06785e28877115c08e825c88670bec235434d87aa0d32209c3d707cd0fee1ea848503be0fbc1eb841c842307bc17f41338806036a044c47705f60f5404440cf819e0fea044c46d08d61074044811704e206dc13a8278819f19b411182110cda160c21985b30cb6077c197843b041e17f409984130d9212ac1488425076201d406880bd019e058c330869f03060f6409e8669089a18fa209c1df08ae0c3430981e7065e165c05282d3009e074410d863f0cd20e6c151841288af10ac146826308050c36120830a82670efc099863f078e0c34223c425009e0b4a099c1df00aa04cc34f821b08061116169829088770c9c10785fc864f099c1934433844219b2215c28f0526078c169421184221214312418782ce061a214c0bb00e9104e11b824708520a5a207c23b03ed103615884430dca00ec26042eb83ba1ba201cc03905d5046e01c811a86a700e41a940d18072034219dc03906750c2e01c830a806300e4018419f8072067a201c03908190ed601c840e861b00e42014277807209da089c03902250be601c82f8826700e409942d580720b520b5c03902d5073601c81cc838f00e40e340e9807203a2169c03905a509d601c827484e300e4138426b807209aa166c0390599072601c81c884bb00e412e4059807201620ccc039033105c601c817080eb00e403a42ff847a0bfa029c3d9061a014a134c40704d211c201cc0390acd0ea61d4841284370ea410d4083876a020a0c3c18701050c16182808284a7094c041442787521c42212c6db010502a60548082833f067c041441b8752134220ac5c70105103e2e28082880b169c041440389c2020a1fec6e7010504ce099808282eb0ea40ba42d585aa020a0b5c16b01050f9629b80828217042c041416982d2020a159c2b301050f6e202808287670ecc04143d787fa020a0b3c167010505c61d4817087ab0f5404143d387ae020a1dec3a907b50ee61e9808282df0ea40b74377877a020a1a6c3b901050bee201808285730ea415c42b78752103a0f4c3a9056d074633d8082807300e41078552807300e42aa4127808a0072041c673010619ac20a8629090e049c1f2812f0bce158c10782210c0216dc175811b03a209dc14280bb0dc207a20e8c29105a6013c38340838ce619ac0e88369082a18a4243812707ca04bc2f380d701ba083c11080830c0216dc1cb80bd01760ddc1c341d183a219ca041c66b082a18a4243812707ca04bc2f38563041e088406b80dd0c0216dc05d808305a609dc14841d1824e19ac20a862907ca04bc29084870bce158c18781d1041e0bec300425f822a0bf20e8c673082a18a42f381df04bd049e2f38673024e074412fc2210b6d074620a86290cd6121c1f284150c5208dc335812f0bce158c149828f04ee074412f85cb04721852093c66b07ca19cc2f382210b6e083c300865d06a2198c1aa8643082a18a40978563090e106c30a81e702361664052834d03ee132427981270cdd0d3633583e50ce6179c10786010ac61054314812f069a172c0a4866e88370904185828f03ba066220ac5e7043a19ca209c1c3081d0f962c385e7044619ca1a9c055017a0d4c350840c876f099c23d846e8467096c1194377809e15fa068c40d01a21a821a9c3530dd50cee147829303c60662197c24908f9086e186806d07b210841f2821a864f11fc364857e863f121414642eb85260a3c1328276855f1214148418780aa0f5c0c340ef86be03ba013c02705d60aba0edc03d03ce112c0ed40b981720cea185c293051a04ac0cc42ff889608b427780df01c2123a17ec6110c690bee1698290858b11b40de83e685770cbc15a429b8a9a021214bc68103ed09b611881bd032d002e0b0800a818b041c0624261852e0a64195425382ce0bfa128c1490e3105360a6863284370c34365420b83ca079c2f641fb87de0b2a0fac10904f1014e02982c483e702142eb80d883df07bc0c884ee83e30f2c1a28448803b075c00e81eb843a177a00ec1d7086a00720ebc1d7043617a20f4c11f0d5d075e32f85e9007a00720ddc3f10e4106e61e383c10c8100d601a8033075d025e25f85228033025c00c4073888601ca0cdc44303f500661528018831700e41db415785361562039c3c300e5002e00584148277110c130411388fe0bf206cc44304a1032e22181d6818706ec09d408f8622) (ReplayFast.packedGroup 6 0xb9a029c30505f60ee4013c2b506ed002e0118027025a047c10e81d700160ec413a8676804f009c02981d70afe19da005c0b7017601d400580d102a21462029c21d0045009e0118053043a009c0b380ed0b81009e1aa86450cbe01ac0058117004e19c428c80b701da034c0ac80930275014e0b080b700d6002c220802783a6014a011c179004e008c0308160804705e4035802708b604b402780c7003a17ac08b85df0bca0c941aa85d900c2034c129830f0046022a030c04f00d6002c22d812d016e13fc029c0610271009e0bc812d009e01ac0a780c7003a17ac08b85df062217941928253039a0c3c15c84430736022c01380530bb20d041e182b10072008c06980b30656103427d83e9093a0442011c11701260334011813b0d5613fc0ac80ec807304b401c4179818e00742bf85ea829f031c00e855a824701541aa82c681bf038c06f8480822f053c09180bd06a213dc0b1816702c20a5403a84ad022e07a419b4161809e04b406d414f8da2048a09cc30f0115048e01280f9887e188a06ec61b043a1762068c1c5077500e61cc836f0e0900960e58025017a0d440914025804a03740958277025e0c9c099831f061600a61c3835d05a60c3c1cc40258052009405b851d01ba03e40ff402981a2037409582770072001c0a78327063e0e3c18582d30dd20bbc1978066804b034406e812b04ee00e40148429061e0092014c0d1007200a423981c702a900a6273833f01ba04ac13b8189077e029c014819f086e11242998235027202cc37282b107b20b6a09cc16103fd037601c817901ba07f418f4025804a149206ec17b04ce058c201817d01b500a606e869f080604e401484fd016e036c28e817d02f607fa0bec35101f105ee0bd80388053037434f8403007200a401282eb03f202ec13b8075031214940fe838d0d9104e601c81390d6e09dc095c265040d037601c817d030205fc0958029004a04bc18f80dd05a60e3c374412b807205f40c084fd029e13dc193812f063e0c2c169811b061e1114095417f816e1b6435081ff0a3a100c07c80da826704bc18f830b07b60b4a091c6a10265029e0bf8039014e191409182cd0bed048e0bf8123014e1254322417f807205fc2f48671033e0e6c053864506a6199402a813d0b36103c30b865f0de20c4405282eb01f613140ed867704ce06b2207c03902fe096c053864500aa1bc40d682eb8d42100c06942cd82720baa0bfc0a70c8a02dc3508403095903ee0f3840e814f03ec05e86a1014e100c1a880da81f700e409e819f02fe02cc07d833f0cca106c338803b8cbe0ac4372803b03bb0e6c1e1854281f7072c09780fa8397013c16982cc81f705fc07d82d3035903ee06e817f017609dc05b81ad03fa06c4185830f0b820e6407d8704835b02ec13b831e82ff1a8420180a701b600e40b081ff02f705e418f41618a3a03e616981dd00721a8420180a701a600a40d8830b071e1ba40d680f90889029e01c817b009e0b4c0ff4039864e12140e58039094e0584223817f01b6034c25981df05220b4c1a8838f014e1ba401182ef048e019a259c4b3090a072c01c844702fe034c06d86e3050a0b4c07c838f025512ce0bf8485039600e4193844701a6036c371828505a60c941c786e90046071c222c06705df0bbc24b42ff83de0bfa0bfc4a703961214027817f088912b602a835501b5111e2538163090a111a253c485039600e42538277050a081a223c0bb03fa1b2403a41cb8396111a214c2d3063d07e620181f90852035a255c5570b25129e0c18447009e1112138c12d023e01d2126c19d049907d6235846f04ea09c40e181f4894b0e541c9830906ad125e1678307072a045c1c3449586aa1be20e5c1cb080503fe07f80230201124e2d185730c0e164c0ef8485065d0e5e2b7859f05ea174a18fc30b072d06c60ef831f061606c2247c1670d25122e124836f0e49121e184812506aa0e6217cc2d30de60be21c7c30b071d0b261ec83090591102e18a8482854b04841c180ce8437078410d41bd836e102a06ac3d903be03520d9c14b054a0e9a0d8c2d3026200e2084c0e101c6120a03ec1b3036201f408481bc869f0d3c1c841c98392107a226c121026201d215fc3f1057d0b1e18482c687b70c3c0674397825e0a421c7c30f071e1112173c2f7072906f60de807485830f641ed42b380d61132028c0bd025e036c02882d30da1008618483b9069e0acc17982c107320b1c173802085e70c2c0988121072d0846179821085ff0bcc17f448385e619f20abc2f302ad120617984a680070bcc001447d85e6124a034c2f300d111ee17984e288f31ca432f4375860e0e6216fc55d06220b7c1ba4421890a108223bc591014a17e221dc1270a0110ae21d842a88e3048403a42c185660d3c1604465861e09aa043c393010e0e42230c3810abd10861b6845487b70c2421142f385e6176a1cbc07504ba0f6c210432d86aa04bc1cc4211847a0842047c443011d00ce019832c82db110c0b642eb87b21192095c12b05d509a623f8268819f0e5c0674395872a033a1c9c393019d0e461c880ce87330e64067412d825a033a098c131019d047e08f80ce82430484067437b86f6033a097c12f019d0d461a880ce869f0d3c067435586aa033a1c5c38b019d0e3e1c780ce861f0c3c067438d871a033a184c309019d)))) (q (q (ReplayFast.packedGroup 6 0x166c110858e82f30e641ca837b06ad04ce33b82230bd5032e0cc8131067502861c7842280f3090437b4069825e097420c8069019d00a609782b304ba0c7c0148132806b0f0c151839b06820ac40bb80cb01420b8c26b8079006a0af2009c0110025025618a809506390276154809d0da5004e0078009008a004a0bbc31107360a8c065843882e30a8c14d4005833a001202ec1c900b905b620a805c82cb06741364161849601720aec52b00b9056634a805c80cf06740334065833a0192031c19d00c505560ce819682a706740a9415187e601720a7c24300b905360ea805c822f045c2d884090b4505162f781170b4902d634680b4824309040d840bf86f60e4a053c37b017e0d841c9812101d5017e2178319062a0c4c02f829681430e6c0a2404b8ade012c07a407786120ee4179404b827a162c00e857503be0c342c4814d0ade1bd403b8291009600ee053803a80ef04f42c5801d0aea0534186814f0a560542025c57b027a162c00e8575029e14ac18685890ade1bd40ac81df00ba16140a4814d048215cc1248569046e15242bb839507320a4412782d300ee02840ae82bb03a2059c1ea8405009605540c2415d827a162c00e8575029e15bc295805d0b0a05242c4842d0b0102860f385070a2213342658211014207da0a8c1df02620a1c0a8844c82b3077c186830f05a602340a8c16305f200120a6c13d0b1600742ba856f029a03d42b7414f8ade03d409e858b003a15d4229814d8362034a0a2c4c10196141a09ec589061a04f40a28570827b0c3409e8575041215ba09ec13d01a615ba0a2c56f027a117202bc39b0546015a09ec3b7070a0974133846d080e023209dc3ef07e210ea09cc5e10cca083c2fd41138226008c2e941138bd210cc237846b04d6078c1db85cf042e08542b7859f02e2044c2088453016d008e2f482270ade17a410981770046173a09ac36d06d20bdc26e411d86120cb2082c1ed04aa13ba065c443056208d4289856101b1025e0ec805c80fb0fbc1b5406980d6047412f4047836e11b2019c24700b900be107858e802b0e5c2e8400185620d141cd8437079600bc000814b024604e42a785070a22142402380150426144c261853500fa032c1d58449097206d423a82810a3e069c0d583e105e100be1588345073610dc1e5803302720e9c28385110a1e14241098225044e144c26184a90a6a047c01780cb0756112409a84a102ba11d414081a909a61c72019c2b1068a0e6c21b83cb028a04fc034803309f612641098227023d01a6158834507360f2c28a851b0a1212a41d182bd00f20fb4113803582ca10f40174033827e05141588345073610dc1e580cb075606d4019807909b212a4284853907be112423a821305e2025c03e403381960f2c1cd813f028a084c1588437075606d401a834500fa00cc25e829904c201a4082816c82730e6c21b83cb074e1424141853503e1048e1e581b2806710dc15883ab036a00d403e8033097a0c5c034832b020a118a08fc07d005e128c25e411b847a112c30481ef021104661898365063503de1518347064613d4278849f0a1a10b4260814b027e0fb40d2810901ed009e0b483e5004d044611085de820f17e4081c20f0bbd03d629d86fd0b11034e10b86f50b11017602e85bf0b9a083c2de40d1876a1182066c3ff07ce08c423640c986aa0b22039c30b00e5017602e85bc80e70a34147812104b900ee0b383d30075017602e8072818b0c2c16040b788fe09a42268394816b05641d6816680fb0eac1d781b5016901ce2e185cd043a16f202fc14d08f501762e6822104461674012856c809f017c02e803f83da0bfa01cc485084d002e2dc807d007e013c005826702c6023200cc0fb0c2d002e2dc800b0072013c01f807d0b1219dc2f4816302b2159431b8671036208dc1868249048e09042cd85cd0c2e02640a4844b01f613141d080190c8a029c04640198132052407d84c70a1a132413984c5099a079c1cd83c304a2006403983eb05c2042411786090346093c08c80f4814f0b4c144821a811b0c2c0188471052101f601f804f0072002c2dc85e90cbe11e4100825b0c2e079c169830d07c619c408d864507360f0c151859b00e608ec2e68297038e091c1f9813d00f901ce11c805782920a5a018c131055d00160ff8291018a04c40838005001a05540c1803100ad013e2dc81df007d01261bf8394807f002c2c480450c5500ee13282d304ee1b7a01cc5b902ce002c2c483d500720754022862b08b206240c283f700ae09ec0ea830b036206bc21140398b9a16e400585e9007a0f540b385890aca197c23c80450c56123c22c81df0c2e19140c4818507ee109411c81e70692081401f813d00ae093c13380b303ee01dc33b84c50992112c2668541095e13cc116822b0192040c0c7819308fa140c29182ad08ce0b7c024400b8b72002c0b383d50119002e00585b9022e0c9415c86710836029c31581d70cee14bc045864500e615fc102804f03c20c3c059818b007204f419f803a811b029c31581d70cee1a142bf408b87b2048a039c1590ce2045c192841b0b9a029c31581d70cee159431b82b10196145428d84ed0a1212d42bf81e1061e00e419f865f062201cc151808503ba03641f683eb0636023400b813f06b2120a005c5b9014e18ac0eb86770afe013c005406186fa) (ReplayFast.packedGroup 6 0x77c1fd802303ca19141a4804b025e0bd430b8293047600cc02b8670800719c41f785e90cbe029401e85650c6e0f7400080cb028e014c30b844b03ce08ec07d84c50992131c26684f30a1a0154217839b073e104c0c6822b045e095c12c80e301c2000c190836701e60424240804107f1000e15182a70552000a02ac1db06320e9a00bc0170c2e014e1208072808b0c241dc8368802f004c1f785e90cbe08ec00b8671008a051c00580d2808b08ec0f380a5061a036c32280f50047077c16040178ce2004c09783dd061a005c01980970525005e2f481e70cbe02942b28637029207dc06d84c50992131c32284f30a1a0c241aa811d06b61b4c1b180d5054e0aa404a831d0b7211ec24681570622064409b866502b60082009c30d002618340af836d08420dc40ae8237048200bc33886170bd205240f38017025e04741ba8645067e197c05280da802f0c341b68671084217a4120861703ce05740a48371005e08dc16e85650c6e0004065804b013207dc26284c9098e1334279850d002e197c011809d02360954301821f0015008e1b6815d061a19c40a481e703ee131c2868017098a0b742b286370002032c19f834900be0dd432281db073601da00bc39d07d60e92009c0130046011400b4047845618240c780de808b0c341b68307000204bc1ba839506a20e1c24b8115040600d601a82150b9d00d60b986ec8047004c1108530802f08a40254013802600041868017060e008c2cf81df0846107c1ea83a9056e070418f804b0402085a011c30d002e0db40098371005e1084120815d060e008c2da85a30286079c01a833f0dda03d408e85af014a03b201ac30d06da0dd409782230095008e186800103be108c20f83d507520adc037822300aa012a00bc4db0a62088c107804b004a1412009c01300960fc4022401387e214c41f8820f044206ec01284da800300040098017070a0df412e860d00fa088c025812f0d4a083c0dd4017802e000418680b708ca11ba00bc44f002700d40008017025e014c186806100260db40af85310046088426d40238a62057c012820f0a09004e18680010026005c05b811d070a097403a841f08460bec23486c90779005e000830d027a005c01a8013089a011c05b8023070a097406284d4808f04f401a830d0002004c226806100a60db40af8045844614c201ac001061e09ac186846f070a115a011c0b707320e041ab40178e2a04f2009c1cf0dfd000618680010026005c1b6830706ea008c1388034802f014c00b80090022003c22085008047101c023841e802f0004186801680270004029830d07e2011401180710a020df4009404580020c3400b860c80470874011401786fa0bdc009c393010e07d2000c05300fe0e041be801707e2054416b860d00220024007849b00260a7c1aa804d057e0004041822509b5005e00b8035827a0114315845f0ba5005e00b8089006a18ac040c7270b4900d600b80890431005e03f838101f2005c3388627043a179200bc30d00ba01fc1c0841b06aa031c1b9833f002e0374322401783e60ac406c84f90162142401a801703b901fe029830d00fe0c1c187838b08de11ac2038075021e044c1b08501043a057a000c15f0002137203fc30d08de0c34029807f010201c41ca812d027a18ac056c2230ba5020603f830d08660cfc029805d008a012c1aa8351025a19fc1ca806106c60db4078815f078e05dc26e407f84ea014c03f82f706da057c0088009001e141410784fe80ff0c340fa839480e30bdc1b6850080a70c341ff805308d50006151800080bb197c02cc1eb0c41014e1f783ff07ce0e1418683ff07de045c20f81cd037a0174068805900a6030c0b4826f02a9016602c8389061a0ffc1f78117083e0e140de80750102073412e837900ba034415c83bd05860ba4003815504de01c202cc30d07fe0fbc08b841f070a06f403a807f00b2073412e805d06f2034439283e708da03340b28279049a0034003802701de0ef407e84870159045e1c283ef061a0c3c162807481e30bdc1b6849a8193075c315405584ba0c7a028c30d03ce079425585a1048210aa015c23f029207dc07284c909e601540128355023a01441b1802b0b6101560fb84c909e601541e0811d00420d8c015813880ab07dc263850d099213cc37686d300aa0a8406440ed804a10ac2d482370796036a072c149047e03942d483cb041e036c2d0843103ce05c408b40e5847e0524012820f0be60f2c06d82f50415036e15181f7052e132421784f30e2d024e1a380930b52009410785f2812704bc1a1833f023a0c24067835d01aa16c402886ec80f3032c0498221024e029403c85a501e2083c2f78145064a01541aa808b0572059c0c382d501da1bc203cc1490c360f2c10785ef044216940a2832502e20ad403c409381960c3401781270292031c092836f090e186c1e582a30442169410785ef028a0c9418882b500f20e9c0b885070126076c249824501ca0b5c22a4079873602a2036c12f05fa036c0368081011a01e41494133873218bc06740cb819619da05fc2f7017d032e065820f0bd5032e09985bb0c0a17ac06580250c5a087433b41338cee08842f540cb8266162a039c30b019601ca0bdc14d058100be2c7859b005e08742ca402f8b3605ec01785690446163a017c58d0b360094017859082f7)) (q (ReplayFast.packedGroup 6 0xe4c1bf825d059e0e64187835f001200bc0058075056a0004065831f04c6070c0df800d0bca177c2e885e10bb2173c2258343062207b410a819b069a167a006c02f041e08842fc85ff08ee024c072400b8ce217a433286450cbe0524052808509ea0a4c265824100310026124810101fe018a003c0070002032c06481270ba6083c2f740078002032c0648007044e0072003c00101960c3400182f7000e002419f80130192174c3108623001605440078455003600bc0a782b50c36029425582a30896079c29380168017000406580070192174c005862080130004065800d0002032c064830d00060bdc025801100120582008c01106e6012c009800101960324017802100360544004c0090195008606580c9056a001c00e85d30c42188c30d80a503e6005e11080168023012c009800101960324186800305ee0e4c1c88125061200bc15a8007003a174c310861b00f2054422a82210022005e05485a48027000c1bd8013009602f41a88338802b0cf438980c101d5004e00080cb001b032411380ac8013001c00e85d300f21882001c0010196000c09d800300ba000c00080cb024e174c186800d08760c1c06480070012004c2d283d500160562009c0030002032c39380c8801b0004065800301920c34004805d024e0f5c006816d0101002600080cb0006032400a801707de0c3400180130011006e186801b002705ec009401b8002032c00a80c8802f002418480010196000c186843b07e205d41ec8012802b0164006c0cb000e049c00640138002032c064812701010026001805d061a000c00080cb001210ec1f8830702ea0ef40b980c90372049c00380130c35002600080cb019206e41f7800700ba049c004861b077a05cc009c5d30002032c064834705460e6c21a830d0016003c01780a5002211541b1832309d613c428984990a1a077438d845f0282031c107811f05620512008c0a5068e0a8c0a7820f0c0e112c11181e70096149c0a2400f861a0dbc0b040098002032c00380c9037207a4093861b0102000406580c9061a002400681588013000406580c907de0c34004841d029a00362e9800b80f2117a004c30f0602000406580c9068e0a8c1cd843507ea100430c80750562188c1c183350ba60d4422f4007824e189a001c30d00060efc003860d0012077c01184230c8a0c1c0af848907f50026003860d00060efc000830d0b72002433883cf0c8a0c2403b800d0042108c0af825d06da04741ca849700960454395820d0406180a004c3c50ce1001e00180070012001c001800b06da003c1e683cb09b600342d4400f877e0c3409a85b506120f42005c00700060004186800b0b6a0f441848077001a008408e85e5072a137424b804b070e045410682030bfd002e003800300020c341e683cb0b521cac1848077001a008408e839509b6125c0258387022a080c10685a080130f041e485b4800f000c00383fb00160fc416580110012003c14f83cb05b602a404586f509fd002e00383fb03be000c1df830d0046108c18384dd07960132003c003061a0f1c1e081fb00461902001c01307ba0fbc005802f0006005c11b82410066001c02580150036088c18680230696077c00080cb086a177c2ea85510ba217642f2809b089603dc1b18217011e178417c830f026200c420f83950732093c1fa83730662119c05a8204803714ec025401587f614ea003c013001600bc001801700020c34097800707f6003400a830f00360d440b5804108a60e4c199806c80370054187800d056a0fec0b58040802b0fec00b8033061a0fbc00683d7082609041b4841f039e01a40aa8351004e005437682150b3d005602a85a0801b0c340224007825e004c005802f0006005c0198241046e0fbc168800101960c340038351001a0c2415280cf04ba107c20080750a52006c033400d805e07a40068107002a173c23b820b044217cc1a3805f0b9d0056063827f002a083c2ec4015842a083c2a885d507ba00540f682550bca0a8c01485070a22143c28584cd098604140278035006e052c01f811b0606010a01bc1ed04aa041402780350546112c0d58037007e046c03d804386ce0b9201bc2a301460bb407b804306ce011a01ac2a3089606841f6811b008e028c02182ec80530a8c1cd81ed08960d1c21a842d0246130409f81a107da041426784b109220464205400d817a02e406b8611015d001e009800b005e000c00b8033048200d401280570222004c005802f000600d40308017048200cc01280570002032c21a82210bc20d0c2ec82b1000e02cc37280b10bc9001e00983ef061a002c0178003006a00940308001005204bc003825d077a0282003c02500de01ac095816f001a001c01b870080c30094097800b061a00041848355026601bc05d812b01ae184435f816e80af002c017830d0b3e16bc2d185b1014a079c1a1802b0b6900d6063801700660904005802f061a00d402b85cf0bf217ec052820b0686017e01585fe80af000406583ef061a00d413f8103041e167c00a85e10046112c0f68343062217640cd85e480ab08842e7404187de104c06183fc802f010400b830d0a76012c21580348083005c186859f0dda10ac37e4017861a077c0d88017007b085c0254017825e0a4a005c30d0915000e186801307de17a432f80a5002e000c00585b90c06) (q (ReplayFast.packedGroup 4 0xc3c0ef810b00ea14f40464011867a0054048400d8022003c00182f700120dec1b0800b009614ec1ea81e9042e003400a4011800e0c34007800305ee00240bc844d06f60d8402582f303d214ec00f80910679003e00182f7061a0c24007837b069d003e004804b0a76085c184800900060c3417b800702ba00040ef83d90362116401d8039000b058c002400b800e0924094800e8013001c09780090492003a004c00906a20c3400182f7000e04740ae802f001619c42f486650c8a197c0a480a5010a13d400684cb0031002e0178009067e000c17b800702ba0c340068011041e08840098025041617fc00585f8802700bc2da85af00a2002a008c007025e003c00182f70022004c12e81df050a0dfc2cf8361042a0434155401380060c3417b80010196001c00685d1089600241a885e10bbe027c19f812f05b20c7c127853d0026108c20f839507ea070c1d4837308ce09f41d98547040a12d41944013800e0c7c00080cb00060c3417b800d0ba2112c00483510bc2177c188811d0bb2179415a833f061e0e3c03a85cf038606fc0f6819b06ed0046003812f08a2003e003800305ee0c3422a829304ba105c024400d80a6001a005c0a500550026186800305ee001c097839306fe0974149800704820c3400182f7000e0574097811d017e) (ReplayFast.packedGroup 3 0x80030012012c003853b0362085a000c00f0012002c1ab800700020c34035830f026204ca001c00b000600240258007000a0b4c10b40038012001c00182f7061a0974145837f0949001600580090096000c18682f7000e0574006844d0022001429d4011801200f2006c30d0522001a005c0090096085c0058003059e0bdc003815d001a0c3c032837b06c2003c14e80090156004412080e70466048403a819502a6016c01680e8802300340038011082e000c17b800b061a0e3c05340118012012c29d800f0012002c001837b05ee0d84186800708aa090400881e9001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1862517 : (runProg 5 (evenMask 217) (s1862517,get4 s1862517 0) p1862517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h120 h122 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1862517 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u120 Z2836 120),Z4045⟩,⟨(R u71 Z366 71),(R u28 Z1619 28),Z3300,(R u71 Z366 71)⟩,⟨Z702,Z2011,Z3756,Z702⟩,⟨Z1009,Z2414,(R Z3951 u106 106),Z1009⟩⟩,⟨⟨(R u65 Z65 65),(R u28 Z1409 28),(R u120 Z2910 120),(R Z4070 u106 106)⟩,⟨Z457,Z1712,Z3351,Z457⟩,⟨Z794,(R Z2142 u58 58),Z3823,Z794⟩,⟨Z1083,(R u57 Z2503 57),Z3982,Z1083⟩⟩,⟨⟨Z153,(R u126 Z1530 126),(R u57 Z3012 57),(R Z4108 u114 114)⟩,⟨Z538,Z1865,Z3512,Z538⟩,⟨Z873,Z2225,Z3880,Z873⟩,⟨(R u71 Z1174 71),Z2649,Z4001,(R u71 Z1174 71)⟩⟩,⟨⟨Z285,Z1583,Z3232,(R Z4140 u48 48)⟩,⟨Z605,(R u37 Z1911 37),Z3663,Z605⟩,⟨Z945,(R (R Z2325 u105 105) u125 125),(R Z3928 u114 114),Z945⟩,⟨(R u120 Z1227 120),(R u37 Z2710 37),(R Z4026 u90 90),(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u28 Z1395 28),Z2843,Z4053⟩,⟨(R u71 Z370 71),Z1636,Z3318,(R u71 Z370 71)⟩,⟨(R u71 Z739 71),(R u120 Z2054 120),Z3776,(R u71 Z739 71)⟩,⟨(R Z1021 u92 92),Z2462,(R Z3957 u124 124),(R Z1021 u92 92)⟩⟩,⟨⟨(R u65 Z69 65),(R u28 Z1414 28),(R u57 Z2922 57),Z4074⟩,⟨Z477,Z1732,Z3388,Z477⟩,⟨Z800,Z2193,Z3835,Z800⟩,⟨Z1098,Z2594,Z3987,Z1098⟩⟩,⟨⟨Z162,(R u126 Z1542 126),(R Z3073 u58 58),Z4117⟩,⟨Z568,Z1870,Z3569,Z568⟩,⟨Z882,Z2238,Z3895,Z882⟩,⟨(R u120 Z1212 120),Z2656,(R Z4010 u48 48),(R u120 Z1212 120)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1588,Z3257,(R (R Z4147 u48 48) u114 114)⟩,⟨Z644,(R u101 Z1936 101),Z3696,Z644⟩,⟨Z958,(R u126 Z2358 126),Z3939,Z958⟩,⟨(R u57 Z1244 57),Z2753,(R (R Z4031 u90 90) u124 124),(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u28 Z1399 28),(R u120 Z2891 120),Z4057⟩,⟨(R u65 Z424 65),(R Z1657 u92 92),Z3327,(R u65 Z424 65)⟩,⟨(R u71 Z746 71),(R u57 Z2067 57),Z3783,(R u71 Z746 71)⟩,⟨Z1028,Z2482,Z3963,Z1028⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1475,(R u57 Z2927 57),(R Z4086 u106 106)⟩,⟨(R (R Z492 u90 90) u106 106),Z1773,Z3456,(R (R Z492 u90 90) u106 106)⟩,⟨Z804,Z2203,Z3854,Z804⟩,⟨Z1124,Z2619,Z3991,Z1124⟩⟩,⟨⟨Z185,Z1560,(R u126 (R u122 Z3202 122) 126),Z4123⟩,⟨Z579,(R u101 Z1892 101),Z3613,Z579⟩,⟨Z902,Z2256,(R Z3903 u90 90),Z902⟩,⟨Z1219,Z2667,(R Z4018 u90 90),Z1219⟩⟩,⟨⟨(R u71 Z331 71),Z1594,(R Z3262 u123 123),(R (R Z4155 u114 114) u124 124)⟩,⟨Z652,(R u37 (R u7 Z1962 7) 37),Z3712,Z652⟩,⟨Z969,(R u126 Z2375 126),Z3943,Z969⟩,⟨(R u28 Z1290 28),(R u126 (R u120 Z2793 120) 126),Z4037,(R u28 Z1290 28)⟩⟩⟩,⟨⟨⟨Z61,(R u28 Z1405 28),(R u120 Z2904 120),Z4066⟩,⟨Z452,(R u37 (R u1 Z1677 1) 37),Z3336,Z452⟩,⟨Z758,Z2119,Z3789,Z758⟩,⟨(R Z1072 u69 69),Z2487,Z3975,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1505,(R u57 Z3002 57),(R Z4098 u124 124)⟩,⟨Z523,Z1817,Z3501,Z523⟩,⟨(R u65 Z840 65),(R (R Z2219 u105 105) u123 123),Z3863,(R u65 Z840 65)⟩,⟨(R u71 Z1165 71),(R Z2643 u113 113),(R Z3996 u124 124),(R u71 Z1165 71)⟩⟩,⟨⟨Z190,Z1569,Z3214,Z4131⟩,⟨(R Z596 u92 92),(R u101 Z1901 101),Z3653,(R Z596 u92 92)⟩,⟨Z917,(R u37 Z2278 37),Z3910,Z917⟩,⟨(R u120 Z1223 120),(R u120 Z2692 120),(R Z4022 u90 90),(R u120 Z1223 120)⟩⟩,⟨⟨(R u7 Z341 7),Z1600,(R u126 Z3293 126),(R u7 Z341 7)⟩,⟨Z695,(R u101 (R u71 Z1988 71) 101),Z3718,Z695⟩,⟨Z997,(R Z2404 u48 48),Z3947,Z997⟩,⟨Z1341,(R Z2829 u56 56),(R Z4041 u106 106),Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u120 Z2837 120),(R Z4047 u124 124)⟩,⟨(R u71 Z367 71),(R u28 Z1624 28),(R u126 (R u120 Z3304 120) 126),(R u71 Z367 71)⟩,⟨(R u7 Z707 7),Z2024,Z3757,(R u7 Z707 7)⟩,⟨(R Z1017 u92 92),Z2415,(R Z3953 u48 48),(R Z1017 u92 92)⟩⟩,⟨⟨(R u65 Z66 65),(R u28 Z1410 28),(R u120 Z2911 120),Z4071⟩,⟨Z458,Z1726,Z3357,Z458⟩,⟨Z796,(R Z2143 u58 58),Z3825,Z796⟩,⟨Z1086,(R Z2562 u58 58),Z3983,Z1086⟩⟩,⟨⟨Z154,(R u126 Z1535 126),(R u57 Z3013 57),Z4109⟩,⟨Z540,Z1866,Z3534,Z540⟩,⟨Z875,Z2226,Z3881,Z875⟩,⟨(R u71 Z1175 71),Z2650,Z4002,(R u71 Z1175 71)⟩⟩,⟨⟨(R Z296 u69 69),Z1584,Z3233,Z4142⟩,⟨Z609,(R u37 Z1913 37),Z3665,Z609⟩,⟨Z948,Z2329,Z3930,Z948⟩,⟨(R u120 Z1228 120),(R u37 Z2712 37),(R (R Z4027 u48 48) u90 90),(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u28 Z1396 28),Z2847,Z4054⟩,⟨Z386,Z1646,Z3319,Z386⟩,⟨(R u71 Z740 71),Z2055,Z3778,(R u71 Z740 71)⟩,⟨(R Z1022 u92 92),Z2472,Z3959,(R Z1022 u92 92)⟩⟩,⟨⟨(R u65 Z70 65),Z1469,(R u57 Z2923 57),(R Z4076 u124 124)⟩,⟨(R (R Z489 u90 90) u106 106),Z1735,Z3390,(R (R Z489 u90 90) u106 106)⟩,⟨Z801,Z2194,Z3837,Z801⟩,⟨Z1102,Z2615,Z3988,Z1102⟩⟩,⟨⟨Z179,(R u126 Z1546 126),(R u57 Z3118 57),(R Z4119 u48 48)⟩,⟨Z574,(R u37 (R Z1888 u5 5) 37),Z3570,Z574⟩,⟨Z883,Z2239,Z3896,Z883⟩,⟨Z1213,Z2661,Z4012,Z1213⟩⟩,⟨⟨(R u71 Z320 71),Z1589,(R (R Z3258 u123 123) u125 125),(R Z4148 u48 48)⟩,⟨(R Z646 u69 69),(R u101 Z1938 101),Z3707,(R Z646 u69 69)⟩,⟨Z961,(R u126 Z2365 126),Z3940,Z961⟩,⟨(R u57 Z1245 57),Z2760,(R Z4033 u90 90),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u28 Z1401 28),(R u120 Z2896 120),(R Z4058 u48 48)⟩,⟨Z440,(R Z1658 u92 92),Z3328,Z440⟩,⟨(R u71 Z748 71),(R u57 Z2070 57),Z3784,(R u71 Z748 71)⟩,⟨Z1032,Z2484,Z3964,Z1032⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1495 u89 89) u125 125),(R (R u57 Z2929 57) u58 58),Z4088⟩,⟨Z493,Z1799,Z3458,Z493⟩,⟨Z806,Z2214,Z3858,Z806⟩,⟨Z1128,Z2627,(R Z3992 u48 48),Z1128⟩⟩,⟨⟨Z186,Z1562,(R u126 (R u122 Z3203 122) 126),(R Z4126 u124 124)⟩,⟨(R Z593 u92 92),(R u101 Z1895 101),Z3620,(R Z593 u92 92)⟩,⟨(R (R Z912 u90 90) u114 114),Z2258,(R Z3904 u90 90),(R (R Z912 u90 90) u114 114)⟩,⟨Z1220,(R u120 Z2679 120),(R Z4019 u90 90),Z1220⟩⟩,⟨⟨(R u71 Z332 71),Z1595,Z3264,(R Z4159 u124 124)⟩,⟨Z661,(R u37 (R u7 Z1971 7) 37),Z3713,Z661⟩,⟨Z970,Z2382,Z3944,Z970⟩,⟨(R u28 Z1291 28),(R u126 (R u120 Z2794 120) 126),Z4038,(R u28 Z1291 28)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u28 Z1406 28),(R u120 Z2906 120),Z4067⟩,⟨Z453,(R u37 (R u1 Z1678 1) 37),Z3337,Z453⟩,⟨Z787,(R Z2138 u58 58),Z3791,Z787⟩,⟨(R Z1073 u69 69),(R u57 Z2490 57),(R Z3977 u124 124),(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1506,(R u57 Z3003 57),Z4104⟩,⟨Z525,Z1818,Z3503,Z525⟩,⟨(R u65 Z849 65),(R (R Z2220 u105 105) u123 123),Z3866,(R u65 Z849 65)⟩,⟨(R u71 Z1167 71),(R (R Z2644 u113 113) u123 123),Z3998,(R u71 Z1167 71)⟩⟩,⟨⟨Z192,Z1580,Z3219,(R (R Z4133 u48 48) u106 106)⟩,⟨(R Z597 u92 92),(R u101 (R Z1904 u69 69) 101),Z3656,(R Z597 u92 92)⟩,⟨Z921,Z2299,Z3916,Z921⟩,⟨(R u120 Z1224 120),(R (R Z2697 u114 114) u124 124),(R Z4023 u90 90),(R u120 Z1224 120)⟩⟩,⟨⟨(R u7 Z344 7),Z1603,(R u126 Z3294 126),(R u7 Z344 7)⟩,⟨Z697,(R u101 (R u71 Z1997 71) 101),Z3721,Z697⟩,⟨Z999,Z2409,Z3948,Z999⟩,⟨(R u28 Z1349 28),(R Z2830 u56 56),Z4042,(R u28 Z1349 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u120 Z2839 120),Z4049⟩,⟨(R u71 Z368 71),Z1634,(R u126 (R u120 Z3305 120) 126),(R u71 Z368 71)⟩,⟨(R u7 Z723 7),(R (R Z2035 u48 48) u56 56),Z3763,(R u7 Z723 7)⟩,⟨(R Z1018 u92 92),Z2418,(R Z3954 u114 114),(R Z1018 u92 92)⟩⟩,⟨⟨(R u65 Z67 65),(R u28 Z1412 28),(R u57 Z2920 57),(R Z4072 u48 48)⟩,⟨Z459,Z1728,Z3359,Z459⟩,⟨Z797,Z2170,Z3830,Z797⟩,⟨Z1095,(R Z2563 u58 58),Z3984,Z1095⟩⟩,⟨⟨Z156,(R u126 Z1536 126),(R u57 Z3014 57),(R Z4111 u124 124)⟩,⟨Z541,Z1867,Z3563,Z541⟩,⟨Z877,Z2231,Z3883,Z877⟩,⟨Z1209,Z2651,Z4004,Z1209⟩⟩,⟨⟨(R Z297 u69 69),Z1585,Z3234,(R Z4144 u124 124)⟩,⟨Z635,Z1931,Z3670,Z635⟩,⟨Z950,Z2336,(R Z3933 u124 124),Z950⟩,⟨(R u57 Z1239 57),(R u101 Z2729 101),(R (R Z4028 u90 90) u114 114),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u28 Z1397 28),Z2850,Z4055⟩,⟨(R u1 Z389 1),(R Z1654 u92 92),Z3321,(R u1 Z389 1)⟩,⟨(R u71 Z742 71),(R u120 Z2056 120),Z3780,(R u71 Z742 71)⟩,⟨Z1023,Z2478,Z3960,Z1023⟩⟩,⟨⟨Z87,Z1470,(R u57 Z2924 57),Z4078⟩,⟨(R (R Z490 u90 90) u106 106),(R (R Z1759 u106 106) u114 114),Z3427,(R (R Z490 u90 90) u106 106)⟩,⟨Z802,Z2195,Z3839,Z802⟩,⟨Z1119,Z2616,Z3989,Z1119⟩⟩,⟨⟨Z181,(R Z1547 u90 90),(R u57 Z3124 57),(R Z4120 u114 114)⟩,⟨Z576,(R u101 Z1889 101),Z3589,Z576⟩,⟨Z884,Z2243,Z3900,Z884⟩,⟨(R u120 Z1215 120),Z2662,(R Z4014 u124 124),(R u120 Z1215 120)⟩⟩,⟨⟨(R u71 Z321 71),Z1590,(R (R Z3259 u123 123) u125 125),(R (R Z4150 u48 48) u124 124)⟩,⟨(R Z647 u69 69),(R u101 Z1939 101),Z3708,(R Z647 u69 69)⟩,⟨Z964,(R u126 Z2369 126),Z3941,Z964⟩,⟨(R u57 Z1248 57),Z2772,Z4034,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u28 Z1403 28),(R u120 Z2898 120),Z4060⟩,⟨Z447,(R u37 (R u1 Z1666 1) 37),Z3334,Z447⟩,⟨(R u71 Z749 71),(R u57 Z2074 57),Z3786,(R u71 Z749 71)⟩,⟨Z1060,Z2485,Z3965,Z1060⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1496 u89 89) u125 125),(R u57 Z3000 57),(R Z4092 u114 114)⟩,⟨Z514,Z1813,Z3477,Z514⟩,⟨(R u1 Z823 1),(R (R Z2217 u105 105) u123 123),Z3859,(R u1 Z823 1)⟩,⟨(R u7 Z1148 7),(R (R Z2641 u113 113) u123 123),(R Z3993 u114 114),(R u7 Z1148 7)⟩⟩,⟨⟨Z187,Z1566,(R u126 (R Z3208 u125 125) 126),(R Z4127 u124 124)⟩,⟨Z594,(R u101 Z1896 101),Z3632,Z594⟩,⟨(R (R Z915 u90 90) u114 114),Z2267,Z3906,(R (R Z915 u90 90) u114 114)⟩,⟨(R u120 Z1221 120),(R u120 Z2680 120),(R Z4020 u90 90),(R u120 Z1221 120)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1597,Z3271,Z4161⟩,⟨Z673,(R u37 (R u7 Z1973 7) 37),Z3715,Z673⟩,⟨Z973,Z2394,Z3945,Z973⟩,⟨(R u28 Z1302 28),Z2806,Z4039,(R u28 Z1302 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u28 Z1407 28),(R u120 Z2907 120),Z4068⟩,⟨Z455,(R u101 (R u65 Z1692 65) 101),Z3338,Z455⟩,⟨Z790,(R Z2140 u58 58),Z3818,Z790⟩,⟨Z1076,(R u57 Z2493 57),Z3980,Z1076⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1508,(R u57 Z3010 57),(R Z4105 u106 106)⟩,⟨Z529,Z1839,Z3505,Z529⟩,⟨Z864,(R (R Z2222 u105 105) u123 123),Z3868,Z864⟩,⟨(R u71 Z1169 71),(R (R Z2646 u113 113) u123 123),(R Z3999 u90 90),(R u71 Z1169 71)⟩⟩,⟨⟨Z261,Z1581,Z3225,(R Z4135 u106 106)⟩,⟨(R Z598 u92 92),Z1905,Z3658,(R Z598 u92 92)⟩,⟨Z930,(R u101 Z2304 101),(R Z3922 u106 106),Z930⟩,⟨Z1225,Z2700,(R Z4024 u90 90),Z1225⟩⟩,⟨⟨(R u71 Z362 71),Z1605,(R u120 Z3298 120),(R u71 Z362 71)⟩,⟨Z700,(R u101 (R u71 Z1999 71) 101),Z3722,Z700⟩,⟨Z1000,Z2411,Z3949,Z1000⟩,⟨Z1384,(R u120 Z2833 120),(R Z4043 u48 48),Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1392 u92 92) u123 123),(R u120 Z2841 120),Z4050⟩,⟨(R u71 Z369 71),Z1635,(R u126 Z3306 126),(R u71 Z369 71)⟩,⟨(R u71 Z736 71),(R u120 Z2051 120),Z3775,(R u71 Z736 71)⟩,⟨(R Z1020 u92 92),Z2434,Z3955,(R Z1020 u92 92)⟩⟩,⟨⟨(R u65 Z68 65),(R u28 Z1413 28),(R u57 Z2921 57),(R Z4073 u114 114)⟩,⟨Z467,Z1729,Z3384,Z467⟩,⟨Z798,Z2191,Z3833,Z798⟩,⟨Z1097,(R Z2565 u58 58),Z3986,Z1097⟩⟩,⟨⟨Z157,(R u126 Z1541 126),(R u57 Z3015 57),(R Z4115 u106 106)⟩,⟨Z546,Z1869,Z3568,Z546⟩,⟨Z879,Z2237,Z3885,Z879⟩,⟨Z1210,Z2655,Z4007,Z1210⟩⟩,⟨⟨(R Z298 u69 69),Z1586,Z3237,Z4146⟩,⟨Z641,(R u101 Z1933 101),Z3674,Z641⟩,⟨Z952,Z2347,(R Z3934 u124 124),Z952⟩,⟨(R u57 Z1242 57),(R (R Z2748 u113 113) u125 125),(R Z4029 u90 90),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u28 Z1398 28),Z2858,(R Z4056 u106 106)⟩,⟨(R u65 Z415 65),(R Z1655 u92 92),Z3322,(R u65 Z415 65)⟩,⟨(R u71 Z745 71),(R u120 Z2057 120),Z3782,(R u71 Z745 71)⟩,⟨Z1025,Z2479,(R Z3962 u90 90),Z1025⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1472,(R u57 Z2926 57),Z4080⟩,⟨(R (R Z491 u90 90) u106 106),(R (R Z1763 u106 106) u114 114),Z3437,(R (R Z491 u90 90) u106 106)⟩,⟨Z803,Z2201,Z3840,Z803⟩,⟨Z1120,Z2618,(R Z3990 u106 106),Z1120⟩⟩,⟨⟨Z184,Z1553,(R u126 (R u122 Z3201 122) 126),(R Z4121 u114 114)⟩,⟨Z577,(R u101 Z1891 101),Z3593,Z577⟩,⟨Z891,Z2254,Z3902,Z891⟩,⟨(R u120 Z1217 120),Z2663,(R Z4017 u90 90),(R u120 Z1217 120)⟩⟩,⟨⟨(R u71 Z330 71),Z1592,(R (R Z3260 u123 123) u125 125),(R Z4153 u114 114)⟩,⟨(R Z651 u69 69),(R u101 Z1940 101),Z3710,(R Z651 u69 69)⟩,⟨Z966,(R u126 Z2371 126),(R Z3942 u90 90),Z966⟩,⟨(R u57 Z1253 57),(R u126 (R u120 Z2781 120) 126),Z4035,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u28 Z1404 28),(R u120 Z2901 120),(R Z4062 u124 124)⟩,⟨Z451,(R u37 (R u1 Z1672 1) 37),Z3335,Z451⟩,⟨(R u71 Z751 71),(R u57 Z2080 57),Z3787,(R u71 Z751 71)⟩,⟨(R Z1070 u69 69),Z2486,(R Z3973 u48 48),(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1500,(R u57 Z3001 57),(R Z4097 u124 124)⟩,⟨Z522,Z1814,Z3500,Z522⟩,⟨Z833,(R Z2218 u105 105),Z3861,Z833⟩,⟨(R u71 Z1163 71),(R (R Z2642 u113 113) u123 123),Z3994,(R u71 Z1163 71)⟩⟩,⟨⟨Z189,Z1568,Z3213,Z4130⟩,⟨(R Z595 u92 92),(R u101 Z1898 101),Z3652,(R Z595 u92 92)⟩,⟨(R (R Z916 u90 90) u114 114),(R (R Z2273 u106 106) u124 124),Z3908,(R (R Z916 u90 90) u114 114)⟩,⟨Z1222,Z2683,(R Z4021 u90 90),Z1222⟩⟩,⟨⟨Z334,Z1598,(R u126 (R u120 Z3292 120) 126),(R Z4166 u124 124)⟩,⟨Z677,(R u37 (R u7 Z1974 7) 37),Z3716,Z677⟩,⟨Z993,Z2401,Z3946,Z993⟩,⟨(R Z1313 u58 58),Z2824,Z4040,(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u28 Z1408 28),(R u120 Z2909 120),Z4069⟩,⟨Z456,(R u101 (R u65 Z1698 65) 101),Z3339,Z456⟩,⟨Z791,(R Z2141 u58 58),Z3821,Z791⟩,⟨Z1080,(R u57 Z2497 57),(R Z3981 u90 90),Z1080⟩⟩,⟨⟨Z141,Z1517,(R u57 Z3011 57),(R Z4107 u48 48)⟩,⟨Z535,Z1842,Z3506,Z535⟩,⟨Z871,Z2223,Z3875,Z871⟩,⟨(R u71 Z1172 71),Z2647,Z4000,(R u71 Z1172 71)⟩⟩,⟨⟨Z264,Z1582,Z3231,(R (R Z4137 u106 106) u124 124)⟩,⟨Z602,(R u37 Z1910 37),Z3661,Z602⟩,⟨Z938,(R u101 Z2317 101),Z3924,Z938⟩,⟨(R u120 Z1226 120),(R u37 Z2703 37),(R (R Z4025 u90 90) u106 106),(R u120 Z1226 120)⟩⟩,⟨⟨(R u71 Z363 71),Z1606,(R u120 Z3299 120),(R u71 Z363 71)⟩,⟨Z701,(R u101 (R u71 Z2000 71) 101),Z3733,Z701⟩,⟨Z1002,Z2412,Z3950,Z1002⟩,⟨(R (R Z1388 u89 89) u92 92),(R u120 Z2834 120),(R Z4044 u114 114),(R (R Z1388 u89 89) u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1862517 ok1862517)
