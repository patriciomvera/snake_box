import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1570484 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3260675) (lf 141839281831940) (lf 141839281831940)) (lf 127004935774371) (lf 55531042054213) (lf 15772475619)) (node (node (lf 14027071633) (lf 3522881) (lf 14027071633) (lf 14027071633)) (lf 130303739076749) (lf 15906480325) (lf 16175145129)) (node (node (lf 101715631349911) (lf 3391859) (lf 101715631349911) (lf 101715631349911)) (lf 837769598262853778) (lf 122610110881943) (lf 1080995317913796782)) (node (node (lf 53328528777241) (lf 131954281152576) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021021) (lf 123709890977949) (lf 7986798647))) (node (node (node (lf 13221798021) (lf 3358995) (lf 13221798021) (lf 13221798021)) (lf 89464347790445215167578120) (lf 56630687899719) (lf 9003074085041039229124)) (node (node (lf 46730922074131) (lf 3342667) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 132506252353741) (lf 62129722712165)) (node (node (lf 32437673615379) (lf 3441023) (lf 32437673615379) (lf 32437673615379)) (lf 828762948696850582) (lf 53332287332425) (lf 132507057856721)) (node (node (lf 106113677861009) (lf 123159664394326) (lf 106113677861009) (lf 106113677861009)) (lf 34638576148527) (lf 9298154428528259072156) (lf 8389615675))) (node (node (node (lf 110512261243017) (lf 3359011) (lf 110512261243017) (lf 110512261243017)) (lf 8560118005452542083208) (lf 99135754527527676485877768) (lf 131407277777063)) (node (node (lf 954848893111279748) (lf 3211615) (lf 954848893111279748) (lf 954848893111279748)) (lf 35737416572945) (lf 5839151123) (lf 130307900350637)) (node (node (lf 85837127663781805736280084) (lf 125355600674856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12953526425) (lf 123709622395033) (lf 1007715)) (node (node (lf 11476983971) (lf 138554572243056) (lf 11476983971) (lf 11476983971)) (lf 140200686117023) (lf 140202699579551) (lf 139104127525053))) (node (node (node (lf 148437157003280) (lf 3359031) (lf 148437157003280) (lf 148437157003280)) (lf 1053937981860438178) (lf 181426532859980) (lf 57731139051561)) (node (node (lf 819742003801809042) (lf 3457383) (lf 819742003801809042) (lf 819742003801809042)) (lf 106114751733905) (lf 121510330785989) (lf 62129856929895)) (node (node (lf 86441664369572614550798358) (lf 1867876) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1548349) (lf 16846119067) (lf 1728691)) (node (lf 125905692598437) (lf 106115691421881) (lf 123709622460577) (lf 140204511576254)))) (node (node (node (node (lf 10872832132) (lf 3416479) (lf 10872832132) (lf 10872832132)) (lf 127005338427555) (lf 55531042021381) (lf 1876069)) (node (node (lf 1543675923) (lf 3227975) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486540) (lf 15906480269) (lf 1925227)) (node (node (lf 101715094446217) (lf 3252619) (lf 101715094446217) (lf 101715094446217)) (lf 93696104730989123407855654) (lf 999917878962176198) (lf 1974385)) (node (node (lf 53330676293657) (lf 117661166649416) (lf 53330676293657) (lf 53330676293657)) (lf 139100905906333) (lf 123709890928845) (lf 16443449529))) (node (node (node (lf 40133852209157) (lf 3408153) (lf 40133852209157) (lf 40133852209157)) (lf 101716168335525) (lf 127008023060679) (lf 9003074083391570215076)) (node (node (lf 46730922074117) (lf 3391829) (lf 46730922074117) (lf 46730922074117)) (lf 16040452263) (lf 123709085524113) (lf 68727060930661)) (node (node (lf 102815008792731) (lf 138548666662936) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558569) (lf 123709622509781) (lf 1085498367919390896)) (node (node (lf 7084274890716363292816) (lf 138552827412566) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216705567) (lf 53332690001951) (lf 17114833147))) (node (node (node (lf 900812294652502148) (lf 3375401) (lf 900812294652502148) (lf 900812294652502148)) (lf 32438747504683) (lf 128107132035271) (lf 1044962122311188646)) (node (node (lf 30238650343447) (lf 3440993) (lf 30238650343447) (lf 30238650343447)) (lf 97318524526761) (lf 14430134419) (lf 132507057823917)) (node (node (lf 121506572230805) (lf 1409068) (lf 121506572230805) (lf 121506572230805)) (lf 94905178124558541550665770) (lf 1794139) (lf 811059)) (node (lf 1351717) (lf 140200551866543) (lf 1843297) (lf 1139548160517701820))) (node (node (node (lf 11678236816) (lf 3506487) (lf 11678236816) (lf 11678236816)) (lf 33538393350181) (lf 15705260236) (lf 128108608659625)) (node (node (lf 18143619768341) (lf 3441003) (lf 18143619768341) (lf 18143619768341)) (lf 8855234388183685070992) (lf 8117540287063797563540) (lf 69826438324327)) (node (node (lf 10671579287) (lf 2080894) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 68725718605909) (lf 8389566549)) (node (lf 1026913085091496068) (lf 106115557171377) (lf 1013431976714698912) (lf 8523849793)))) (node (node (node (node (lf 2483200005) (lf 3178765) (lf 2483200005) (lf 2483200005)) (lf 1035923583082487970) (lf 125908377215173) (lf 107598678076773038304280612)) (node (node (lf 10134659219) (lf 3424585) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 62127843418185) (lf 109412288176133265261609002)) (node (node (lf 7969822190145161576596) (lf 3375485) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 93696104730988573316399126) (lf 999917328870719638) (lf 7584210993)) (node (node (lf 106113677910169) (lf 131954818023496) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244535) (lf 123709890863261) (lf 16376332472))) (node (node (node (lf 40134926016521) (lf 3522841) (lf 40134926016521) (lf 40134926016521)) (lf 128104984289447) (lf 1646665) (lf 61029808136231)) (node (node (lf 117108525670547) (lf 3539285) (lf 117108525670547) (lf 117108525670547)) (lf 26941189365801) (lf 1008921229187940496) (lf 68726792429645)) (node (node (lf 981871590655615122) (lf 139648446742556) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719529) (lf 14564384969) (lf 1007733)) (node (node (lf 8265006124671490523280) (lf 139653010145376) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115691405495) (lf 12913288357932669026334) (lf 17114816747))) (node (node (node (lf 95117487743109) (lf 3506473) (lf 95117487743109) (lf 95117487743109)) (lf 58827831894059) (lf 128106595131529) (lf 62129454243941)) (node (node (lf 10256777044239291965458) (lf 3391845) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 132503030849705) (lf 51132995510293) (lf 139104127590605)) (node (node (lf 6936696433977169445004) (lf 138550008840236) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105016045559963) (lf 14967087323) (lf 2007267)) (node (lf 24741763391493) (lf 7084410014100092207262) (lf 6510223393) (lf 8523800639))) (node (node (node (lf 5436088337) (lf 3244349) (lf 5436088337) (lf 5436088337)) (lf 90673421238059478307602444) (lf 6241755205) (lf 15638257865)) (node (node (lf 84628054144109948558278664) (lf 3342703) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3691405331) (lf 9003002018649834291348) (lf 140203907735787)) (node (node (lf 14966579351) (lf 125356540198966) (lf 14966579351) (lf 14966579351)) (lf 68723839311901) (lf 68725987057749) (lf 2007253)) (node (lf 56627600613411) (lf 869299194305118384) (lf 6913040483) (lf 8389533793)))) (node (node (node (node (lf 10000375941) (lf 3244303) (lf 10000375941) (lf 10000375941)) (lf 31338833174565) (lf 954875284611965060) (lf 128108474425541)) (node (node (lf 14161240211) (lf 3162443) (lf 14161240211) (lf 14161240211)) (lf 91277957943850287122169894) (lf 12396716473473078755344) (lf 16846282987)) (node (node (lf 1269787) (lf 3473789) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 48934106603545) (lf 132507192107241)) (node (node (lf 123705863938201) (lf 123159530176596) (lf 123705863938201) (lf 123705863938201)) (lf 35738356211743) (lf 139103053717661) (lf 2056315))) (node (node (node (lf 92919001325701) (lf 3522845) (lf 92919001325701) (lf 92919001325701)) (lf 128104447385737) (lf 57729259986953) (lf 108203214755541699262988326)) (node (node (lf 702645114753925252) (lf 3473751) (lf 702645114753925252) (lf 702645114753925252)) (lf 26941055115281) (lf 5839167571) (lf 132507057873125)) (node (node (lf 15944730714125) (lf 109962437656616) (lf 15944730714125) (lf 15944730714125)) (lf 12416639145) (lf 14564368585) (lf 1007735)) (node (node (lf 87650737709102135901454371) (lf 139653278580836) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691372719) (lf 123710025162911) (lf 16846119099))) (node (node (node (lf 95118293049477) (lf 3391789) (lf 95118293049477) (lf 95118293049477)) (lf 102815948431523) (lf 8560226109437932765320) (lf 62129454243881)) (node (node (lf 118209782161559) (lf 3539301) (lf 118209782161559) (lf 118209782161559)) (lf 132503030833321) (lf 102762974708232082422267924) (lf 9298240007368016167116)) (node (node (lf 1302559) (lf 1638472) (lf 1302559) (lf 1302559)) (lf 9224227824150620029082) (lf 14967070931) (lf 2056403)) (node (lf 95119098552483) (lf 35738356260897) (lf 123710025179297) (lf 140204578824415))) (node (node (node (lf 10805715081) (lf 3408193) (lf 10805715081) (lf 10805715081)) (lf 130303739125925) (lf 14027432133) (lf 132506789388457)) (node (node (lf 84628054252200188107194376) (lf 3457393) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12282388643) (lf 103367511432038939215151126) (lf 140203773485287)) (node (node (lf 35736342749209) (lf 109964048269376) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187741) (lf 68725718556749) (lf 8523800679)) (node (lf 56628540137507) (lf 869298094524989600) (lf 6913024035) (lf 3187075))))) (node (node (node (node (node (lf 1204357) (lf 3293443) (lf 1204357) (lf 1204357)) (lf 100617059377319) (lf 46734143692805) (lf 15504007331)) (node (node (lf 14027202705) (lf 3547567) (lf 14027202705) (lf 14027202705)) (lf 6936768500368374268044) (lf 13758931085) (lf 132506789159081)) (node (node (lf 119307817394327) (lf 3473779) (lf 119307817394327) (lf 119307817394327)) (lf 1499191) (lf 119311441649815) (lf 1144046262788374702)) (node (node (lf 53330676293661) (lf 138551351017536) (lf 53330676293661) (lf 53330676293661)) (lf 106115557073053) (lf 139103053766869) (lf 7986667575))) (node (node (node (lf 7231862348606289805445) (lf 3522835) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 89464347826474012186542088) (lf 179226167279687) (lf 9003074085041039229092)) (node (node (lf 46731190509587) (lf 3178833) (lf 46731190509587) (lf 46731190509587)) (lf 12819226795) (lf 123709085556881) (lf 62129722712109)) (node (node (lf 50031738707987) (lf 3473791) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552431766) (lf 53332287332377) (lf 132507057856689)) (node (node (lf 123705863905425) (lf 125358687682646) (lf 123705863905425) (lf 123705863905425)) (lf 34638576148511) (lf 1826911) (lf 8523833403))) (node (node (node (lf 756688309946753156) (lf 3391779) (lf 756688309946753156) (lf 756688309946753156)) (lf 8560118009301034123400) (lf 99135754527527676485861384) (lf 131407143526567)) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (lf 62126769446953) (lf 14430150867) (lf 139104127639725)) (node (node (lf 85837127663781805736230924) (lf 126455112319016) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12416524441) (lf 15101272217) (lf 1007699)) (node (node (lf 12013854883) (lf 139654083887216) (lf 12013854883) (lf 12013854883)) (lf 105015911309487) (lf 1008928926708973726) (lf 1139548161054703836))) (node (node (node (lf 1302673) (lf 3408183) (lf 1302673) (lf 1302673)) (lf 1053944579064422562) (lf 1794253) (lf 62129453998121)) (node (node (lf 963857191877664914) (lf 3506535) (lf 963857191877664914) (lf 963857191877664914)) (lf 132504104607913) (lf 117112149942421) (lf 62129856929839)) (node (node (lf 10805829783) (lf 1884262) (lf 10805829783) (lf 10805829783)) (lf 35738222026797) (lf 9224371956933029675162) (lf 1126034062429536434)) (node (lf 125905424130181) (lf 106115691421873) (lf 1013431976714764496) (lf 140203706269886)))) (node (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (lf 127005875298467) (lf 11953940561512800755716) (lf 64328745918501)) (node (node (lf 1812111379) (lf 3342663) (lf 1812111379) (lf 1812111379)) (lf 8707709974640019669132) (lf 8707854109071898083468) (lf 7315742763)) (node (node (lf 101715631349897) (lf 3449251) (lf 101715631349897) (lf 101715631349897)) (lf 93696104730989123407855638) (lf 999917878962176150) (lf 7584211053)) (node (node (lf 88521357631641) (lf 123158724870216) (lf 88521357631641) (lf 88521357631641)) (lf 864795044787617948) (lf 139103322218709) (lf 15638143161))) (node (node (node (lf 40134925950981) (lf 3424537) (lf 40134925950981) (lf 40134925950981)) (lf 92919941079177) (lf 14362935495) (lf 9003074085041038983332)) (node (node (lf 46731190509573) (lf 3424597) (lf 46731190509573) (lf 46731190509573)) (lf 16040583343) (lf 132505178546321) (lf 62129722662989)) (node (node (lf 120407194837147) (lf 1277980) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558553) (lf 14564384981) (lf 1085498367650955440)) (node (node (lf 8264866511433774596240) (lf 139652339056726) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216672815) (lf 69825498701855) (lf 16980599019))) (node (node (node (lf 24740957921293) (lf 3408169) (lf 24740957921293) (lf 24740957921293)) (lf 32438613270563) (lf 119310502125705) (lf 1071984270166769830)) (node (node (lf 47830836387863) (lf 3490145) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783085) (lf 981902380739747986) (lf 139104396091597)) (node (node (lf 103914654638229) (lf 102266124582956) (lf 103914654638229) (lf 103914654638229)) (lf 94905178124558541550665754) (lf 6376104027) (lf 679987)) (node (lf 24741763391523) (lf 140200551866527) (lf 53332690051153) (lf 9335178535360133824700))) (node (node (node (lf 1187857) (lf 3522871) (lf 1187857) (lf 1187857)) (lf 59926672416781) (lf 1679437) (lf 16175145191)) (node (node (lf 31337759301653) (lf 3309933) (lf 31337759301653) (lf 31337759301653)) (lf 1466419) (lf 9003002018649834406036) (lf 69826438291503)) (node (node (lf 12819095707) (lf 105565330604086) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 51133398294557) (lf 7852564565)) (node (lf 1026915284114751620) (lf 106115557171361) (lf 1013431976446263456) (lf 8523751521)))) (node (node (node (node (lf 10000343173) (lf 3195149) (lf 10000343173) (lf 10000343173)) (lf 1035927981531660455) (lf 125908377247941) (lf 107598382910851810972958756)) (node (node (lf 14161191059) (lf 3457353) (lf 14161191059) (lf 14161191059)) (lf 7449485359) (lf 62128917192777) (lf 16040960235)) (node (node (lf 7969822186296669536392) (lf 3391869) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015777091751) (lf 1777753) (lf 7584194641)) (node (node (lf 123705863954585) (lf 138551887888456) (lf 123705863954585) (lf 123705863954585)) (lf 35738356244527) (lf 139103322218653) (lf 134155989614776))) (node (node (node (lf 40134926082057) (lf 3244315) (lf 40134926082057) (lf 40134926082057)) (lf 101716705222821) (lf 40136939708425) (lf 108203214782563847118798918)) (node (node (lf 86321931657349) (lf 3359063) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622125) (lf 1080978823225868432) (lf 68726792429613)) (node (node (lf 981886983952621714) (lf 1376296) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288719513) (lf 119311441666201) (lf 958563)) (node (node (lf 1335331) (lf 126459138850916) (lf 1335331) (lf 1335331)) (lf 106115691405487) (lf 123710025195735) (lf 17114816731))) (node (node (node (lf 95118293082253) (lf 3522857) (lf 95118293082253) (lf 95118293082253)) (lf 58827831861283) (lf 128107132035209) (lf 57731273498697)) (node (node (lf 100615582834835) (lf 3424613) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607919) (lf 102762974726248130400632900) (lf 139104127590573)) (node (node (lf 8117414157133615939732) (lf 1490998) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 138001528610971) (lf 14832853203) (lf 2007251)) (node (lf 55528357437477) (lf 9371810785588483047582) (lf 106389051217826615441096736) (lf 8523735103))) (node (node (node (lf 5436219409) (lf 3277119) (lf 5436219409) (lf 5436219409)) (lf 97318390292645) (lf 5167947789) (lf 15638257833)) (node (node (lf 84628054252200188107210772) (lf 3375473) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3959840803) (lf 1761367) (lf 140203907735783)) (node (node (lf 14966841503) (lf 126456051843126) (lf 14966841503) (lf 14966841503)) (lf 68723570745373) (lf 53332555767837) (lf 16980549861)) (node (lf 30239724216359) (lf 869299194305118368) (lf 7181475939) (lf 8389533761)))) (node (node (node (node (lf 13221601413) (lf 3260687) (lf 13221601413) (lf 13221601413)) (lf 22542605918217) (lf 1026932878649892996) (lf 130307497681093)) (node (node (lf 7748434236364146507923) (lf 3195211) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702695) (lf 123709085556937) (lf 16040943787)) (node (node (lf 32437673631771) (lf 3539325) (lf 32437673631771) (lf 32437673631771)) (lf 7010591510958326464662) (lf 53332287348809) (lf 132507192107217)) (node (node (lf 106113677893777) (lf 131955623329876) (lf 106113677893777) (lf 106113677893777)) (lf 69823350956087) (lf 139103053652125) (lf 8523849851))) (node (node (node (lf 92919001391241) (lf 3440927) (lf 92919001391241) (lf 92919001391241)) (lf 6789194545579406164104) (lf 99135754527527676485877828) (lf 108203214782563847118569510)) (node (node (lf 954848893111279762) (lf 3490135) (lf 954848893111279762) (lf 954848893111279762)) (lf 62125695672361) (lf 6107603027) (lf 139104396091627)) (node (node (lf 51129237069845) (lf 116559507521576) (lf 51129237069845) (lf 51129237069845)) (lf 12416639129) (lf 119311307448473) (lf 974947)) (node (node (lf 11208532131) (lf 131956831289446) (lf 11208532131) (lf 11208532131)) (lf 106115691372703) (lf 140202833862815) (lf 2072701))) (node (node (node (lf 112711552966797) (lf 3522861) (lf 112711552966797) (lf 112711552966797)) (lf 129204227498147) (lf 8560262138234951729288) (lf 57731273269289)) (node (node (lf 100615985488019) (lf 3359079) (lf 100615985488019) (lf 100615985488019)) (lf 106114751766673) (lf 102762974726246480931749908) (lf 8855504637150434525356)) (node (node (lf 6375612447) (lf 1736788) (lf 6375612447) (lf 6375612447)) (lf 9224227824150619963546) (lf 16846151899) (lf 2056371)) (node (lf 125905424130211) (lf 4362592289) (lf 123710025113761) (lf 140203773386943))) (node (node (node (lf 11879456905) (lf 3440961) (lf 11879456905) (lf 11879456905)) (lf 103915728511141) (lf 14832771277) (lf 15638241481)) (node (node (lf 101715094462613) (lf 3482023) (lf 101715094462613) (lf 101715094462613)) (lf 12282388627) (lf 103367511405016791359471638) (lf 140203773485231)) (node (node (lf 53328528793625) (lf 117660629778496) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472891) (lf 68725718556701) (lf 8523800663)) (node (lf 56628540203047) (lf 1613893) (lf 15504023779) (lf 3195139))))) (node (node (node (node (node (lf 1335429) (lf 3326211) (lf 1335429) (lf 1335429)) (lf 127005338443943) (lf 55530236715013) (lf 15772442787)) (node (node (lf 7674638256168252833928) (lf 3227973) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488486564) (lf 15906611405) (lf 15638012073)) (node (node (lf 119307280507017) (lf 3506547) (lf 119307280507017) (lf 119307280507017)) (lf 31339772698647) (lf 122609976631495) (lf 1144046262788341934)) (node (node (lf 35736342700049) (lf 139650862661696) (lf 35736342700049) (lf 35736342700049)) (lf 139101174472877) (lf 121510733455517) (lf 16443580633))) (node (node (node (lf 1122313) (lf 3277079) (lf 1122313) (lf 1122313)) (lf 89464347826477860678582280) (lf 179227241021511) (lf 8707908163813707907236)) (node (node (lf 15944596496389) (lf 3211601) (lf 15944596496389) (lf 15944596496389)) (lf 16040452267) (lf 132505178579089) (lf 68726792478821)) (node (node (lf 10404368998033204142098) (lf 3506559) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855784546461073558) (lf 48933972287513) (lf 1085498367919587536)) (node (node (lf 123708011454617) (lf 126458199326806) (lf 123708011454617) (lf 123708011454617)) (lf 69823216705591) (lf 53332690034775) (lf 8255266875))) (node (node (node (lf 900803498022609028) (lf 3522851) (lf 900803498022609028) (lf 900803498022609028)) (lf 8560118009301034107016) (lf 119310502125765) (lf 1071984270166999238)) (node (node (lf 30238247673875) (lf 3342687) (lf 30238247673875) (lf 30238247673875)) (lf 62125695639569) (lf 14698586323) (lf 139104396091621)) (node (node (lf 88521223397525) (lf 131952670539816) (lf 88521223397525) (lf 88521223397525)) (lf 864792845495894168) (lf 14564270233) (lf 1007667)) (node (node (lf 15235080355) (lf 139654889193596) (lf 15235080355) (lf 15235080355)) (lf 105015911309471) (lf 1144037465621479582) (lf 1139548161054703804))) (node (node (node (lf 1433745) (lf 3424567) (lf 1433745) (lf 1433745)) (lf 1417261) (lf 1925325) (lf 132506789404901)) (node (node (lf 963870386419851410) (lf 3539303) (lf 963870386419851410) (lf 963870386419851410)) (lf 132503030800529) (lf 121510599237829) (lf 69826572574823)) (node (node (lf 12819112095) (lf 1966192) (lf 12819112095) (lf 12819112095)) (lf 35738222026781) (lf 1810525) (lf 2007157)) (node (lf 125905692565637) (lf 106115691389105) (lf 8302034753247350751392) (lf 8523849841)))) (node (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (lf 127005875364007) (lf 117111747322053) (lf 59930162274341)) (node (node (lf 3422724115) (lf 3375433) (lf 3422724115) (lf 3422724115)) (lf 8707709976289488437388) (lf 1712209) (lf 7449960491)) (node (node (lf 6789122479188201341064) (lf 3187075) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93696104703966975552176150) (lf 972895731106496662) (lf 62129856946257)) (node (node (lf 106113677910173) (lf 125357748158536) (lf 106113677910173) (lf 106113677910173)) (lf 1135011022429847708) (lf 123709890928797) (lf 16376463576))) (node (node (node (lf 22541666230281) (lf 3473689) (lf 22541666230281) (lf 22541666230281)) (lf 128104447402149) (lf 15436677319) (lf 1892455)) (node (node (lf 86321931657363) (lf 3473749) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715651750) (lf 132506252353681) (lf 62129722662957)) (node (node (lf 102814874558611) (lf 116558702215196) (lf 102814874558611) (lf 102814874558611)) (lf 31339772715033) (lf 123709622509769) (lf 1085497268139327664)) (node (node (lf 8265006124671624773784) (lf 131956428636256) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 69823216672799) (lf 69825364451415) (lf 16980599003))) (node (node (node (lf 9887797112474236461060) (lf 3424553) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 58827831877675) (lf 128106595147913) (lf 1071983720075411622)) (node (node (lf 47832447000599) (lf 3514795) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849709) (lf 1744981) (lf 139104396091565)) (node (node (lf 121506572181645) (lf 125355869110316) (lf 121506572181645) (lf 121506572181645)) (lf 105016045559987) (lf 6376087579) (lf 111830139851395718072385586)) (node (lf 55528088969251) (lf 140200551833775) (lf 6510338141) (lf 1139544861982818492))) (node (node (node (lf 3288473613) (lf 3359035) (lf 3288473613) (lf 3288473613)) (lf 90673421238059478307651620) (lf 5436448837) (lf 132506789404873)) (node (node (lf 31337759301641) (lf 3285391) (lf 31337759301641) (lf 31337759301641)) (lf 3959873587) (lf 9002984002601856041108) (lf 13503584177088541573166)) (node (node (lf 14966579355) (lf 109963377180726) (lf 14966579355) (lf 14966579355)) (lf 35738221912093) (lf 68725718605853) (lf 2072821)) (node (lf 1368103) (lf 106115288670369) (lf 1013430876934635680) (lf 8523751489)))) (node (node (node (node (lf 11074084997) (lf 3162383) (lf 11074084997) (lf 11074084997)) (lf 1035927981531652258) (lf 125907840311429) (lf 107598678058756990325784612)) (node (node (lf 10403111059) (lf 3490121) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 53331750363153) (lf 15906726059)) (node (node (lf 7969822190145161576584) (lf 3416479) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091735) (lf 53332287348821) (lf 7583965233)) (node (node (lf 123708011454623) (lf 139651399532616) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956091) (lf 139103053717709) (lf 15571026104))) (node (node (node (lf 84122371432581) (lf 3277083) (lf 84122371432581) (lf 84122371432581)) (lf 128104984289445) (lf 44535120453641) (lf 108203214782563847118798886)) (node (node (lf 117108525703317) (lf 3408215) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622121) (lf 1080987069898653840) (lf 59930162339885)) (node (node (lf 1286173) (lf 100066832859176) (lf 1286173) (lf 1286173)) (lf 12953526455) (lf 14564384921) (lf 958547)) (node (node (lf 2885984291) (lf 131956697071716) (lf 2885984291) (lf 2885984291)) (lf 106115691405471) (lf 140202833862875) (lf 17114816699))) (node (node (node (lf 112710479126669) (lf 3309867) (lf 112710479126669) (lf 112710479126669)) (lf 10994736874783114616866) (lf 8560262142083443769540) (lf 57731273498665)) (node (node (lf 118207768879251) (lf 3457381) (lf 118207768879251) (lf 118207768879251)) (lf 106114751766697) (lf 102762089264516544363790356) (lf 130307497500845)) (node (node (lf 8117414157133615939724) (lf 1523770) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 7010609527555859234970) (lf 16846135515) (lf 2007219)) (node (lf 55528088969221) (lf 9371806279240076607646) (lf 123710025212121) (lf 69826438225983))) (node (node (node (lf 10805715085) (lf 3350935) (lf 10805715085) (lf 10805715085)) (lf 130304007577771) (lf 7315628109) (lf 16175145189)) (node (node (lf 84628054252196339615170568) (lf 3408241) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3959840787) (lf 103367511432038939215151174) (lf 132507192058031)) (node (node (lf 1318945) (lf 131953610063926) (lf 1318945) (lf 1318945)) (lf 11658630518499585654812) (lf 53332555702301) (lf 16980549845)) (node (lf 56628003282983) (lf 869299194305052832) (lf 6778806307) (lf 8389402689)))) (node (node (node (node (lf 11074183301) (lf 3293455) (lf 11074183301) (lf 11074183301)) (lf 31338833158153) (lf 1026937276964839556) (lf 130307766132933)) (node (node (lf 1220629) (lf 3244363) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 132505178579145) (lf 9224444023324234498218)) (node (node (lf 32437539397651) (lf 3359103) (lf 32437539397651) (lf 32437539397651)) (lf 855785096552530086) (lf 53332287348761) (lf 132507192074449)) (node (node (lf 123705863938193) (lf 138552693194836) (lf 123705863938193) (lf 123705863938193)) (lf 69823350956079) (lf 9298167940976811344076) (lf 8389615723))) (node (node (node (lf 110511187435657) (lf 3490079) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123428) (lf 99135164195684672269221896) (lf 128108608643271)) (node (node (lf 954846693886673028) (lf 3539287) (lf 954846693886673028) (lf 954846693886673028)) (lf 35737416605713) (lf 5704933395) (lf 132507057873069)) (node (node (lf 18143888187405) (lf 117659019165736) (lf 18143888187405) (lf 18143888187405)) (lf 106115288604825) (lf 14564368537) (lf 974931)) (node (node (lf 12013838499) (lf 138553901154406) (lf 12013838499) (lf 12013838499)) (lf 140200686117047) (lf 140202699612375) (lf 8389615709))) (node (node (node (lf 918820095555379332) (lf 3522863) (lf 918820095555379332) (lf 918820095555379332)) (lf 129205167038635) (lf 8560262142083443769480) (lf 62129454227529)) (node (node (lf 118209782145171) (lf 3408231) (lf 118209782145171) (lf 118209782145171)) (lf 132504104607917) (lf 102762974726248130400518164) (lf 9298226494919463764140)) (node (node (lf 4228112411) (lf 1753174) (lf 4228112411) (lf 4228112411)) (lf 9224218816401005428890) (lf 14967070875) (lf 1859795)) (node (lf 125905692565667) (lf 4362477601) (lf 123709890961617) (lf 140204511707358))) (node (node (node (lf 14026940553) (lf 3473729) (lf 14026940553) (lf 14026940553)) (lf 130304007577765) (lf 15906513101) (lf 15638241449)) (node (node (lf 119307280507029) (lf 3539313) (lf 119307280507029) (lf 119307280507029)) (lf 12550824099) (lf 103367511432038939215052822) (lf 140203773452463)) (node (node (lf 18143888220177) (lf 123158187999296) (lf 18143888220177) (lf 18143888220177)) (lf 103916399599773) (lf 123709890978005) (lf 8523800631)) (node (lf 96218610196643) (lf 46734412161093) (lf 15772459235) (lf 3227907))))) (node (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 55531042086981) (lf 1053968771944571042)) (node (node (lf 1204243) (lf 3211591) (lf 1204243) (lf 1204243)) (lf 8707655931444491223180) (lf 14832738445) (lf 8855486620552901755048)) (node (node (lf 88520954912905) (lf 3539315) (lf 88520954912905) (lf 88520954912905)) (lf 93694038668630720082395158) (lf 122609976631447) (lf 1144045712696983726)) (node (node (lf 53328528744465) (lf 116561655005256) (lf 53328528744465) (lf 53328528744465)) (lf 139101174472861) (lf 139103053766813) (lf 16443580601))) (node (node (node (lf 22541666164741) (lf 3375385) (lf 22541666164741) (lf 22541666164741)) (lf 89464347826477860678565896) (lf 179227241136199) (lf 9003056068993060733092)) (node (node (lf 46731190542357) (lf 3375445) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 132506252353737) (lf 59930565189677)) (node (node (lf 10404369013426366930962) (lf 1245208) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1515577) (lf 53332287234073) (lf 1085498367919587504)) (node (node (lf 123708011454609) (lf 131955757547606) (lf 123708011454609) (lf 123708011454609)) (lf 69823216705583) (lf 69825498701911) (lf 8255135803))) (node (node (node (lf 900812294115631236) (lf 3309861) (lf 900812294115631236) (lf 900812294115631236)) (lf 1400875) (lf 119311039013063) (lf 1071984270166999206)) (node (node (lf 47830433718291) (lf 3375457) (lf 47830433718291) (lf 47830433718291)) (lf 91882494582086001678942224) (lf 14698602707) (lf 132507057823949)) (node (node (lf 121506840682651) (lf 138549740404776) (lf 121506840682651) (lf 121506840682651)) (lf 1531963) (lf 8265118743802991411352) (lf 811091)) (node (lf 8338730055520019054755) (lf 140200551866551) (lf 1144036915530088606) (lf 1139548161054572732))) (node (node (node (lf 1433759) (lf 3473719) (lf 1433759) (lf 1433759)) (lf 26941055131685) (lf 1925339) (lf 15638257893)) (node (node (lf 1253401) (lf 3391851) (lf 1253401) (lf 1253401)) (lf 132504104607889) (lf 9003002018649834406084) (lf 62129856897071)) (node (node (lf 14966595743) (lf 2064508) (lf 14966595743) (lf 14966595743)) (lf 68723839311931) (lf 53332555817045) (lf 8389566565)) (node (lf 774711505958748292) (lf 106115691389089) (lf 1013431976714764448) (lf 8523849825)))) (node (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (lf 819750800968704162) (lf 125907840344261) (lf 107598678076773038304280644)) (node (node (lf 82814444134824463330082835) (lf 3408201) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1433647) (lf 53331750395977) (lf 7181459499)) (node (node (lf 7969714099905612644488) (lf 3219847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93696104730989123407757334) (lf 999917878962077846) (lf 7584211025)) (node (node (lf 123705863954589) (lf 126457259802696) (lf 123705863954589) (lf 123705863954589)) (lf 1564735) (lf 139103322218701) (lf 16376463544))) (node (node (node (lf 40133852274697) (lf 3490073) (lf 40133852274697) (lf 40133852274697)) (lf 101716705222823) (lf 15436792007) (lf 65428391780423)) (node (node (lf 117108257235091) (lf 3490133) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 1080987069898653896) (lf 68727060930605)) (node (node (lf 120409073885339) (lf 117658213859356) (lf 120409073885339) (lf 120409073885339)) (lf 35737953443865) (lf 15101272279) (lf 974965)) (node (node (lf 8265006124671624741008) (lf 138553498501216) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 96114251522628260181950494) (lf 69825364418591) (lf 16980598971))) (node (node (node (lf 9887797121270329483268) (lf 3457321) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 32438747488291) (lf 128107132035269) (lf 1908841)) (node (node (lf 47832446984211) (lf 3375461) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783081) (lf 46734814781461) (lf 132507057627309)) (node (node (lf 121508719730837) (lf 131952938975276) (lf 121508719730837) (lf 121508719730837)) (lf 105016045559979) (lf 104576584825608357357961242) (lf 2056437)) (node (lf 55528357404707) (lf 140200551833759) (lf 6510338129) (lf 2089087))) (node (node (node (lf 3288604689) (lf 3391803) (lf 3288604689) (lf 3288604689)) (lf 90673421238057828838834188) (lf 7315529805) (lf 132506789404841)) (node (node (lf 31337759285257) (lf 3309935) (lf 31337759285257) (lf 31337759285257)) (lf 3691405347) (lf 9003002017000365523092) (lf 132507192090855)) (node (node (lf 12819095703) (lf 117659958689846) (lf 12819095703) (lf 12819095703)) (lf 68723839311917) (lf 53332555767885) (lf 2007269)) (node (lf 30239321546787) (lf 7121298999747529801888) (lf 1859683) (lf 8523620417)))) (node (node (node (node (lf 13221568645) (lf 3211535) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 1026937276964864197) (lf 107598678076773038304034852)) (node (node (lf 12013723795) (lf 3539273) (lf 12013723795) (lf 12013723795)) (lf 7449468967) (lf 62127843385361) (lf 16040943843)) (node (node (lf 7969822190145161560200) (lf 3441021) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015642841255) (lf 48934106603593) (lf 111225344864161882050265136)) (node (node (lf 88521223381137) (lf 117661971955796) (lf 88521223381137) (lf 88521223381137)) (lf 35738356211759) (lf 121510330736797) (lf 134155989614776))) (node (node (node (lf 92918464454789) (lf 3391773) (lf 92918464454789) (lf 92918464454789)) (lf 101716168319113) (lf 48933166964745) (lf 108202919607636519910162470)) (node (node (lf 117108257235077) (lf 3424599) (lf 117108257235077) (lf 117108257235077)) (lf 35737416605737) (lf 1728595) (lf 110016824881924623630434348)) (node (node (lf 18143888236565) (lf 105564391079976) (lf 18143888236565) (lf 18143888236565)) (lf 101717107875993) (lf 15101272277) (lf 958515)) (node (node (lf 6644129827) (lf 138553766936676) (lf 6644129827) (lf 6644129827)) (lf 140200686117051) (lf 140202833862871) (lf 16846250171))) (node (node (node (lf 112711552868493) (lf 3375405) (lf 112711552868493) (lf 112711552868493)) (lf 102816082665643) (lf 7969930299079227113608) (lf 62129454243913)) (node (node (lf 100615985504407) (lf 3506533) (lf 100615985504407) (lf 100615985504407)) (lf 97318390276241) (lf 102762974726248130400632852) (lf 139104127393965)) (node (node (lf 8117414157133615890572) (lf 1572928) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9224227824150620029098) (lf 14832853147) (lf 2056419)) (node (lf 10773096719422698307588) (lf 1581121) (lf 123710025212113) (lf 115457101795695841518534718))) (node (node (node (lf 14026940557) (lf 3375425) (lf 14026940557) (lf 14026940557)) (lf 103915460059301) (lf 7315496973) (lf 132506789388489)) (node (node (lf 84628054252200188107210760) (lf 3441009) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12550856883) (lf 103366625961301253300994070) (lf 140203907735727)) (node (node (lf 18144022470681) (lf 138550948364346) (lf 18144022470681) (lf 18144022470681)) (lf 106115557187757) (lf 68725987057693) (lf 16443547861)) (node (lf 56628540153895) (lf 869299194036617376) (lf 7181492323) (lf 7584096321)))) (node (node (node (node (lf 13221666949) (lf 3326223) (lf 13221666949) (lf 13221666949)) (lf 89464347826477860678582308) (lf 1630279) (lf 130307766132901)) (node (node (lf 15944596496403) (lf 3293515) (lf 15944596496403) (lf 15944596496403)) (lf 16040468655) (lf 114912724066449) (lf 1941613)) (node (node (lf 50031738724379) (lf 3383707) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552530070) (lf 48934106505241) (lf 132507192074417)) (node (node (lf 123708011454621) (lf 139652204838996) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956063) (lf 8265136760400524181660) (lf 8389615707))) (node (node (node (lf 110512261177481) (lf 3522847) (lf 110512261177481) (lf 110512261177481)) (lf 8560081976655523119240) (lf 99135754527523827993837576) (lf 131407277777095)) (node (node (lf 954848892909928580) (lf 3359067) (lf 954848892909928580) (lf 954848892909928580)) (lf 62126769446957) (lf 6107619411) (lf 139104127639781)) (node (node (lf 33537319477269) (lf 123156577386536) (lf 33537319477269) (lf 33537319477269)) (lf 12953526441) (lf 15101272265) (lf 974899)) (node (node (lf 15235063971) (lf 139653412798566) (lf 15235063971) (lf 15235063971)) (lf 140200686117039) (lf 140202699612319) (lf 114852565098911132447113276))) (node (node (node (lf 918828892453707908) (lf 3178801) (lf 918828892453707908) (lf 918828892453707908)) (lf 837765199746654370) (lf 8560262142083443753096) (lf 62129454227497)) (node (node (lf 118209782210711) (lf 3424615) (lf 118209782210711) (lf 118209782210711)) (lf 132503030833297) (lf 121510599237843) (lf 1957999)) (node (node (lf 6375596059) (lf 1835104) (lf 6375596059) (lf 6375596059)) (lf 9224227823600260169882) (lf 14698569883) (lf 1859763)) (node (lf 95119098552453) (lf 96716463925156082222497824) (lf 123709890961569) (lf 140204511707326))) (node (node (node (lf 11879587985) (lf 3506497) (lf 11879587985) (lf 11879587985)) (lf 130304812884133) (lf 14832738501) (lf 16175145161)) (node (node (lf 88520954929289) (lf 3359091) (lf 88520954929289) (lf 88520954929289)) (lf 12550824083) (lf 122610110881991) (lf 1144046262788374758)) (node (node (lf 35736342732825) (lf 126456722931776) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021037) (lf 139103322218715) (lf 7986798679)) (node (lf 100616656707747) (lf 55530505183301) (lf 15369789603) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p1570484 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x78c3114b5d83b209641414b5b84b2071a5acc751040a1bd43234ab18ea22ac25abc4bf0b4a13d25aac053032e055a442c90911092d4e06184fa96a31bcc3224b4f8c061d8a5a6c65708422d2e21d84f5116622325a4c6cb0f8529561988a54968f01e4009810700852d16591886101ed2d0e297850a968327e44244b3f8d021e52450c8a108c12bae3b78aea967b17c432a8ad1160e184259dc33f0f2d293e24a844089e30c8418f82a7149d13a6274875309e12ce625c85170802136452b860e966f1514342804108b52cd62fb85f913b92cce3b4857109ad27de195839105da0f7c4fb8b22966319fc597c53f0f292cb63a184d69657032406289ee915322a421f8915111d2ca60f68320960b10045824aa58ed21efc55284d6964f14bc3c84b258e9e27ca591c0cd0f060c2a590c67d0c4d2c7e210863892330b6c165806890bf217c03048d58c661b7c394483192322352415c90b1055203e4078830902f205c0304a018682280258ec34314012c6e1fd843e96331d643a785ed08f2139a58bc16d02652c56338878c909f016c145480b9016213a589c20706392c463a7878e909b242c4264b0f8cca188a573c0a715cd2c36176839103ee2b5451d822493e327c4426489d913a1182585c2c3065e00cc11380f91613213c47d882c9427284c4544b0791a2212a582c5f10c1d2c0e3d48968960303642864aff8a8a1e4a57ec4010cba185a57dc523031203ca57cc57315e12bde2f886ad0c212bd630a874709b12bc62908af095e710045224af188021352577c0d9063d2bb629a879095cf06045734aeb8cf61e32574c52515cf00cc07c4ae58676150c3c84ae3870a1f22381c2a90e0503fe07f823a95c307fc18e4adf80b60a3256ec1f307420c22417c8cd105d278e3b987570bfa278c3e14adb93e220aa56cc6630926110256bc0d906412b563c081f706112b4e03282db07aa0fda504c38307e20fe41e08a0895a319540fb821e959f07dc32d8222959b06c43e2847f15112b2e3b786750f1d2b0e2c18ac29167247c4594ac985ee0ec41ac487383420b8419e83f6875f01841d7881b11da21ca563c67d03c60902562c16700fe01a2560c75915812b0e26284ee9583139c3d587ad157f104c2344abd8de21aec3924abb8dde18043224ab98b66131c2844ab781ae01a2168c2d100d12ad635c8ab38bfa1882558c2070c912abe3ab87de94c71ea45314aad85ce0b4c0344899895601a23fcc7f911321182543c6930e060aac152835683631f243e386bb0d962a1a0d6c1ad00c606c2555c4b909f12aa63d18348954f0aa414f8242954b245c455c90b11551f363be83a506151f263e4874f0f992a8e54f8069154304a41e28358953f095c54f489b9136118254fc3c306ad202640488a909b12a761e483cb00d12a6e2db87e0953310a44b14a9784b20d721dac3b3076929ce0b28a72952b0b240344a9387021f1a548c3c7063d2a3e1a1868514f12a3629d80b5021d2a2e33f878c95131eac543c7ad08d12a163ba8599070e1f1a2a0c4a70a8217b2541c3f315030efc1e08068946b090c0dd824491b728d446d4a7f87620c7a53ec20300d129ee3b6878c94f315143ca4a7785fe0bf40044a7592b61dac4b04a73854601a2538c6d30c4520de48a883694df1b143114a6d8d3e15943e14a6b85b21b3439641a98bc617b40b381a894d30f3c18f4a67890211fc3e14a658f521f0a531c6f30fbd29863b7879294bf1ed41af4a5d93f618e248cc8fb123107f60ec82c903fa08fa52dc1ff05f20c8252cc3bd0fbd0ed61da80688f2f1db43cb4a5791aa23ec4564a558406294e1dc8322863707fc17c831a94a30a74527c16500d120e64078838949b0b3c03448d1922a2342525c3b70fc1292636687c4948f117422d84790839291625c84d8948715ec3df4859922a2162520c67b0f2528fe253845c91a7242c4694a3d8cce1e3251dc9f5109128e60b68130946f14ac3c84a35923e23ca430c861123e209a519c06108c2205c487889a946305c43f04a2f863a0c840b780e2945b19d43c64a2b8b321f1a514c7a90f89289e2c584ea944b199c3c748cb919a232a511c53d0f252886261850c91bf242c46f486b901e21aa48ec91f1239287e46d8634943b05a404a80e0943717ec3234921924221964858864916f248448588b694331ccc3978a1783ee18d250ac4c30a11284e48a8828942307241224a05877a281247fc8ff0e99283e3c086350e920c32506c0530519207e445880780c2201c40f4a0b80a601a2504c19b00d1281e0ca81a700d1281619e83c105c601a401d89d8915f14d44c4480d901a22ba489c9151225280e19d8a018a7a1dc43c849ff895a17a24fec7810be2074c0fb86110c6a27ee46789f9923e236a4fbc87713eb247c43049f38d021e3a4f8c90b10f527be00080610ff6243c40b47ff80021ff63ff87fc93db23ec46a49eb87be2206407888093d3160c2ca846893cf0ef41e3838a93cb245445449e38afe27862c7846893bf018c03283d093bb000423087fd121222724edc58b0f85168623385a093b3090c12281bb0429275e25682e50e55217e40a890d10bd27563d889d38f6611a24e8c19d031e01a24e7c383033e0fd24e6c7db0e51272e3378207048513763c180cd0a3a13ea26ac4d50e6a13724e4c1fb0dce18d24e3c32b124d) (q (ReplayFast.packedGroup 6 0x28426c4c538ee61b143e14c51894217a2627c02d02fa03e2626c6d108d1253e4b286c512c1220e3668882929b253c362894c9897168c4af89530b6e312643a895c988f1b5c3618468988b0e3c3ef482198862cac40b85ab02f62082621c3ad0756205a620c1cd0c2130fe016818501f11b8e3fd87ff102e1b8c44e4c3d8bf218e2441c6d3136915ae441854f89ae11c426c454b8976047c2b5854f099f12ec2a584d685e70bcc0e685f5099e23fa61dc4d908121fea61cc92310ba18ca617c385185d30de29f8aea986b12ec2b384d68cef103c33b4c33880e28ca3fcc5a309f10136138826d009a09343fc881098630cd4617c3f907e60eec48c4c2d8a060c82615c1ed01860c92614c3350f1d309e2928bfe981f303c2864c2592ba308e297895e983b029c2b98c1d15cd308621f8615183f23444474c1d905227945784c1b8da21afc2344c1983a6184260bc6930e01305604880e2982712e42918afb09f230464598826981f037c2e28508981b148c053857309ad302e2fd86670c451c0e32287030c9122de45b84f498130a7c3804c07891a17a2602c78103ee1954601c5f10c7130062988aea97ff19842008af497fb19c43234bfb805a061c07c4bf98066198c1134bf7804e088a025c2b9009609c25ddc52f17752f8e5f1894e97eb12f426b4bf390a6225a5f8c38517b52fbe3568afc97db14c43c64beb8eae1f725f4c40308852f9e1618964976b131c23448558cc22ed212ac00110aa09525f2c66b0f1d2f8e365846897c32c1c1134bdf93ea2b525eecad51476087a5edc7c70f921eac3d68bd98dae11a25ebc3450f212f56019852715b12f3e0f98bce97a72c8c43a838f0b461f8254ac3a115292f460c489f6979f07bc5954bcd8eda259a5e5c0f510c21f325e4c40309a92f1e434889f09f5072e0f781cb0445207e40f842695ef074c3b58af6978b199c2fd86270c46120420c4bc38eda2ee6335878c971b074c1134aa38efa0c2254ac2ed03e6092418487390691297e37c864481cb05a404a80e4940b0df40298282923f1d3c3ac84ea922b12b4396490f86fa2832486c6f90c021a72485c2d71529242617b81d903fe0c8418e80d7078601a401d82d7047518ae12c862b08d1241e2548084920b1ee42b149038eee24062fe876291f70bdc1e38a5e89df23e45d38289090613ba47cc485090213ba1e2c129078a0d52476c2f7078e23a63da835691cf00dc04242cb86ee0b2c16d88e1876a01a40948354919b0bf41ae48c38e9e1d64276405d8036017245fc2890d7a11a245dc3bf1409226e1be8aa290eb1e0c5dc480590ea2012230c8c308c1018646180608003230c000480191da2002444c9091111220e487889a8ff7243c3fd4813921e204a40ac90d10290a6644182988373220c0dc416191060582047c883011d214e441885290b7220c42d48919216224241fc915107d20f648a883c90472454411486f922a21ba40ec8cd1039227e46688ba912b233444a489391f623e242ec8fb11c1211647d88928a9f247c2a7483b923e20ea40cc91f10311d36481874c908724143a64841920e1d3241fc9010e991a464748690907b239c348454f917e153a230c89f08c10a6642e8298837321140dc483b908206e2411c8430371058641f8160904320ec0b0481d907a0582047c823011d2066410808e80c320740304815902a0182401c81900c100064018000900320040004805900a00025c5cb8d17152df619b8b7c969b1dfc5a64b0b8cc62c2a569c06315a52bd63b58af495470bdc5514b8f85b62e3a573c52115cd2ce63b58b38961b0ca458649fd8caa27f25dcc5191771133e39a84ce95fb1dac57e4b198b122c624e4c78113912e3616e8b8c953f0bdc54f47cd85da1f325acc66f16b12c9619f8b2495871dd45614a3d8ede28f251bc771146d28963b78a2496c30a945b04bc18dca2efe2f88634977b0ef41fb4bbb8b6e179a5dcc4b9019a13e240dc81b00c11fee3fd8000976f00dc11d4bb5880210fa5d9c1f704452ec6084808490db247c4364a5180fe29425d7c9170f7d23fe48f88fe859b0b7c16680688ffb09641ab462b8f6e0d5a12dc25b038d121e09280010ffa20ca02fc03b0c56045c243801900bd2eb606f831e97571d6c3f04ba9863a080c50345558aaa15443f04ba7890a121c1444ba58d321f84101875b06392e8e06c850e973f0bdc1be8b9e97430bdc5cfc7b704ba0d5a5cec47b090a1ca25cdc6c90c492e563db86930fbd2e2e1bc8b9517152e662d785ad14652e5e26784d2972b1ed41db837905a62ab4094835506b20bf45b087de97271bcc39343d580ca018c1ea4b918df21f7a557c1f70dca18ea40dc8ed10350d6e3798aaf16a10d561ad875b06a92e3e03181a715a60ddc1fc4b8d86ee2e2e1db83f4971319b4379872a943f247c50f4b878de21af43944b85950201a416583f49707030c18644cf8e8e133c30a4b818972135a5bfc6df0e552df618f831d01ae29f25bdc72b0e5a12145bcc69308d12dde00e80be96eb154c2a8850896e711fc23d845496e30eec1dc806896df0b8452646998fc61f843ad8699063a081c3804b6d879a0f3c0344b6b81b20452315c03b0109168623285a08c4b18ac3a8862496d30b840344b67897213ea5b2c2050dfa191a33bc6770c412d8e2fd8b5096c31a6c1304b5f8ee6) (ReplayFast.packedGroup 6 0xc326d1c3bd07e1368626c8c678e8e183a2f9c5f318cd367e19e82e1059e2dc40348d9d81ae0c8a6cdc7a91b12298c55683bf1131366637e83bf0fbd276e19b80d702290a4e3ba89da85230a4c14886349b2f1b341c54d958cca364e2fd8d918ee618826c7c59b0d961f2a0c6c19b0319363637786010c8d06360c6806899a31dcc66848999712362444c4cdd8aa2155466e87dc96c719945b14d8b8b6e1f726c4c6f30fba05cc3ef4d8798d613d2095c12b0ac5361656a81f70e9218d26c1c91313ca134c3a187be9b031dc4261852b09d529fe2978a7f0f1a35fe33986850859336e3b88cda9afb05d41fb4ac585c20b3c171833f15020fcc56287e10fc61d3c3d88cf50e0135ee00a80449af3067c1fc4d5d885a35726bbc42109f935d61df8a069ae707cc0f789ee9ae314dc3c64d6f843603d26b6c17101c135ae3c080cd0a3e10846b584fb0e961d1c1868cb90c7135ae3c088bd117221ac42e830d0e9218e26b4c66b1ac1359e2db85090a1e1d6426480e102de1f8239ec32d0e79359665688169ac714fc253845508ba005c021807900f632142f5855116f53586379835b16a2192c30182a7041d357e3a584fa9abb130c2958771198e288468a817109d6356e2a885c49ab31a940e689dc9aaf1e04066842116cd35561128a3b061d354e07a8d51814202a43fd4d4f8d7a1b3c2344d4d995a0c3268ccd1916a1352e4598b6694471dc45114c1f8c1e307c21d4d49839208f2530c67d14c1351e46e8d4593ca134a6a1c66714c135062d485a5146534fe42e88ac993f168c64f4d3d867227ca69dc7710a722a2a69cc3bd155a1c7c52c87e31a6f1d6c0b88a689a6b1d6c3d887b3063e0c742e180e30fc6001c32082110d021c025d5c16302ce2eaa68bc19b031a2dc468b4d338ede0ce4698c67d0f1d34be19c8673156233d2696c6df0fad34ae3f08d298a020c7a693c6851a4b14e43c94d2380260074120469585061a541314d218ce6192a63dcc7b0885347e29886850f25347632b842108812f063288bc099af19fc66b4bab97560c7a68dcccf09f934663a8878c9a2f24641f84d158a1a14240b8809101c1344e23f841c9a2310bc298842c9a1f17ec3b684650d7e34366058cf799ee1882594c2eb1651342e25c84f49a1310ec31989f91119341e06181149a0b130c2734d0389ea34063a3863299ff160c2754cfd8106091267dc6750c4211e414fc72d0e4a0a7c3834cf98cfe2fb239ec74b0e7a2f3a67bc021083131d632985f118e933d6339878e99e7168c3ee4bdb8a722c5257dca1315f5252e5ed894a91b7236c3194cdd877e1c0263ac8b511722344422885d0c2a10fc10d86388183161c2cd8cdc817702ec00180c0949b0cfc6788c7516e2063452683f099e3066c17083f899df1eb460d4ced8972135c27a8ceb93ca22d2674c58708d1339e35d846899cb295c2694ce38bc6059c2e34ce182fe135c66fca1301e527863e487ad0f56278266ec7ab08d1336e29b879099b327d44fc8ca4982313e460880f299af14fc3c64cd58f521d8a669c18101e532ae2108caa99a31b143e28acd0eae1882667c89f11c52c2643d83de844f089c58480f697f30cbc1618bf8993f327c3ee49f193e20892666c5fb0c91332e5818c5294df19e4537435f86be0d5c1bc813086cf0d9c4aa4cc993ea0c22663c52b1429331615382a90fbd330e39e84b9097a18e43fd8887084533063b584010cc22bc452b86168ffb0bf43fe4cbf85fe04b41ac4c7f964631fc43a42d185ca0b4265ec78d0cd619fc2164cbb866a1e425d4cba907ed29fe29785b70a12143c3a9875909922c9c54d833902de0382386c4010ed617c4292877f08422ce452288a7115a27e442286330e1a10ea409c2f714fd05760a0814302ba013c4098816997321744334cb789ce13ac48fc01f0835230e461847f123d2ade1998b71063a0c7c1068ab698df1a9c6374cb5897e13044ee4cb385f20bec0044cb18196031c4f74caf83a60aec3568b3c995b0bbc17887fa97bf074c5688b3d10921cdc5ef4cab8f02196c65587490e8e2b5463f84f499571e040fb83290c722394471886b113e2b543a584f499531ddc20886270ea21d742764c97865a325a653c6fb0fbd3296196878103ee18d436f8c450611328e41588c89943196c210877f087e11041fd848d0c421c942f78c9f8dbe18ca64ec2dd07060fd264dc3fd1465326619a8c290eaa0c7a64bc0330cb61e040fb8acf03960c3411281d1192b0ae45954c938d663062648c6490c8a323e154820e991b14bc3c64c8b89b2284c07a4c8988021984643c60f0e8e134a642c4a7190714fc2f64c81865e029c0bf8ae898ff227c4344c7d92560e0c4a44a458a32291263dc84511592e0628c8b8082ef046c0bb814098f30b6c1fc4c77866a0ef41f94c75866a2dc41f94c7392b231c6338896287470e8c1d08802941b0b6c5064c6f8be6306217ac2f5097a20fa636c5f30c1d2b761768adc98b30bb40648c5898d71d1c31c4c698de21ec43ee4c67913a17d43ff4c6591a2279420481d515e923ae1768ad488c311844754c638976134a0bdc17b019203da630c033087d317e1de831e988317d46204bcf86122f3c1854c2b985603da62ec5ff0011316e0e48226985730ac1124c5987460c2a62bc0a113b91a8635586a10c1a228440284bd18ab))) (q (ReplayFast.packedGroup 6 0x177e56283f081df12e42bd80a7154903b61938d3112c203bc4b380ed138d0b86200849318f62bc2076cb3901da0c9c3c8895d0a5e06b2076c7a9064e2ce43c8878f0c9e33d40b4895912c603b417081ad92be1fdc4ab40ed82d2249c19387091672256467a896308421dfc2f887a90f22144c3c7864f1a621f843ee83cd16da1b7c380863308ca1a5c34988dd11c61f0c3e289e5112a227c2ef876305f20bec004803701da2d9c4ad85370b3212bc4f381ad05ae014404240ed8a2603b40758d1d0e1a124c4ad86898a6e257a2efc5650a2612dc26f84fb14ea256c07584d685c3168c210877f0a2614dc2ea895b0f8612e434f84f5160a08b644f88d681df0c9c59c8709124e05a411682e1077e0f044b3832719ea34c42ef87a9064e1e44289878f0c9e0e1c1c288db12be254c4ac89631256124c2f887810d1203ac07780a712b628dc4ae84211a3a223445989f916d11a264a486ad12be06044b187810be21ea419387910a261e3c327870919e62c144ad8a3712ba108434488e30c661b7c3ee85c308c6119c2c186db0f851a2606684210d5a1e042498709105e225444f80f10876137427e802907fe1cd42d18dcd0fba073c3808689196933ce3c085f1064e1e44289878f0c9e233c46b88b313f2203457c895b146e257421080cd16d318cc27e86df19e5236e1938537164e256c4ae895912c624ac053870c85c30c9c3848b39045a1e440b482e1059e0fc41fb89670f520e1c3f085d91a510b863e782e11606259a170c709064e33d43f087df0dbe1c0423284670d260b844b346998f0210840668d1b0c650b86193878f0c9e33d43c885df0f860e1c1c285d50b3e257c51b85c312ba018c6e082af12b2258c4a98949092617c43c084210d5a236c38b422d877a1e446dd86990f1e2da4116818d05c20fda6ddc3bd00ce29546f6875b05f61f8428080e296d31e445938b6900ce29546f68d3585f6038a5b4c3bd0d3217642dd8b69177908b61de822d1a53019403382cf1b7508b61de878f0d3208b4170c2e1046201a40b88322845b0ef434c87910f1e0fdc5d5806900ea08b43ad8d291a6908b61de83f717560fc434c8cf50f221e3c52c870108ca119c349869b0b8614ac280859f063e0c8c3e182f7045a0a1c1c64b39990e2ce45e64c87864e34c44b04b3982d225643b8895b064e2ce45d78ac507e20fe41df8a0718971fc44af4b39924e05a459c8baf8fe6255a59cc7f10d5214942008baf06c219743a88765064e257c6fc892b033e0de44aa87a1115615942bc8569177625742158c87148a1c3459c88a712c61d2439d89f5116619cc697864912a6312c0f680cd06220e3c6f44c8792be1004292865d0eca03bc05080a9190e233c46b88b3112a110c21f848d084217a44b18d2f1895321e200865d15fa31b40e789dc91571efc48b88ab11a6321a6fcc52508022ebc13283610eda1d3c3b28135014e15ec1c68d8309aa0edc45a88ad0fc227b46258b050482258a5d7c3610eca252463e8377014e15ec4aa84d50f4222ac5d74df796a21bcc2158df589fe1f72534c06916da29a40b88de89b471a045628da31ba20fe46e0808100f21cac1218a350de608526bacac507e235d41fc4b058ed62c122efc7a919ea1e444f98ac514521f1c1fc83f1090a177c0b28a8119e237d466e84689beb121423386930b3e1f7451b85c29be710043b585f1160a233c60f89f90e1e18ca698c76f1a6116162cb858508d137c627684eb08fe106a6f7c09511f537b610183cd063931ae11e801504852b8617c8ae0910b31ac27d4169864e1a146e1832702d21a144b38969165e257c6ed88851bd71fd44ab4de98f1e1d3c3f04de78fe2259a6f2c36912913786103896282d30c9c6f086851bca1e3a04ac09502d137963f38bcc9bc70b845b84de18d0a0c9c6d9c795146314fc4af44b588fa12d2172c2e505a22db4518831e910b1a143ca853113e61d3c5658d271ba20b8c6e08899007e12ac6d9842f08b21cb40108dde8f2f14fc3cb440b8e6e1dac2058349110a09426efc481083937763b3896087df0fbc156818c9bb71fc44b24dd9840e34426ebc95507620fc26eac2ed12a9374e1de831d07ee080c0c64dd1877e373e37b87de9b9b17c432886109b971de45e04dc98fce25a26e3c9e5170137164b38dc38eda1e3a06dc2fb01b5349e3b88d2681b72dc406d49c7938e255a06dc0db00d137060348a8107ee059c3f04dbf8e5a1cac1548dbd8d261c1a6ddc1ab07ed36e617683a5062136de2f886510c69268629185191341036e06d831e938f271c4a94db58ee2256a6d9c685007e0912566c7730d8a2b343e287570c5105a60b480e28a7702d429d84e884a322741288802944f14a45134db18b6a1ecc3f04047808e04526d7c111002604526d6c017083936ae2bd8b80936326c44d787e513592ac622589850fd62602225c7f50fee27020f4c003000e07a2120c673040e33d43a887550ee22ac43238321063a0aac0b780690482112c06980d9007610ac121854514a22ddc08b4241847a01ec120444b99ea1d543398751040e1dbc558831d0c8e0aac190816f00d21e541908503089628bc12082430006001c16b81ea83b7078c0ed800895eb27944688af48897112c2154cb7898614a43ba858b196d36a63dc84689b4f0a8c15381c69b4b1b4c5144d6f9ade) (q (ReplayFast.packedGroup 6 0x1ab457ecb0715f938061c783910fc21ed44aa4b5b85fa180c0ec8b5a971b19845c64dff8986285468a81711be2000c0704dfd8a8637ee1a18b3e920b04bc4824df38ede30a26e9cb030eea160c3e14db9867a00ec0864cfb8662374a670c0a719c133763638cfa99570ca465542e18a420b825e2c7b319b9289e3b78bc48d43130c513460b8c161a826b7c32d1add330e3a38cc285e71dac1794bcf865a2f3a670c76919c1368e32d8da28e071dbc38148ab8ed222aa6d0c6571be533ee3b78cfa9aeb1dfc6ba46998a3e1a62170c65d05c136163b58da099bb119c66e4d178706345a644c7811b091e9e3b58c888a971e9c2a54d018efe340213fc51f04fd360e3b48d828e1b195c3864909866e2422470c37911c118ae17e862a9aaf145c6ab4bab879e2eaa6b1c67f1ac5324e3b38c92987f0cbc61f4273865a09ca5dbc2d7176d2c163298b049b2b1df46dc4a278eea289a120c33904812c3e2fd8b0e9a3319ac68c4d718ee235c266ac76d19a929be3b98a6e8cef1b1c33b4a0d870628325f1cc4717c52f6e3b88bda98171b146ca494d8ede302a441c883129924363d8890c94bf180452f4da98f6e36a202ec48300b9241e02989069bf307041084dd98cb20b0c10f4d65805a009c6b24dbf964636f6435884099c315ec6704dbb84ae0d5a6d1cacf1af72fcc2204d3f8be21dac25c84210a2e100431c8d3f09b135d628b842109721dac2f886530802185446788d71166225440684fb087e13640618025013a044a6a5c1ed146934be429821e9a5335144474d2584ba0d7259dc67d1675334e36187c49063033428e8cd284f3124c32b843a84ef20c43df427383ee196c6b541318be2194c308405180a2000c010801504ee09cc13c8359010a122c0a381309a0322cc4fc8d0109f5343620084d8999b0ec417b831c976f077c5db46698cd23332679c6bf0f89321e06180f095930ec43d78ac898f7098c14347038bf6191438184650d263432625cd3312c130b663d84d2971f1a7c3568b8e95930dec17b8ac9012a0c7a601c3870b361f225d6c3870f8e1f145d4c58718352e3e3e2838512912da63b88d24949b0e1c5264b39998e303c2318551163f360448f84e6958b0fc41f982cf03192a9e4a9832d126529a60538af8946b194c6014a078ca617c458f4305892a110a0f5c3050c71037e0f580df138d27661ff840513b909fe2f8865308021dac6ab822d0c2903ae200876b0c29037e13f8681064e1e5428980ed02d234cc69e87650eaa1d4c3b885dd05a2037c37781ed124e25844b1895d12d225644ad84010ca617c43bc842101d618e2377c32102de0c72075c8dd11c6279444f8a4501d62d9a06fc42d05a2037c5d681730a2109fe34083270f2a07ac0b4827f19ea1d544e385dd9a5e081c616842a84ff1a0419381eb01da05a42ee848d04fe34cc4e345dd8e5a281c395427f8d020c9c3ca827f0a5e14dc28980ed02d2177436f87270d3e29d44ae895912c2258c4ad84010842194c2f88c1e8bbb25744b4895912c2258c4ad84010ef6108432985f11a1109fe0b48681064e03b437785dd1a7907ae34080ed02d20c9c171879503d633d469e827f0ddf1bbc393872b08fa12c403289d88ddf281c3968a3500ca0aa43774a358e0e119425889d980fa2762503c6930e361c1c6df80650ddf2a9c6bd823c83d71a04193879501da07ac29785dd92d22f343f3895e8a07279457c41eb864e05a407681eb0ede1db43b887530ea21a041718795164a151c215827f0c8a2d643778a0707ee140c03483b502e605ac4aa8a35094217742b18468946b0c9c1fc876f0eda1e54289872d0bd21a7c2b284850dba099449383610ee225a44ad895d0f4612e45e68aa5014e31f2281c063171e12b439686dd08c612142e385e884ff0b8c13f823d04860054022806513ae12b438386930e5909fe1718dbf0bc212b41fb82a7042a00140228a3483d71d5434082e30f2a07ac2978ba908562dc46978a69095a36fc19041eb8ee21d5434082e30f2a151c0f5827f0a0629a406f8d2f07ee0c746df8203010201a2534c75105c60ee45b883190486192403e82e58e5a36f4395427f8ea61d541908dd90a2107ae3b7876d0eaa1a0417187950a0213fc52a8c99064234bc1dd8b711b7e171403e84a50102119c12283f90e0e1c9c13f86dc81db0c9c0f580ed179a27ca0f5c1eb05ca27ee6f5895e83d70b941938d3102d203b434089f3164a0b8c6e887950ea21d4c3b88dc11bee151c6d1842d13f61cb439581eb077a37a42808c9883d729a410a823d048609fc00a81ea94d3018c0038a3501c201e428887db07ed27ee171807d0102090c51a8bbd042903b6076896485cb0b94076892712ca1eec1938d310d0227cc59282e31ba21e543b88a071b82144c2978d7507ee275c256891512b625741b083b70fb61bc42f4869f097225542b284850f422a9436e80a7070624aa172c0ed064e34c40b48961138e25644b2868113e61e543a887550e9e1dc46fb852f1bda0b944ad896312ba29a448a86530be21dfc21089d70d3e1b7c58289fb0c65236e3f887f312f903b6076832716721e44289878f0c9e33d44938169190e1aa46258537164e256c4ae896312b22c143bf870d0842233c0758d4a908713ec44f88428d231b8412686908bbf33c454085de8d2f0fe41f883bf0319) (ReplayFast.packedGroup 6 0x187e0df8007099610ac5a7864d0c921e143ed85e711b517fe5d3859d08d21a4c3ee864d0b6e10aa2f2c25906fa23b41e184b48b2f12d44b244e38ef62572227c25900b60df4144844f09c6259229dc25900b60df41448005025e11a4315890d0bfd138e100825900b60df414482cb175d13864ab832912a512d63f987e51309113e12c82cb03b206fc1be81fd0cd60b343a78649078a1e3c3c68e1b06890f0e19a8ccc840300140978201188e259a1aec48502a90a063a4873b061108064b3837d0f5e1db43e241dd8fee257a02dc005025e0df402d82810c5505ae1008b5a828f242c5ae40e58f5e1dd4515404585fa0964002812f06fa1dc46f886c1008a14e44dd875d0eb20d5c1ae81fd050205ac0ee8bdb01ca051c0a284e90f221e341f383c3089e171c2f189b287872a741e3819706890396271825905fa0df4022853913761d641ab82810eba07743b880e5153a0edc1e3803d17ad03960228539000a04bc17e87711be21b044dd875904b20df41ab81fd06ba05ac14081af0eba077407281c909c20a241e184e3096a171c29d858d0bc912d603e84b489c70df4022853913760bf412c875906ae0a041e186c106ba05ac270828901ca06ec0e4875d03ba001409781af03fa1dc46f8841308fa11a434984e30c9a12d448385c30fba14ee4b4884f156226ba25ac69f076a12d444d858d0a76255c4e38a0489c71124323842e89c314e4528829d00d201ec04183c30827117c22b8671085d03961be80450a7226ec3ae82fd04b21d641ab828103ba0d740b586c10506369c0e38a51059601a403d808301ca2da4338842f08ae0f0e27184e102ad039618980e5151a0d120eec25905fa349c0ec8b5d045e071a022c25906fa0bf4022853708261d743ac835706ba0a040b581dd03b22d7416b8da700d107761be8005025e096417e80450a6e104c3ac8357050206bc0fe875d0b1a1b043b8861f0786165a0d7c1dd035e0a2a30fc58d0a6e1dc41e483c70f2227440ab80b5076e0d121e1c2fd04b20d5c1ae816b0b8e0f0c528829d0bca020c03443c384b20bf4144828303760f0a2cbc5370ee224221e9c7e512cd011636087711be20bf412c8005025e0df402280b50a7a104c3ae875906ae0d74140816b03fa187c36a828905061a7c0d781c90376280c0728983153a0edc5aa81970b2e04440878469064e00941e98a0512fa26044bd897912d624dc4bf851b092610846d14a0589de259c6ee896112a624cc59e8962930714f43b883c312131a1c3c646d582d6294414e806900f6043c08b831501c9187e140825906fa2d7448482d7153a17fa0fec2fd04b20df41ab835d02d60a04002812f0c3d011612c8005025e0df4022862b06aa016c09481fd0c3f0b3445f41fd8ee20df4002812f008a18ac3fe825906aa1d6409481fd0c3d13be5f3893283fb1dc448c84ef028a0fd2022c045050229440fe816b059a096416587710c3f37c430f844b12bd187e30f897c8d83130c29589ba8c3f259438487f10896260a0fec259000a04bc1be8155119a165c23441af8d821b52022c2810ee237c417e8259000a04bc1be804503fa01241448283117e187c0dd81bf0d0e0f4c2348597035e11f40328085031a381c46d8964835f0ed454e83c306a605540b281ae87871d8c54383c287a71edc349876307871934261842a85030964002812f06fa0bf402d805308d20ed454e8605119a1edc0b5889b07a6369c15582810d3907f612c8005025e0df417e81d916ba281402d84690c0a23346d38a0a808b0964002812f06fa0f0c0ec8b5d140a016c022846903fa2334505c16b00d10f0e3b88df104b20014097837d141623b41e283b1078601a402988bf13652ac63f589c0941700140248259025e0df4558834507ce0ed40298289117e282c0424df1800a04bc1be87af0b32311c3e54ab18ee21e3a505c47d095d22fe14486cf117d1b5636a846893771dc4002812f05fa104c70e84690c0a1edc3b149b39562257a2ffc29d0bfd25064a089bb136619644da49bb8caa197c4dd4941928225143288942909f1f9c4d845ff85960f4a0a4c4e7029213b2209c77104b20014097837d05fa387c42781dd0bfe369c6f8841308d21b04466828b02d6282a6f8c5ff03ba139c31485970d8211a2427c7711c3e0964002812f06fa37c442784e70b2e05244668468909f09641be82fd000a106c240847f0906213c14481bf14a205541a987629c3f0964002812f06fa1ff431583550f5e230c2cb805b025202d427383fb0902104c427828903920764166891912ae259c4998e1f131b388432f8663131938864da86611321387e49389651c3e212c5fc89589c3f377446889610d52185a70ec40d0b2e139a104c1bb0382082450288e09c3714d42a2842a95471ea454bc7c5090a1f1a018c031149d29de1d28aa2825f0df409787b914ee2a5a632c0a918c92fd60508bf491d30edc4744e198b262c0c3e34e178f6a374270ac72b08fa1c9a709c57109a9384602c828c91df061c01680f680c301844774e0f87f20fcc1738a809c1b1acc20088aa919b1edc4664d8f84ae0a0a412c7b9025e0d6240dc7c51b1e161c67340d1903620940684adf8d9e2b7a705c64b0c8a1d5c3018a591b32083a704c6c70d7211a2703c19b033a260c22589ae9c0b21841854b09909a2c22701c1d3171a)))) (q (q (ReplayFast.packedGroup 6 0x31ae2008c7498631db452447398f5e1ce24cbc53d132d0a861508df897cf25245f1c36d12552f5e2d38d0a961f11fc5874bc192ce0dbc4a44b9792aa0d8c4a44af1880223444f28b9715e12ec61b38966961f302c362841900422c3a5d3c7af0f8929764b4895f0fde255a381c6670e05180e3b68be4815b02b452e420b8c06082a4bcc00712f1138e27189688ffb1dd43fe4b4f969e1f825c8c337040e0c8a5b4c4ab17112d762e087e296b7081c6cf4b558f622e425a7c5c100d12cf625282e70e592b161038d9f04852ac60d0819100d12a463ee84ff0c8929c63d985bd0fb907863b981e114e12a360cb8068950f1dbc516473f84ba243239cc37f0f8909463d487de82371ce439f834b0692047408f811b0ffe09424e5c2d1139529de39280830e4d297605980088417082c3244a2b96da2df2505ca0b0a2a14844c44a0b932e146c4c34a05807a01a24fdc0391b5e044c528801d047526963aa879091d323a43bc877b134919be33786f30c95193637c86010c99273e35f86289387081c6358cb2937f345427649bb8f62240a4d9c3c705ee0c924c2c7b1130926c62948abf1a0926be29685ea931b1dcc2c7898c93331ddc2ca898d8da229924c2c6f914b1260e17384ab16f526063798d8a92ff0bdc548497d8eea1ea42db84c30a52162c350850b0d3a1f1c2f38091029602e24bdc091017125e61058a2e8cdb1bcc336872492e71ed417b876292df1d3c3aa8d2a8e7714bc39d496b96da1f843ef85c112a31bdc0344937877a1f84280831f06460be46628210925b345c618491f8e322962484cb031455241e4cc8593125923362b288cc920b1c243e287c70e321aec5f185510fb923a64df877f1355236e0dd820e919b1a7c53248bf8f521f72441c3130c91213e3798646908f0c5451047058daa1c123fec58b0ce11d7627286210bfa11a239dc5b70a111b563c086d48e0b25cc3c189a48dff0d6c37983130c951b563bf896e8d83130c6ff850c8c3b18743e145579ada14220ebc1d7084d05460b9816f0a1504ce0a881570aae04ca072c38101c91a76273801f09d519c627384eb14ce247a315c76d1919187e3b687908c0b148c292898a8bff01f404182428ab7156c3b145e58b02131c48245dd8cfe1e5229dc73b0e5e14ea2cbc65f0c2114ee356865f183113863b78675191910a62148d62896b2c1c30a43ef9106254436489c0878b0ce467a87950eaa17721d8c3390f250d76061832283af201444540018002211c0eb4353884213d217ecd7306190b2e0fb8bc0855b0bb4184428b818613f2144c017008509f6069832084b307dc183423d83be3842104c2ed14ed08062f8842114ba2c120fec34115d906be19c823c835b0bc4062830c82d71db42c987c6828f2c144ac412f86f233c41da8ac4817b14fc297842a808b0114104816b035a1b3c4b2827d12ad016e2708932808b0df412c805b02d601141e280bd059a1b3c14440bd86fa096402288ed02d6119410086ff017a165a084c7f312c902f61d88108808b05ac232804506fa001412c805b05fa001c09782cb11d20a245d386cf08fa1bfc08483b50336055c2ff80bc821309641be805b05960a0c0dd816b051211f45d38045000a001c1f782ad11c206340428157021202f2097c16b06fa096402d812f035e07f4528835303b2051c145812906b90d4e097893283fb2d7449941af825e0df412c805b06aa04a430f412f84b20df409781fd035e0d5409482cd12c907f6097816b06fa096402d82890d9e25920d7ca51025e05ac100837d00b625940fe835302aa16444fd412f84b2016c09782010fe61792097c4e1008a0df4002812f04b2016c0d78a750402255c161853a82d70804022837d000a04bc12c805b035e11a43158605119a1edc09484b505160a2434e81c9055e0b2c166829d14ea19c40b5870511da13844b2853b92c2258c4a986a9167905ae25a825906fa00140978469119a04a40b5853a8ce309641be8005025e11a4466812900b6187e0a389328bcb0df40e482830596255a25ac4b512ae17941be825904020bf4474830e8bcb001409784690d7a259225ac005025e11a435e827d12c9113e4fa8306861f1f944b44307861e1cfc183427d8fe608020d6c05b04b20df414581bb089d05ae1be8259078a09f416682fd0c06082c0e3820902d60014097805b035e25844b281ad126509f61be8005025e096402d88bf0402082c2f28964841305ac49982fd04b2016c1be8005025e06bc022816b059622fc13e84b5051208244748603000e35e44e78341076a02f40ab81510aca0d4c5438bfd0c8e26340248787010a1d8c24684b714ea25844ad892712b200cc2928401185909f6002825906fa016c165812f04021eec17e88e9117e09f22ffc3f507f22ec41da44b586fa001409782590596016c45f82fd11d208043dd819f04fb213c4e187bb0fe226c20dfc341017906b602d8045040206fc0ec837d000a04bc12c81af089e09f42f28ddf035a19c432386490d2610a42348ba708fa12d43fe874f0f1e0d142a28413021604240ab44b584b20df4002812f08d22e9c10082ab11b6274464141ad80b6011410081bf06fa00140978259089e09f434f87bb05fa001c25a87b506ae0f2454e85ff0c3e02f40ab89d10359187e0e4819702ae027430f8bbb12b2257c4ad85711981) (q (ReplayFast.packedGroup 6 0x346a100c65304011a463d286908d6f1dac35b4bbf8caa2efa5cbc77b17ad26c63c18e2492f30be44bc47778eee26c2165c77905952d7e3bf8d3e9653199c68747b786fa1eda23ac38908e92bce3bf8e3895430bdc5504aa3807e35b2503c77f140d24263ba890894df06846dc4a6d870a369251fc7731c0d273e3b989ce87df18241f747038eda2a8a33cc0bd1979136e2418e1c84ab1d1c26d4237995a0c2a114c17f014e03ca045ca1b04aa022c11b86790e1239241148a6e846708cc396422992c638a451280bd045219a233cc2370116286c3e784cd1c7e2e5c4b184310e05078636989e303c108de3168255011619f43048a1b0f9e1334720870909c210bc724894f14de19e44f18b5f1b5a106429f8b31046e28fa452c86b14d9022e0458960890f1b3439c408b8ed6286c724876d04aa38dc4528b971c8237f43408d3d0c56249c4a9895d0a4a0e6c06684b917c624ac0608e4f06c225543d182ed0f9a2ca463f88630bea16b42d7886f13ca0d2c579808b0152121a5f1c52502fe029c66f8af2972f1db45b9c95912c62d4e29f8b14914b286c724876d114a39045a98cd712b12d4e50d82551c821a04315876d1a7a38dc292895312ba03346ab88bd116a21ac4f287cd15e625540538e5096530bb46df4ae59b4639323cbc6850f2d29b63e68954914b286c12a88a51c81292625c876b15e6278445343c5878a258a4f0c42111662d4c59448a59bfa249a1e2c68106722cc41e247cb8a7e1f2a345c1791c65185e1a1892688c30274179c51715e509564998a1b04aa30dc50d82550a7e39243b684cd1c82391465e8b72852b2a2436b8b9684ab286c72487cf099a09541058e4084ab09547208959143639243b684cd14ea25844f08955052a0d941b080c0852b286c3b689e112aa0e543d187090f760bcc71589491256118414a42f3872a1e8c20086610066149471b8a1b0b920adc0e98b8d1092212c428884d13ca234444a887b184e185c22183df05e6354435a8185114a1262230c4010cc200cc29283d7026a029c640838b104e20a4416826510da2794468884509b2152c71184430e961184345834893c3100433085250f5e393c49580a7190220a44f288d109aa29b46c2427b86c2393c5f18e4c84171db471086750d8a13844f1842b0c461884010841908ca128466e872d1c4e09ec10581e684ab390450d8e490eda249c2a18a2d1c92286c2a18bc312c6286c572895914361db471b865b12c21dac2008255147a0d844a482958d9a278452442558cb607dc1cd876d1c6e1dac20085f1147a2524366873912aa1e8c176820910c6219c43788d105ea21741a48b050c2a1adc5df82950d16073412a4ae58eda2b944a94a3d8be20adc0e984b515a11c0e3818a3c9ca7389c2978a3c9c9b25241a387af0e72252c54b86c31c9939464958e4f8b262a4a726c57f08d1392e39c89489c931fa44b34dad88ca33725b9c4a70a7e19fc598845508ba042c6d68b731909391e19d87909c8b14fc65e8d6297f309cc4ae4af58cbe14942008bf915ea212a57ecafd17f11c0e05e87029c8701140ab815300b204b40044d25806608923dbc5810b2234943db84689c6f38dc073832f1266037c720c7ed12c938fe3f487ed138138f62c787c29c6f1fa471b4e238c1e36143a487471c460d2a633cc6709b519e63b986790d8a278c3104b2993f217c451a8b2911fd28fe3418a3e9c771ccc26c4e398972145c1a94a6f8d8a278c5374e379c6e249a69fc6531a7d38de1938a1b0a86187c4b34e358d522c12667c51708422d9c667863a983317c432a8c189c67061440b4e318a621e426c7c76b1b1d009e0548026965b19d44b0483d84a620f24a5c7c70f5e252a398c7311659363e3308af09b0f0adc5c64d818fee259250dc7ef12bd206e50d896281831db4060881a95271ebc549490f91360b7c4874027804e03e2587c85d1059217e33983c49087314c5878c0a8f971a141d842c790be0b1a0d7c673040e06ba23ac59b0dae1f2a238c47108ea184a0f5c4210ca617c441f884311ba07aa3a6c5f10e99273e2fe89ce99ff1dd42628cfe85930b246c74d5b8eda28b44d644ed8ee236042768411085a331c28681711ab5146e28d865b0842361a309c6130e66185a237c4810db5118623784609c5f217431d4d298cba1004694843a9c5b28f44b14e2b9c221db44a489651862030606081b09c53258c5e189649c4f10ac5134d2585fe04b4692846890371db440d4bbf83ee2efa6fcc1f70411291e523802108b51ade0ea8df888c3118435b4e2583ee281a711c13b09a5388633a8cd09c3f333c31c4e1d8036106a513c667144d1e9e2b287a6991f192432281bb191d206e40d87c69c230e244a44a278bf6324432480050376289a703c6d30e7137fe0f6864a9bf3102430a444d889a10b26f8cd7513712bce3b58af29bbf007c5234da78d020b441214d6d8d0635b268dca070a36108468d4da386fe25226bcc7e712cd35b6255845c9a57157c26544f18be21954649411181b2044c088807909e1345e3d787750ec5342e3408dc29217130404484fa83b30764485823a9013237420088088e9b21743a64cf18fd6266a672c7eb12c90d961b2892a999b00e40044a8d8076065c086418b83162a3253eca7d064531ae3b58c6a998317c42008ce50c29320e4ad8a7512c2) (ReplayFast.packedGroup 6 0x1542c884ad0e42122c49983fb0cb631821b1c3630722254a1b1cdbd0fe625543da83630f3a1e7c4b2838f0fbe36c4378895307b20e3c1cb83990d4228ca1ecc46b08d10d8e4b2838f12aa1ed454d80e70fbe1bcc21783d906c6144c292851913121ddc6b1436f85a21a04396436392aa1ed41ed836f12a60e3c54d87df0de61b7c3f085bb0b460f5c07389c70732136c1b183451596257443a88b910ba258c4998bbf12c10d8e03587690c561c141688681122a1a7c3df85690af2257425c80cd10ea304445a80a10152258c59a8363102d0f661cb895286df1ed41eb80e7138e0e3c1ec837106de259449589531536136c0ce8e0112ba1f7c6d885a30972146406687830de211a4608859108211dde55184da8e431f842dd84db05a21a0448a46a180d6136a315c91111663122271c4a10b22138a30ec6c70cea328230cc52f1acd150632a84f103a634bc46c44e38fc617a437b89d089c327442c889fe89b71f843ef85bb12a1116e4598af287bb0b441ee44298aba28e2208c09d12560df44a4440d8be618521eec03f01090f1619785f30c2a3564307439d86e2259a1cdccf70c450d8e656883e865f15a463140438a7219ec02141e98eda33e20d4c40d08d106163f289648087104422d845500fa010c00a80131951042e3428bec80ff01fc50d40fb8a722baa048c95f01171fd44b3407f80fe022c3b887ed19ae2592045c09100fe03ec07387cf12b6254c3f6808b12ca1de42718963078a10a205cc033021501fe50d80b900fe39243b685371ada39020a5c6730f1902e603f8e49065e02463be861880ff01fc0488e49017214ac0a5876d145a0e720a5c52b0eda18ac2c58d051582187205cc07f0122392405c84e1143502e61ce852f12b61fb405c808a80ff01fc50d410b86c6150203fce491c821c24048876d01f6039c1eb852f0172022c4ad839b00fd02e63bc8e2880ff130c3508cb70b1619c434e84e708ca2c6424084db08f21f240a580b903520e2c00381e900ca01fc63d40919c92024421587cf09c6022c085895b073a082c3f78184841719d45e18c0b1576139455f87ad18a5061636286750e121db46ad81850f8627a42728ab2830b1d5c3d587ad1b5a11a2085c76d0f9e39041058537145902460488e4901f625644998a1b0066390438487cf09c6022c687818512b614dc2c5895d0a3e042c0ba817f07ba17b424689611c5218f433084211af62e32085c76d0f9e138c045895b0a6e00cc2c583d712c2042c0d885411c220e2c36682930f5a2a242508ce3163118f6715892a8a830adc5848b8c830b06141cd8a1a873f160c234439d8fde1fb44d6439b8f5e14dc14987fd098a39041cac6cb19cd06163e78db8812339241cd832f01f639241ca8955030a039c3e783d7073a0e7c2958091068a319c6a18d5c8123130c29587af05ee345c2fd842d0122162c3bb439f8f5e1db430c877912c61fb44218964873b03ec724839512aa06141cd87cf09c618643d7876d12a60bdc1ce895f19ca28b462985950b06137c3dc439d8eda14dc2c582930f1a306c2628540830b0e6c0c2832f92a60ce43f68d0b12c90b0666d895e830b039c0c287cf07ae1f4430c87af0a56130c3fe876d146e1e341a282f715ca345c31e842c830b1ebc3b680e70f9e0f5c3f787ed0fa2022c0c289871316264407285370b160a4c3c686710e4213140d485e300c6171a0c2c7d10fda1fbc045839b12a624cc4b0895d12b6257c4b282f7030a346c4b1428b8a2228742b14185873a0e7c1c784210a3e00cc330832f0516209c424888d087e11041ff8499058206146154499902a228c24c428b871e10842f888b313f2281c31981ed0faa0a2c19247b988d236a448144ed904e03d2048c4c305ee1dbc21684ed1442331c60780910aa21ee434e8c5d0ec5263e2fb86328eef130c55c89030eed250e49c89430cc6263a49cc6570cb224e26afc0cd13ea22cc6af4dbf8b46331a6dec7f512bd36e64ad84e301153696367872c9b0b055c26d84e89abf357c5914d6d8d021e3268dc7710a6e2ee2360c7710a561b0259cc27312a52b963b8852b09862ce23f4c1f119611866045895a852b1b9432b863281f703ec68d8295124d150627386190ec50a563e783d70ee234fc5168e4081f7346c4938961163a1f3c1eb87e912ce34fc07d87ed1c51042e1b0827b0f920a543e340fb87ae1f3c52e8a0300b624cc4a9839b0b161dc469f81f70fda259433c80fb12ba2b944aa820910ce21744d88959166219fc2a084a702161172572c7af15ca0a4c15b869f17bd03ee51b86a101f6288268dcd1b12b534fe2a18a5c9a5717c46de8ad49a5321bc1a54d1b81161df43bc87ed1c92249c4b2895312c60cec30149a98d62183a494c9a901b224a2120c24112c5343e197893286570cac702822895fb14b42164af583a62bf2305c0a70cbe14942008c8115ea20a40e681d513ca234426c8d850976182a04cc0991a55319e297861e8d57101c3558c6680a3118c0284af18a422bc2660c653198124163d4890484031dfc10046918d461a425dfc781177d2e5e28a8b96950b1ea45424a6d8ee629b266fc47b08fa1f22028c06300a107ae3bf81ea99bb1e0c6df4ccf8ed634a228dc77f0a352bc63b58af099831dac6604ac586622b12338c7750ce10df61be8e42997b1dfc6674bd78efe))) (q (q (ReplayFast.packedGroup 6 0x1cbe43b88b312b2258c6ab895c8bcb16dc3da85e5038a362a368c65915ed1a8633f878e8d1f1ab457a467790ee0f7a321c9f107bd18ae0ba84b90efe108457984fb0882168c074848d170215942f4415f8f061da40af459b977219ac3798df51ac115ae56a8cb91809057e3d0851909720334176830b18fe3374431886f13ca0d240af834a8a9b354461d445b88b606de2c089fe82bf15340af868f036e16c44608d510ad511ae3db815488b71f7437884690b2231420e2c6f108d1057603f8968813301fc0ae8968812b1f84128876d01321fbc04a817106fe23ec071800716c102663f082510eda0bdc4bf89b30fde0ce40e2837f0f2e2d84321809888231b5c532439394ce1b446c9436396be2642175c53f095217b20aec27500fe1ee4581815d06c20d8c1c78bcd0fdd057631587b900fe2c0c28c84b9071e1f842d1841112be0624175892b014e3604531815d12c6030c3bf8c1082bb0bac31587b901ce1334279877712a6104422d893312be06241c7807f16061f841288363179a0f5c53186f10f2e1d7c17c82fb05ee00244aa800b0726057436686cb071611a42a887c682bb0e3c531896312be24ac2b980a70fc2168c28c84b9099a1f14532838b0aaa167c132846b02ba22c445e8c0d15e629d433b895882bb203c41c8c4f02b90bae31587b901ce1334279877712a6104422d893312be0e3c03f8b030fc2168c1b18bcd0a320bac3fb8251160613344b28e2b14c61bc423b896308d21dfc2c38aab0f86332c45a869f129e29d44688c1885d718ac3dc80e7099a13cc3bb89530822116c4af807f16060d8c5e687f7018624cc1c787e104a213cc4b28e2b14c61bdc37880c1056e258c3cb838105d60be417d895500120e4c005847708d2161c2df87c300d2253c03585f10caa074c65881f10496087c411884a88ef1b2c2cd8a6488b70ce46e1861f0d0a151a208c62b0f721ddc4a9838f00fe2c0c3f085a306c62f3428c84b909e636c420889650ffa24ac0bf80a708b608a460888290e5e1dfc4f288d112c62e045aa861d0aca11a449987c3131a1b5c4b0853b1291116e31587b9071e13cc3bb895306c62f3403f8b030fc2168c20887fd1256029c0bf8db1099a030c350893308ee29d461b898d1836278c4ac839b15d2199c413845b12c511de31587b9071e1ddc4a984f306c62f3403f8b030fc2168c20887fd1256029c06186a1126625946d8847716aa11a44c689610c161a6e5a9895888ef18ac3dc838f0eee254c1b18bcd00fe2c0c3f085a30822259427987fd1256029c06186a112660f641288db10d3605fc28c84b9099a0f5c4b187970efe0be417d82f7001225541c5800b072609943f68a650aca135c67688b1115a1084407883913da2564627815d028630dc6588477188225823f6c69317b11a6e381869a8f2f1f843f683248d43187419c87971a66258c19189590d4225823fec96500fe2c0c3f085bb1b62094426680e70b2605ac3e183891c221a7c60d8693057e258453a86db14ce11f43fe893307b22bd40e989590a7e2c542098963004a2f846e647fd8c3a0df438044119b62094428c84cd14c6335c69e86f112c62564499846915e600cc20847778c561ee41c7839112aa1ff44af80cd0f0601fc5818363179a1f842d18c13014e24ac1c08a930b0e1dda3fec0cd00fe2c0c28c87e10b4621d445e880f045224ac1c0816a8fdf1f7c3e38555152e1a6e5bc87c4854b1a6c15287008fdb331410881c5800e07143b18559099518ae4ae838f00fe1ee45818a9b0c56257c3fb838f00fe2c0c54d895f0722254c1a3836307ae25944b587e10fbe16f43788469094a1b2c0318bcd03d20dbc3818a6512b224cc2cd892b0716307459682de8fab197c0e9821e8f730d8c4b347219536257a315c62b06c61c844ae838f153607723bbc7030f8a2e54234462b871e0d8c3bb87b90c5625923e8c573028118ae1b18721071e25744aa8bcd19f21f843ef862b12ce257c4ac85bd0de61bc4499803312c611a432d87030d96299c1c08da312560adc5738c1d105a2584405867518b618923dcc965071e0d8c3bb872107ae25745e6895519f21f843ef85bd0b821bdc37880e712ce257c4ac846900d21c0c36584a507020dbc4958933068a307456589608eef1c8454d895c8e431ea43da897686c701fc1b189688d4307b45af427581ce09d216fc4a505be3692315c681067234f44b7879486c70d8c6de461d86720d9c42f409991f602644b9437d80ca0ce46f68d3514f90dc61798ceb15e50d9e3428b2e86c70d8c1c784e284eb03b468740138f760d841b88367178223b449587b505ee2a7c44d8ba1008a014c65f882513a211a4004859109460df400f8013091609d404244e3899a1fcc6d8896500aa1d5c3ad874f0eb21ec466b86791a7a11a44ac873b07b624cc292895d12c600cc32d877f084210445798b670b46030c27187e3064a24ac36f81ed19022c3c31d441188421dfc45c8c83108a217430e40559b621da40738a9b0fc21f7c26d895d0b461bcc378851912c610bc234877f00aa24ac053857b19da10844ac8d630a7e2a8a02aca9b12ba146426d81350b22067402a43db8cd62d421ecc6630cbe256461b896080ab32144ac8af3116a22e4468884500aa1a7c3638b0512c101563ef86f312c62a6c4ae842109b636c437884691256) (ReplayFast.packedGroup 6 0x21e443689f913ca234431986370d561adc0f8811a858703a428c81e10a4a042415ec67919ae1fbc4c441e181d2144c3c8878d0a3214941eb80e7068a1a146bf8619131103a602484cd01d2078430e8b53057a0b0c27984e3085616c45a98b290bf62894333898d0c920c4c6d884688587078407482c312ba1fbc2db83d8858703a40f08563057b19e441141e181d20124053817f013201fc26680e7057a13cc25c83ef0c5607844a08a750c162c0c04a89550b0e259449982c307be21dc43c887b10fa2794468882b11262e04522854f0a9608a407c8c3f004e25644b0856507f6032c06380250a7e2994209869f091a310437187168c17182c4b341e18c560fbc0248c37126625640f0896489c7138c32189910fe6264a321c1e11902270431ec82913ca113a315c3ef057a03a40248d330f962564053896512c61c344b0460b82120fbe15e80e9009234f466b83ef0b6325642c3c0a71266320441489e505e6258226bc933190225621f7ccd7057a03a4266867507de1b144c6862a87df19d469e804912662564384817f013232040198827105220b441589f913ca211443d83df056e113c4de83ef1941113e05387691b550af64ae84cd01d20af422784f7186e29d403f853f0f221e3402480a702fe02643f785b70892178c2b289650fe6259c5818a9b062a2d0c25b84d7116213bc4f544f7809210b43f78989127a07844d3444f81d20ce4593895c857b03a433c87ef12b907860bf8099057903a602484cd07ae039c074877703c21e5c215895d089e394c53a858712e225b449a860b12e9113e4a98099019a161c1148669104e07b422741e181ce0f5c3bb80e909ee01240bf842d0c3207844a980990e5e13bc1ef41e192ba254c0bf80990e5e161c1ef89650cfa078415f894887b3323431f88be857b0b0c15e40e980fe13dc5818049099a0f5c66b80e907b216c436286750c57278c1cd45b192ba254c2c3c0cd12b22f8c4b044f789ee158e084896689ef039c02486790c32259c4ae826312a5138e4a287f3128d136e4aa81771029133e50982288933294403c824288b701a45b686fd0fbd0d465b684da85d70bac28840e9953616dc45f82ab18d226041ec835101d20f443f6816f085a2ed4288435187b216dc6348a9b08d215fc263856306a21f1a1ecc6cb1c790bae57e850a857b0f7c56d8c8084c712e40668ce083d3026425b874b0a22051e061832a809309d40244095878e0252024c14712be1fdc02440b98fbe0c4c5fe404984c6051c4af8523031224ac03f8049160602644b284771a7a18f4060893307020adc4aa83df10fe232c15e85650b0e11a43788c690fbe168c1e785d30b8612340f48abd12b219d405c8960857b259469e893301320adc1ef887b1056009c43c88d110b221dc459807f160613345328ccb0d3e253c53a80b903a630644ac826d12c607a4125824914c61bcc411895d16da1f7420f84b900d6168c65884f684c7051c4af87f7009224ac4b28477028e257c03f8b0307ae030431e838112aa098c2c387c108d21bc463487df02e6277c1e885c3053a07a4258872884c7254c176807f12ca06245818099099a039c5328ccb129e1aec53a846905d61bcc38c8a7b1a2205e44ae89f705660af413142eb94e21f744ae828b8b4631fa131c54912a60bb429180e712c634442f8817912ba12e45918c7f19ba218c2e685a90f4a279461984d282f3131c2de828a828f24ac024826300fe3864708817912ca0afc2c98a650d3e02640a383df02ea2eec4ae87fd0a320f345b682eb12b210ac1ec89330d1e258460d86bf0b6a22fc3808a250cce17ec44143d98c3a34cc4b189610efe10846d0414780fe3864708817912ca0afc2c98a650d3e21e443e88d11126051c49983d908b6306c4b0868f0da22dca22dc5930b6a36c445f83cd0dbe27446038716828f187469987cb12c6051c4b041798b2605e45324263809224ac727859314ca01fc70c8e111606098c38482bf12aa254c176809907ae039c1ad877712ba31fc4fb85a302ea1f842f489df08b311f425942638b2629944b2817988ee1aec23485b5117e1bdc38d89d10bd105963c18d5e81d305941e840498092259a01fc03f08b101266de845b021219e466b8d3d0fde208c00ac7090b921da404c892b12b224cc4ae896309c6149401984b90cb610843bf83cd078e2db44e8806b095a005402483df0c8621dc43d81f51166224427d80cb09310126210865b006614942e4807f02f201244f280e903ea089442488511166225431540e98efe108425c85250932201c44688c511662bcc27d85b101d2133a024c65b1096223c11281f509310056035877f12b2108425c85251266133407382af056a0adc4a48053170e02140248015000a002c13182870d3e1b244b08c8304021fa427d48238cd61bfc3c747ef964e14bc2db873b0a1e1d6418a8a9a893310fc22083fd09311fb625385b7135d1ede2d18af288b7116c3db8dbc8f732ee433586f30c96191c27f8bea8f6f0f5c10281088f2f2c9c297814b06890d6e5938a7f0689081633c8d690d021bcc1ed835b1a42275c3ab8205153a36241e8445b87ae039c22d8dbd0eef14fc3c687910d0a0d1222dc1091b7a039c2168619013201fc4a985c9125625644b1895d04e6057c49989550d021ed402a83c9153a274422d87db13ad)) (q (ReplayFast.packedGroup 6 0xd84484895a802b009c02480e512aa1ea42cc80e501220bb41c8876d0f860f5c499809512be062404c895d019a147459189f710d20abc15f882f12ca03cc07b86811a7611dc35d809d004a11a456184c508360054001800500420c0411f8cd5198a181c1e88a6281331db429584c3021619c204ac76d0f52039c29b877712fa052c338895912ba1c144b184b7019a2c8c28f8421178d02463d4876d0f861824499894f0cfa0afc53d8d710a56257c5e8895c80b31ea462940278116009a02ac95d12b2258c2108164808b099c1a4402780020f5c073804512ce00043f9802680a30e3c70087df0b461b7c34c40498002256a022c93b127e0d1466d40378002009e4ad8db512be259429b8d6c800301fc4b48275000100562df812a802715bc2b384d10819000600080150026009c1b28954804f1db403f8b03002a0d8413d895f12560db44a48c311b01004e000801506c201fc581816b01820782000c049179a00541ce8bb100921d3c3aa8361125601440008027078e2a8400988250b861f82013c93307ae039c1a2802702122cc46de402792ba254c4ac842b04e6258c6b48108800300541ce892b17822ec4024874f0eaa0d8401b83c7002a2f045d8836100921d543a7839d125600dc54e82d700a60f2c1e48051008a254c00081090d0a1d3c255889907ba10bc10a84990f122a8a000c01517822ec41b080490eaa1d3c1ce892b006e2a7416b805307921dbc000896503ba01144e88091001204b4235400180a210ac00a895912ba033410b80490ede25841ce892b178209945d8874f0ea21d9402a83db12be258c2b880270ca635ac13f80a1015207e40004037808a32fc1ab882506b2002412b825d08d204a402c806905ae08f423e848111ce051401b4051809200541ce892b17822ec43a7875500a204246de8a9d079216dc27085e480a3011400a8361197e2a6c1ab882506b200244af825704ba11a409480590fee01a44b282cd0d9e1294028828c80ab025402a404992ce0124084409183be016416489d105060a3412e86d908fa164447385e90b7601a2036c4c70b7a142a024c967002a2ec43da839d17820d84495804500920bdc1e388ed11362e7c4128cbf08d2002425286cf00a2243a024c0491b7900de01b81df0045012600a8953073a24ac5d887b507ae039c1ad877700aa08144ae8959012a258c1398932804f2bec5c0401580fe25a413a8027179a04243dd80910092009c3a7875107ae039c00a86f307b6362433580bd08561e542538b8901720b441a24015804e1dbc4b0804912ba14643a780550eca026403f80e7085e258c03680a71256046c4a98351079e0f1c25689550f42050c6b1801482871dfc25c833906de0d9c34f8959160a2784467411b8b92039c0af8955012a358c49980e984e6256204aca9d033a12b41e483cb0d020dbc4eb86930fb6138404a406d92c6012421780270ede25844ae85190e9e0154073806d12a60f1c4aa87a101d2046c6b1893312b210841798401006622a208dc77f06720d9c524895881d3194c32a895912660ce4598406d804e1dbc4b0804912ba14643a780550b921d9404c807f04c6057c036892b12aa168c54e83c918d213840ce8095836e11a2036c783019a146425c809910ea31fc60888bd116a0bc4177886b13ca153418381fb0d15013e0348a9d1b9d01260248bcd004d01260848dbd004e1d4c3a784cd01ce16dc4c08d8b15361bdc024816f00d21dbc39d852f095a10b42f58b310cfe294403c831508be2454070848100061072024c75305d5009e13a80e903c203a44af806d0cfe10c4074811b01ce13340278dbd009215cc69e89a100fe029c0bf809912ba24cc4b384b9160602544aa814707be21dc43c887b10da20dc4f2882b0fa2050c0bb84d50e6230345fd8027023e11cc2054147855e0adc4a486cd0f861c9c39686f108f612ac2348b6d0aa901b6074811b01ce133402780491a7a151c54385b112b9013e0f4811b01d201240bf80991a7a33e4302895f1b7a259c02783df10f620ac26b404f8ae633e4053817f028e20dc4f2814309aa2564499806d001e11cc20082b7056a013c4b08949102228fc26d414799f225644148c811265046e074807f009204d426683d701ce051c114811b12be2c0c6c0866b17721bcc3018a631b12151c3ee83450b860b442a88b690e4e1f1c54e8d968453051c074807f02362c0c0f0866b17721ee437986030b3608bc5388a911c2a18042344147828e07a607481e19b02257a0a3c1470e0a03a4024895312be15cc4d080a70132257c4ae80cd10620cac41487371b8d051e074804907ae039c67c8147068a2b2c4ac893312be30744b0414780fe33e408d8b030d0227cc10b842d01d218143848049014e05fc09a8099099a25644b1895312be1e042b9814703c225842f88af90ca6229c45888ad13f22204407883913da0f7c11480f902862c1414880c9005e09ac16341e1999607a42cf4147813216f426381e10a221cdc0a341e98d8a299c23d82330c4907862de84c703d2144460680c3099d046e04880e981d2149434d80e90a322574074851303c2146403f87910672149415e84f7186e1e343278049014e05fc04c87ef0b6e107c22485e30aca0b0c4b38b03153622fc1e38b6d0dbe25540358965099a29d44b184ef126625841ef85f110ee) (ReplayFast.packedGroup 6 0x892343c33b15d91a0e3b7842d08ee189a211c423187919e62958556807f1a0c255803e8aaf155c28646778dee0efc3f146738e621efa316c7450e962a921cbc62d072d19be3168c08836f18b40db42a58c5a0a92336cbe512c50596316816485270a4c4b1466b909e258a334c62d182d116e22d8962814b02944b140218042258a1c9c39312c50f6e1ed89628297052c4b1420b8416258a333cabb12c519965dc89628cab2c544b141af835e258a326c84312c51136316844c8c97323c4b146499c4e258a323ca2712c5180e30189628c8b2d6c4b1464392f2258a320c73f12c518fe4e189628c7b272c4b146378c5a23a2315cb9112c518765aa89628c3318b449b4615930a258a305c66d12c5181e32689628c0b1bfc4b14601958a258a150c62d054117ee5fe89628beb217c4b145e59c16258a2dfcd9912c516c66fb8962853f18b414f459b8c5a2f122c3c62d1a2115d644c89628adf35844b145679b1a258a2b1cbdb12c5153e60589628a9b33d44b1454b9b12258a29fcd1912c514de3168dac8a67366c4b1452f96c6258a28ecc9112c5146e55b896289ff2e4c4b144f7929a258a271c90d12c5138652f896289b72d644b144d796ca258a267cb8912c508361068962898f1bd44b144b58c82258a252c6fd12c5126637c8962890718b434344818c7e258a23bc66712c511ce31688ba88d719cc4b142138c5a084a108c62d0421112e31687008893191c4b144398c92258a217c6f312c510b62fd8962883718b4217440d8c5a1c1a205c62d08590fbe332896287bb19ac4b143d9944a258a1e5c3b70f6a1f7a1e3c33f13e50ece0198bb2873b051c5cc4367808203641b38a5515610e663d483bd0fc10e5e3278aff12850dfe29088aa83cb0794314437d870a334a1b7c06706f90db61a18d3086d72ac40818a54825b0dec3b9812c86cf14cc5b5436587f20fcc16d83b486b70cd449643598f5e0dec3e3434784ca0d1c1bf894a85d70de41ab819b031a0ed4175435787e60fe417383b486a30d0413d434f95022d3a19cc76f0cea30a2195c341144504a60948bee85d70b4c1f842e58bea07bc125883a85b30fe46f183f285af246403480530d2a2832164c0ed00290b1e3b386a90cba183a068c81f03ee0342162c55d162d0b0e00d848308390afe1c38acc81ab132406a850c84ef1d9c13b84f0857b0fe41f881a10769098e13187d70e8e22da15aca0112b5011e6d7804685670d043ca8c990206035c55683f6852719ac3798e0a850710842b5427b8cfe29e213bc6b304ed09be4ec861484d7219c434885d113e146a133c4c1097e32d44ec89a884c730e43eb425f870a30c212ec7a90eda1f1a12bc7b1194d08fe4b3836b125508f635a827108e6184a119c6e703ea18ea117c2c5044907162f881f7038908a60c085d2842b17c4200876b0cc212d45674187805e061c07b42078cb6281c5a0822281731db433a80b9150d081627f842a83d30bb462c82fc80271984632876b11a227946c78bff0142004a0f0c0a91791077e25c80cd028a209c41489f513ca0c3439b8c0c83bb196c69241d98f4238320e2c84110d60c320b6c16d06b106de03d806509560b920bfc6c10a562ee421641778c7a05120b5cc4504b105963da8357054a1f7a0b0c5a709f9057e3a78755076636ea028c37b174d00de0288036828f1b844c74145814e20c20a1c34f0546097a09dc52b085504e623184670db504b63d787c68257118c23386dc8253295c179411b85761f52085c9f913ea1b9432c81f7141d03ce0ff81d881cb0e44475409582c6038a030c1a315622972024c0610dd9009e25286c70e5900564998027002a039402480f312aa025419c8cdb03b902563d483d712a60bb41c887f712be162c14986d3012903ce3b687a906fe1ce438187c70d860e7a072c015004e01243b687cf12ca039436682d914d629946e9872708f6071205ec8bd11ca340a013c0271265029619c8673040e2c4c3af8648813319144b14051867228da01bc52b0ee2042c0a5878d085a19f436040159266012400a833919b607743b88d3d12c90086103866e802b24cc00a8027006e00840248be712a602644a4895d00a201563fb868880a329ec34282bf02fe1db43d48a7b0296193c33e895912c6258428f85f100a2015433b4037804e0054495894912a60264024803712ca0db40728a7b0a7210ac28980bd02fe1f3c3d4895d0f0603344ac896101e6209c42b8877118e233c41880f7013a029404f8025005e046c1ef82af056604a44b186f31576192c3938e150e561f740f6869f08d212342d183070a922b0c2e9886907f615d409d889f103a13f427c8a3308721cd46364129813e029406687830be2194c2108d6b03da07e411f88050ffe072447888030b5213f434c88bd0dda0584353868d027209ba08dc38f072e0e647008a63102e168c4b187fb03f22f5a079c959019a10ac4fa88b301e6015418386f31bfd03ce3c1838f1c02298c2d18d7712c503963408964817b1db433e8a7b12ca02e64cc87cf0d8a01646e9875c81331db4073810b009214ac53d867d1afe1b02013c02701231fcc4b3402792ce1fd401b40219256005600a802112661db419c8d3d0002256c66d81e0804324cc00a804906721dc44f9844b002a012419c82c0802b252400080270f9e008400a89528043))))) (q (q (q (ReplayFast.packedGroup 6 0x32b411b8309018a07bc3fd42558156102412a86b686b31db41ac47d5810a01a23e8c1d517ed08be23b881a805b00b411747cb8a8629823cbc7750b161f0a0bcc7b316ea05e23b9c5b71846142222dc67f0f2d083622d80690eb6083418e46bf8fbe12b45b641c18de231a42dd83b4833b0674034414381361afc271861d0c0e1f140e081428e4b188423c8724832b06542dc85ea80930934024421f843e2d0450344558d0a36ca08fc4830c09047608e811f13b90a362db8508850b0fe4146828500ea29ca1dac2cd0e510ac60ca81a700d10a2625685ea83a307dc01982e503ba072c0e882b1192906de22a845d036e0a220b6c3dd0f1a1d3c3aa833f066a0d0438d84a7028217ac2f6855113062dec2e383b507d205b237ac379033e0fd235ac32305f208422f0cb9d0961160625685e10db10d6e1c1835a89ef07dc176832d05ca28ec18444c7833e16042f4436586ee0d941f881a7076911fe5188c230855105603186f4869301f42f54141834e0654263409f813e0502123cbf317a9079e3d88900823326642c586d30bc616d423440298842124c44a889f1a3a13ec27e8029098216a44f7409b960601fc05d87cb12b62c0c03f895701360e147108cef15c62c0c54489650fd6163a04dc7af12aa2c0c03f8cef013607243d687ab0eb61d5c3b9800308d2079c4ac8957129224cc601892b02323644588878d185211fc23c83270682144c4a987c9124e0fa401980a70e5a2f2c4b280cd0fd6309208cc07f12ae2564327867508ee259415d8119124e0d043c88ce50a850466372877900fe255c07380330232254c19a82470fd61a6a123c95d145e10840f6863b168208820f3ccef0eae1ad20e3c40d0e5106ee0dd82108007000c00381e682330bb41d281f7065a2f7204dcb0300fe026c05dc6ab12ad026e3d78955160601fc3e587ad0f561e643ac875b0eae1dcc0e3895b183611a44ab8933180618a431184f712560fec207847f082a193c33a895915c61f244b2894906c20aec04d834102321e4204dc953126607dc176892701762a9c0ee809b1091071e581807f0f961eb43d587570ee6256c60d846912ae24cc60186290c4619d433d8477066a32ec49583fb0c9e25944ac81198fd6144c2a1869b124e257401980a70972108421f888d111e27e44f28e3b0529026e43689f50f9a0e9410480c306960d240f68119048e071c04d80088f971f2c581867519ca1f423e5c7ab0f5a2afc3e547d18ee6162c3448ac08f971d5c6268d908ac312a422b455b8ab2156a2afc55f0ac21d8a3e0c4a9034e17aa3dec5510ab2139a3dcc4c3163d1e9625085890bc502062f380810bc51e5e253872c8ef7333c3a38c1e8b8b33fc27585c50b151dde2c587c6898f01a455684c70e550f163b383c484cf1d9c13341e9865a07a2353c77f13c113fe3bf8a48838b1e040e243ef8f0234aa1d9c3ef09fd098e3bf826286530ca451e433d86521a9a172c65b0765073e0e782e483bf1e0c0ef40bd8efe02f207fc33d01fd1a3e293868e86a71dfc1a942338cb208ca0b0c77b02c1061e293818686df0f341b742958ef20a521b3c33517790b2607382c886630ccc1b342d986620b62030c06500c117262c58906835717240d5459f8b92167a2cec5c90b39151e2e485468963172425844af8b9212ba2e2c5c90b89170e2e485c28bd717ac4af45e98bd2257a2f3c5e712bd178e2f1895e8bdb17b44af41a38346257a0d3c1a712bd063e0c7895e8327064c4af4195832a257a2d9c5b312bd16062c0895e8aff15fc4af457d8afa257a0d2c1a512bd17662ec895e8a5314a44af452d8a5a257a2f0c5e112bd128e251895e895b12b44af45db8bb6257a254c4a912bd129e253895e8baf175c4af45b98b72257a2ddc5bb12bd16d62da895e8b6f16dc4af44a18942257a2c4c58912bd16462c8895e8b1f163c4af449b8936257a2c6c58d12bd06660cc895e833b06744af45938b26257a2eac5d512bd162e2c5895e8a87150c4af419f833e257a3aec06700c6238239dcb8b1c2e063238dcc710a622fb43a887530e7519061ee871b1c361e52302c4b50639158e361864082771dc42b1813b0f1915be302856e857b0ddc15e464b885a11dc6f9864a8e9b147c68e473f885e0f743a8874f089216c43ef854b0f2a0c4c1e8473b953219ce28e80070aad03fe558820301fe2952316cdd1069d09f617d827c86d317c435983690f4215ec33988ab1c1a2a943df862d11ba102448d8cc30496073c0dc4673922627941b9857b0ce51cc628487e3081610ba397caad0ae913fe37e842d09fe188c31ec29b11b5008619b80210c7a0104215471b8cda1d441ed47078ede151452047058f7a134a380c84b11a213c237fc47f08f6117a37ec3ef085a19aa37cc42f0fbd1bd606b80468de712e43a689b08ddb0cb46fc46e7865a0bb454a8c968dc715ec13b42c9842e0b22370c1d317dd05f607c80f502fa2caa36ec7df0fba1c9c53b8173153a0a745b683d082c703840b7816307e91b665b883f68da71dcc35f8a648da31dcc67946c595021f8235ac40f0cf636422a6c33f0a991aae19f8d308d4f07dc56a8a3b1bb11a6e593895e8d2b10843bf8b67045a2c12131c7a3074e1bac131468f805e293a345c8b313f2221215ec365057a064448c42698ede2c820dfc005000e06fa111c22304d2) (q (ReplayFast.packedGroup 6 0x1dfc2f88085058600fc4ac85170ca6108402f8019021a030c27d869511721a7c42e88d48033007419b809d01fa00645af8a5b001207b413e405f834600ec042811700be05342f64061803e0cdc2a1861f0121010603f8969003e28ac3aa80b48073007c19b87ca8047035c0698337007603ca00fca03003e035c19b80610072008c18c80d880470db4030803900fe25a400f80d701860cdc0208de1048211ac69180228083258400e895b0a2a13cc19b841b0efe01d44ac842116ce010445c896510ba352c6d34041880217c432887f10926010203ac3370a8a1a1405f845d148e33f2030c01f01a600240ff833701ae01fc4b482f9145600ec06c4023803e034c19b8ae10012008c0818197134a2df2011c95b003e035c19b8039022e008c01c801d0a2a02cc19b8ac71b4e386c2a28d3f12c2259405289590802194c3f884930efe17c4210804192ce342436f825080470cdc01c811712b6007c06181ed1bc200743bf85150a8a25642108b67117221745038c4a803f0cdc020831b0646080c00f892b031602b4057401f803a010431584f308360cdc18d80a312b614542b980b70076007c057806100ea0c7c3aa82fb001204144f9810712b22594011849303c6044205bc0b7003f02740518135003a010431584f308360cdc19181ed06360c7c3af82fb003e00245bb8039020a256c4ac826916be258205bc337008229f40578bab02b902be19b831b021a00e405740a380820cdc18d80a3015f002417d831e80c300ec030810c81470cdc01c80b68117028c59a4041866e01040ff815d16da03fc057895b0ae6007401d8de109e6106c082895901161454685896506da124c088c7e912c1041e3fa8967179a1ea4533836d082d04162a28b370e0e1a146ef8112815f0cdc02081ff02ba2db401d80af001202de05b8104815f0cdc0ae8b6d007602bc082c53d022501060208337020a09f40044105866e296a020c337007201041e780d99b4e3602020c33713f602cc69f401d92ba14d419b895d01b2296c00e804101aa0022020c95d066e064456b8de1151e102a00ec95d003a2c043a98686803b04140208a51066e25740c88111020e00746bf8244832304144ae80d9066e0c5c4fd8cb2808304144ae80d9066e04546d78041007632cc56b82031bc201a40b9840b1745053e01d81a3022904164ae833715de1d5429a8d1f01b20cdc577862b0ec2102c58040ff925602b454640f3976e03cc00440b58a86391a02fc05f0bd902ce05a8959016606bc19b804106621a1469387070a8a106c52340b5866e02d406c8a5503222ac428d40b581fe034c05981db066e03fc06b80b506d604140a781af16de0d9c31b85430a7a144c06180b303922574115823508422d9c11680ea829f2dbc6d3831907ed03ae2f8865301d502d60a780b503422dc45be8755197508ae4dc87eb1369053e059803b04722dc405fc3b10eaa2df205ac14f046202cc19b8117013a03fc06b8b6f039206bc0738a6106ce02fc05a8a4d045626ac6f8899e84571fac11585a7134d02fe059801d01fe034c50180be84630cdc59f414f866e045c07f80d716de0b541de831904861a04059801d013a03fc06981af066e039c58e8a610f220b6405f876d029e179c2d1822b1356267c1b889b88457258411587e5134e0dc44cd422b92520dc44ce40ff866e29545588191022a064429e80ff0a8506460598337045600ec5b8832281ff02cc52a8ab103220cdc0d7810d013a03fc17183390d02256c685824303da08c44d58b5f137108c64ae8b5f0fce26da07fc0b3003a29545588191066e296c056823103da03fa11accf1133d08c619082fb017d06461de8367046a326207fc969035e10c404e83d712ba1fac05d82ce816706bc19b80b301fe0da40f681ff05ee08ec08a810d013a08c41b183e30c0202b44cb892f0a8634cc0c889a30a062372300c33705ee03fc11d851b8a6a04521f1c545115d0d8e19b823b05c61a04122423181fe0bdc19b823b022a08c42a142cf9322266c5af89b484632a3c16782f706d207b407f82d9035e0cdc699823116e20f8c01d8a6f048a027434082b506c626d2118c23105ef0da410182f686d303fc16c83370db22dbc1f18d9c85ef035c18c887300d10b3e27980b3035e28046998a8f14161fac4cf89951372124c3f887e9138a15cc526893081ff0b3c07f42d5866e0b541fb40b3816628ac1de887285ab276c5b7423b80762dc40598b7c846302cc19b831e8323269c4d58dcb134502ce19b851b016608ec07f831707ed007e00f8cb281672dbc0c8851b066e035c086809d13b6367c11887550ebe32cc05b80b3003e189c53a85131b3e08c40f682d505c60bdc0d7833712ca25544b0894912b624ac32883691b89146e17d82f9199906be32281af0c8a0cdc300803b047218fc28d460188d6180236cc337047603fc01d86d88327068c0c980688eef1dd43bb44a9895201a2402c1a3095217aa401c4a90bd917263d785c90eea1f1a3fec4c1019e13e2167c2cf156110564a787c486670e1c495429b86662dc40d2854307ee10543c880690eaa0a6c18e47ef834a0fda3f6c3411562064425285bf077e1d3c3d987e315da170a16dc36107f20fcc54083b705b637944aa47e9897210846674423865a074c2788b0705c9102606680c910062cac4448422846f) (ReplayFast.packedGroup 6 0x2364b28959066a187c4b3808d18e632ec3a780dd061e25941de87f10e4103764b2808d0d0a0cd430f867b19761dc43a7875508360f4c4b483bd14b2317c3f0831d055205c403482110896001c002846508ce038c20e85c3140a1582046c3350f2900866da800112ae0cd43b78961179a1db43a9874f0eaa10c4292802b08161dcc284850d0f2a25a42dc85b301ba120c3cd8aad006a0fdc18e80410bb60a84154835f0e52353c010403588020cd43b6877107722dc415884ad07f217b41b08565006a22ac1ad869f0b42071a043c38f124e00cc6da85250ede2584330840108622f343a9876506060cb43be808d0be2102c139821512ba07540a885570a1a021c061825910c627944688110811b0e3c493876f12c236d45e687510eca0f7407c8151011a0aac153844882a31e240158c2281f30cb401985250cc21004218895d085612e40668439191607b405480a1060e218c4f288d109a615e41e2408d86060e3c01985250cc2085c20087530eca035420f8855011a01ac0a8806881ab1d4c3a88672811b223444789f513ca23446328113179e13643a4808d022101de015833f1266090c4958341124e0cd44a987870f120c9c5e68db50ede25843f8896508621db43b8874f0eaa1d446e8818d01aa0f8454083c107ca03e41ed842f0cd610ac538872b1c2a083c2ce807701ff06fc0ab40f98e7624cc493803312a610c4205842304e6084c10a894912ba072416f817905ae096c23440d58df23274211894880572f343f8896508621dc43a78751005624cc06b8681015606cc2a385b101f2254c1de896e805702ac015892701aa03fc495402b836624cc5e68db50ede25843f889650a4215c43a78dd10c822ac416d802b05ba25240e982770e863302015c76f12c219845e68db50fe22594290857108021d941b381d907ee254c495838f076e00ac4aa87a105da0fbc56a886313ca234412a811283672f343f8896508621d3c3a882e301ae1a0405585b11ba211cc4398dc081ff2f343f8896508621dc43a787550ea2039c07f893305c6035c34080ab19f6151c2d880f912a503fe5e68db50ede25843f8896505d625543d085210ae21d3c33080ab1ba207640c682dd155a0b6c4a482770a9503563b789611b6a00ac60e40ab9b922f3201ac94901fe3832015cbcd1b92085c5e68db50ede25843f889650a4215c420087550eca09144938641006a1e1429a895d0056254c1de82b2806b10c45e68db50ede25843f889650eaa085c12289270c82102c3a78dd115620b6c33085210ae210043a98765043a02740558117004a09a445684d30e8612e41bf895d0d4a1ac406a834f045600d40d9800884d310c420585f10cc2100442289ed10aa110c5828c930842123434f894912ba0b74134421d8e9e36d43b789610fe225946e8875501ae24cc1218245124e2ac429085710862102c20086530be21d4c26a88ad108a27b458280eb19261a7c10c821d12922d7c22182dd12ba1234134c3f7139a1422122c521006630740c080a714d22a9c4588c5f101e321a121c76f12c236d41938341183a249a07cc76f12c236d43a789270a261e2461185310ae2256432987f112ca37441a782e7048203b40ec892b0302029c53488b1115a203c4f680f901d6009450841d98e9e37443b789611b6a04d4175818d0d2e255416d81d918f909061818933154e108c60e8949141224aa07dc933124e1da46ee895b01f614ac5fc895884770cfc6e1416f87e60fe41ea816f053a01a211cc33f0bbd028e21086510be2100405187e8846b12dc146423188420d4c27e84bf019628ca116c529142908ae26984bd097627720aec6f102ba31a210dc54b085e1c9c55686dc840717d44a9419d8992079a0c7c18f033902c6058895a83ff1eac36840b181620e1c4ab40b181620554672890882ab1dd42cc81b08163255c09a819f0eee17243ac87ab0f5a11a42cc87c90eea337c47c84890bd202c4162815483c71f743ef83c10b85076e1e087e0835f14b42db87210f822a020cbc58909cd064615885e70bda16ec254418b900a2a7206cc52901b105763ef81730b85053e3ba87770f921d643d5846f09cd05362db842a82771e743cf889c82271d1c25e811193520f12086c19f07f1041e0fb8a1e820b2dbc02041038cb22aba07fc3611bca375a07eca370a56130c19a89be81e719b41ee813b0add03be2b980a705c103660cf858d1a0a1ee423c85ec81af0cfc59f40d3842e13cc21882731c5a1a2432440cf866a0ef45de8d39155a16ec6f440bf89861dca05bcc6b15e6168c3ee86df1a1218cc2e58d46816b0ef43f087e30eb61ec422582a9063902be10d88548057196c21081f70f0612e426988a7115a22cc4fc868b108a2d5c31c80cf087610fc2fc85f7091e00ac4ee40ad8b061eb42628670814b162c33840a3919a307a042c1eb07dd01d66f7897e80c30ef452c87e300bf1ecc2e1404185620fda01fc467089500ee21086e50fae2494491889f10ba13d43a3829480731a744bd84ea804704ac2e3402187ee0fc40cf838c803f1e84077401d89021f7200cc01d066e007c01c89611406256c020803b03460064010814f022e008c04e81ed1bc211545af89588043007c2a14019803e01040d1803b00c600e4501807f12d200744ad84b912c213cc19b806112ca008416884ad0836))) (q (q (ReplayFast.packedGroup 6 0x241424386cd1c222554532892b05da03942b2802d0ad6218c4348af1030610dc21a88cb12b636fc2e9413b8862102c424884b13ea234412c80eb018628844ad410183ee0a0c1768955090e252415b81d3043d037603f89570682187a036c06d00f3255c1a0879080db37741c7895312c2001421883d700fe25a43f989650cca35b43c8878d081624cc02d81f70fea01b44a4802d00ba12b454e89550f420bb414183ef046a257202ec5e3004a16ec3ed85b508d21b3c1da402d80ba00b2036c2b70a81017638e84a10bae1f7463489d2805b009401685bb0aa21f6c1668b9d08d100b6218840b071e17ac08081a30a1e2a744ae895505da0a0a012c6bd038100164ac80050caa00b44ac8957000a2a2c4b2809100ba00b44ab807f000a0094723892712b225a4545896500da0f345b6807914ca097436189e70fee063c4014079805a255c000895b12b2001454589650fee162a036c05d005a255c03f8b03000a009472389270002256c4ac89691516259412886930fee1e5a02ec02d12ae01fc5818005004a391c493800112b625644b48a8b027601742258067198a0aac3f0806d035211a42ca8a651a0a13a423e85c308262d1c2f6406d8ab215442de8cff0d3a32cc60a832480bb00b44ab807f160600140128e47124e00044ad89590f1a1e444b48a8b12ca09443ee8b6d079e0c5402e806d01ba11a2036ca670b2a127c682841280bb114c2288079089a1ef451084690b8616542f6402592b200b44ab807f12d2001409d89331516259432c84ef12a6016c0af896716062bac4b0806d12aa2c34176839101ca009419e856b10ce07240e9841f10ba25245df86df04a21f744ef817300d20a7415180dd188e1f1453282870712017422b87f70bad03763fb85b480db2564016895700fe25a40028a8b12ca057c4b38aeb12c204ec30f83451606254c49981f700b613bc0b280dd0dbe2efc3fb88e500da16d4429811b1292368c39c870316f1037612887dd071e2f7c4a48da30e720d1c38186c301b9059634f86ad1c95057e0168bae82771a1416486170f250016016895712b22f34002867f021100160168957179a1fd400240dd8aa211a2002c02d12ae2f34002810880db062c3f040058e9e00b44ab807f12d2256425380050dee1cac14e87de800b2564253802d12ae36d400089270f2a0cec54787710ede01fc4b481930bd617b42db85bb0b6a281437f845d082611a420d8d130ace0014107402d92b200b433f878d0e9e01b406e89691ba206cc0c885bb0b6a260c03440dd894e2bac4b0867f0f1a03742ee833512a6035c499832706a21f3c09d81b7083e301447289f910d637e44aa815f119e13c44a4415f894e19fc16e845b0e561a4c206837702bd04ee3e784a70cfe1e346da85dd066a254c1938351124e035c38d816d028225744aa85eb05da0e94145406d92b200b457589610cfe1e346da874f01ba37742ee833512a6035c499832706a2249c046895d0e3637246e8834f05ce12ac396872b0d3e1a4c36f89fd177e252447282df10d611a42de806d0fc2030c0e3408d864e033425c87e702ee25a44958dd10e7625543d082ed038a1be41f2857480f732b4621402d92b200b45758960807b07dc3c0830d04b20bbc1d583ad188635946a9402d807a0cfc499896500f61964046895303ee0d0449383270be200b44b38bcd027625a458181491292046c65788490e6e33620a4c38506fa1c0c3e3859b08d104ee0fb82cb11ca21ac4298df9023625544a48da30f5e0d641be8a9708d21fac2bf402d92ca00f419f893300f60c9c04689530ece32bc4a486a90be219643c08341124e04ec6da895b005a2344489860f07f606844aa837712ca1aa43b3830f02d60edc3f087df02ca0a943b082ff06aa052421441a192261eec3d082ed107e12dc27385650f7e1fc42c6823e82d71eec3ac87990f6a1ec427389550aca161411f87be805b17c432c81f70f02218c46e884b035a0b2c4e4802d0fa205ac4b4413b92ca00f419f893300f60c9c04689530ece32bc2f8865903ee1e041a0892712b206843f2813b12d2218c46e884b035a272401687d102d705ac20487b503d225520d0c7e5034225a209dc9130d521d9c3dd87e512d204ec3cc87b50f621ecc3df895508d21fc411f849b033e16442f6413b8276148c28c81af12b905ae2f8865903ee1e0443188dd10962efc4e4802d0fa21b7c204816a838f0e3c12c41a1929215942b8857b032224ac63e806500ce067c5c2413b8ece196435485f111a2183c2038c4118ca244c4f28caf07ae2fd43ff887102761fc43df81af12ba033425c844f038a0bb41ba407b807a0cfc4998341124e02344a9896512b231cc06e81a112d21e3438d8e2d0eca1d3c6da895d12c216fc28c84b90f06033432f87f1032215940d985a30b76175c43a8069117a22d4035886b13ca31942278bf509a624ac0f483fb12aa117c1db807b0de906ce3e086c4834331cc0c280dd979a1e32021c927008621d44ad403d811a254c4ac879518e606cc4ae87910f2a19ec4b086851266193c4b287650eaa1d3c5e68db50d521f9425c8969007a25541db816501ba1f7a01ec5f103ee1e043d082ed107e218c46e8db7194a1b7c49387df071e2a0418881a1007a341a0d9c95912ca38c43a78bcd0fca25a43f881ae81bb0ddc36f89fd1291) (ReplayFast.packedGroup 6 0x1c24007895700fe25a45818011124e0004164895b12661a24056858b058202943cb878d068a130c241895d0856147c025846914ce11f436b84e90bda252404e817503a62c2a025c61d0626181a008c5430019003e32e8609179a259c00785130a86308c344892712ba256c53a84b9080200442b285930afe163c269892b151211a445680a7171e0df44f6870d0c2625242a681d312650046007868912b6308c4ae84b90c1229d42a189270a262f344b380111a1a1c34456854d13da24cc3708bf11291004604e80a712560e1c0cf81570f8e1f242448a88801f0f5c3048bcd12ce003465d892712a600442c5835912aa012c007806d1265012e2c5838515c61b5c5448776801f0cb401982ed0b16133432e86090e122524058814f0d5a0aec0e9892b06c22e34424884b13ea21b40e7885911a22a5411e804b04da09c429d8613049a003c1fd811d1656139c27481e9096e027440c40118c1200344938bcd1976259c4ad804f00f209743e387c912d22a2400886d712662a9c059894880f3259c4ad8609001a249c5e68cbb070a252403c8933154e02ce01982bb1c0501e64b3806d867e187a027c609001a249c2928401179a259c2b285930afe163c4958a8908d2029c5c7837d09aa252445689ed160a1b840a58932806b179c2f1808107d6337c259402d92920e144aa894b0f5e15fc2c7837d08d1006615782bb07ea0ddc4a4401180fe255c19f8790801b0034723802d12ae01b4006802d12ae0064499807f12d20cec3ca864f12c200146da8401179a1d4c3b28431006a102c2f884831602013c4ae89550efe12e428b84211aea1e8435384ff18d6242c00888a7119e044201ac33b0f2a2f341ee8108805b003419d87950e9e1d540028431016600ac0d2802d077a2964067811e805b00340028431067600ac059829b0f2a193c6da8bcd0ea625844b4879b005a102c2418b0105ce25743f78517006900b65e6833b0f2a00761ee8184801b2584002843112a600b43b2874f0ea62f346da840100f2255c1a0802b034a1e5432780dd12ca1aa4080846b1266046c09d8955001a219446986130dc2252400e896915a6011c0618d9504321f3200ec7950c9e001420082db0b7e045c455851712ba1dcc2db801c822f15942bd85e7125616ec48c8a08801b1aa40d28401122e1f944b482db0b7e1efc2b285690af2179c2f685a30b6e16ec246895d00d2145c03e800d08c2045a09dc93312ca1aa40d282bd12921b844698917061e0edc16d85bf07ee1efc17480830aca17b208dc4010e821d0c3cd87a1058e25a44aa88d7076e2034390895d0a2e1c12080c96112ca1aa40d283410862102c2418b05119e234c48b81010f361e844b48955076e1f841fb85bb16dd04063c085f10d520d04080895505da23fc25c895d0ee60c3a080c2bd025e25244958373148503764a9807912ae0d04002802b0f2a06946da8401179a1d4c3b280d707ba24cc06e804f057a0d5c175896912920d84495879b0dc503764a9879507ba035c49981f70f0217c400284310816193c20089550f420bb4042895d0ee614344b480c302de0e946ca836110c6219c43788d1107e0bd442e8aa90c1e03ac35b84bb177e1a340da86b113b902163c086f280f300146da8bcd0ea61d9421883d700fe25a4036807912aa1e8417683910fe6259406e840b0ee6257425c8517010a37ec49940dd8e9e1d441ee86f90e7e0a9c335407980da001403f89691b6a10045e6804f021100363c186a90cba229c45688b3108a27b43fe8443058e184c00685f2809f36d43a787510eca001421880790b4616dc2dd895d0856013c25c851707b612b40d183530bda22d42b28d4480f31d3c3f083c9153a064c144406d8fea2f32016c02d12a62584002843100da199403c89690f1a35b43c88933064e0d044ab80dd12ce377408089550f420bb41c883ef050612dc4ae87310fea16da080c9670f6a1f7c3f086df0e3a1bdc3788bbf11c6227c3fa85a30e42064c2da895d0bda11a4579858912b503763c8832712d235b4499878d000a2584332865304a22c0c36f87190de22efc3e28a6511ca1554435846901ca16544aa895b14ea368c200832880db01b403cc07f00f101b60028965005a039c218878d0f220d0430b8957090602444b4861d0f220d044ab8251160612943f087f7032616ec2da806908d2128c2c785ec805b254c0738961000a10c41c7806d12ce03744b4878d1606187c32783270682185c4ab8933005a259424184ef020209943fb813b14ca097408d89df0716066422c85ec823725944b086ad03a609941c783c9153a064c04085ed0b6e128c4ae842b0db61e0c30381ed0236212442589f511a20a0418487370c2104ee35681d304ca164c2c7857f0b1624ac5f3846912b6126437087dd11b2235c2db888110b620344ae83df04e204f4179410192ca255c3fb8949000a10c408089df0276057c2c7841082bf12cc23485b50afe178a09dc6c30932138c3ee82a30b760f42080c9491b46158c38187c70afe11a2016c0e70c3e185c499834112ae0c9c1c78953000a10c4332810103a6252448284870d9a0d84708895513be299449580e5005a219c4fa818310ba21dc1ef8bbf055e1b7c2f08728820300141c7864f0c3e0c9c1a0895701ce185c499866502022574218840b02762b3c56882b71292)) (q (ReplayFast.packedGroup 6 0x14c4b085130a7a14d42a1895b12ba15c403b840109721dfc2108cc109a627cc45388ad126627e442280af1469017600a8acb1bba007c4ac802712ae014c4b083bd076e254c4aa87a105da017449385350a860ad44ae8077010a27cc499405d804e255c1de8953003e256400a805300ba36d44ad89f30a562fe4499405d804e255c1de8953076e255417687a115020b9c1df838f002a2b2c6ee801f12b2014c4b0851300ba25740a88c2313e6090202ec5f1097207ac66e401f802a2b2c4b0802712ae014c2f885130a7214c413d867f0d4228c44ad8a7512ba249c6e1874f179a12e46e8805d1b8212ac396872b003e1f841c783bd076e254c4aa87a105da018c66e81691265018e10b8aa707dd007e34f806312ba1f6c2e183f707e204ac0cd836106ee24ac00f895480bb00543508bcd0e9e2b2c29c8a750cfe009c4ab805312c20b741738aad05c6252454089330d661f843ef81710dbe32644fe895280a719b41ee87510e9e37442a5872f0b61009e00a8053004e2562029c53904f6014a013c0151596258402e89270002256c34487f5009100560138957002a249c02ec0a50fea150a00ac02712ae0c9c000801512b601643fa868880a7256c0008926804f1e241e38341066a24cc49389530166014c4b0805d004e10bc1d98a711c11009e3c483c712660d04493833512a602cc02c805d0a56256c2b8876900a6258460089590f160c9c28985870f0207dc013808d0d8e1ae403689d508d225542de8a4a811b0fec0fb878112b200cc4ad808d12aa0bb405b862d0eae1d64311839b03921c9417287d9109214444fa8b82816f1e0432d82e714ee1cb436f848d185a110c3a38107111902363da83b70796385c3f086f1069e16f459e8468804f2ad404689550f6a0edc70b87e1069e16f4173802708d1023655a81f70f02196c176806d0c4218942f7875703920b9466c884880db0bb43d0869f0d8e1b242348de50f6616f43df87e112220e3c664405d866a254c1a089270f120f1c499895d00ba14e407480f280bb0d04493833512a6257406687830f120f1c49980b300a6258402c878b064e144c4ad85470ed215c425c817712561cec4aa87a105da01742c381f7061a218c434886f13ca20fc417889f1702134c5fa85ef0bf223bc02180a907f620043ff85a50b52188441a83a3024a1b246f2834a80bb14bc21786fd088a111c395863d0d05014e1a0892700b20cd44a98327042e1d9c02989590a7214c44ad895d0972033404681770eae1e643da87b10f6624ac4aa846905da12740e2842f0c16133c2fd848509120b4c1f483ed01fe083a029c3410f161e2410b843100a610bc079856f0a8e08145388c690fc611a41f28e1480a70d04493803300b20cd44a9832704e6108c4ae89490a560b744ad8215183a07244958c7d000e1ec43d9804f95be11a2003c73b1ba206341a7806300a60b5c00381bf0265009649380250f121a243c58a31184611fc027895b12b225742b78933000209cc4ab833512a500961938927004a24cc00a80d712ad0096002843100ba0c9c49380250002255c19a89530846015c16e894880bb1994217853f0e9e05343ee4057866a254c0028431124e102c139895d0ee616dc3ac84c90fc2143c1f08162804b00140198661086236d44ad878d0cca17c420580bf12ba147c13984210efe254c65d895700da252401287b10f6611a425087a50d9e16ec3ec83b4804b02dc01280b908d2162425087a500ba16ec3ef86df0dee18cc03488e300ae225458d848a817316d42be808116da1f82012c6f10d7e009205bc7190fba16d46a7406d8e02361a02cc9670f520164304806d016e256c3448d3b0f2e02b41ca40b792ce016403687a9179a0c9c000895704be0cd44a4895303a602cc002866500660852059c2171462308c23f895912ba09cc149406d92ce0c9c0248959000a14e4298895b12ba00044ab8533066a254c0fb81df00d901663d4870912c2253c33a8a870172334402c895b0002255c1f083e9070e1f842aa872d0baa11ec2cf40a5979a0294499834313e5029638489670f5202944ab80b312c2253c33a8a87159602e4668821b0dba150c2a28535064e0cec4ad83610dbe25644ae89530daa196c21081f70c762394471888110d6227c0728af312aa168c6d183811c020adc495818307bd02ce10b8609001a004428985450a7a14d470d895912b629d44ae80b307ba15bc32040b38972100433085f108421dfc05b40a592ce1ea45e683511402374412f81fd068225644ad8ab11292257456586031c1e145c25c896100220e1c0e9892b0ae63302024c9670f522f34293804f126600cc024895b0002255c12f894903a6004c4478855083e0a4c03cc0eb11ae2034534806d92560e1c060404f878e012e16489568093039c4b387a9179a10c4304821701e6102c02489570096013c2ca8b488097085c07987a90f9e10c40568dd30a5625741398953123e30a2024cbcd042e03cc2f88431081600cc330852701ce1c244b387a90f9e18240c482750096013c05685831ba614ac0d8869f0d9a25741b0894904e61dfc21082b71b0e074c424884b10a22134113820713f2216444a887b019607d4319826d0d1e0f7c02483ae809f11a4378815d0fbe14ac51b884702fd012e03f89690b2a29943658d80801f18245e689670862) (ReplayFast.packedGroup 6 0x1c4b2832d019a0bb40e28caf0f321e844a48967179a0522013c00107962554499877f01ce001c4b2876f0cf61e3c6f9832712a603340fb82ed061a21a444f80430fe2168c45f89668007000400389650006009c4b086ab1266012e15d894914da379a01bc1f70f0227d44fc8a17141e17e459540298d56012a013c003000201dc0038965004e15344998033057625240148499005e256c3f889670f520e143e38703073d00be4a487f101de259c4958c7d0f5211d467487c68053001c4b28003000201dc013854d12660aec4a48033005214ac538895b0fe203bc4b3892b0f520df423a84688053001c4b28003000201dc2a689330576252401982af0862144c4ae842b0bca1e2c017803712a62a9c0668029071e0efc1db8a0912aa24ac1768181168900a63f1805f0fbd009e00389650cba000c15785130be2009c4ad852b12ba10843bf802911c61c44319403f871e0edc6ea830a806f0f043f1816707ed00be1b38bab00c100a64ae84210002039c0038965112a2f54499833f01da00a44a9836f016a0d9c5d58061007e170a014c421112a1a3c3bf8d6b019a07e40fd8028804f000403b800712ca1fc4029896711ae1ea40a4880d129229a415d892b12660e1c11c4003800201dc0038965092610c428980e7000624cc355854d01da258432885f1005e1fc44b387a900b22e3c4ad8a750a8e1c5c2008b050dbe307c46780270fbe0f2c318862f13ea254c1c782ad12a900be00086ab12c201dc2a685f1000e2594328849301ce23cc47a88f7116627e4468889100a6256c01b895d1a3a10843bf8a07005e09e40a38633052e0ffc6a0823080a71fc458289670f522e3a001c00712ca124c28986630066000c4b0805d11ee014c4488d1d08862574200852b12b5017600189610066001c4b28663000201dc24985130fe2259c3d48b8f00b2256c07784011256110c1c3888f0f8e279446887a680b314ac3e787a9171e1c5c36f81e308c6119c2c18dd30db60e1412e405380062584019800712ca198c00080770926144c47e88f710a62244221840112b614ac029805512ce01642c1859503c6126423440598066085c532825d070a252409c81d3171a08841938aa703da0ef41cc832302e2170a02ac0071bb5014e003896500931ea46f340038066001c4b28663042e124c2898001000623dc4488bd50886107c1fd80490097192c3414049800e259400188f711222f54000807708422574295895b0092012c6f3404f842e0e3c1de83b712a62a9c47589548097259447b889117aa10844ae87a914da25240258c1b0cd216f41df87e080971ea447e8853101e23cc43689f5042e28a40288361070e255449586e715ce254c19386188007001c4b28663042e000403b84930862144c073800312b6012436f87170fe21a7c4b38a2914ca1ea41c3856512560604025859b0b3e1194225866f00ca019c1df81ab0fc20d9c2d18aa70ba6328c573404b885a11dc1c9839a809300cc00389650cc601241ec822f002a0c9c0f6841f048e0892024c00101ce10c42a383cb12aa085c0038965004e254c55382ed03ee077442489f515aa0e3c1288de6804f0cd452c80b50eb6140462f4003800e25940018de6804b254c19a8a5900c234dc05a4003886214ac215895d0066001c4b28663042e124c00087a900061c5c36f8a5912a609cc00ac42d08ee0262001ca6d13321ea4218852b0856257403b800712ca124c28987cf0d3e1c2c5328dd300a2139426f846903c626ec2fe89cf02861bec0de8d91000606ec2108d1d0f160c0444683bd06ba3402000c00712ca255c000895b00aa001c4ab82c90002256c6da80e712ca1e441a280150fee00943ac87b10f6611a455f8196804b25943fb800112b602e4048801f98361e5a00ac957000e3604003800512ae25844b287f3001d001e00a8a87001a249c00380d70095001e00a8a87001a249c00284311266001c3c887950e9e1d4c6da83dd0002102c4ab80771ba21dcc158895d019e2ce2003c01f002a2a1c006892712c2001401280071b6a01dc0008956800f0054543800d003e258401289331bd6005400284310cca102c543800d003e25840128327124e00cc19a8953084609cc4a4895d05ba05fc0bc895b183a08544958c7d0392001c3d8804e803f0054543800d124e259c5e6861f1ada01644994015802a2b2c4b0802712ae007c4ac805312ce02943d48d0b124e37444998049056202cc067895280a70054013895700a62b2c4b0801f12b2194c2f885131bba0174031892700da36d44ad878f13e61a24295893312ba09cc019877f0842254c69c83f707e22eac1b080610dbe1bdc319818d00d2239446e88e3125601ac4688913112a227c2bb84f1087e11044a4840507fe0ddc4aa87a10f7e173c352860d06a608c43a5826703ea093c0dc406d80c6249c02e801f12b20054013895700a62b2c4b0806d12ba0544611878f13e615c4499808d07ee0fc4042836100ca019c6e881ab0f3204d413b8c7c811b2ab438f8b5c810b24cc1fb8241031a254c49586190eb60912036c4cd00c6017400f802712ae0054279854700da24cc59282e31ba20102036c4cd00c6007c279854712b20054013895700a610843bf8acb12c210044938ddd0a2609cc63a895315e6033c2d186770561018e00a8acb1bba007c4ac802712ae)))) (q (q (ReplayFast.packedGroup 6 0x130c51086790d8203f404b81e7157d00fe0018005000200e403b8791067e24cc3c6800712ca009c4ae8431081638b424080490a4e107c5ea88911192223c46889610862124c3ee85a30a0a00bc4ad8de7150a19c44958565045100be01987f10dc2259c4a4837d005d00e6013895d00060014000800712ca16dc01c895b0a4a00fc3f08a81034e02042f58565091a01343b287530ede2f343b98961083e197420086a90ef50136000802712ba16dc01f87e11502000c0d385eb0106020423d83bd0fba039c3c68791067e24cc02b8481093205e4234403f804e25742db8003000a10c4000874f0eb21ec43d9878d0f221dcc234840b09021f8c54083e7094617aa01cc02712ba16dc0018005086200040738771198e130c3c6840b0a16120471687dd14e203643d8805d0071009e00180050862000400389650a3e009c6da895b19761e343c889530c9e0c9c19f80cd0f0624cc01982731c5a258402686a91bba1fc4030858d033e17b42f3848d0b6a014c489806300be0f8401f886100b1018e3d8816b08f211a2030c27300661e0c066851f1256018407a80f7013a04dc09f80630c3a017c3d988c308d1018e1c783b7007e255443182ed0f4234a202fc5bf0c3a1f8402f85bb0b6a01a4251846880c31aa413980330f06033428f8827105220b44fa88b311a2244c422803f00c2110c1fd816b0fc2017c2d185d709f212dc273406192561aa43dd848d092e124402f87990f6a05ac4aa83fb047e316456e8c6d0f7e15b4519405f8c3a16fc3f082b10b6a17b402ec58908d1016607a80f7013a05d46c2405390c620a4447803f01ea110c30e809d07f61614274404d8006000400280271b6a32ec4a98791067e24cc1398e2d12c200cc3c180cd064e256c28f84f30862001c4b28967001e1ea40568a8503c624ac24c818108d203dc3818595104e0f8433888b30fc212dc3fc40278006001428f8001000e259426684b9004e254c066804d1c5a258453a865d08020174193833f126600cc64580a71256014c4b3800f070e124c12e85651859014e28f87f100b2014a02ec4cd000600040268e2d14ea25840138953000a147c00389650f221e545e6807708d601644998aa700a7218c012404d804e254c2668003000a147c000800712ca09cc6ab8933116a1aac19f896114ea1e4402c8bcc804f000c0028001000e259465d8335077a1d543a7876f179a1e5418e8a5912c21aa40f682010969000e000800712ca144c00186891462308c4ad895912ba009c4a98335009a1aac3b783d9126624e4210877f016a00cc2d185d90baa16ec2da8af306ce31dc45e88b5117224644f28913108a21744a4843f088208cc1fe8403092e014c4b38c1b14c9014e3bf814706c212e43b4844f0d5e24ac1bc89550f421efc387856909a218cc5198749166a032c090808e809b00040138953077a0cd40018c2312ba28c44ac868912b6144c003896512c229d40078059116a223c029893300662154210804d0fc61f846f4875b0c090136000802712a60cd40738003184628c44ac895d000e2594289868912b6258453a800f00b2223c1de88b500a624cc01988550842190c30a84010cba110c24884970d5217642dd836705b60834157891900ca252413086e103a604a403a88d911ae02a4053895510b62034197804c80a717d43db8ba4804f000c611895d14622564344895b0a260004073800712ca0c0c029896114ea003c02c8863004e03b45534059880212e44f288d105e6134c19782c700ab02a405085790be5014e18186ab01a624ca013c0031846257451889590d12256c000800712ca009c1398d57126622d435588d11c6a2582013c0010006308c4ae80cd0f0600fc1818a3112b21a244ad847f0a26001c4b280271266191c0128960804f1534235833f0ea237a426b85bb02090096200865d0ed21e0c06684b90066322c05480a1014e24ac0cf8015114e22c445688b3101e21144f684f901ee110c163815b092e1d2417e401588021da425c84d30aca15e41e288cf11ae22cc44a84f90886168c24685e88007144c00189590a7214c44ad895d09720094639802712a6005420f84dd117a203c43580530002153402a8bcc80a7254c3c180cd0002001c4b28aa7028a24ac01f861d0087379c014c38700a6097200ac95318e6256c4ac800109c2010c355876f07b210b400a8029154e10e428e84a5081e07b40df8469038627540ef855f0ec6156c49585530fc206341f08152808731cc27089530f0603344ad84b90002001c4b2896114ea01544b38bcd0f5208ec5c78933154e197c02c8955008622c445e88d909ba13e46208425110e17346a88b8080870334407886b11de010a02cc3b706f60d64029c7030aaa11a2021c2ed0f06033462c8add061a2f4c40b81ed03de22f445a84391aa2203c46885ef1ade165a013c001000e259461487f11799009600189590a6214e40008587004a1a1411d805512cd00964ae877f12b6000407380071266009436f82a5004e254c55380cd03ee077c495804312aa1ed41db83790eba0d543f0855d0b85010e003896505da0c34433885d1b6e25843b787f112ce1ea45d64027866a0ef405a87d9004e170c233844b198a294c18e809701c5009e1de806702e21ad462f4025926625744ad84b90002001c1e58955004e258453a80250002) (q (ReplayFast.packedGroup 6 0x255c2d387e710ea259c45e837b101e05140104005800600044b4807f12ae256400280170a7214c4518892712b625742d3800712c200744a987e7019a21d44b388bd101e21ac01181450f9a24ac4aa812d17520142011c169154d0086010892a800f001c4b3800512b214e44ad876b0a62257425c8a31000225a42d38017124e01fc4ab801d12a621d445a89e5181a24ac1c380218182339200ec00112d201fc00289591462000c4ab8c290cfe3392003c00512b228c40008dc8800700044b48bcd0006256400287e71461000e0018927000225a45e6879b0ede25846da87510eca01fc4ab8431000e00bc00e89330042259406b868105c6037c0a8847f12ba008c495844f114e27d4018820309b610e4066804103da0e3c1834031916612e42928d570d4e254a011cdb5000225a403f8957003a24cc003802112ca035c0a8895d0972000c06f82e3005e249c2928431179a1e6c3b789610eca04d4097819f021a25541fb836118fa0e3c359802312a6080c35388cf1609008e25c852508021e6c1768b2319ba31fc43185ad13ca360c02a82f2804300044b487e5179900760008969179a0614003800112d201fc4ab8bcd1b6a00842bd892b033e15a42bc8565003a05444ae8785005e000c493876f12c21db4175895500620fe41fb8383010e254c1dd85810bd2008c39640318cc2100415782dd1292379435981d30c26236446b885b101a09b4179824d049602a462b4021800225a403f8957003a05444ae800708fe1e14001892700661dbc4b08661005e36d42928401179a1e6c3a887650056006c3f2848d1096223c4b288550842050421c81ed00420abc16e822103a62522010c72d07f21a7c1b088aa803b000c49380330ede25843308217005e00044b4807f12ae001c6da8525179a1d4c3b28795005200ac00d848d1052223c42a841f003a25740ca850d01861f944b28aad07ba00844a98aa7010e35f407b401d800225a45e68421003900be000896900fe255c0038db50006249c292876f12c22f343b283270f120cfc19a87871266254c019802713ea22cc014802b091a006c414884b111e215420f802f12ba21d401282730b4625940a085ea805f00cc292875301aa14340fb80c303ba00f403780f680371984292840113ca2344632801a805700cc3308525080230b4221888f13ca23446328112805300cc3308525080215942bc857b1256067c2f6848d0886223c4f288d118ca044c62a83c4804f00cc33085250802223400f84430aca15ec246892b033e17b200fc6610a4a100445388cf03c2006e08984d2800f000405540038ede00044b4807f12ae005c1a0802b0021000600089270006255c0038965003e006c716800c803f000c4ab800712ca024401480270002249c006876f1c8e254c3c0836d126607dc001805b000e255c2778965002e195c21887a9003e256c01780310b4616dc4ae842119562bcc1c788b904a2217436f863a80631ea43b78e470862102c3f087dd1c020aac36f8193089617ac2f3846508ce17f40ff85650966277c03e834d19aa12dc01880c30a1e043c04984ca80631e040fb83071aaa218c43389e510ba18ec50c843309a500be3c081f70862102c28b895d0b6e143c3ee8e0101861b7c1838d5510ce10dc717401f8f5226642c58119003e12cc2da80808053001c0018d8112ad009e00389650002249c001895700371fdc2a1401792b2151400240038002249c00389650682005c3b787910a86012400089270682005c3b7800712ca1e442a18de70002249c1a0801707b21dbc0fe895d0efe1c1c4ac84210f22150c289800712ca1aac1cb89331402256c53680031292006c1fe8403005e009c39980310896019c1df80290fc224ac2d185c319da152404540318e921ccc4ae877f084229643ef87dd03c6254c1c785a30a9207dc1358ced166a0224188402792ca0aec3bf8421004e22344798031006e29643ee89530b4607dc70f8af2806f1dfc21084930dbe112c38b8633051e1a8c4718d41113e2bca017c46508ce07fc36983870b3d009e3bf8421116627e464f8af28037108425c8493169a09e42d1888d111e1f741cc89f913ca1b7c4a98a1909a5005e00089271402256c1a0800712ca25840068a750022144c2a2853512b225743f88401092601dc25c89670f52028c3f6854d1266000c26988ad13da1b844a4838518f22a0a001c5650ae60ccc3e34001800e2594073800100060014218802712ba00e4293849300ee1e343c8864f067e24cc019803f009a256c00b89610fe210044b384430f52223c468802e802f039c0008003000a10c4013895d007201dc01f804d19761e4419f8933064e1e343278953000e25947168017006e212442889f5009e006a01bc1f70066012c112401b81ce000400180050862009c4ae803900ee00fc026895b0f220cfc4998327000e25944178ae7008624aa00bc9530f0207dc4ad80e702f200cc19389650926149c21884650f6217f425780170036155c3b080530a1e170402b87df04ae1b7c152866900d20d7c314806b12aa072417284f7109221441d0889517d200da02bc3e103fe379a029c50703b6038200dc4c9033a025c28640178f6211944ad80330a4e10c41fd84190886005c00d888d112e27d44078853009e2b9c11287e104ae24ac15785c1031a1f52026ccbb02f2) (ReplayFast.packedGroup 6 0x256c0178035006e255401885ef0072001c01d8851105e2b9c495837919a235e201dc65b00662b3c0e881c91736252201cc00912ca19d40018ab5000225a403f89570672254c0fb80050cb600cc00c8513002e1df443388691016211442e882f159e077450b817b03920abc14886df0dd22e6c3958e151292123423482b90886152464d403783ee196c019877d0f460bb41d28df909ee218c43381c910de202c5cd81dd1292088c0224035926600044b4807f12ae00244b2833912a600bc0028019004a2574295895b154e005c3be8035074a37e427b8869039220bc573892b057e35e201ac3fb005e0064012895d0a56256c00289330066039c2898017000225a403f89570012259419c89530cea10c40018955006217f430d829f00a211e44b384b10ae203ec05b4031800a00bc00c802512ba14ac00089690012259400b86750c1210c400185370736253c6bc402f803200944ae852b000a00044b4800912ca005c21880031af2026c3264025800225a403f89570012259419c80e71266006400b8953000a10c427982730856151c1058d78803300245438964802f00244b28a87000225a403f89570012259419c8953000a000c2a18c230d12249c4ae895b01a6033449980df0a9a355c007c8bd002e2292004c0050862000c000896900fe255c00c80090a9a003c1ec8e2d066a11fc3448646801f001400089690032003a004c019000a00044b48009001f25843f2800e8013009449380050862102c000896900fe255c00c80030012256c3448cbb12a600bc499827312ba08b426185b91a2a17141e9402f867e2982004c00112d20f4c0128927000a149432b800112d21b943bc801900fe255c0178c2312ba108425c8031126600cc1398953066a2b244aa87a300120d4c05e803b04c622e41d4884510ba1d3421f863b052a051c2368497080607c400587491466205c3fd8d510246023a004c005004a249c00c802f18462574018893304e6254c000896900fe255c19a8ac912aa00cc21085250cae1b943bc85ad0b5e00d4005863b11ca237447188950e9a10fc236849707f6100c46f8039004a249c0638b35018600044b487a300fe255c19a86e500060e3c1d3831f146600dc3af82fb05f21a4434f800903ca252201cc0c7166a1e8c37287130e2a00dc1478299056209246178948806f28cc41e8cb08017030c0f681f103ea0c8419182fb05f22dc4004806b001632c201ac0330842149432b86e50ef234045b38cbd111a22e40fa874d087e21742368497073900c6000896900fe02ea017c00112d201fc4ab8b3b000600044b4807f12ae006465d8953004a249c3728779000a24cc553827312ba00bc2d185b3183601444aa87a3074a37e449087d6805f0064001800112d201fc0028025124e255c65d8953126609cc4ae869b00662a9c292843108161c2401a850f0b26030c495810b014e13b2012c0050cae00044b486e50ef201fc4ab80190862000c1a080110a8606940fe87951976257433e8953084224cc0fb810311c6227c500895b197a2bcc06185a3022a0d24023401980021fac4b440078032000c000896900fe255c0038933067e27cc6724007803200142928955000600044b48033004a20a44168845000e1dac20086610026110c0e9849312922594243802d92ce15c400d4007800225a40028019004a20b4422882713f200cc10b8525099a0c0c2188961000e125401686630cb62594323841f087a0fec2a78d78805b085c18184310d1e107c323825903ee1f4c507400792c200044b480050032009441489e5104e24744aa852500fe255c0178007080607847098565025a259a003c00112d225540038019000a0094413891d12c200bc41688451052279441580330a4a1df4001807f12ae00c41d583ad005a201c25e81ad11162ccc0fb842712ce2b641bd87af082900c63be830b060e1cf411b873705e20bbc0f98821181a30d43ff8833024d00be3be80a9014200b4185830704b21d140f68d73045e16ac696402d8efa0eb46218d731a99009601985250efa061c07a817b015202846b9830700f60c3200cc955000e25740028525000600044b4807f12ae308c34d878d067e193c4998033003224ac05380f5104e20a4011896108ee2a1c0858964804723444f2800112d201fc4ab80050a4a000c3b5840118ca309c68681d3022600b44b34019800a00044b4807f12ae001c4ae80030d360cfc49980331846067c01089670ed200644b0802900390066001878d0c9e00044b4807f12ae11dc543825903ee25941c7810b00322124112401d8ed200140198525000600044b4801b00561f94414896501ee1994038803c800f001429284cd000225a43be83030862000c03f895709e612e42158007002e13e46ab85a30a9a191c499896114ea00cc2008c8b014e24ac00e89670043164c1ac401d800225a403f8957099a001421884f30856000c2a683030c8e29d44998033097214944b084011916029c495819f014202a4330877d004a00544b288ad07ba21143338443091a17a4263859108d1005e000896900fe255c00380050a4a1df418188bd116a203c4f2801712ce113c495819f003a24cc01980d301ea258405480a10cc2005200ec33f025d005e000896900fe255c002800300a20d642bf8593183624ac4b080a705e5001e000896900fe))) (q (q (ReplayFast.packedGroup 6 0x1dac1ee8c2912a6144c0088955000e0de44318015818200b2008c0330f9a2f2c4318867015202840098845039a075c42a400f800a005c4b0800d08021dac001800112d201fc4ab800912ca002c2a689330cda0d0449380330cc20f746148953064e199428984f3019a12e464580a90142029c495800f10ea16b400a87a305da0e940088cdd03a617bc63e80f90182259a00ac00912ca000c0058665000225a403f89570cda0d040028431001a13342798547124e0c9c00b89610ed61534499803307ba30a44a980cd0a26100425c8c8b014e24ac0cf80a101521df43308955000e0084431896713ca0052008c4b9019a1dac3d182ed074a1f3466e88630be62794468847109a5003e001800912ca00044b4807f12ae002c1ee8c2912a619b41a08927019a0034193800e801b0014001800112d201fc4ab800912ca002c2a689330cda0d04493803307ba30a44a9877d064e1994289801712c2256c344852b12ba169c066800d002203dc0c0892b016235e2008c1d30cc2209c414882d1166234440587fd09f2072c39a8747097e31bc137400d800600244b2800112d201fc4ab800b07ba30a44a9866d0682249c332852b12ba033434480050a9a24cc01983270a26252400680f7104e27d43e68955090e35e2006c00912ca000c00586650d1200044b4807f12ae19b41a08927030224ac63e81551af1002e00b800912ca00142188003000225a403f895700321a04499800d124e002c008895b0d1232ec4a9817f17f10046004896500321a04499801712c2006c0e980108037001400b896108021dac00689270a4a002c004896500321a0449980330be2194c001800112d201fc4ab8c2108422574611869b19760c9c10a8952802300244b2800112d201fc4ab894905ba003449380050a4a002c00c86811266005c4b08003039a075400880a700361a6c1b2895d12aa09cc3d184ff12a5006e0068927014e005c4b0876b000a1494004896500321a0449980330862102c000896900fe255c19383350f16254c139895d003603d40be80c30dd614345df84b71011006e005800d124e00244b280190d0224cc002801712c2194c0008969104e20a44fa86ed004500460048965000225a403f895712920b7400b89610ed6002c00280190d0224cc00689270066194c3bc892b18fa067c1ad80c1021a0fd44a98aa712ce1e2c1c781f7004e00a44fa89f90056006c00e8c89046e212c06486eb044a01cc40b400b800a00244b280190d0224cc00689270066005c4b085f10ca600044b487790862000c03f8957001625740088327066a1e2c4a9817f12b629d40178c1d042a24ac63e81cd03aa03044b38571003e00ac4fa89f9092a007450b86eb16550046005895d001a249c004896500321a04499801712c217c40028653000225a43bc807f12ae28dc4ad801111ba20a40178949004a1b7c5df863512a60d6c4958ae714d2086445689ed01d500be00689270012259400c86811266005c4b08005000225a403f89570fce074c03c8966804b001400b89610ca6002c4ae800912ca28dc4ad840100321a04499800d124e00cc293800112d201fc4ab8011111e110c24682dd0e521b346bc40118a4e2794468801314d22c140e481d30d3e252463e82dd050a0fc2005c00d124e0014293800912ca006434089330066005c4b085f10ca600044b4877900fe255c2d382730842254c19a801106a62d5c0b0874b0982030c065800b1026281c4aa88e511c6098c44a868f087e201c40b840507fe22843fd8253039a06e2008c00d000a10c4279800300122594000896900fe255c49380190d0224cc13989531976151c26683350842149c019801712c217c43298779117a22d445c883911a2211442e868f087e281c319840507fe07b40f882970dd20f0c4aa801105ba0b9c55682d30e4625245b880db02b21bbc2788323012a205c519875b12ce02c41f987fb0f8624ac1b081230aca060404f4011800225a403f8957000a0034493800912ca0064340893304e6254c00b8961117221745038779084217c432986330dbe0cd400580330a4e2114220848d087e0fec45a88d1117a203c21884f3000632ec2a387290d3e174407b80f104320274098876712ce1aec3658ac308d10036004896500321a04499800112d21de400b8961000a000c03f8957002207f4006853d12ba144c4ad842118d62e5a00cc01712c217c40028653000225a43bc800912ca000c03f89570032249c00881fd001a0cac4ae851312b6169c210840109722e5c5a588b918d6123442e89330c660b8c5bf4019800600244b2800112d201fc4ab8c2912a6001400b89610ca6039c00c802512ba09cc499833f01ae0b8c06f86891ad6256c0f68d4904fd0096611878c8033039c001800912ca00044b4807f12ae30a44a9801712c217c400286530ef210c400c895d02fe0f1c4ad8a7512662a9c60e8033125608540e9894918fa0b7406089670ae2007c01589f9091a2dfc50b4019800600244b2800112d201fc4ab8c2912a6005c4b085f1000a194c21885a704e6033434c893317ae1b7c19f82e303da1cac70a85ff0961005e00089690012259403f8957002e0cfc00189f2802f00044b4807f12ae00244b28017124e0d0456540179266006400b800112d201fc4ab800912ca0ce44a98675000a2a9c012895d0a56) (ReplayFast.packedGroup 2 0x10043be866110c6223c1048add10aa0c140684011800600044b4807f12ae00244b2800b0a9a24cc006866d064e001400b89610682249c332800f12ba308c60e892b12aa0de40608d78800f000c000896900fe255c004896500161534499800d0cda0c9c002801712c20d044938665001e25746118c1d1256)) (q (ReplayFast.packedGroup 1 0x5c4b0800b0cca0f742a6866d0a2630a449983270682254c4938033001a1dac007895d1846307449580070192031400880190026074c63e80148033) (ReplayFast.packedGroup 0 0x44b4807f12ae000c002800912ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1570484 : (runProg 6 (evenMask 217) (s1570484,get4 s1570484 0) p1570484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h60 h64 h90 h123
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u124 := (R (R (R Z4031 u26 26) u60 60) u90 90)
  have good : Claims4 f s1570484 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3323,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z947,Z1726,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z369 71),Z3619,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1121,(R u101 Z1937 101),(R u124 Z2691 124)⟩,⟨⟨Z578,Z3835,Z578,Z578⟩,(R Z1282 u90 90),Z2203,(R Z2855 u103 103)⟩,⟨⟨Z771,Z4075,Z771,Z771⟩,Z1536,Z2359,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3401,(R u65 Z71 65),(R u65 Z71 65)⟩,Z993,Z1773,Z2588⟩,⟨⟨Z444,Z3670,Z444,Z444⟩,(R u71 Z1167 71),Z2051,Z2754⟩,⟨⟨Z611,Z3883,Z611,Z611⟩,(R Z1391 u123 123),Z2234,Z2897⟩,⟨⟨Z801,Z4140,Z801,Z801⟩,Z1564,Z2380,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z187,Z3477,Z187,Z187⟩,Z1020,Z1843,Z2627⟩,⟨⟨(R Z492 u90 90),Z3752,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1199,(R u57 Z2080 57),Z2786⟩,⟨⟨Z675,Z3993,Z675,Z675⟩,(R u124 Z1439 124),Z2267,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z849 65),Z4163,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1589,Z2427,Z3204⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3572,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z1072 u69 69),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2663⟩,⟨⟨(R Z540 u67 67),Z3789,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1225,Z2148,Z2807⟩,⟨⟨Z728,(R (R Z4028 u26 26) u90 90),Z728,Z728⟩,Z1500,(R u101 Z2322 101),(R u121 Z2944 121)⟩,⟨Z903,Z1633,Z2479,(R (R Z3260 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3331,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z956,Z1732,Z2541⟩,⟨⟨(R u1 Z389 1),Z3645,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1126,(R u101 Z1941 101),Z2700⟩,⟨⟨Z586,Z3854,Z586,Z586⟩,Z1363,(R Z2217 u123 123),Z2859⟩,⟨⟨Z777,Z4106,Z777,Z777⟩,Z1546,Z2366,(R u124 Z3094 124)⟩⟩,⟨⟨⟨Z156,Z3433,Z156,Z156⟩,Z998,Z1799,Z2592⟩,⟨⟨Z455,Z3708,Z455,Z455⟩,(R u71 Z1174 71),Z2055,Z2764⟩,⟨⟨Z628,Z3958,Z628,Z628⟩,Z1399,Z2250,(R Z2909 u128 128)⟩,⟨⟨Z805,Z4145,Z805,Z805⟩,Z1569,Z2389,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3508,(R Z191 u67 67),(R Z191 u67 67)⟩,Z1025,Z1850,(R Z2644 u123 123)⟩,⟨⟨Z499,Z3760,Z499,Z499⟩,Z1209,(R u121 Z2106 121),Z2792⟩,⟨⟨Z685,(R (R Z3999 u26 26) u90 90),Z685,Z685⟩,Z1469,Z2276,(R u57 Z2927 57)⟩,⟨Z864,Z1594,Z2435,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3578,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1087,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2677⟩,⟨⟨Z547,Z3805,Z547,Z547⟩,Z1231,Z2165,Z2817⟩,⟨⟨(R u71 Z742 71),(R (R Z4033 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1509,Z2335,(R u57 Z2952 57)⟩,⟨(R Z914 u90 90),Z1643,(R Z2485 u128 128),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3372,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z966 u67 67),Z1752,Z2563⟩,⟨⟨(R u65 Z415 65),Z3654,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1135 7),Z2023,Z2722⟩,⟨⟨Z595,Z3873,Z595,Z595⟩,Z1367,(R Z2222 u123 123),(R u64 Z2868 64)⟩,⟨⟨Z790,Z4110,Z790,Z790⟩,Z1554,Z2370,(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨⟨Z160,Z3439,Z160,Z160⟩,Z1003,Z1818,Z2613⟩,⟨⟨Z473,Z3715,Z473,Z473⟩,Z1183,(R Z2059 u103 103),Z2770⟩,⟨⟨(R Z647 u69 69),Z3979,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1425,(R u124 Z2257 124),(R u57 Z2915 57)⟩,⟨⟨Z810,Z4152,Z810,Z810⟩,Z1580,(R Z2406 u39 39),(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z285,Z3514,Z285,Z285⟩,Z1038,Z1860,Z2648⟩,⟨⟨(R Z519 u3 3),Z3776,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1215,Z2135,Z2796⟩,⟨⟨Z699,Z4015,Z699,Z699⟩,Z1476,(R u101 Z2304 101),(R u121 Z2932 121)⟩,⟨Z876,Z1600,(R u64 Z2455 64),(R u64 Z3218 64)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3601,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1102,(R u37 Z1910 37),(R u124 Z2681 124)⟩,⟨⟨Z568,Z3825,Z568,Z568⟩,(R u57 Z1251 57),Z2169,Z2834⟩,⟨⟨(R u71 Z749 71),Z4044,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1516,Z2341,(R u124 (R u121 Z2975 121) 124)⟩,⟨Z921,(R Z1654 u128 128),(R u57 Z2490 57),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3385,(R u65 Z66 65),(R u65 Z66 65)⟩,Z972,(R Z1760 u97 97),Z2570⟩,⟨⟨(R u65 Z431 65),Z3661,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1151,(R Z2035 u39 39),(R u101 Z2740 101)⟩,⟨⟨Z599,Z3877,Z599,Z599⟩,Z1384,Z2227,Z2886⟩,⟨⟨Z797,Z4133,Z797,Z797⟩,Z1559,Z2374,Z3105⟩⟩,⟨⟨⟨Z181,Z3458,Z181,Z181⟩,Z1012,Z1828,Z2618⟩,⟨⟨(R Z487 u90 90),Z3721,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1194,(R u57 Z2067 57),Z2780⟩,⟨⟨Z657,Z3987,Z657,Z657⟩,(R u124 Z1429 124),(R u124 Z2263 124),(R u57 Z2919 57)⟩,⟨⟨Z833,Z4157,Z833,Z833⟩,Z1584,Z2415,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z290,Z3528,Z290,Z290⟩,Z1054,Z1867,Z2654⟩,⟨⟨Z529,Z3783,Z529,Z529⟩,Z1221,Z2141,Z2800⟩,⟨⟨Z705,(R (R Z4022 u26 26) u90 90),Z705,Z705⟩,Z1496,(R u101 Z2313 101),(R u121 Z2940 121)⟩,⟨Z891,Z1609,Z2468,Z3251⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3615,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1109,(R u101 Z1932 101),Z2686⟩,⟨⟨Z572,Z3829,Z572,Z572⟩,(R u121 Z1276 121),Z2193,Z2843⟩,⟨⟨Z764,Z4067,Z764,Z764⟩,Z1529,Z2346,(R u57 Z3010 57)⟩,⟨Z932,(R Z1658 u128 128),(R u57 Z2503 57),Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R u65 Z21 65),(R u65 Z21 65)⟩,Z948,Z1727,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z370 71),Z3620,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1123,(R u101 Z1938 101),Z2692⟩,⟨⟨Z579,Z3839,Z579,Z579⟩,Z1341,Z2205,(R Z2856 u103 103)⟩,⟨⟨Z774,Z4077,Z774,Z774⟩,Z1540,Z2361,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z87,Z3410,Z87,Z87⟩,Z994,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2589⟩,⟨⟨Z447,Z3689,Z447,Z447⟩,(R u71 Z1169 71),Z2052,Z2757⟩,⟨⟨Z618,Z3884,Z618,Z618⟩,(R Z1392 u123 123),Z2236,Z2898⟩,⟨⟨Z802,Z4141,Z802,Z802⟩,Z1565,Z2382,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3479,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1021,Z1844,Z2633⟩,⟨⟨Z493,Z3756,Z493,Z493⟩,Z1200,(R u121 Z2093 121),Z2788⟩,⟨⟨Z678,Z3994,Z678,Z678⟩,(R u124 Z1440 124),(R u124 Z2268 124),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z851 65),Z4164,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1590,(R Z2430 u103 103),(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3574,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1075 u69 69),(R u101 Z1891 101),Z2666⟩,⟨⟨(R Z541 u67 67),Z3791,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1226,Z2152,Z2810⟩,⟨⟨(R u71 Z736 71),(R (R Z4029 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1502,Z2325,(R (R u121 Z2945 121) u123 123)⟩,⟨Z906,Z1634,(R Z2482 u128 128),(R (R Z3262 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3335,Z35,Z35⟩,Z958,(R Z1735 u33 33),Z2559⟩,⟨⟨(R u1 Z392 1),Z3651,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1127,Z1957,(R u37 Z2710 37)⟩,⟨⟨Z589,Z3861,Z589,Z589⟩,Z1364,(R Z2219 u123 123),(R u64 Z2861 64)⟩,⟨⟨Z785,Z4107,Z785,Z785⟩,(R Z1547 u90 90),Z2367,(R u124 Z3098 124)⟩⟩,⟨⟨⟨Z157,Z3434,Z157,Z157⟩,Z999,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2593⟩,⟨⟨Z458,Z3710,Z458,Z458⟩,(R u71 Z1175 71),Z2056,Z2765⟩,⟨⟨Z629,(R (R Z3962 u26 26) u90 90),Z629,Z629⟩,Z1400,(R u124 Z2252 124),(R Z2910 u128 128)⟩,⟨⟨Z806,Z4146,Z806,Z806⟩,Z1571,Z2392,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z261,Z3509,Z261,Z261⟩,Z1028,Z1853,(R Z2645 u123 123)⟩,⟨⟨Z500,Z3762,Z500,Z500⟩,Z1210,(R Z2112 u97 97),Z2793⟩,⟨⟨Z690,Z4001,Z690,Z690⟩,Z1470,(R u37 Z2278 37),(R u57 Z2928 57)⟩,⟨Z865,Z1595,Z2437,Z3209⟩⟩,⟨⟨⟨Z334,Z3579,Z334,Z334⟩,Z1092,Z1905,(R u124 Z2678 124)⟩,⟨⟨Z549,Z3816,Z549,Z549⟩,Z1235,Z2166,Z2824⟩,⟨⟨(R u71 Z745 71),Z4035,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1510,Z2336,(R u57 Z2954 57)⟩,⟨(R Z915 u90 90),Z1644,(R Z2486 u128 128),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3373,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z968 u67 67),Z1755,Z2564⟩,⟨⟨(R u65 Z422 65),Z3656,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1139 7),Z2028,(R u101 Z2729 101)⟩,⟨⟨Z596,Z3874,Z596,Z596⟩,Z1372,Z2223,(R u64 Z2873 64)⟩,⟨⟨Z791,Z4112,Z791,Z791⟩,Z1555,Z2371,(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨⟨Z161,Z3445,Z161,Z161⟩,Z1007,Z1822,Z2615⟩,⟨⟨Z477,Z3716,Z477,Z477⟩,Z1184,(R Z2060 u103 103),Z2771⟩,⟨⟨(R Z651 u69 69),(R (R Z3981 u26 26) u90 90),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1426,Z2258,(R u57 Z2916 57)⟩,⟨⟨Z811,Z4153,Z811,Z811⟩,Z1581,Z2409,(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z287,Z3515,Z287,Z287⟩,Z1041,Z1863,Z2650⟩,⟨⟨Z522,Z3778,Z522,Z522⟩,Z1217,Z2138,Z2797⟩,⟨⟨Z701,(R (R Z4017 u26 26) u90 90),Z701,Z701⟩,Z1489,(R u101 Z2307 101),(R u121 Z2933 121)⟩,⟨Z877,Z1604,Z2457,(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3610,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1103,(R u37 Z1912 37),(R u124 Z2682 124)⟩,⟨⟨Z569,Z3826,Z569,Z569⟩,(R u57 Z1253 57),Z2170,Z2837⟩,⟨⟨(R u71 Z751 71),Z4045,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1520,Z2342,(R u121 Z2977 121)⟩,⟨Z922,(R Z1655 u128 128),(R u57 Z2493 57),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3386,(R u65 Z68 65),(R u65 Z68 65)⟩,Z973,(R Z1761 u97 97),Z2573⟩,⟨⟨Z436,Z3663,Z436,Z436⟩,(R u71 Z1161 71),Z2048,(R u101 Z2742 101)⟩,⟨⟨Z602,Z3879,Z602,Z602⟩,Z1388,Z2228,Z2888⟩,⟨⟨Z798,Z4136,Z798,Z798⟩,Z1560,Z2375,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z184,Z3463,Z184,Z184⟩,Z1017,Z1839,Z2619⟩,⟨⟨(R Z489 u90 90),Z3722,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1195,(R u57 Z2070 57),Z2781⟩,⟨⟨Z659,Z3990,Z659,Z659⟩,(R u124 Z1430 124),Z2264,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z840 65),Z4158,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1585,Z2418,Z3158⟩⟩,⟨⟨⟨Z293,Z3534,Z293,Z293⟩,Z1056,Z1868,Z2657⟩,⟨⟨Z531,Z3784,Z531,Z531⟩,Z1222,Z2142,Z2802⟩,⟨⟨(R u7 Z714 7),(R (R Z4025 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1497,(R u101 Z2316 101),(R u121 Z2941 121)⟩,⟨Z894,(R u64 Z1616 64),Z2470,Z3257⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3616,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1113,(R u101 Z1933 101),(R u124 Z2687 124)⟩,⟨⟨Z575,Z3830,Z575,Z575⟩,(R u121 Z1277 121),Z2194,Z2847⟩,⟨⟨Z765,Z4071,Z765,Z765⟩,Z1530,Z2348,(R u57 Z3011 57)⟩,⟨Z935,Z1712,(R u121 Z2516 121),Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R u65 Z22 65),(R u65 Z22 65)⟩,Z950,Z1728,(R u121 Z2532 121)⟩,⟨⟨Z386,Z3635,Z386,Z386⟩,Z1124,(R u101 Z1939 101),(R u124 Z2693 124)⟩,⟨⟨Z581,Z3840,Z581,Z581⟩,Z1349,Z2207,(R Z2857 u103 103)⟩,⟨⟨Z775,Z4078,Z775,Z775⟩,Z1541,Z2362,(R u124 Z3092 124)⟩⟩,⟨⟨⟨Z141,Z3427,Z141,Z141⟩,Z995,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2590⟩,⟨⟨Z451,Z3690,Z451,Z451⟩,(R u71 Z1171 71),Z2053,Z2758⟩,⟨⟨(R Z621 u5 5),Z3885,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1393 u123 123),Z2238,(R Z2906 u128 128)⟩,⟨⟨Z803,Z4142,Z803,Z803⟩,Z1566,Z2383,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3486,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1022,Z1846,(R Z2641 u123 123)⟩,⟨⟨Z496,Z3757,Z496,Z496⟩,Z1201,(R u121 Z2096 121),Z2790⟩,⟨⟨Z679,Z3995,Z679,Z679⟩,(R Z1441 u90 90),(R u124 Z2269 124),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z853 65),Z4167,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1591,(R Z2432 u103 103),(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3575,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1076,(R u101 Z1892 101),Z2674⟩,⟨⟨(R Z545 u67 67),Z3792,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1227,Z2154,Z2811⟩,⟨⟨(R u71 Z739 71),(R (R Z4030 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1503,Z2329,Z2946⟩,⟨Z909,Z1637,Z2483,(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3337,(R u1 Z38 1),(R u1 Z38 1)⟩,Z961,Z1749,Z2560⟩,⟨⟨(R u1 Z395 1),Z3652,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1128,Z2011,(R u37 Z2716 37)⟩,⟨⟨Z593,Z3866,Z593,Z593⟩,Z1365,(R Z2220 u123 123),Z2862⟩,⟨⟨Z787,Z4108,Z787,Z787⟩,(R Z1551 u90 90),Z2368,(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨⟨Z158,Z3436,Z158,Z158⟩,Z1000,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2594⟩,⟨⟨Z467,Z3712,Z467,Z467⟩,Z1177,Z2057,Z2766⟩,⟨⟨Z631,Z3971,Z631,Z631⟩,Z1402,Z2254,(R Z2911 u128 128)⟩,⟨⟨Z807,Z4149,Z807,Z807⟩,Z1572,Z2394,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3510,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1032,Z1854,(R Z2646 u123 123)⟩,⟨⟨Z503,Z3763,Z503,Z503⟩,Z1212,Z2117,Z2794⟩,⟨⟨Z696,Z4011,Z696,Z696⟩,Z1474,(R u37 Z2291 37),(R u57 Z2929 57)⟩,⟨Z868,Z1597,(R u64 Z2438 64),(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3589,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1098,(R u37 Z1906 37),Z2679⟩,⟨⟨Z554,Z3823,Z554,Z554⟩,(R u57 Z1248 57),Z2167,(R Z2830 u39 39)⟩,⟨⟨(R u71 Z746 71),Z4038,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1514,Z2339,(R u124 (R u121 Z2973 121) 124)⟩,⟨Z917,Z1649,(R Z2487 u128 128),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3382,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z969 u67 67),Z1757,Z2565⟩,⟨⟨(R u65 Z424 65),Z3658,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1145 7),Z2029,(R u101 Z2736 101)⟩,⟨⟨Z597,Z3875,Z597,Z597⟩,Z1373,Z2224,(R u64 Z2879 64)⟩,⟨⟨Z794,Z4113,Z794,Z794⟩,Z1557,Z2372,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨⟨Z178,Z3446,Z178,Z178⟩,Z1009,Z1825,Z2616⟩,⟨⟨Z479,Z3718,Z479,Z479⟩,Z1187,(R Z2061 u103 103),Z2772⟩,⟨⟨Z652,Z3982,Z652,Z652⟩,(R u124 Z1427 124),(R u124 Z2259 124),(R u57 Z2917 57)⟩,⟨⟨(R u1 Z817 1),Z4154,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1582,Z2411,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z288,Z3524,Z288,Z288⟩,(R Z1046 u5 5),Z1865,Z2651⟩,⟨⟨Z523,Z3780,Z523,Z523⟩,Z1219,Z2139,Z2798⟩,⟨⟨Z702,(R (R Z4018 u26 26) u90 90),Z702,Z702⟩,Z1494,(R u101 Z2310 101),(R u121 Z2934 121)⟩,⟨Z880,Z1605,Z2462,Z3231⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3613,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1106,(R u37 Z1913 37),(R u124 Z2684 124)⟩,⟨⟨Z570,Z3827,Z570,Z570⟩,(R u57 Z1254 57),Z2191,Z2839⟩,⟨⟨Z758,Z4046,Z758,Z758⟩,(R Z1521 u26 26),Z2344,(R u121 Z2978 121)⟩,⟨Z924,(R Z1656 u128 128),(R u57 Z2497 57),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3388,(R u65 Z69 65),(R u65 Z69 65)⟩,Z984,(R Z1763 u97 97),Z2579⟩,⟨⟨Z440,Z3665,Z440,Z440⟩,(R u71 Z1163 71),Z2049,Z2748⟩,⟨⟨Z605,Z3880,Z605,Z605⟩,(R Z1389 u123 123),Z2230,Z2891⟩,⟨⟨Z799,Z4138,Z799,Z799⟩,Z1562,Z2376,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z185,Z3465,Z185,Z185⟩,Z1018,Z1840,Z2623⟩,⟨⟨(R Z490 u90 90),Z3724,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1196,(R u57 Z2074 57),Z2783⟩,⟨⟨Z663,Z3991,Z663,Z663⟩,Z1437,(R u124 Z2265 124),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z845 65),Z4160,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1586,Z2420,(R u64 Z3161 64)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3543,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1058,Z1869,Z2659⟩,⟨⟨Z535,Z3786,Z535,Z535⟩,Z1223,Z2143,Z2804⟩,⟨⟨(R u7 Z719 7),(R (R Z4026 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1498,(R u101 Z2317 101),(R u121 Z2942 121)⟩,⟨Z897,(R u64 Z1626 64),Z2472,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3617,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1115,(R u101 Z1934 101),(R u124 Z2688 124)⟩,⟨⟨Z576,Z3832,Z576,Z576⟩,(R u121 Z1279 121),Z2195,Z2850⟩,⟨⟨Z769,Z4072,Z769,Z769⟩,Z1534,Z2356,(R u57 Z3012 57)⟩,⟨Z944,Z1723,(R u121 Z2519 121),Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3328,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,Z1729,(R Z2537 u97 97)⟩,⟨⟨Z387,Z3644,Z387,Z387⟩,Z1125,(R u101 Z1940 101),Z2696⟩,⟨⟨Z583,Z3841,Z583,Z583⟩,Z1362,Z2209,(R Z2858 u103 103)⟩,⟨⟨Z776,Z4105,Z776,Z776⟩,Z1542,Z2365,(R u124 Z3093 124)⟩⟩,⟨⟨⟨Z155,Z3432,Z155,Z155⟩,Z996,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2591⟩,⟨⟨Z453,Z3707,Z453,Z453⟩,(R u71 Z1172 71),Z2054,Z2760⟩,⟨⟨(R Z624 u5 5),(R (R Z3942 u26 26) u90 90),(R Z624 u5 5),(R Z624 u5 5)⟩,Z1394,Z2241,(R Z2907 u128 128)⟩,⟨⟨Z804,Z4143,Z804,Z804⟩,Z1568,Z2388,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3495,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1023,Z1849,(R Z2642 u123 123)⟩,⟨⟨Z497,Z3758,Z497,Z497⟩,Z1205,(R u121 Z2102 121),Z2791⟩,⟨⟨Z682,Z3997,Z682,Z682⟩,Z1447,Z2271,(R u57 Z2926 57)⟩,⟨Z859,Z1592,(R Z2434 u103 103),(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3577,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1077,(R u101 Z1901 101),(R u124 Z2675 124)⟩,⟨⟨Z546,Z3803,Z546,Z546⟩,Z1228,Z2164,Z2813⟩,⟨⟨(R u71 Z740 71),(R (R Z4032 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1504,Z2330,(R u57 Z2951 57)⟩,⟨(R Z911 u90 90),Z1638,(R Z2484 u128 128),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3339,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z964 u67 67),Z1750,Z2562⟩,⟨⟨Z410,Z3653,Z410,Z410⟩,Z1129,Z2022,(R u37 Z2719 37)⟩,⟨⟨Z594,Z3868,Z594,Z594⟩,Z1366,(R Z2221 u123 123),(R u64 Z2867 64)⟩,⟨⟨Z788,Z4109,Z788,Z788⟩,Z1553,Z2369,(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨⟨Z159,Z3437,Z159,Z159⟩,Z1001,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2611⟩,⟨⟨Z470,Z3713,Z470,Z470⟩,Z1182,(R Z2058 u103 103),Z2768⟩,⟨⟨Z635,Z3972,Z635,Z635⟩,Z1411,(R u124 Z2255 124),(R u57 Z2914 57)⟩,⟨⟨Z809,Z4151,Z809,Z809⟩,Z1579,Z2401,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3512,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1034,Z1856,Z2647⟩,⟨⟨Z509,Z3775,Z509,Z509⟩,Z1213,Z2126,Z2795⟩,⟨⟨Z697,Z4013,Z697,Z697⟩,Z1475,Z2299,(R u121 Z2931 121)⟩,⟨Z871,Z1598,(R u64 Z2443 64),Z3211⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3591,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1101,(R u37 Z1908 37),Z2680⟩,⟨⟨Z560,Z3824,Z560,Z560⟩,(R u57 Z1250 57),Z2168,Z2833⟩,⟨⟨(R u71 Z748 71),Z4042,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1515,Z2340,(R u124 (R u121 Z2974 121) 124)⟩,⟨Z919,Z1653,Z2488,(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3384,(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,(R Z1759 u97 97),Z2567⟩,⟨⟨(R u65 Z427 65),Z3660,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1148 7),Z2030,(R u101 Z2738 101)⟩,⟨⟨Z598,Z3876,Z598,Z598⟩,Z1378,Z2225,Z2882⟩,⟨⟨Z795,Z4132,Z795,Z795⟩,Z1558,Z2373,(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨⟨Z179,Z3452,Z179,Z179⟩,Z1010,Z1827,Z2617⟩,⟨⟨Z481,Z3719,Z481,Z481⟩,Z1193,Z2064,Z2777⟩,⟨⟨Z653,Z3984,Z653,Z653⟩,Z1428,(R u124 Z2261 124),(R u57 Z2918 57)⟩,⟨⟨(R u1 Z830 1),Z4156,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1583,Z2414,(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z289,Z3527,Z289,Z289⟩,Z1051,Z1866,Z2653⟩,⟨⟨Z525,Z3782,Z525,Z525⟩,Z1220,Z2140,Z2799⟩,⟨⟨Z704,(R (R Z4019 u26 26) u90 90),Z704,Z704⟩,Z1495,(R u101 Z2311 101),(R u121 Z2939 121)⟩,⟨(R Z885 u26 26),Z1606,Z2463,Z3237⟩⟩,⟨⟨⟨(R u71 Z364 71),Z3614,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1107,(R u37 Z1915 37),Z2685⟩,⟨⟨Z571,Z3828,Z571,Z571⟩,(R u121 Z1274 121),Z2192,Z2841⟩,⟨⟨Z759,Z4063,Z759,Z759⟩,Z1528,Z2345,(R u121 Z2980 121)⟩,⟨Z926,(R Z1657 u128 128),(R u57 Z2499 57),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3390,(R u65 Z70 65),(R u65 Z70 65)⟩,Z992,Z1765,Z2580⟩,⟨⟨Z441,Z3668,Z441,Z441⟩,(R u71 Z1165 71),Z2050,Z2753⟩,⟨⟨Z609,Z3881,Z609,Z609⟩,(R Z1390 u123 123),Z2232,Z2892⟩,⟨⟨Z800,Z4139,Z800,Z800⟩,Z1563,Z2377,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z186,Z3467,Z186,Z186⟩,Z1019,Z1842,Z2626⟩,⟨⟨(R Z491 u90 90),Z3733,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1197,(R u57 Z2076 57),Z2784⟩,⟨⟨Z664,Z3992,Z664,Z664⟩,(R u124 Z1438 124),(R u124 Z2266 124),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z847 65),Z4161,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1588,Z2424,Z3183⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3545,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1070 u69 69),Z1870,Z2660⟩,⟨⟨Z538,Z3787,Z538,Z538⟩,Z1224,Z2144,Z2806⟩,⟨⟨(R u7 Z720 7),(R (R Z4027 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1499,(R u101 Z2320 101),(R u121 Z2943 121)⟩,⟨Z902,Z1627,Z2474,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3618,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1120,(R u101 Z1936 101),(R u124 Z2690 124)⟩,⟨⟨Z577,Z3833,Z577,Z577⟩,(R u121 Z1280 121),Z2201,(R Z2853 u103 103)⟩,⟨⟨Z770,Z4074,Z770,Z770⟩,Z1535,Z2358,(R u57 Z3013 57)⟩,⟨Z945,Z1724,(R u121 Z2523 121),Z3322⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1570484 ok1570484)
