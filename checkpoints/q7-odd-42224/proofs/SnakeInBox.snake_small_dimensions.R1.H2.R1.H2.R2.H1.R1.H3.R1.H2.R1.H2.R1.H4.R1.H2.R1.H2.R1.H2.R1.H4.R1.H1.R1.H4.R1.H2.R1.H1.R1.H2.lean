import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s1809945 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 3557072917) (lf 62129454227529) (lf 141839281831940)) (node (lf 99516339626131) (lf 12953575583) (lf 1666396739890462770) (lf 99516339626131)) (node (lf 14966595743) (lf 1513262256791027728) (lf 3342663) (lf 14966595743)) (node (lf 1035923583082487970) (lf 136903761928345) (lf 92369177608216) (lf 1035923583082487970))) (node (node (lf 40133852209157) (lf 4362526773) (lf 128108608430249) (lf 40133852209157)) (node (lf 1237015) (lf 141300197630113) (lf 208915799965756) (lf 1237015)) (node (lf 106113677893785) (lf 12544200349672429617172) (lf 3539285) (lf 106113677893785)) (node (lf 95669055742114) (lf 53332690001951) (lf 1277980) (lf 95669055742114))) (node (node (lf 86321394720901) (lf 4362412057) (lf 59930565189677) (lf 86321394720901)) (node (lf 84122774184073) (lf 1630279) (lf 141303419248833) (lf 84122774184073)) (node (lf 55528088969251) (lf 1777753) (lf 3424613) (lf 55528088969251)) (node (lf 16040468655) (lf 59930430971973) (lf 116560447045686) (lf 16040468655))) (node (node (lf 7674638256168252833928) (lf 4094074925) (lf 1974385) (lf 7674638256168252833928)) (node (lf 10671579283) (lf 8560226109437932765320) (lf 3211543) (lf 10671579283)) (node (lf 125905424130181) (lf 53332287234073) (lf 3424633) (lf 125905424130181)) (node (lf 132503030849709) (lf 128108608413863) (lf 1736788) (lf 132503030849709)))) (node (node (node (lf 10872832132) (lf 12617949348) (lf 57731139051561) (lf 10872832132)) (node (lf 99516339658901) (lf 12819292319) (lf 7986798679) (lf 99516339658901)) (node (lf 1318945) (lf 132505178546321) (lf 3490121) (lf 1318945)) (node (lf 26940786647049) (lf 1810525) (lf 109961363914776) (lf 26940786647049))) (node (node (lf 92918464454789) (lf 4362526761) (lf 136904835899593) (lf 92918464454789)) (node (lf 87421443301523) (lf 1153027620231053472) (lf 2105473) (lf 87421443301523)) (node (lf 106113677861009) (lf 118761551593620) (lf 3490135) (lf 106113677861009)) (node (lf 97318390292645) (lf 1843297) (lf 105564391079976) (lf 97318390292645))) (node (node (lf 148437157003280) (lf 12819341483) (lf 7315693613) (lf 148437157003280)) (node (lf 119307280507017) (lf 14362935495) (lf 3227907) (lf 119307280507017)) (node (lf 55528894341157) (lf 48934106603545) (lf 3408231) (lf 55528894341157)) (node (lf 16040583343) (lf 13134568224772871192612) (lf 117660629778496) (lf 16040583343))) (node (node (lf 10403111059) (lf 12953559213) (lf 141303419363565) (lf 10403111059)) (node (lf 88521223397525) (lf 22146793562) (lf 3522857) (lf 88521223397525)) (node (lf 8412526040113556504708) (lf 123709622509721) (lf 3539321) (lf 8412526040113556504708)) (node (lf 106114751766697) (lf 130857387475110) (lf 131956697071716) (lf 106114751766697)))) (node (node (node (lf 11074084997) (lf 1499191) (lf 66527500509225) (lf 11074084997)) (node (lf 117110136316053) (lf 4362477601) (lf 13872528070710259417176) (lf 117110136316053)) (node (lf 53328528744465) (lf 5704933395) (lf 3342667) (lf 53328528744465)) (node (lf 128104447402149) (lf 53332555767837) (lf 125354526933016) (lf 128104447402149))) (node (node (lf 92919001391241) (lf 8120623145) (lf 136905372803241) (lf 92919001391241)) (node (lf 118208171548823) (lf 55530236715013) (lf 8657969249) (lf 118208171548823)) (node (lf 8265006124671624773776) (lf 103367511405016791359471638) (lf 3342687) (lf 8265006124671624773776)) (node (lf 8707709976289488486540) (lf 106390194929469984315408416) (lf 125355869110316) (lf 8707709976289488486540))) (node (node (lf 11678236816) (lf 1400987) (lf 15906676909) (lf 11678236816)) (node (lf 720660063086346376) (lf 99135754527527676485877828) (lf 3514795) (lf 720660063086346376)) (node (lf 99517413499043) (lf 66526426882121) (lf 3408241) (lf 99517413499043)) (node (lf 35737416605737) (lf 129757943210148) (lf 1572928) (lf 35737416605737))) (node (node (lf 46731190542357) (lf 12684992669) (lf 8892402629997261095088) (lf 46731190542357)) (node (lf 8117414157133615939732) (lf 1810629) (lf 3473717) (lf 8117414157133615939732)) (node (lf 100616656707747) (lf 136904298930389) (lf 3391869) (lf 100616656707747)) (node (lf 132503030833297) (lf 57731273498697) (lf 1966192) (lf 132503030833297)))) (node (node (node (lf 13221666949) (lf 12752183446) (lf 136905372803303) (lf 13221666949)) (node (lf 117110136283269) (lf 141300197744817) (lf 16712007896) (lf 117110136283269)) (node (lf 106113677910169) (lf 12544200349672429731908) (lf 3391829) (lf 106113677910169)) (node (lf 1044931881915957384) (lf 14832803997) (lf 94568469331996) (lf 1044931881915957384))) (node (node (lf 900803498022609028) (lf 8120705077) (lf 7449976939) (lf 900803498022609028)) (node (lf 118209782210711) (lf 15369576645) (lf 70926084087873) (lf 118209782210711)) (node (lf 11476967587) (lf 999917878962077846) (lf 3490145) (lf 11476967587)) (node (lf 4228243499) (lf 6913040483) (lf 105565196386356) (lf 4228243499))) (node (node (lf 10805715081) (lf 4362575925) (lf 1648379043718709294) (lf 10805715081)) (node (lf 972865490711117960) (lf 119310502125705) (lf 3162383) (lf 972865490711117960)) (node (lf 95119098552453) (lf 53332287332377) (lf 3359091) (lf 95119098552453)) (node (lf 62126769446953) (lf 1062977070777794724) (lf 131954818023496) (lf 62126769446953))) (node (node (lf 83417800140907063963435012) (lf 103915996946589) (lf 974931) (lf 83417800140907063963435012)) (node (lf 6375596059) (lf 1810573) (lf 3408193) (lf 6375596059)) (node (lf 127005875314855) (lf 136903762026649) (lf 3506557) (lf 127005875314855)) (node (lf 132504104607889) (lf 62129454243881) (lf 132504104607889) (lf 132504104607889))))) (node (node (node (node (lf 1204357) (lf 11363464594523139899412) (lf 62129454227497) (lf 1204357)) (node (lf 117108525670547) (lf 106115691372719) (lf 8121147495) (lf 117108525670547)) (node (lf 10671579287) (lf 1513271052884049936) (lf 3408201) (lf 10671579287)) (node (lf 1035927981531660455) (lf 9150593986187843240136) (lf 98966247473176) (lf 1035927981531660455))) (node (node (lf 40134926082057) (lf 3691421737) (lf 136905372803301) (lf 40134926082057)) (node (lf 47832447000599) (lf 869299194305052832) (lf 1711438234393477180) (lf 47832447000599)) (node (lf 123705863938201) (lf 120960776315076) (lf 3359063) (lf 123705863938201)) (node (lf 1417261) (lf 1576312652513886238) (lf 94569274638376) (lf 1417261))) (node (node (lf 95118293082253) (lf 8120705065) (lf 7584194661) (lf 95118293082253)) (node (lf 119307280507029) (lf 56630687899719) (lf 141303889133792) (lf 119307280507029)) (node (lf 55528357437477) (lf 53332287348821) (lf 3457381) (lf 55528357437477)) (node (lf 11745452199) (lf 13134568226422340206660) (lf 125356540198966) (lf 11745452199))) (node (node (lf 1543675923) (lf 4094074909) (lf 111225898279995991999184976) (lf 1543675923)) (node (lf 86871888846994) (lf 8560262138234951729288) (lf 3195163) (lf 86871888846994)) (node (lf 99517413499013) (lf 136903762043093) (lf 3449251) (lf 99517413499013)) (node (lf 106114751783081) (lf 130857454854342) (lf 123159664394326) (lf 106114751783081)))) (node (node (node (lf 1089541) (lf 12617949332) (lf 66528037642313) (lf 1089541)) (node (lf 117108525703317) (lf 864796144030826654) (lf 7986798647) (lf 117108525703317)) (node (lf 53328528793625) (lf 132506252353681) (lf 3162443) (lf 53328528793625)) (node (lf 3288670217) (lf 6510321755) (lf 116558433779736) (lf 3288670217))) (node (node (lf 92919001325701) (lf 4362526745) (lf 136904835899561) (lf 92919001325701)) (node (lf 100615582834835) (lf 1153027620096835744) (lf 8658034801) (lf 100615582834835)) (node (lf 123705863905425) (lf 120960574849172) (lf 3211615) (lf 123705863905425)) (node (lf 97318390292621) (lf 53332690051153) (lf 1376296) (lf 97318390292621))) (node (node (lf 1302673) (lf 1564861) (lf 16175177957) (lf 1302673)) (node (lf 88520954912905) (lf 15436677319) (lf 3326211) (lf 88520954912905)) (node (lf 95119098552483) (lf 53332287348809) (lf 3457383) (lf 95119098552483)) (node (lf 8781505959783715651750) (lf 13134568226422339960868) (lf 123158187999296) (lf 8781505959783715651750))) (node (node (lf 84672462880915) (lf 12953559197) (lf 141303419363505) (lf 84672462880915)) (node (lf 88521223397517) (lf 1712325) (lf 3522861) (lf 88521223397517)) (node (lf 1368103) (lf 136903762043081) (lf 3187075) (lf 1368103)) (node (lf 97318390276241) (lf 1908841) (lf 1867876) (lf 97318390276241)))) (node (node (node (lf 13221568645) (lf 105015642742935) (lf 132506789404901) (lf 13221568645)) (node (lf 99516339626117) (lf 96718788228421268288176160) (lf 141303956185305) (lf 99516339626117)) (node (lf 53330676293657) (lf 6107619411) (lf 3178833) (lf 53330676293657)) (node (lf 792726454291169416) (lf 6510321693) (lf 131951596797976) (lf 792726454291169416))) (node (node (lf 110511187435657) (lf 8120623129) (lf 132506789159081) (lf 110511187435657)) (node (lf 118209782161559) (lf 55531042021381) (lf 8657969217) (lf 118209782161559)) (node (lf 8265006124671624741008) (lf 103367511432038939215052822) (lf 3375457) (lf 8265006124671624741008)) (node (lf 8707709974640019669132) (lf 141302345490653) (lf 126455380754476) (lf 8707709974640019669132))) (node (node (lf 5435957261) (lf 104466222497946) (lf 1957999) (lf 5435957261)) (node (lf 972865490711134356) (lf 99135754527523827993837576) (lf 3547567) (lf 972865490711134356)) (node (lf 125905692565667) (lf 48934106505241) (lf 3457393) (lf 125905692565667)) (node (lf 62125695672361) (lf 1062977070777794724) (lf 116561655005256) (lf 62125695672361))) (node (node (lf 46730922074117) (lf 106115557138605) (lf 9445818464106941382832) (lf 46730922074117)) (node (lf 8117414157133615939724) (lf 1941701) (lf 3506485) (lf 8117414157133615939724)) (node (lf 127004935774371) (lf 123709622493337) (lf 3416479) (lf 127004935774371)) (node (lf 106114751733905) (lf 57731273498665) (lf 2031736) (lf 106114751733905)))) (node (node (node (lf 13221798021) (lf 12282282134) (lf 132506789404841) (lf 13221798021)) (node (lf 7822122132367603810436) (lf 141300197744801) (lf 140754200363224) (lf 7822122132367603810436)) (node (lf 123705863954585) (lf 12544200349672429731860) (lf 3424597) (lf 123705863954585)) (node (lf 1044931881915941000) (lf 1826911) (lf 98966515908636) (lf 1044931881915941000))) (node (node (lf 900812294115631236) (lf 3557105689) (lf 1941613) (lf 900812294115631236)) (node (lf 963857191877664914) (lf 125908377215173) (lf 141303956250849) (lf 963857191877664914)) (node (lf 11476983971) (lf 122060287959190) (lf 3514795) (lf 11476983971)) (node (lf 7449468967) (lf 7181475939) (lf 125356405981236) (lf 7449468967))) (node (node (lf 11879456905) (lf 35738221912093) (lf 16108085478) (lf 11879456905)) (node (lf 1270064574955216914) (lf 128106595147913) (lf 3293455) (lf 1270064574955216914)) (node (lf 125905692598437) (lf 66526426865737) (lf 3252619) (lf 125905692598437)) (node (lf 91880723694654925561987088) (lf 1892455) (lf 1638472) (lf 91880723694654925561987088))) (node (node (lf 86321931657363) (lf 1564735) (lf 811091) (lf 86321931657363)) (node (lf 6375596055) (lf 1712209) (lf 3522881) (lf 6375596055)) (node (lf 127005875298467) (lf 136904298930377) (lf 3539325) (lf 127005875298467)) (node (lf 3691421747) (lf 66527500755017) (lf 3691421747) (lf 3691421747))))) (node (node (node (node (lf 1335429) (lf 103915996881045) (lf 66527500738633) (lf 1335429)) (node (lf 117110136283283) (lf 106115691372703) (lf 8121147479) (lf 117110136283283)) (node (lf 12819095703) (lf 132506252353737) (lf 3424585) (lf 12819095703)) (node (lf 1384489) (lf 8265118743802991411352) (lf 100065759117336) (lf 1384489))) (node (node (lf 9740061028098951421956) (lf 3691421721) (lf 132506789388489) (lf 9740061028098951421956)) (node (lf 47832447049751) (lf 1153027620231151792) (lf 208914457788476) (lf 47832447049751)) (node (lf 106113677893777) (lf 990910679573102740) (lf 3408215) (lf 106113677893777)) (node (lf 90673421238059478307651620) (lf 1576312102422495262) (lf 98967321215016) (lf 90673421238059478307651620))) (node (node (lf 95118293049477) (lf 8120705049) (lf 62129722662957) (lf 95118293049477)) (node (lf 88520954929289) (lf 179226167279687) (lf 141303352131776) (lf 88520954929289)) (node (lf 55528894308389) (lf 48934106603593) (lf 3506533) (lf 55528894308389)) (node (lf 12819226791) (lf 13134568226422340206628) (lf 1490998) (lf 12819226791))) (node (node (lf 1812127763) (lf 4094009373) (lf 111225898279995991999184944) (lf 1812127763)) (node (lf 1286173) (lf 8560262142083443769480) (lf 3522845) (lf 1286173)) (node (lf 125906229502117) (lf 119311441764505) (lf 3473785) (lf 125906229502117)) (node (lf 132503030849705) (lf 130857454854310) (lf 1753174) (lf 132503030849705)))) (node (node (node (lf 4630683653) (lf 12148048020) (lf 66528037642281) (lf 4630683653)) (node (lf 99516071190661) (lf 1581121) (lf 7986667575) (lf 99516071190661)) (node (lf 53328528777241) (lf 5839167571) (lf 3195211) (lf 53328528777241)) (node (lf 89464347790445215167578120) (lf 6241869909) (lf 117657945423896) (lf 89464347790445215167578120))) (node (node (lf 110511187370117) (lf 8120705079) (lf 128108474212521) (lf 110511187370117)) (node (lf 118207768879251) (lf 1613893) (lf 8658034785) (lf 118207768879251)) (node (lf 123708011454617) (lf 1761367) (lf 3244383) (lf 123708011454617)) (node (lf 130304007577765) (lf 106390194929471084095537232) (lf 116559775957036) (lf 130304007577765))) (node (node (lf 1433745) (lf 1564843) (lf 132507057823917) (lf 1433745)) (node (lf 119307280490633) (lf 15436792007) (lf 3350935) (lf 119307280490633)) (node (lf 99517145063587) (lf 66526963769431) (lf 3211631) (lf 99517145063587)) (node (lf 1450033) (lf 128108474179749) (lf 125357211287616) (lf 1450033))) (node (node (lf 1220629) (lf 12685058221) (lf 9445818464107210014928) (lf 1220629)) (node (lf 121506840682651) (lf 1810641) (lf 3178801) (lf 121506840682651)) (node (lf 56627600613411) (lf 119311441666201) (lf 3219847) (lf 56627600613411)) (node (lf 132503030833321) (lf 62129454243941) (lf 131956831289446) (lf 132503030833321)))) (node (node (node (lf 11074117765) (lf 104465886920854) (lf 136904835916005) (lf 11074117765)) (node (lf 117108525670533) (lf 106115691421873) (lf 17181909224) (lf 117108525670533)) (node (lf 88521357631641) (lf 1744981) (lf 3211601) (lf 88521357631641)) (node (lf 1044931881915957412) (lf 6241820701) (lf 1245208) (lf 1044931881915957412))) (node (node (lf 110512261177481) (lf 4362510377) (lf 136904835670185) (lf 110512261177481)) (node (lf 100615985488019) (lf 1459221260487139332) (lf 8657838145) (lf 100615985488019)) (node (lf 1335331) (lf 119311441649815) (lf 3408225) (lf 1335331)) (node (lf 8707709976289488437388) (lf 141302345441489) (lf 1409068) (lf 8707709976289488437388))) (node (node (lf 3288473609) (lf 1548349) (lf 62129856929895) (lf 3288473609)) (node (lf 972861642219094152) (lf 99135754527527676485877768) (lf 3178761) (lf 972861642219094152)) (node (lf 125906229436579) (lf 53332287332425) (lf 3482023) (lf 125906229436579)) (node (lf 35737416605713) (lf 127558718357668) (lf 117661166649416) (lf 35737416605713))) (node (node (lf 46732801155093) (lf 106115557138589) (lf 9445818463007429755056) (lf 46732801155093)) (node (lf 8117414155484147122316) (lf 1613965) (lf 3522869) (lf 8117414155484147122316)) (node (lf 100617059377319) (lf 136903762026697) (lf 3441021) (lf 100617059377319)) (node (lf 132504104607913) (lf 66528037642343) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 7231862348606289805445) (lf 104465886920854) (lf 136904835915977) (lf 7231862348606289805445)) (node (lf 7822230218758660702340) (lf 141300197728433) (lf 208915800096860) (lf 7822230218758660702340)) (node (lf 123708011454623) (lf 12544182333624451366932) (lf 3473749) (lf 123708011454623)) (node (lf 11745468587) (lf 53332690034775) (lf 100066027552796) (lf 11745468587))) (node (node (lf 900812294652502148) (lf 8120606761) (lf 7584194667) (lf 900812294652502148)) (node (lf 963870386419851410) (lf 117111478853765) (lf 141303956250817) (lf 963870386419851410)) (node (lf 93469629776035) (lf 118761685827734) (lf 3375461) (lf 93469629776035)) (node (lf 11879702695) (lf 6778806307) (lf 1474612) (lf 11879702695))) (node (node (lf 11879587985) (lf 4362575917) (lf 16108085422) (lf 11879587985)) (node (lf 10671595675) (lf 128107668971721) (lf 3326223) (lf 10671595675)) (node (lf 99517145063557) (lf 48933972287513) (lf 3375481) (lf 99517145063557)) (node (lf 97318524526761) (lf 108203214782563847118798918) (lf 117661971955796) (lf 97318524526761))) (node (node (lf 99516071190675) (lf 12953575607) (lf 811059) (lf 99516071190675)) (node (lf 10805829783) (lf 62128917192777) (lf 3547567) (lf 10805829783)) (node (lf 127005875364007) (lf 123709622395033) (lf 3383707) (lf 127005875364007)) (node (lf 1482805) (lf 57731273269289) (lf 1482805) (lf 1482805))))) (node (node (node (node (lf 1335443) (lf 103366241058964) (lf 66527500738601) (lf 1335443)) (node (lf 86321931657349) (lf 12819292335) (lf 8121147447) (lf 86321931657349)) (node (lf 14966841503) (lf 123709085524113) (lf 3457353) (lf 14966841503)) (node (lf 22542605918217) (lf 6376087635) (lf 105563317338136) (lf 22542605918217))) (node (node (lf 84122371432581) (lf 8120623157) (lf 132506789388457) (lf 84122371432581)) (node (lf 10256632915856673923090) (lf 1153027620231151776) (lf 1711438234393477180) (lf 10256632915856673923090)) (node (lf 123708011454621) (lf 120960776315028) (lf 3473751) (lf 123708011454621)) (node (lf 90673421238059478307602444) (lf 15034212510) (lf 100066832859176) (lf 90673421238059478307602444))) (node (node (lf 11611119757) (lf 8120508441) (lf 7584194605) (lf 11611119757)) (node (lf 119307817394327) (lf 127008023060679) (lf 3187075) (lf 119307817394327)) (node (lf 55528088969221) (lf 66526426882133) (lf 3359079) (lf 55528088969221)) (node (lf 16040452263) (lf 13134550210374361710628) (lf 116561118134336) (lf 16040452263))) (node (node (lf 10134659219) (lf 12953559221) (lf 111225898279994892218925104) (lf 10134659219)) (node (lf 85837127663781805736280084) (lf 8560262142083443753096) (lf 3408169) (lf 85837127663781805736280084)) (node (lf 125906229436549) (lf 136904298930391) (lf 3506553) (lf 125906229436549)) (node (lf 132504104607919) (lf 127558852591782) (lf 1835104) (lf 132504104607919)))) (node (node (node (lf 10000343173) (lf 103366241058964) (lf 62129453998121) (lf 10000343173)) (node (lf 117108257235077) (lf 4362575921) (lf 2039929) (lf 117108257235077)) (node (lf 53330676293661) (lf 6107603027) (lf 3244363) (lf 53330676293661)) (node (lf 97318121824421) (lf 6510321749) (lf 123155503644696) (lf 97318121824421))) (node (node (lf 110512261111941) (lf 3691323417) (lf 136905372803273) (lf 110512261111941)) (node (lf 100615985504407) (lf 55531042054213) (lf 8658034753) (lf 100615985504407)) (node (lf 123708011454609) (lf 103367511432038939215151174) (lf 3318163) (lf 123708011454609)) (node (lf 6936768500368374268044) (lf 106390194929471084095537184) (lf 123156845821996) (lf 6936768500368374268044))) (node (node (lf 1433759) (lf 1564827) (lf 16175177901) (lf 1433759)) (node (lf 119307817394313) (lf 1646665) (lf 3449251) (lf 119307817394313)) (node (lf 125905424130211) (lf 53332287348761) (lf 3309935) (lf 125905424130211)) (node (lf 35737416622125) (lf 129757943210180) (lf 126456722931776) (lf 35737416622125))) (node (node (lf 29139004497941) (lf 12685058205) (lf 9445818464107210014896) (lf 29139004497941)) (node (lf 6936696433977169445004) (lf 1941713) (lf 3424565) (lf 6936696433977169445004)) (node (lf 96218610196643) (lf 136903762043033) (lf 3375485) (lf 96218610196643)) (node (lf 106114751766673) (lf 66527500755045) (lf 1884262) (lf 106114751766673)))) (node (node (node (lf 11074183301) (lf 12752183462) (lf 128108608659625) (lf 11074183301)) (node (lf 117110136348821) (lf 141300197744829) (lf 17181909208) (lf 117110136348821)) (node (lf 106113677910173) (lf 46734814781461) (lf 3375445) (lf 106113677910173)) (node (lf 1044928033423917192) (lf 15101305045) (lf 92369446043676) (lf 1044928033423917192))) (node (node (lf 110512261243017) (lf 4362510361) (lf 9150666052579048063176) (lf 110512261243017)) (node (lf 118209782145171) (lf 14295834821) (lf 70926620958785) (lf 118209782145171)) (node (lf 11208532131) (lf 122060287959238) (lf 3440993) (lf 11208532131)) (node (lf 7449485359) (lf 141302345375905) (lf 100067638165556) (lf 7449485359))) (node (node (lf 5435957257) (lf 35738221977629) (lf 62129856897071) (lf 5435957257)) (node (lf 972865490711134344) (lf 128107668906183) (lf 3178765) (lf 972865490711134344)) (node (lf 99517413531813) (lf 66526963769429) (lf 3506545) (lf 99517413531813)) (node (lf 62126769446957) (lf 129757741613220) (lf 125357748158536) (lf 62126769446957))) (node (node (lf 46732801187861) (lf 106115557073053) (lf 974947) (lf 46732801187861)) (node (lf 8117414157133615890572) (lf 1941725) (lf 3350935) (lf 8117414157133615890572)) (node (lf 127005338443943) (lf 119311307448473) (lf 3473789) (lf 127005338443943)) (node (lf 132503030800529) (lf 62129454243913) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 1122313) (lf 104465886920854) (lf 136904835915945) (lf 1122313)) (node (lf 7822230220957683957892) (lf 141300197728417) (lf 208915800096828) (lf 7822230220957683957892)) (node (lf 88521223381137) (lf 12544200348022960848916) (lf 3490133) (lf 88521223381137)) (node (lf 11611234467) (lf 53332690034719) (lf 123155772080156) (lf 11611234467))) (node (node (lf 1206980094371930116) (lf 8120606745) (lf 7315742821) (lf 1206980094371930116)) (node (lf 1253401) (lf 15369674949) (lf 141303956119745) (lf 1253401)) (node (lf 1351717) (lf 122060220711062) (lf 3391845) (lf 1351717)) (node (lf 12819243183) (lf 59930162520101) (lf 105565330604086) (lf 12819243183))) (node (node (lf 14027071633) (lf 4362575901) (lf 16040902830) (lf 14027071633)) (node (lf 10537361555) (lf 7969930299079227113608) (lf 3195157) (lf 10537361555)) (node (lf 125906229469349) (lf 66526426865689) (lf 3408249) (lf 125906229469349)) (node (lf 106114751783085) (lf 108203214755541699262988326) (lf 123159530176596) (lf 106114751783085))) (node (node (lf 117108257235091) (lf 12953575599) (lf 679987) (lf 117108257235091)) (node (lf 12819112095) (lf 62128917192721) (lf 3178821) (lf 12819112095)) (node (lf 819750800968704162) (lf 136904298930329) (lf 85772107743256) (lf 819750800968704162)) (node (lf 4094074917) (lf 66528037642341) (lf 4094074917) (lf 4094074917))))))
set_option maxRecDepth 524288 in
private def p1809945 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16ac304c2290b8915ce11982310b2a00dc2d54571843608640e2863c8ab705d410b45498992151e33a84a08a8309bc2d0452d84ea081a093c1270bcd147e043807b0011146e23e84a50a860f12272c30d068a0abc18e864107850b8e01b82e289930e3c18d4387885e0dec24d41db855e1aba0b6c39b067d03e620f85ee8107129433a831a8017020c2f0806d0016019c04085a1072a03e42f38359021a12c40b685b503b615c42ba85730ac614d428d83af07620c6c1cd82fd061a176c2f2836b067505b61398209027e055c0b285ab0bd6100c221816c81f30e5425f80f9092e17941a0837b061a176c18d851f0a7615e42a281db0b6a09cc104813f02ca17ac22186a883b7099436a84a48017020c2f0806d00161684049827500120824331813f02a218242d585b50bd61b54201816d0bce12fc24b837b0c5a176c28f86a90a7615120b6c359071e12c424e85750ac6146c2a086b681f312fc1b384968017020c2f080bf00da03941ca809b0016006400780170412095413985b50daa12942b785710af615d42be857309fa158c2a3853509ca146c07c85e7097e125c1a083670d4103e61ca8359021a1974258831b075e039c17d82fd08f211ec1c38311061a03e41d285db0bca14b41b5855b09320b7c26483eb086a107416080010b5617bc0b683de810702fc04185bd012e02142d081db0b56090411785d10b8a1b2c36f85e70b6a0e4c13286d50a9217c425881d30d4a128c2ed857105fa103c2b9863e8a931a2425e85eb092a18841f5842f0832179430f84a50bb617bc161848902d615c41dc83df0ae615220edc0830b7a026404280090bf2076c2e8822b0b8a05c410b824d0279076e04185bd012b099c3064083817e089411b823b0b8a17442d586cb0bce1b942f881db0b42020c04a86e300120d8c0b88499043610d420f80b905961b3e1d3833683b71b841c982630942076c2b884990ae614d436746e5897a17fa371c083012a1b6c00446e1895212c42ff85f08dbf021404c800902a21b1a36cc43108561b642f846dd893e185630a84668db705c430f46d9888617aa36bc0dd04a51b5622484470bd61a242f846d3824a190a276c2c307bd115e0f781df00a1076e1f58185083e10ac21a85ef0bd6176c1dc844306c20bf424e85710aea15cc2b185350aa215041d8846708c60f14085811108ae05240ed84ed00911b462a183c28d9f0d041ba83710bb6179c17e86cd821a0ec2352c375093210a421785eb0be21b2422186a50c9312742a1c6490a851b2e1b884bf092d1b2609f8143028a16d42de86c784e60822362c2370ba11b0e048820a8d83025c10546bf808e06ca35ec381092d1aee10c85c48a270124289856b09b11ae60bc82168d6f0c6c23d83c48d6b0bf41d846b3816e086a243c4870b89139e29f84e68d630c3418c46af87720f0a356c0b306791aae1c084988d4b0fac20e86a507891aa6157840107951a9e1c8869e8d4b0ee42f746a3877211141e2462d868218b2350c69b06351a7e1aa869e8c5b0dec1b385db0bca0abc316469f855e0c8234ec36f092d1a6e18685e48d33120c2f746978166086234ac0750639031606281928d2705c410b43d7857e0f5a277c0470369133e27784cf0aea1292348c4ad0be51a3e0b083d587a20bcc1ea455982361562346c40f05fa0b52345c0b30435038e129810301c51a262118687897a1252291c57d0a451a1609481f305511a0e13382088d0310ac0b081968cff0174028467d87c60f9c0e3845c8a1702bc02841e583ca014215ec02d057a0b8a0fcc1f903ce0142263c4c70a160ba233dc3b9078919e6169805705a119de08f811500a10c7e1c7831e8ce3071c0e08198863f19c4101847f09420c7c33ac5750ce7158c28d467189de19be26785750941192e07e864a8cdb055c10446338c66119a286c50d05d119ae14480508cd30fac248466785120862321c27f0c8507760ee8050842b05d414382148ccb10d432a46638416082404085f88cc309ec149465f833204dc0cd465d89620e3c1d8465b84fa086232cc17500a1195e0f281988cab0e0424d44f389e6080a329c14f032d19460ab81ed83da066a327c179032d1936224849e8c970edc09846498aaa15da323c171043519161dc83ef078d190e14080508c83150c2aa851c8c7f1544233463b82ea18ea0dfc1bf0c7b03fc028463b8506085231cc1e302ea0662269c4d309c918de0f180508c6b119c1e586338aa214fe2b9853e8c630534104462f85ca0bac171462d861a0c72315c209041601f43044629872a1292271c56d09c5185e03e820a8a33185c28c462788521262312c37700fe0352311c5630a8118861b184968c3f085c10d81050175187620a84948a7314ec29c43cd89260f34194461b86f2126230cc5710c2f15cc29a46158c0e1542309c085041518461c8810f075d183e08782928c1b082410580850bf1182e20b83e48c1305540b3800889eb134c27a44f389a213ca2acc12b00a112062ac8480841f025c10744dd808606d2266c049099a1372226c44d02ca0f42268c4d10a3d181e2b985708c0b0de424b460382a20022300c57d0a8d17fe218849489e313c42fec5550a8513ee26984fa8bf715cc28c450f80020ba4264855b0a1d13b626c856b09d917e60a6815d001117de20d8179033117d6110822b0b05) (q (ReplayFast.packedGroup 6 0xf940bc82170436041419a841f09321df40f285f70eea0f9a3bec217039211723bdc161029e002219ac41f093205e43bc833504351de60bc8777883e0f9a3bac2d905911dce0aa8208841f09e41074771863a11ec1e1476f83e6078c3748051043b02bc10e476d81660d9419e476b815e035a226c0d901fa0352209c41308991c1e09287068dfb07d40ca40578dfa03c202ac05500ae119a3b4c12105551d9e30384a48ecb083400780388ec70d8c24c476186c60c9a008c01100711d7e303875d871e12d4250475b897e126a289c11309170d641c783ae86070c0c1d085128147122c05182c30dc10c9604583248e2b0f0c38a82d08ea30c4c3a884a08eb310c425e849a8eaf10ac24c4755882a12623a9c01f01b11d4630385248e9f136c28e474d83a6185233dc443028a19ea3a5c42b0929185630a84a68e93111c253474780da03623a2c145028e0f2a3a1c4350e7d1d0621e849e8e7f0dd424c4549861a0e3c2a4473d861a01d42644733801e005c0cb43d98e6614d2009c42b03d2056c0cd84dd07b2004c01c473b86d61cba39cc063014d1cde1fb82c305a91cd623b811b823612422a1c20d041604fc12a83c50a33150c25344d78122083201fc4cb09ae00fa23ac519063111b623a846d0382117a0c3c3f10772061a399c5fb0635061e29285270a7e136426d83c705a6061c1ef47318c820c622abc39105fa0d5425c810f0762155c233472f886a12620fbc363066d07960fb81e48e5b055c395c26d04111c9e15682de8e1b1c3410c472586520bc4193469f8dd2085c10c817d0a150c5e2208724828f17f42bb849e82830d541c784a10aea188c339856f055e102434f872b0e4e0c6421f847f08f20c4418b82e90282051c000471388921c4a0bfc3e707c6071c0bf472b855e10241e1847b06311c9e187838d0e4e1282351c6a30b310bfe1a486f682230d6417f81110cb91ca61ac84c88e4f15d433983188607044c1c7830289bb07bc26e472587761c4a391c47b07bd1c860bd83e48e3f0594363471d8e06167a22ac45507b90ef6155871d054d0c0e18183b0828305041de831703e11c7614281f889cf139c0c643cf883a0f3a38dc429079f0dac24c42b985720f3a38cc2ab054e0a1422b46cf8d9e0cf238bc2d3078e1c5629f85028e27050c1e24711842e086c082870f80ce02ea386c21b038a04dc0c046cf81721b3a2abc5390aad1c2e1ac807107220c6a31ac1c503010f4620a83d088cb074c22282fd0c69114e22984648e130ee41ef47038126020400446a9888a1aa236bc15104111a8e004856d8102082a2b5c4190929158e0a186a28aab075c2334531882a0f5205ec10300d202f2266c4cd0a61154e0cf814b02e204f2035c07f015601ac0688215006201422a5c27d04d20a8c38184568a7714bc17c81b105ea0caa297c2f705e60caa286c69902f600220efc0dd0512094a014c02900c1038613481df03de13da035c0a901c201aa27bc6430dae0142000c4f700010126297804889fb15b428644df8ada137a265c56b099513a627e84e889d713f427545058ac61412294c53b0a51142629d85088a0f15542a944db8aaa152a26cc5550a0d012626d804889971364024400189960002080c34d02010af61bb82bc8c970fbc33d457d80be192a1c3c4bb070d0b8e16382e2890309f415141bf80ba06fa0f8c57d090107860f881e100a11c1e08b80508e0b02e410c4703815e086217cc2f705f206c2380c55f0cd10ce605983388dff035c01986e887eb120c1fa849089ff028406944c7898e13fa37ec2f901dd1bee03b85a08ac312ac2f8411b8ac2158c08d431788f60c5c1e346f988760f621e9c15b07a51bde186831a8deb00c4379c6e90cb3086410b80af0cb11bc613585a08ddf08f42d546ed80da151e2a3831a813f005c04f46eb82f2086a374c28505060142373c0b30cb518de0f986368dc702cc06b46e1861a0cc2212c2fd08cd0f3e21283ce8d97052c0cf81ae8d5f067c09e431386260e74197411b8aea1272080c485095a1242067c48507fe124201dc381086a00dc173400b820203f400585db0d5e17cc01d86cb0bce046c2ca8353019e1792365c34106960cec2f246a58bde122c2e2403b80761a92246c5e5091a171235dc41f09291a9600586cb00b2174408c803900221a9407f85d1023203f42ca82250d751b7e12b85bc8d97016400780cb007100ee00580590076179c08d85950072003c008820d046e16f2067c367067500ee0058059007600e40078011019e08342de40cf807608dc2ca403b8016016406580cf0076004410685bd022b08d42d54109882a17ba067c1150b42033c35785f300160404084801f09320e4c2ed83eb0862107c2f885ef05960bf425c83b10a6e158c28282d505860cdc2f246af81fe03f435786cb0ba11b5615785ea8d9708b435d46b7848616aa357c00b00b204642ca8039001e004411f86a58b7a19be13382068c3f09642e84573848a16522acc5590bcd1446337856085d31444174400b801617cc07f80fd0ae61aea005c0ff01fa1aec30f85d102321654112822f0b7a16ac21a8495097a0a7c2f8800b0415187e07e861f006e165407f8219045708ac2e2466d84aa096412e85bd0cda16d2350c4990c7f125c21784c48c7b03f407f82188c3f03fc07e82190c3d18b611a85bc8c3f) (ReplayFast.packedGroup 6 0x13402580610e0e0a4c195828b06c61c3c10d40ff8c86093c07980ff02650afe13880470d95083e0a8820e852713ac045c08b09ba067c13882f305e20bd40d881bf049e03ca045c19f04e2094c3928399008e0374045809706460ab417982bf0d7e06c40a581e108ae13b414985810b490a4e14984098812100c20785d6881317a420485d8852709042c185910526164a27bc443079513b62c085b889d70adc26ec3990645129e1b78381059109fe13f8252870f0abc1c3444f889e06c2245c3ef0921046e1c78357023511ce157835b0ee10126024854e88e3181c24e446f83ea0aaa232c2ab054e0a0614081f888bf06740d74455872a0c341a28546807f022401f444b82961aba1ecc03101a1004e13b8012870f050c1c3429389660a4a1c3c40f08c90b4e24482d28527096414941a187e206821b5c3f90cf50ba600386da8017016400540a3868a028a0edc3f103b50ae622582b8858b09dc26e40f18a1a121a022c27101ee03c402280df00110006187831100020b1209dc13b03010b1628082e9058a11521a7c2750cc50d2636a85da863b0ee418682c3068a0abc1ef874f06390b4e1a282c3061a0ee41f882af078e14f42a285230a12134419882d3063a028400f806d01a90cfe21185f0860717c43cc84310935002e005813085db12c425142eb85fa0fdc16842d9884617aa149c4430e890a3e0bc828e852309f410b428f882e0f9a02dc6e90e0a014201cc05b0072065a125c175050e085a100c149088a178a05bc76306c6107c16586ce802300442ca878b0b2a004405b858e83ab0fc438441c78c0e128a05bc0b70bfe12ec218802f0932071c1c281d50f1a08341058431066a092c19582f305d60802125c52f05da0806125821702ea063c22f8470816f10c43b185e10b2a17fc25d84a9002210c4017858f0ba2071c05b820103ca0a2438240b78bce002405b821b02f20b2c147839b0a2619b43af8534838f05340b8805b038d0a3e05b833e84030574106800f033507fe1f883b909d907560ae80990419073e15783c6838f1d940cb41058436041410b41b9820e0cfa0cac58d0b0a161a008c431005e12f40fa86bb0372117c02681c70ce200440ca41b988de0bbc23941a78a521512086c36105fa12c408641a584c2052410141a1871e14640ed415b8c0e1282086c10d07260ec430c84a28227110c0a385f480a71c8c198402f8b2a00bc089858f00a6179a089c4350932044c3a1815b0b2a00bc1a0836b0b1e17842f2858b00ea12a408185a104c615220adc02f0b79044e2ca802f0f2d02ee03480ba820709f4135821702ea05c439e81e903e6068427b4081871e07fc10084a70cea1322039c10f07220f62017c435005e12a424a402f805e1cec21a87430692174439d80530bca17842f382670d0605340ae81570101014e21a837b0eb500fe137820a805f0a340178461086a040a017c435092a1e642f8815b095200bc1c385950bce1d0c2f081cf071e0c341a78113027e057c0ab85eb0b6a112412e84a70af615d42bc84fb09d619cc29c8293034e0694394870b09160ec40dc805300e60e8401f41cf868608342df820882b71cec2f2402f805e16542c5815b0e760b642f2815f0bd610d424c837b0682055c3a184a9059e179c3cc828f052216d42f08449039e07541c784a70af214e4181848a85b307342c5878902b60b6421a849906f61cec017815702be05343a184a90b2a04fc2d685eb039a0b6421a849906f61d0c25485ef0bc21d241c783950b3e1c742d7c275041516b62d885ad0b9e075c2d945ad88860ee41f685f50a8a188c26885750b5a171c2e485cb061a0e3c394806d0a8516b6221828f03ae129c2d7838f0b5916c62e681d70b61056e3c4858b0b2a00bc2de82370ba216f40e6815b0f351cf613587070545056e25f8743095217842f3815b05b217ba0adc38f06b204fc0ad873d0bca1c6c2f58749888619242fa415b827e147433985fd0aea17d42f5815b0b6a09843a442d9886a12640bc819905b21de23cdc5bd046e1e662ef85d08f1316543c487978b7a1e5611285c48f270a8c0e587068f131e243c8c4350f1f12641ba85e08f1b02140044789886a1264017858b0b2a0d041bd836b02ae05740a6878904ce1e2e11585d08f1317942f384a90103082c03685490b6a002413280810b411e1e13e82a48d8b09d42b645f58886178e1dc83ed07890f661ec83ae8b0b17d42c2402f805e16522c7c6c50b7900be01787430f0e10d424c873b092a0dec25485df0bc217942f385d1051e08dc2de858f0419177e25e85f08b7f09542c7c06d0a91040e24c858f092902d637480b4805f10d40e6819b005e0654081858b0b7e1a0c2de82250b8a05c40ba86e9016a00222dfc4610932163e1bd84c484f309e4103458d8b1a1e2c2df458d846e1e2205ac0b500a1162e21a849486930d042c5875b0b8e161c1a485c88b17162c2c685df069e17722c6c3590692178a2c5c58b0b1e0d0c2c6478b8b7208942c340b5816a08623c4c5f50b6d1e1e1a0872e8f0b10d43c1c0370335040e21a8035033502ee08180ba85af0f9416b83e88f0305ec10d476181161d822d4c0d3001e035a1f0c3e1059516063bf85a9046e16023bfc2350476161a3bec7750b5208842d34775846a088c2df42ff872a0bfa02dc19500b6065a19ac41f02f2))) (q (q (ReplayFast.packedGroup 6 0x83409f85010bd605540b38009038702ac0e1450187720abc25fc731078d104e12a820b0412030c38643e3826e086a0c3c2af030d070e10d8635043104ee0e1813a86670e84199414188260f8c0a085d08967101c248448d80fa11d6046800882831adc0a0446984aa081a209c4130ba111461c880770ded104e2de8239028311440a083e382f2086c05580c307a317e4106414188a217cc01f84750ba2179c20c849509520de425383810b56176c2f085a1021e0e4412f83d1028217aa1e8c419092a12a4259841307c616d423481d107a2059c004815b015613e4330821888eb174401f85e70702129c1bc844f06de0d042f285db0bc216842f585f1061a043c1c882af08ea0f92228c0bb0be605e42538776889f105433e440b818e102a20fc36f0be5102e08f85708813126424b841909890f5e05b85bc822b191c004407380ee01ca05bc3d7022a02dc2ca83e1890a1794373848687af045414dc2390ba1045608a85f283d7007c03680d0835f04a408c8050822b02dc08a81af089e16520d7c0b70b2a181424b834106fe0e0430e8495083207aa08ac115016e06bc2ca83d70d4a0dbc059833d0596086414d86fe835f02dc08a84bd097e10240d783410b2a0e041bc81ea835f04542ef848d081212fc2548499079e0fac20f840b07c2179c20581af044616aa1f0c0b3067a0f8434541af8b8611442d384430c9206ba246c5df091a1024254849905e20fac2f585ab035e13ee2218146891b02dc2ca848d0d3e04a42a58260881302dc25e8755082a10242ca44f18a060b42276c36f093513ae17e871489bb07942fb44b382f60f9a020c1710ca500760b08041003911de23b834306aa175223bc5dd0696174a235c03300a1045608a85f30d4a123405b859506de0bc43be445187120e3c1c985c10ec2167208ac1150be602dc228840b06de02cc19e849908bb107c21a82ca88a30f5c20f81790b2a0bc425383e6889f1a741eb4115822a1742205c0b70b291026253867c816f02dc11fc23f0be50fa627883c885f30be42f484050bb10be620583ff0bad06be23b81ae83d717ac2f085f10bce07ac17c85da816f02dc1f4823b07ae188424a844b0b561b6405b84790b561d2c204444b8bb610d42d544098bde17ac2f081db0c820a2a1f4c0b7092a107c19543e589721ad211bc3cd0ba102de3ca832b095211e411b85d1097e0f3405b85e100ea0d641c7854704c60bd608185a0816f1d0c17a80b707af0e642f742f5883e05e417a43cd897e179a1ccc4890bc90cae11d85aa85170d7414542f988f207061c781c084c309842da41af828a110c1e240f7808e06bc17c801701ed0c9e20b877b0d1e00e217ac0f507cd0bc620f849885370a6c10c428b855e1a52143c41f0c35077e16182ea82bb05740ef424f85860cba10bc447093d083e09082a283c3024430d83cd0419077e046820683830abc22183190cea12720d9c0890a5906b6055821a833f01b409f8206832b055c1034153812e16ba07fc40105fa18ca07ac7630e7e0b22025c1050496014201ec2710dae012c01e85bc809709c40cf80470096077c07f8271008e067c02581df02a6116c07a86d70175060e2d585d1048617ca07ac27d01e9052e10785f0809709c40cf80470096038436581af02a217142d582230b7903d60cf8271008e03840d781370f25012e138819f008e012c07a8183037e06540a58153036603740f04195809616aa0c1c6cb0b5503d60258271033e011c12980dd0329012e0c28271033e011c0258151035e03d409e4133871e11c207ac1bd030502760448206807b0bc401e81330ef900f609985ab033e05ec09e803d035a07040ee819f02f60a2c09e403d85ea0c9c0cf817b027a054413881df007a011c0028007042e0a1c127805101ea047c04e4327833e09c417c42f5833e09c417c8271008e03cc127821782f6085a178c2f1033e09c402380e105f203cc12782a285e309c40cf80e10266011c0d78151024216ac2ca82bf847616f20f5c1eb0be10a4e11d859483d712c42f341c184e2067c0238151036203840f582930b7a067c0d881c10e420fa420e82c90d161dfa149c151033e011c13881b101c2012a145c1510b79012e3ba804a841f12cc2e841eb88320f94235849483c30bdc07941c1838211720eec23d0be5012e2db82290b7100f610785bd007a17cc02586ef026705cc225404b833e09c40258253008e037409981958b56054e36581eb03b904ce099820f04e2012c0a9819f04a603740ca80e903c2087e12185d083c3067c138825301ba115c1514195808e0e6413883270a5e0cac29d834103660ab415b81e1027e102434c85610922157c29f81950c8a13dc2f64195847a16ea099c03d0be5012e023804b041e06fc15f86d3017716ac31685d0807b00f41ba829281170b9c16f841d059900f601e8371011500f601e8379011500f60cf8271007a094c02380dd017603fe0f0844e817709c401e8153041e067c12980dd0266174405d80fe82a7054c22883d681ff179c25a85db0be217ac2de82fd0886100412c86dc8177083c07f803d04e2067c12980bb01ba04cc02381cd035e04dc10f81948267115c29d80e9054500f601e8047037e012e127804a81ff0d8c149404b84e20e64079403d808e067c0028271057e00f40d881af026e0e6417980ff05de) (ReplayFast.packedGroup 6 0xc3c2a343b184de1b021d7c01b00110e861bf83d70015059e046816704190006186800081b7053c06d439d87e214021cdc34308a10b8e21082e2800311e4000438b87161d4208dc4ad02350d261c0872e81ff12e407f409d84aa0272022c03d00890b8e1b682e284931224124424f8912093a0ffc48903fd0cfe25e846e863b04a41ec419584e6065205cc0b900a1060e01f872d0b31051e0c1835d063a04fc0a3432f802e002218ec4010306083403682fa80731ccc01c41478802051a17dc443055e127c2ba86730c461dc2175c03101b1051e1578443028e13da12bc15704ad0b6e1ad8490849f0c341a2824e84bf0e34250424987e20c720f6c30d068e0c6a0c1c25500c7097412f81830412018c00b872d0c621a8a031c5970b4600f4381405d8ce60c6a005c00b0b8a17440f685f300c60174108c2290b55043e1bc872481cf1b6430d406383da17cc2f385e100c60d041aa80e680c707b42f982110b7a17842f3838f0ba212d400585c5049215d42bc86730a7208a42d580630bca0c34264831900da0ab416d85a1021e0ec410682fb02be00ec1a442db807e16f216cc26d027b185c105813d041109e60b2872a84af022413c42498eba085612f818301121682108c00b0b8a08842e841ed8ba2002c11685c4838f02440c1409d84be09742d0809d0b69061e03e820c83070954105417f8056066a031c36f00c502760ab809c82db100422282fd0aa90576318861702ba00220a0c15f041103fe22281d701fe1aa2066c0cd041904f60468602817704fc2f14065883a1aaa00ec41502fe0f9c09b85308017002c032801d00bb181402e861a803b007400581150a2616f2039c0b30082191c0394065801617442f3801d0b5602ec048820b048617cc302861b03c212d41f585eb081209b42f785b5077211242a183930a81003613685b4801700742f0800d0016018e24c849700bb10c4262404b8d5a1792005c5e1001a0074204801d0bc2003435085e70bc200740068065017612640a086ad0bca0d0c09e85a107221744087800b0b5617bc03185db00960284069821b00da05ac18e85eb084601720a0c2db059504f624c85ef0112083402086a100ba04fc2f285db084601e616985ea80cb00742f0800d081200742f385e1001a01942f283430bc20074006807901cf1a842ed40798bc216ac00e85e70ba2003405d807901ce01b403285e50b420e440878497093217bc031804b0142086c0b5831d05b21312073c5e70b420e442e8810f001a007424b84990bde018c10680d501b2010409f80a10afa1794186804b0bb610a404585eb055a0ee425f4079807e02ea031c3eb0931012e16186e10a46061c29985eb07ca0cfc24c400d8ba2179c00e85f3096e060c289800d0b42043c1c88063006200dc00585db00960d5c1fd84910aba157c2b385230bf614e41d7839b027a179418682c306361b8403684fe80c7144c2de8183003a029c2fc85e70be600342d0839106ae174425b80e70bca0c34031806d011a0c6c00485fb02e2157c334819680c7144c2de8183003a0502006c5bd06ae174425b8211017e039404480410bca0e3c0b68031006e176c006804b8bde05e4025400d861a0fec16184910aba157c29185fb06620cbc18d831901f6018c006873900f2137c270416d8112050605383d0827b02cc19d411581221c92073c0b30082191c23a40db82e21a4c124813c814f01f405580d4810f10c40f640738c4a01ca03dc4170ef6193a039c08f0011019624c86ad0c7e0b2a02ec4c5092d01661dc83f30e25010605980d501a601642b8401d8282104c2f385d10bde05b42f2805d008216f400e807d011a030c08a401d808216f41bc85e1061a0e042ed8341041a04fc0af85eb07e2140400e83910b4101062e884b50702176c16183790bc20d0410880bf00ca168400e80c300f500761c085db05860de42f08341042a028406486e10a4a149c29f84d909b601cc00e85eb07720fc415781ff078e05ac043401d815e02ac020800902c21a040cd821303ca19642f8801d055a0baa039c42b086217ac2f882af05d50196186810f04ae01dc1c8807306360e741d085170a42148c26986e101ce019405384e109c6036a02ec141082617440b685e50bde179c1a085f3096e144c2de844106ee00dc2f0830d00ba01b403e8089011a17e42d08009072205c4281405d8826144c2de805d01560f4202ec4130a2616f42f981410bde17440b685e7096e110401b80d10bce104c0a085ef0ba205b42f984b70a2616f422083770bc200dc01f85a107220d042b8805d04be071c0cd815f0a22122c2f541c787d610cc21684910be217ac2af8443038d11062f985e50bce0d042ed838307f60b0c048820d027e055c0af85b50bd60ee4248855d0abe148c300853f062607fc1ee864b03761114220852989fa153422c45138ba2080611c85f2837317c410085b482db17bc2f3834101660dbc1b2836d0be6178416585db096e0fec24885670a72144c0dc85a102da1842289c5f30a1b08e42de45038636065c2fd87008817023410641b9811206e210ac11f042a19ac10c411f8062047c0684087827e065a03dc07b010e04520dcc0b30432086c20581c501a200c40dc8050882705041a080bb0bce17440c1836f07020de42f285db0bc20c3420984b5071e1bb42d585ef07fa)) (q (ReplayFast.packedGroup 6 0x158411e800704ce16f2078c0b7090a16f42f2836901e1059610881d1048e16541a081d702ca17841a385e5043e00ce059812d01ae00cc374869682cb075c1a081d102c9075e1a0821103a2091c2ca85db06a20d6c2f285e101661db4165821f025a14bc06985a900fe00220e8c2470b2a12b40e881d706820d5c1a685e10bca0784108c2310b89078611e85bd012201020ebc4b3092217ac0b3c40d0822059c2f841d1848e165412183e10ba103c6243868b016601042d4807d01e1059e15c85da82cb0e5c15b832282ab0dc424b404b809614042a384e102ca00742da404b8bb607842f0804b03a20dbc2f28155041a0824036808904aa168425a845482ab059c0aa815f0a6200220e8c28d092e126421184c28097176c1bf84f1059607442e2837f0eae13c40e18167001205540f085e1092e117c2f884a9041a01b404485a1072a075c2ba86730306012a0ebc39507b209e42da41d186fe1d5c108401d803a06862ed85eb007e16840d084c90bc10686254825b034217c40eb8401088a155c1bf839507b214642ba85ab0c4614e20d0c2af0952117c1aa83910892128c0d08575083219cc24c831906de1a6a00ec423003a059c2a18008803b0784247818702be16ac00e81c30c1100762d585f30bc20a640a381d1003a185c27085470156086412a84a908be09ec1c7803f02b6168427c860e853317842e8868909c217c411b84470d8a168423782650aea19cc14c85470b290a66170810d0bca1c6c2ed421786fe125a0c1c30d068a0c6a0c0c1370301050614781790d660b2204dc1790a4d001e14c83bc800b12ac002815f062a0f5420b83f50abe181c003809b028209540ad83950306095410b4469894604fc23444c182be061a25cc41d09310d9e1b384968827110c26243a987ee104a0b6c4b902d9013625e844080170134005438387520e0a098c3a902610e161d48384874f0ea41d3412b8256179a097c12f0bcd047608e85e6825b04b42f3436986d2179a1bec37d0bcd0c2e18585e6876b0ed42f343b7876e179a183c3070bcd0c1618285e687670ecc2f34397872e179a091c1230bcd12ee26085e688bf12ec2f3437386e6179a1bfc37f0bcd0d9e1b385e686e30dc42f3437b86f6179a128c26904a10d4e139820a83530d4c39b411784d2045c383845708bd03860d480e087b7146c1ed40c5835e05d4062863a8acf10cc3c145638c0e09943144555829a05cc20d86fc8a9f05e414842eb82520baa2a5c26708a115261c086268a8f13c4253844e8a33125c17884a90a32076a2a1c15507a915062058008803b13c4253801c8a6302ac298453b82be1a0a29cc1430d510a6614c8119823207e2267c3650081102601880d6861306bc06b407380e60b2c3b64299877a0a9414181ae84e31ba415441bd8532087431b40538a46180402940fd854e06f407e867e84a307bc228811908ad03b613880dd01da115c12880f6806b10cc184803481070e5403b826301060f6e2678202810711fc04141c1871e12c420082af0886070423d840883870f6c0e145338ad617ba298c3db0e19019603285ee809f0f6c0274197832e17ba147c28f0bdd01ee03d85ee889f113c2f7401d803a17ba297c7810bdd149e30585ee8a271ae42f744dd89ba17ba171c2e30bdd140e37585ee850f0a1c2f7413b87b604ea178c2f10bdd0c9e19385ee85af0b5c2f745018a6217ba19ac3350bdd11b61ed846c879f0f3c2f744ff8c9e17ba27bc6bb0bdd13c63aa85ee89c71a7c2f7417d82fa17ba0bbc1770bdd05ce0b985ee82f705ec2f742c7858e17ba0bcc1790bdd106e20d85ee882f105c2f74421884217ba20ec41d0bdd06061ed818087cf0f9c2f7445b87b6116a166c3db059910de1ed843685970f6c1654419883217ba270c61d0bdd07061aa84b1038112fe023845701ba12fa26fc037016609ac31d81ae80c3018402844c58af21272261c3a909890c760d780c70c7502d618e86470c7606bc05a80d100560022155c3a9098509ae1b686e281d303a412241ef85560a9c0f7864283cf111c3a6412584d6119409287070c86079a107c26b04fa083a26dc707048a067407581b083c3078430241e783ce0a92269c2ab054e0a1431b41c3800e070a264c379022912fe138824501e5122e1c08037089911e6303864c88eb110c20083c2878b1cd41e24197806e10840cb4073806e0d94039446f872612c41ec445185560a940948642888310bc32a443f810a1c92209c4a908ce0bf411b40938126104a20ac2c30e2d104e2b6877300111026368849c87cb056c27843d9888e0f4e13284a284ff10fc24e424584e21c1c0ce827e82d310ac1e9404f809e1c420a3c5e100221652054c36f0ead000e0018007015205a403e80d0801704ac0d7800a8093012422c40bf87260ee41f8854280c7110c0864011851a004412a824100c6163a008c2450be602fc12085ab005e0044146858f028e0f642f54147848a17cc05f82410b560044146814b005e176c2f881470b1d0f662ed814b0e9605040af875704de131410683670b4201b422a85e485ff1cb42da42e180e20bfa01ac03505c10e8e1fc8562809f013c0c040fb81f60e8a187c30f063509260b5824885f710041ae82fa87a310cc1e843d7880a0d4424843d1806e19421e4c47d0791013e388804f038a1c3c10c43c7871a) (ReplayFast.packedGroup 6 0x165400885d1000614ec2f54003800216542e28003055e176c02b8001005d000e00286730aea1714000859500061684005807100ae00042ca80110ba2061437284950be2021e0e0844a80e300042ca80110ba208cc2f985df0e5a11bc2da400b8002165400885d10b8a002c1e680568017002c29280010b2a171403885f302ce0d9c27b85db01461792038c2330b89015e11985f2801717ec002c0010b2a001400185a0800b01c40ae400380021654008834f0ba1000604385f3016a178404e85db006e00041a0834706ae179400184a9026210cc08d830505ca0b1c179846c800702742ed80050bd605fc05a85e1013a176c01b80010682021c2f98357011216841ca849d010e17cc05a85e100020d1c2f2809d0bb60d040b98357006e033400285eb0ade15d43008623015a01f424685f90202171411685d1025a035c05886370f06064c210816b02de0ee41ef805107860b041838726800302742ed8037019a021c2f980050bd602d42f080010a3a19cc2fd85fd0aea157c001837d06da17940058491019e0fac1f785f1020a05b41e885c50b6a08b42e88555035e1234068844901aa02f402b85a081ab0e441e9400b810e1a42001c0cd010e17cc0b98491026212b41e885b502e600dc04385f3000a17ac08d82ad089210cc01b83cb078604fc1dc856709fe07d410f85c4800302742ed8037016a178406a82ad0006002c08d8131011216841ca8000811302240914131810e043e2b085f2800302742ed803701aa0ab4001800b023617c40b980b50bc200142f582b3019a021c2f984910aba1804087806d091a067c0f6831b026a0eec2f2800105c5043e04e85db000605cc087411b88660c14173410f819a021c2f980050bd6065c248400b813a176c0018173016a178400285eb01aa0acc01b80cd010e17cc08785a1072212b4248855f0a7e181c13f819f089a036408d800b089204c40ca85b4833f01b4246830f063604d4188850e820309ac059819e800702742ed80870be602d42f0837d06da1794001810f0b420e440f6806d0201067e0058570820302d42f0810f0b420e4404385f3000a17ac2568101032f157c29f8607023605fe22484430b6a0f442f8411b88d20f12087c0cd010e17cc05a85e1033e046a001c09d0bb60db406a82ad006e021c2f980050bd60fac1ff83ef078217c4082816d0b8a000c2d080890cee034405e821f00af19dc044827500ad000e1e885b5016a17841b685e5061a0df401b80cd010e17cc00285eb072207b40368265095a128c116856f0aea1744291862303ea06bc3c1817f01a2000c050805106620b0401a40d5813a176c05a85e101aa043c0b9c03707d600142f580870be60fbc1ff85f102da03340cb8173091a113406c800b00a1065e04385f3000a17ac1ff85f107de0fac01b8197033217e40f2807d089905b60bb8656821f0df41b6838f0d621792082c179020a137206ac09d0bb600dc06680870be6035408785a102da14fc2af8491095206cc25785d08367095c044800504ea14b409087690bf2000c31b416d811200142f583cb027e09bc103410f813a176c05a85e102da02d42f080ad0bca0c341ca8318815b00dc04380ad0be5035601b80870be602d42f0819f0b42043c18c8321061a01b42f280ad86da035405980ad0b8a08b40ed85d0833f00142f58257089216d2087c0b5072a178204ec10f0abe181c29f85fb010e17cc05a85e1000a17ac0cf85d1095e027428883950b42095c32685b4833f021c2f980b50bc20d6c00285eb080a0abc13381b30b6a1124239819f079506ce05a85e104ae06542d0816d80da05761ca8320821f021c2f980b50bc200142f58405019a0b6c254810f0ba207442b0410f819a021c2f980050bd6101405a85e1095e0b6a066c0870be6120c242848702f21a2c2f24087816a178400285eb0692176c0ae8255021e06cc2da82570b420e540b685f1010e10c4066849882db0704221816c836706cc2e880050bd602d42f083490bb60abc0d0869d092e17fc27b85e506820dfc2f883ed07720b0c22284ea8367043c0ae8255016a00141a485db0bc217ac0d982730dca16842da85f1072a11240e0816d86fe1462087c15d021e099c2e8410f82ae16d409f80b5000a0d242ed85e10bd6068424b85ff06fe03fc2f840b5812202d408785f2816b135c0ab85b50bf204fc04880050bd607bc05a8115099e02ac2e8834106e60ddc2f28503096e176c24483ef07720b0c1eb855d0abe159429186010a7e141c18981ff07ba192c0b681bb087214a20f7c5c503de087e11685d083df099c0ae400582be001426b85e0800b00140af83d4800b13040af8541085617cc21685db06b6109c2f8815f041a022400241db8bf219ba0bfc5f90ace176c0ed8555083605fc00440b580fa02ac05a41eb858615bc2ba85230a0a19cc3708737030602840f541e186fe1d5a03dc503015601ea049c0930b5d075e13383bd0f0e18f40fc4123824603620e8c1f50a95059e21a837b0935059613e826d03de0a9431e845681e304740978050806709a40f782a5025e190a003c16502ce090c2e8800703ae0d040b2821103a2091c2ca80330bca0d1c2f082bb047a16f40488328800f08440e882470b2a090c2e8812d01e2001c24841658422074412385950bd6059412185d1025a03c425980078952)))) (q (q (ReplayFast.packedGroup 6 0xe0424b86ab085e0a340208009091a00b4205801b01b2022c26183b680831aac21785f10702125c01d85eb00ca014c104800d09520102029c4a902a216d4020c3a3088a188c2ba821509460e5401fc03f0b41007e0b585ab0702019435580d7085e007c2f881d90082012e16c85b480830fcc1d1814309cd00ee2a4804a805302bc3334015802a00a411c8017800216f200ac5e5083e179435685e50d1605e403c804101960b2c03f85e5002e02cc323800900f2010406580a70d1605e416580730ae2017c0368053037e002c00a85f30cca1e1401d84a9027e0ab42de831f0bc1005e2f286ad00a601e40df85e50082032c00b819b0d1605e4165845d0be601fe241810080f3014c2f280b301ae00dc018868b02ea05e403f80508017014c2f280b306d21a2c0ba817900f215c4028800b00ff041c165833880f300c409580d680a71a5c2f24015802a00a600185d0802b000405986470d2e092c14480510dbe09642cd851f023d000e37a80290d16000c00a80b50156014c197801505d61bca029c0150a9e00a406086370332000c09c80790866014c051828308b6072a029c029018218dc001814d00a6005405a80ab062a01fa03cc003029e153c0298015027e179403c85da80ff083c04f4015805202f40d68014806b06e42de4015863a00a40608637033201ec02983150a9e123c001800902c20054374809905520e0c219809a802b058400a82dd07060c2c21b40298052000c0ba865b02e202ac19780a28053000c0c78175035e196c109854f01660b34057805102e202ac1d78053062a01ec2478035055201ec247800305560ed40048015802a00a201ac085006a0e0a029c0950bc2031431c807b0006153c03980bf00fe005c05680a1015e18dc028819902d6084c34285e50952014c2ed40c5800604dc3b7865e81830a1410e407f80fe002205fc54f00e60b3403f8639035e0ddc15e876b001218dc32f40bd84fa1a4a04ac095000501fe055807f015902d631d830880f717cc05a807b0bb502e61c78748816b153c01b84df086a0e04166862e815b18ec0d780d080f71b9c2f9865b0156000c3bd865b00f6153c1cc837906820284001813f0bca17ac2f0809d85861b840d3808987720fc40e7407b8dea01ec09486f280f7000c06c80170cb602bc31b80ab059e153c044809d001201ec32f409d8006126404ac191052102263ac85f280f700240a784368007000c32d400b806e0df406b4003801605d4001807a8017000c00584d3012a18dc14a821c80f702bc109868500a100662ed81c10bd5002e04480c4800701ec04e816b02e205d405181af0016000c2f284a90a9e0a342f98303046e123428f87570b7a16842f5803d0726110c251856f0aea180433981ff0bb60e6c3c8400380f602740ba81af0016000c2f2400b816610240054003815a176c03d809d02ea028c0d780ad00060304057863700a202ac2a781710ace0cb4166800900320b7c04d83068007000c06b40ad8a9e01ec04e8175035e05ac254805301421bd406b405386a20b0c1fd848300a6157424840a3835e0bac28580d2813b06f437a819280f709f403d8219015e032431b819b092617ca03dc07b03e61bca03dc07b063a120203dc29d00f60df42b3809b891e0aaa03dc2970d2e0a7424783410952026c18a8383010a176c34b82550a9e120c03d82db0aba157c291860704be17942f8824f05861d0427e86e10a5603ea04dc2970d2e0a742a78483068212a404d809d0192064c0cd816b07d612442ae86010bca176c0ff85ea813b0a5c10c409b852e0a7404d819b0062196204dc427091e0aac1b985e0813302141be8436812b064c062803104e101ee17c83fb051e01ec04d85030a260b2401881c9017102260f181ae810b12ec09682a880e30dcc08a40618ba20ee423d847d00020a1c07c85bd0bc200f4023838f00c20d041c084a70bb60f9c15781c102ee0c642f881af0a4219cc19f84f50aea129422483bf0b6a080c13b86fa80c317441dc80f9050e1784023838f000216f401e847d0606070422185db05da00dc2bd84f500ae07a431b85b50916016e03681a480af06640cd8177027e06bc3a38202808f08dc1bf849a808b12c42124043897a14ca01ec26304c2003c2d04033879a00ca007c269008612fc02280e9007a011c07980df01ba002400b80f7001e06d40ce82ef00c10116021803d008a048412280eb0b2a037c08b800902c6056419585bc80870bdc02b8245007a09a402182c50c8613bc12981ab01de1c0c2de851f0b2a09a427781e90655010e13480e100b6190c021824d0361016e13480e109b60a8a02bc03d01be03b400440398d8e16d2001c0370bb50006000859500ae00442f083b100ae016c2f980030002165400885e1007217e43a1843f06e212d42ed815f0bd6055c2da84490c1a08142d080bf066900e600180010b2a015c00885e10c1a083404c8085001200e406d85ea8073000c02b80010b2a00442f0820d0132021400481710c1a0954146805b0be60cd43a182e907720b2c2ed80390c420d8c19b8431095217c426183b306460ab427d847480b7015c000857280af174400182670d06082c32d80670bf1002e374855b00b5000e00185e1001600041158594801702542e8400380021654008800306820d7c1ac85f3000b08dc24b40038002) (q (ReplayFast.packedGroup 6 0x17c42548265072611bc03184130aea176c2688623009e016401685e0809317cc01c80010b5600542f881d30b4209d404985eb0286100c2228049012e1c0c2f08209026e015425483870bb604cc05c84b90aa2114c16b4055802a17c424a80c9038202e420e85da807f019402a803e80cb0f3410b4055807200042d580150be2074c223846f0aea15dc311850700aa17ac2a485db008b103c0224055807200042d580150be2074c201805900f201942ed404f8072099400a85f1088e00042d582e10bca013c08685db0e360f3c02c85ea809f0f341b34017802e12a40eb8560802f001c2af80170bd602b40278595008617c422382670126158c2d0404f84ce18aa00bc007080e005c04e804f0be2010c0628594809f001c20380170abe110c00785a1072a11c200bc5650a0e157c29f856909d2050c2248317009e025423c83cb071e0e342d08255055e049c27e801704fa0a4415185150be205ac0e68467031a0154180403b84fa0a4432d813b04a601a407140178976005c01d404f8c0e112424e404d8212005407a844e8067029401940278522196c271817b015604a406c80270011011e08185c4808700542f980430b7a000412385aa8087005411f402388920abc03a814900460a2c23f847b07d20692011c1490892148428e84f50bfa0f240d240178c8604bc23240158086005c2e884bd002a165434485eb008e05542f0835d055e01341f58431083216ac1dc8023047616f401c8367028610542f2404d802e1a1c2e840498b5e1682023c0170ba2005425e86e50b56033c02781d70b79010e00b85d1097a176c2178494803b163c2ca4017802a165414680b30b1d005600a8423002e174424a84990a920e8400e8038802f1a2400ac043002e00540fd80b7008610c423085eb0c36178402485d10f320c0c0308047009a13b41a0838f0bb61794157830d063207c428b4049808610c40fe828d0091010e021842f0d55010e00a807d097a010a03ec07d042e049406086050bc2021413385bd0bd6176c2d586c901061682042c08505021142041c3550892020a03ec015008716ac11485d0802b005422f8216802b005420c80430ba20124000801a80930e8424c40438086005603e8461011217442f585c50b56000425a8431002a0e8430d832d0bc20b3402485db011b00dc31740898b8a09f425e865b015e07e415480c7092d0216153811908a101f60c2846100fa16f400d8799010901f605084410112023403e85da8143118411a8798813f0c942d0408d8c0a1782044c69d0bc901f61fe807d0bd5021624b860507020dbc24a85e107d6176c2f28039010a17aa03ec14500f902160a1807d81121514284853d0a460abc16182d3068a0c34127837f05a20eac1ce404f809e17fc2d585eb00fa1104149407d8a66176c0a2823b0b2a181434e85e10bca11dc1c7830d0739013e34485d08097001c2af860704aa12841c986f0807302fc046807d017e012c04e80bd01861c0c04285e100da013c2bf8039027e027c2c486a70a3a17f404480430382164a04fc0c3009600e409f8085013e013c03e85e1092a10bc20e80c90172164a03ec0c30096027405e80bf007202b4050859100fa0022064c4b10be1030e000804b013e030c051c0c90b8901262448048811b023403e80090146032a04fc085019a051c2e8809f0b8a014604e80bd017e00e405080510011033617f809f0136174400dc01b0b89027e05f809f001a02f4246859481970034104409f810a178402780110f3211842618039013e032611785aa817f02fc025c5d1010a012c0a340858196028405180c9013a0212064c0c90ba1032e06480390ba1032600686c30b2a02ce00080c88133082405e861301420022027c0cb01a200042e885ab092e0d9c04e837f017a165410580cd0166013c04c871081a3055424b837f028d033e2ca80cd845e1712065c3cd0ba200340658315018a051a065c00d0bc21b0c00082370b2a032612085aa806b068c01a400f801e16d2019c0330b69031609e85b4818705942da40c184a216d205fc3530b6902f636b85b4816b05a42da40b38e3216d2056c71f0b69029e2a985b4814b07a42da40a382a216d2050c1630b69027e0ab85b4813b09cc2da404184fa0a4432d82670081026e2da8273027902660be80f080930b0c1a1830d071e0abc1f883190a2e147433985230c0213642ba824f0cf209fc024403d807a187a04ac26508f1022e23381b708c50216309800880ff05040bc8326802710ec22380130b69019e21e806680f3110c022407384d216d201ac0350bd5019e26382b480bf181c224825d093d01261dc81d507ba06ec22c80490a9a0e7c27e405387261b32012c2fd08c606dc16a80550312009426a84cb014a0cca028c0670cb500ee25d82a700760a92020c0fd054900ee08e81f8805b0dd425c402981660d943b682cb06761a5c3458101038a041c235401f873601dc279401b807617ac26485e10036176c00f8495092e1a741a0837f0bca00a409f802d0416010405081c10be210641cc809c808304fc10c821b038a060420c826d0be203fc2da402d81860f8c2464029830e102c106800900da030c10d82490a5d007e01d81a10095006e014803b0bd60a341c086ab085e125c00d80b30d2e1a2c0e2801f00a2130c095401b80ca070c2d584c90bc2) (ReplayFast.packedGroup 5 0xdfc178400f8056023c00740178002163c00380150be216ac00085bd007a00341e6874b02aa059c2f585e10bb601d417d400d801a005c2e8400d8952001c2d585c5000216f400185950086043c3a5803302aa059c2f585e10046176a003c007003617c400a800c8037006c013859508c2043c064800586fe0012013c001057d006e1468017895e17cc00a814a800f00042de8235000d003e1d080d8800f001c006c00103ba16f2003c007000216f414985a10ba2003c00a85f1088e00042de803d001a08dc24f80150be200042ba85770c46141c00b85db0a920e0401a84b8802f074c2238044801b00042de803d002a17c424b84950c0a1af41bf83eb0bc2176c1c782fd03cd001e00385f3000216f40068393072a17841b882350009003600385f30b8a003412a80170bd600542f8802707d60fe420785db005a00a402684a309320f3c2f0857500360d042f2830d00b900b6000862c804f00042de8027046a00a600385f3002a17c422385c5001a01cc2e84027800e17cc2e2800d04aa005c2f580010b7a005425185750aee14143398507003608d411d85950a92176c01385e10a8e060c16585e506de1ab2013c0010b7a08ec2ca85490bb600542f880b7009a181401482370bca0ea417e834b0586062c16a401b8aea141400385f30b8a003412a80170bd600042de80b700da01dc03785e10b2a18141bc854909e2176c01485e5058608d400a85f10ba208dc14f834b0ea61a3200bc0010b7a005400b85f0801b17cc00a85f1000216f4131800d0bd6005e2018145046a110c2e8823b0b2a005c2f0860506f208dc1c984a307b615d4036862306d6009a00bc263072a01dc1ed400d800216f42f982350ba200042de801501ca061411d85950076151a003c001047a16f2000c001005a1742000c01b000216ac02082670c56006c00085ab000e157c2f580170ba212bc02f800d007202642f04017803600042d5803f0bc2005c108403f803600042d580070abe17ac01f85610092026c0e384788093006c00085ab0083091c2ca403f803600042d580430b2a024403884ad0096082a01cc0390b4217ac016803f000216ac00d8449000e09941ca87670abd00e601685d1003600042d5803902a6005c2f0403f8ba2014401cc5c50036000411885aa805b00042d58243003700042d585f3005a165401f85d10452006a016c5f3005a02cc00085d1046e0104051402d805a02cc2e8402d809217cc00a85f1007200b42f5844704ca11bc08685750bb619cc3118429009e1e3a016c0490be600e400085ab005a125400a85f104ca11bc03185750bb6188c02c841c805b00042d58039002a))) (q (q (ReplayFast.packedGroup 4 0x174410080070b56000c2e8800b0bc200442ca8009000200541d085f109861d5c24a80870bd5002e00480030002002c2f980150986181400e400b80061744000850c8007003400480070b8a16ac0018595008617c400785db05fa0d8400584b1000216f401e85e1071e01d40e0815b078e17ac29a85510eae014c32e8111075a01fc1c285a102160fdc1968013074a022c266400d8016171400385ab001a05e407c80f507cd003618a800d0012001c2e285ab0006165402185f1001e176c17e8361001612c400085bd007a02dc00b87630bca0b0c1c581a903be008417a810d00c6019a006c009000e17142d580030b2a010c2f8800f0bb60bf41b084b10a0a14dc00680530b41005e00785db0016002400385c50b56000c2ca80430be200042de803d0db2043417a400f8016001c2e285ab000600ba005c0070b8a16ac0018595000208fc2de4009800216f40058595001208fa006c007008e16aa005c0090be600042de80070b561714001829a8013001c2d585c5002e16541bf800900da092c2ac80d901a600c42854009800e16ac0f085eb003600542f88443000216f401e800d0226052400385ab0b8a07842f5801b077200542f883ed00160cb416680010496029c2ac80230bb613942f0806b0012123c03d800e80470dfc21a808c8037) (ReplayFast.packedGroup 3 0xe3c00585eb0a8e15243ab842b0152176c1a085e507ee0bf4161830d00120f942d082ad003e04fc37c80808017002c002838f000e17cc00a80c9000216f401e8003044a165411185ab044217442f881fb0382110c2ed844b09460e0401b857b0aea13d4311800d0542029402d80d8801b00dc3c180bb00ad002e0028003000216f41128595044616ac00385f3002a17c43a586650031001600085bd000608942ca8221000e00142f94009800e17cc00a85f1038217ac17e835501920e3c00085bd007a02dc3a580a90a8e130c2f28121058607ac1f282ed055a10ec22380b4800f000c00082270b79000e00085bd0006)) (q (ReplayFast.packedGroup 2 0x16ac2ca80050bc21d0c30d8605050e0de42ed83eb0856117425482370bd600f407380610012179419e81f701620e9a004c2fd06960b0c38a82ad0562002425186150ade15d42bb85230a0a188c28380250bc500261c48393013d001600085bd000608942ca82230b56001c2f980150be207ec01e80050192) (ReplayFast.packedGroup 0 0x85bd016e000c00385f3002a17c41108223044a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1809945 : (runProg 5 (evenMask 217) (s1809945,get4 s1809945 0) p1809945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h63 h93 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u93 Z3138 93) 121) 125)
  have u127 := (R u125 (R u121 (R u93 Z3144 93) 121) 125)
  have u117 := (R u125 (R u121 (R u93 Z3149 93) 121) 125)
  have u109 := (R u125 (R u121 (R u93 Z3150 93) 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3937 u63 63) u127 127)
  have u67 := (R (R Z3938 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u39 := (R (R Z4130 u63 63) u127 127)
  have u103 := (R (R Z4131 u63 63) u127 127)
  have u62 := (R (R (R Z4167 u63 63) u126 126) u127 127)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have good : Claims4 f s1809945 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u28 Z1302 28),Z2659,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z472,(R u93 Z1582 93),(R (R (R u57 Z2929 57) u58 58) u61 61),Z472⟩,⟨(R u71 Z740 71),(R (R Z2033 u38 38) u39 39),Z3651,(R u71 Z740 71)⟩,⟨(R Z966 u67 67),Z2269,Z3940,(R Z966 u67 67)⟩⟩,⟨⟨Z156,(R u28 Z1395 28),Z2683,Z156⟩,⟨Z493,Z1652,(R u62 (R (R Z3181 u58 58) u61 61) 62),Z493⟩,⟨Z796,(R Z2143 u58 58),Z3715,Z796⟩,⟨(R (R Z1072 u69 69) u117 117),Z2389,(R (R Z3979 u63 63) u127 127),(R (R Z1072 u69 69) u117 117)⟩⟩,⟨⟨Z284,(R u28 Z1411 28),Z2760,Z284⟩,⟨Z574,Z1765,Z3310,Z574⟩,⟨Z868,Z2223,Z3778,Z868⟩,⟨(R u71 Z1165 71),Z2553,Z4041,(R u71 Z1165 71)⟩⟩,⟨⟨Z386,(R u62 Z1518 62),Z2859,Z386⟩,⟨(R u93 Z637 93),Z1867,Z3424,(R u93 Z637 93)⟩,⟨Z906,Z2241,Z3860,Z906⟩,⟨Z1212,Z2630,(R (R Z4139 u63 63) u127 127),Z1212⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2663,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z478,(R u93 Z1591 93),(R u57 Z3013 57),Z478⟩,⟨Z758,Z2056,Z3658,Z758⟩,⟨Z982,Z2329,Z3948,Z982⟩⟩,⟨⟨Z179,(R u28 Z1399 28),Z2687,Z179⟩,⟨Z520,(R Z1657 u92 92),Z3264,Z520⟩,⟨Z801,(R (R Z2167 u105 105) u122 122),Z3722,Z801⟩,⟨Z1103,Z2435,Z3984,Z1103⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u93 Z1475 93),(R u62 Z2771 62),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z581,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3321,Z581⟩,⟨Z882,Z2227,Z3786,Z882⟩,⟨(R u71 Z1175 71),(R Z2566 u58 58),Z4071,(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z424 65),(R u93 Z1528 93),Z2887,(R u65 Z424 65)⟩,⟨Z679,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z3515,Z679⟩,⟨Z915,Z2256,Z3864,Z915⟩,⟨Z1219,(R (R Z2646 u113 113) u123 123),Z4154,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1341,Z2667,(R u65 Z64 65)⟩,⟨Z482,(R u28 Z1623 28),(R Z3073 u58 58),Z482⟩,⟨Z776,(R u57 Z2074 57),Z3670,Z776⟩,⟨Z1000,Z2342,Z3954,Z1000⟩⟩,⟨⟨Z184,(R u28 Z1403 28),Z2691,Z184⟩,⟨Z526,Z1728,(R u62 Z3278 62),Z526⟩,⟨Z808,Z2194,Z3757,Z808⟩,⟨Z1126,Z2461,Z4011,Z1126⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u125 (R u93 Z1493 93) 125),(R u102 Z2798 102),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z593 u92 92),Z1839,Z3337,(R Z593 u92 92)⟩,⟨Z895,Z2231,Z3827,Z895⟩,⟨Z1193,(R (R Z2589 u113 113) u122 122),(R (R Z4078 u63 63) u127 127),Z1193⟩⟩,⟨⟨Z453,(R u93 Z1534 93),Z2908,Z453⟩,⟨Z701,(R u102 (R u101 Z1936 101) 102),Z3568,Z701⟩,⟨Z945,Z2261,Z3874,Z945⟩,⟨Z1224,Z2650,(R (R Z4164 u63 63) u127 127),Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2678,(R u65 Z70 65)⟩,⟨Z486,Z1641,(R (R (R Z3102 u92 92) u122 122) u123 123),Z486⟩,⟨Z790,(R Z2138 u58 58),Z3708,Z790⟩,⟨(R Z1021 u92 92),(R u102 Z2373 102),Z3961,(R Z1021 u92 92)⟩⟩,⟨⟨(R Z189 u67 67),(R u28 Z1407 28),(R u37 Z2703 37),(R Z189 u67 67)⟩,⟨Z538,(R u102 Z1750 102),Z3284,Z538⟩,⟨(R u65 Z843 65),(R Z2218 u105 105),Z3762,(R u65 Z843 65)⟩,⟨(R u7 Z1143 7),(R u57 Z2490 57),Z4019,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z365 71),(R u62 Z1513 62),(R (R Z2830 u39 39) u63 63),(R u71 Z365 71)⟩,⟨(R Z598 u92 92),Z1853,Z3382,(R Z598 u92 92)⟩,⟨Z902,Z2236,Z3833,Z902⟩,⟨Z1200,(R Z2593 u122 122),Z4110,Z1200⟩⟩,⟨⟨Z461,Z1543,(R u57 Z2921 57),Z461⟩,⟨(R u7 Z720 7),(R u102 (R u101 Z1940 101) 102),Z3615,(R u7 Z720 7)⟩,⟨Z952,Z2265,Z3878,Z952⟩,⟨Z1228,Z2654,Z1228,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1313 u58 58),Z2660,(R u65 Z21 65)⟩,⟨Z473,Z1584,(R u57 Z3001 57),Z473⟩,⟨(R u71 Z742 71),(R (R Z2034 u38 38) u39 39),Z3653,(R u71 Z742 71)⟩,⟨(R Z968 u67 67),Z2270,Z3942,(R Z968 u67 67)⟩⟩,⟨⟨Z161,(R u28 Z1396 28),Z2684,Z161⟩,⟨Z503,(R Z1653 u92 92),(R u62 (R Z3182 u61 61) 62),Z503⟩,⟨Z797,(R (R Z2164 u105 105) u122 122),Z3716,Z797⟩,⟨Z1076,(R (R Z2406 u39 39) u63 63),Z3980,Z1076⟩⟩,⟨⟨Z287,(R u28 Z1412 28),(R u62 Z2764 62),Z287⟩,⟨Z576,Z1773,(R (R Z3311 u126 126) u127 127),Z576⟩,⟨Z877,Z2224,Z3780,Z877⟩,⟨(R u71 Z1167 71),(R Z2562 u58 58),Z4044,(R u71 Z1167 71)⟩⟩,⟨⟨(R u1 Z389 1),(R u62 Z1519 62),Z2880,(R u1 Z389 1)⟩,⟨(R (R Z647 u69 69) u109 109),Z1868,Z3443,(R (R Z647 u69 69) u109 109)⟩,⟨Z907,Z2252,Z3861,Z907⟩,⟨Z1213,(R (R Z2641 u113 113) u123 123),Z4140,Z1213⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2664,Z35⟩,⟨Z479,(R Z1604 u127 127),(R u57 Z3014 57),Z479⟩,⟨Z765,Z2057,Z3661,Z765⟩,⟨(R u28 Z987 28),(R u62 Z2332 62),Z3951,(R u28 Z987 28)⟩⟩,⟨⟨Z181,(R u28 Z1400 28),Z2688,Z181⟩,⟨Z522,(R Z1658 u92 92),(R u62 Z3275 62),Z522⟩,⟨Z802,(R (R Z2168 u105 105) u122 122),Z3752,Z802⟩,⟨Z1105,Z2437,(R (R Z3998 u63 63) u127 127),Z1105⟩⟩,⟨⟨(R u71 Z320 71),(R u125 (R u93 Z1477 93) 125),(R u102 Z2791 102),(R u71 Z320 71)⟩,⟨Z583,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3327,Z583⟩,⟨Z891,Z2228,Z3789,Z891⟩,⟨Z1177,(R Z2567 u58 58),Z4072,Z1177⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R u93 Z1529 93),Z2894,(R (R Z436 u89 89) u105 105)⟩,⟨Z680,(R u102 (R u101 Z1932 101) 102),Z3534,Z680⟩,⟨Z917,Z2257,Z3866,Z917⟩,⟨Z1220,Z2647,(R (R Z4157 u63 63) u127 127),Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1384,Z2674,(R u65 Z65 65)⟩,⟨Z483,Z1630,Z3095,Z483⟩,⟨Z777,(R u57 Z2076 57),Z3689,Z777⟩,⟨(R Z1017 u92 92),(R u62 Z2345 62),Z3956,(R Z1017 u92 92)⟩⟩,⟨⟨Z185,(R u28 Z1404 28),Z2692,Z185⟩,⟨Z529,Z1732,(R u62 Z3279 62),Z529⟩,⟨Z809,Z2195,Z3758,Z809⟩,⟨Z1127,Z2464,Z4012,Z1127⟩⟩,⟨⟨(R u7 Z338 7),(R u93 (R Z1494 u89 89) 93),Z2806,(R u7 Z338 7)⟩,⟨(R Z595 u92 92),Z1842,Z3339,(R Z595 u92 92)⟩,⟨Z897,Z2232,Z3829,Z897⟩,⟨Z1195,(R Z2590 u113 113),Z4105,Z1195⟩⟩,⟨⟨Z455,Z1537,Z2910,Z455⟩,⟨Z702,(R u102 (R u101 Z1937 101) 102),Z3569,Z702⟩,⟨Z947,Z2262,Z3875,Z947⟩,⟨Z1225,Z2651,(R (R Z4166 u63 63) u127 127),Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2680,(R u65 Z71 65)⟩,⟨Z488,Z1642,(R (R Z3103 u92 92) u123 123),Z488⟩,⟨Z791,(R Z2140 u58 58),Z3710,Z791⟩,⟨(R Z1022 u92 92),Z2382,Z3962,(R Z1022 u92 92)⟩⟩,⟨⟨(R Z190 u67 67),(R u28 Z1408 28),Z2753,(R Z190 u67 67)⟩,⟨(R Z541 u67 67),Z1752,Z3307,(R Z541 u67 67)⟩,⟨(R u65 Z849 65),(R (R Z2219 u105 105) u123 123),Z3763,(R u65 Z849 65)⟩,⟨(R u7 Z1148 7),(R u57 Z2493 57),Z4028,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z366 71),Z1514,(R (R (R Z2853 u103 103) u117 117) u127 127),(R u71 Z366 71)⟩,⟨(R (R Z625 u5 5) u29 29),Z1854,Z3388,(R (R Z625 u5 5) u29 29)⟩,⟨Z903,Z2237,Z3854,Z903⟩,⟨Z1203,Z2594,(R (R Z4113 u63 63) u127 127),Z1203⟩⟩,⟨⟨Z467,Z1553,(R u57 Z2926 57),Z467⟩,⟨(R u7 Z723 7),Z2011,Z3619,(R u7 Z723 7)⟩,⟨Z958,Z2266,Z3879,Z958⟩,⟨(R u57 Z1239 57),Z2655,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1331,Z2661,(R u65 Z22 65)⟩,⟨Z476,Z1585,(R u57 Z3002 57),Z476⟩,⟨(R u71 Z748 71),Z2054,Z3654,(R u71 Z748 71)⟩,⟨Z970,Z2271,Z3943,Z970⟩⟩,⟨⟨(R Z162 u3 3),(R u28 Z1397 28),Z2685,(R Z162 u3 3)⟩,⟨Z512,(R Z1654 u92 92),(R u62 (R (R Z3183 u58 58) u61 61) 62),Z512⟩,⟨Z798,(R Z2165 u105 105),Z3718,Z798⟩,⟨Z1098,(R (R Z2408 u39 39) u63 63),Z3981,Z1098⟩⟩,⟨⟨Z290,(R u28 Z1413 28),Z2766,Z290⟩,⟨Z577,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z3314 u126 126) u127 127),Z577⟩,⟨Z879,Z2225,Z3782,Z879⟩,⟨(R u71 Z1172 71),(R Z2563 u58 58),(R (R Z4049 u63 63) u127 127),(R u71 Z1172 71)⟩⟩,⟨⟨(R u1 Z398 1),(R u62 Z1520 62),Z2881,(R u1 Z398 1)⟩,⟨Z652,Z1869,Z3458,Z652⟩,⟨Z908,Z2253,Z3862,Z908⟩,⟨Z1215,(R (R Z2642 u113 113) u123 123),(R (R Z4146 u63 63) u127 127),Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2665,(R u1 Z44 1)⟩,⟨Z480,Z1606,(R u57 Z3015 57),Z480⟩,⟨Z771,(R u57 Z2067 57),Z3663,Z771⟩,⟨Z993,(R u62 Z2335 62),Z3952,Z993⟩⟩,⟨⟨Z182,(R u28 Z1401 28),Z2689,Z182⟩,⟨Z523,Z1712,(R u62 Z3276 62),Z523⟩,⟨Z803,Z2170,Z3753,Z803⟩,⟨Z1115,Z2456,Z4008,Z1115⟩⟩,⟨⟨(R u71 Z321 71),(R u125 (R u93 Z1488 93) 125),Z2792,(R u71 Z321 71)⟩,⟨Z587,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3328,Z587⟩,⟨Z892,Z2229,Z3820,Z892⟩,⟨Z1182,Z2583,Z4073,Z1182⟩⟩,⟨⟨Z440,(R u93 Z1531 93),Z2906,Z440⟩,⟨Z682,(R u102 (R u101 Z1933 101) 102),Z3545,Z682⟩,⟨Z921,Z2258,Z3868,Z921⟩,⟨Z1221,Z2648,Z4158,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1388 u89 89) u92 92),Z2675,(R u65 Z67 65)⟩,⟨Z484,Z1634,(R (R (R Z3100 u92 92) u122 122) u123 123),Z484⟩,⟨Z785,Z2117,Z3690,Z785⟩,⟨(R Z1018 u92 92),(R u62 Z2348 62),(R (R Z3959 u63 63) u127 127),(R Z1018 u92 92)⟩⟩,⟨⟨Z186,(R u28 Z1405 28),Z2693,Z186⟩,⟨Z531,(R (R Z1737 u33 33) u38 38),(R u62 Z3280 62),Z531⟩,⟨Z811,Z2205,Z3759,Z811⟩,⟨Z1128,Z2478,(R (R Z4016 u63 63) u127 127),Z1128⟩⟩,⟨⟨(R u7 Z340 7),Z1500,Z2807,(R u7 Z340 7)⟩,⟨(R Z596 u92 92),Z1843,Z3351,(R Z596 u92 92)⟩,⟨Z899,Z2234,Z3830,Z899⟩,⟨Z1196,(R (R Z2591 u113 113) u122 122),Z4106,Z1196⟩⟩,⟨⟨Z456,Z1538,Z2911,Z456⟩,⟨Z703,(R u102 (R u101 Z1938 101) 102),Z3570,Z703⟩,⟨Z948,Z2263,Z3876,Z948⟩,⟨Z1226,Z2652,Z1226,Z1226⟩⟩⟩,⟨⟨⟨Z87,(R (R Z1392 u92 92) u123 123),Z2681,Z87⟩,⟨Z490,Z1647,(R u62 (R (R Z3179 u58 58) u61 61) 62),Z490⟩,⟨Z794,(R Z2141 u58 58),Z3712,Z794⟩,⟨(R u93 Z1051 93),Z2383,Z3963,(R u93 Z1051 93)⟩⟩,⟨⟨(R Z191 u67 67),(R u28 Z1409 28),(R u62 Z2755 62),(R Z191 u67 67)⟩,⟨(R Z545 u67 67),Z1753,Z3308,(R Z545 u67 67)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z2220 u105 105) u123 123),Z3775,(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1161 71),(R u57 Z2497 57),(R (R Z4033 u63 63) u127 127),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z368 71),(R u62 Z1515 62),(R (R (R Z2856 u103 103) u117 117) u127 127),(R u71 Z368 71)⟩,⟨(R u93 Z628 93),Z1861,Z3390,(R u93 Z628 93)⟩,⟨Z904,Z2238,Z3858,Z904⟩,⟨Z1209,Z2615,Z4132,Z1209⟩⟩,⟨⟨Z469,(R u93 Z1580 93),(R u57 Z2927 57),Z469⟩,⟨(R u71 Z736 71),Z2028,Z3620,(R u71 Z736 71)⟩,⟨Z961,Z2267,Z3881,Z961⟩,⟨Z1288,Z2657,Z1288,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1335 u89 89) u92 92),Z2662,(R u65 Z31 65)⟩,⟨Z477,(R u93 Z1590 93),(R u57 Z3003 57),Z477⟩,⟨(R u71 Z751 71),Z2055,Z3656,(R u71 Z751 71)⟩,⟨Z973,(R u37 Z2287 37),Z3945,Z973⟩⟩,⟨⟨Z178,(R u28 Z1398 28),Z2686,Z178⟩,⟨(R Z514 u3 3),(R Z1655 u92 92),(R u62 (R Z3184 u58 58) 62),(R Z514 u3 3)⟩,⟨Z800,(R (R Z2166 u105 105) u122 122),Z3721,Z800⟩,⟨Z1102,(R (R (R Z2432 u103 103) u109 109) u127 127),Z3982,Z1102⟩⟩,⟨⟨(R u102 Z293 102),(R u28 Z1414 28),(R u62 Z2768 62),(R u102 Z293 102)⟩,⟨Z579,Z1799,Z3318,Z579⟩,⟨Z880,Z2226,Z3784,Z880⟩,⟨(R u71 Z1174 71),(R Z2565 u58 58),Z4070,(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z415 65),(R u93 Z1527 93),Z2885,(R u65 Z415 65)⟩,⟨Z675,Z1870,Z3509,Z675⟩,⟨Z910,Z2255,Z3863,Z910⟩,⟨Z1217,(R (R Z2644 u113 113) u123 123),(R (R Z4152 u63 63) u127 127),Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1339 u89 89) u122 122),Z2666,(R u65 Z63 65)⟩,⟨Z481,(R u28 Z1617 28),Z3052,Z481⟩,⟨Z774,(R u57 Z2070 57),Z3665,Z774⟩,⟨Z997,(R u62 Z2341 62),Z3953,Z997⟩⟩,⟨⟨Z183,(R u28 Z1402 28),Z2690,Z183⟩,⟨Z525,Z1726,(R u62 Z3277 62),Z525⟩,⟨Z804,Z2191,Z3756,Z804⟩,⟨Z1123,Z2458,Z4010,Z1123⟩⟩,⟨⟨(R u71 Z330 71),(R u125 (R u93 Z1489 93) 125),(R u102 Z2795 102),(R u71 Z330 71)⟩,⟨Z590,Z1818,Z3333,Z590⟩,⟨Z894,Z2230,Z3824,Z894⟩,⟨Z1184,(R (R Z2588 u113 113) u122 122),Z4074,Z1184⟩⟩,⟨⟨Z452,(R u93 Z1532 93),Z2907,Z452⟩,⟨Z699,(R u102 (R u101 Z1934 101) 102),Z3566,Z699⟩,⟨Z944,Z2259,Z3873,Z944⟩,⟨Z1222,Z2649,(R (R Z4161 u63 63) u127 127),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2677,(R u65 Z69 65)⟩,⟨Z485,Z1636,(R (R (R Z3101 u92 92) u122 122) u123 123),Z485⟩,⟨Z787,Z2126,Z3707,Z787⟩,⟨(R Z1020 u92 92),(R u102 Z2366 102),Z3960,(R Z1020 u92 92)⟩⟩,⟨⟨Z187,(R u28 Z1406 28),Z2694,Z187⟩,⟨Z535,(R u102 Z1749 102),Z3283,Z535⟩,⟨(R u65 Z840 65),(R (R Z2217 u105 105) u123 123),Z3760,(R u65 Z840 65)⟩,⟨(R u7 Z1139 7),Z2481,Z4017,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z341 7),Z1512,Z2813,(R u7 Z341 7)⟩,⟨(R Z597 u92 92),Z1852,Z3372,(R Z597 u92 92)⟩,⟨Z901,Z2235,Z3831,Z901⟩,⟨Z1197,(R (R Z2592 u113 113) u122 122),Z4108,Z1197⟩⟩,⟨⟨Z459,Z1540,(R u57 Z2920 57),Z459⟩,⟨Z704,(R u102 (R u101 Z1939 101) 102),Z3613,Z704⟩,⟨Z950,Z2264,Z3877,Z950⟩,⟨Z1227,Z2653,Z1227,Z1227⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1393 u89 89) u123 123),Z2682,Z141⟩,⟨Z491,Z1648,(R u62 (R (R Z3180 u58 58) u61 61) 62),Z491⟩,⟨Z795,(R Z2142 u58 58),Z3713,Z795⟩,⟨(R u93 Z1054 93),Z2386,Z3973,(R u93 Z1054 93)⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),(R u28 Z1410 28),(R u62 Z2758 62),(R (R Z269 u5 5) u38 38)⟩,⟨Z546,(R u102 Z1755 102),Z3309,Z546⟩,⟨Z864,(R (R Z2222 u105 105) u123 123),Z3776,Z864⟩,⟨(R u71 Z1163 71),Z2548,Z4035,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z369 71),(R u62 Z1516 62),(R (R (R Z2858 u103 103) u117 117) u127 127),(R u71 Z369 71)⟩,⟨(R u93 Z631 93),Z1866,Z3413,(R u93 Z631 93)⟩,⟨Z905,Z2239,Z3859,Z905⟩,⟨Z1210,Z2618,Z4133,Z1210⟩⟩,⟨⟨Z470,(R u93 Z1581 93),(R u57 Z2928 57),Z470⟩,⟨(R u71 Z739 71),Z2031,Z3632,(R u71 Z739 71)⟩,⟨(R Z964 u67 67),Z2268,Z3939,(R Z964 u67 67)⟩,⟨(R u28 Z1299 28),Z2658,(R u28 Z1299 28),(R u28 Z1299 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1809945 ok1809945)
