import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2478410 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12349374612) (lf 1612349146718330950) (lf 16107233392)) (node (lf 7674638256168252833928) (lf 1144019321196232862) (lf 139104396091565) (lf 15033909306)) (node (lf 8117414157133615890572) (lf 663631) (lf 141304224768237) (lf 8117414157133615890572)) (node (lf 89464347826477860678565896) (lf 16711884953) (lf 3350935) (lf 89464347826477860678565896))) (node (node (lf 13221798021) (lf 1515689) (lf 66527500754985) (lf 126454038577176)) (node (lf 10537312389) (lf 15369609413) (lf 140203907735783) (lf 16644595832)) (node (lf 88521357631641) (lf 1745107) (lf 1720445434923302974) (lf 88521357631641)) (node (lf 129205167022243) (lf 123709890977949) (lf 3391829) (lf 129205167022243))) (node (node (lf 92919001391241) (lf 1126004373065261226) (lf 16175145189) (lf 131951865233436)) (node (lf 48930482233353) (lf 15637995657) (lf 9445818464106941382832) (lf 17046683727)) (node (lf 1017906985415508131) (lf 990909030104334484) (lf 141304359002361) (lf 1017906985415508131)) (node (lf 11879702699) (lf 15101321435) (lf 3252619) (lf 11879702699))) (node (node (lf 1302673) (lf 139100906021037) (lf 9224444023324234498218) (lf 139649252048936)) (node (lf 120409073868947) (lf 1794255) (lf 140754200363192) (lf 131956697071716)) (node (lf 125905692565637) (lf 14564368537) (lf 3350935) (lf 125905692565637)) (node (lf 97318524526761) (lf 15772459235) (lf 10200743943) (lf 97318524526761)))) (node (node (node (lf 1597573) (lf 12416508055) (lf 128108608413863) (lf 17046757502)) (node (lf 10403111059) (lf 11806492702015303843872) (lf 139104127393965) (lf 138550948364346)) (node (lf 10671579287) (lf 1712335) (lf 139105067049149) (lf 10671579287)) (node (lf 6789194545579406164104) (lf 14967087323) (lf 3473729) (lf 6789194545579406164104))) (node (node (lf 1122439) (lf 16711622825) (lf 66528037642281) (lf 139648178307096)) (node (lf 1237015) (lf 15369543813) (lf 8855513644349823500462) (lf 14228774996)) (node (lf 123705863938193) (lf 1728659) (lf 1153061709118554334) (lf 123705863938193)) (node (lf 1053944579064422562) (lf 123709890928845) (lf 3277151) (lf 1053944579064422562))) (node (node (lf 6198790635083801870468) (lf 1548349) (lf 15638241449) (lf 94569274638376)) (node (lf 6789122479188201341064) (lf 972891882010476680) (lf 1859795) (lf 126458065109076)) (node (lf 95119098552483) (lf 14564253847) (lf 141304358904033) (lf 95119098552483)) (node (lf 11745452199) (lf 17114587355) (lf 3449251) (lf 11745452199))) (node (node (lf 1433735) (lf 16980091037) (lf 62129722662957) (lf 13892943916)) (node (lf 981886983952621714) (lf 1925339) (lf 17114833147) (lf 131956831289446)) (node (lf 56628003282983) (lf 2040025) (lf 3211535) (lf 56628003282983)) (node (lf 797232803100295312) (lf 15772442787) (lf 11275395112) (lf 797232803100295312)))) (node (node (node (lf 1597587) (lf 12752191638) (lf 1044962122311188646) (lf 102264782405656)) (node (lf 46731190542357) (lf 581699) (lf 69826572574827) (lf 14227767363)) (node (lf 14966841503) (lf 1712209) (lf 1153060609606910172) (lf 14966841503)) (node (lf 8560118009301034107016) (lf 16846151899) (lf 3342663) (lf 8560118009301034107016))) (node (node (lf 1122313) (lf 16711622809) (lf 128108608659625) (lf 10469531676)) (node (lf 10671562903) (lf 8412670172895966150788) (lf 111225898279995991999184944) (lf 15302516836)) (node (lf 1008894837821505680) (lf 121510330785989) (lf 2105473) (lf 1008894837821505680)) (node (lf 103915728511147) (lf 123709890863261) (lf 3359079) (lf 103915728511147))) (node (node (lf 95118293082253) (lf 33539064438813) (lf 16712016041) (lf 13892911144)) (node (lf 7969822190145161560200) (lf 1044953874766004360) (lf 991317) (lf 139652204838996)) (node (lf 125905692565667) (lf 118761350283414) (lf 141303956250849) (lf 125905692565667)) (node (lf 16040583343) (lf 141302345474265) (lf 3219847) (lf 16040583343))) (node (node (lf 927837191354318982) (lf 8523341883) (lf 139104396091627) (lf 131952938975276)) (node (lf 85837127663781805736230924) (lf 7315529805) (lf 17114816747) (lf 136355548954736)) (node (lf 11745435815) (lf 136904298930389) (lf 3522845) (lf 11745435815)) (node (lf 1080961228892078224) (lf 128108474179749) (lf 1105999) (lf 1080961228892078224)))) (node (node (node (lf 11074084997) (lf 3825541145) (lf 62129454243941) (lf 13892780056)) (node (lf 14295408787) (lf 1859779) (lf 69826438291503) (lf 15302418532)) (node (lf 2214846489) (lf 132506252353741) (lf 1153060608667254972) (lf 2214846489)) (node (lf 58827831877675) (lf 1810525) (lf 3342667) (lf 58827831877675))) (node (node (lf 92918464454789) (lf 1414164371881811994) (lf 16712016103) (lf 116558702215196)) (node (lf 1237139) (lf 14027382981) (lf 9445818464107210014928) (lf 16643981391)) (node (lf 11476967587) (lf 121510330671253) (lf 8658083953) (lf 11476967587)) (node (lf 8707709976289488437388) (lf 139103053717661) (lf 3441009) (lf 8707709976289488437388))) (node (node (lf 647199) (lf 12685107373) (lf 15906726059) (lf 126455112319016)) (node (lf 50031738724379) (lf 12175328519692063703106) (lf 2039929) (lf 16644833400)) (node (lf 15369314469) (lf 66526426865689) (lf 3187075) (lf 15369314469)) (node (lf 62125695672361) (lf 9445746397716005126304) (lf 3359103) (lf 62125695672361))) (node (node (lf 11879456905) (lf 12819325087) (lf 139104396091621) (lf 13087752250)) (node (lf 121508719730837) (lf 14832738501) (lf 16846119099) (lf 139654620758136)) (node (lf 15503581351) (lf 136903762026649) (lf 3457327) (lf 15503581351)) (node (lf 12684927125) (lf 1044961022799544484) (lf 1835015) (lf 12684927125))))) (node (node (node (node (lf 1106053) (lf 12617810068) (lf 1612349146718330918) (lf 16643981319)) (node (lf 10134659219) (lf 11806195463340117327904) (lf 139104127590605) (lf 125356808634426)) (node (lf 10805829783) (lf 647239) (lf 141304224768221) (lf 10805829783)) (node (lf 97318121824421) (lf 1794139) (lf 3375425) (lf 97318121824421))) (node (node (lf 73735) (lf 1515673) (lf 66528037642341) (lf 131951596797976)) (node (lf 14295474325) (lf 13758931077) (lf 140203907735727) (lf 16913031292)) (node (lf 123705863954589) (lf 14698586323) (lf 14093889002892771967038) (lf 123705863954589)) (node (lf 837765199746654370) (lf 139103053766869) (lf 3473749) (lf 837765199746654370))) (node (node (lf 10268844169) (lf 1126004373065261210) (lf 132506789388457) (lf 136349911810076)) (node (lf 84626873552489231146975240) (lf 15638143173) (lf 9445818463007429755056) (lf 17047347326)) (node (lf 1351717) (lf 990910679573102740) (lf 141304359002353) (lf 1351717)) (node (lf 11879702695) (lf 140202833862875) (lf 3375481) (lf 11879702695))) (node (node (lf 1433745) (lf 139100906021021) (lf 1941613) (lf 102266124582956)) (node (lf 837756402579759250) (lf 1925327) (lf 140754200232120) (lf 136354743648356)) (node (lf 15369281669) (lf 1843417) (lf 3547567) (lf 15369281669)) (node (lf 132503030849705) (lf 15369789603) (lf 10201653272) (lf 132503030849705)))) (node (node (node (lf 1204359) (lf 12819161239) (lf 131407143526599) (lf 85772107743256)) (node (lf 14161207443) (lf 11806492702015035408416) (lf 8855504637150434525356) (lf 139650460008506)) (node (lf 12819095707) (lf 1695943) (lf 141304224653501) (lf 12819095707)) (node (lf 8560118009301034123428) (lf 16846135515) (lf 3522881) (lf 8560118009301034123428))) (node (node (lf 1237127) (lf 16711622809) (lf 132506789404901) (lf 92369446043676)) (node (lf 17044108140563) (lf 125908377247941) (lf 9372026984762365821102) (lf 1835087)) (node (lf 123705863905425) (lf 14698569875) (lf 1153061709118554302) (lf 123705863905425)) (node (lf 1417261) (lf 139103322218709) (lf 3391845) (lf 1417261))) (node (node (lf 24740957921293) (lf 4094124077) (lf 16712081641) (lf 102265856147496)) (node (lf 7969822190145161576596) (lf 1044949476048404616) (lf 16779067602) (lf 131955623329876)) (node (lf 11342749859) (lf 14966907031) (lf 141304224751857) (lf 11342749859)) (node (lf 12819226795) (lf 17114587295) (lf 3473785) (lf 12819226795))) (node (node (lf 1433759) (lf 139100905906333) (lf 68727060930605) (lf 116559775957036)) (node (lf 1286173) (lf 1053962173398220994) (lf 16980599019) (lf 136354877866086)) (node (lf 56628003266595) (lf 1777817) (lf 3326223) (lf 56628003266595)) (node (lf 1080961229026328744) (lf 8634112179769926238370) (lf 11543830572) (lf 1080961229026328744)))) (node (node (node (lf 1597603) (lf 12349390998) (lf 1071984270166769830) (lf 10201096216)) (node (lf 10268876947) (lf 1614019) (lf 69826572574823) (lf 14228676692)) (node (lf 1318945) (lf 1513254010252525584) (lf 1153060609606910140) (lf 1318945)) (node (lf 1400875) (lf 14967070875) (lf 3195211) (lf 1400875))) (node (node (lf 22541666164741) (lf 136901614182553) (lf 136905372803303) (lf 13087506460)) (node (lf 10671562903) (lf 1630279) (lf 111225898279995991730552880) (lf 15436734566)) (node (lf 1008894837821472912) (lf 121510330785941) (lf 70927023841393) (lf 1008894837821472912)) (node (lf 130303739125901) (lf 139103322218653) (lf 3424615) (lf 130303739125901))) (node (node (lf 112711552966797) (lf 4094009373) (lf 1925227) (lf 116559507521576)) (node (lf 1269787) (lf 647245) (lf 1024101) (lf 15302656100)) (node (lf 15369281699) (lf 122060287819926) (lf 1157564759124345056) (lf 15369281699)) (node (lf 1450033) (lf 9445746397716005191888) (lf 3391869) (lf 1450033))) (node (node (lf 1187857) (lf 8523341871) (lf 139104127639781) (lf 136350985551916)) (node (lf 88521223397525) (lf 5436448781) (lf 17114816731) (lf 138554572243056)) (node (lf 15503532199) (lf 123709622493337) (lf 3424553) (lf 15503532199)) (node (lf 12685090981) (lf 130307497435301) (lf 1695879) (lf 12685090981)))) (node (node (node (lf 13221568645) (lf 8120639529) (lf 57731273498665) (lf 116558433779736)) (node (lf 10537345173) (lf 1613893) (lf 132507192090855) (lf 15436636262)) (node (lf 2214830105) (lf 123709085556881) (lf 2089087) (lf 2214830105)) (node (lf 102816082665643) (lf 68725718556701) (lf 3178833) (lf 102816082665643))) (node (node (lf 9731907717) (lf 105016045559979) (lf 136904835915945) (lf 15033663516)) (node (lf 1302679) (lf 14564253893) (lf 9445818464107210014896) (lf 16644694136)) (node (lf 15235063971) (lf 990910679573217476) (lf 8658067577) (lf 15235063971)) (node (lf 7449485359) (lf 139103053652125) (lf 3457393) (lf 7449485359))) (node (node (lf 647215) (lf 12685107357) (lf 16040943843) (lf 131952670539816)) (node (lf 102815008792731) (lf 1695949) (lf 13872528070709319761976) (lf 16913268860)) (node (lf 125905424130181) (lf 15101272277) (lf 3227907) (lf 125905424130181)) (node (lf 3288702993) (lf 9445746397715736690848) (lf 3383707) (lf 3288702993))) (node (node (lf 14026940553) (lf 17114325179) (lf 132507057823949) (lf 12482895930)) (node (lf 8117414157133615939732) (lf 15906480325) (lf 9372081034554964132026) (lf 139654889193596)) (node (lf 8486285992611741450374) (lf 16711950553) (lf 3522863) (lf 8486285992611741450374)) (node (lf 103366442385556) (lf 1062975421309026468) (lf 1835143) (lf 103366442385556))))) (node (node (node (node (lf 1204357) (lf 12819308711) (lf 1612345848116068390) (lf 16644104312)) (node (lf 10403094675) (lf 11806492702015303909424) (lf 139104127590573) (lf 131953878499386)) (node (lf 12819112095) (lf 778319) (lf 141304224768189) (lf 12819112095)) (node (lf 92919941079177) (lf 6376104027) (lf 3408193) (lf 92919941079177))) (node (node (lf 319495) (lf 2039993) (lf 62129454227497) (lf 136349643374616)) (node (lf 14295408773) (lf 15369674949) (lf 140203773485287) (lf 17047249022)) (node (lf 123705863954585) (lf 14295916691) (lf 1720444884026638398) (lf 123705863954585)) (node (lf 1053937981860438178) (lf 121510733455517) (lf 3539285) (lf 1053937981860438178))) (node (node (lf 11342585993) (lf 1126003273486385306) (lf 16712016101) (lf 138548935098396)) (node (lf 84628054252200188107210772) (lf 15637979273) (lf 2056419) (lf 15034122324)) (node (lf 24741763391493) (lf 14967054547) (lf 141304359002337) (lf 24741763391493)) (node (lf 12819243183) (lf 17114603743) (lf 3408249) (lf 12819243183))) (node (node (lf 1695889) (lf 12684992669) (lf 62129722712109) (lf 13087637548)) (node (lf 981871590655615122) (lf 1794243) (lf 136904768684216) (lf 138553766936676)) (node (lf 8412490009117514285188) (lf 16711950553) (lf 3326217) (lf 8412490009117514285188)) (node (lf 97318390276241) (lf 15772475619) (lf 10469212167) (lf 97318390276241)))) (node (node (node (lf 1335431) (lf 104465954029718) (lf 1071984270166999238) (lf 92369177608216)) (node (lf 945840594210685075) (lf 11806492700915523780640) (lf 9298240007368015970476) (lf 1597519)) (node (lf 14966579355) (lf 1827023) (lf 141304224522429) (lf 14966579355)) (node (lf 8560118005452542083208) (lf 14832853147) (lf 3547567) (lf 8560118005452542083208))) (node (node (lf 1368199) (lf 12416524441) (lf 136904835916005) (lf 94568469331996)) (node (lf 10268893331) (lf 117111747289221) (lf 9372022478413690945710) (lf 1835215)) (node (lf 725166411895472272) (lf 1744981) (lf 1153061709118423230) (lf 725166411895472272)) (node (lf 90673421238059478307651620) (lf 123709890928797) (lf 3424613) (lf 90673421238059478307651620))) (node (node (lf 24740957888517) (lf 4094124061) (lf 136905372803241) (lf 13087604776)) (node (lf 7969822186296669536392) (lf 1044953874094915720) (lf 1024121) (lf 136353669906516)) (node (lf 125905424130211) (lf 122060287918278) (lf 141304224751841) (lf 125905424130211)) (node (lf 16040452267) (lf 9371954918371161129118) (lf 3539321) (lf 16040452267))) (node (node (lf 1695903) (lf 1135011022429847708) (lf 62129722466349) (lf 15033794604)) (node (lf 85837127663781805736280084) (lf 5436448837) (lf 16980599003) (lf 138553901154406)) (node (lf 11342766243) (lf 16711884953) (lf 3424537) (lf 11342766243)) (node (lf 1080961229026328720) (lf 1876069) (lf 12483354682) (lf 1080961229026328720)))) (node (node (node (lf 873787397950718084) (lf 12752044182) (lf 1071983720075411622) (lf 13087473688)) (node (lf 117108257235091) (lf 1630403) (lf 62129856897071) (lf 1835075)) (node (lf 18144022470681) (lf 15101206733) (lf 1153060609606779068) (lf 18144022470681)) (node (lf 32438747504683) (lf 14698569883) (lf 3244363) (lf 32438747504683))) (node (node (lf 22541666230281) (lf 1531963) (lf 16175145191) (lf 10469629980)) (node (lf 1253527) (lf 1468216364241534982) (lf 111225898279994892218925104) (lf 16107044943)) (node (lf 1008894837687255184) (lf 117112149942421) (lf 8658083965) (lf 1008894837687255184)) (node (lf 103915728511141) (lf 139103053717709) (lf 3457383) (lf 103915728511141))) (node (node (lf 918828892453707908) (lf 8389107757) (lf 16040960235) (lf 15033761832)) (node (lf 32437673631771) (lf 745551) (lf 1024085) (lf 15436873830)) (node (lf 11611218085) (lf 122059885166742) (lf 1157564758855909600) (lf 11611218085)) (node (lf 3288703017) (lf 8302034753247350751392) (lf 3416479) (lf 3288703017))) (node (node (lf 10805715085) (lf 8523341855) (lf 130307900350637) (lf 138550008840236)) (node (lf 121506572230805) (lf 14027432133) (lf 17114816699) (lf 139654083887216)) (node (lf 11745419427) (lf 16711885013) (lf 3522857) (lf 11745419427)) (node (lf 12685090965) (lf 1062977070778040516) (lf 14227767303) (lf 12685090965)))) (node (node (node (lf 11074183301) (lf 8120639513) (lf 66528037642343) (lf 15033630744)) (node (lf 10268876933) (lf 11953868503918561476612) (lf 140203907735787) (lf 16107724912)) (node (lf 2214830097) (lf 16175079633) (lf 1720445434923434078) (lf 2214830097)) (node (lf 102815948431523) (lf 123709890978005) (lf 3244369) (lf 102815948431523))) (node (node (lf 10268778629) (lf 105016045559963) (lf 15638257833) (lf 125354795368476)) (node (lf 1253401) (lf 15637995717) (lf 8892402629997261095088) (lf 16912449615)) (node (lf 11476983971) (lf 990910679573217428) (lf 8658067569) (lf 11476983971)) (node (lf 7449468967) (lf 1826911) (lf 3482023) (lf 7449468967))) (node (node (lf 9961593105864873607174) (lf 16980091067) (lf 16040943787) (lf 136350717116456)) (node (lf 102814874558611) (lf 1679555) (lf 141303956185305) (lf 17047486590)) (node (lf 11611185285) (lf 1777877) (lf 3285391) (lf 11611185285)) (node (lf 7583703085) (lf 9445746396616225063072) (lf 3473791) (lf 7583703085))) (node (node (lf 11879587985) (lf 17114325167) (lf 132507057823917) (lf 13893058618)) (node (lf 8117414157133615939724) (lf 13758931085) (lf 2072701) (lf 8117414157133615939724)) (node (lf 1384489) (lf 15101272217) (lf 3359035) (lf 1384489)) (node (lf 12617973924) (lf 1062977070777794724) (lf 15301927012) (lf 12617973924))))) (node (node (node (node (lf 1335429) (lf 12819308695) (lf 131407277777063) (lf 16912539772)) (node (lf 14161191059) (lf 11806492702015303909408) (lf 130307497500845) (lf 136351925076026)) (node (lf 14966595743) (lf 909391) (lf 139105067180221) (lf 14966595743)) (node (lf 128104447402149) (lf 6376087579) (lf 3440961) (lf 128104447402149))) (node (node (lf 581639) (lf 12416524441) (lf 66527500738601) (lf 138548666662936)) (node (lf 7822122132367603810436) (lf 14295801989) (lf 140203773452463) (lf 14227767375)) (node (lf 88521223381137) (lf 1794259) (lf 141304358887615) (lf 88521223381137)) (node (lf 1053944579064430763) (lf 139103053766813) (lf 3211615) (lf 1053944579064430763))) (node (node (lf 11342651529) (lf 1126004372998013082) (lf 136904835899561) (lf 139648446742556)) (node (lf 84122774184073) (lf 1044953874766020804) (lf 2056403) (lf 125358553464916)) (node (lf 55528357437477) (lf 14967054487) (lf 141304358969569) (lf 55528357437477)) (node (lf 16040468655) (lf 15101321375) (lf 3424633) (lf 16040468655))) (node (node (lf 1302663) (lf 16980091053) (lf 68727060930661) (lf 11543371820)) (node (lf 981886983952629915) (lf 1925315) (lf 1153058409375531192) (lf 139653278580836)) (node (lf 1368103) (lf 15101272217) (lf 3162383) (lf 1368103)) (node (lf 132503030800529) (lf 15504007331) (lf 10470088732) (lf 132503030800529)))) (node (node (node (lf 1335443) (lf 12752191654) (lf 1071984270166999206) (lf 94568200896536)) (node (lf 1220629) (lf 565315) (lf 1957999) (lf 1695939)) (node (lf 12819095703) (lf 1958095) (lf 139104127525053) (lf 12819095703)) (node (lf 8560118009301034123400) (lf 14967070931) (lf 3227973) (lf 8560118009301034123400))) (node (node (lf 1630343) (lf 16711622825) (lf 15638257893) (lf 102265050841116)) (node (lf 10268893331) (lf 125908377182341) (lf 1974385) (lf 15301640271)) (node (lf 1008894837821505688) (lf 12544200349672429617172) (lf 1148555359906676926) (lf 1008894837821505688)) (node (lf 90673421238059478307602444) (lf 139103322218701) (lf 3457381) (lf 90673421238059478307602444))) (node (node (lf 42334217805837) (lf 8389107771) (lf 16175145129) (lf 11274936360)) (node (lf 7969822190145161576584) (lf 1044953874766020744) (lf 991333) (lf 138552693194836)) (node (lf 11611185315) (lf 122060287918230) (lf 141304224686305) (lf 11611185315)) (node (lf 12819226791) (lf 141302345490653) (lf 3187075) (lf 12819226791))) (node (node (lf 1695919) (lf 1564735) (lf 132507057873125) (lf 125355869110316)) (node (lf 85837127663781805736280076) (lf 6241787981) (lf 16980598971) (lf 139653412798566)) (node (lf 127004935774371) (lf 15101272277) (lf 3391773) (lf 127004935774371)) (node (lf 1080961229026295952) (lf 13134568226422339960868) (lf 1597575) (lf 1080961229026295952)))) (node (node (node (lf 10000343173) (lf 1515577) (lf 1908841) (lf 10201194520)) (node (lf 10537312403) (lf 1728707) (lf 69826572574767) (lf 1835203)) (node (lf 2214846493) (lf 16174948557) (lf 1139548160517701820) (lf 2214846493)) (node (lf 32438613270563) (lf 9224371956933029675162) (lf 3260747) (lf 32438613270563))) (node (node (lf 9739988966106397196292) (lf 1414164371881812010) (lf 132506789404841) (lf 13892812828)) (node (lf 10671546515) (lf 1892551) (lf 132507192107217) (lf 16107823216)) (node (lf 11208532131) (lf 119311307415701) (lf 8658083961) (lf 11208532131)) (node (lf 8707709974640019669132) (lf 121510330736797) (lf 3375473) (lf 8707709974640019669132))) (node (node (lf 647185) (lf 8389107741) (lf 15906726115) (lf 125355600674856)) (node (lf 32437539397651) (lf 876623) (lf 827477) (lf 16107962480)) (node (lf 11342749829) (lf 1777753) (lf 1157563659344281824) (lf 11342749829)) (node (lf 26941055115281) (lf 9445746397716005191840) (lf 3473789) (lf 26941055115281))) (node (node (lf 10805715081) (lf 12819325103) (lf 139104127639725) (lf 139649520484396)) (node (lf 121508719730843) (lf 15906513101) (lf 16846250171) (lf 138555109113976)) (node (lf 15503515811) (lf 14564368537) (lf 3391789) (lf 15503515811)) (node (lf 12416491669) (lf 1062977070778040484) (lf 14228185172) (lf 12416491669)))) (node (node (node (lf 13221666949) (lf 66524279021593) (lf 62129454243881) (lf 125354526933016)) (node (lf 14295441557) (lf 14295867589) (lf 132507192090799) (lf 16643981379)) (node (lf 2214797329) (lf 15101206673) (lf 1720445434923434046) (lf 2214797329)) (node (lf 129205167038635) (lf 139103322218715) (lf 3342673) (lf 129205167038635))) (node (node (lf 11342520453) (lf 855787295844155546) (lf 136905372803301) (lf 126454307012636)) (node (lf 18143619751945) (lf 14027382921) (lf 9445818464107209818288) (lf 16913129596)) (node (lf 15235113123) (lf 972894631594852500) (lf 8658034801) (lf 15235113123)) (node (lf 91277957943850287122169894) (lf 1576312102422429726) (lf 3539313) (lf 91277957943850287122169894))) (node (node (lf 1187975) (lf 103916399599773) (lf 15772442795) (lf 138549740404776)) (node (lf 120409073885339) (lf 1794253) (lf 140754200363224) (lf 126459138850916)) (node (lf 15369347237) (lf 16711885013) (lf 3326211) (lf 15369347237)) (node (lf 7583703081) (lf 15504023779) (lf 3539327) (lf 7583703081))) (node (node (lf 14027071633) (lf 17114325151) (lf 139104396091597) (lf 116560715481146)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 14020102025498287898684) (lf 8117414155484147122316)) (node (lf 89464347826477860678582308) (lf 136904298930329) (lf 3522875) (lf 89464347826477860678582308)) (node (lf 12617973908) (lf 1892455) (lf 15436144742) (lf 12617973908))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcea37ec1dd0509 0xb9c00a46ff854a 0x1c0609c81a505cf 0x1c0e21b8173031d) (w 0x48e094812300e1 0x1652094c3ab0a21 0x416c855b0b82 0xe7c1d782ea8ab7)) (q (w 0x16862ea85a08b2b 0x1c161d183b505d5 0x16ba2c5c5630b15 0x17242c345af8b7a) (w 0xfaa384c5c70e0f 0x3c0b2470b8276 0x176c2d8470d800a 0x1c4611784e08e1f))) (q (q (w 0x174a389c22509c1 0x17542c245d38baa 0x113622687108e2b 0x11f623e815f07ed) (w 0x158602e85610ad5 0x1c22b5c0a30405 0xc9419e47118256 0xc841a64095812a)) (q (w 0x1c662ed85828e2f 0x104c1f281d10955 0x1c6e0b9820f0822 0x5238ec321069d) (w 0x5238fc099014a 0xa32390c15302c6 0x1c960ea87238236 0x103a393c4930961)))) (q (q (q (w 0x132a394c3df0862 0x1c141f083fb0662 0x171e2e485c68663 0x1762395c4ef0995) (w 0x17242d9472d8bb6 0x176638c85d88b67 0x2640ff47198a3e 0x1cc639685b68e5f)) (q (w 0xd42399c4b10a3a 0xde427247358642 0xfc419f47378462 0xeac19e43f189ba) (w 0x1ce6274851289bb 0xcf226ec37109b9 0x1cf61b8873b875a 0x15a42c9c5d10b25))) (q (q (w 0x16da2b4c05d05b2 0xd7c27145d18bb6 0x1d0608680e48e7f 0xa223a1c3e307f1) (w 0x89427147458bb2 0x1c6638c82848e8f 0x112411681590319 0x1b442a386cc8e93)) (q (w 0x17b400a474b8d8a 0x17242d646798cf2 0x1d36192808c8b5b 0x1c23a7c31d07b9) (w 0x523a8c5f70d52 0x1c542b746938d26 0x1d5615083fa8ea7 0x16aa3abc44509c9))))) (q (q (q (q (w 0x24c0ff47158e2a 0x1d6e04c874c8eb3 0xa2a2bbc5d50aed 0x13ac382475d8e12) (w 0xfea3afc5130a32 0x12042894761854a 0x1d960a581fc8ec7 0x15c22d5c5d50b55)) (q (w 0x41403845638ac6 0x1d9e0b682128ae3 0xa323b4c2a507f1 0xadc1a8476b8e12) (w 0x91e27a82468edb 0x7f23b7c4e90a21 0xbe4288477184ce 0x9fc108477385f6))) (q (q (w 0xf74083812c8eeb 0x11e41fb410787a6 0x15be2ea856e8eef 0xfda2eac14f0ee1) (w 0x80a3bcc15f090a 0xfd23bdc267029e 0x72c038477d87be 0x1e062a084de8eff)) (q (w 0x1b5a2d8c5d10b61 0x13b417545d18a7e 0xcf23c2c4eb0f07 0x112c26f47878992) (w 0x5c413b820c8f13 0x1e3613d82108f17 0x90c12281050efd 0x13bc27a86fa8eff)))) (q (q (q (w 0xee4190833c8f1f 0x1e4e0ce82448f23 0x15143cac3c50a59 0x1e660ac82008f2f) (w 0xfda3cdc2770481 0xa941fa479d87c6 0x1e6e0cd879a8f3f 0x1c406d82790485)) (q (w 0x153c3b140db8f36 0x1b2c2a786c48f37 0x4341c983cc8f43 0x4bc03081348f47) (w 0x11c423f8782825f 0x90209ac5190a2a 0x115425581d1039a 0x12ae08580e2839b))) (q (q (w 0xd4a3c1c0b50ed9 0x14fc32047a5856e 0x1ea614f833a8f4f 0xf841fa47ab8e0a) (w 0x2bc1a747ad88de 0x78e0f180708f5f 0x1ec61e083270699 0xf4a3d9c4710971)) (q (w 0xaac17547b58782 0x1ede19d84eb09da 0xd5c1ef83210996 0x18f426686450c6e) (w 0x18cc2688639099e 0x18f420b87688f73 0x1eee2688639099e 0x1ee43dec3ab0c75)))))) (q (q (q (q (q (w 0x134431c84cd0c8a 0xa9421783f88f73 0x10ac3d347bf87be 0x1e9a3e0c4cf0c7a) (w 0x136c3e083f708f2 0x133432287bb0f72 0x1e9e267863d07be 0x18e426782a50c79)) (q (w 0x1ef41a047b989a2 0x1c8419280990f72 0x191431985e70f4e 0x18f42688639099a) (w 0xc8c1a047a7899e 0xd5c29f84da8f77 0x1c1420e83230676 0x11cc241864105d6))) (q (q (w 0x191431b863308f2 0x18e4267863d099a 0x1e9e3d3863f09a2 0xf8c198871f0681) (w 0x1e9c1fd84c50992 0x191431b86330bce 0x18e4267863d099a 0x133c31e82a509a2)) (q (w 0xd02198c4d10c72 0x1c8404c83250f72 0x133c31e86330662 0x1ef426886390bce) (w 0x133426886450c72 0x1c7e155833a8663 0xc4a3d3c4c70f6d 0x1742b385590b36)))) (q (q (q (w 0x2141c680e48ab3 0x1ede1d187ba871b 0x4d428982f90f09 0x13e408480e4826b) (w 0x62a11fc241047e 0x10bc20842f98862 0x16523dcc3df056e 0x1eee28c851309d6)) (q (w 0x1c423dec0b50425 0x1c1c2b64711824a 0x1f0e15483f88f83 0x13141f085950a21) (w 0xa7c1ae833a8b2b 0x14c0dc47c5898e 0xb642ae85968f8f 0x165e12582848abb))) (q (q (w 0x83a0a2c1450301 0x131c3d547c982da 0x1a94361878509d6 0x10c41fb47ab89d2) (w 0x2d411382108f97 0x8ac1bf84e28f9b 0x1f4622284de8f9f 0x138a3e9c29b065d)) (q (w 0x2d410847d586da 0xe061c084e48faf 0x2d41a847d988a2 0x93408d82868fb7) (w 0x1f7e05c82128fbb 0x1b72383c7070ae5 0x152c22647e18a9a 0x1f8e0af8202889b))))) (q (q (q (q (w 0x6022b9c5c90ae5 0x8840fe47e58e0e 0x99c3f4c1550fcf 0x1eee2a787ba8fd7) (w 0x83a3b5c76b09b5 0x13923f6c22102e6 0x1fc622887ef86d2 0x14fc3b547f3845e)) (q (w 0x1fde2a687468feb 0x134437c83690dba 0x134437c47f989d2 0x1ff61bd84e28ff7) (w 0x1d1a3ffc4d70dcd 0x8940fe480186f6 0xf7417a833a9007 0x2016263837305eb))) (q (q (w 0x1d7a17ac4c705e9 0x28c134834105f6 0x18a4263811b0c8e 0x1b4427587050446) (w 0x1a9436187850ff2 0xdbc36e480789d2 0x9a405181fe9013 0x1b4408d86471017)) (q (w 0x201e40384e90ff2 0x1fe436883770f55 0x201436e480d89d2 0x1e1408988070c52) (w 0x1a943fc86d10e0a 0x201627486c309d6 0xdc426e81f509c5 0xd5c3d54807898e)))) (q (q (q (w 0x108c10e853f0ed6 0x19dc0ee88070df2 0x20143fc86d104ce 0x13a436e880d0c52) (w 0x77410e87f48847 0xbec1b7833a8f57 0x1e1426384230ebe 0x1a943fc86d10e0a)) (q (w 0x13a436e86c309d6 0x1fe440486d08847 0x101c25647f589d2 0x69c26184bf0282) (w 0x7e4031807d002a 0xbd408382ad0132 0x99c3fa833b067a 0x11fc18c87bb04d2))) (q (q (w 0x131c26284230dea 0x1c143c2860909de 0x13ac35287f90da2 0x13a436e880d0d86) (w 0x9440518646855b 0x122417d86770682 0x131c15682490ebe 0x1c143c284ef0d16)) (q (w 0x13ac35287f90da2 0x1e9a128c4e90d86 0x1b7412886e706b6 0x1a943fc86d10e0a) (w 0x94627486c309d6 0xfec1a080990e41 0x182426384c50556 0x1fe436887050f0a))))))) (q (q (q (q (q (q (w 0x13a436184eb0d4a 0x1e12156c2510a02 0x1b0c27587050f8a 0x13a435287f90da2) (w 0xc662e4856c85eb 0x101e225837b09cd 0x84c10881cf0ae1 0xeb41b783428847)) (q (w 0x15b61d1839689cf 0x15c6190835d0679 0x8422e4c4630a2d 0x112c2a94705844a) (w 0x80a390c4e509c6 0x8bc272475f84b2 0x16662cc82d88f0b 0xd441a983270799))) (q (q (w 0x1eee1f384ca8f4f 0x63a2c7c5c10b1d 0x17060f3818f808a 0xfd22f6c5ed00e1) (w 0xf7c20647c58882 0x201605a80ce8feb 0x1c2403c31f07b5 0x322404c27d04fe)) (q (w 0xc2c209480d815a 0xa4c158480f861e 0x2cc1e383528563 0x2046252852a8167) (w 0x204e27b819f0481 0x8322f6c67d0bd9 0xd4a40ac02b005a 0xe242964817816a)))) (q (q (q (w 0x2ec108438b8716 0x206e18f83d49033 0x90240ec4f70481 0xd8c1e9481f833a) (w 0x208e1e2831d1043 0x502412c0b90421 0x176c2be482787c6 0x15fe2c6857e8afb)) (q (w 0x176e21384290dc1 0xefc16c85930b4d 0x164e27a852e85b3 0xf5a2d3c2b70819) (w 0xc343d14829878a 0x3d607a838c8f47 0xfaa1c6c30f0959 0xa6438543eb8532))) (q (q (w 0xf3618683cc895b 0x5ea254c30f0951 0xa4024417b805a 0x101e2a884068093) (w 0xc4a2c9c27b0b25 0x9c15a43138602 0xde0118036856b 0xefa147c28f0539)) (q (w 0x11c3a4429d860a 0x15b6191856c877f 0x16522e0c44f0b81 0xc3c0e645958532) (w 0x4d61498134839b 0x2385c2210e35 0x159c02e40018abe 0x157e2bc81be80bb))))) (q (q (q (q (w 0x16d20dfc57b037d 0x16f42dd45678b7a 0x157e2de855e8af3 0x6fa2bac58d0ae9) (w 0x173c02e41bf8b1a 0x15962c0856480bb 0x52000c5810001 0xa4c00a42998532)) (q (w 0xb7616e80148527 0x5214bc2970029 0xb9400a4295852a 0x15ee346801485cb) (w 0x522c0c68f0029 0x193400a458d8cca 0x16ee35280148b6b 0x522dec6990029))) (q (q (w 0x1a6c00a45cf8c66 0x193635080148c67 0x5230ac6150029 0x1a5c00a46658d46) (w 0x5634e80148d1b 0xbaa008c01105d5 0x4c17540098012 0xbae2f782ea8027)) (q (w 0xad618182910569 0xa522c0c5f30b01 0x17c42bd4295805e 0xbae2f982ea8af7) (w 0x16322b6c4ed0ad9 0x17a42da458d8bd6 0x16ee30485ba8b6b 0x173a2dec5fd0b79)))) (q (q (q (w 0x17fc31945cf8bce 0x17ae2fb86928bcf 0x18522f7c6050c99 0x181c33245e38bc6) (w 0x17de2fd868c8be3 0x36a00ac6010029 0x160403840db84be 0x17aa0cdc19b033a)) (q (w 0x38417245fb8022 0x17fe263833e8bfb 0x180632b84670cb5 0x17f627c85fd0485) (w 0x132a123c27b048d 0x13e41cb461587c2 0x12941f284608c67 0x1996263833c8c9b))) (q (q (w 0x1a3636984270ca9 0x198a347c4a50819 0x18ba349c24d04a6 0x1a5e349862d0496) (w 0x1a6600980110bdd 0x17ea14ec5a90539 0x442e745a98026 0x4433c45cf8026)) (q (w 0x122434c45fb8026 0x145428c84eb09da 0x165e0ea85968d37 0x13241a6469d8cda) (w 0x103615b840d0d43 0x1a8e00880130b19 0x10ce2a5843309c1 0x13ac27684890011)))))) (q (q (q (q (q (w 0x7fa352c5150a32 0x17542fb871b812e 0x53c0fe474984d6 0x28404b85ee9057) (w 0x20be00885bc905b 0x11fc351c0090d45 0x6ba418c6690ce2 0x1a6a0ebc1d70096)) (q (w 0x1a6234dc6bb0d4a 0x242fd46998012 0x1a9609d84ca8bf7 0x147a419c3690fa1) (w 0x10e427248358926 0x187241cc369106f 0xda4271483b8a9a 0x20ec41fc225107b))) (q (q (w 0xa142ec88349077 0x12c2420c2710bb3 0x89441c4843891e 0x1d2405081fe908b) (w 0x1f74124863b044a 0x8642a6869d050a 0x1b5441a86dc8d3b 0x153434e85830e5a)) (q (w 0x1b7234ec1df0a82 0x15042a6869d04e2 0x3c00380a68d3b 0x1a76422869c8e93) (w 0x5ea422c22509c9 0x1a7441d4847839e 0x2ec1e6834c8d3b 0x73c09b817a9093)))) (q (q (q (w 0x1c1c0bf484b8426 0x1a7434047078516 0x15342a586d70a9a 0x213608d863a8d3b) (w 0x20fa427c4550951 0x1cb4291469d8d3a 0x21241a845238b06 0x173e00485ce9093)) (q (w 0x1f72428c2690a29 0x242d4485384e2 0x3a407e80a68b53 0x6a40f7800f00c2) (w 0xbf40db81b90382 0x13b41fd8699003e 0x80c28b84c509d6 0x1aec133815f090a))) (q (q (w 0x6e62a286d88353 0x1bac0e0c8410df2 0x1a6419384cb07be 0x1aec280848308e6) (w 0xbf60ef824b0432 0x13b41fa82a10d31 0xbf428b84c509d6 0xca42f742fd8d76)) (q (w 0xfdc265816302a6 0x92c10c81c08a03 0xf7c28041c183be 0x141428581c10dd6) (w 0x70437542fd85fa 0x145a0e0c2fd085e 0x19ca17ec4eb08e6 0x189434381a90382))))) (q (q (q (q (w 0x1cc425841a9895e 0x140626b86e28383 0x1b620d4c6cd0352 0x6a60d486f10a9e) (w 0x141620f84930e65 0x1cce150842f07e9 0xf7c42ac3270995 0x123c1e4852890af)) (q (w 0x107c42084b10df2 0x11cc34c88570dd6 0x144423186bb0906 0x86414685890af2) (w 0x77c28a82490236 0x145413486430a02 0x1464241850090af 0x13ac35d84ed0d32))) (q (q (w 0x189434381a910ae 0x1ccc28048598d9a 0x8640ef88410dd6 0x1a6442c82490a0e) (w 0x131427584ed04a2 0x1aec31286cd10ae 0x1a62283c1a90d0e 0x1454238847f09da)) (q (w 0x31242bc6bb0a32 0xd5c00085610156 0x66418e83dd0b32 0x13c0268197032a) (w 0x6bc0d681d70db2 0x1b8c34c81470706 0x118c23c847108fe 0x1ae4301869f0a22)))) (q (q (q (w 0x24442b82490d76 0x2ae15087c48003 0x14841de83d90db1 0x94434c8271062e) (w 0xc6400084eb09da 0x16142c3872d0aee 0x75408d828d0b06 0x9a433986430432)) (q (w 0x1bc442b824904ce 0x189436681a90a0e 0x1472000c6870d76 0x1a7400040c58926) (w 0x6a622287ee8003 0x17c218bc37b0fa1 0x19140ae814f012e 0x93440181ff0cea))) (q (q (w 0xe0e11282490496 0x1bb4283c37b106d 0x154c10c83831082 0x146c11284af0c4e) (w 0x151c36d459983be 0x16662cc86fb0d3b 0x1664271837b0db5 0x1b6a2ccc689044a)) (q (w 0x16643798225080e 0x20d2000c0010dee 0x9c4290440784e2 0x20fc2a686548b33) (w 0x6000865f0cba 0xc1618383050a39 0x1ad228ec4850a2d 0x132a3e2c6ab0a9e)))))))) (q (q (q (q (q (q (q (w 0x136a3e8c2970532 0x1d7621481df0eba 0x1fbe13382690c59 0xbbe17782ed065d) (w 0x20de18083070965 0x21662a285430dad 0x216437a854f0db9 0x2176138859690b7)) (q (w 0x217e336815f0da5 0x4a430c4d10001 0xf623e3c14f0f8e 0x59c20143d9863a) (w 0x4c004882e90c7 0x20be37086b108fe 0x4c00480110029 0x11e424188658d6e))) (q (q (w 0x1204244886490cf 0x20be433882e90cb 0x21a60ea811b0ed5 0x1052435c4790a21) (w 0x1fe428a486d856e 0x21c62a286c490df 0xf522d4c6a90b51 0x12d41de83570622)) (q (w 0x171c2bc852109b6 0x160c2c385890e5a 0x1364138885d0aaa 0x19ac365887383b2) (w 0x133c363848508f2 0x21c4368821f08c6 0x1840f787c690eb 0x28407485eb00d6)))) (q (q (q (w 0x14c08080fd012e 0x1b1a074c5a90d52 0x133c0f7c6c90e66 0x3a431c824d1082) (w 0x16a410f867f03be 0x13ac27684c5095e 0x11a40f740e98a2e 0x87c12588731082)) (q (w 0x19ac0ec84af0da2 0x1314368867f01d2 0x145c27584ed0b52 0x19fc43888750f42) (w 0x123c21785a681d3 0x1cb4363851f07be 0x21cc364858308d2 0x19ac138884110ba))) (q (q (w 0x1b4410f826703be 0x1e84257824910e2 0x1e82074c67f01d2 0x1b1a074c0e90852) (w 0x16a424181ef899e 0x146428a84eb09da 0x1eac1ab88288f8f 0x19ac31c811b0d8a)) (q (w 0x1b44124826704d2 0xf5c1de85209053 0x160c36283570e5a 0x9c442e811b0eba) (w 0x99c134866b0c72 0x1b12414c829043e 0x1d3e26d83570e9e 0x9a433587250c71))))) (q (q (q (q (w 0x17342c5824904ce 0x1f1c41486cb0e9e 0x16a210fc61b043e 0xf7c27584ed0e66) (w 0x1b24365886b08f2 0x109c21084290d8e 0x19fc30d80e9043e 0x17c2074c00110c2)) (q (w 0x1afc00980090022 0x12d40de8558843f 0x134436747258962 0xfea074c00101d2) (w 0xcc0a2474f87c6 0x1f1e2688652828b 0x1f1a414c11b0f55 0xfda000c00101d2))) (q (q (w 0xfea3e3c3df085e 0x2842fb47d38fa6 0xfda430c63b012e 0x5dc20748718882) (w 0x18c42b4487387ce 0x13c429445e58bca 0x6ec0bf4631893a 0x25c2f541bb837a)) (q (w 0x25c2f341bd8142 0x13c2b445e78c7e 0x35408a80ec90eb 0x4560ef872281ab) (w 0x1db2391c2250401 0x179a43bc0b90652 0x16322f3c63f0142 0xdec422463f82c6)))) (q (q (q (w 0xf8c23e4879888a 0x21ee1b284de88fb 0x7fc401814f0379 0xcfa43ec22504ca) (w 0xf1438b487f8992 0xa9443f83f89103 0x22160d081409107 0xb42443c2230425)) (q (w 0x212c3824889863a 0x222e26b86e49097 0x22360aa825903f9 0x6920f1c1e703c5) (w 0x374121488f827a 0x223e0e4888e9123 0x1dda3c2c4510f09 0xfcc28b47778886))) (q (q (w 0xed42fd43f38682 0x13b415585fa9127 0xbf41f9c3f30682 0x19e419286810756) (w 0x19f4101816302a6 0x225e128886a912b 0x1eac29885370d0a 0x17ea44cc11b0ed6)) (q (w 0x143c1da83fb07c2 0x105c3d5489b8cfa 0xd5c3bb83f90d0a 0x226c1a083430992) (w 0x80411686110236 0x99c331824902b2 0x105c44c489d8f6e 0xd5c1bb83f90c22)))))) (q (q (q (q (q (w 0x226c1a083430992 0x75410d87b70492 0xed430a85fa86ef 0x19e419283410a12) (w 0x192c1bb816302a6 0x198c15287b7113a 0x19f4317889504ce 0x133c34184cd0d12)) (q (w 0x19e419283f286ef 0xbf4101816302a6 0x1a0c1bb83b904d2 0x19f426684cf0d12) (w 0x1a1c26e868086ef 0x54c33c832506ee 0x57c13643f382c6 0x1f9414643f387e6))) (q (q (w 0xfcc39e868089bb 0x19e419283770d0e 0x7fa1f9c16302a6 0x1a1c1f9873d844a) (w 0xddc343872306ee 0x11cc24185fa87e7 0x150427147e58cfa 0x7fc28684e2912b)) (q (w 0xdd419e8899844a 0xfcc34184d30d12 0xcfa1bbc3770d0e 0x52c33c43f386ea) (w 0xc841bb489b82ae 0x1a1c2a6871286ef 0x111426a868909a2 0x134434384d70d06)))) (q (q (q (w 0x1c121bbc3770cfe 0x13141fa489d908e 0x4d623c8513026a 0x1a021bbc3770d01) (w 0xf8c3b4489f8a9a 0xff419b84e49143 0x19f41d188929147 0x22961ba84e49127)) (q (w 0x19fc1f181530ed1 0x229e26784d10d06 0xcdc1f1815307f1 0x1354269867f0d06) (w 0x227c389433786ee 0x13940fb88a09153 0x134c19b867f0d06 0xddc454868909aa))) (q (q (w 0x1a5e34b8828866f 0xcde19b88a70d0d 0x1a0a414c3750e8d 0x19fc26b88a1888a) (w 0x227e44f83371052 0x2282453c37109c5 0xcdc44f868909a6 0xcd43f283fa866f)) (q (w 0x133434483770646 0x54c1f184d10cfe 0xcdc34384cf0d06 0x1f961ae86fe866b) (w 0xa941fd84731126 0x54c1f184cd0d12 0x134433f84cf0d06 0xcd619a83370d0e))))) (q (q (q (q (w 0xcde04c80a50cf1 0xcd41bb84d10cfe 0xcd419b83769127 0x1a042a68316866b) (w 0x135426b86890d06 0x224c34383350cfe 0xcd62a687fc862f 0x13ac2894337844a)) (q (w 0x16c62d8840086ef 0x224e27683a30a29 0x12ca44fc4690961 0x10ec27045b18b62) (w 0x2286225871289c3 0x132a454c3a30679 0xc8419d48ab87ca 0x22be0aa8770915b))) (q (q (w 0xd4c3d381111031 0x21ee225887a8f4f 0x8021c0c2310701 0x1bfa458c09f02be) (w 0x74414048b38642 0x10ec20948b58a4e 0x125c2488568916f 0x125e22888a48923)) (q (w 0x1f5245cc4510e25 0x10b427248bb844a 0x20d424981c0917b 0x7060e0851e917f) (w 0x1cea460c0a30e75 0x106445f473b864a 0x11442a384de9187 0xd7c19e436586ca)))) (q (q (q (w 0xd7438b44518642 0x126c1f285a689bf 0x10ae215877c918b 0x231e05a83610e69) (w 0x7f2464c2650ad5 0x13cc42a48cb82a6 0x11fc238869890ab 0x120c34c48cd8d76)) (q (w 0x2102467c6bb08e6 0x18dc2e748418a72 0x18de0b987de8b9f 0x1f440f180390e05) (w 0x13141f3870b00e2 0x22dc208852703a2 0xac08786370692 0x5cc4078213041e))) (q (q (w 0xe621d84e509c2 0x56c0a682950821 0x1e40c6434987be 0x6c15840798316) (w 0x32c00b80ce8037 0x10ee0bb82128563 0x138612e82710d0d 0x100a293c0450321)) (q (w 0x72c0d244038832 0xcec04c82928c6f 0x7743354687867a 0x1b3c2a586ca8e07) (w 0x1b6c2a586d68e17 0x1fc610b87f0901f 0x22de277825d0485 0x23462de80970c79))))))) (q (q (q (q (q (q (w 0x234e0a581570b75 0x230a46ac1590ed1 0x56c0c848c388ce 0x2dc3ba4191807e) (w 0x1c3c0b38402816f 0x12c413785b7041e 0x124c23384191186 0x235e0b982129187)) (q (w 0xfe01f82a90595 0xb2e19280830681 0x23660b8827d041d 0x7b60c5807903d9) (w 0x236e015802d0425 0x23760a58157052d 0x83a46fc3250402 0x3fa087c213021e))) (q (q (w 0xd52470c25f01ba 0xa02471c3290172 0x218c10748e58216 0x20c14c48e78e1e) (w 0x23a619d833d003e 0xba42fe86370489 0x386070800f000a 0xd2e1a583470591)) (q (w 0x4522fec3210d99 0x442dd41158432 0x4a31bc6c30026 0x80a475c39d0752) (w 0x11dc28948ed82ca 0x23c603d804891df 0x802479c19f0489 0x23de04e88f582ae)))) (q (q (q (w 0x18da47cc13d02f5 0x1a6231bc6c30012 0x19f42fd46998d76 0x1a8e33486a28bf7) (w 0x1932347c3e50d1d 0x11cc433464d89e2 0x219623b886490cf 0x10aa0dec0a30379)) (q (w 0x10d4462442b88f2 0x20c64328830918b 0x101a1c1c24f0705 0x11ec05544078a72) (w 0x1cce1ef87328157 0xe243dc55110f5 0x11240c840398452 0xfe224803e8323))) (q (q (w 0x2352070c4f901c1 0x10c41a448d58892 0x1e0e1b587828693 0x3a2211c8db0845) (w 0x18d42f240e982fa 0x18d610d875c8bcb 0x12423aec4c911d1 0x3ac34b4491860e)) (q (w 0x1c9641b87248d2f 0x7ae0f5806303e1 0x3820f8c3e91109 0x14fc31a40e18016) (w 0x1a5e0d586968c6b 0x1442392c0250e49 0x18ca442c2510746 0x5742f8463381be))))) (q (q (q (q (w 0x11bc10f48e9829e 0x112c45248fb88f6 0xb9c17284fa91fb 0x72c14044fb8fa2) (w 0x23fe087820f0282 0x1c2e365870b0f11 0x144a3d7c3290f5d 0x116440e490188e2)) (q (w 0x13e406f8242903b 0x241623783f69207 0x1da2483c4f70489 0x54c101490987c2) (w 0x241e0d089069217 0x1e4a437c3b310dd 0x37e12f80df09f2 0x1e4e36c85490de1))) (q (q (w 0xbfc28a490d8df2 0x150427482ff8a26 0x196c20c8658921f 0x109437444198cae) (w 0x107c37049118836 0x106620c89110dbe 0x2322488c4870025 0x11dc0094913829e)) (q (w 0x13dc06d49158912 0x37c02980510026 0x11d448840db801a 0x19540ef86d69223) (w 0x54448881b6922f 0x1bc423386f69233 0x222c36744678dc6 0x36c48c81b7122a)))) (q (q (q (w 0x244c12f80df033a 0x8ac3de41b7829e 0x246e15e84149117 0x194c36384270d99) (w 0x21b622a886c923b 0x247e1bd843905a1 0x30a490c21703f9 0x14f437847c18f82)) (q (w 0x249626986c69247 0x244c0db892789aa 0x37c0ce80db1232 0x8bc3b240db84be) (w 0x15341d9851481bf 0x8be26986b0836f 0x40406e80a10b01 0x133435d40fd81fa))) (q (q (w 0x244e2c986c28203 0x16023f3c25d0fcd 0xb1a48cc2130106 0x8741424929854a) (w 0xc2c18787f49257 0x24b62a786ac8feb 0x20bc35f492f8d7e 0xb8417184cd099e)) (q (w 0x1c5c35449318d76 0x24d626786b09267 0x24de35b887b0d59 0x82c20a49319262) (w 0xd5c1ac89329273 0x1602499c30b061a 0x105249dc14f02ba 0x57c3af46a18d42)))))) (q (q (q (q (q (w 0x24fe12e81fe927b 0x69407a81390405 0x1b417182410486 0x97428940f580de) (w 0x250e11181fe9283 0x8024a2c0ad0425 0xc3440b49478446 0x252635683670616)) (q (w 0x133c35884410d6d 0x1de40f4494b8d76 0xc24187894b097a 0x24c435b806f00ca) (w 0x133c35884cd0d7e 0x1dda25ec4c50d76 0x1adc26284bd02b2 0x133c35884cd0d7e))) (q (q (w 0x24b428944bd8d76 0x1afc49886b7097a 0x24ba25ec6bb099a 0x1de635d86b7099a) (w 0x12e425f844303d1 0xc3c25e82670ef2 0x1adc03780650612 0x1ac426686bf1262)) (q (w 0x12f649b86bb099e 0x1ab2216c42d0fe9 0x2740fd46b79002 0x232c0bd89188ef3) (w 0x1fd600e822f085a 0x1ab2393c4170e4d 0x24b635f89198a9a 0x7fa48cc9190d6d)))) (q (q (q (w 0x1bc11288030fea 0x1fd60be89190d7e 0x1adc496842d045d 0x1b0c2a386ac885b) (w 0x8644588618925f 0x151c3618841042e 0x92425e81df0d6e 0x1ab421686b30fea)) (q (w 0x1ac433e84d50d52 0xc9414b48b189a6 0xfc4498c15302c6 0xfc611887370402) (w 0x186410c8841125d 0x22c413680a307e2 0x17cc33e84d50d52 0x1fd412481df0d6e))) (q (q (w 0x13f425e842d0d66 0x24ba33ec4d30d62 0x16242bc84b10926 0xfc239bc531097a) (w 0x124c48943f1813e 0x13fc2eb85790962 0x18641f886a90736 0x19a42358737022a)) (q (w 0x19f412d82590b9e 0xb6c18784d30d62 0x17cc17082e3061a 0x9240ef86b70a62) (w 0x10b4359841f0fea 0x1d1441a439b897a 0x1adc1cd892c8baf 0xc3c274852e8737))))) (q (q (q (q (w 0x26c4a1452f861a 0xecc1b183d48cfb 0x18d4089811b0b9e 0xb6c4a486191266) (w 0xb841718309061a 0x1ab41cd86bb097a 0x9742fd46b78d7e 0xb8c17082db04e2)) (q (w 0x1d1604f89428e6f 0x1aec30c84d10d52 0x14bc36187370736 0x4f420a461984de) (w 0x4f6185830f027e 0x4f40d281b301f9 0x118c25884930d66 0x12f403782e30a2e))) (q (q (w 0x44c1d980fd89de 0x77c08a876b0b9e 0x13bc39b82410d5a 0x14bc36182710bf6) (w 0xb8c17082db04de 0x172c2bc85cd0b16 0x10a430c893309b6 0x1aec25e853f0436)) (q (w 0x284101413d8736 0x238c072819b1276 0xc2c0368065061a 0x13bc12182410be6) (w 0x1b0c13885fb0e6e 0xb8c17082db0a5e 0x3cc07e406584de 0x94c09c85cf0406)))) (q (q (q (w 0x19433481a501ea 0x136c2e58579027a 0x90c12086191266 0x9c42fd84ef0e6e) (w 0x1adc137852f0d86 0xb6c0ef853f0436 0x10a4170806f05c6 0x1afc25e839b0d76)) (q (w 0x1961cd86bb099a 0x1b6185830d11c5 0x220a079c2650cf9 0x31c0c440f586ea) (w 0xf8c0a082130362 0x24c136858102da 0x8040fe809d0136 0x194328822102b2))) (q (q (w 0x3f61f188d4818f 0x5641008581014e 0xfc03286510442 0x194328830b0612) (w 0x69c4138580827b 0x20c09e82650142 0x7f403782e30426 0x194411081590402)) (q (w 0x1602037c0c700ca 0x1bc0b6806d007e 0x194328830b0612 0x13f411a84d30d62) (w 0x1aa422388a2807f 0x133426a81590d76 0x1b0c29e88c30d62 0x1234187830d0b26))))))))) (q (q (q (q (q (q (q (q (w 0x19a40ee84fd095e 0xb6c01f85fb111a 0x194411082e305c2 0x40201fc4bd00ca) (w 0xfe01f86b3085a 0xfc1008159045d 0xfe03286510442 0x24a2032c0650ca1)) (q (w 0x19418583090892 0x1b60ab877880cb 0x138a037c2690cf9 0x246435f40c78a9a) (w 0x19449a403f807e 0xfc35d86ad06de 0x19426886a880cb 0x1d7201fc03f0d76))) (q (q (w 0x1c5c424802b0712 0x132415b835d0eda 0xed42e7406587ce 0x87a080c3b90746) (w 0x1b3c32283b7074a 0x190c1dc86f6827b 0x1e24379419b8d9a 0x1e920d3c5310a72)) (q (w 0xb1a0d8c7b90412 0x23ba0d9c2a3062a 0xebc1cf869909d6 0xc9c319422f8d36) (w 0x1cd4104841085b7 0x13ac276869885c3 0x19415b82e085c7 0xe8c1da869880cb)))) (q (q (q (w 0xcec00f833c85c3 0x1a640d985ee8613 0x1ec420883e507ce 0x10f41b18877056e) (w 0x8bc33941b382e6 0xbe61a482f8845f 0xc2e1d384770c6d 0x1c2091c03f0245)) (q (w 0xfc3bf4071807e 0xc3e01f8710861b 0x108a18ac03f0b29 0xfc404439b807e) (w 0x4e01f80128847 0x22008c03f0021 0xfc0f14009807e 0x4d601f813483c7))) (q (q (w 0x23aa216c03f0f4d 0xfc4884447807e 0x14be01f8914897b 0x1f9201fc03f01b5) (w 0x81c1a940db8642 0x164e2a0869c8b03 0x164e2c987e10df5 0x165637385470da5)) (q (w 0x17ce36e83b30c8d 0x17ee36283b30c71 0x14ac1e584a300e1 0xd421e5c4230a5a) (w 0x1daa251c02b005e 0x150c43546198852 0x1946135851c8c67 0x1862334c4f50995))))) (q (q (q (q (w 0xe7c34c461983be 0xeac459467d875e 0xe8c34c469b86c6 0x132a34ec51505fe) (w 0x120c3b746a987c6 0x4c14946ad876a 0x1ace17586b18022 0x17da155c2af0556)) (q (w 0x1ade00880090026 0x1c5a35dc3210995 0x111c0048011052a 0x4ca223c3a906b6) (w 0x3ec07f810300ea 0xcb4080813c80eb 0x40613d821481ff 0x1452081c3b50d6d))) (q (q (w 0xf7c26541338a86 0xcf415d8340827b 0x1afe27886148577 0x111a361c47307f5) (w 0x15142944447873a 0x20942f7471189d2 0x231c204888a8e6f 0x191c18586768813)) (q (w 0xc2e28a82ff0a26 0x1c2204c4091149 0x2c4038475d8086 0x108c107821102f2) (w 0x18c098477f91b6 0x1c421188188263 0x1e9e0bb84108f13 0x201a3f0c3a90d31)))) (q (q (q (w 0x11dc35b47e5861e 0x98428947f58cda 0x4400985bc900f 0x442f148098012) (w 0xabc0b083fa9033 0x17bc0bb820e82c3 0x209600e85ee855f 0x1dd2408c4f11021)) (q (w 0x11d41fd47758162 0x209e1f3841488eb 0x212629d853f0de5 0x222e27884f30025) (w 0x206600480131031 0x1e540e887e50845 0xd4c01785450e22 0x2d41b3834f098e))) (q (q (w 0x2943e84353878a 0x28c3c847958132 0x1e9e1f387a68f23 0x7f23f2c4eb1155) (w 0x20963b281ff104a 0x228e0a581570bdd 0x53c4a180930bd5 0x17ba455c77102ba)) (q (w 0x1552458c093013a 0x136a240c5170902 0x120428a47098e12 0x231e130851c8903) (w 0x2356049809d0fa1 0x236c12e84ef1286 0x11e443848eb8446 0xa6014875c90e3)))))) (q (q (q (q (q (w 0x145c28a84790aa9 0x7260e488f88ebb 0x842403c4ef100d 0x2102423c213108e) (w 0x211a477c6d7122e 0x27410048f9815a 0x133426786e49223 0x245627086f69227)) (q (w 0x24660a581570bd5 0x41608281310501 0x6240f081e500e1 0x1dc1cd41318292) (w 0x2d406680778196 0x24a612e81fc8293 0x2d44238213026e 0xa9422082c6925b))) (q (q (w 0x24ce1118148925f 0x27c49ac4d10d89 0x24de1b586d91266 0xa5249dc2590ce9) (w 0x1c05a842d0876 0x23ae11188eb001e 0x2d40a4843b1161 0x27414a49498446)) (q (w 0x10ec4a6c0931297 0x88c05a8149085a 0x10b605a842c929f 0x230a4a8c1df1081) (w 0x23ac496495383be 0xb1406848eb8456 0xa5c09b820f020a 0xd0c19e8021064a)))) (q (q (q (w 0x27c44c893f0402 0x1bc11588db108a 0x100c0b4805c820b 0x111418986d30b36) (w 0x12cc08e811705e2 0x162c2b385790512 0x101c45f85df0bba 0x17e435586d50926)) (q (w 0x93413881df082e 0x18ec47586810872 0x1394298880f00de 0x8ac1b584fd09c6) (w 0x8ac3908655126e 0x33202ec36b126e 0x502162c093015a 0xf8c0a0c8ff0476))) (q (q (w 0x252a201c16d0f92 0x2d40a4842d0ece 0x17411382c5044e 0xa4c19f442d86d6) (w 0x23dc015814b11ba 0x33604f80cd0402 0x10b22cdc4d103dd 0x32a02ec05d008e)) (q (w 0x1aae056842d8736 0x89c02382c50199 0x17602e86dc819b 0x23244cc5010d99) (w 0x23ae06e8891098e 0x24b60ea82530509 0x1b5c407843f0269 0x235449f413589fa))))) (q (q (q (q (w 0xe8c081480f89de 0x23560ae82028207 0x24de0a981630bdd 0x1d7c01f815d0bdd) (w 0x93c12a83170ce6 0x24c04e85b49297 0x374479801092ab 0x256621c838092af)) (q (w 0xa2a4adc23109c5 0x148e0ef84930a46 0xc9c085c10b01c9 0x132c4aec241048a) (w 0x203c0fe813b0272 0x203a4afc4ef04ba 0xff2407c95f001e 0xf9c39542a98552))) (q (q (w 0x904085824487fb 0x257e45881fe8217 0x1d642f589190ef1 0x22fa3bcc22d0eca) (w 0x55c2f8491988d2 0x22a619188a892c3 0x1b0a130c2610901 0x1d642fb448187c2)) (q (w 0x258e04982008d87 0x80c498c931067d 0x24c43df4965854a 0x58c0fd4931854a) (w 0x122428b4967813a 0xfda4b5c3bb12d3 0x15942cf496d87c2 0x167e24185168acb)))) (q (q (q (w 0x2276041889d0fbd 0xb6a4b7c05d0c39 0x1d4c07642db874e 0x20923a9c253051a) (w 0x25c6110893f010a 0x524b9c22103fd 0x1f424bac0970142 0x200c46d801d0272)) (q (w 0x25de39e8085044a 0x1f7c04681cf11c9 0x228c39b80b90652 0x239610081570296) (w 0x25e60ab814b0029 0x8843b2886103fd 0x25f626886d892f7 0x21840a984d70da5))) (q (q (w 0x18ec134873d1006 0x167e1dd859e90c3 0x1c1a430c86112f9 0x1b5c48b8539084a) (w 0x73c0b3817b0866 0x29c04187050426 0x175439e885f003a 0x195433682670ee2)) (q (w 0x140c0004433844a 0x1c4c1ef872b0996 0x11140e7817b0a72 0x5943828213026a) (w 0x29c0078083010e 0x13f439e8803003a 0x124436b4135844a 0x364025804f0896))))))) (q (q (q (q (q (q (w 0x1d4c06a80f10e26 0x428f83990a1a 0x1cb42fc869509fa 0xa0c2c2856f0b06) (w 0x46c32a81d504a6 0x6ac09a825d0d02 0x112c36b413581d6 0x4d429885390e26)) (q (w 0x46c0758433026b 0x25dc12041658122 0xc5c277825d116e 0x17620bdc26f04e2) (w 0x1b5c129853903ba 0xe4226866d0daa 0x5960b284338fd6 0x14e40ee82530bad))) (q (q (w 0xe436b866d0daa 0x86432a844d115e 0x4bc0bd8165042e 0x25f443080eb0236) (w 0x20b201cc05d12de 0x2e41a74165807e 0x57c0fe444d8652 0x594321449184b2)) (q (w 0x86c31241658ce6 0x87437b45038432 0x24a418b45f98c4e 0x4dc2fb46958bf2) (w 0x1cf4107801d0106 0x1c1e11288030e0a 0xe4430c4d50db5 0x25f201cc51b065a)))) (q (q (q (w 0x2182383c26f0e0e 0x1a0438388af84ba 0xcac4ab470784e2 0x23840468053098e) (w 0x1e7203ac0dd00ea 0x50c401408d82a6 0x218201cc97d0072 0x24409a432b84ce)) (q (w 0x1b6c134863b025e 0xcac336817d09aa 0xcb410c87070072 0x25f428d805d0c3a) (w 0x8743f886d8826b 0x22bc340432b8c3a 0x10cc4be470784e2 0x4d432a832b0e0e))) (q (q (w 0x1b6c02e82690c76 0xe601c851b09aa 0x1c140a780830bc5 0x1c1209ac01d0c1e) (w 0x7f409a832b816a 0x2234306413583fe 0x4d4308860f0a06 0x10ce10b826f04e2)) (q (w 0x17bc383c0ad0421 0x1e76339815d029e 0x19240ae814f0b69 0x52c0ab858c90c3) (w 0x1e7410d886102aa 0x85c0fe82170e0e 0x9bc10b81350866 0x184412c860e826b))))) (q (q (q (q (w 0x9bc10b87d68867 0x4d613881350866 0x2222219c25d1275 0x3223cec017003e) (w 0x1e2c0c280c9861e 0x19723c5c0ad041a 0x97449048619146 0x197a444c6110c4e)) (q (w 0xf6a3e6c25d0f9a 0x19e2446c3d50a1a 0x80447b80930f92 0x245410d87cd0c96) (w 0x7f410b826f04e2 0x9bc10b88890656 0x178a33cc4d504e2 0x7412080850272))) (q (q (w 0x24fc12e84ef116e 0x17c23e6c6110c4e 0x197c0a581570f16 0x55e0fc881504ba) (w 0x8340c281710191 0x55c325889b015a 0x9c40fc89150436 0x32610b826f102a)) (q (w 0x55e27781390481 0x16d20c2c6f71162 0x6920abc65f02ae 0x22dc12080e500d6) (w 0x17c417382e509de 0x61410d81570296 0x197a035c01d0136 0x83c10d813712c2)))) (q (q (q (w 0x2054035893f0dee 0x32418b82170e0e 0xe433c87cd0656 0x6ac138826f042e) (w 0x189a035c4d5026a 0x85c01c84d5066a 0x4d626886248193 0x74426040c98192)) (q (w 0x83c08781e300e2 0xc543bb415791b6 0x4742ac420d88f2 0x15e414484b3022e) (w 0x192e2ef85dd0b16 0x1b92148c2910801 0x19e626b84d510f2 0x3241bf8217018e))) (q (q (w 0x86c30047778072 0x190a233c4fd08ce 0x205a079c67301e6 0x17544af460186ce) (w 0x5d414045d584ce 0x5243b388b08f17 0xa223e6c367016a 0x24c14b41db83b6)) (q (w 0x1f6c46d8767013a 0x1f6e1b380b50292 0x12fc0e181c5041d 0xc3c34c88cd093e) (w 0xf4c1ed83af073e 0x6fa0e1c54f0c0a 0x11b43258169032a 0x20d420f85df117e)))))) (q (q (q (q (q (w 0x21c418b86f10926 0x22c449b83e31252 0x94c35c86030126 0x1dc162416983aa) (w 0x80403bc937015a 0x1bc321837d02d2 0x197444c85d50ce6 0x85c37b87cd042e)) (q (w 0x180415f888c82d3 0x4dc06783c703fa 0x73c2da830f0502 0x221c04e8093101e) (w 0x2d40a488db0422 0x146c32f806f06fa 0xe40b4821b042e 0x4740ed4169865a))) (q (q (w 0x1d9c4a6411d84a6 0xd9c05a81490fb6 0xe410b8169037f 0x324035877709aa) (w 0x52421d895480d7 0x5020b4c367016a 0x22c4157817707ce 0x24c04e81fd0a0e)) (q (w 0x34405880288283 0x76e1be830f0196 0xafe0ae814f0bdd 0x139401482c10165) (w 0x221c0e783670dd6 0x2522059c0b50422 0xc3c06780b30a0e 0x236c4438211039e)))) (q (q (q (w 0x85c01c8367016a 0x1962059c0c900d6 0xe4059821b02d2 0x1ae064806b042e) (w 0x2ce277895d0e55 0x22f20b4c8790dd5 0x24dc0a0430f86fe 0x24da0a0c30f0126)) (q (w 0x76c1008179128a 0x5a446d8141061e 0x5a60df80388283 0x85c01c81bf00d5) (w 0x77444f406b8192 0x6fe2a7820c8193 0xf1c443878b0421 0x70c28d8929016a))) (q (q (w 0x70e458837d063a 0xe7c34c88cd06ed 0x70a106c857075e 0xdf40a4820d03f2) (w 0x1bc431282170387 0x14d437b85310072 0x1ac29c85370eee 0x1a641d7851080d7)) (q (w 0x5640df430f919a 0x86426a865e837f 0x14d429c86f286cf 0x1ac3f88366878f) (w 0xcd610b8039066a 0x17e21b3c1b30dd5 0xcd403580bd09aa 0x78c2938070893f))))) (q (q (q (q (w 0x5c40c54527889e 0x149e22781e30a4e 0x62c300c7df10c1 0x71400b81888317) (w 0x24a41348281014e 0x43c04188a3104a 0x175a0e2c20f0426 0x84e29c8271049a)) (q (w 0x7f413486430236 0x85c44c81590d2a 0x19cc0ee84fd017a 0x87410c865d0fd6) (w 0xe419686f106ce 0x87410c865d093e 0x1e722ebc33500d6 0x12e2325c44f06c6))) (q (q (w 0x143c00884cb08b6 0xf641d7839f0a12 0x21c108839b0222 0x18418e854f0106) (w 0x130c238838c87b3 0xf6405344c18982 0x2f40fc85270c96 0x9a4196844f0c0a)) (q (w 0x13021ecc54f041a 0x55a0b8c1710306 0x8040b881578b82 0x1974227851b07b2) (w 0x55a0b8c54f063a 0x113c18e817102e6 0x197424f85d70a9e 0x1ac10c821d066a)))) (q (q (q (w 0x187a035c039042e 0x189c311862112a6 0x77c2ec4157878e 0xcd633c803882e3) (w 0x197c1ecc4d30cad 0x130647c8014893f 0x1b82293c37b0ead 0x134c36f45c189a6)) (q (w 0x200c39e85e702a6 0x176626a86ec8baf 0x179e4ab84f70021 0x179a1d0c3a10762) (w 0x14c028830d09f2 0xe8447080fb00a3 0x1cc441b405381ba 0xd42ac4305860a))) (q (q (w 0x540058052861b 0x14e4ba875f02ba 0x3ee06e83a101f5 0x30405f82ef0619) (w 0x53c46840238046 0x994401873d02ba 0x14a05fc66f0c7a 0x1d7a029c25b007e)) (q (w 0x15443e740c182ba 0xec61cf85ce861b 0x122428c455988ee 0x1564289464b875e) (w 0x4dc2de45598a2a 0x3c04288ec8cb3 0x16122810b000a 0xbcc01b85650625)))))))) (q (q (q (q (q (q (q (w 0x6bc0c084b5009a 0x15dc2b9857903ae 0x165c2c285870b12 0x9c429c842508d2) (w 0xe201bc14703aa 0x1e120d7c335066e 0x9a40db41d786f6 0xcd6119852685e7)) (q (w 0x13542b2c4d10ded 0x1a1233cc1af0b2f 0x93c4a8405380a6 0xc5c0b2893c8d0b) (w 0x14c33846958ce6 0x1a52029c255049e 0x1a5612a824f04ae 0x1902398c2230fad))) (q (q (w 0x5a2029c25700a6 0x6140fe4169845a 0x13f427082231286 0x6bc312831704de) (w 0x1c20c2c2710cf2 0x8423bbc02b0176 0x4e417280e50162 0x1c1c40a8929013a)) (q (w 0x22dc11189430482 0x612383c4ef04ba 0x6bc09a418589a2 0x1c0409d80b28f17) (w 0x24a40d586051162 0x1c1c13b82230eb2 0x6bc2688943013a 0x1752059c25d01d6)))) (q (q (q (w 0x13442eac6730446 0x1e2c33c81af0166 0x1be03786428167 0x40a380c47911f5) (w 0x13a409941038756 0x1c1e11688f68267 0xb122f3c25f0bcd 0x9ac4b542c58446)) (q (w 0xe8612f83a084d7 0x4c20d3c535034d 0x153c1064131801a 0x3ee12f80fa841b) (w 0x25c212fc53f0c31 0x14cc461461984ba 0x1961ae80648a67 0x97a204c22b0811))) (q (q (w 0x534201425f8436 0x100e1f2886c829b 0x17540a080370dc5 0x19e40d7851b0446) (w 0x14e40b8878b0072 0x2cc18b824d030a 0x13440d7865d00d6 0x2ce3f58672806f)) (q (w 0xde3c58169006d 0x1e2c33c81af00dd 0x31a01bc4d1006e 0xafc3af40c786fe) (w 0x167c17e86988283 0x5a627783b31206 0x16fc129858b0229 0x118c24284b10ce6))))) (q (q (q (q (w 0x204c339418583be 0xebc1cf87530d32 0x61404885170732 0x107c0b486430236) (w 0x77c29c86eb0926 0x19e427780370432 0x6bc268850082d3 0x2400987d08b7f)) (q (w 0x16fc26881688ea7 0x19e412e88b701a6 0xc5c1378039035e 0x4343d245bf84e2) (w 0x21dc3d880e50176 0x43607582b706c6 0xa6441680190405 0xd8c20a82c907ce))) (q (q (w 0xbdc17d888f056e 0x20740e6869904d6 0x22441d989030a2e 0x22dc257810d0c86) (w 0x181412e84ef0482 0x19e428d84d1021b 0x16fc1378039035e 0x5a2164c271062e)) (q (w 0x6bc28088b701a6 0x80a0b4c67904ba 0xb9c00fc481003e 0x1a640728937120e) (w 0xebc1cf83d1089a 0x148c2898517077a 0x14e4075811b030a 0x107c24986050432)))) (q (q (q (w 0xb6a072c25d09de 0xecc28b88cf0782 0x9e428080e50c86 0xdc277825d02d2) (w 0x1bac16480390cf2 0x44c07440e5835e 0x162c321828b0766 0x101c42085df049a)) (q (w 0xcb437580e5062e 0x19e427e80bd0a72 0x6bc01b821903be 0x692072c2c90072) (w 0x1a64244888f104e 0x5a627781cd08b2 0x1e941f2845d1271 0x145c1d783cf0d32))) (q (q (w 0x1ec408581690a26 0x3ac15b836310ee 0x24fa0b4c27709de 0x6161028177105a) (w 0x1db4151803b0695 0x13241f382990d32 0xf543d884150806 0xc7c15b836310ee)) (q (w 0x145c0e681850c0a 0x5a432183b30246 0x43413c827700e2 0x12bc28d84ef04ba) (w 0x6bc30280390cf2 0x1dc4339403b81ca 0x8240bf8143028e 0x1324371841502ce)))))) (q (q (q (q (q (w 0x10341a68417085e 0x147c1de848f0f4a 0x15cc15b83630a42 0x1f742c185870e5a) (w 0x8640ef86790a72 0xec18b8039006e 0x4360d782c901ca 0x123c15b83630d41)) (q (w 0x1cb4290851f077a 0x48c14581790b06 0x190c1d980e90226 0x1814072803b021a) (w 0x13f405e8539065a 0xdc10c81df0cf2 0x13441648039035e 0xc5c30c88b68077))) (q (q (w 0x2092072c26f04e2 0x1baa086c2690e36 0x24fc4724169906a 0x1cb40b48173038a) (w 0xcb4035828b0b06 0x77405e85390a36 0x46c07287eb0ce6 0x1974110810d0c86)) (q (w 0xdc0d786790076 0x20b443081fa806f 0xee32e87650e36 0x4fe22f813f07d5) (w 0x1fba0b4c22111ad 0xda0c2c2490dfa 0x135437b403789a2 0x70a0e6c1af038b)))) (q (q (q (w 0xe411181cd0a9e 0x6bc31280370de2 0x9c01284048387 0x9e23e826c804b) (w 0x73604e81630401 0x7042db826f11cd 0x124c29a846b0962 0x23fc2b38862840b)) (q (w 0x20d42f185dd07c6 0x1844052809904e2 0x183c0af84910e46 0x107c24981df040a) (w 0x13f428d81570c46 0x55e47e83ff0a6a 0x8160ea841f0409 0x70c30d81570c49))) (q (q (w 0x211422286c682af 0x1b2c1bf81df0a66 0x146c02e809f0d9a 0x9de10285c08413) (w 0x1b8c33782590e79 0x18c35542c989a6 0x5740a781db002a 0x1bc433883730e46)) (q (w 0xb6e46d81c30d96 0x32c0a780ad09f5 0x44c1bc872302ba 0x84c23386c70cde) (w 0x77c34281c109a6 0xc5c13882db0926 0x5f420c82770592 0x1741ff853509fa))))) (q (q (q (q (w 0x55c10488db0a36 0xde42ff414f8386 0x24dc3e882930bd6 0x54c0b18847015a) (w 0x236c104814f0402 0x55c1ff817d0386 0x14cc05f86e2829f 0x17413b82db03be)) (q (w 0x55c104814f0a36 0xde439d40bf8386 0x3cc316858d0cd6 0x57c0b184c1040a) (w 0x82405f820102a6 0x1741ff817d0386 0x2fe0a7851b02ae 0xdcc26980770dc5))) (q (q (w 0xc34366809f0402 0x146c0ab805d017e 0x141c30e40778386 0x2fe03b86250c42) (w 0x522079c5070d91 0x3ce1bf80f3013e 0x1b3404f83730291 0x2fc03b81c301e6)) (q (w 0x1bac1b0894e81e7 0x3cc2a987d50d9a 0x1dc27e81c30a36 0xc3402e40f3817e) (w 0xd844a4414f8a36 0x53c36681578dd6 0x70c03b80bf01e6 0x2fe1b887f680ef)))) (q (q (q (w 0x3ce05280990bc5 0x189431380bf0c39 0x53e0e180770c36 0xcac234826f117d) (w 0x10b405688e90cea 0x80437281db00c6 0x105c04f83f103be 0x14c442286cf0de6)) (q (w 0xc343e7837f018e 0x76e46d851b00ba 0x76c36784090dd9 0x8260e18077029e) (w 0x9de364836d129d 0x31c13b83790209 0x70c28d81db0412 0x24620edc14f00ee))) (q (q (w 0x233428842098a72 0x106c10486f10a9e 0x199404a89370dc6 0x1741b983ab1152) (w 0x55c0ea809f0a36 0x17540ff820109c2 0x76c36686f7013e 0x1de0e18077029e)) (q (w 0x186c31284970c19 0x249204ac0770386 0x146c329805d066a 0x27c1bc8148829f) (w 0x70c04a8077029e 0x1b3c063805c829f 0x2fc08240c78a36 0x31c1bc80cd0cbe))))))) (q (q (q (q (q (q (w 0x1dc0e1851b029e 0xd8406640bf812a 0x2fc366865d018f 0x1de0e18077012a) (w 0xfba04ac52f0a2d 0x51c234892d0e2a 0xafc10140bf884a 0x88c31240cd84ce)) (q (w 0x1e7a03bc077044a 0xa4a082c3e108de 0x13bc463414f8042 0x70e1ce87e082af) (w 0x520edc3e11209 0x1a1a0ffc0a50132 0x75426e42098612 0xafe474867484ef))) (q (q (w 0x92412988030e5e 0x6f449e42c9844a 0x13e426541bd807e 0x29404c85f685b7) (w 0xc3623d83f485ef 0xcae01b887b0de5 0x1e213bc14704ed 0x10dc05c877710c2)) (q (w 0x8840be816902e6 0xcd6397882480f3 0xb2c44884f70555 0x15ac481893711d6) (w 0xd2e1d680a304b6 0xf5605280990bdd 0xcd21f2c2170669 0x77410943358442)))) (q (q (q (w 0x8641f2865c87e3 0x6bc49286ce87cb 0x100e1bd87f710f2 0x1dc10c87f1093d) (w 0x81428386de880b 0x8162698657044a 0x124c14d891f0dd9 0x3241f780310622)) (q (w 0x10940a38277096a 0x814372865f08d2 0x16242bc85850b56 0xf1c20281dd051a) (w 0x1bca0ebc1d710f6 0x21ec0eb83118b82 0x10cc269866e83af 0x92403b811b03ae))) (q (q (w 0x10e4422440984b2 0x18f426986448833 0xfba204c25b0812 0x197c2348425028e) (w 0x16142d582050dca 0x10141e381dd050a 0xa6c3c2831110f6 0x6ac13680a309ce)) (q (w 0x9c4124887b06f6 0x1b7a102c409062e 0x1cb420384d30832 0x106e03b88530b06) (w 0x134c33782650c79 0x1bb220dc37b0836 0x160c39684070832 0x19d4132864510a6))))) (q (q (q (q (w 0x10141e3837b0836 0x102418b807710f6 0x81643d8311040a 0xdec44181f50a4d) (w 0x7cc2934311888a 0xcdc20182050622 0x112c1b48844840b 0x81428d85530623)) (q (w 0x10e4032437b907e 0xf1e0d7865280cb 0x112c21c88ef0da9 0x7d422880e88807) (w 0x1c4c27285310a1a 0x92432a82190806 0x97418b836909fa 0x2f41bd8269025e))) (q (q (w 0x322074c20500ee 0x1e1407440c98926 0xf9c10440e986d2 0x894390412f8992) (w 0x6400b8882840b 0xb34163807b0092 0x21e43634017854a 0x8fa00cc1af09a6)) (q (w 0x1c1410783170392 0x894074826f04e2 0x1b840b886de8093 0x101402483d909a6) (w 0x3a411288790e5e 0xc84460887b034e 0x242200cc3690032 0x25941e7844703ee)))) (q (q (q (w 0x11140d4883301b6 0x1261b483210946 0x661b484190031 0x954335887d0c71) (w 0x64029803704ae 0x20e42eb407b90f6 0x18ac0ef82250a66 0xc8402488c10c7a)) (q (w 0x6412b805300f6 0x661b480e910f6 0x641b4851b0409 0x1cbc0eb82be8033) (w 0x191440182250236 0x1b3c19080491182 0xda407480770656 0x12600c86db0032))) (q (q (w 0xc8446082c90c89 0x641b4832b0d9e 0xda428d82050092 0xcec14f86b28033) (w 0xcdc00c40498612 0x894007889c80a7 0x19ac23481c080f7 0x1b2443e81df0926)) (q (w 0x29c0d7870b0d8e 0x20e400e841700f6 0x1cf442285310352 0x1d1c112880302f6) (w 0x13f40748077017a 0x1ee1b48019078e 0xc5a0bdc54b1141 0x18ec09d872b0426)))))) (q (q (q (q (w 0x1b5c48b86d50bee 0x1cbc0528077109a 0x1e4411288030e7a 0xc841ba805302f6) (w 0x66074801900f6 0x146c00c80651071 0x1e5200cc07b00a6 0x1fcc00c405387c6)) (q (w 0x17bc151801a8033 0x10d43d382c7059e 0x1b3200dc2b710ee 0x6437b801909aa) (w 0x24dc15485ee80cb 0x134c37b407b811a 0x5020bdc01901d3 0x82426383250f2a))) (q (q (w 0xa7c34c41418c0a 0x207c26384f90676 0x96440981c30282 0x641378271062e) (w 0x5ec371414186de 0x1314029417b8032 0x11240ac83f91106 0x1c9c3754053854a)) (q (w 0xc9449b87bf0ed2 0x13fc1cc86ff0992 0x4140e141a788d6 0x1bc4082c44101b6) (w 0x16242e98579034e 0x8640ea828d0b0a 0x190c08d80530cba 0x1dc0a0834b0ce6)))) (q (q (q (w 0x1941b785350c0a 0x6437b817b0d2a 0x69e138831704de 0x1efc4988099126d) (w 0x41437881710dd6 0x14c0d3865d0432 0xdbc29a860500ee 0x1bdc0bd869500ca)) (q (w 0x19600c86d90032 0x1bc4270820d0db1 0x19400c86cd006e 0x641b186d8820b) (w 0x13c22982d882f7 0x3b4078869901b2 0xe641d7839f01aa 0x1ae434f83bd07a6))) (q (w 0x19720d3c56f0122 0x74c0ea84c3089e 0x16142878283035f 0x46c1de81a707a6) (w 0x69e124831d0a9e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544757697216952384430357348476),(2,5071166967464225726428871363199132),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1080952980809744496),(11,70126147119328881896915096),(12,16711147640),(13,614091105789603099288079564920),(15,9335110973116164374661),(17,56493914026245097105397045890795118601),(18,196819561537543),(19,623994626140784118389166858396),(20,95668116070537),(27,8523751509),(28,15033426005),(29,9150431838455490084904),(31,102815948365981),(36,8634067138275356352722),(40,3813556047353189028999155554558086),(41,1031443076219216006),(46,17047486617),(50,16912474232),(53,8523522105),(54,846777896358060165),(55,1139547055435218972),(56,95668115996806),(58,4543804501661673125665335885856915),(59,8523808792),(60,9150670555075405226104),(61,9150648037630714986616),(70,129757943210147),(74,76473782453573927482794147),(85,132506520928461),(89,1139547056508960812),(91,140200081875091),(95,2596428234244178291924752769818653),(96,102815948243077),(98,14093889002892973367390),(99,14295572633),(100,911162559226249509120982687789),(102,9335169489122310111352),(106,703177749821822150881258446868),(109,15369732309),(111,136901815509155),(112,986391685037916307),(114,9335169486921877356607),(116,138555109081189),(121,959355791273533464),(122,9187523509729283571860),(125,68008977214817165452148883),(126,125908376952995),(127,1053963823134769180),(128,140200283259030),(129,139103926198485),(130,116556756353087),(131,633893310309008307950823080080),(133,75565907353110006476275858),(134,9335169495171033440376),(135,12349391007),(138,96718788444592949615108121),(142,11806492702014297055249),(145,1013405584475791494),(148,9445872513899808170197),(151,8523418200130002264198),(152,55616971036922052972101768),(153,1148557009375428796),(154,136349643087896),(158,137454457495762),(159,126459139874987),(160,8301994195006207754303),(162,732891937394506636878170759173),(164,118759605084308),(166,9371977417675318304931),(167,887299847174111366),(171,1139536614571597997),(176,8707894651364685750405),(178,9150427315611925577756),(180,15503532182),(184,316951037621258180359338000425),(189,14563663992),(194,792358096674179783971821781020),(197,614088383972280810421504376872),(199,8560118009301034123409),(200,1031425481550143621),(205,9150580424255361155100),(211,1551071085004558793554519388323495245148568955502442291225),(212,16711983288),(215,633900262407324415154509455405),(216,1040457422903902393),(217,1117019716281770104),(219,9335178538108174434461),(220,1157565308947333240),(221,89464606297072073175277604),(222,1031427130616160340),(223,1139543212245655721),(224,316951037621289730848449871920),(225,9150639026582633226360),(226,138555109081173),(230,125906430664837),(237,1085496718383685796),(241,1085464828318040198),(245,131953275011240),(246,594281343343705720473332793508),(247,125358553636948),(248,1058448727910678691),(255,1080981019430133872),(260,8117540287063797284998),(262,9335169526510873182328),(265,38387564200828335089254429),(271,1135035763589218428),(279,77380587624853979477770284),(291,140200283291802),(296,140754468954238),(303,4464621020978142847008),(304,628950013739552857666486755501),(309,1139548158436941981),(315,2596405951323175980146979886071816),(327,1459212463857246212),(328,1612349146718330947),(329,887298196832829572),(330,109412279795844),(331,950348591616016516),(332,1022406185653944452),(334,219908701634590),(341,1053968221517553861),(342,139105067114622),(343,74961924067654156713754744),(344,7969822190145161576581),(346,2670663),(349,990909030104359060),(354,118757524660360),(357,990909029164441747),(365,124259512500411),(366,923326993851793540),(368,9335169522662314254456),(369,1139548711078690936),(370,986377388634980484),(371,1058434982672908420),(373,128657491853447),(375,12544182333624384331796),(377,1139548161390157981),(378,16980598910),(379,123159597826197),(380,69823915520289693616095378),(382,1139539913710731452),(383,1153060609606656188),(386,4722938502151708205104),(389,633902076238838734267370274844),(390,8892375604550803497156),(391,5192923331761720427420646800834680),(392,2040049),(393,184723389906960),(394,9445872506202757030113),(395,1523770),(396,3449113),(408,1693439229918904348),(410,1117009818194092152),(420,8523427179288354660498),(425,140204712927385),(434,140204444491945),(435,1117016413988388966),(443,1153060608667377852),(448,16712007833),(449,138555175706683),(453,1153061707172241598),(454,1144045712696983726),(461,101165875511440),(464,8302030231502895423635),(472,76473192180283217255039004),(479,125905424138393),(485,9445881521099397791878),(486,1144037465621479582),(490,1117009816449097848),(498,9150544430642714058777),(501,1053968771944571042),(504,38387564200828334887927837),(505,1121513419298078868),(510,1139537713412137123),(515,1720444884228038715),(518,1071984270166966488),(529,140200551514246),(533,1139543212379906244),(541,127005942374550),(550,14899937427),(570,8671001163216125796516),(576,1139539913710534820),(587,136903493353641),(596,1080995317913796782),(597,860289793879400594),(598,1053968771944571045),(606,1067479020399337635),(623,14899912902),(624,9335169497916993634367),(627,1013427027301343380),(641,136349642858537),(642,316951037621280720899744858153),(654,9335178527112722612397),(663,1139541012483776675),(684,5192923331760871710534777691144220),(685,2150158270771006118228631549427716),(686,14794766178158820032578),(687,128452426897000134244384806),(688,15089787958356128956422),(689,3547421),(690,138555109113941),(692,2150158270771006118235229424582662),(693,117110606168221),(694,1139532766214004890),(695,3416349),(696,14765695124),(697,3449129),(698,3547433),(699,3416365),(700,3481969),(701,89070240825423),(702,3383611),(703,3547451),(704,999917877821169849),(709,3547457),(711,3252549),(713,141303955308668),(714,1157562008733728868),(715,16913465429),(716,1720445434923302971),(717,15302557817),(719,9335178527111715979421),(720,3416405),(723,130857454854370),(724,1053962173800874068),(726,3449189),(727,3481957),(728,316946806270213590855927250992),(729,3449191),(730,756693807639068712),(733,1144003375592931454),(734,1026909785281298532),(739,3449209),(740,1139548159443697773),(743,1053962173263609884),(744,131956428775545),(745,3416445),(748,138553900974165),(749,1080989263015518249),(753,729666712316706840),(754,386269332112014665571836854288),(755,8043699253277296402579),(757,954852191243370580),(758,837765198806908986),(759,1116981777828708472),(760,1134996176338190460),(761,1144053408405110812),(763,123156175143044),(764,1135043455740772409),(765,1139532215987372060),(766,136353602797652),(768,9150413814161912823848),(778,137454725931218),(792,1153061708514549982),(793,9408979025752724644060),(794,4464621020978277064736),(795,1144042962843959422),(799,8449383495615464489004),(805,9445872500153832145069),(806,1148547663124029610),(808,9335178527112722489501),(812,8412467489468834676836),(820,140202900865211),(830,9335169522662582755448),(838,1026943871618064489),(839,1148547113166889158),(841,102266124607517),(843,460550268789637388196146028569),(844,1117021365079736440),(845,139103590686933),(846,633901773896694384263171637368),(849,1053962173263740972),(850,137453047685283),(852,137454323122339),(854,9445881522747860492493),(856,8634058123378244501636),(859,128657894621388),(861,16779067605),(863,140203505000658),(865,8264988122917767422084),(895,1031445275444158674),(896,1085497817693896828),(897,954857686586523697),(898,16711663766),(899,11342651525),(900,11843386222601269084216),(902,1026915284316102803),(903,3383655),(904,1148557009174143198),(905,17181909224),(907,122060287942854),(908,38690312196092903714914352),(910,122060287942806),(911,8449599696438547857613),(913,16711450772),(914,61147084234342491280279994430143053840),(916,1071983720276500646),(917,139103389237435),(918,3383679),(919,117110606332051),(920,1556633),(921,129757876101325),(922,118761551610006),(923,9150440845655080468600),(924,1153061709319864508),(926,16711647380),(927,140754200207544),(928,1004422574141300882),(929,1044961020786016419),(930,14295728281),(931,17181909208),(932,954852741670437013),(933,1157541660923461716),(934,959351393092796563),(935,1062975419295498403),(936,954858789118541908),(937,9224425999028039336070),(938,1062975421309100196),(939,136904567357624),(940,103366442295443),(941,117108324352147),(942,628950013739552860415534530748),(944,1062975421309165732),(945,9445872513900143411373),(946,103366442426531),(947,101166412488854),(948,1044961022799683748),(949,316949223900419809994613325856),(951,1153061709319864540),(953,1153060609606656197),(954,140200081875097),(956,954866486438207572),(957,139099832082580),(958,1062977070912282820),(959,1148544910921769104),(960,1148557009912398040),(961,15503868057),(963,1022438076189417620),(964,1148519071727353990),(966,140200283406486),(967,138001259675772),(968,139102718173341),(969,1157565308610740336),(970,1126017015703838854),(971,1148557009979449534),(972,125906430795924),(973,9335178533710127923373),(975,1062977070778040533),(976,1157564206683127892),(977,139653010940059),(979,127558852591779),(980,990910679573217485),(981,299615645498785256886937845785),(982,1085496718383685828),(983,122060287451283),(985,77380587593335932066791632),(986,9445746396616426455248),(987,1139531116543770772),(988,15504023718),(989,137454457340067),(990,12349391001),(991,127008962683044),(992,97018363203539180187713544),(993,1044961022799282309),(994,141304223629391),(995,129757876101284),(996,104465954054307),(997,8707903660214080315556),(999,140754200305817),(1000,1125988977083465860),(1001,6896603642159452483531577123053588),(1002,140754199969945),(1003,12752191641),(1004,136901547073689),(1006,96718788214908819870031897),(1007,12349390995),(1009,125906699264148),(1010,139103993389266),(1011,139100771655844),(1012,12617883817),(1013,16979959977),(1014,15503704233),(1015,139100904849436),(1016,16711491641),(1017,2039977),(1018,9335119977568653639724),(1020,139105066270805),(1021,139654620758101),(1022,140754200305848),(1023,139653278580821),(1024,17181909217),(1025,16711647396),(1026,972878685320454280),(1027,1153060608666984621),(1028,1053967671761666148),(1029,139102516609181),(1030,6789122479188067115144),(1032,1153061708111863998),(1035,122060287819929),(1036,1053962173263577112),(1037,8302034753247350358161),(1040,1153045214564942032),(1041,1153061708514468060),(1044,17181909205),(1045,103366442459299),(1047,9335119983066211024996),(1048,9335119983066211024940),(1049,17181909221),(1052,16711999672),(1053,139104932266008),(1054,17181909176),(1055,2097401),(1056,38387564200828885583462448),(1057,111229993524735999197642800),(1060,138554572284025),(1061,9187514477787997315222),(1063,1080995318115123374),(1064,1153060609606779037),(1065,96718788507642795649114137),(1066,17114611931),(1068,141304359002224),(1069,141304223744112),(1070,96718788507642795649245225),(1071,123156376092716),(1072,1116983427096051752),(1074,1139541012483776624),(1075,1139541013222342768),(1076,21270102361638822571834344768794763289),(1077,9445872513900143747292),(1079,77380587521250845002809429),(1080,1139543212245663908),(1081,130857454854307),(1082,144294678971621859886364232303472342573062),(1083,15503917203),(1087,1022435876964696212),(1088,1148541614534860998),(1090,9445872506202085826686),(1091,11141324950),(1093,140204578537635),(1096,9224227824150619857043),(1097,1153060607526346940),(1098,1148557009912266936),(1099,9445872508951536042110),(1100,136354744402040),(1105,1116985627394588792),(1106,136904768659640),(1107,1153058408905744568),(1109,76472380356890444776546388),(1110,120960776315076),(1112,1116981778298609784),(1113,125908847100117),(1114,1157556508693053598),(1115,139100973129882),(1116,17181909161),(1117,17181909145),(1120,1013428677710069917),(1122,16175161575),(1124,117109599535261),(1125,125906699354275),(1126,9335169526511678734456),(1129,1144007225158811774),(1130,103365704056965),(1132,140200082006185),(1133,1507463),(1134,950352441181880454),(1135,7859263336088056529030),(1136,66497819940297229112336524),(1137,14899789971),(1144,941344691298836612),(1145,9224430486133851660442),(1146,101166412365957),(1148,8486331028607679537299),(1152,9445872513900143796412),(1157,125906699182228),(1158,1157561452132761712),(1159,1148557009912176828),(1160,101166076862597),(1161,16913301625),(1165,8781699644807685120166),(1166,9150611997834485768276),(1169,1117024657641283704),(1171,15302557821),(1172,139100771778724),(1173,96718788480622847420923929),(1174,96718788214907169864491037),(1175,8892362086604223414470),(1176,8523427205130031890566),(1177,14496768148),(1178,15034122361),(1179,1117018612743422072),(1182,125906632155284),(1183,139100771778708),(1184,1153060609606910139),(1185,12617719956),(1186,101166211080339),(1187,11007107220),(1189,74959193760359171220242493),(1192,38387564200828885583462441),(1196,16711999641),(1197,140754200232089),(1199,9150431838455825899640),(1201,101166076862611),(1202,8449581680389092704390),(1203,1031427681110139013),(1204,9335178522163913654445),(1206,1062978720246833316),(1209,12617851028),(1212,1080956830375624816),(1213,123157920161820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478410,get4 s2478410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12fc28884eb0719 0xf04031807d119a 0x153c1e983dd020e 0x3640258874820f) (w 0x3b407880d50932 0x1614396856f0a4a 0x6bc22982830b06 0xebc1cf850f0d32)) (q (w 0x6c37581070732 0x99c18b8673034e 0xc74106824904ba 0x1a7c05e851b0a9e) (w 0xdc37886b90c06 0x194082817b00d6 0x1dc048811b01d6 0x6436c80190d9a))) (q (q (w 0x9a410680388037 0x1bc4032801b0c86 0x6e00c86cd006e 0x153c466850f0f69) (w 0x41e134820c820b 0x7a403082810e6d 0x2340df825d03e6 0x6d425c81c70a36)) (q (w 0x84106831d0986 0x153c18a83f510e2 0xdc378844108f2 0x19400d80190d9a) (w 0x6b200dc0190db2 0x9042c281930aee 0x7742348147022a 0x19cc32e84ef04a6)))) (q (q (q (w 0x50427080e5062e 0x6403b826f04e2 0x39629c801b00ca 0x506277825d0a2d) (w 0xeac26387a905c5 0xc8c002417b86de 0x6b414d81930676 0xcd432e8147017e)) (q (w 0x94c0d580eb04ba 0x132a002c6e308d2 0x101c375812f0bfa 0xcb43028005062e) (w 0x6c0bd836f0756 0x15dc2c1872d00ca 0x1b8c072828b0b0a 0x1dc08d85390032))) (q (q (w 0x8243dd86ea800b 0x1a6425883230926 0x118c23b8489084a 0x99c3f585170cba) (w 0x16242bc80050ce6 0x1dc08d86050516 0x6c0bd836f0756 0x1b8c072853900ca)) (q (w 0x2cc32e40058032 0xd9a059c1df03ba 0x197412e83170426 0x2cc002821907ca) (w 0x19403b811b0032 0x41409440058036 0x1bc42a7831d041a 0x6c1b7817b000a))))) (q (q (q (q (w 0x6436c801900ca 0x1bac48d8872800b 0x16b422a85b90192 0xfbc2458673026e) (w 0xa9c06685ef084a 0x50c231829b053e 0x1e1c19285310cba 0x15ac28b86f109ce)) (q (w 0x28c4608851066a 0x190c3718269020e 0x13f419680050336 0x19400d817b06de) (w 0x1600c86d90032 0x6c002869b0db1 0x244c002c01900ca 0x2c00185e28037))) (q (q (w 0x2fe268800480ef 0x12064c00503de 0x14407d40cd899e 0x146005809711c2) (w 0x1922072c4f711e5 0x80a07dc6730fe2 0x41e050810582c6 0x29a0bdc0a10fa1)) (q (w 0x200c39e815d010a 0x69e05088d48337 0x1d1a0d6c3930e81 0x6be382852d068e) (w 0x6d611285470ff9 0x1b6a0dfc5410db1 0x13542b284d5036a 0x1b642a081ae8393)))) (q (q (q (w 0x2fc3fc81af8f2e 0x10940a3817e83a7 0x7a6008875283af 0x72413784d103a5) (w 0x8162a2886e83a7 0x7a2106c26910dd 0x144c22a81e985d6 0x14541c5823f85fe)) (q (w 0xa8e2a0828b8a56 0x1b641298545045d 0x197a117c2490c86 0x1b62154c5f90fe2) (w 0x1fea15fc3590f2e 0xb260e980bf1002 0x924125824d0615 0x2fc16486dc859f))) (q (q (w 0x24407642c983a6 0x9a428b40ed8236 0x1fea16cc6470be6 0x13542c981d3017e) (w 0x7f20e9c2c9017e 0x25cc110809711a6 0xd6436c42c984d2 0x236c11085e885c7)) (q (w 0x10a438482848613 0x25ec32a430b83be 0xcde224808c8657 0x83a1a3c5491045) (w 0x4e40bd434b84f6 0x90444888030e7a 0x236c27a827b04b6 0x6d431d417b844a)))))) (q (q (q (q (q (w 0x3741d0805084b7 0x37629d892280a3 0xd1c31883af0761 0x15141068545078a) (w 0x18b21b3c1c9017e 0xa1431587e903ba 0x190429f830b030a 0xcc42e6858b06ce)) (q (w 0x151410681d306b2 0x15620c2c0bf0392 0x15143f7862d121e 0x6140da864286cf) (w 0x2fc0e48545041a 0xd143a386d8830b 0x8fc22b85290996 0x144c17f83a703d2))) (q (q (w 0x9a405f87f910a2 0x6d60e48185037e 0x219c41784710dc1 0x1adc23886d6837f) (w 0xe9c134851305fe 0x23740fe437b90a2 0xc2c18486550442 0x1744265832906f6)) (q (w 0xe9c0f4847108ae 0x74c428851305fe 0x72413480bf0ff2 0xc2c19542ff86b2) (w 0xd6417f853110b2 0x7240e98269036a 0x6160c2863b030a 0x6d6131827b0515)))) (q (q (q (w 0x43632e810d0c85 0x115c29483450995 0xe9c28981e9047e 0x18ac42882690776) (w 0x1fe408687f1112a 0x2fc05e84d50552 0x61410e8219042e 0x7261b1881a821b)) (q (w 0x113407c88610401 0xf143c483630392 0x197446c81230076 0x85c10e86430c0a) (w 0x87436c81850432 0x151c32a403b830a 0x864086803b0fe2 0xe7c1a3403b830a))) (q (q (w 0x1fe41e28631061e 0x1bc40e280bf01f3 0xc6c410410d89a2 0x238c20588548247) (w 0x616193839701c6 0x226449b85a10fa5 0x132c14183290b0a 0x116c28883990166)) (q (w 0x14a413e84a908aa 0x74c19683c50f2e 0x1fe425780910236 0x2fc01d810d0b2e) (w 0x6540b5855e8393 0x1342b4855b02d7 0x3641338673009e 0x35407680f101ae))))) (q (q (q (q (w 0xa0c2c285890ade 0xe6422985130166 0xf4c24784a908aa 0xf1418b80730a52) (w 0x9f413d8423063e 0x1bac0e48357057e 0x12bc048811b03a6 0xec08685970ff2)) (q (w 0x1ae43028603017e 0xf14091410d8d3e 0x48c0c286988247 0x1e5c211827b04fe) (w 0xf1429484a50c0a 0xf1429484a50cfa 0xec2cb87f901d6 0x436268810d017e))) (q (q (w 0x12ac00783eb10a9 0xf241cb852d047a 0x225c23888cd064e 0x1b62091c5150ede) (w 0xaa2086c4d1021a 0x43410c80bd09aa 0x43410e80bf01f2 0x156c24a816a81f3)) (q (w 0x364026804f0ad2 0x3b407880d501ae 0x74c2d285a30ac6 0xfea026c0910236) (w 0xa6c44c831502b2 0x1a64229804d065e 0x14441cc83af073e 0x1ae43018091065a)))) (q (q (q (w 0x1bc405986eb0d3e 0x9ec18b87eb01f6 0x1fe40d7842300e6 0x3e426a82a9017e) (w 0x2f410c865d0076 0x136086821d0c0a 0x13442783c50a51 0x2f426a82a90ff2)) (q (w 0x197410b88d9017e 0x43410e80f90432 0x13e0d9865c809b 0x43410e8219009a) (w 0x136086821d0db2 0x1f405381911131 0xc7c43083db0402 0xb8c1e28789089a))) (q (q (w 0x181446c804d06ae 0x85c10c821d0cba 0x3ac19680bd021a 0x15140e2403b8076) (w 0xee268803b0db2 0x6a427184d70b29 0xec11280bf06d2 0x11dc1cf86368077)) (q (w 0x164a026c5150c96 0x2fc37c880109aa 0xec05f86dd0076 0x9ec448403b89a2) (w 0x92432181651296 0xc5c27a825504ae 0x66c1214073849e 0x1cc0bd827b0c5a))))))) (q (q (q (q (q (q (w 0x954127831709ea 0x92419680bd04ae 0x5ec053407d8076 0xc5c3c6801d0106) (w 0xe0c11288030e7a 0xcb405e807d0dee 0x1d8a00ec03b0492 0x81436c407d8a86)) (q (w 0x2fc00e803b0492 0x20e00e803b045e 0x1fe404185410369 0x19c2048c01d017e) (w 0x2ce432883108e2 0x24418b824b0fe9 0xe9c0db8513121e 0xec12485410a2a))) (q (q (w 0x7404180bf0ff2 0x20c13d82a28123 0x743fc803b0492 0xd9c31d40d5817e) (w 0x20c18b824b049a 0x2fc00e87f90076 0x7626880d50122 0x69c2dd80970e79)) (q (w 0x1bec12a8677007e 0x2fc37c803b0492 0xbcc36e4083803a 0x7437c80830ff2) (w 0x69c2dd4083817e 0x16ea048c03f00a2 0x1b7204bc0a1012e 0x92412a86770122)))) (q (q (q (w 0x24605f801d0076 0x1caa011c1bb0045 0xbf41f18637064e 0xecc3c786e70b3e) (w 0x1c940eb40a18df6 0x25c17780a103aa 0x46401d8249011e 0x16840e98635023e)) (q (w 0x12d42e685750b8a 0xd6426d85cb0af2 0x1e3c07582d908c6 0x20c42d842903aa) (w 0x83429882c90cc2 0x2fc00e80910df6 0x50c01181808143 0x12d425880a10406))) (q (q (w 0x172c2ba85a10af2 0x46426d85cd0b8a 0x216c23186350852 0x74c10682d90a62) (w 0x3ac360803b0492 0x7543c7808306b2 0x24437d82c90cc2 0x7436e80bf003a)) (q (w 0xe9c2f34023817e 0x25c2dd805100ea 0x19dc01f826b034e 0x24437d878f0046) (w 0xec12480bf017a 0x1344034023803a 0x18d43f58660809b 0x1342a686f906b2))))) (q (q (q (q (w 0x9240e9879b0dea 0x94c33b878f0236 0x8c32382570df6 0x1b7405f801d0076) (w 0x1be2011c01d017e 0x1bec3fc82cf0b26 0xec011868b049e 0x18d2026c0bf003a)) (q (w 0xb2433080010226 0xcb405e83b310b6 0x14c4126864703a6 0x93c37d87f9059e) (w 0x7401d80230d16 0x1b740268359017e 0x191a000c01d017e 0x55404b867704a6))) (q (q (w 0x1be4401873d01be 0x410c821d0cc2 0x2fc01d8249003a 0x762a388a68003) (w 0x18ca011c35b1101 0xdbc36c403b89d2 0xeb436c404d867a 0x237c00086cd009a)) (q (w 0x1b3430282210146 0x1b12026c65d0002 0x125c026800106ca 0x1952028c04d0452) (w 0x194c03ac225003a 0x13602680510002 0xf141a386310385 0x20e480869c80a3)))) (q (q (q (w 0x14636c80510d99 0x4b2048c0010de2 0xd3c1eb80bb00fe 0x1b641ad83c507a6) (w 0x16142e984ff0732 0x77429e846b051a 0x19cc12980bd0122 0x1b3419086430236)) (q (w 0x1e4c03fc6f70002 0x9b413d87c88123 0x181419a82210412 0x16142e984ff0732) (w 0x11ac2ab828d06b6 0x14c404884af03ba 0x19cc12986f700fe 0x1b3419086430236))) (q (q (w 0x61c3ef407f8002 0x12ec3ca82011146 0xb84287849d07d2 0x88426580790246) (w 0x18c04183210a36 0x13a430283cb03ce 0x13c427871080f3 0x236427483c50252)) (q (w 0x1e436c865d0442 0x197400086cd00fe 0x197403f81b9009a 0xaac186404d809a) (w 0x13445c8652809f 0x428d874b0002 0x1fe026882900f3 0x13403c8229092d)))))) (q (q (q (q (q (w 0x13403f85470caa 0xa1c02880dc809b 0xc406183190b0e 0x43c054826f0262) (w 0x17bc0b687670f92 0x23c05280990236 0x1cc13282010c86 0x1b3419a822102aa)) (q (w 0x197402686f70002 0x14632e804d0fd6 0x4c43ee80310f81 0x1f2408780a904de) (w 0x46c2f7816d0ece 0xc5c04780a50132 0x232412c82010c86 0x1b3419a822102aa))) (q (q (w 0x14c432e804d0002 0xf242b6403180a2 0x1463f98030809b 0xc403a80010ca6) (w 0x1334367403180a2 0x1ce095805c80a3 0x1d3203ac4f3072d 0xd7419f40798172)) (q (w 0x87410d860c80ff 0x54c0b182948107 0x222c352408f8f7e 0x28c190807e8123) (w 0xeb42fb856b0042 0xedc2b583210122 0x244c07486e280ff 0x1fc00884f10c2a)))) (q (q (q (w 0xee4051873d0642 0x244a03fc3b7074a 0x88447a40918772 0x1afc26680fe812f) (w 0x236a048c0eb0122 0x2862f78299044a 0x1b64391802107e5 0x13c426583e90142)) (q (w 0x28c04880790d6e 0x3dc1db83a5075a 0x15c2010c32100fe 0x42a010c0210146) (w 0x214072407989ee 0x1454276852e80ff 0x72c0d140858a32 0x193440881390476))) (q (q (w 0x1b4400086288123 0x8843cc40a1800a 0x2ee05f861a8153 0x12061c4ef04c1) (w 0x163c2ce40d5899a 0x8ac05a878c81bb 0xa4c14b833a81bf 0xbac00980090022)) (q (w 0x13241f4804881cb 0x3b6267866e81d3 0x3c6153829f0d61 0x2be19480af06a1) (w 0x63207bc3df0f95 0x1b5207cc047087a 0x133c36f40fb8d36 0x43625e874e81ff))))) (q (q (q (q (w 0xc207ac44501e9 0x431041138fe2 0x47e00286ee8233 0x154437780370dd1) (w 0x1f3c08c41238a8e 0x47a08cc6d50246 0x1b5408c86c9003a 0x23e208cc22509b2)) (q (w 0x1bb208fc223001e 0x1bac07f84cd01f6 0x2fc36440fb8232 0x1b2207fc6ef01f6) (w 0x203208cc0fb0bb2 0xd4c08c41238126 0x431080ff0daa 0x7ea07dc0fb0d92))) (q (q (w 0x11043cf40ff814a 0x4a62a1876e8233 0x4b619083610679 0x2012059c3a30165) (w 0xb4443413186d6 0x97412241398056 0xba41c480c3034a 0xd6c1aa87a3079a)) (q (w 0x43a887350642 0xbc277813900ee 0x1364034806700be 0x404304800d000a) (w 0x181a061c02b005a 0x182400280c3099a 0xb401585ed0202 0x30e034806700be)))) (q (q (q (w 0x43a880230bed 0x221c10a80770502 0x34001802b0016 0x19c02f802f005a) (w 0xe061823500d2 0x2e0af83e108e9 0x12b2006c3df01f5 0x128407d402387fe)) (q (w 0xb620880fa8057 0x3ea017c40f01f5 0x105407d405f8826 0x1a61ff84a880cf) (w 0x3ea03bc43501f5 0x10e407d40c3885e 0x4e621e80fa8203 0x3ea0b2c43101f5))) (q (q (w 0x5cc07d416b886e 0x5ee1f380fa82e7 0x3ea0c0c49b01f5 0xadc07d4185894e) (w 0x5de0bb80fa830f 0x3ea0b7c16f01f5 0x1ee407d417982f2 0x6463df80fa831b)) (q (w 0x3ea0cdc7bb01f5 0x21cc07d41a38d1e 0x6be3e380fa834f 0x3ea0d9c73301f5) (w 0x10ac07d41b590ee 0x6e646280fa836f 0x3ea0ddc83901f5 0xd2407d41c38b4e)))))))) (q (q (q (q (q (q (q (w 0x7263c180fa838b 0x3ea0e9c2f901f5 0x1e9c07d41b18362 0x4f609e80fa83af) (w 0x3ea0f3c2af01f5 0x1ca407d41e98efa 0x8163bf80fa83f7 0x3ea106c7e501f5)) (q (w 0xff407d42158876 0x8a649880fa8433 0x3ea115c7ed01f5 0x103407d416982d2) (w 0x4be09780fa845f 0x3ea11dc3ff109d 0x23c07d40918122 0x3e607c80fa811f))) (q (q (w 0x3ea07bc0f701f5 0xffc42540fb92b2 0x4fe1ff813e847b 0x17c208fc3ff023d) (w 0xb9c1048103099a 0x8fe001829706b6 0x3961b9810301c9 0x42f5823f0bed)) (q (w 0x5e1ae8016847f 0x17ac112801d0bed 0x142dd85ef0002 0x2fc2f5401d847e) (w 0xb7417282e701ca 0x742f1851b00ba 0xd741a6405d8006 0x8fe1bc80ca81cb)))) (q (q (q (w 0x108a038c00300e1 0xc14b42438006 0x9560018298849f 0x78a12bc0030525) (w 0xc3ca41e38006 0x98e001896484c3 0x822114c0030451 0xc09742098006)) (q (w 0x14e0018052825f 0x3c20a7c003029d 0xfc08540038006 0x1bd201fc00f033a) (w 0x8cc31180050062 0x3c60be84d9042e 0x5cc09e832503a5 0x1a3415281b68217))) (q (q (w 0x1220cec6550842 0x27436140498206 0x8ce26786d283a7 0xa94240426582b2) (w 0x436281590db6 0x94c3d5426b8c3a 0x1474274855484f7 0x9fe13384850a32)) (q (w 0x9ac140c10301b5 0x187400086c50db6 0x2d43b3426b8466 0x8b44b187070bee) (w 0x1b12132c26504d6 0xd840a4426b8002 0x522141c223013e 0x852143c22306d6))))) (q (q (q (q (w 0x24442fb428b816a 0x73611181cc8527 0x40a082c09d0209 0x1b4c06d83210c2a) (w 0x24d436d84e9099e 0x144c08c8554852f 0x1d74081847307c2 0x136436d84ef04ba)) (q (w 0xe436284cf0da6 0x8da08cc2970dba 0x11cc1f084610326 0x1b5a0c9c27109d6) (w 0x64c140419d833a 0x15f4396851f091e 0x92c138885d0b06 0xe436281190d02))) (q (q (w 0x1b4c14b86dd0a6e 0x195410d86db099e 0x10a40ce403984ca 0x1d3c17b41938caa) (w 0x217c1318485054a 0x136c26783570da6 0x99c32a821b0a6e 0x9940c980390cda)) (q (w 0x2c08141938db6 0x8cc36d827f054a 0x64c36e84e900fa 0x136430e80010d8a) (w 0x1b6c01c866d04ce 0x19b4133874480fb 0x24d403e86db0072 0x250c41581d280fb)))) (q (q (q (w 0x64e36d82670446 0x1872057c187015d 0x19b436280010326 0x133c42f419d8072) (w 0x214c08a885a83a7 0xdda119c24d0a62 0xed408183a30fea 0xbdc31d8233010a)) (q (w 0x1b6c33682670146 0x2140e98202810b 0x99c32a821b0c3a 0x17342c580390cda) (w 0x1b6c132819d00fa 0x19b40c981190d02 0x22ec30e40398072 0x142c986c50002))) (q (q (w 0x44a03ec0390db2 0x20a403e408582fa 0xe436c80050b26 0x7dc3a182f68073) (w 0x6a422282a5067e 0x264114407d8642 0xd7c03e408f811e 0x1b4c269803880fb)) (q (w 0x1f6135807d0207 0x3ee03e80fb0c39 0x3ec11880ad0479 0x18740ac81630bee) (w 0xa4a07dc10300fa 0x187411880fb12c6 0x135401c40fb80fa 0x44e1b687568207)))))) (q (q (q (q (q (w 0x8040a984d30da5 0xe408186c5013e 0x3ec03e861d0462 0x3ee1f1825480fb) (w 0x1f436c84cd0071 0x1f622487c28073 0xc4a016c1870059 0x376176828f01ba)) (q (w 0x1c2081c2210401 0x30208cc1e503c2 0x1c0c36540c1814a 0x67600086a68327) (w 0x13b402441a98c2e 0x15ea0e9c4c709d6 0x78600980110012 0x6ca0f2c0bf0d4d))) (q (q (w 0x11cc3cf42338906 0x6060c087b2847b 0xe2132c36f0071 0x153401c426b8a8e) (w 0xa061b8803884ff 0xe2147c5450071 0xdfc01c42938a9e 0xa661d58038852f)) (q (w 0xe214dc3d10071 0xeb401c42a38766 0xaae2a480388553 0xe2157c3af0071) (w 0xf3c01c42b78752 0xb261e28038857f 0xe2167c3c30071 0xc7c01c42d9863a)))) (q (q (q (w 0xb8e1be803885bb 0xe2172c3630071 0xe7c01c42e7873a 0xbb61e0803885d7) (w 0xe2092c1250071 0xf4c01c412b8256 0xbbe14c85fa8073 0x2ba0e9c26503a5)) (q (w 0x99402440af86d6 0x13e16f804e8093 0x14520b8c53902e1 0xb2429442df8532) (w 0x78617581e085e7 0x1e0430b83750339 0x1408086c10702 0x4bc35d41018d72))) (q (q (w 0x1b042748299025f 0x24cc30b419d86ba 0xbde0ce86a70002 0x2742bd818703ad) (w 0x1a9c00086170126 0xb8c17b42f9833a 0x1a9c000861705f2 0x2bc0a7419d833a)) (q (w 0x3443881b702a6 0x406486b50c2e 0x4b2057c32d006e 0xcf2096c09f0532) (w 0x75c00e41b78532 0x185c0db80a50132 0xd740c38321025a 0x2be0ce80af0d4e))))) (q (q (q (q (w 0x1aba096c2c9102d 0x40405780c3099e 0x40616c8038815f 0x97433383f10cf5) (w 0x27c30b811b04ce 0x179414c8321067a 0xdc35382650f22 0x16416982d5015e)) (q (w 0x15e16b805700b6 0x193c02cc2210ec9 0x82402b830503be 0x1a9c190829904ca) (w 0x2bc20e853f006e 0x199c0ee85b080af 0x74411d851304ce 0xa3c164852d0a52))) (q (q (w 0x107402b86c109d2 0xc0c18084af0a7e 0x78202bc0af060e 0x9940d4405b855e) (w 0x1ad408080af85c6 0x1442080c0570f8a 0x12602481d308e2 0x15c3e286b50642)) (q (w 0x1b040f2810105da 0x18c2080c1010592 0x794360819d8592 0x1f14080829900b6) (w 0x1d1a02bc0570d6a 0x15c35c805b84fe 0x20a435c4057815e 0x2be02b86bd099a)))) (q (q (q (w 0x5640b1809f11e1 0x64411482cd058e 0x30c132808f054a 0x19603286c0811f) (w 0x61c0dc8003058d 0x40616c826505da 0x6461c8838f0995 0x15c35c826b00c9)) (q (w 0x15c35e80af099a 0x5640b283f680cb 0x135435340af801a 0x15e02b86bd00ca) (w 0x183a032c15912c5 0x2402e41a98002 0xd020dcc0110026 0x13ac0dc41d7876a))) (q (q (w 0x1d520f0c2ad09da 0x78626281e10906 0x16a20f2c0ad03cd 0xfb4241882f006e) (w 0x74c15684ed09d6 0x7ee0b981fa806f 0x1572114c0570ac1 0x15c2b442c780ae)) (q (w 0x15e02b855a859b 0x13b415681b30371 0x194a01bc03709d6 0x1b2a169c159017e) (w 0x75412588410156 0x57c05f867f0cd6 0x14169821b006e 0x7840e984ef098a))))))) (q (q (q (q (q (q (w 0x13ac27682ad0372 0x2b60568886806f 0x40200cc4d90031 0xc840c380e500ee) (w 0xadc173863681cb 0xc8c17386fe8203 0xab624781c283c3 0x21ac0c082eb0b51)) (q (w 0xb6402880370526 0x2474365800d0156 0x5f420b84210852 0xabc0dc40ab89b2) (w 0x9742e4418185d6 0xb5e164852c85ab 0xb9e29482cf0b51 0x21aa17bc6310b51))) (q (q (w 0xbb401c42f9806e 0x1b3c17c81ee85db 0xbac28a42ff800a 0xb9401c430189da) (w 0xc0e419892685cb 0xc0c182c4cd0d99 0x99c11188aa8607 0xc042d443078d9e)) (q (w 0x1b3c133848908ee 0xabc2d443018606 0x146427584ed0613 0x14413383010a26) (w 0x1b3c2228926861b 0xc3e18686cd0e26 0xc3c189c2670e71 0x1436843018602)))) (q (q (q (w 0x15a180c30d0602 0x1b3202bc0d701b2 0xc360f780d7907e 0xc22187c2af0a21) (w 0xabc17b430985d6 0x258c0b785ea85ef 0x564116807d01f2 0x5b42f540f9801a)) (q (w 0x5be1df870712c6 0x11e418ac0d50d9d 0x2342f54317861a 0x56422181cd12c6) (w 0x86c10e86530c36 0xdc4a04319842e 0xc3418b83150637 0x123c16c84b8862b))) (q (q (w 0x21742c1872d0a3e 0xc6429b83010cd6 0xc342208005062e 0xc5618a867f04e2) (w 0xc5416981db0301 0x110406a86cf05fe 0xb2417b41db861a 0x1b3c01dc03b05d6)) (q (w 0x1b340ed86d1099a 0x1b32169c30d087e 0xec169871300a2 0xee18681db0da2) (w 0x232c3ac89670bd5 0x21540d185a883b7 0x30c00681a3830e 0x6ba169c30d0466))))) (q (q (q (q (w 0xdc23985130122 0xb4e16986ce8123 0x19fc13882ad0381 0x30c006851504ba) (w 0x10a4180866b03b2 0xdc06b803b0d96 0x6d40a742ad861a 0x11cc0d7808d03d2)) (q (w 0x1b4415682eb0b52 0x30c26d835705a6 0x8cc01d86cb0852 0x35c18186cf0436) (w 0x217433f414f861a 0xc04335831b036b 0x7a618680d70436 0xbac28a825d0369))) (q (q (w 0x19ac0f484730b52 0x35c10d80370602 0x24417341b5861a 0x12c424781b50da2) (w 0x17342e5858b0af2 0x1b3c01b8233029e 0x19ac0ec830d0606 0xec36584290602)) (q (w 0x59c0c6414f81ae 0x7a42c3857302fe 0xbac2d480910da2 0x50c01b821b0a22) (w 0x11ac0d981af0d9e 0x764186814f08c6 0x1b2c21483010cd6 0x1b2a048c0d70076)))) (q (q (q (w 0x50e06b803b0a7e 0x30c1fc82fb0345 0x194c0ac80f7001a 0x53e18681430122) (w 0x59e246845503f5 0x147c0bfc48f03f5 0x160c33f872d04e2 0x46c28a828d04ba)) (q (w 0x64c0c0821d04a6 0x1b440b3803708e6 0xfe430d82fb029e 0x194c0ac80f901ee) (w 0x19ac06181430122 0x3406b803b0602 0x2142048c639061a 0x3e6075803705de))) (q (q (w 0xc3406b809100a2 0x50e23983088123 0x1b3c01b85150a26 0x53e06b830d099a) (w 0xb242bc88430a51 0x107408d828d0b12 0x210436880d70a7e 0x64c36580910cfe)) (q (w 0x186a0b3c03b0602 0x97431c81670446 0x85c186803704d2 0x35c028814f0492) (w 0xb2415e858080a3 0xf8424083f705ae 0x186c34b830906ae 0x7cc28880d7083a)))))) (q (q (q (q (q (w 0x210436882690c72 0x924048825d0cfe 0x11ac36780370a26 0x118c18686cb0cd6) (w 0xec180819300a2 0x4b2028c223042e 0x2343a782c3057a 0x9f411d408d82a6)) (q (w 0x16a40c8852d0a52 0xf8c04684730906 0x1b4408f81cd0bd6 0x244329821b12a2) (w 0xdc06b803b0d96 0x76c12e867f0492 0x5ba046c30d00a2 0x144186808d02b2))) (q (q (w 0x11244b68308811b 0x18e40b384630a22 0x24a433f824b01f2 0x144180866b02b2) (w 0x186c10e830d006e 0x15a028c0d7011a 0x9bc11b8239032e 0x15f42b982d7028a)) (q (w 0x119423685830b0e 0x3e431c8167022a 0x19fc12588410da2 0x107433585f50d22) (w 0x14fc18081930122 0xc3401b803b0d96 0x35c046861b043a 0x145201dc0510ca6)))) (q (q (q (w 0xec12e831b0286 0x1b3a01dc30d006e 0x12d201dc03b0606 0x15e42d783ef01ba) (w 0x15e14c851080a3 0xe6a032c22d00c9 0x1ce09880b500e6 0x16ea046c047045a)) (q (w 0x1cbc3b288d301fe 0x125c26786f88123 0x23431480010da2 0x99410440d78442) (w 0x53400e40dd801e 0x1b9c05480a50132 0x4368809101ae 0x23604686290442))) (q (q (w 0x78c08c81c503d9 0x42c0878325038e 0x5cc09e81fb02ca 0x35e22487688123) (w 0x18aa07cc2c70539 0x1f207fc60b018e 0xa9c127407d82b6 0xc94127410b864a)) (q (w 0x4ac0928070825b 0x11c17180ce824b 0x50e09580ce808f 0xe6c02340418082) (w 0x2d411382e30082 0x11e030839a8083 0x24c023836b0195 0x9a023c2230162))))) (q (q (q (q (w 0x5c436587a10882 0x2fc01d86530436 0x4dc06481fd0492 0x93c04d809f02ee) (w 0x11c17182b10196 0x9bc030839b021e 0x2c4111821104f2 0x27c26886d0804f)) (q (w 0xe6c013836b0196 0x88c3ba80b100c2 0x2c4171834e804f 0x9e39880270222) (w 0x11e3ff82230225 0x1dd401380050df2 0x27c11f40cb8446 0x1be41cd80cb0da2))) (q (q (w 0x2c43ba8027000a 0x1b42013c22300c2 0xa2023c283008e 0x1cc43de8073039e) (w 0xa40a140618446 0x1ce10581cf00e2 0x2c610d853f0615 0x19ba030c02700c1)) (q (w 0x32e267891304ce 0x42088c7ef0c89 0x1972089c48308e6 0x78c0c541378082) (w 0x5ac0b98221021e 0x63a0a1c65d0de2 0x90c11081730272 0x51600286f90456)))) (q (q (q (w 0xc45a848b1109 0xaec165805f053e 0x7e4045820d05c2 0x197409c81ed10c2) (w 0x9b42748091000a 0x23641a581450232 0x5a41158335021e 0x1be436680210442)) (q (w 0x50c25780050002 0x4dc312865d02e6 0x60c1ea810280bf 0xb84074408b82da) (w 0xc8402684cb07d2 0x26413080e306ba 0x13a41a5810f0042 0x1343008200809b))) (q (q (w 0x43c1a5811904da 0x8840458021066a 0x1400086f90d9a 0x13609b86250cba) (w 0x1c402286010311 0x1be446c804d021e 0x11632e8221000a 0xba407380b90eb5)) (q (w 0x13a449f84cb0046 0x91a011c3250042 0x1e343348089027e 0x7e4192802304da) (w 0x88402f815910c2 0xcd400286f90042 0x4dc31280010d9a 0x7405b81550cba))))))))) (q (q (q (q (q (q (q (q (w 0x5b41ea80970402 0x436680050df2 0x197409b86250442 0x1433b4021808a) (w 0x256c339402384d6 0x183c33982970c1e 0x20a2011c6730046 0x6a4335867704d6)) (q (w 0x19cc0028023017a 0x98c0f988a48047 0x116222837501ea 0x13633784cf0045) (w 0x17e14c819b0411 0x1f5c3de802700e5 0x22617182230082 0xb8c039408b8352))) (q (q (w 0x8c266867480e7 0x994029804c8123 0x25e1f180d6809b 0x19c41f084410479) (w 0xd5c1da825f0d46 0xa943db833f0682 0x1cbc10082490e1a 0x192401183250132)) (q (w 0x2e60a9863e816f 0x3b2016c0770059 0x18b408d80b70172 0x19ac026860f1016) (w 0xf8c06540b98046 0x142400188ac8197 0x32c26584eb09da 0x29400e832106ba)))) (q (q (q (w 0x2dc05c81fd0402 0x183c405862d0236 0x2de335804d0046 0x2e631687ef0ad5) (w 0x1cac12083e3027d 0x1a4c13784ef0432 0x32e12f86350492 0x9040d68207069d)) (q (w 0x1cac1f1813f048a 0x214c33184ef04ba 0x108426d85cd0b16 0xc8400780eb043a) (w 0xb2007c0230a6e 0x144a016c17702f6 0x2ce2a181330166 0xbd405981f5036d))) (q (q (w 0x19c4016800f0cee 0x8c190835d0196 0x46c05b804d0c92 0xa0c30780910172) (w 0x122a007c08b0cd6 0xfa428a85170526 0xa7c19e84cb03ea 0x74c06d88ad0642)) (q (w 0x2dc00783570532 0x22c33582830122 0xa641908208801f 0x19ac048800f04ca) (w 0x42c1a1400f8116 0x8e14c82650412 0x24405b800f03ee 0xb6045866b0506))))) (q (q (q (q (w 0x3c016813b0d75 0x1a8a016c08b0cd6 0x13ac276800303ae 0x3c0fb802d098e) (w 0x19ac1418091016e 0xd7402f400f8116 0x994456402d8642 0x17e0148130809b)) (q (w 0x782045c28f0d59 0xaac0ce409184ca 0xdc15186508167 0x2e6121820e816f) (w 0xa3c38b82b90071 0x32e14c88ad0592 0x12616c82ed0091 0xe616c82ab0071))) (q (q (w 0x952018c0310c19 0x430f40e782f6 0x24008829481db 0x54400740f58026) (w 0x42e00286e68207 0x145a087c0050de9 0x2bc30641198532 0xa4c31184930162)) (q (w 0x147c01b80bb00ae 0x2ea057c0050a6e 0x3a098c3571166 0xa64098413384ce) (w 0x4c605d80cd0c3e 0x4c409cc4cd0c4d 0x2c0074131800a 0x4ee149886a8017)))) (q (q (q (w 0x12cc0e082f10599 0x45c06c8199032a 0x8e411b8493083a 0x15e407b8289023a) (w 0x17740ac858b0afe 0x2c4057860d0bbe 0x3c305827103ba 0x92413382690c22)) (q (w 0x178430981190282 0x188c09880050a6e 0xa64066861f0276 0x2440dc40af8176) (w 0x187c05784730906 0x2ec0e980bb019a 0x1f0a057c0050272 0x3a05dc1630186))) (q (q (w 0x1dc0e140d982be 0xabc40c402b8056 0x3de059807785d6 0x13a414984b70a51) (w 0x11fc2388819059e 0x45c14982e4822f 0x11fc2388819059e 0x18a207bc0f70252)) (q (w 0x3de07b8117815e 0x145208bc28f022d 0xc4c133847700ee 0x45c05782510c52) (w 0x1dc22a82f2823b 0x94431485130a2a 0x4d2098c117015e 0xc8c03a41359076)))))) (q (q (q (q (q (w 0x120c2398819059e 0x133c11c861f01a6 0x4d430d829900ae 0x18a414285830afa) (w 0x184412480af04a2 0x20ec312853f04ba 0x3c08b813103ba 0x1d607b8623023a)) (q (w 0xc8405486a901e5 0x122c3b9804c81a7 0xc84265845701a6 0x94407b829900ae) (w 0x13608b811d015e 0x187c41d84cf0c49 0x21c03e85e281a7 0x13405487490992))) (q (q (w 0x20ec31280750106 0x2062026c13104d2 0x14442948483059e 0x1afc09e807700d2) (w 0x3dc13e80d3009a 0x45c05782510c52 0x94431482d704de 0x3a026c117015e)) (q (w 0xc84024407583b2 0x14c401d40498532 0x12c203bc4d109b6 0x1d6231848500ea) (w 0xe203ec10d001d 0x1b4201cc2eb059e 0x21e14787a10926 0x1f62069c72f12f1)))) (q (q (q (w 0x43c042862301e2 0x1d6400a408589b2 0x34c0fe40158eca 0x1b2a069c2210d96) (w 0x133c37040f18002 0x21437880a901ef 0x7e404b80f68153 0x21437880a903fe)) (q (w 0x25e26686f2810b 0x1b2c00080410c45 0x1b400a4085810a 0x40694015845a) (w 0x5604280150c46 0x902034c1d100d1 0x9c039406d89de 0x5411187310f7a))) (q (q (w 0x3a039c0f10c46 0x964007408582ba 0x34e242800e8153 0x3a078c1ab04d9) (w 0x6ac0d240f7890e 0x43e0d5848c821b 0x15208ec19f001d 0x1dec00740558356)) (q (w 0x3860d580e08263 0x3a09ac1ab03d5 0x24f400741398fc6 0x50e3f5800e827f) (w 0x3a0a2c157001d 0x254007414d8fd2 0x53e0d5870c812b 0x3a03fc07f001d))))) (q (q (q (q (w 0xfc00741519056 0x306060800e807f 0x3a0a9c161001d 0x25a40074155860e) (w 0x56e0de800e82af 0x258a007c0b7001d 0x2c08040b7829e 0x134c37382a50676)) (q (w 0x131c00c86d10502 0x53e26986fa8203 0x1c8c06c810b000a 0x2820aec4d904fe) (w 0x1364002832d008e 0xf8c269810a82bf 0x4042dd83210996 0x57c3688099014a))) (q (q (w 0x9fc0ae80050df6 0xa5c050410189b2 0x89426c873f09c6 0x9ac41e41018202) (w 0x178a080c2250202 0x44004810b803a 0x30401f812c82bb 0x80a01fc4c70152)) (q (w 0x252042c0a5010a 0x1b1a04ac3230666 0x1402340c181da 0x34c1fd404789b2) (w 0x4c0ae40ed81b2 0x57600a865a825b 0x1bea0afc13305bd 0x26409c4161899a)))) (q (q (q (w 0x1f6081807c8273 0x1f52081c0050c8d 0x8940dd416584d6 0x136412d810282cf) (w 0x4044860a8207 0x48e111812282d3 0x18f20b5c4cd0c89 0x74079416d899e)) (q (w 0x7604f8099014a 0x5b204cc4cd0221 0x190c0b48639011e 0x133432140a58206) (w 0xa3c02b40f38206 0x190417788968223 0x14ec29f85370c8a 0x5a408186430a62))) (q (q (w 0x11cc04885ce82df 0x5a431c81110116 0x86c07f408b806e 0x18e40818643043a) (w 0xb5431740ff82d2 0x1cb42bc84070962 0x3fc19885c30b96 0x77404586470926)) (q (w 0xbbc09d8641083a 0x5a40818643006e 0x1912045c16f014a 0x80a045c08b01e6) (w 0x40c32180d90132 0xf8c00e40998116 0x26604c81690c72 0x18e404c80d90ec1))))))) (q (q (q (q (q (q (w 0x5aa04cc08b02d2 0x190c045809901a6 0x131c04a408b8206 0xfe191803e812b) (w 0x40c321808b02d9 0x26613280ca8117 0x2840a7828100b5 0x1d0a02dc6f9017a)) (q (w 0xa94452801d03ee 0x1b9c0508445008a 0x11637c80bd00b6 0x1be402280470c51) (w 0x11e0468060808b 0x16e37384cf0089 0x4368829901b5 0x584023862900b6))) (q (q (w 0xaa40454045808a 0x6600c8044808f 0x20c10b809d0291 0xb1414585b480b7) (w 0x18602d8083042e 0x7440d382c100cd 0x2b410780e70b6a 0x16c030802902f2)) (q (w 0x16e0418027042e 0x18604182170f79 0xf401481750b69 0xf6041802700c2) (w 0x18604182170291 0x19e03881750171 0x18c05a8125019d 0x16d4035804500ce)))) (q (q (q (w 0x18404f809d0ca6 0x85c02d811f007a 0x20a01ec083004e 0x183201ec03d05c6) (w 0x197a02dc0010112 0x24403e4061899a 0x133c32b406b854a 0x1f614c83210dfe)) (q (w 0x1f402d82650ca5 0x18602d865300c2 0x16c329826b0e7d 0x18400280450cba) (w 0x85c118803080b7 0x18400280450cba 0x28c045403180b6 0xa4c04c803a80b7))) (q (q (w 0x4171804c80c3 0x374071406180c2 0x1f616f885104ba 0x18405980391011) (w 0x236267847f08f2 0x18418880391199 0x18401c408d811a 0x93c030834c8073)) (q (w 0x240098011052a 0x2616480b30072 0x23400482af0251 0x460e980568013) (w 0x4e00480c90089 0xa4c00982650091 0xa6405f803a8027 0xa4c004804505f2))))) (q (q (q (q (w 0x14dc43440098026 0xbe0bc802e8027 0x2aa01cc2b70e3d 0x5a024c005017e) (w 0x12419081870392 0x14210841702fa 0x3943704017808a 0x10a421380170192)) (q (w 0x5e02280050842 0x1260df87010de5 0x257a030c2dd05a1 0x4ac068408d9196) (w 0x11410282e30086 0x4ac031805e8087 0x14022802700ce 0x22c409b817d0446))) (q (q (w 0x166c44c405f850e 0x19e164804480c7 0x3d402784c90071 0xb64220892f0f5a) (w 0xe60488265054a 0x14c449581df0f41 0x22c00781ee809f 0x1b3c33f824d0496)) (q (w 0x21c061822e8133 0xef4247806306ae 0x171c2cc851f00ee 0x13c2c185870e5a) (w 0xec29880170132 0x19fc138851b09b2 0x5fa027c21d0d9e 0x9c429b851f080e)))) (q (q (q (w 0x1de002803b0f42 0x24ac04581dd001d 0x1dc2ef858b10a6 0xec3d082710a6e) (w 0x194c0648005043a 0x1b3c0028235009e 0x1742858336801f 0x194c03281cd0ef2)) (q (w 0x196064803b022e 0x2d43d7821500b9 0x45c1ab8223039a 0x16641de80c90076) (w 0x254414285830e5a 0x19410d80b103be 0x1b3c29b87a1001e 0x3e002803b04e2))) (q (q (w 0x1b3c02781430ca5 0x14007824b046a 0x13c0aa80ae809f 0x1b3a007c00f0496) (w 0xafc226404f8012 0x38408985170536 0x19fc01d825d09de 0x602032c6cf001e)) (q (w 0x1940a2813f00fe 0x1b3c007867f04ba 0xbac08e807880cb 0x9740a2815b0302) (w 0x17ac0b1801e80ef 0xbac15180790342 0x1d200fc25d0302 0xe4c0d88579010e)))))) (q (q (q (q (q (w 0x45445b83570b12 0x43402681cb0026 0x86c29b8007020a 0x120c2d48073002e) (w 0x97400f82fd0282 0x19403b808b04a6 0xec002851b009e 0x1e367800f0cfe)) (q (w 0x1940038223014d 0x232c0b1810a8027 0x17203cc1db03fa 0x1e400380131216) (w 0x3c33f825d00ca 0x21c09e40078d9e 0x24b42c4857900ea 0x1b4122826f072a))) (q (q (w 0x13bc29b808b000e 0x1dc03980170436 0xbf40a084830b52 0x146c0278065003e) (w 0x19fc12e803b000a 0xb6a003c6cf001e 0x41c02e83e3064e 0xbf424185a9000e)) (q (w 0x974032801f0282 0x18c367800f0cfe 0x1f9a003c00509b2 0x19fc06686c702b2) (w 0x1b3c0038653001e 0xea003c005099a 0x3e00384d90e96 0xc12009c02b0089)))) (q (q (q (w 0xec14786cf001e 0x112003c007008a 0xed40ab400f851e 0x7e1678044802f) (w 0xf2015c5370009 0x40402f403b8436 0x13e06f8018807b 0x12200cc1650031)) (q (w 0x3405d404987da 0x17e015871880bb 0x1c72031c11b04f5 0x13c4022406586ba) (w 0x1ce279804480db 0x11203ac5410089 0x9f40224077830a 0x1fe135804480f3))) (q (q (w 0x112043c52d0089 0x26c04540458a52 0x26e134808a8133 0x22a04fc1270115) (w 0x3ac02a408b8242 0x28607580f080ab 0x1a60228069010d 0x2022043c06700c9)) (q (w 0x112051c07300da 0x19c26f404580ce 0x29e0008006814b 0x11c2b840ab815e) (w 0x1ea2056c05b008f 0x4cc4a140b1856e 0x1b840b8812e8167 0x994004829903a6))))) (q (q (q (q (w 0xc4267868304e2 0x14064824904ba 0xef415984de8173 0x4bc24985050802) (w 0x176c370846303be 0x2414c81d30232 0x14064802b04ca 0x2ee2d986570172)) (q (w 0x77c2588493025d 0x4642ed86e108c6 0x994004829903a6 0xac00280bb0b72) (w 0x133c32b80b90192 0x80a05cc01b000a 0x7205dc0230296 0x16606480bb00b2))) (q (q (w 0x1a0c0ee8841025d 0x164124825d0266 0x540e9829904ca 0x2e406480cd0012) (w 0x31c057401b8036 0x1400d803b043a 0x16c060401b8192 0x2cc372403b8132)) (q (w 0x16401180c080b3 0x224a011c6e50262 0x132c1f48809001e 0x7404a82f5002e) (w 0x8c372801b0266 0x16f41118150802f 0x5c060809d0126 0x5e37281330046)))) (q (q (q (w 0x5c08084cd0dc5 0x8e054814c802f 0xa200cc2310031 0x88c4a2812302f2) (w 0x1b9404d894280b3 0xec00c86e3099a 0xec02380c08033 0x133437240198032)) (q (w 0x3c03e403b8532 0x7c2b680650212 0x28c26580e91226 0xd7419d801d053e) (w 0x6c01d83210ae2 0xee04e8286803f 0x1cfa00fc01f0b35 0x14060804780fe))) (q (q (w 0x19640fe405b8dc6 0x52403a80a1013a 0x1f5402787bd016e 0x89402d804106da) (w 0x1b8c0028019002e 0x2d40434017803e 0x7e02686268033 0x1a020c4d3002d)) (q (w 0x1fc414404f815a 0x13e000804e80b7 0x22400b84d3003e 0x1d603f883e80cb) (w 0x5a03ec4cd003d 0x64043c00709ae 0x24e00486f08033 0x1b6039806d0259)))))))) (q (q (q (q (q (w 0x11e10b80470a05 0xd401980510b11 0x7540a38277051a 0x1fc4868469084a) (w 0x3c0af40338a62 0xd608086f705ea 0x1a2016c2f50059 0xb4022845500ce)) (q (w 0x24c17a8057095e 0x94c01988290dee 0x11c00b832d006a 0x10400f811b010e) (w 0x5c26780650032 0x16c01040198062 0x133c043801902fa 0xf43124017802e))) (q (q (w 0xa404040198202 0x22c038401f80e2 0x874026402d813e 0xce02580ee8063) (w 0x23c00bc01b002d 0xd615280168037 0x5a01ec2a1002d 0x120c00b404182b2)) (q (w 0x11e07b8016808b 0x5a025c3fb002d 0x36c00b404d8c2a 0x15e49b801680a3) (w 0x5a02dc07b002d 0x30c00b405380a6 0x36006801680cb 0x5a033c0d7002d)))) (q (q (q (w 0xdc00b40698122 0x1ce07e8016806f 0x5a02ec05d002d 0x54c00b400b8016) (w 0x1fe06c801680f7 0x5a040c0d3002d 0x1ac00b408781da 0x22e09c801680d7)) (q (w 0x5a024c049002d 0x23400b40398072 0x5e07d8016811b 0xc09680470095) (w 0x95c19c81308007 0xdc099808b0a2e 0x20403d80870102 0x4e0068012808f))) (q (q (w 0xde01b8045061d 0x360068077005d 0x6c017c4d1000d 0x10e1118042808b) (w 0xb8c014806100e1 0x251c02c80568097 0xb60228099005a 0x79c10581f1021d)) (q (w 0x7e401e80a100b6 0xb402c80cf1162 0xa402181250096 0x88c171808d004e) (w 0x3400086250032 0x19402e80050026 0x840be801b0d9a 0x794108400d808a))))) (q (q (q (q (w 0x4312803b0446 0x4e022801b0d9a 0x49403882dd003d 0x3c09a803700aa) (w 0x9c00980790012 0x189400c803b00de 0x5f400680050002 0x6c02286cd0042)) (q (w 0x104033400182ce 0x13141308200801b 0x360208073001a 0x11c0458085002d) (w 0x574004865e801f 0x3e099800e8013 0x2ba009c0390155 0x8c3444017809e))) (q (q (w 0x3c2e1872d080e 0x14a00cc001014e 0x35400c84db06ae 0x29c0098015083a) (w 0x2bc0158005043a 0x25c00240158002 0x2c410f4019801e 0x1a240348265007e)) (q (w 0x77c01a82130016 0x3c00c80d50cbe 0x2bc053811b002a 0x3e00080170026) (w 0x1334379829900a1 0xe1c0194015814e 0x164407c8229070a 0x12c415a82f108ca)))) (q (q (q (w 0x9420080c50966 0x1cb42b785790522 0x162413982750e1e 0xa3402f85830b0a) (w 0x54249841d03ba 0x874015811b04a6 0x2bc0098017001e 0xa002c001000a)) (q (w 0x1ac005801d10fe 0x1fc01a806904ca 0x2e13280528007 0x3e000841d00c5) (w 0x1a442480490021 0x7543b585310072 0x3c00580090842 0x2b400182530236))) (q (q (w 0x132000c001099a 0x29405880f500da 0x1a4001c0050642 0xbc03e800106ae) (w 0x20c10b800c8003 0x135400340098002 0x136401885f90012 0x99400140018002)) (w 0x1d4312400380d2 0x140008003014e 0x112 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h48 h58 h90 h91 h100 h107 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478410 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z2615 u49 49) u59 59),Z3932⟩,⟨Z386,(R Z1603 u96 96),Z2794,(R Z4058 u48 48)⟩,⟨Z704,(R u37 (R u7 Z1962 7) 37),Z3186,Z704⟩,⟨Z996,(R u100 Z2269 100),Z3613,Z996⟩⟩,⟨⟨(R u65 Z71 65),(R u91 (R u90 Z1422 90) 91),Z2656,Z3955⟩,⟨(R u90 Z483 90),(R u100 Z1750 100),Z2837,Z4098⟩,⟨Z785,(R u121 (R u107 Z2093 107) 121),(R (R Z3234 u59 59) u61 61),Z785⟩,⟨Z1067,Z2359,Z3708,Z1067⟩⟩,⟨⟨Z184,(R Z1495 u89 89),(R u100 Z2685 100),Z3976⟩,⟨Z564,(R u100 Z1854 100),Z2910,Z4130⟩,⟨(R Z859 u89 89),(R Z2168 u122 122),Z3291,(R Z859 u89 89)⟩,⟨(R u71 Z1158 71),(R u107 Z2409 107),Z3854,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1535,Z2748,Z3998⟩,⟨Z644,(R u101 Z1895 101),(R (R Z3100 u122 122) u123 123),Z4154⟩,⟨Z909,(R u107 Z2253 107),Z3328,Z909⟩,⟨Z1209,(R u121 Z2519 121),Z3895,Z1209⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 Z1375 91),Z2630,Z3938⟩,⟨(R u65 Z424 65),(R u32 Z1630 32),Z2799,Z4063⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z1988 71) 101),Z3194,(R u71 Z742 71)⟩,⟨Z1017,(R u101 Z2304 101),Z3617,Z1017⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u91 Z1429 91),Z2665,Z3959⟩,⟨Z493,(R u100 Z1754 100),Z2855,Z4115⟩,⟨Z799,(R u121 (R u107 Z2106 107) 121),(R Z3258 u123 123),Z799⟩,⟨(R Z1075 u69 69),Z2366,Z3754,(R Z1075 u69 69)⟩⟩,⟨⟨Z188,Z1500,(R u100 Z2689 100),Z3980⟩,⟨Z593,(R u100 Z1866 100),(R u121 Z2942 121),Z4135⟩,⟨Z891,(R u107 Z2205 107),Z3298,Z891⟩,⟨(R u71 Z1167 71),(R u107 Z2420 107),Z3861,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z328 71),(R u90 Z1545 90),Z2766,Z4007⟩,⟨(R Z651 u69 69),(R u101 Z1901 101),(R u121 Z3132 121),Z4158⟩,⟨Z924,(R u107 (R u100 Z2257 100) 107),Z3384,Z924⟩,⟨(R Z1229 u96 96),(R u121 Z2532 121),Z3900,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z2644 u123 123),Z3944⟩,⟨Z453,(R u37 (R u1 Z1672 1) 37),Z2808,Z4085⟩,⟨(R u71 Z751 71),Z2011,(R Z3205 u122 122),(R u71 Z751 71)⟩,⟨Z1022,(R u101 Z2316 101),Z3651,Z1022⟩⟩,⟨⟨Z141,(R u90 Z1436 90),Z2677,Z3966⟩,⟨(R u91 Z525 91),Z1763,Z2881,Z4121⟩,⟨(R Z808 u96 96),Z2148,Z3264,(R Z808 u96 96)⟩,⟨Z1104,Z2370,Z3784,Z1104⟩⟩,⟨⟨Z287,Z1508,(R u100 Z2693 100),Z3989⟩,⟨Z598,(R u100 Z1870 100),(R u58 (R u57 Z2949 57) 58),Z4139⟩,⟨Z897,(R (R u107 Z2220 107) u123 123),Z3307,Z897⟩,⟨(R u71 Z1175 71),Z2473,Z3868,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u32 Z1557 32),Z2781,Z4013⟩,⟨Z678,(R u37 Z1908 37),(R u121 Z3142 121),Z4162⟩,⟨(R u91 Z948 91),Z2261,Z3458,(R u91 Z948 91)⟩,⟨(R Z1234 u96 96),Z2583,Z3919,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1411 32),Z2648,Z3950⟩,⟨(R u90 Z476 90),(R u101 (R u65 Z1704 65) 101),Z2824,Z4092⟩,⟨(R u32 Z764 32),Z2051,(R Z3210 u122 122),(R u32 Z764 32)⟩,⟨Z1032,Z2329,Z3670,Z1032⟩⟩,⟨⟨Z179,(R (R Z1470 u25 25) u61 61),(R u100 Z2681 100),Z3971⟩,⟨(R u107 (R u91 Z535 91) 107),(R u100 Z1845 100),Z2906,Z4126⟩,⟨(R u65 Z843 65),Z2161,(R u32 Z3273 32),(R u65 Z843 65)⟩,⟨Z1128,Z2374,Z3828,Z1128⟩⟩,⟨⟨(R u7 Z315 7),(R u90 Z1531 90),(R u101 Z2736 101),Z3994⟩,⟨Z609,(R u37 (R Z1888 u5 5) 37),Z3052,(R Z4150 u48 48)⟩,⟨(R u90 Z905 90),Z2239,Z3318,(R u90 Z905 90)⟩,⟨Z1195,Z2485,Z3880,Z1195⟩⟩,⟨⟨(R u71 Z366 71),(R u91 Z1591 91),Z2790,Z4052⟩,⟨Z697,(R u101 Z1936 101),(R u121 Z3150 121),Z4166⟩,⟨(R u91 Z961 91),Z2265,Z3540,(R u91 Z961 91)⟩,⟨(R u90 Z1331 90),(R Z2591 u122 122),(R Z3925 u48 48),(R u90 Z1331 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R Z2616 u49 49) u59 59),Z3933⟩,⟨(R u65 Z415 65),(R u32 Z1627 32),Z2796,Z4059⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1971 7) 37),Z3187,(R u71 Z736 71)⟩,⟨Z997,Z2276,Z3614,Z997⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u91 (R u90 Z1423 90) 91),Z2658,Z3956⟩,⟨(R u90 Z485 90),(R u100 Z1751 100),Z2841,Z4100⟩,⟨Z788,(R u121 Z2096 121),(R Z3236 u59 59),Z788⟩,⟨(R Z1070 u69 69),Z2361,Z3712,(R Z1070 u69 69)⟩⟩,⟨⟨(R u100 Z185 100),(R Z1496 u89 89),Z2686,Z3977⟩,⟨Z567,(R u100 Z1858 100),Z2911,Z4131⟩,⟨Z864,(R Z2169 u122 122),Z3292,Z864⟩,⟨(R u71 Z1161 71),Z2411,Z3858,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1536,Z2753,Z4001⟩,⟨(R Z646 u69 69),(R u101 Z1896 101),(R (R Z3101 u122 122) u123 123),Z4155⟩,⟨(R u90 Z910 90),(R u107 (R u100 Z2254 100) 107),Z3339,(R u90 Z910 90)⟩,⟨Z1215,(R u121 Z2523 121),Z3896,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1384 91),Z2632,Z3939⟩,⟨(R u65 Z428 65),(R u32 Z1631 32),Z2802,Z4064⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1997 71) 101),Z3199,(R u71 Z745 71)⟩,⟨Z1018,(R u101 Z2310 101),Z3619,Z1018⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u91 Z1430 91),Z2674,Z3960⟩,⟨Z494,Z1755,Z2856,(R Z4118 u48 48)⟩,⟨Z802,(R u121 Z2109 121),(R Z3259 u123 123),Z802⟩,⟨Z1076,Z2367,Z3776,Z1076⟩⟩,⟨⟨Z261,(R u32 Z1502 32),(R u100 Z2690 100),Z3983⟩,⟨Z595,(R u100 Z1867 100),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4136⟩,⟨(R u90 Z892 90),(R u107 Z2214 107),Z3301,(R u90 Z892 90)⟩,⟨(R u71 Z1169 71),(R u107 Z2427 107),Z3862,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1546,Z2768,Z4008⟩,⟨Z652,(R u101 (R Z1904 u69 69) 101),(R u121 Z3136 121),Z4159⟩,⟨Z930,(R u107 (R u100 Z2258 100) 107),Z3390,Z930⟩,⟨(R Z1230 u96 96),Z2537,Z3902,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R Z2645 u123 123),Z3946⟩,⟨(R u90 Z469 90),(R u101 (R u65 Z1692 65) 101),Z2811,Z4086⟩,⟨Z758,(R (R Z2033 u36 36) u48 48),(R Z3206 u122 122),Z758⟩,⟨Z1023,(R u101 Z2317 101),Z3663,Z1023⟩⟩,⟨⟨Z155,Z1440,Z2678,Z3967⟩,⟨(R u107 Z526 107),Z1765,Z2884,Z4123⟩,⟨(R Z809 u96 96),Z2150,Z3266,(R Z809 u96 96)⟩,⟨Z1112,Z2371,Z3787,Z1112⟩⟩,⟨⟨Z293,(R u32 Z1514 32),Z2700,Z3990⟩,⟨Z599,(R u37 Z1873 37),(R u58 (R u57 Z2951 57) 58),(R Z4147 u48 48)⟩,⟨(R u90 Z899 90),(R (R u107 Z2221 107) u123 123),(R Z3314 u96 96),(R u90 Z899 90)⟩,⟨Z1182,Z2482,Z3874,Z1182⟩⟩,⟨⟨Z334,(R u32 Z1562 32),Z2784,Z4014⟩,⟨Z679,(R u37 Z1909 37),(R u121 Z3143 121),Z4163⟩,⟨(R u91 Z952 91),Z2262,Z3510,(R u91 Z952 91)⟩,⟨(R u90 Z1325 90),Z2586,Z3920,(R u90 Z1325 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u32 Z1412 32),Z2651,Z3951⟩,⟨(R u90 Z478 90),Z1712,Z2833,Z4094⟩,⟨(R u32 Z770 32),Z2052,Z3211,(R u32 Z770 32)⟩,⟨Z1051,Z2348,Z3689,Z1051⟩⟩,⟨⟨(R u100 Z180 100),Z1475,Z2682,(R Z3973 u48 48)⟩,⟨(R u107 (R u91 Z538 91) 107),(R u100 Z1846 100),Z2907,Z4127⟩,⟨(R u65 Z847 65),(R Z2164 u122 122),(R u32 Z3277 32),(R u65 Z847 65)⟩,⟨(R u7 Z1139 7),Z2375,Z3829,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z316 7),(R u90 Z1532 90),(R u101 Z2738 101),Z3995⟩,⟨Z628,(R u101 Z1889 101),(R Z3077 u59 59),(R Z4151 u48 48)⟩,⟨Z906,(R u107 Z2250 107),Z3321,Z906⟩,⟨(R u32 Z1196 32),Z2486,Z3881,(R u32 Z1196 32)⟩⟩,⟨⟨(R u71 Z367 71),(R u91 Z1592 91),Z2791,Z4054⟩,⟨Z701,(R u101 Z1937 101),Z3155,Z4167⟩,⟨Z966,(R u100 Z2266 100),Z3543,Z966⟩,⟨(R u90 (R Z1335 u89 89) 90),(R Z2592 u122 122),(R Z3926 u48 48),(R u90 (R Z1335 u89 89) 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u91 Z1372 91),(R (R Z2618 u49 49) u59 59),Z3934⟩,⟨(R u65 Z418 65),(R u32 Z1628 32),Z2797,Z4061⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1973 7) 37),Z3188,(R u71 Z739 71)⟩,⟨Z999,(R u37 Z2278 37),Z3615,Z999⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u91 (R u90 Z1424 90) 91),Z2660,Z3957⟩,⟨(R u90 Z486 90),(R u100 Z1752 100),Z2843,Z4102⟩,⟨Z791,(R u121 Z2100 121),(R (R Z3237 u59 59) u61 61),Z791⟩,⟨(R Z1072 u69 69),Z2362,Z3715,(R Z1072 u69 69)⟩⟩,⟨⟨(R u100 Z186 100),(R Z1498 u89 89),(R u100 Z2687 100),Z3978⟩,⟨Z569,(R u100 Z1860 100),(R u121 Z2939 121),(R Z4133 u48 48)⟩,⟨Z876,(R u107 Z2197 107),Z3293,Z876⟩,⟨(R u71 Z1163 71),(R u107 Z2414 107),Z3859,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z322 71),(R u90 Z1543 90),Z2757,Z4004⟩,⟨(R Z647 u69 69),(R u101 Z1898 101),(R (R Z3102 u122 122) u123 123),Z4156⟩,⟨Z913,(R u107 Z2255 107),Z3359,Z913⟩,⟨Z1220,(R u121 Z2525 121),Z3897,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 (R Z1388 u89 89) 91),(R Z2641 u123 123),Z3940⟩,⟨(R Z436 u89 89),(R u32 Z1632 32),Z2803,Z4083⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z1999 71) 101),Z3200,(R u71 Z746 71)⟩,⟨Z1020,(R u101 Z2311 101),Z3620,Z1020⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u90 Z1434 90),Z2675,Z3961⟩,⟨(R u91 Z522 91),Z1756,Z2858,(R Z4119 u48 48)⟩,⟨(R Z805 u96 96),Z2117,(R Z3260 u123 123),(R Z805 u96 96)⟩,⟨Z1098,Z2368,Z3778,Z1098⟩⟩,⟨⟨Z264,(R u32 Z1503 32),Z2691,Z3986⟩,⟨Z596,(R u100 Z1868 100),(R u58 (R u57 Z2947 57) 58),Z4137⟩,⟨Z894,(R (R u107 Z2217 107) u123 123),Z3302,Z894⟩,⟨(R u71 Z1171 71),Z2432,Z3864,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z331 71),(R Z1550 u96 96),Z2769,(R Z4010 u48 48)⟩,⟨Z675,(R u37 Z1906 37),(R u121 Z3137 121),Z4160⟩,⟨(R u91 Z945 91),(R u107 Z2259 107),Z3434,(R u91 Z945 91)⟩,⟨(R Z1232 u96 96),Z2541,Z3908,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z2646 u123 123),Z3947⟩,⟨Z470,(R u101 (R u65 Z1698 65) 101),Z2813,(R Z4089 u48 48)⟩,⟨Z759,(R u100 Z2048 100),(R Z3207 u122 122),Z759⟩,⟨Z1025,(R u101 Z2320 101),Z3665,Z1025⟩⟩,⟨⟨Z158,Z1447,(R u100 Z2679 100),Z3969⟩,⟨(R u107 (R u91 Z529 91) 107),(R (R Z1787 u36 36) u43 43),Z2885,Z4124⟩,⟨(R Z810 u96 96),Z2152,(R u32 Z3268 32),(R Z810 u96 96)⟩,⟨Z1113,Z2372,Z3789,Z1113⟩⟩,⟨⟨(R Z298 u69 69),(R u32 Z1515 32),(R u101 Z2729 101),(R Z3992 u48 48)⟩,⟨Z602,(R u37 Z1879 37),(R u58 (R u57 Z2952 57) 58),(R Z4148 u48 48)⟩,⟨(R u90 Z901 90),(R (R u107 Z2222 107) u123 123),(R Z3315 u96 96),(R u90 Z901 90)⟩,⟨(R u32 Z1193 32),Z2483,Z3875,(R u32 Z1193 32)⟩⟩,⟨⟨(R u71 Z362 71),(R u32 Z1563 32),Z2786,Z4015⟩,⟨Z685,(R u101 Z1932 101),(R u121 Z3144 121),Z4164⟩,⟨(R u91 Z954 91),(R u100 Z2263 100),Z3515,(R u91 Z954 91)⟩,⟨(R u90 Z1326 90),(R Z2588 u122 122),Z3921,(R u90 Z1326 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u32 Z1413 32),Z2652,(R Z3953 u48 48)⟩,⟨(R u90 Z480 90),(R Z1734 u36 36),Z2834,Z4096⟩,⟨(R u32 Z772 32),(R u100 Z2054 100),(R (R Z3232 u59 59) u61 61),(R u32 Z772 32)⟩,⟨Z1054,Z2356,Z3691,Z1054⟩⟩,⟨⟨(R u100 Z182 100),Z1476,(R u100 Z2683 100),Z3974⟩,⟨Z546,(R u100 Z1847 100),Z2908,Z4128⟩,⟨(R u65 Z849 65),(R Z2166 u122 122),(R u32 Z3279 32),(R u65 Z849 65)⟩,⟨(R u7 Z1148 7),Z2382,Z3830,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u90 Z1533 90),(R u101 Z2742 101),Z3996⟩,⟨Z631,(R u101 Z1890 101),Z3095,(R Z4152 u48 48)⟩,⟨(R u90 Z907 90),(R u107 (R u100 Z2251 100) 107),Z3324,(R u90 Z907 90)⟩,⟨(R u32 Z1197 32),Z2487,Z3884,(R u32 Z1197 32)⟩⟩,⟨⟨(R u71 Z368 71),(R u91 Z1597 91),Z2792,Z4055⟩,⟨Z702,(R u101 Z1938 101),Z3158,Z702⟩,⟨Z970,(R u100 Z2267 100),Z3589,Z970⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),(R Z2593 u122 122),Z3928,(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u91 Z1373 91),Z2627,Z3936⟩,⟨(R u65 Z422 65),(R u32 Z1629 32),Z2798,Z4062⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1974 7) 37),Z3193,(R u71 Z740 71)⟩,⟨Z1000,(R u37 Z2291 37),Z3616,Z1000⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u91 Z1428 91),Z2662,Z3958⟩,⟨Z488,(R u100 Z1753 100),Z2850,Z4114⟩,⟨Z795,(R u121 (R u107 Z2102 107) 121),Z3246,Z795⟩,⟨(R Z1073 u69 69),Z2365,Z3752,(R Z1073 u69 69)⟩⟩,⟨⟨(R u100 Z187 100),(R Z1499 u89 89),Z2688,Z3979⟩,⟨Z574,(R u100 Z1865 100),(R u121 Z2940 121),Z4134⟩,⟨Z877,(R u107 Z2203 107),Z3296,Z877⟩,⟨(R u71 Z1165 71),(R u107 Z2415 107),Z3860,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z327 71),(R u90 Z1544 90),Z2764,Z4006⟩,⟨(R Z649 u69 69),(R u101 Z1899 101),(R Z3103 u123 123),Z4157⟩,⟨Z917,(R u107 Z2256 107),Z3382,Z917⟩,⟨Z1227,(R u121 Z2529 121),Z3898,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R Z2642 u123 123),Z3941⟩,⟨Z440,(R u37 (R u1 Z1666 1) 37),Z2806,Z4084⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z2000 71) 101),Z3204,(R u71 Z748 71)⟩,⟨Z1021,(R u101 Z2313 101),Z3635,Z1021⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u90 Z1435 90),(R u100 Z2676 100),Z3964⟩,⟨(R u107 Z523 107),Z1758,Z2859,Z4120⟩,⟨(R Z807 u96 96),(R Z2139 u41 41),(R Z3263 u123 123),(R Z807 u96 96)⟩,⟨Z1102,Z2369,Z3780,Z1102⟩⟩,⟨⟨Z267,(R u32 Z1504 32),(R u100 Z2692 100),Z3988⟩,⟨Z597,(R u100 Z1869 100),(R u58 (R u57 Z2948 57) 58),Z4138⟩,⟨(R u90 Z895 90),(R (R u107 Z2219 107) u123 123),Z3304,(R u90 Z895 90)⟩,⟨(R u71 Z1172 71),Z2464,Z3866,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z332 71),Z1553,Z2780,Z4011⟩,⟨Z676,(R u37 Z1907 37),(R u121 Z3138 121),Z4161⟩,⟨Z947,(R u100 Z2260 100),Z3452,Z947⟩,⟨(R Z1233 u96 96),(R Z2564 u49 49),Z3914,(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1394,Z2647,Z3949⟩,⟨(R u90 Z472 90),(R u101 (R u65 Z1703 65) 101),Z2815,(R Z4090 u48 48)⟩,⟨(R u32 Z761 32),(R u100 Z2049 100),(R Z3209 u122 122),(R u32 Z761 32)⟩,⟨Z1028,Z2325,Z3666,Z1028⟩⟩,⟨⟨(R Z163 u36 36),(R (R Z1469 u25 25) u61 61),Z2680,Z3970⟩,⟨(R u91 Z531 91),(R u107 (R u100 Z1799 100) 107),Z2888,Z4125⟩,⟨(R u65 Z840 65),Z2158,(R u32 Z3271 32),(R u65 Z840 65)⟩,⟨Z1127,Z2373,Z3826,Z1127⟩⟩,⟨⟨(R u7 Z306 7),(R u32 Z1516 32),(R u101 Z2732 101),Z3993⟩,⟨Z605,(R u37 Z1880 37),(R u58 (R u57 Z2954 57) 58),(R Z4149 u48 48)⟩,⟨(R u90 Z904 90),Z2223,(R Z3316 u96 96),(R u90 Z904 90)⟩,⟨Z1194,Z2484,Z3877,Z1194⟩⟩,⟨⟨(R u71 Z365 71),(R u91 Z1590 91),Z2788,Z4016⟩,⟨Z688,(R u101 Z1934 101),(R u121 Z3149 121),Z4165⟩,⟨(R u91 Z958 91),(R u100 Z2264 100),Z3528,(R u91 Z958 91)⟩,⟨(R u90 Z1328 90),(R Z2589 u122 122),Z3922,(R u90 Z1328 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1414,Z2654,Z3954⟩,⟨(R u90 Z482 90),(R u100 Z1749 100),Z2836,Z4097⟩,⟨(R u32 Z775 32),(R u100 Z2055 100),(R (R Z3233 u59 59) u61 61),(R u32 Z775 32)⟩,⟨Z1058,Z2358,Z3696,Z1058⟩⟩,⟨⟨(R u100 Z183 100),(R Z1494 u89 89),Z2684,Z3975⟩,⟨Z557,(R u100 Z1851 100),Z2909,Z4129⟩,⟨(R u65 Z856 65),(R Z2167 u122 122),(R u32 Z3282 32),(R u65 Z856 65)⟩,⟨Z1151,(R (R Z2404 u43 43) u48 48),Z3832,Z1151⟩⟩,⟨⟨(R u71 Z319 71),Z1534,(R u101 Z2745 101),Z3997⟩,⟨Z635,(R u101 Z1891 101),(R (R Z3099 u122 122) u123 123),Z4153⟩,⟨(R u90 Z908 90),(R u107 Z2252 107),Z3327,(R u90 Z908 90)⟩,⟨(R u32 Z1200 32),(R u121 Z2516 121),Z3886,(R u32 Z1200 32)⟩⟩,⟨⟨(R u71 Z369 71),(R u91 Z1598 91),Z2793,Z4056⟩,⟨Z703,(R u101 Z1939 101),(R Z3182 u61 61),Z703⟩,⟨Z992,Z2268,Z3596,Z992⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),Z2594,Z3930,(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
