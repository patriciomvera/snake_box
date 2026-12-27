import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16912679036) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447385737) (lf 112713432342661) (lf 140203773452463)) (node (node (lf 1695889) (lf 12214362166) (lf 1695889) (lf 1695889)) (lf 62125695672337) (lf 5436448785) (lf 8389615675)) (node (node (lf 84122774184073) (lf 16107044943) (lf 84122774184073) (lf 84122774184073)) (lf 4362526773) (lf 1135028616763703500) (lf 3350935)) (node (lf 11476967587) (lf 139100905906333) (lf 132506789404873) (lf 3359091))) (node (node (node (lf 13221568645) (lf 94569274638376) (lf 13221568645) (lf 13221568645)) (lf 837765199746654370) (lf 128106595147973) (lf 132507191877809)) (node (node (lf 11879587985) (lf 14228602938) (lf 11879587985) (lf 11879587985)) (lf 106114751733905) (lf 14430134419) (lf 1711436586065690684)) (node (node (lf 120407060603027) (lf 17047404670) (lf 120407060603027) (lf 120407060603027)) (lf 105015911211163) (lf 663585) (lf 3457325)) (node (lf 55528357404677) (lf 106115691372719) (lf 16040943787) (lf 3441023))) (node (node (node (lf 92918464454789) (lf 139649252048936) (lf 92918464454789) (lf 92918464454789)) (lf 130304812884139) (lf 1794253) (lf 2056437)) (node (node (lf 117108525670547) (lf 138551351017536) (lf 117108525670547) (lf 117108525670547)) (lf 12550856883) (lf 999917328870719638) (lf 9445872510601273245884)) (node (lf 121508719763613) (lf 33539064438813) (lf 1603336999258325028) (lf 3178821)) (node (lf 125906229436549) (lf 1581121) (lf 130307900350637) (lf 1638407))) (node (node (node (lf 95117487743109) (lf 102266661453876) (lf 95117487743109) (lf 95117487743109)) (lf 11879702695) (lf 15906480325) (lf 16980549845)) (node (node (lf 7822230220957683957892) (lf 1638479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1098981675319574676) (lf 16846151899) (lf 9445881521099197104318)) (node (lf 14966579351) (lf 139101174472891) (lf 1612349146651181126) (lf 3424613)) (node (lf 127005875314855) (lf 1153027620231053472) (lf 1957999) (lf 11275534376)))) (node (node (node (node (lf 1597573) (lf 98966515908636) (lf 1597573) (lf 1597573)) (lf 1044931881915957384) (lf 125908377247941) (lf 9372026984762097385646)) (node (node (lf 1695903) (lf 13893025846) (lf 1695903) (lf 1695903)) (lf 97318524526761) (lf 132505178579089) (lf 17114833147)) (node (node (lf 720660063086346376) (lf 17046683727) (lf 720660063086346376) (lf 720660063086346376)) (lf 532535) (lf 8523604059) (lf 3178765)) (node (lf 12013854883) (lf 1564735) (lf 132506789388457) (lf 3187075))) (node (node (node (lf 13221666949) (lf 105564391079976) (lf 13221666949) (lf 13221666949)) (lf 1053944579064422562) (lf 1044949476249747652) (lf 9445818464107210014928)) (node (node (lf 10134659219) (lf 131953878499386) (lf 10134659219) (lf 10134659219)) (lf 7084346957107568115856) (lf 121510330785941) (lf 139105067180253)) (node (node (lf 120409073868947) (lf 139653278580836) (lf 120409073868947) (lf 120409073868947)) (lf 9224227824150620029082) (lf 7181475939) (lf 3424565)) (node (lf 99517413499043) (lf 140200686117023) (lf 62129722712165) (lf 10470088732))) (node (node (node (lf 92919001391241) (lf 105564659515436) (lf 92919001391241) (lf 92919001391241)) (lf 103915460010125) (lf 1794243) (lf 2056439)) (node (node (lf 117108525703317) (lf 1695939) (lf 117108525703317) (lf 117108525703317)) (lf 12550824083) (lf 9076798001593970114710) (lf 1720444884832075838)) (node (lf 8117414157133615939724) (lf 35738221977629) (lf 130307766132933) (lf 3293511)) (node (lf 8412526037914533249156) (lf 106115691421857) (lf 132507057823917) (lf 1736711))) (node (node (node (lf 95118293049477) (lf 13423247412) (lf 95118293049477) (lf 95118293049477)) (lf 12819226795) (lf 15906480269) (lf 16443416757)) (node (node (lf 100615582834835) (lf 15302459492) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 9224371956933029675162) (lf 141304359002305)) (node (lf 4362346525) (lf 103916399599773) (lf 131407277777095) (lf 3408231)) (node (lf 127005875364007) (lf 581699) (lf 62129856897071) (lf 12483493946)))) (node (node (node (node (lf 1597587) (lf 13423050780) (lf 1597587) (lf 1597587)) (lf 32438613270563) (lf 8412670172895966150788) (lf 1657386792662171728)) (node (node (lf 5435957261) (lf 126456051843126) (lf 5435957261) (lf 5435957261)) (lf 132503030849705) (lf 1080978823360118928) (lf 17114816747)) (node (node (lf 87971199090824) (lf 15436775526) (lf 87971199090824) (lf 87971199090824)) (lf 434217) (lf 140202699612319) (lf 3293455)) (node (lf 8338730055520019054755) (lf 69823350956063) (lf 1080992019110232232) (lf 3416479))) (node (node (node (lf 188423) (lf 11274936360) (lf 188423) (lf 188423)) (lf 33538393350181) (lf 1044949476249747592) (lf 9445818464106941382832)) (node (node (lf 12013723795) (lf 13423345728) (lf 12013723795) (lf 12013723795)) (lf 3959857203) (lf 990909030104334484) (lf 141304224522429)) (node (node (lf 981886983952621714) (lf 138554572243056) (lf 981886983952621714) (lf 981886983952621714)) (lf 1548349) (lf 15369789603) (lf 3359035)) (node (lf 95119098552453) (lf 140200551866543) (lf 62129722662957) (lf 12080021511))) (node (node (node (lf 6198790635083801870468) (lf 14228488236) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8707709976289488486564) (lf 1679437) (lf 2056419)) (node (node (lf 99516339626117) (lf 1753283) (lf 99516339626117) (lf 99516339626117)) (lf 11363464594523139899412) (lf 6376087579) (lf 141304358887647)) (node (lf 10805829787) (lf 68723839311901) (lf 130307497435301) (lf 3457357)) (node (lf 56628540203047) (lf 106115557105825) (lf 139104127590605) (lf 15301927012))) (node (node (node (lf 918828891648401540) (lf 14362771508) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040583343) (lf 778319) (lf 17114783927)) (node (node (lf 118209782161559) (lf 17047289982) (lf 118209782161559) (lf 118209782161559)) (lf 105015642841239) (lf 8389369933) (lf 141304291885248)) (node (lf 88521223381137) (lf 106115557138589) (lf 9076870068535266394278) (lf 3244399)) (node (lf 8486322024707295297670) (lf 1630403) (lf 132507192090855) (lf 1638552)))) (node (node (node (node (lf 4630814725) (lf 126454307012636) (lf 4630814725) (lf 4630814725)) (lf 129204227498147) (lf 7896134315035445444742) (lf 132507192107217)) (node (node (lf 14026940557) (lf 105565599039546) (lf 14026940557) (lf 14026940557)) (lf 132503030833321) (lf 14430150867) (lf 16846119099)) (node (node (lf 50031738724379) (lf 15302574180) (lf 50031738724379) (lf 50031738724379)) (lf 94905178124558541550665754) (lf 1144036915261587614) (lf 3211559)) (node (lf 29140078370853) (lf 106115691405495) (lf 16846266603) (lf 3539325))) (node (node (node (lf 1237127) (lf 125355600674856) (lf 1237127) (lf 1237127)) (lf 97318390292645) (lf 876623) (lf 811091)) (node (node (lf 86321931657363) (lf 14362869824) (lf 86321931657363) (lf 86321931657363)) (lf 12282405043) (lf 1098999269653250196) (lf 9445872513900345131196)) (node (lf 88521223397525) (lf 68723839311931) (lf 8634112179769926238370) (lf 3350935)) (node (lf 125905424130181) (lf 7084410014100092207262) (lf 132507057873125) (lf 12886007872))) (node (node (node (lf 24740957888517) (lf 131952938975276) (lf 24740957888517) (lf 24740957888517)) (lf 1433647) (lf 14832771277) (lf 1859763)) (node (node (lf 6641530511650192507012) (lf 16107724912) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 134702859460773) (lf 14832853203) (lf 140203773386943)) (node (lf 10671579287) (lf 68723570745373) (lf 9003056068993060733092) (lf 3490145)) (node (lf 100616656707747) (lf 869299194305052832) (lf 9298240007368016167116) (lf 16912449543))) (node (node (node (lf 647215) (lf 138550545711156) (lf 647215) (lf 647215)) (lf 62126769446959) (lf 1827023) (lf 2056315)) (node (node (lf 6715326495144419672198) (lf 1753295) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1107989974220161190) (lf 121510733455517) (lf 3195139)) (node (lf 864779649745649808) (lf 139101174472861) (lf 9076870067985174806694) (lf 3408241)) (node (lf 128104447402149) (lf 55530505150469) (lf 132507192058031) (lf 1753240))))) (node (node (node (node (node (lf 1106053) (lf 17046896766) (lf 1106053) (lf 1106053)) (lf 792726454291169416) (lf 125908377215173) (lf 9372026984762366017742)) (node (node (lf 1302663) (lf 13087719478) (lf 1302663) (lf 1302663)) (lf 62126769446953) (lf 62127843418129) (lf 8523833451)) (node (node (lf 88520954929289) (lf 16107823216) (lf 88520954929289) (lf 88520954929289)) (lf 3691421737) (lf 995415378645057692) (lf 3449251)) (node (lf 12013838499) (lf 7084401006900703232156) (lf 132506789404841) (lf 3424627))) (node (node (node (lf 11074117765) (lf 98967321215016) (lf 11074117765) (lf 11074117765)) (lf 1053937981860438178) (lf 110514274869385) (lf 141303419347177)) (node (node (lf 14027202705) (lf 14362820666) (lf 14027202705) (lf 14027202705)) (lf 132504104607913) (lf 14698569875) (lf 1711436586065559612)) (node (node (lf 120409073885339) (lf 126459138850916) (lf 120409073885339) (lf 120409073885339)) (lf 138001528610971) (lf 1585318752055590944) (lf 3522861)) (node (lf 95119098552483) (lf 106115691372703) (lf 15772442795) (lf 3473791))) (node (node (node (lf 92919001325701) (lf 98967589650476) (lf 92919001325701) (lf 92919001325701)) (lf 130303739125901) (lf 1925325) (lf 2007267)) (node (node (lf 117110136283283) (lf 139650862661696) (lf 117110136283283) (lf 117110136283283)) (lf 12282388643) (lf 1108007568553951382) (lf 2089087)) (node (lf 6936696433977169445004) (lf 68723570860077) (lf 1603340847750348836) (lf 3227973)) (node (lf 6641602578041397330052) (lf 4362592305) (lf 139104127639725) (lf 1638535))) (node (node (node (lf 95118293082253) (lf 105565196386356) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 13758931085) (lf 16980549813)) (node (node (lf 7822230220957885309060) (lf 1695944) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1098977826827436180) (lf 14967070875) (lf 9445881518900173848766)) (node (lf 14966841503) (lf 103916399665325) (lf 1612349146651181094) (lf 3457381)) (node (lf 100617059360931) (lf 1153027620096835744) (lf 62129856929895) (lf 11543969836)))) (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (lf 1044931881915941000) (lf 125908377182341) (lf 9372022478413690945710)) (node (node (lf 1695919) (lf 14228570166) (lf 1695919) (lf 1695919)) (lf 106114751783085) (lf 132505178546321) (lf 16980599019)) (node (node (lf 87971199107220) (lf 17047347326) (lf 87971199107220) (lf 87971199107220)) (lf 450601) (lf 8523603999) (lf 3162383)) (node (lf 15235080355) (lf 69823350956091) (lf 128108474212521) (lf 3219847))) (node (node (node (lf 13221798021) (lf 11274838056) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 936859236700815496) (lf 9445818464107210014896)) (node (node (lf 10403094675) (lf 138550948364346) (lf 10403094675) (lf 10403094675)) (lf 8855234388183685070992) (lf 117112149942421) (lf 139105067180221)) (node (node (lf 837756402579759250) (lf 131956831289446) (lf 837756402579759250) (lf 837756402579759250)) (lf 9224227824150619963546) (lf 6778806307) (lf 3473717)) (node (lf 125905692565667) (lf 105015911309487) (lf 68726792478821) (lf 11274616839))) (node (node (node (lf 110511187435657) (lf 13087637548) (lf 110511187435657) (lf 110511187435657)) (lf 130304812884133) (lf 1925315) (lf 2023651)) (node (node (lf 99516071190661) (lf 1736771) (lf 99516071190661) (lf 99516071190661)) (lf 6863008549520194945170) (lf 1794139) (lf 1720444884831944766)) (node (lf 8117414155484147122316) (lf 68723839311925) (lf 130307766132901) (lf 3342663)) (node (lf 8412526040113556504708) (lf 141300197744829) (lf 139104396091597) (lf 1736839))) (node (node (node (lf 112711552966797) (lf 12080242740) (lf 112711552966797) (lf 112711552966797)) (lf 16040452267) (lf 8707854109071898083468) (lf 1135041811574325428)) (node (node (lf 118207768879251) (lf 15436677222) (lf 118207768879251) (lf 118207768879251)) (lf 4228309031) (lf 1810525) (lf 141304358904001)) (node (lf 88521357631641) (lf 139100906021037) (lf 128108608413863) (lf 3424615)) (node (lf 6715398561535624495238) (lf 680003) (lf 69826572574767) (lf 12886147136)))) (node (node (node (node (lf 1597603) (lf 13892812828) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 1630279) (lf 1657386792662171696)) (node (node (lf 9731940489) (lf 131953610063926) (lf 9731940489) (lf 9731940489)) (lf 132504104607919) (lf 1728595) (lf 17114816731)) (node (node (lf 1269787) (lf 16107864176) (lf 1269787) (lf 1269787)) (lf 532521) (lf 140202699579551) (lf 3326223)) (node (lf 1351717) (lf 69823216705591) (lf 1080992018976014504) (lf 3441021))) (node (node (node (lf 319495) (lf 13892911144) (lf 319495) (lf 319495)) (lf 59927477723173) (lf 1044949476249731208) (lf 9445818463007429755056)) (node (node (lf 14161240211) (lf 12885549120) (lf 14161240211) (lf 14161240211)) (lf 3959873587) (lf 1098999269653364884) (lf 139104664527037)) (node (lf 1286173) (lf 35738222026805) (lf 15772475619) (lf 3391803)) (node (lf 125905692598437) (lf 140200551866527) (lf 68727060930605) (lf 12080701492))) (node (node (node (lf 7379382255801213173892) (lf 14362705964) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709976289488486540) (lf 5167947789) (lf 2056403)) (node (node (lf 117108525670533) (lf 15302418532) (lf 117108525670533) (lf 117108525670533)) (lf 103915996995749) (lf 6107586587) (lf 141304358756543)) (node (lf 10805829783) (lf 33538661785629) (lf 9003074085041039229124) (lf 3342675)) (node (lf 88858040197222780681601030) (lf 141300197728433) (lf 139104127590573) (lf 15435874311))) (node (node (node (lf 918828892453707908) (lf 125356405981236) (lf 918828892453707908) (lf 918828892453707908)) (lf 8781505959783715651750) (lf 909391) (lf 16577781975)) (node (node (lf 100615985488019) (lf 1736783) (lf 100615985488019) (lf 100615985488019)) (lf 100617327796375) (lf 8389369885) (lf 141304291786944)) (node (lf 106113677893785) (lf 139101174472885) (lf 8781695141208057757862) (lf 3309935)) (node (lf 1384489) (lf 1728707) (lf 140203907735787) (lf 1245263)))) (node (node (node (node (lf 9463472261) (lf 131951865233436) (lf 9463472261) (lf 9463472261)) (lf 129205167038635) (lf 8486430125394151096454) (lf 132507192107185)) (node (node (lf 10805715081) (lf 13087752250) (lf 10805715081) (lf 10805715081)) (lf 106114751766673) (lf 14698586323) (lf 9372081034554964132026)) (node (node (lf 87421711769747) (lf 15436791910) (lf 87421711769747) (lf 87421711769747)) (lf 94905178115550791936065562) (lf 778333) (lf 3227943)) (node (lf 55528357437477) (lf 106115691405487) (lf 15906726059) (lf 3359103))) (node (node (node (lf 1368199) (lf 126455112319016) (lf 1368199) (lf 1368199)) (lf 130304007577771) (lf 12175328519692063703106) (lf 811059)) (node (node (lf 99516071190675) (lf 125357211287616) (lf 99516071190675) (lf 99516071190675)) (lf 12550840499) (lf 118211661586583) (lf 9445872513900345000124)) (node (lf 121506840682651) (lf 33539064504365) (lf 1876069) (lf 3408193)) (node (lf 99517413499013) (lf 9371810785588751483038) (lf 139104396091627) (lf 1597447))) (node (node (node (lf 42334217805837) (lf 138550008840236) (lf 42334217805837) (lf 42334217805837)) (lf 7449468971) (lf 15906513101) (lf 1728691)) (node (node (lf 7822122132367603810436) (lf 16912449603) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 134702859460757) (lf 16846135515) (lf 9445881521099734106334)) (node (lf 12819095707) (lf 106115557187765) (lf 9003074083391570215076) (lf 3514795)) (node (lf 127004935774371) (lf 1153027620231151792) (lf 8855504637150434525356) (lf 16912539772))) (node (node (node (lf 9961593105864873607174) (lf 139650057355316) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416605737) (lf 1958095) (lf 8523849851)) (node (node (lf 7895918115861830975622) (lf 15301640271) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1107989974220161174) (lf 139103053717709) (lf 3227907)) (node (lf 1335331) (lf 103915996946589) (lf 132506789404901) (lf 3441009)) (node (lf 97318121824393) (lf 1459208065340948484) (lf 140203907735727) (lf 15302066276))))) (node (node (node (node (node (lf 1204357) (lf 92369446043676) (lf 1204357) (lf 1204357)) (lf 1044931881915957412) (lf 117111478853765) (lf 8855513644349823500462)) (node (node (lf 1433735) (lf 13423263798) (lf 1433735) (lf 1433735)) (lf 62126769446929) (lf 7583965201) (lf 8523833435)) (node (node (lf 88520954912905) (lf 16912449615) (lf 88520954912905) (lf 88520954912905)) (lf 450613) (lf 1135028616763637916) (lf 3547567)) (node (lf 15235063971) (lf 9298023808194401632412) (lf 128108608430249) (lf 3252619))) (node (node (node (lf 13221601413) (lf 100066832859176) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430763) (lf 128107132035271) (lf 132507057856689)) (node (node (lf 7674638256168252833928) (lf 125356808634426) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 8043744303020015894674) (lf 14020088513050138345532)) (node (node (lf 102815008776339) (lf 131956697071716) (lf 102815008776339) (lf 102815008776339)) (lf 7010609527555859234970) (lf 1859683) (lf 3178801)) (node (lf 99517145063587) (lf 140200686117047) (lf 9224444023324234498218) (lf 1245191))) (node (node (node (lf 110511187370117) (lf 100067101294636) (lf 110511187370117) (lf 110511187370117)) (lf 130304007577765) (lf 1794255) (lf 2007251)) (node (node (lf 86321931657349) (lf 1638595) (lf 86321931657349) (lf 86321931657349)) (lf 12282388627) (lf 1108003719927611542) (lf 69826438225983)) (node (lf 8117288054694580748428) (lf 68723570860061) (lf 130307497681061) (lf 3293509)) (node (lf 8412526040113757855906) (lf 11806208975238779502624) (lf 139104396091621) (lf 1105999))) (node (node (node (lf 112710479126669) (lf 12080144436) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 15906611405) (lf 16443547861)) (node (node (lf 1237015) (lf 1736904) (lf 1237015) (lf 1237015)) (lf 9002857884217955877012) (lf 14698569883) (lf 9408965512754617893054)) (node (lf 2214846493) (lf 103916399665309) (lf 1612345298024710182) (lf 3539301)) (node (lf 127005338427555) (lf 1597507) (lf 69826572574827) (lf 12080840756)))) (node (node (node (node (lf 1335431) (lf 105563585773596) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 7822338331541218279556) (lf 1974385)) (node (node (lf 927837191354318982) (lf 14362787894) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849709) (lf 1080978823360118984) (lf 16980599003)) (node (node (lf 84122707067016) (lf 1753300) (lf 84122707067016) (lf 84122707067016)) (lf 4362510377) (lf 140202699612375) (lf 3211535)) (node (lf 12013887651) (lf 69823350956087) (lf 132506789159081) (lf 3375485))) (node (node (node (lf 7231862348606289805445) (lf 13087604776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26941055131685) (lf 8560226109437932765320) (lf 8892402629997261095088)) (node (node (lf 12013707411) (lf 139650460008506) (lf 12013707411) (lf 12013707411)) (lf 8855301943827497287824) (lf 121510330671253) (lf 141304224653533)) (node (node (lf 981871590655615122) (lf 138553901154406) (lf 981871590655615122) (lf 981871590655615122)) (lf 9224218816401005428890) (lf 15504023779) (lf 3522869)) (node (lf 125906229436579) (lf 105015911309471) (lf 59930565189677) (lf 11275395112))) (node (node (node (lf 110512261177481) (lf 13423181868) (lf 110512261177481) (lf 110512261177481)) (lf 130303739076749) (lf 1925339) (lf 2023635)) (node (node (lf 117108257235077) (lf 1736899) (lf 117108257235077) (lf 117108257235077)) (lf 1482805) (lf 6241869907) (lf 1720444884026638398)) (node (lf 8117414157133615890572) (lf 35738221912093) (lf 134705812644005) (lf 3195211)) (node (lf 8412526040113757855876) (lf 141300197744817) (lf 139104396091565) (lf 1753095))) (node (node (node (lf 774704907479523460) (lf 13893009460) (lf 774704907479523460) (lf 774704907479523460)) (lf 12819226791) (lf 663631) (lf 17114783975)) (node (node (lf 100615985504407) (lf 16107765872) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579116744491030) (lf 8389369947) (lf 141304224686273)) (node (lf 106113677910173) (lf 139100906021021) (lf 131407143297191) (lf 3457383)) (node (lf 8486285992611741450374) (lf 811075) (lf 110620845065368920025317422) (lf 1245251)))) (node (node (node (node (lf 873787397950718084) (lf 14228357148) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082665643) (lf 1468216364241534982) (lf 1657386792661942320)) (node (node (lf 10805715085) (lf 138550679928886) (lf 10805715085) (lf 10805715085)) (lf 106114751766697) (lf 6107586579) (lf 17114816699)) (node (node (lf 32437673631771) (lf 16913170556) (lf 32437673631771) (lf 32437673631771)) (lf 1531963) (lf 1004422578034032798) (lf 3227927)) (node (lf 55528088969251) (lf 69823216705583) (lf 16040960235) (lf 3473789))) (node (node (node (lf 581639) (lf 14228455464) (lf 581639) (lf 581639)) (lf 90673421238059478307651620) (lf 647245) (lf 1007715)) (node (node (lf 7748434236364146507923) (lf 13893107776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959840803) (lf 1098995421161226388) (lf 139104127525053)) (node (lf 85837127663781805736280084) (lf 35738222026797) (lf 15504007331) (lf 3440955)) (node (lf 99517145063557) (lf 140200551833775) (lf 68726792429613) (lf 12214919222))) (node (node (node (lf 7379454313395251101828) (lf 125355869110316) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707709974640019669132) (lf 100344827939109294114897932) (lf 2056371)) (node (node (lf 117110136348821) (lf 15435874371) (lf 117110136348821) (lf 117110136348821)) (lf 103915996995733) (lf 104576584825608357357961242) (lf 140204578824383)) (node (lf 12819112095) (lf 68723570810925) (lf 9003074085041039229092) (lf 3359067)) (node (lf 88859811084653856798556166) (lf 141300197728417) (lf 130307497500845) (lf 15436144742))) (node (node (node (lf 647185) (lf 126455917625396) (lf 647185) (lf 647185)) (lf 1450033) (lf 1712335) (lf 16577781943)) (node (node (lf 118209782145171) (lf 1736911) (lf 118209782145171) (lf 118209782145171)) (lf 105015642742935) (lf 68725718491165) (lf 141304157569216)) (node (lf 106113677893777) (lf 106115557073053) (lf 9076843046387410583718) (lf 3342703)) (node (lf 97318121824421) (lf 1859779) (lf 132507192090799) (lf 1695896)))) (node (node (node (node (lf 10000343173) (lf 138548935098396) (lf 10000343173) (lf 10000343173)) (lf 129205167055019) (lf 8486466157489704943750) (lf 141303419363561)) (node (node (lf 11879456905) (lf 13423296570) (lf 11879456905) (lf 11879456905)) (lf 132504104607917) (lf 14295916691) (lf 2072701)) (node (node (lf 102815008792731) (lf 16107880560) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559979) (lf 778321) (lf 3309863)) (node (lf 55528894308389) (lf 106115691405471) (lf 16040943843) (lf 3383707))) (node (node (node (lf 1630343) (lf 131952670539816) (lf 1630343) (lf 1630343)) (lf 95119232770189) (lf 1695949) (lf 1666398938913718322)) (node (node (lf 117108257235091) (lf 126456722931776) (lf 117108257235091) (lf 117108257235091)) (lf 12148170915) (lf 122609976533143) (lf 9445872513899808129212)) (node (lf 121506572230805) (lf 33539064504349) (lf 1603340847750594628) (lf 3522881)) (node (lf 125906229502117) (lf 9371810785588483047582) (lf 132507057873069) (lf 1105987))) (node (node (node (lf 9887797112474236461060) (lf 139649520484396) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4228243495) (lf 14027432077) (lf 9224480056518695862450)) (node (node (lf 7822230220957885309074) (lf 16913031292) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 846776247694688404) (lf 14832853147) (lf 9445881521099734106302)) (node (lf 14966579355) (lf 106115557187757) (lf 9003074085041038983332) (lf 3375461)) (node (lf 100617059377319) (lf 1153027620231151776) (lf 9298240007368015970476) (lf 17046757502))) (node (node (node (lf 1302673) (lf 102266795671606) (lf 1302673) (lf 1302673)) (lf 62125695672361) (lf 1712209) (lf 8389615723)) (node (node (lf 7896026205551422750854) (lf 15302516836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1107986125593821334) (lf 121510330736797) (lf 3252619)) (node (lf 2617548835) (lf 139100905971885) (lf 128108608659657) (lf 3457393)) (node (lf 97318121808009) (lf 117111747322053) (lf 140203773485287) (lf 15436284006))))) (node (node (node (node (node (lf 1335429) (lf 94568469331996) (lf 1335429) (lf 1335429)) (lf 1044928033423917192) (lf 125907571875973) (lf 9372026984762365821102)) (node (node (lf 1433759) (lf 12214460470) (lf 1433759) (lf 1433759)) (lf 91880723694654925561987088) (lf 132505178579145) (lf 8523833403)) (node (node (lf 720660063086346376) (lf 16913129596) (lf 720660063086346376) (lf 720660063086346376)) (lf 4362526761) (lf 1826911) (lf 3383707)) (node (lf 11476983971) (lf 9298010295745849426076) (lf 132506789388489) (lf 3449251))) (node (node (node (lf 11074183301) (lf 102265856147496) (lf 11074183301) (lf 11074183301)) (lf 1053944578930204834) (lf 128107132035269) (lf 141303419314353)) (node (node (lf 1812127763) (lf 126456320278586) (lf 1812127763) (lf 1812127763)) (lf 132504104607889) (lf 121510330785989) (lf 1711436585126035516)) (node (node (lf 120407194820755) (lf 138553766936676) (lf 120407194820755) (lf 120407194820755)) (lf 9224227824150620029098) (lf 6913040483) (lf 3326257)) (node (lf 125905424130211) (lf 140200686117039) (lf 1941613) (lf 1245319))) (node (node (node (lf 110512261111941) (lf 102266124582956) (lf 110512261111941) (lf 110512261111941)) (lf 130304812916909) (lf 1925327) (lf 2007219)) (node (node (lf 99516339658901) (lf 1597519) (lf 99516339658901) (lf 99516339658901)) (lf 12550824099) (lf 1108007568553853078) (lf 1720444884832075870)) (node (lf 8117414157133615939732) (lf 35738221977645) (lf 125909316706469) (lf 3227975)) (node (lf 8412490009117514285188) (lf 106115691421873) (lf 132507057823949) (lf 1695879))) (node (node (node (lf 112711552868493) (lf 13087703092) (lf 112711552868493) (lf 112711552868493)) (lf 11745452199) (lf 14832738445) (lf 16443547829)) (node (node (lf 1252017190627065862) (lf 1753288) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 1098981675319459988) (lf 16846119067) (lf 141304359002353)) (node (lf 2214830097) (lf 139100906021045) (lf 1612349146650951718) (lf 3359079)) (node (lf 127005875298467) (lf 565315) (lf 69826572574823) (lf 12215058486)))) (node (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (lf 32438747504683) (lf 8412634141899923931268) (lf 62129856946257)) (node (node (lf 1187857) (lf 125356540198966) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 941365585509941392) (lf 16980598971)) (node (node (lf 87971199107208) (lf 15302557796) (lf 87971199107208) (lf 87971199107208)) (lf 532533) (lf 122610245099679) (lf 3244303)) (node (lf 15235113123) (lf 69823350956079) (lf 1080992019110461640) (lf 3391869))) (node (node (node (lf 1105927) (lf 13423149096) (lf 1105927) (lf 1105927)) (lf 24741897609229) (lf 1044945627757707400) (lf 9445818464107209818288)) (node (node (lf 10403111059) (lf 13087801408) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 1098999269653364932) (lf 141304224653501)) (node (node (lf 981886983952629915) (lf 139653412798566) (lf 981886983952629915) (lf 981886983952629915)) (lf 9224227823600260169882) (lf 15772459235) (lf 3359031)) (node (lf 99517413531813) (lf 140200551866551) (lf 68727060930661) (lf 11543830572))) (node (node (node (lf 110512261243017) (lf 13892943916) (lf 110512261243017) (lf 110512261243017)) (lf 6936768500368374268044) (lf 1053962173398220994) (lf 2023603)) (node (node (lf 117110136316053) (lf 1753155) (lf 117110136316053) (lf 117110136316053)) (lf 4094074917) (lf 6241869851) (lf 141304358985951)) (node (lf 6375596059) (lf 68723839311917) (lf 128108474179749) (lf 3244363)) (node (lf 1368103) (lf 141300197744801) (lf 132507057627309) (lf 1753223))) (node (node (node (lf 918820095555379332) (lf 14228553780) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452263) (lf 647239) (lf 17114783959)) (node (node (lf 118208171548823) (lf 16913072252) (lf 118208171548823) (lf 118208171548823)) (lf 105015642841255) (lf 68725718605853) (lf 141304291885296)) (node (lf 106113677910169) (lf 106115557138605) (lf 9076870068535266394310) (lf 3211631)) (node (lf 8486322024707362447494) (lf 1614019) (lf 110621361574202983892762670) (lf 1597592)))) (node (node (node (node (lf 4630618117) (lf 14362574876) (lf 4630618117) (lf 4630618117)) (lf 102815948431523) (lf 127008023060679) (lf 1657386792527724592)) (node (node (lf 11879456909) (lf 139650191573046) (lf 11879456909) (lf 11879456909)) (lf 97318390276241) (lf 1522266157645053970) (lf 16846250171)) (node (node (lf 32437539397651) (lf 17047388286) (lf 32437539397651) (lf 32437539397651)) (lf 94905178124558541550665770) (lf 1144036915530023070) (lf 3522845)) (node (lf 55528357404707) (lf 69823216705567) (lf 15906726115) (lf 3506557))) (node (node (node (lf 1122439) (lf 14362673192) (lf 1122439) (lf 1122439)) (lf 90673421238059478307602444) (lf 745551) (lf 1007667)) (node (node (lf 1220629) (lf 14228652096) (lf 1220629) (lf 1220629)) (lf 3959840787) (lf 9003002017000365523092) (lf 9445872513900345131228)) (node (lf 85837127663781805736230924) (lf 35738222026781) (lf 15772442787) (lf 3522875)) (node (lf 125906229469349) (lf 140200551833759) (lf 59930162339885) (lf 12483354682))) (node (node (node (lf 24740957921293) (lf 126455380754476) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488437388) (lf 14027432133) (lf 1859795)) (node (node (lf 117110136283269) (lf 15436636262) (lf 117110136283269) (lf 117110136283269)) (lf 103915996881045) (lf 14967087323) (lf 140204310388959)) (node (lf 14966595743) (lf 68723570810909) (lf 8707908163813707907236) (lf 3318163)) (node (lf 96218610196643) (lf 141300197630113) (lf 139104127393965) (lf 16107233392))) (node (node (node (lf 647199) (lf 131953475846196) (lf 647199) (lf 647199)) (lf 62125695688749) (lf 1695943) (lf 16577650871)) (node (node (lf 118209782210711) (lf 1753167) (lf 118209782210711) (lf 118209782210711)) (lf 855784546461073558) (lf 139103053766869) (lf 3162371)) (node (lf 106113677861009) (lf 139101174472877) (lf 9076870068535266164902) (lf 3375473)) (node (lf 92919941079177) (lf 1613893) (lf 140203907735783) (lf 1736856)))) (node (node (node (node (lf 11074084997) (lf 139648446742556) (lf 11074084997) (lf 11074084997)) (lf 129205167022243) (lf 114912455614661) (lf 132507192074417)) (node (node (lf 14026940553) (lf 13893058618) (lf 14026940553) (lf 14026940553)) (lf 132503030833297) (lf 14698602707) (lf 1711436586065690716)) (node (node (lf 102814874558611) (lf 16913186940) (lf 102814874558611) (lf 102814874558611)) (lf 105015911276699) (lf 778273) (lf 3440941)) (node (lf 55528894341157) (lf 140200686117051) (lf 16846282987) (lf 3408255))) (node (node (node (lf 84122371432581) (lf 138549740404776) (lf 84122371432581) (lf 84122371432581)) (lf 130303739125925) (lf 1679555) (lf 2023669)) (node (node (lf 99516339626131) (lf 131954281152576) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 1108007568553951430) (lf 9335178535360133824700)) (node (lf 121508719730843) (lf 68723570860085) (lf 1603340847750594596) (lf 3547567)) (node (lf 125905692565637) (lf 9371806279240076607646) (lf 139104127639781) (lf 1597575))) (node (node (node (lf 86321394720901) (lf 100067638165556) (lf 86321394720901) (lf 86321394720901)) (lf 11879702699) (lf 14832738501) (lf 16980549861)) (node (node (lf 7822230218758660702340) (lf 17047249022) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1098981675319574692) (lf 14967070931) (lf 9445881521099733975230)) (node (lf 12819095703) (lf 106115557187741) (lf 1892455) (lf 3391845)) (node (lf 127005338443943) (lf 9445602264933595480224) (lf 9298226494919463764140) (lf 10470227996))) (node (node (node (lf 1433745) (lf 105565330604086) (lf 1433745) (lf 1433745)) (lf 62126769446957) (lf 7583965261) (lf 8389615707)) (node (node (lf 88520954929301) (lf 15436734566) (lf 88520954929301) (lf 88520954929301)) (lf 1107989974220062870) (lf 139103053717661) (lf 3326211)) (node (lf 11208532131) (lf 139100905971869) (lf 128108608659625) (lf 3482023)) (node (lf 128104984289445) (lf 125907840344261) (lf 140203773485231) (lf 16107372656))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c52b4ae58f6e0232571c50709852b8633b865c95bf16841114add8346085c1274adb842e064256cc63f0c86077c2fc857095af0a9456ac04d04112b4e158833f05a12b4633d86ca959f018c0b8814c8def1e2437b80008e871e143a14acd809e0822565c66d0a6a1972564c6490c7e2b1e2e586b6958b1314263849f0a2d2b0e14a83da9583026c00e810500a52afe3408abd89e61a8a55dc49909692ae615d836305c92ade32684ae956b13dc27449a785fa0bec13689a695670bdc17d81f70c7e0b8a558c6970399272619f89c8955f19a425a865b05c92ab633482e31557196c25a44b986e20b72258c4b10c8a12e2554c7630a7d2a9e027842e9513199c5444aa58d422a8e4b38616954307644b64a9f82ea26c24e1c29b05160232392c2870e4a01ea3b1c9c30ec52a761b782de953716bc35049418d1225044784a998a4e158254bc373152b033c17049418d12250448b472b8e560b42549c0d505c12a460ae8130951f01ac12a4a8d84be0892545c1e105f12a260db82de950f06f41724a858af61552541c0f505f91d3e3a7843a9503149c29e4a7f81e21312534c0af14d129f62d8853e94f703c417d4a798afe155253bc2a30c6529d6081820293eb163431949418d12237c48589f50d16194c320894094e703c44e84a7183b20be2537c4090ab529b60e785649467194c3208a3294d7099c0c3822894d305640984a67880e156251fc52d0afe28fa532ca490372081c2aa855908c200842064a6381e20bf2173c52d0ce6105c2be857485bb0b7432382e694c314fc31a86a093e727cc35c845f13e9294627b8a50839b0b041cc8328838b071400381cc94bf02ac52ec4dd0259296e0bb82a107c129661ad82bb05bd295e0dc820694ab055c529c0a10119294624d84b6949f0dcc3ad4a4d86e61aea525c52d080615f42ac4a498cca06e42058558948f16ec3144a458be214cc2b74a4381da02324acc9590e61290624d84ae947f069c2aa42918522023251ec5b9147714bc2a94a39819a12d251bc045080a10ba4a0c941146528d61d286dc94670ff42574a31854e0a4c0464a2f89160232516c0a104ca0232515c0f1082e1312514c5270a7d289e2428616944b10742c28418944719ec350470385620cfc16887030d4128860ad812a943f1654303827104d60c9a4f9c6bd0d7616ec2e589f2943b0574271851694371a1c18b46378c6e1b2a50cc5fb052218c2501c26f04ca0822360c29514051af635e86410d81285e504808d023a0eb41944a09842a282250ac26d0411284e20185529423179c308475b8dd21d6a507c41709912836298855494171d3421d4a0987560c9a503c1b705c5281633882fa87670ec41d9808c9407068c1014a01842e0cb24ffc0c909fe19844fec499096526c61cd89b093f705444f3c329065a05544f349f9851202324fbc3af05f527d634589f38d1a113a4f8c79b0f1927be1d383a9011925ce104817f04151d9e4b9876693db0e6417d49eb83ba02324f4c34b1001279e134808c93cb0df44f1c1a905c927862e9855493ab198c0d489d493bf06bc14c820a93bb19c41db82fa93b7118422f86b693b3078410349d78cc627561be82de93a71a5419749d1882e19cc26249cf8cf616d435049cd817a272e24e84b493931a0435149c785f6271632483288e4308dc39086a093871dfc3ca49c18cca100c2ac49bf83b20b0c17e49bd83ae080a4ddc5270a8126e61d286710db926de00a89b587de0fc421749b3849e0944234806e93630e7404649af83ba26964d283a1135b193c17f49ab83b20b0c17b49a984c6269e0aa808c934b0e8417b49a3851e0774104471788ea11dc21847058e0a1c5a390c7950efe1c824d0c28f0119267e3bc875f8f221d7a4cec20b041205fc0e5499b834a0b7a4ccc39f0651265e15e82de932b10c421784570821260e33286570a62260c25a4993882e15d24c8c0c31301263e15f80bb05c1263614a81af0405262e4c58295053222fa4c5c849054621624c4c65f0ba61ae24c3c0bd021923364668014930b21a40db88e8930702f400a4981893a02d238fc71f0ec31e1c3b0489b91361edc00a497f819e04324bec6630cd224524bdc58b036e081a4bcc2a30c6125de0ae812c92eb033c32782e092e71e743bb497187261b2a2f1c5e90bc61c3603d843b0e1a1e2c3a6496f889a14124b6c2f905fa057c07d496b89fe1aea3adc6890d711d663ad875892d3126426249678f1e1de24b2c79b0eed258e15f80c305c11dae3c3876a8f371e743cd49618ed61e1c3d0495f8a0e1b1a4aec4ff0d7d1cb6382872c92b7126425f49598f3a1e324abc0bd093a12ca383c70709261e063c0863c92ab0a8c0b783e092a7035417247138cd2033c173470180f61c04389495180921fc24a7c18703e125362e481bd0aa91c0e38187929297095c129818104511cee39d878f8f221e3a4a4c4a30cb9251e2b1875d128b1e743b3472f8f3a1cba37ec005001e071a09ac137026a016408b81150df3000403d86f90f161c3237dc0010dfa1bea395c72b12871dfc3b1473d8e0a1cf24a0c4f709f6113a49fc00108761bec3c2874e8e530dcc35c47038e061ca249ec6810d411c9638587890e4924ee1b4832104a524e62c181e10411112e225801483a307442f48562926f239c4868935880612ba499c3010fc9) (q (ReplayFast.packedGroup 6 0x9bc3034b5f84ca18125aec5e70d912d6e0c2865c96b311f430b4b5782b6058c2744b5586ee173435e4b538a12142c3864b51909e21642e58b3780122cda5a7c0110efd2d3643686bd0d7616ec2e5868d1697004c00880090f112d26009801100121e2a5a3c2bd168b06a416f4b43857e02fc1704b3988fe1c3259bc01100261d5a583c79b0d912bce00980110f391f4600980110f051be600987d0841f083c37c4ae98ab21554230840c95cb01f41554ad78cda17f42b74a1786d2018c1274a0b8c82194c2594a098bfa14cc2d249e5852e0a2457249d3809202324e2c39906ba26d41ec828b138603b44cc49b5852a0f624ccc2c105ee0bec3248675064e085c0f6476f842e1dbc009494f8d3213a249ac4c1098619cc20d48df8cca14bc32e48dd85820ebc4e948d985920b1c22448d78096122c05248d38cca24d2468c243047e00b2466c46508c212da3edc6990fb60ca2464c65709690eb608e83ad0649231e16083af118b1a5419348af8d2a2662441c35d05160a6c41648678c9e2712425c6650ab520b64d8808d023a0c92407c2c706591fbe320865309691f76323865b096d15ce2b9864b0aed1f6e09484488faf23d410b821b00121f4600887a88f970fbc25b47c5842a085c1f4808c8f87094c12785bd0b92004c00481c88f7f1bac56b47bb86d2285a381c6810e051ebe04189b4802b1f5c00a47ad8fb61eea3cec7a70f391e463da87908f171ee43c547898f661e223d4c7cb11991e1e3e787868f0b1f543c247838f521e0a3bfc7d10efd1df63ee877c8edb1eb43b647578f5e1d5a3aac7c30ea91ef63468a088ea311dc4f245ef8cc617ba227c7c7089d1ce63e28750805f00bc39c43f1807a0fc21f2c7bd07c91d4e01d894e883b11dc20e441988ee106220dc47708350fa63e3875281cf11bc1f480e6889f1efc22740138026113a004c009089d0046008844e802b236400a47bb91ba00523cec7ef00291e4644180148f1722bc00a478990ce00523c3c8d100291e1646b80148f07203c00a477f91a600523bec8df00291db641680148eaf212c00a4755918a00523a9c8c900291d4646380148e731eec00a4449889200521f8c3f100290f961f2801487e70fcc00a443f887e00521f7c3ef00290fd61fa801480031ce400047278e721c9a03dc75700f51d163ab87448e931d5c3a4471b8f0a1c6a38ac7850e291d1e3c287468e7f1e2c505470b8f121c2a391c73f0e4518f63c3863c8e671e4439944558efe1152388c77f0ef91c3e3bf876c89ab1e7426a463d8f0618f226ac75509a90fae3a983ea88ab1d4422a407b8e2201ea385c70b00f51bfe387807a80031bfc0004135868204d256bcad7160d29962ae8af2943f00245324a178582285a21dc473087527ce1f789f293f711ec50f49b5811227ea4c1c3f5130526564da8994938f0b044e34ad7853a2ce255ac58d15ad28963368ae89413126c55a49e587e228924bdc2c1141117be15e89e4892f013c4bd41d38066074a0eac03303a90fae1f584968bdb11cc2f6441588e617ba1fdc3e707f5039e01a8414806300c4073494d8cce253256cc58315b12b7e1d78b36945b11ec5164a4b8cca292a52ac47914a929463308a5093ab0af44ea49638cd2258a206c3ef0819015601b805480a300dc0284053806e014a247c475091d124623a8490891b11d424640fb807203ea07ec03901f903e601c80f8929f099c4a741ef807607ba0f6c03b03d9181623d860483d700ec0f541f1807607c228bc4790a2d12961f984a4881f0fbc207460388f6180a303c47b0c0d182623d86088a730fd429c451588f2145228cc4790a3110761f8841c88330fc420c460b88f6182a20dc3f108352b061358ade94bf00dc560413d827a297a50ec47914392d061d286eb07c12cfe2f38b3d8a4e158a59dc673082e15ba553c417154d2ce63758b08966f19c434a86e4966b077c1394b338082080a598c21904a11cde3cc83190e7e1cda398c79d0e6126a605089a8965f14c40c84b2d8c7614fa595c0f505f51e0614b808c853f1e743c0428d853e0a340464b29842e0c9a3b7c697064d1d3610c8190887710ec2f6874d0f161dba593c67701ee0bea592c6550dbd2c8e26d84d70dbd2c86232846704a52bc657886df03ba195417c4b1f86221f8258ec0f109812b96572808d058200e401d82f695cb227c5724b1986d22c6258dc2c116331a5c10d8326962f06744924b13813a00b2588c6970b2a166c58986dc960f0d7c5888b068317062c58ac1890cb92c4e327832696231a541cf835f05261bac518811d064a0ca432782c715be1b72587c6eb0bee18aa1dfc07f00fa0efa263c5fd0db91306260864d098d2c3633d86a2865719cc20b84c6864b0cac32a832495ff136c26e832895e72bcc57f4b0b860a1f9a208c3ef08212c261ae8b07873e0f7a582c5810bee18c2581c0eb098527ae17d82f901da27aa580c1dd05f12bfe318863308ca16542274afd871217843644afb89b2135c25f4af988be1164214495f8bc2257a57bc3a30742023257ac30506222092579c3ef07e210a24d0c2a113412bc633886e10dbe11ec32a859f05f207843024aef876a0edc0464aed81e2043a371c04901491b8637186490dc1157623d84750c61155e2ae86430aad2bae2da85b312492ba60ef86010ae12b9e2c3855294af) (ReplayFast.packedGroup 6 0xe9c2fd86dc98e316bc5144c6f85d62d72499c9330fcd31861628af718c131b61bd82dc98c331840464c6b88f611e436d4c69811a27bc1f081570dbd319e2ca860a98cb179c3c689451679318e159839305d9318607982fa98bf013c1054c59809a082a629c15901f528ae29985f10af11b3658f8af501e220bc62c8c57106a12645eb8c091456130c20988051076141c62988410d9a20f4376883f0cf613cc1ab86a30f1a1e6c365838918be0bda629c49901e20e946298c5f85f6062432382c518021db2366c5071082179c36687a30e1e2a642b38839039e234c17b84d70746145a366c6c70d9a1a1c1c4882705820bea62ec7950e221e343cd85e7142214743634c5b8586079c17e4c598cee2bd262bc30f10513156085801d021d314e33b82fd05ee196c36984c2878719ec2f38a23179e1e341e18b0686033144414830110493146186830310fd313e0108410989b0b0c1f84c4b800a003c0e44abd840a0274103478184c61e02541c67b157926b61628a82902714b40dc81a707e215d21c8c81307210bde4d682f692f31bb44bc4a5383d619d40f648ad82a2294a2bbc6730b0a105c2bb481f915a0d1440f4c4984d209b40c84ba38d2619bc5d149978cce06b44cb4c4786820c62621c0131885311625180ab09d1310e0088009089e0b2c5c24b318b7a2cc2620c405155d30fe37583a507b519f6334837b12a516ae33e85ab0d41290e0e7820285ff0a841478af7011a03b417f49ab81d2261a44fc0b705a11ede521830f11321fa43db830510f91ede44f87b7114603c444e88a1009e26ac087817715ed2aa655489ce987b19b461e4a438622209a3a0c675148517ce2f989b88def1bdc3a083fa987b18041d386dc9357013c078810d130e26ac066889a987703b40874c398222054c0864c378af630d62968c338cbe154a4a6c57b129930c612b824f0b7a08a2611c175184530be2f88533167530b61518204985717c42998570984705b404642e78a5a0b9c5e08b3a93e7197c4f94a2f960a308c5174c298cbe1aea613c17307c52c8e1d2867107ba0f6c5928a2c81c7135c59180e30db5309620b8bd6942719945094c238bee19b436d81630db930863b18a22983f058407c4c1d857a0afc44d4b7396e61b2260dcb5d0bce2dca60cc0c90961305e3cd8b5c981305cc064810a946b193425a461f874a28c430f8a350dc219540b089dc964b054c0ab8b24954705d40b68af7181117ae55186a68bcb17ac2f2870c982b007401382069827166c1144a998bce2a62608c50712b5303e0678aac981b10ac1fb853c98170dbc5c54b25964a0bea604c9c307b52b1626284bf02c202a407c470b8196226a260c4c1098a2b1432d8163164d1c260d789d680bb1c2c384805c980f12642574b538bce2d74366868316a530164cf853c980714cc32e4c01819a12d4010810c97ff13dc25946858d0a1b1a59cc405147112162428b3897fb06745144bfb8b62184a5fcc68d09ee1aea3b3c7670ac1038e1d3860481bb037400280e297ef102c013855697eb0dcc5444bf3857a2a824f9c5c50d7227cc328855297e306ac0df844a97d30b8c55682bf057a2fa25f7c52d0ae92fb632d84b297d706dc16e4be988160fba5f3c87d0d0222525f2c63d0f251cee13f85b3078a1cec3504be384da09bc36e4bdf84ce2f7a594c2c716512f86164811f06512f7e0c3822285230a9414849ed858227b25eec15301f12f6e014840e976f1fbc22f8a0a94872bdc17c82fb03d2290a2d6c5ad176d2f6615c82fc97af19dc078896897ab0b0c16283ee9193199420185590c8623225e9c6c712ca18425e8c5ff0db92f3e5118bcd92ce184a5e5cbc30b6a2f264a187950d412f1e35089670c212f1614e836f07c52f0e2da8b6c978309bc0f54aa58b6609f45524bb586de2ed25dfc80906ea210a5dec80b01a21e425ddc0f5094227422f1c6170c26121423f85e29773128c15f865c929b14b44a64bb78a522db25dac3dd07c60a6c4f74bb38be61a4436d4bb18b022ebe33a853503ce15c254ec667037a2a725d6c3930d912eae2f286c897530f6459389c2940b0e945024ba786e20dbc4034ba5857e1e420cac52b03292e8e24f865c97430dcc52686bd0b9616ec3468b7c949b198c5264a0f8ce6283a5bdc3e316f60f725cfc5310ab52e7615c83a505f12e6e4838013001200443d646f991ea1be2579c68d0d161fd40048af29733197c2e286b6972f1a2c34687d0969f2e4c5a74b958fa2172c45f45cd8b9a175c5c84b938b8a17445c8c903002600240088014969f249447e85cb002600245a74b8f8d161a345a54b8d9086175c2e18b4a832b065429f4b8b85720b7a579c7f50d161a3457940bf817e03443ce4b8986e60dfc4064b8785720b8230ac46d08e618525c2c3f307ea19725c1c5d30cbe1afa5c0c687072a17ac3644b7d90662df25bfc1bb05b92df6004801300221db25a4c37716912dee1d18a3096f3179c36345a98b5214a429f4ae787fe2b9a5bbc3ff0afa154a5bac06712952dce4b2861296e31a2c2df86be8df3002437c4b6f8712178436e431b822e0c6a5a4c3e307ba0e8c4e147d1916a2d221c8c0090fa10e3e1c783910dfd2d2e4368b4a96db066c29f4b6b85f20bf40af8b69815203ea5b3c88900260024008879096cb267c3094b638d0e2d725b0c56f0aea))) (q (q (ReplayFast.packedGroup 6 0x2f9e2ea8012977b0d2c6104b5584c6220c1de4b0d901e004a547c217001a001c30e836916521dbc1928bb709fa01ac08e80c901aa12bc2308a8f04a6068c4e187eb105e0c343f24a018b5e150a4b7c3fd09fa12ba49dc40501a612d2462c6b908ca1aea399c44312dd1a8e27b84fb16cd18761b481230d32236450043218266222c4b1866901aa2c3419045f5873e231228dc5e716c90c8616e82df057a2ef202fccf500bd0c7e32a8c72847b102c3ee41218c62116c315405f80be0a741ec812100be0a742fa87b5111226c403181491276048c2e785bd16cd04862fa8cf1028e044c02f887d16aa2254090885f067e0ac45f3829d0f6a222467383d9112e0e2418c87310e661e343cf86a30a361b2a090c5f500be0a743da888919ce0f641df8ced0f6a22240a68147097201ac034815b047a06a41268b31011a1e4417082710242190c32085a516cd017e3da888900be339c44b405f8d86017a032c4991119017e67c85f519e205340498065028e017c15383e307b20efc091811f06420c8c18f8b670f2214dc67f885f15ea25cc311861d0b4933fe1708669111533f61c48ad099f7087c4074cf999e233e2390c5b503361c8267cc5f5029a33ec2318cf899f717d40a68071004a33e6258888a99ef16ec35e45f58bea222a673c6eb194e1efc0b68a30974b1d845144b31857a2e922fac5f510be33c427c8ce719ea33bc67b82bd057e1e443f382dd19c62cc4011810702b2050a67bccf10bea217c33482e099df19a4675c2bb05c108761cd821d064d2cc633482dd05c2258c15e81310f22008c0a14b0d85c2258c32d82bd0f22274e01584b48f7f0f8c1ee82a713dd1a8e3da888913922c343df887c8beb33d467785f5111633d467887b511122c2c57a82a307b23024088815f13a517d6675888b19ce13f437588970cf633d467884eb00fe0a4c2fa86a30f1a1cc45858af507b20e241cd887d111a0ac418c8c090222044c075804302861e4403881a3166117d62fa807f0f6a222419f835510fa211434b89b1043a0c9c2de86590b4933d60b987e699e708741924cf1911603243f34cef95ea0a8c1f14ced81aa222a675c89509fe222a407c697101d1efe3df889699d316e42aa4ce789fa13e45b3405f82ea017c0a64ce58b762d9a671c03705ba258c334801f08960af41704b0389422c0a670ccad05f2064413483ba99bf2e1422584490d3530f633685730ade194429a89b9187a07aa66ec1a903761eb256dc2c70a6a068c56d4cdb86d20ca265ec9411933198427b86b698fb0124083461f8ce2187a071c69301c51cee1a7873a98d3190c63e4be9801a2fa2592c671164904a6005812892bf11dc23d85728c2b19cc4af45e38c2a178a313cc6b18d1187e313861e81c711340714aa386ea2a8a2f2c4730bc91216236848498fb195c65e4c618cd231f25f9c00b18c11bde1f386f697d3003c5f94a578cca2fa23b7c2c70edd269e64d89a6943f295c50f48138afe204a550c00d15412afe1a28abe964b0edc59242e78afa0b9a5d0c6ed174104a634c812896670a5c5994a3b8cca28ea649c58b192531ce3758c72986f19c464c4a7f8cee29fa542c52d15092dde2968b7695cf171c5734b518b9a2d423d7c07d0f5d26b633b89ac985f16046174bbf8b8a30da5d3cba7177d2dc632f8b70817f031c05f45cd8b8617325c9c5bf172528263488a0896ab1bb45aa4ad78a662b5a59bc84f166d307615d8c1c8ea300f43a8441d807a107220dc03d0835336610a832699af032c0da82e281fb30e407e40558136015266ac21b0659334e20184b499a3170c35c47638ec61a9263dc15b02791f6e03e804901fa043a094c1290592003c002844d0fb631ec1964ccf83c219d45f74ccd85423162662c5d304ad314e1cc82c105f12cce0d88b32956319dc62949938b0a19d40f08417132615d4150828f1989264e0f085851562264a52bc58b14ad2ac632c864b03c216145584ccb87961ada51dc4030b1628ea5f7c57f17dd33262df86b8998f1dac3d08b62998b1964661499f8b6232dc4cf8a1092db326c4b64419807a1062661caf7164e0232029cabd00a6081a660c39905f132fe16081dd07560be265ec4af096600a405483f499770be465cc65b097d32de0cf85b114512b0e1bb8ac280830a84020820a996b20e44398303111d27c64f88b62996714d40ed857099630d9c4cd4aa1801e2a82657c369023e052a656c2fd02be0be2499c9330fd532ae40087e506961faa654c695075e1b72653c3e307b60e9c611472b8b62067c3958a288ecf1d9c3084ca5893a328c32d82e2994706940da83f2994312d425983f709d614f464fc7630d4d327625a84b308be103a64dc03900760bf264cc1dd076a0be264bc5af179231c264ac205003e0822550c2c31541320614b80410362082a538c2c314e131e60f082fc98a702bc6294ab198f20be4104804d15ed20b6160839906be0bec17c81dd03b2320414a82a1011a20b40ac8ab10445257e20b8b3b12be12fa649c047192306e41054c8f8cf616bc60d4c8d834a06d43be499b857a266a645c44d0a0532262d78bce990f11842084c85916e09fc4284c8386e22e1a610c5af184231c2640c35f18460f6263fc3d904e6308a63ec4b3095e030c1f74c7b84d2088a63cc0370076082263bc39907b531d62cd822298e7) (ReplayFast.packedGroup 6 0xc8e10b8369049a0034441824f02fe31fa0f7c2830cfa0da400680070c3a085c12683bd03de19ac21289a90646068c4998255023a315a191c1ef0645109610b8add04a6093c41485cf030a1092335c1ef050619f434e8369001a001c30e8217049a0ef459483250d2a04744998829104a21041c6860904a6093c2e7819303522ef2304c275051a33e20f7c1f306d2085c12682c718a206a412781ef0322190c16f41ef84c207ba180c5af19e90a0e1b4800d000e187410b824d00261dbc29b880f0d2e0474141825504a616940d48883051a098c180866b13f61822335c283042e0da400680070c3a004c407811d02762822180c21706d20034003861d0026203c08e824d0506094c146888304aa06a449985370ede19f41de8829084a0c04411428386d2093410b800d000e1874009880f023a24cc3358283198220a2141c24d042e0da400682830352093c441866b17cd0a0e1b4824d042e0034003861d0cd60ef4141819d86d2064c12788831176067443142838f0219ac2d38369001a001c30e876f071219f410b824d077a33044318301117a0a0c4fdc8c718a11f0e448889718e219ec60b875c8f0319ac00680070c3a004c2de8369049a085c407811d12661dbc45f883d11060e64127889303520c0c43b466b801a001c30e801306d2093410b880f023a24cc09c8501862620d2212c3c10d3a085c21281930352208c5478bbc884b0e2410b82c7049e0644624827503de231c67c43ab87560c344398c8f10f50eae491819d10e90c1e18381390276222a156c24f0322098415643018276330456d8300864704e441a413b95b6003410b813b0646285c1888323842e04e4163853503ce06440d4886e82770b1c10b853503ce06440d4867506d2231c56d800d000e187412683bd04a61f0c09d859306462eba09dc369001a001c30e8217058e14d40f3819103522b6c12687c304a619d4463867d0d3a04e41de866b0276105c2bc832393f61e0413882f88277109409d82c7042e14d40f38191035219d41b483ad0272093400680070c3a003c252865d1a020eac191808d029605c406f413b842e0034003861d06d22c8409d8b0c884b085c1b4867d0d3a04e400680070c3a14041b4800d000e187410b82c70a6a079c0c881a915b609343e182530cea0eb44638139001e05240a680df1a020eac191808d13f62ebc2bc82fd01e2040420c84250149340633a81e705f13306660800d0272001c007821706d20934441824f0352187433e869d0a02053406f89c519ff21bc182888a8a032c842804cc182722d560b987f69413085c126836904a60034003861d00261dbc5048b5498a331446604cf58a362ff262bc46502911e0634b86950c0d19f63c08313027219f40d188348cfb04e41b4800d000e187410b824d0cfa09523c0c78117cf04e445b478182720da400680070c3a085c126888304a619f66738914827309343c08adb17ce0b1c33e813918ae34141cc8cf18616217a676c31110f1330642f830710c5322643c8305112904e6163821706d22ca4192800d000e18743b7824d0cfa315c27e83690272053406487e498af09343c08adb06222f9a09cc1391415093600680070c3a0da4035824d0edd2b6e0ed8ada97cf003410b82c70cfa208c50b82c70cfa208c1b482170f02093c0bf830f10522bd433a8cc0951f231c1804a179106315a4fcc5e7191124ce0068add052e27e23c0c3690f022ca4320800d000e18743b784fd0ca628cc5474781849a285c499878106d20034003861d042e0ef4163867d17ce094c12787c30b4e064c68185f50ddd2f9e3c0800d042e093450b82c70cfa26a44418be7064633d437a4a178cc233b2499c24d06d2003456e82971352098c6788be68f0309341b4800d1a0e24cc5f3815b142e1e0456e4a17858e19f41268369001a085c50b8193049e220c6828c5710452c5e41e8b1710ed285e163867d049a0da4683893317ce0c8c67a815b001a001c30e8217077a285c2d382531106340467f883c9a030da400680070c3a085c12683bd058e19f42d38253110634044398839061a22ea680c369001a085c12685a704a6220c2d78d01107d285e1b48d071a06270c50b4d038712340c1d78d0d9a0a342e4148d0986122092682c3130622218a681cbbd153e340618988c0953f2a7c67fc877061a22fa54fc28310ea0c3445e42838506341250bc36907c524ce1b4800d000e187410b824d077a0b1c33e89a9142e094c12787c30b4e064c54f8cff07660ebc0b8893299ff2ef40aa83891a0605c404683ab19fe0c0443c4cff9a0a340467f4d078d1e25ae330896a9a072ef44008d031a0b230c186887a9a072ef43ff8d0185060c4443a42838cf62d7460d879f05061d7c63888ba977b208c41c883f107a210441d8bbd105133fe45f8307112533e641c883d1082323c41d43bd83560ef412a4cf5858e085c1b48327065a056c126800d000e18741468a170f8529be0d585d514dd2f9e10b800d000e18741b48149101e13f400943bd8b822f9a126c217001a001c30e8369058e01ac031801313620ecc29b880f0d2e056c3dd83bd189209c412685a4942f085c00680070c3a0da416381a315ba285c03580130a6e203c6248cf182b60232676c00d000e18741b4868f09fe1afc673c5d70b86004a3e1c2530b9e1f0a33ec1a90cf9)) (q (ReplayFast.packedGroup 6 0x10f228dc2f915620bda25cc17307b111ee0678b8688eb198c0638b868607126406784b4811723e4337808a855306b40e0827b893a0fca12ac0cb05b9093606384b88487061c0f5408181021fd209ec6691525022615c82e2810311ec23a813d1206093431682550112020445a82a3060620ca045c47708f2146a040c08b01020f0413d82a88113240c126813d08ea11ec3168629011211dc23c829d0de2090c28dc8f912b623d20ccc0e905f9022623d8475027a240c12686290dda1b9c45a808906260c241878833111221b43fa82b90cc60b7c170899b036a0662044c8b501160224184830f111221b43fa82b906ce0eec47c845b8cee29ea223c36705c1111633381bd15710a0e18482831111093648181fd049a20ca21ec0f109910c8e3348445087a258c4cd8322888b0cc41b789cf109d10f6334896305ba266c0da83e8875b06bc16e430781aa19a464143018c7e1ae2156c669170d0a360638c8284ab11dc12a428388ee1fd412ac8f517ae23e209ec13d03fb11dc23c830b11121fd458e88f8827b240c09e8833053211d423d81fd1206188c12a413d827a20ca13dc27b11c504f6481813d0c460ab213dc04f0e2d09060678a56827b240c23a847b027a22d415181fd849a18c209ec903027a07f447e85890aba07ec13d41fd888e10f429d85df08b609342ae81f503fa0c041208477011611ec32c82b9057a15bc0f842418cc60f04045808905be0b8c1b383bb061222240ec82fb01520fa406b88f483fb0a341848888833302ec1f4413d9206111c21e813d0bbe07f42a2819883fb111c21e85df03fa162423b847911f212fc32b8240847f16240db8c2c847719bc49b41fd8c9606662c4847708ea238c2148551048104f64818199027a08fc0fe8283111107f60fe823f116a0a3411d845a86031a243738c6a8477198c15c82e113360b7c17e802704750a3633b88f883fb08fc45a808b01121abc35986ab061e21b4141888905720a341dd82f905ee238c33b858d0aba0c040fe87168603081c171804f16d10a363388c6a85070c2445a423f88ea11ec146423b81520fa209ec0890d1e0a0c180886d0576198c196823b0dda293409e82e084770c0443682bb0476069411f430188ea11ec18788b5051b09344bc428386c20d9c22d88b4847f22d4347830f10da0aec331832d047606d41f480ab05c108ee33182de8333240c222808b088e083411d85cd16a22d3c112822317be06042d3823f10660a0c4af88ff03320c2c18888f5111221b43308b8a85071894311828283330cc41b08367116a21b45fe871f03310a0e4198313060e0d8445a423f849a11d423d8979116a0c3c4368663196108ee481808b088e10f411d82230bbe06040c7823e84f71c5c4714255855a20ca121c66f11f1066613d8199046908fe4718587047d0906471823f938223d211dc3011206095448385a7088a111c21e8217047e08ec12185c9048223f429382830aba146c375890b0cf623d41d6886d0c121e4c511869f06ae13ac146460988ee11d43b0853d07ee10a4471451b848208fc12a8217116a23d41d6845b861e21b21dec74307f50eb615d866907590a0e48182550602157c14143ad85ca030c191c0d707d10a0e3118241047608fc10b8307050631dc45a830f10da1fd416e80bb01960fa2141c241047e22243a98309060a22d4141886c86070c2c444430192060954223843d11fe0c042ef823f0476090418186230b060c1e419830b0626222463b88b48607085c23b808b08f6257c181883303d6294c160856f0c860b7c188886c8607257c3e38089010207841058889060a21b43fa82dd008602ec3e24301888e17242bd8bdf12bd0ab64718717009e1fd2146c391055a0a343fa42ad8292053408f80d307d10a362228447087a05cc279839084ab022c2238229044a06340c081870476090412a886d05be19a447a4283985a0b744c6858d0c46297c5e2425584aa0c444194255840a09362c688e283df198c4cd419d860a21b209dc27f027316c45b28cb681bf32b465f808c813b027409d8cc115b6342c04e813b19820da462881a905ba031c18387ea813b0da40068217049a0a0c16381ef075a0a340ce8389165219045a2867d06d2085c0f788c7001a093414183ad051a110c30183030646001c30e83bd126604e4180800d042e0da4003861d049a0ef40f788c7075a24cc141828d064604e42218603060606741c48b290ca20b1c007819304aa0ab4643846508b601fc04e80a1029a037c4cc80f1083a10ac682882e860309d434e8bbd0602244c186887310ea21ec2d784258a3628a21d5c90f0b5e244a180c8bb117a230c45f830110c50c8e1b4800d042e093414181ef075a0a340ce838916521924163824f02fe0be2146c28d0b9e094a0cec369049a085c0f783ad1266231c14184430cfa04e400680070c3a0ef43018303033a06a4127825504ea169c48989170cf6306c488419d8d3a0da40ce8bbd0646169c1298275075622ec45e88c3191e22fa1d5c9130b5e0c34439419d86d2064c58b824f04ea18241d5819c86471a7454f8bbc86070e6419141ef8506110c33e813906d20034003861d042e09341de82c703de220c2fa8add04a6093c2d385cf032606a4301832307120c0c44987c3111d0c0e41a8cb5060621dc43a887b0bce28a433d8b070eb9) (ReplayFast.packedGroup 6 0xfbc25a44c199f2042401d87b9121a03c465884c1137e1392685c41b09822432670c1d914e214c4670831d03211ee605d80e9021900ee084803b0f72342c08488b90cee03c4260841b1a2222da01dc10900760214084867701e232c426089bf0836013c0fe8d13930e03341f84d0b9a1622e2688c04f137e04344c380cd0f15343e330890c93b3078433a857f1026276201dc67500760214685c1e10cea03c426089ad173626fc51783f08277179c09d4d07809e100c2c5842e9a0700dc0864cf98cee24321ddc58d19f107f6187886e810b0c3c438403b807200ec041808511fa07f41dd4ae395c62de2680c09300e1282e0648a0a99f3122c21844c181e213025e2c2b90cea03c464784c1182a02ec272c0cb07e104265e28109117a139445c8c25116113965e288b6894b13942524cf5819e20d2673c499106d330e661887499a7323c41b4bc5862620dc1898109178a20ea661c869184a21c2084ccc3021220a468280cf116d330e084855f117232c633b80f10982323c0868cb10835330664788b88213140466185010abe33040848647191d330e0678c169787149c5e14cc1862620da65ac66306ce0b7a658c0451385329e4868c8f8cee03c4086810b013619aa505c66109fe0e0450586be821303c433b89690932106c26184b3096a135c211851702ae0422643c0f110e131fe34786610cb931be3328cd298d7196c62dc9c314fd0a5e0d1820305120a5c046434990e20d2440b4c5783ba080a628c1a5036a1ea2626c1a5036a1e1a621c0bb01961ea257bc0bb01961e1a3e5c3f30f9505c60248171020d05ae0b58af693cf23f44f382f6952b19a454a4a7b806e29ea61ec5cb169511de23b815b0285308e1fa82711439307e05d80cb17091d263a4871c97fb117c5fe4c1b80d21ea25f9c0c917e5305e18783131045305633a8c5a97fb2efc2e2840d00562a12223c663088d275e4eb81bb03522e1c05d87a8817302e4062878697e702e406287a897df19a417181b5193910f616284a101ea10f405a4be783c20ae429a81a519c12f863458c02952714d45494bdb803e00ac2164bcd8186035c5c24b6996d21b7a518c0f117ae30041f843238c8e19640f08a3106452f1641a849914e620ba5dec4fb16192ed61bb8988961b00240098b0c97531a4434980129473199451c49a5969207a44d24a5383c2294c5f789c305f92e6e0f082f69473102c51c4b0589162c125cac0ed13b92dee0f082fe898f1a442634b698a2602325b2c2a70c652d460f082ff04112d3e34a8be0837f102c0df884a969305dc0b7808c968b012c0874b2381e227b2590c6930a1a1b6a247c0a3091d2c5e075810c93c3197c0d989e0961b00443ce4b0782160444077804901192bde0b8808c95df13e42044add852224e256dc60114392b3e20284b4956313fc60c4aa38c52028c3154a9f8d26102230ec69506d21872549c1e70ae92a3e04686f1164d2a1e64d86f10cf9237e46f8408807f00fc0884a658096299253dc04b011929960b8811094bf2f343504a538086078417b82fd13e6305438b8106946315fc50f4a2f808631540868717004e080a4f4c9e90fd51876567861c943b15e43a88570942f160c2fb8572941317f4299857893f71ba434488fe869722dc1a58914905b20b401d8c5293ef16fc2ad49f38cb207842ba8c95138527be34888de93d715fc2968a490cba0c8e0f089c317dd0a0e141832293cf077404649e5881215621b6c36d065125be24c896e938b128432e49c3858a31324d8c0090022004c3c349a98012070a204c40b0812269e22789a18022004c1f749998a6219724c9c6eb082e17dc2c08c3c92f3122c532495f858227da4a9c405096124ce34a8932926f004c3aa493385821972485c8bf0b762e52483c5cb090e18a2481c039007a131247fcb23137123f601c803b05ed23e632b84a70ab523d660f84be81bf126446940818102037a04ec0810139238e0408992918702044d048b58102339a456c081194d1efe04087be9113020445642ff81020bfa441c081188520b6040882c90db02045f9484f8102330a419c081154520760408a2e89830204260461f8102187a407c08118451fd60408bb48f8f02044f9474181021d02148c08105211f160408ba88f8702045bd47bb81022d22004c0810011004604080108f0302044e1476f81022792009c08100251d0e04089c48e3f020457b4717810226a2378c08115dd0ece04083b28d5f02044f7467d810227aa335c081134d18960408a308c4702044f3461d81021eea2e4c08113610236040808c88f314b42e48a1288ef050c0a684dd026110f650e84c280a715fc02943e9895e00a42594391895e12cc4ed8bda80a714b44098a1f00a50e3e04f80a304110c8e48a881d09fa13e45cd428389fe13dc27d839083fb0b0417e408191ea1fd423b88f917ae222418480811169067638d838e810306740fe8081120e0dcc33181ef131e0fa4045c1b504a90206040808b1215020647a808111fa0a0c21e886c85071f1c0fe81b704821fd2040c8f9093219ec0408283116a07f423b8479087a21b4191878d128a1e6c25f86730cee23fc44485e718de2cf221ec8f909320c144448677087a1fd20fec1fd1065182613f85b3179d17360688069029515763338a868aa316cc35045458cd2254a21ec47708f2)))) (q (q (ReplayFast.packedGroup 6 0x29c215ac5a117bd084615a8211143532ae657806b19a911161e08801195611141a8834f06721f7c3f18d2b0fd135c6331837f1a35277e2c689de9adf21d420b88709adb1b0c6b5c3c118d9277e02789de9ad30ae422d4c7f8cee31fa4d3c3e9095e0ff44d348c9880610bc214809f00a2007c00e88c89acf195c29a8c609acb19ec54d46378d0e04542858637188d1dd63ba8d649aa3194c345868d1aa1359663f82c907e1358e0cf8aa88aa7171c2a94d618d3219726afc49d193933764b18cdd10b5357601284b098c30fa46304d5b85760d9409e4d5981ae030c00a4d5785ba0b7c15e80be955316d45544ce98a5e33a24fbc4030b1627044fb88c89aab1634148897292a703344a944638a5a15ec542855308c6354e01583ee9aa310242574d4f819a005201fc0cd007d34fe06080d30f3934ee35d85cb15e522d645a86be888b0ce41a787e9088a1f8a69ac04f00863272699c0d701861e7263cc0cb03820b8a01ac1b51a7500ce01a80330ac92ae648f80f11001168e33a8c78831f168c0c78538894b06bc55c40b381661292698c00900262e124f0c57f13c11d263a480e699c3069c6704d2d84fa34d25a8c67516a109ee334827a93d719944f54a538cea294a543c671150d2a9e2c28aa6964719dc5914a6f8cca29ba240c473090133861618ce09a4b192c69f4bef9936349247ec66917dd0e4633083908f8b23f43e242a98cca0aa2223c663088d28be0018a2e93d719d44f54a31893228c2529c57f14a52f363348bcc852f003414b4b7b8cea2dea4f9c64f13e51efe37587be81e70b140794c8186d632021ddc04d077533561b48cd486db1a3c1b643238c9e0c8a47cc64511f124ce33889328b9b0dec2e644798af611e2190c371064131f60bb8c7c94df14c45374c69807231a2590c6771a5928363338a0c8077197c01d4a938cde2c824afc67112bd131e33684c6941319b450444638cea2a4a0f7c37303dd0eb61b783ac804b118c012424384ce090a598c2b91661278629689e0984301241014bc78e121f92531c03901ee02321c6c67505f10a166998d31035109e633b8a62833b165c29c417d8bce16bc33d8a23184227e45e3878d050a09e423689450f362cfc364803302fa0e340ce49378022002449b43ed8bae2d9a1f3c3e707da14f266accd50d2e0042304c34f0c1106760ce81d29a9b276c208411b8b1a0a4462c81dd040903ce079811b016931662c6829118b202326a5c1d90409350e1e08d429a930c244484d4781de043a6a2c3091109350e5f38d089a8301240884bfb84fe2fea69fc6430ca214d466b8b849a7b169c5144d3b834a1eb269cc41314d9308e0d78c229a6f179c5e74d35833610962d8842493a706dc4e94b6d8a4e2db2545c675151506a60d481af034a06d43ab41a9904206ec0d4876c9a6734c447e82b905be0b7431f8641018e032c17d82f906520c9c0768187089204b2698c2b901d2263c31f82fa941b06b45064d2f90021fa465ac2bb196934b625080f5098534ae04e80be929709ac4a54d27836a069400a4d25995a0a441014d21857e1d5a384c2b90e11182e135860a9a2b198c1bf899b017d32960d281b50f3910f633b843c96b31dec5ac4bfd97322ff45df4c818b86086c1284c6d806e1fda611c0c718d92ffe06581c105b90aa620182a914952abe2018aaf05530aa425a49f7819a260a081c2bf01760b8a01dc52f13ed00de65c8c23190200ec08180371171040e65c8c230076320408188b8807700ec640887f060a218a1f5c66109362ffa000c00107d532066118cb900763454692803712070c24446456b896613963348ca4806f19a40678499096a12cc01b845f09ca050428284d7126a34a432782bb057a307c261838507e203bc59c817908362ccc2b58c8089cb19a424c84b505ba0b844b1899b036a193c48183ee84f7033c13d84e5093a2fba68acc23197200ec69283091a4d040e0678661093227fc25a84b309ee00dc68a89351a52193c15e8c1f0986240c1f78103036a2ce46908203083615ac1054d2984f6139249ac00b126934560ab851697df0b8c0db8bee806f033c088810b006e010c13d80eb1a29349e446866109322214027897f167203ac59884e49a4b00ec187830910bd348e68e888a9a43044461c80a102f1347e021810c9847308c68ec309116d346e4cd898f0f52314412a4d199336263c045878a8273179c09c4d178362068c3c8493581761284075810d009e24d2688c1a5036a1e4265ccd11197220a2196c9ff1171056e193815b0659345615e83ee8eeb14d4242c2c718fd120624285ed08761dd42408700891f18a4247862a9a2300ec65c8d089a1713dc204415b82b604b25bfc0cb16fd2526164894899ab0b2408f8cd5002133e6015842e997300ec5f34cb183760b92611c03b1115307e3278cb8888f0aec3478c1f088d0096012840e97cf0c4c185887e97b30aec2234bc58aea15bc0bf8bc08a97152c35c49d3838206b43b644c193a63272084c0cf191e2482040c2b904f61ee4272403b80760ae408484c1006e010c024827b196219d45e281e10cfa2f64656808101d202345f38c2284f7013c0218037019e19a417181a5036e09ec64e4cb199f20424260804f1a15130601d82b902121ee427284c105722f143dc890d09cb033c334810d05c6335c01c81a51946) (q (ReplayFast.packedGroup 6 0x2c00187a9007a00e44b447b58f6a19dc3e747fd86c2083c1ee82a10b911f5634a86dd0dbe1f545608327064a0b244bb47d5801e0b1c4bb8328845f1a0411740e38ffa038c43a87d5060a22423eac0e310ea0c4441d830f117a1f54475891b125b013c0788aed135e2d22495c3770d1e1d0c4bd8b48924712b4088491187320b0419348d586ee3342453c17310af013c088481986ee2e0a3e9c3e307ba0a6c2e447858dd226e21b6c5c9011a04741b647338cde1abc5b44637891601fc2c6863118ce27d2124c2490046072a18fc2a30dd62d043388a5b16920c7c543455186c231da276c0431921132e0ec8d7a890319844ae445581d625fa071c0e3117a36cc6a4443b857e2642210c67f09da1a7a11cc68712e108be1a1855081c708e41b88373045e23ac48d8421125e19bc3ea89110ffa19a424c80cf096612d439989a109ae038c4ad83d508460442210c91b04720dbc42b8373125a08bc49585b306b6229c3408db311220acc1b88819066223543e9839309e636a43c687930e621e6c3b0863714360e5462386c90426046424088eb12221ff43348499019e12d41fb84031246280411685ea845f08e41b9892d06e2206427987fd0c1a0dbc42b835b114e0cc46d9889111aa1f5455f878d0f261e54398879b0ec22444475891b0cd2033c24c84b3096a1ccc1fb840308be26842ef89230996136c26b822f125e1bac337895b0dbe108420f83c70c6508be2da868105660e4c50d8ad1072a1b24109851d0a8610ec117845484bf19bc36e4239922219a411c82bd1b620b8211cc9630cd21f543c280d705ba0b846a98aaa844708e412f82229b730f8c1ee83a3118536ce6d9891a9b6f03a405d804f135e2d240834db58c822f8a6d9c7fd057224440678c8e9b63033c3fe4c21858607646108a8682e303a41628171150d256618c89590d412ac62018ab082d71e3c3af819b02d532e615e81a50a89020e04188b6983313f41fe8c1881070c4443181f30fd632e40418be69b5f013c2c2820694f314b453c4d13809e19dc0788bd7137e344c0864a9189c62a42020c1b9008136b62c189f31515128625080eb098936ae1d28d689b5313cc6cc47638ec62f0a4bac63f12e9083e1f183db02ee172208ac6870632286c08a8117041d35d60bb83e28ec716d43b148fd9aea1ff21dec2bf018623f200cc01907792ade31f8ab697bb03fc0548bdc934310141fe89a097a31a445e84da793ee162c6838a49034e0fc26d2c1c502fe28726d1c6570a6e269a227c44f0026002400883ef07e612ba2dbc64d19a9114e2db823708a6150a5d6c68717590a7e340829e8f8f161c3e349e3857a278a6d0c0ab0651367e5f286a49b3b12646504d9b8572323a6ccc5b306b21a9a6cbc695064e34ac36e4d95891618c26c9c09d0fc5364633984990cba0af46304d8f896612c424e84050f3935d66ba8d8b861e1f926bac7f10fee1b0c3d386690ff219cc24c841713a2256c0b0851709c2135c6308d67057a1972681cbbd0d7532ee4cb8d32871b0b041c643978ce235d20a7c3970632053c3654bbd89ee2ef264dc6a709e21d3a503c2b9140d087e10f8326863b0c741348220986b0c444144395872a0c5c12d86c896b703243f54aef89f6354256dc0cf0fd52a7e220844d0bb527be34786ba92db110422685de8ad725143cd8b3f15322d745bc81cf08260e242838cba8a8f034c060878a88af076414b443d8cd235fc5c541f5887a1fe20b5c5b514c103f607e810c827b00e468140a583be2b6a041c0d50106029425840fb838204f2052c6710572326c06a866905c6020c05281ad0a8e354c24e81f4814b035415c866905c600ac170837b0ce2326c04180a501f615ac0e340fb87fa19c415c8c9b01aa19a4171800f1b0a05fc5ad83b70de20bf424c8a6501f5029606a82b90cd20b8c01582e106f60d943388c9b01060094207844108ae029461a81c71b0a0ed40b587f083eb12dc4f78a9f0cb904fe20187f0827b06b41f940838cd20ae40418653093a126409e814101aa0b8c3388c9b027e2e1400f81110ff104fe3388c9b1b0a05fc378896d14ca239a041c67105720354334808313de2bba041c66901aa0ae433884f909fa020c601801119aa0024227801307de1fba041c66901aa0ae4171866901aa12d409e813f06f613f427c84ff0ce20c1c15c8b5b098200ac64d808307de071c0088981186e1a4407a808d0cba10740fa83bb1b153636074810a827b0ae409e4d8b8dea167436d4b5b97522d6a6c4ca4b035a07041f84d8782a603ea698c7eb01e70c4c3f04083810603cc1f74c038d22300a61ac0d50ce219a45c38c35028215aa0fac51509c2113469840a58ce20ae40a2814d14d20dec17d82fd19361bc40bf81c703ea07dc0524d8582fe060c17c4d83969200da6c0c2b905f135fe4b181a895df12d457784b296570b145954d7d8a1a1ef22a9c4090aa5285e0f08a169af7069c102414b829602540a34d7990e2198c48f49f5891627d2157c2af056221f26bbc5110dbd35d61d782f89ae70ae40d782de986b0ae464d49db93b6174461a4d318a721972695c5a104d61812672c8c519ca1ae266ac44f002234c2499c15d09c61452059c5a10b3a237405989328f9b23dc3e64cb1837a09424bbc4e312ed03460688cb0919f070417247cd919e1f343864caf8ce2) (ReplayFast.packedGroup 6 0x2076375881c9b7f06940ed858318592e7633681e7173936f615e81a505c5036e15e8007001e0b7416f866901b536ee2c58a66853f0acc14f4d4182ee35023dfc7bf07b605dc3574db986b6083a6dbc66f0d26143424f8ba30dbe2c0c27482bb1441358e063838498fb05dc3a04ab3857226bc63e8b490e3e2acc0834a5386aa149c6b14a3f8b0a013c51f4a17942e294c0278418956b07841518ab50e3e2da26d9c69104bd36c622f8459086506e62018665009e27dc68381a7037210744db8499017a12d26d7c53107e936b6296865c9b4f309425a4b5f8dc21a445af4da596c2030c1544d7b9af6365e0b786249b23105c25048cf8196233a6c4c5c512b931e615c8c789aef1abc6bb808c8aa31a3c1b08551073207341ee828f111132a634585330be21692563c4bd021d2a8e2df8a3a85ff196c32684a905fe0444024871f0cf90bfe326865b169205dc1d0867c8127076453882ff07421c7c4b98b490126027c37143df8dda2b1a1dcc5350cea0b0c32e43b39a26106c5eb42638ce232a20afc6dd0db618ac55181630766098c37883b881f303e40af815307bd360e2e483289af71f0c1ed83a11691359e1b0820e9aab2da4024871e99931c7c1f0431f874a0c7a119c65f199108c611982310c25354e1e688c31a9303b417b4d2b87b20ca408e88c29a4b03b404642d1867a0b4257ec1e7115e2bf417c4cdf819e27f2668c3dd04c2054c050808c999f1f4c107816f0f0132ce4c7801499470a843714c918ca612ba633c46508c212ba630c661152d316624c86730cb92aae3238aaa988f13ec27b8b908007000c6dc47fd80061ff2496c003125924ae001892a8fa7000c3e9436d80060db2399c0030e650c7e001831e985f000c6db4c2b8006360a07dc00301f52e0e0018b829343000c4d04c258006354a60ac0031b4d083e001820e9677000c59d49f7800627da601c0031aa92ff60018c5888c7000c2314bf38006318208dc00302352c3e0018b0e8553000c1544aaf80062aba272c00309c91f2e00187ca888f000c22349fb800627ea542c00315091876001861c951f000c5474b4980062d22583c003160d294e0018a52934b000c4d248ff800623fa51fc003147d28ae0018a2a979b000c5e6424180060902471c00311c5230e00188c2915b000c4564bf18006337a3dfc0030f7d2226001888885ff000c17f4be18006328a427c003109d189e00186269067000c419481d8006207230fc0030c3d203e001880e97ab000c5ea4bc580062fc23fac0030fe91d0600187408523000c1484a578006295a3e1c0030f851eee00187ba91b3000c46c478180061e021f7c00307dd0fd600183f48893000c22449b7800626da225c00308950fce00183f2887f000c21f474380061d0a38fc0030e3d1c5e00187168de3000c37843b380060eca357c0030d5d19f6001867c945b000c51646258006189252ac00314a9188e00186228b93000c2e449838006260a046c00301192efe182887697770e343364115868204525d8cc6b01e231525d7c1db0ae5017e43f880b00be224a5c2c0030f222cc43388b848507000c225878305062fcc3e548f58f3a0f0436180368c6f23d4262455f8abe18da5afc55f16bd182e2af860a831f157c0c7438d8abe34aa071c38d01c5029605280e2973736940714a7994f2038a5c1cd9101c52dee2af8d9696ef36bc0714b699b5a038a5b0cd8901c52d4660180e2942f285c07149db93b6038a3bac77501c52cee6b380e2948b2914071446388c6038a59accb301c506762af819c961f349407145a38b46038a545ca8b01c52c1666780e293c3278407142a98552038a56ecbfd01c527664ec80e295b32f140714ad7984a038a565cc1501c52a9e5f080e2950b2dec07143238646038a4f9c9f301c529ce58280e294a72b740714a4f9736038a4d2c9a501c5131e26380e29413282407149eb93d6038a4c9c99301c5292e55380e2947f2d440714a2b94a6038a50eca1d01c50cae19580e288f311e4071405380a6038a471c8e301c5283e50780e28c2b18540714a2594e6038a2bbc57701c5274651580e29027204c071494d929a038a40ec81d01c526e659d80e293232d8407142e785ce038a4bdcc2f01c525c661580e292bb2a140714939977e038a3a0c74101c524be5dd80e292372ddc07148eb961e038a45ecbb101c522be5d780e291232b5c071487595b2038a41dcb3501c51f3e51280e28f6b2b2c07147b3947e038a3d3ca4b01c51d4e4e880e283cb079407141e983d2038a0efc1df01c515b62b680e283b7076c07141e783ce038a20bc41701c517e62fc80e28c03180407145fd8bfa038a2f8c5f101c514d629a80e283c3078407145698ad2038a336c66d01c519ce33980e28b07160c071457f8afe038a2c2c58501c519d633a80e28afb15f407145818b02038a394c55f0ea507b62af81ec8c0b157c30241f18abe07c22bcc57901c515ce2b980e28ae315c407145758aea038a2b7c56f01c5180e2af86028bef17dc07145398abe14e2299c53301c514b629680e2883b157c20e458f8abe163a20dc55f0835164649c80e28af715ec071440f8abe164209ec2bb06b622ba01ec6630e5100e63318a4e801b1ba4526400b87ee103c29e85850a4e038a001c039001a000c00583050f661e9c3d480cf027900e63da87cf001a))) (q (q (ReplayFast.packedGroup 6 0xc14185886f106a1fdc2c288c3009e30e406580bb0f523144103438791420e1c159839304722eb450d85070bc2083449a883b18a2179c6e1891284e3083c61383db07c6228440a8b49157e09c41d0826d074e1e3444589170f362eb448688e50aee37342f389128b57122c243822b0a7624542c68c5f0c56064c2ef85ab0a4e2aa448b85b912190db61b085bb19ee1ae42818647043a0db22dcca930d5e36cc37c446185760d6c4c788cf132e1ea21b4c5cf0b7a1be20a5c309060a22dc3fb886f06de1efa08fc269011904763388c210416010c02487a90de20b1433e40d18b72171c37c409d813a0da415d80bf0296047c65587a9037603442e680690c8204743eb888904ae093c230821511a2026c04648898e2e336444447d786d21be43eb8b190e2e093a08fc09d028e053408f8c1a82971a64091814a951324342f089b89467012c38f845a8ec71a043b149e39006245c49089e313cb0c2c44b49e3862221ec0678d9a935301cc46b49858cca33a44f2495186e22d0a49fc2b90cea19720adc12d02b6021c63a48b38ce61264459490986e60b7244fc19f196e2bd45858765009e1cb444f86a8801b1a24006486b819e278a2e1c6610d121ba435d88d50d45086610c85c304a120c659d8b8287db170c1f646a993fa255c07e45ab92f624321ffc3ff10d620c4354830f062621bc0db883480eb01d42d5411580ea0452482c075127d1c9603a872491eb01d45a9405d80ea0172386c0750e191cfe03a873e8e0301d4380407b80ea01ea3a7c0750e9d1bfe03a86fe826b01d409a43ff91ea0ffc35488fb862221ba3f9c005001e070a1ffc3ff0fe523ce58281e1135a10621ffc8fb11e61aa4328890107fe30ca480c58b11c923ee354883491ef1c7c17d48f586e620c40d681c10d52197c3d4898f0fed23ce354868d0d16174437c48e186e62e2a443c08715c921ae35488b6906702ec3fb48318fe6197c32885d10ab61aa41ffc3ff11c91fce354868d0d161be2399c1ad018610fa354c7f30cbe1a2c34684090ca2212c399886b0d511cce346868b0ca6009c00484fb096d1aa632f8aef12821aa4346868b0caa197c00888f50f161ccc5a58a9715e51aa6345868d0812250432a86510cbe14ec354858b10622614434855b17ea17443e8c7d10022004c00488f4906320c4354c68b0d1a1024328865f0d5230ca06cc13301b120c6345868d0812194c32f84b50d161a3432f8833106221ae577801290671a2c346865f15de0042418c6510d161a3420487f31096009c3aa858b0e651fce32f86a98d5235423e6caf3177a28ca39cc01313511cce345868d0e6613ec1888b7c8e67197c6a884ab862220d2239cd7b0f8511c6419846f87ba0f8c1d1878088db01343f8423b836e199c35783a7074a010455e81f1057a36f42988a0d0ab22ba423084ad09562ea411d865c88ab0a846668951041510e61ed83dd05460a841478a5516be1cca03ac07511e510de15c81a503b229c4656871f11860134101443597ba0b8a181c2b90afe06dc5448a8b03c20f1c1024077836e040a03ac8e111ee01d432180771b9e0c0c43540779bae01dc3f940798c86376459d407787ee01d432c86570c86149439c88fb019e12cc03b89011936376203bc887120a16bc602846c80eb1ce447d8887120a10e421b843500f201dc03a8dd508aa24042d78dcf08e211bc470886b12121f34202866908e619b45d1849916a2268222acdd5087210dc21a807900ee01d447087cd0fe610146ed88311bae013c23984551a51376e21c807500f201dc21a84370f9a12646ea88e1080a1fcc1fb873911f60c444358669019e11cc2598dd90a4e326e64d87690ebe15040c982e29bb319cc20b897b15f626826eacdcf10d619a418147399bae199439c8303887210dc21a807900ee01d43e683030fe51ce620188e088e70afc15e873888db221c482847308da16bc3084c9b8a4e326a509c4d709be12ba103c1db040d1d9e2be852d142511be443890508e611bc23685af0ecd22ce20b84be910f1fcc6e7886b1baa221c45981ef06e6198c4c7808b0e71221e6e7886b110e23ca6eac8310626373c4358dd51165221e1898309110e20c404087f29baf373c4354dd586e6198c21c8437086a01e403b80750fe61f3447980cf18c2263c24c82dd096a060c61249598d0225621cac6870729053e343814e8aa711042a94dcd8b1a37320a9c15502a5328e0bb8ca2985701fc61540378dda00da523c5f1148d00de37380369ba716fc509491b8cbe174448d4dd186c21bb4151820e97a719cc20b857488e311c4239846d0cf62f4a3b3c5270ecd373e188830510621fcc44388e111ee344c4794dcd85462b3264dc46f08e61582642cc85122516ae2d58c9a99b7048c66d4037806e372e18787ea999f0d7466749838806260a6e4c00f000e03626e3c66905720dbc1704a358c7e28d26bbc35d0fa605b4407878107360f6a6aac29d0f7f1bac3df4a759692077453a89ae9a7b35542c84a7393ea34f45394c49812a30c24e4c29506de0f6a4e3c6931aed10f6115836f08791cde1b781af057a2d1c06d864318922d220a9c15302a2271a311c673082e2b12089c2b1067e1a040a6814309d6044c39b89c88297052c311814696f70b041d7867116f53716074895e9b87163462f4199858a06626e0c67518a5) (ReplayFast.packedGroup 6 0xf6c0ae88c281b70d6c68e40a1882a0fec3a2877280b70034450890f1226019c428805b01b60e6463b83dd02a6028451688c30556098c41a8261122e34b407140db916e140445b805b001a22846b582bb075e2dec545405b801a2284487806706620d9c1b2835b122a22dc6428313106a19f415d8913151627e448b82630ce2257c578838d11ba02bc4bb400d9226243c0338851001a036c055830b111609f419885b10f92232c1b88373102a245434087211796016c02c863b0a5214ac04e8959071200e206dc00d06620c54489806710a220d406d888b05660c2445b87f706e20dcc2e688e5121a08bc027878d0e5e1cc43cd811d0296193c32a82d305aa04441e88b4904060e1c5f189168297013c1b9837111160cc4033814b022204341e88b4901d60e1c628891705c6080c3378db482970b5c16d80bb01961ea40a5810f07a226f45a4414b81de10d446183e0823b0e241e483c7021e044407282d714860bb206dc835121a19dc15c87f701e2323c4df8c42807300e43fb409d822e046448240399ad22432006c913121e019c42885b10fee003445b8c851ada0cd448b803902d20c4c41a8d1b0c7e19044be868114be2dbc39d4039902a140406382dd18a20c240b8888a801b1fdc489800d121e019c4288039122a25f42e688351a5a0c2c44582b911c22e1c01381c703ce16e201cc6870d86019c42885b1045e3174472890d0072222c185820704e220d201cc2b90e8203c46158b44801b1fdc18a8067122e00e4006809d111636ac486409d861620d4472890d04e2081c46183a90871003648b8067122a25f4006403982e6031c12688ad07ba0ea435788c3012e1bf423b400d9282003401c88c51916176a033c24700ce027415c80db06de2a741d584730fed036e45b80db0f86244a06dc09d0572019c30683ab0cce06f418982e3106a1fdc06580bb0f5207642dc409d91160c2445b836f00ce169c1858835035e272414a811f07c501be08e87f680cf019c41d88b680cf0834489829d06de0f8c5aa801d00ce0834489829d06de036c48a809d11421a0440a83450d421e343c987310ec20f6c1c4811f0376052c04a806e823f095c1288095023d083606d891506de0274450820d052a1e0441a830b11160ae4238846f153a2054592890f068a0efa106c0db122a0dbc04e88a107b60f8c106834516aa2052106c389003a036c48a836f013a228434086a10f1a1e4c398876102960254357811f077e1b620a5c25704a6064c0de820d121e2cb418b406780ce20540a5888b06161b5c41a414b80ce205423885d9116d019e00e806701b62454221809d114204cc1a2883b116e0dbc0a588350616222c15c8a9d045211bc4878781164a0efa114c44307b60e845ba871e823f055408f414b86de06bc4e4829504a20f8c13487370451019e489806702960dbc45b8913003a132c3198313106a163447240679226007422e84cb00ce18bc0a5c48711c9019e221809d1142036c48a801d0bea01ac0338815068a20cc4a5825104520af449a860b111222dc18988350296222c54387f6926b160c49a494b835e24d641a8a1f12030c2c44548338bf609ac2fc891704a2288c0c981bd0f262e94487445d9226110c00e809d099618ac319845d0beb252c12944cb92260a6414e80ab1069036e3fb86630d3a036c265888a803b0074123c97d122a091c44587f709970df468d88ce848f1fdc06dc2b9122a0df44be89d6803b036c33381bd0bea222c60588b71202140433381bd140e35cc123820b0996007441987a892030c4c48088348beb036c33389350bea233a49ac36f1a3923fe3338659057e0af46dd87a88feb263c3d440db907622dc1b780db0fee1fd45a483a705160f6a122c4170b25036e48780db122620ec45b809d11420efc1a288150fee0dbc1268173048a0f8a1dfc91706de027445086811aca1e3439887f716fe23fc44582b307260c2c18b8835041a06bc4e48295184e0efc4d948ff86de0ae4237817718ba1d0241dc3091116176648682b90fee09e464780bb01961ea40ec850086d3110422685d881b724d4445836901b6245c349883b0f8622da41dc36f11fd1f0e41d850081b7027450d8133143e20d410d8299035e0dbc23987c31392036c38f83a11891287e18988b70fee0dbc2394a1b902a086c238c37b08e124d641d88cf861620d2444cd550fed20ee3fb89df11c91f4e339841715f5027604e88b7199e1fda36cccb1121d027604e8d6a8beb346c3fb409d813a1a542fa86df0cde243236bcc230fed17d61cf83af1a450d8e34a86df064e2eec37040ab862622da04ec0ab18da02741318d22843735b445b40ab81560aec1b1813d04360ca434c851702ae1f4a10dc1630f0236e43fb40ab89c6057428b883b013b1b641b1869505760ca40ae8b290da21b5c2fa88b7013a06ec3d480af119d02761b1869505760ca4271832704361be40ae8215011a019c59480ab025a1ea404e80bf1112117c58940ab86c61a5415d832901560b72467c8cf11a30c2444548cf85760bea444c363013a2d3c23287a90376095a2fac2bb06c61e042fa8b09042a2d243fb483b89c61a540ae883b04be145241dc26311160e7c68e47d787fe2e6233ec3af1ad5173e01b86f28b9b24544be83731a3516f629681b70cce15fc24b8a1f15d116e613c890c840f)) (q (ReplayFast.packedGroup 6 0x10740334383893a0fca1b1c22b07050b6e24e840507e50b5e29a81db17a50b5625a82d3817a353a14dc6611ad90a3633086ba84e31fa43ef8d931a7d09a63fb87e91ab61f7a041c0831019098e41388051ab620d2130c28f1691094e296857f14922ebc224415b8022004c0ad40ad815a368211fccb5047e198c41387e9113207bc484898f0e1509361b082bb152e029a123c5bb177908fe1b38373113108ee2e687f68453030c06b843e8447217c190880a843707846e0420d857e2712092c2c91b0604940464207969204420cac027096905ae14d806104ad05a62b6862c82bb0e640e684b90a35054e2c589c081230244401414b8cee1c7c580884e81b70b5c08d40918122245a068c47d0c1e303205fcaed01e230ac33540b38cc62382055c58303c225c2048c8f1009e0244646897f01d62482048c669019e139408182e3057a1df459c88f080ef02ec0748ab280df199c03b4067945603a44ec403183fa0036033800d0cce024445b80ab06120c4c018888b106a1fdc5038d631a3500c615d803100ce024464288b710a202ac48a834f122616cc0378d37122e003433383090626222c41a87f712be30dc13180f101661812055c7f7012222dc033800d0156234433381b70206029c1b382b9140e31e43d481d9092e2cbc05f8443081a00ea05fca8d044a080c03f808704d204044f340ab801a02ac41a4091801a02fc0488914817f00c4489800d0cce019c42880bf106a06dc52c88a1045e1e34398879b0fee23944868d1b0b1624b447f8c5f078e052a05fc06710a200c4489806f001a199c06d827d0b660d0c1858d371116245c1d2803881570c4c45b8091817e1fda037c00d0a5a00c4489806710a2024441a827d01a224542d988e50afa01bc40a8da90f2a1c44544861280df024441a80ab001a024441a806f12010346068800d0cce0ffc0a986bb118a1be448687d311c9054e0688031001a14b4333837f0fee24344728673082e15f448d89910df22bec6db40d1801a199c221844d01a224541ff85bf0d6e1ae41bf850281a300c44898091106a019c428827d001a199c2d987f701a222dc23088a106161a041a1888b14be239415c874118f217842be804b115e1ee43d440d18a02024600688e501221fda05fc373014f265c333898f17fe1ea2037c66706e2320c4cb80be80632434068888b02a60ae401888b7014e245c0068313106a06dc61b8a8f054a01ba0a9c15d0019034668e803181a2222c0068031014e245c0a988cf036e162415183e1074e08ec1d48bfc82a700340a988350b1208fc15187f7036e199c2768b490206075c3d4415392020346053891701a230fc1d2815307c103460538917074a19c46c08031001a0a8c14982a70c3e07b44e380d082bb161c4724153879200e206dc8a108c21fda068c0d11419029e3fb88e50436029c41a830b111624342398d6901e20e841e483a314f6043a053c00d043606dc2c482a311ca317c3fb40918a5a199c0db8dbb16ee040c0ed87a880631fdc006866700ce00c441a830b0626222c45b82b90e8211cc1468c79054e05dc04881ad05ae36343d440918a5a15ec4ae8ae90b8e26a2018c57b0cce06dc2de810303c2076c3d4888b09da0c2415188b6801b0034048803101b622da018c90f00ce21440a985b5012200343e488cb0fee00c441a819b0616222c15c874108e6023c153817706620dc41ad8b4107c22054450891707121a044e7816b17961e343c9879f0c7614a429587310ec22b440a78959022a0e542a184d107f21c32018c06710a2243c006809102a61fdc34e81f30b060a8c69e8db91116228401889170cda17dc3df88eb0242177c2cb85991766224426387cf0d5e0f2440e8049158e1062018c68106860acc2da860d0726273c4ac878d0e5e1cc43cd839504220c5c5d6814f042617b43b887150e36075463180a70061054e3fb8915001a024406d88b706e61734239813d920220d206dc313061220d43fb8d6d1116245c15c80e30b4603c450b409181221fda04ec2a50abd0246472800d0122122c0a982b9013a20d409e8a87122d02760a980db122e038c04e41539116233c4458d1d027a245c472804f001a1634048890f00ce21441518dcd0b9a25cc3df869d03e20cc42fd85aa827b0034472858d121e149c03388511ada22dc15185cd18be36e40c988a106862aa2048c8e5001a024448b8d6d116e036c41a858d009e0a8c6e68c5f12e618c46288a03185e07c206dcd6d116e243c293800d00ce21440cd80db08e6240206dc33106e62aa448a40918122036c41a830b01c6222a06dc09111ca003406d82a3116e2344071c2b91729036e027858d010e370c4b9820918a207c415f80e913b90246472890f0a4e003404e88350b1a013c14880910c620824105808d0bc2073c0c9894714e5027604e808d01b605dc05540db801a0c4c18588b7111618945a0409d86260c2c45b888b074e00e2048c58d143101761a1893c80b728444b28b62802f1e6c39883430cf616c40cd827d154a2f2c39085ad032a114c2a18bcf0c7618e40488b81002e053c2f2805d022a027427786c509a9003600688a100b6222c185883501b6038c48b821b023a0e74461820f0fed047615d83db07ba230c3d781510c821a5c1928a591336088a071c88b01b60c2c41a82bb11a222dc09e839f06c6) (ReplayFast.packedGroup 6 0x9e40f083b3012619dc0788c8f020a021403089bf07e200c458140a5805a028c13c81e10766323c03080cb03f900c633b80bf0da600c2051c085005a03c41778a2f18d5024e042802d01e2043c62a804f009231ac13c81dd03c202340b1841b1639021601680f1149e0ecc6b481fd00c300b433b80f1137e000c03080850f16033445b4085805a018400180bd116d018633b80f1137e000c030878b058a323a030c0f11a3d00b600188b9022a19c401680850126228c0308347069e21c4223891e80c3045400188b9005a024c451895f01da02146e2878705822a1c34a83af066207cc429828516361dbc03081b10692095c05c8cdb0c3a11944d8409386660cdc19a8871102e308c4294085805a045400188b9058607641cb81ff11460cd4429402d822a19c400188b90146003c16181d9012600b45f78c4d010900b61008919014a000c45c8115005a028c0ec86710586149c0ff885314e20e241fb891d04fe16c429e87650ec21cf43bd83c50a42185a052c0a3058607640ff8853022a0e5c4518671195a30dc538800f0402246400188b905d2285c29a891d143a17f411282f08147239c01680a307de101448640a3805a080408a82c501d237140b88a8713ba01240518441025e243405e8980814700144d58410805b0a24016891d0b1a239a04cc669011100b610082890ea2045400188b90c1a02942c7804f01c62a1c05181d903f20c3c43887b908561e1c04c82b10059028e08a8671033218341448201014a163c0278751000622e4543830f10e2313410180a30855029600180a510a622e4100891905121d4408a867105d20784504819901c630dc5458397044a228c1788b0f01090bc62d88a1d0bc21b545fd87790f1e01741878d7910e2335c62681911709038e15c8084814b045433880e303c206640ff8659058602943c38b330de202340768a4e83ff0454338819901262a1c6568b3308ae1e1a071c60d0512080408a858f009e07fc43880e308ae2bdc15c81af05c619a4486417182e20452144c28911cd0ac60658084851304541448a870c8e196c16282c30f0e2ce44864289809e0a240f0838f08650a26027841d085d05c605c8170840308044864115800622e449081ff022a21c2100c38711cd07fe001830f1171024e021804901261e1a08ac0811ad904061448c56800f0e34003409385862a1a003c6710dca2b7c3488a6a8007001c02781150202000c0ff81a70402024c326863f098223920ffc003000e045407880e9003e1e1a02dc75f1451001e02d89a316920ac400381ff0f5203a408741ff80b6268c001802705fd001e00383b303fe239a158c00302fe25cc4618259874635220ffc0070766107417a89a3169228dc61d89b7118625ca02dc007000607fc0fc833b125a16342c5841d07560efc4d58259085611f415882f30f0e000c0c9800703460c7c1c4839905e2016c48c83950b62214a02dca291252249402d88a485e31d743cd82f0863f05dc52d83d914e21bbc3588ab685e71c7c248843f08b22adc53842b1874a19c417b8a7105f203b42258449087e0fcc323831f089e12d437480c90a0909664d5858b0b1a000c0fc81ff07ee309421383fd02f606040d18259074a32ba12cc92d000e000c0c982e903e60ac40bb8b490e3e096413985e11232149c4dd875d128a15842b1874903a50ac6040892d000e215c05b80c900e6328c38f82f307b21bbc1b0839510e2246442988a300ef0ac403b43bf867624b448643ab883a00ac013890d073b254c6a0842b08b2124218fc671074a0c7c28a8af086770cec47242f581d202f417a433b800e106c5eb88e685eb26bc5a4810685a30ac416841fb8896112421f8505089d045600181f700921c7c17b400386760bd4001810e80cf084408a400380060cec033804903f6332217ac00303ba019c17a400380ce0cec001839d11860f1c6a442f581da0bd452d808c8677098453a42f387c230ec461406785e6077417f8b4903b2019c19d810f01d203c43c380cd12190cee02780490296239a17fcb491a82349408542f380ce354c13c8203009e239a178c91d12422d8c451424989ae1452033c0670492080c53a82f3021d092603388c302de30ea07fc02917a901de19d872a80cf0b141618043009e1d52003ca3f03c22a140038203008601243a082c505861d52003ca85000e012410089f30e81001e5428d3d03c219d407f807f000e0ae45458077034a06d413c83a505e1001e07f817700fe019c0c98a851a7a086c0f0867504922a2c13c82fd07120e941df8007034614d45cd85e10c0e110c2ca859f121a0bfc08880b7019201cc371847d07560fe455c85af0c221ddc3bc879b0ebe1e3c29f8a610c6a1b2440f43f990e6249c452885515d61c0a17fca8b0cea198455382ff19961afa1dfc1e1049209e454583a50cea0bf407480ff02ee01fc5428d3d05e2009c08842f188960fd43038a1c849303fc0bb865b049203c4083802718b5092616182c50cb203fc0bb807f150a34f40f08675143a09241d282f10c0e041c013844a84930b1416180ff02ee019c5428d3d147e0f6412486e30222009c21f848c81ff28fc3a0871f0c8e196c16282c3149e309407f8111004e1d521d5ca851a7a28fc47640ff81e203fc25a890c873b080c53a804919910e56476892d12390e1e0278d131a0e))))) (q (q (q (ReplayFast.packedGroup 6 0xd84330875b0d1e19841cf86e905ea1f5458889ef0c9e219c27b815a899b1fdc3f587e90cd22962265c7e50612305c263c02d10bd12e62c581b318bd091629986730b7616542bc82450ae1125e34585950b421ae4323832688bb24e432f87d71a161172240c6b90c7e25c223bc1ab00e111d6009800900220fc21fac53507e907c64b981f08857117c6d88569085511c66cc89670b66184a191c3231515119e184886288c303c431f864705f6281405f804b0e3d11761ff8adc88a71eec038405391e60784029429d853a01c2223c5bb18790f7e27d83de86bb0d7403843ed8de20be20aec15d16920e9c14783da826f147c09b4321911603241908a0b07d60fb221ccac10442099c2b8421b86ee01c20e6c7df102a063c4048669019e36f42728d35102e204403a810d01d61e0a0c7c3050fbe000c405415d87ba0f8c1d488c28213000c160855107321a3c48881cd02ba146c0c7810917be110c22685bf16e2140c51d87f0831f000c34789110436063c0a8c2c10fee1fe424c8c7e8213206414a81b30212119c4c482c1073207340ae8c8115fe0f640a880110259109e2848684881f20fc41b87e1100a27fc41a426984d21f9202ac10b00aa04320a2c2b90cae193424c849d093603ec2aa855b0812100c205844b0832103c0f38145165d0d1e3588347084e2b6c4314427859a372c1e3cd05077f0c141cbc829005a21fa1a3c661078d0c861cb832106f2198427f8b5b078d0c861cb83bf1162198427f842110d20c841a3830b105d108618283110fe210464428003105d0f5624c88e6877f0e5c33084ff077e0f544b5868b07f71a3422743d5872e13fc1ea83fb10c600dc2e78411117e0e5c1df8b97090201c42ed85950b360c1443f88c708720324213854687f70f541df839707f6108433084ff13fa21c421cc66109fe27f418887f9111a00b441b44358502289a211c6610ca61a2c34689a1096d108621080c90fce2bcc03886ed0846030406980c90902176c2ca859b089624443f28427858602dc58f87fb0fd2076403b85770cea2daa211c0c90ffd108627f8410883b2c7c69f8415834e0ac2208cab1081b037c3fc43fb872e0f541fd830510e10fee4ff83f9860a1f921eac3970cc213fc06a89fd07aa0d1c190830b106d0c86183832087ab0e5c33084ff01aa0f1e4fe88b8877f0efc1cb43c596161f921dfcc190cc225bc3fc4397916e0efc1cb883482bb05741cc82c11a5508ce3458232877f0de4188830b10de222c23a87f6872f1fdc0018d7119fd0e1e182886e868f0e1c1a3439583be080a1c6c67705fd0d1e06a84b70fba12745f0854480e301c4426421f8d2e0b1c10f407190a601c442842618ca214cc35c88c50bb5058e13087fc80e3058c1c680711091058e24c8163100e0e5c1ca86590c9e0d1c4218357067a216c423848505921d5c59c87e2872f058c334866110860d5c42d439582c60cc41ca8397108501c603887e282c7058c428425f83be2b320b1c84d072a210c1a3816310b2214c12f839687672bec4fe4397952a1f8a12fc49910860d1c334838d10922e9c1b9835b10b6211c55f87930ec21f8c06789fd05c612d40c983f7080637644dd885482c71f8c0b1884504be21741c68849072a210c1a38a9506b6211c1c98c6110b619ec0388807019e19a454188530f1a27f43cd8b5d0fa60e5a12fc39510860e344248163108a097c3f18347152a0f5419d830b10410d1e32d8075068d097e1c6884904be1abc1d3839510860e3442487e30513033c025820684bf097c3498691166e0e544218289176d097e1ca88430cd2214c337849904be0efc36f859d0a1a268414484b480eb19a41d940198b5e149c63886a7084214f4278801900e90efe334866f093219741a383b3880a035c25a43ab8c1a262c2c6862a872f19cc100416782ce0594392439582c60c14422438d82c60c24422433b819e215a0ccc04f033105162d0857880e30e34429849902e6032408580eb022212c40a289fd109a10141fe84230c7e299425f807106762a421c6c173019204440998163108a13e427e8b37060a210c5d38ce2828b03242588145109a10141fe8d00870f03543348cb905ba254461243498a620b1c32e4347857a34821a1c64717d90cee1af814c866f0ffc614433586e6198c5c3428587fe0a12199cb49063f29ec576431999a20f6a0aec91105820f5c407826702b90a2606787e282c7058c14440b983c2161405c42ff8586266217ac6610dd20d8446242f38dd61a442f9416382c62124187828885e3073c59e81e085df126424e864d0cd20ae45f082e3019e2a845e642db85b612c216bc58505ad0ac62988152851321443f188430572033c647885282c70c440b18820850b197c6d642018932105c3a9895b02c2145a0ffc4f71481058e00187e280cf03c45eb86770932106c60084c31386116c13c80bf04da058c53d4017868635943c687990f261c8c3b0801680af016402b82b300cd07f60fe8319099e134c6cf41fd8e6a1cc431e878d099a1a920ccc58b041505c632d864d093a12646c382fa822b31946b2410986ee3312082c9f1045d038e0ac84e881730e8c38f88c315a9029614c8dc28147323c48f4093819e239c1548918810b0ae40848916806319a46b6402d805a19dc07889bf014a00c453f84a107e500c6052802d0146) (q (ReplayFast.packedGroup 6 0x82c0e782f10b1a15943ff841301ce16bc2f480d112d21d2c2f58a630e4e023c14343218fbe12643f882cd18de162c05b8dc905a2085c0c989a302a6115432c884e82270c143f38677013a2004340830f0fd62c7c4718499022601c40a587fb083a31ba0a5c5b5033e2f24514411389320dd40308d3f0642052c0ba80630f8a0e2408943218c8e0b1449d82cf87de12d210bc047009a1e74162814a80c319dc1618a7103b2052c1d1804d052d016e182833f00b620043fc87e70cee027202dc311061e0c141cb805b067a103c030818f0642225202dc305061e0c441cb82cf06620d2c446888b112a0c844428af510fa1264330880b009e374459c8353112601c42e18295199e225c25c888f06aa02f468b87910406085c16b81cf04a22cfc2d3805b0ed10d5633081110d520fac0868c39079e2d2435180eb025a33ca1a5c02d106e2c8c413433f86220c3c182869d067e0d541ab834b00e20df41cb8311061e0c141c58061031e22141c7c0c9114d0e2e40288370d9a35dc413437d86ae0cfc34e830513d21fe43f387e9163e1f7c33b882c869722841a587f7121a2c8c44541d38e8e1c6c07381d30acd0dae3418baa86cf029c4c78997062a102c1f7432d901a0cb445b433986de2dfc435898f0f590cde08780a9022106ae19b81aa85ab199432b8b39130506ae332884b037e06ac1c182d4866f17042ea8b908647003443743158cca033c55680fb09690bd624c8c6e85e710046a6429b8b0e232213fc30b0fc109c604e86770ff1080633a809c832b06543f041f78fee02743f3830b0fc20fe40cac37303de258c6998ca5121103ce3f880f30fed057e1bb88d51a0504ee01887ea815b0df4038409d8fee057c3fd80ad013a1fac0fb813b02d5057e04e8661015a1fac0ca815f040207dc35f420181e61fc20afc09d0fc202b43f5815f06e6072e18887e482bf065433080ad0fd6057c3ff86ed1a75057e0ca815f00e21fc404e87e10cc202b43f58b1f0ff227ec3f280f3106234b4401419582be01c404e87e1033602b43f887eb177a13dc34581f7039616ec2ca87ff0f0a09f44018425032907de1b9816a83972ef434584f70cc21d6c35c88030dda1ffc696819584021fe20b8c383058a19720afc09d015a1fac0af816b963e1f920afc3770cc20cd45a38d32827732ec19a4109903201c204ec09d0fe22a8c5de840c813b02b43f581090fd219843fd813b10061a1c3f8809d0e3e29c40b5815f039e0774436879d008e10140e587ff05461bb42c683e1041605c40ca41cb967e1fe43b5849914c61e84571415f8e3e29c46c082f905ee1f9432d82c50f3a011c20281cb0ffe1fe40af84b514c601c4013810083970a8c2c68c9482d7238c3fc409d8fe202b43f582a1009a02740f085850411027605687eb02761fc404e87ff009a0a8403e81090fd2200c34387fb0cc21fe42b580f30eba1ddc0e585a70b6201c41bb84570d7e13dc28b8b210f3a06c40b541cb8bce28a430881930a3a080c363896105e10276376809d156904ee3f880ad0fd627ec1b987e50ff60ddc03883a502121fa4330813b0ffe057e53887f911c6126459580770f3a02dc567413b874a29c44fd837706e61ba4344866105460bcc639858d16822ef43138ccd02e2072c01384b282130d84084411b977a1fda056c03110061a241e0869d1a62372c3f2811b0fd234bc1b38bd9075e02b4652411b8ff200c440183c11a62372c3f2813b02361fc209dc3c11a62372c3f2870900e200c440186890536064c0db81a5194a1fec09d89ad0a7206740e781f903ee1fc42ce82710ffe1b9c0af42718a4e09fc2d88a290ec22d64138429b85360f046988dcb0fca0c5401888030d12198c15c80891a2a1fdc1778d3301861fc432e853714422ef46be8da285370f046988dcb0fca198c53887f9165632943ce808901ae1fda14cc71f07b502e605c832283ff19840ff42718eba25142b28413086107d62c089b8837b06f403841b38cd231620bec1c10afa299a09dc6890cc6083208dc4170572078416b858507da0e3c4d68abd17b61e72079c68b0f9900c66c5803105361fdc36180f309f62ef457987f909321fc403a83090fce2cc433b865d0a6e34cc0fa879c81e703cc018829b02761ffc3fb87f909321fc45f982bd034a0c243f3867703b232b408d413f93aa01c2018c0f310021fdc36183c100621fec33283090fce04fc3fc84990cee12d46c58d3319c2266a018c03102a30c243f3403182761ffc01885b500e20a643fb87f10b1a362c0d78099040a0764699403191fa149c33d813b0ffe1fdc18787e5006209c4350878d0f260c243cd87610fce14fc15c8193013234cc0ec87f90cee0be4656838902361b2c20d8c10827723f43fb813b100206cc3fd830f0fca00c407981f304e205f209dc8fd0c1a04ec3f4838b16c61e8c38883370bce0f045fd830900e21f9c6e58bc71a6104ee14d860d11fa1fdc36183c10d1e06cc3fd83090fce04ec37981510d760bd435c413b86ce0dac3f2813b00e106ce30681b2866f06cc3fd42f58b2e2ef2138c34f06720d440388271094a1fa2158c499093a0e0c20c8813056106ce07987ff05ea200422287f711fa179c3f886090806162c03881b30aae169c1e142f58d860f0437987f705ea1fe424c87f111a62ef435a8a3a85eb0cdc1198bbc82b7) (ReplayFast.packedGroup 6 0x19cc229408588de0214182887a88df200c4f18841005a225a158cb050afe0784296867513d629241584091870a103a042c8030122210404289e4863b063418e4315857a26620e6c4030cca033c4e58314831f11bc40a818f10120734402830b0fbe202c06782b9191e205a0e6c46f0fbe063c4048815039a06dc4fb8810851301fc144446f901a0c3c237880888f32fa4207446f902a0c4c18487df100a02044054469819e057404c445783821cca22ac4990ea5114e2c2804f05ae36444db40438196010c088444587ea15ba0c7c311031e2012127c21b08a62d241d0824f07b50cfe14a82c118f90afe15f80c3067d083e1ad8445041e0a9c2e4444587ba365c107443d87de15620f8c1f10411109e058883c87e70fcc1f78427096a1ea221cc1bd035e156a213c0cf0f51107606b80c317e105ee06b817b1881103e0678d3285b70b6c25943818d160e0208ac36f020501c608a807080ef01dc0384339867201c20d5c1ab00e1057e0af8070845708ac21c440d84562a7a130c22b04c102960528070837f06fc038401d803a01c208fc11f00e10fb611588868787371c03843ad96fe01c21cec46f00e10e6e21e807087332724038438f84561ce21c5c22b0fe50e165a3807087032354038437d925601c21bdc94d00e10dde23c8070863b08ac18e4375845625b21b7c22b0df90d5e45a807082c7058c03842b584560ad21aac9df00e10d4e4f08070852f0a5c038434b875a01c219fc55d00e10cf65378070825308ac094432f958601c2190cc3100e10bc65e2807085a32a7403842af936a01c2155c78100e10a563a1807085171b0403842878bde01c212bc98d00e10946115899c80c7018c038424f851601c2039c22b00e5092e11585dc844f08ac2ef42258456176a034c06900e108861c0807084330a5403841c78456071a0e1c22b038501b6115806c842f08ac155421584560882101c22b044901ae035807083f3175c03841c5845607120e9c22b044d06ee12880708373095c03841b184560e120d7c5d300e1068e1258070833f06c40384189834601c20bdc1bb00e105760d7807082b70dd4038414b86f601c209cc36f00e104761ad8db9023a0a842e440b18ffe02c443b830f060a22fc0018892816305ec3ff80b102ba0d6c45f83091126020448940b1833e02c40dc889281632efc0588913033e22a40a5881b0cd2056c09c836f126201c455f87930ec21ffc06782e3032606dc4928aeb145223b419d858516920f4412f40b191da244c0c481d301621ffc02789868313060c0c4819f0ffe013c10188c302de043c077891c83a7074c32d8913002a01d416541d3833e06e600187fe833f22fc489819f0ffe0c3c0408876833f0c24449417b8cd2244a0adc99b12c635640ad415d811605720b1c5370e99052e3ff814b0192244a0a5c14b124a058c43b81b714ae244a0a5c53b1226058c43b866909ca12d42598d35124605040a58d5682c70c3c45f817310ae23b20aec99b1965056e69382dc8297258c693413983de0dcc4b18d591a4e242208ac3ff1769044e6638b3e8203021c0b78b0681ef0854038408f82c6359a03bc0bb0759019e1018205009e163a030c58b0371016e1278070803319cc6c88417009e161416b805a800f0c141878311000e0e5c026888d1116221457a804f0032105c339858505ae364402dca37136d00661888007060a0c3c1cb804d15ea2214027888b111a126402d80191672254c20280cd147218fc320866109d604440868c39111e22545a488c300c201c40d88203014a073c137826d11260e7408a84bd0dca225a030c19f0b6a327c51440198622001c182830f072e0134446888b110a2bd41c7880b009e016c03080ef01d6230c3c88c0312e6224c2c5888f00ce225c33780190456067c65b87650ec21cb43c98da9112a19840ad86e910fa0abc0ae82d1113e1a8c05b811116920f245e84019872e0134442804f118625cc2c5888f1806224c440888b00e20a5c0e781d71692023442b808f0192202c03b889509e616bc64f85af0a4e00643c68795128a1c442b185650bd2104c07380d10e96185c393828680ef0ddc2e14067910a230c3c889730b16223c601889302f62204446806700e2345c14b81cf0e52045459f88950ed219841bb82190ebe093c12886a308d2169c0058c0680cf179c65b899f02721d7423f851d04ee25143cd86c703a6109c341874e80c3013c604810d021e261c40580b7169205bc3c8828f03ae300c4b982970406224c2c58071030606044478cb700ee1d8443e8793073636a4139889502b61a3c1b0821d0c0501360168835106e20bc24c80f115ae1184600806718d62812003c05b06220c3c18287f10fd61fdc3fc87e7163e19dc471809d100201843f4882d13da0e6465f8c530fbe03dc07a8a6314e213cc461879d19261fec0038bfd0ffe16bc353879512861c3c65b8100800f101402680f501ee0b0433b809d100206c401381f900e212c43f78433085e294c52e832f091612f4003880280c30c143f387f90cee027440087f1061e1fac58f88e30fee016c188868102261f7c2798abf0f1a1e643c989450e5a1d8419087fb0a4e052c0388061042e04040c981b1192e2b4c2a0879d0ffe02dc1fb8b210b1a12c46d884d70a0904063f887eb00e2018410b829511c6149c33b81010406))) (q (q (ReplayFast.packedGroup 6 0x154c2f8848e8bf7000c44745f782e60f8a2fac58314ed17ce0c682148bdf16046ca45ed85462da22f4c6ed0fad052603181488bcb03244fe45df875e16b2194c933065117762aa83af0109176e24c86148bb30d5c1c145d789321154459862302c217561f585168ba72aec45c44c5898a140e0b0851686c701140628110820b0e4c082413382660d8a0d8c133036105e60998178831f04cc28140e182660382039c13300e501b6099806c825b04cc096412f826604ba095c1330255037609980dc8287050c0c741498292063a0a3c147031d052e0a5818e844308840c7416d82da063a031c063031d05060a0818e80d301a40c740c5818a063a069c0d3031d05d60ba818e82e705cc0c744ff89fe063a1afc35f031d0dfe1bf818e86f30de40c7437186e2063a060c0c1031d031e063818e80d701ac0c744fd89fa063a091c123031d173e36186f28b9b1b0c37745c78d861a6a28bc6c30a2d146636185188b871b0c30340858dca02122e0c6db010916ce36f80848b5b1b7404245ab8dc202122d1c5fd0109144628880848b4317fc04243b1876202121d4c3a901090e9e1d38084876b0ed404243b7876e0212286c50d0109144e28980848b3b1804042439f873e02121d2c3a50109165e2fd80848b2717dc042458f8da202121d7c3af0109162637580848ae31b3c042456b8dce02122b4c6e90109159e33680848ac31a4c042455f8d2202122aec66f0109155e33880848aab1a5404244d58d721af426d868b08be0044004801307dd07f633f81fc80af0d0402b41458c8a0512005c53b001511c600284d488b309f4238415f8cc2057a122c5bf0489014e016805284c3190c13043678cce0d9a215c45908550ce63348338849b197c12645538cbe276a2a8c66910610ef624e83bc8a9b19a4557454b86ca0f1a28fc6690a3d151e34c8948856f057415b414f8a9a053a18ac66706290f7e33083de8873197c21c417d8a5a05f20ccc1b7033108ee11d8520803b169c00e411f8e2e047a2a2c52f1ba50a9615289f48a8319a45f9453f8cd2337a084c3ff02110bbe32982ee815719d405545398ce636421d6c139075914de3338c788a63197c6c4452b8b7632a2294c677165512e618984b88a4307ec45b43c7878e218a28fc229119911be16a846e89ab02f426a451d89c222ca18cc2b91b020c6417d44438cca110c2a94501918605bc6a34365861e132a18dc365031d07ee28087f7061200b444541c997ca1a8205dc04f114e043407581c9124e07bc05d890883931a7448784990cd201d46de81fa8177013c0da877f01762c5a0dcc1b505b9016e0e4805b182606e215bc1390432016a109c6ff0e1a1bec10982b7063505360a6818e843b0a4c1ed85f904da15ca092c21d0249146e2458b648a1314c40d689c086ef0e141bb44f98cd204e41c2437792c60fca183c6690229060e0c1865c85ff0c1c0c742438486169202ac0eb00a9070e3d384030cca14b41bb8ae7147a142424d81c30fca1f9c0d6893f1a6613e20e1c49b0f4e19940e688d31672217c26d81c30cea0bfa284cb4b039a2c32282c0e907960bea27cc4db096d13d61608d6089e313e40c7403f84ae0864535805a804319d40018021169205dc0f487410cb2196c2bc8575147217e42c94021819a00fc088874100422aaa277cacb134a042c62a80bd0ea913b6210886889d704cc2824411860a0c4420844d38186035c3c344b1911a22143c8849900e909ce2fc862a83a7074c13944838b7632a412189d088cf191c32a86b6883b2ce445843fd860a0c3c43f436b88ce217a14dc08310510846003885e83ab0fdc0c98a0081ab03540c7414f87fe152a03dc82f097220a41b9883f0536109c09c835b104e08bc3c987610f1a1e6c41a807b19ce01d42768675106e22cc49785070eda2e740f3808519fa360208cc2b905121d0203dc4b910520dcc41f829b084e04e41ad8827045e1e4c3b0878d0d0220d441282b3083a20e43f0807b0a4e1c1c275407b906a01ec22a883680f720d433484b9105204e4412841d09a60cc41b9883f0536109c1ad88270fc2045406780e500f602146738075096a1db41fe82bd17521ed203dc2b3045e1e343cd87310e5e16cc3d5882b17020e4c0a78c6312b208441b581d502321c6438e873f00f613d424182810bd5107641a81cd0fc10a6e41784ef010a12e4414835b104e0dcc41f8139106a0cc4278829b107210744e788250f1a0e4c3cd8ad10a0e22cc41b429b839a369414d441d89e219d415c882f0b0213bc04284b910520d6c4138373107e1a0409c84d3026620d433483311072273c3c6879b15fa1074044836f038e309403a801f0962126c6d8850489e312e441484f1104a01343f044f1905e20d427887e1039a20e2278c4b910520d6c41382b3105e13bc0428373107e1a0409c88350662273c29387930c7a1f843b0849309d513be41784b910520d6c4138373107e04e42698835157e1e4c3b088370932264c276c7e109d719a406781cd096a20e41fb85b515011356074805489a7063c1b884d1897220a2179c42908620bcc62740bf857236ac33b80be899f064c53e81a88973305c1e08d3119ea305c1e08d311a860ae466940bf946602fa024c049066e1f6a252c21904360f8a064c0c9031d056e0ad818e880f101c525446f8cca100c4e68c1488a7) (ReplayFast.packedGroup 6 0xd5e1e8836484431984064822107d60d5a1fac49909fe032425943d183f60f0433484b9061204ec06784e507a2013c0408b39021a2cc469480eb11190f460fd84b9078204ec0408d44843b19a410e84c109322f8441b43918032175a1b6c2bd034a0b92195c55106031f4c281427f991e2462051c0cf0572028a139c99b081d099e0d28d4a843b00146af42118616223a105c557076a16b20f2c5610abe24da0e9c5570bbd071615c8ae0830f0c2c5be40f981f22d9a0acc0cf0cd213942608c0e82ab0ea41d3808c824f05443f540f9860a2d2a070c58303c2081206ec6670a5a24fa05ac557074a16ca054c27f0fcd027e2b386510ac2157c23a856e80a31bb400d85671282164c2d685c107520e9c1d28625011a02d40288a4d007a135c2dd800908ea004400983f50ade15e42c181ea80a3006c2b386ed1282164c2d683a9073e0e9431283a7011a02d4028809f0bde239204fc6610bfa1ae42dd888280a31bb400d85930ace25042d683a90c4a0e9c04680b5074a0e7c2e0821b06e60f2402885830152145404f86610932220c29585f3154d027e05a86f90b76120c31784bd013e043c3fb40b58b96122431740a98036159c37689410b2616b41d48625074e02342f7845d0b82135c26f850d12821bb41c8890c80a3006c2b386ed1282164c2d683c906e6086c1d48625074e02342f7845d074a0e7c2e0862b024218c42dd86b3013e220c26f850d083215cc17981eb04a2082c0158027022229443fb401b8dda10842c080f906c2086c1b981550036241c02880a90b0219d445e80b5001211d40088444816b14cc115852a815302d4054868b12f6343c35b40a981521be205ac6ab0b761acc44180090022004c339878680a3006c0aa80f906e6086c1b084210b021bb422680510c4a17bc318808d016a049c070857303ca037422a8c6903e9049e07181df0aee2432071caf519e2208a05ac1e9117a0e840e940518d1a0554028816102b202d43de80e280a3014424d80e3893e2432070c41f03fd0146210805101f20dcc06ec00710e101462878a0e803710842f8801b090e014420b8475083e07fc486405182aa1bb400d86190bf21084245808d090e17c402880090d1a1adc33080dd0a1e243206ec1550bf2108400d848b011a121c2f8805100121a3430c86ed0d6e191405a86610c7e132448640b582c2038a028c1550dda006c30c84670bf21084245808d090e17c407c837306f202a406e80510022049c34684a309d2058405a40518dda10842c081550be2006c24584870c3217e404685e90152038437c868d08921adc1b6899503b60142070c0a90df22434077850f0655037606e80e10a722432054c66107f61ada00dc5f102aa03e41b9837908421bb400d85cb0d561acc30d8187038a113c1f581ff0936101406c8c450152115428c8b5702ae0f820e2c1870036186c07c86b30d56172c2fc85f102aa0de410d84210dda254c5a48073089e235c24d808d16ae0f820c3c4210b0205542f4801b0b96071200dc5f102aa17a421085810dda061c00d81c58856087200dc6ed0842160407c837902aa17c428d85f5030e18cc1e885f9011a0dcc564842b121a006c2188051094203bc070810a80371004235801b0859061e33086b70ca61a344d3415581f210842c086ed0d6a0554149827282ab10840aa84f70a0613ec07c821b06c2061c10a852b1361061e210815509ee13ec07c83730b02004c2f8852b117a061c2b98211084203e41b983051add055607c8379084216044868673082e2bec57c818e81f310840aa841701f105560aa867301f303e44864155884216040aa86430ade17e41338b49038a110437687c701f20f8c310821c84cf03e43fb421d8852313c2184155838a1a3437686bb09b2099c0aa82f30c0a10843768581043a07aa179c5351629055613380f90842077c0aa83bb0119055615186ed05e605541f142f38dda25543fb4267838a1bb434686b901f210843e385810ae6186417941c58842160437681c504ce001424083010022121c2e589070a361af42fa85f908be10b4028847303d60db435c86510c9215d21b6c6430c7e15d2180c68b0b760c0452241c588421bb43e385810a6a1354301856d06da004c24385cb118a146c2fa8633007a191c14e82930c4a07140c882030b921ebc1ee456d8b02061c2b6852b120e004a301c4d50a6a10842c086ed0c0615cc2b781870c7e14ac46280128c0710842c086ed0be2004c2e58af90d79135621086ed0b0219043458013090e172c26a8429090303e4210842b882e2432133c0f908421bb42c0860304ce0db40048421090e160437685cb0d7a18a407c87f7008a10aa1b6c68b0b761202133c5810dda181c245848700121a2c2f885bb0a560db43158267042a0a72303c5810dda291c00485cb080218a42b684288c071ea407cc4210dda19842fe860309f603e435c85bb1362140e22a8503116503e637684210c0613ec2fe85810ca2192434584750022002400985750ade09bc30281eb05461e1c22a801901f11816376847303ed180e2fe866119ee1aec4d08c908bfb19845fc44218dda239433085fd17f210842e585bb126d108637688e5084217f42ff803d0d7a1a2c300c4fb126d17fe3308b4d09f613dc5c784470d7117f6210837310d1123e0f4821488bb0ffc22e85c50af6)) (q (ReplayFast.packedGroup 6 0x125410941178aba07cc2138079009e02ec08b8121039e019c46183d71a8d048629385630aca178420980e7010a03443a585070e02059429141178aba01e405d85270b5a16cc2f085130ac6230c0e7806680030e241cf825905660a7c0fe8959022e0002036c099000e21bc0368193024221c2024c00302ee0122090c661128201e4027855d09322ce409080670316060e3c480eb130d04862ae89410ad20a844618155050501b605d81f30132109c003807903ea15a404782590006217c159886f0cc225042d8804f14521d743b0872f0ef621c42ae8499167204840bb8b4900da055424c855d0cc225042d985ad0a1a17842d0861101f2268423e84fb18ce11aa090c00310be0cdc087878901ca03bc46183e107120bb40e78067030a060a04cc0bb00f2013c0018527054616242c68dcd0132370c0a881f112e6073c0b7819307b6165c31581210b56169c0ce8a290eba25142b2841304f60dcc0da82d906ea089c28a855f0422112a13dc04f19f20942108c55d041907d6027817302d207d4063811083eb001c43741698192215a0a0c1730ad20de41ee82110bed026615185890b1a05441f0407980f222c403c81410132135405d81f502d1082600c852083eb1fac0bc8521003222e20bcc5b10a4e001c43187eb02f223041ac8521019e19a41df4179800e218c331804f0a42033c4bf84e5096a2ce445c80eb1a520af41f7416980f21fac26a81790162050404c81690282135403c8179016215ac29081d9809e02c4067833b07d630e448581f482f3135418d807989aa01e43f880db86120daa040c2bb04f501e605d83650282026426a80790c1a16c4040832d0dea20040ec83090a421e543f3871109422fec24381b0810313541b2804f06121484067808112fe139403a8b311a5203ac481407981760d940a0809909aa02c4152817900f216d440040798b1a148406d85670b262cd4207807881b71484334834d0a4e200409387f909420ae41778ca1076a036a0bcc4d5013205041b282a5016205a6290807f809e163406786690676020461c86a91b620a440bc84eb041201fc24583bb06ea07c40b442a581620a94196c51b024d0a962b586630b1a013c29080cf067613941f584b318720a444bc81788507144c2d941f5854a05e20a8ca1503e105060a887eb02a2050426a81f50cc60dfc29084ff01aa0db43f880d51b1d07d66c5815182a20cb40a0415182821a7426a83650cc60dfc063836d05ba263c0da8449087e112c14186f88283026426a80bb02a202c41a88141100216d41a78d8b0fe2148433480d503ea149c1dfc4e5194107d606a859300f31fe4334849903ea01e425a414189aa0d441b280c70a4219a427283bf02820efc1b584d4877f0c241a8436b805a22121a8c7eb09aa0f1c06385210cd2139468c840711610c6e0f983bf10c5054605d809909aa0d441b58801061e1f941a7852101aa0c2418d81510fd21f9c0c98ca50d02325c0f089ad0ff10dae3f5835189aa11b4187836b06a2148218dc31b19dd0d4606384e50cd20c241a8814186762ce42598b3102822a521a8c0c709ca0d421b5c02d06d511b629080c9000e218c33484e51a3212cc69a81410221101e19d814109650d4633480c704f6101c64e4297839e0bb20eec66114a21f742db84b6802705743894011802600420ecc4f306a21a9a04cc52b09aa132c1b2812702ba0ae40ee8521013211e420783b503b20234236829682a3035404c815089970c3c18484cb02ba00b42908669019e040c1718533857a12c2295c4d50fd614841db815d0cd2033c171810309ca107615e841d0f15063e46286b9031e1aea28dc55701390fce0638b868023002400883f28a330ae4660450f87ee174a26ac4b909a9137e074843f089213ac3e544d58a4220a43f584d51a0a136615c80cf198113565f3882889931ae44628595044909663db886083db03b412c81ed05860bea253c5670abe168c2d644a38622218210bc56702aa085a23cc6690aae11e404444a18cd209cc5c3444182ba052c21543b78882218a1dac3b7164d07762ab81dd0769127e03d80cf055a3422244c30b0fcd121e2f081d28417168410541d38aaa074a062c5890b0217bc09080c488cf05542d642ab87ba0ea415540bb88ce22ec05d8364890713fc330849913fa140c069868d07721122240c39f0b59119e3fd80bb10e60c4418285fb1071113e3468c98889b18946ba44458cb60af46d341fb857a071a05dc1fb11761fec474890f019e246405f888f061602ec41c440d8b120dc40b983dd07c60ea4312439d85760ec2035c4fd00d6053218cc0d505590a661d28557063109fe1ce816d02ea0aac14c4211854205520c7c40d031d07ee0fd87fb042220e41848081111d084610882b904fe1fea1dac3b505f10ad618d8555075e177419382b505f1101e0da82dd008605041a1427f819e09fa1d8c5550762101a220c54b1b9510c624d8b4a885b0e942ab85ac85e3129c2058bd511bd05c62978477037e05c417840c58ace164c0aa809f018910ae06382dc88530b2416387888487159c2d1855f048615e2210c3a51ad2247a153c2a70b120f8220fc8ef15ae247a10bc0c50b5a0f842ce8216818b164c2c485ac80d301a4062814c880f03dc1934405880e114a12fc25f1691100644a83fb800620021e8cd5d0299) (ReplayFast.packedGroup 6 0xb3406b816100da0c2c02c837104460c64042405984fa16c40cd835909e636a42f584590f321e4c23f87230ec208d411b85a90a86096c02c80a0810b1fdc000856701ae058403c830b02da0b3411183a505720bec1b882990c1a07cc0118173018e35a43a0864107b2021404b858f029a050c15a81ea80db035c0b6807900da0c2c083889508422002083c16d0cd201e42b4818e80db01b448a816d00f215a4331810680db035c0b6807906e2065c33480d506162e1c44a856900d9065e3fb80d703e605b403c897d004502161ec808507da24cc1248146831f058430680d703e605b4000856700f2250401e837304c223142648a4d053208942d685c107520e9c12481b3057a065a083c1610c1a05b403c894106e6063a036c94100d9008e1b88173018e0b8467582dd057a071c00f8023020e05340a181eb89ba29a20b0c16111da05843ff816d02c2244c06b800100f20464185889282c305b4000807902c21fc403c800102da035c0b0830b110a06d447341618b12164c062862505260ea42d5816114aa144c3fc810b019e003206bc0d70fc205b406b807b106a19a418380cf03932a5422282dc836b0e946b44121810e1f8206bc0d7024200040b681b50fe216143fb87f911660b5c20b84990a1a150457c84ea836b01e4000816d0196239433480cf09ca0686473819d898234d4080811111860e545a440cb830a033c0658453121906162c2885716920a3c12f412180f205b40ba807902da0dc4063842b024205b403c80c702e6215a06bc16d0002159c03c85691282198c01e8a4d06e6014423282610532132411285ad0b820ea41d38249041a06140c781b3057a112c06b81b9032f07ac122418589fe00320b6c00100f2001c0b681f301c61f941d2886910e2289432d845a82db001c3f28007104600044348871003221ba0b2c0030fc904d60b9886f02d221a208dc5550901045e41a80031115000603c80bb0002045c08d813502ca02644004165859a05944008bc30ec21e4c3ff822f04d105961b883c10c1a162414c830b00bd04d605d811b022e00042938079078205b421385b1030a20046d4835909e61fdc3fc878d0f321e4c3ca87e10fda1e943f886690aba126439889450e0a1d843888ca118e210d405b840f0186064c0cb84370c6e13343f384130d020acc0e88565026a0bac0b281fd062e08b42f1418580f2000408b817586e21f843fb80d512c6329416e416d8b1205b429387e1100216d41ac84f30fee1fe435387f10cd2157424c878d0b1a32844a2840f086e06945628d39185905b63f0837102ea0a84461815502da0f720bac37102b30f6c0ac83e28237045c00080790ad20dcc14c8489128201e408b83730ad2198c000811b02ea06540c741758ad2250452684ff0fed046e2b48941007a16ec2b48941023629320acc17502a9045e000805c821f1f9428d8b0a80bb001c3f240018002017420d830b11ca239c5eb888480bb000402e882e81fb0dc4215405d80f2000c087805d0002106c0ac88e50cd2033c2728117077a34d407e415980f20dc4063842b0243087447241178aba14fc4ad850d02b2117c275410f80f201740008569001a01e433180cf18c2242432d84c0810f06141ed8d9707b9017603c8001082221a2000c0790176045c04385b100022db43b0830b0f26017401c8da9123e02fc44a4039859a0dc40638223074a0ab401c405d8ad2198c1b98299001a263c2998c608003021c05d85b1022e0004293810f107e01741ac8835106e19a40678d9c80bb0004087883f022e01ec04380bb0b62149c215836f099e1d843c9805d04c5043e08b800100f6021c30680790ad225043318a4d0992043c27f8834821f063c144897508cd021e08b800100f202ec090819d0342021c49880998b6a0d642798c9f1785021e2c4820f0616062c2ab83a5017e026408785ad0b56021c2b08514831722540c5887c834315a44a08663149a0dcc14c830b112625042b48ce509ae06141ee83db0b5605bc516419d8176000408b81210a4e01e4213807b0b12083c2398827104a0d04159819d107e16d434081c9001a124c33480cf19410676000842700f2162408b807b1282198c5d0803d118a16ec5be84f71069062e1a084f30ec506161d4844d02a9048603c8173081a0dc406382dd12262a541b181fa822f000403c800701c621bc43883a508c2116c0788499180231aa087c59701330e942ab8b49054e07b4046406d89fe0a32000c0bb00f207d40f98099084e000403681210326043c33480cf09ca303c0818dbd00ea0fba087c0bb00f207d40f98099084e000403681210326000c2d8804f0a4e003411d87c9111624342798da90aba1e343c987950f2e1cbc4a287610e221d640e8843501ca045c32a86410ca615c416f84bf07a6104c536806681cb01e4001888b07120e7c1e783cd1142043c03382b301ca0a5a090c5b1009e28a43b087931b5225f448a891f12fe033c27280eb1b7a01d4167406d80f215a44a08663007a29341b981ef08ca022c0c7896308960892000c0bb03e6026421380070b6201e40fa80030a4e1ec4432885f00da21e41ac84f31b521e343cc87930f2a1e5c39889450e0a1d84388875910de21c40e88a290a7a10d40c9819703420fdc00081170cf215542b0855f0fde096407c80b7053e04d422881650dee)))) (q (q (ReplayFast.packedGroup 6 0x149c00d80010b621d743b089450f361dec59f81d1086a028a033c0010036179c30680bb0b621a1c1c9811316e6073c13a8066816f0d8467d8c7b043d02c600d8001017616c42128a2904ee0a043ae8761128a1e6c3bd8b3f01472844175847f11e900a652584530052061204cc00106ae0eda04ac26b0b85020605d801b0002179c2d8875d0eee1e346388231144500f64978482806b05cc0b4402b83ce360200dc01b0ffe006c0588035097222fc05d802b122619a4213802301320c2c4768119112500d600d87ff003600041ab88bf126200ac48986690162318418380cf0cb603aa00dc02b012a006c01e803501760d640008a830f261d843c6879b0cf616d402b86690102028c07e819b1796150c29283f7016e1fc4473888501e213ba05bc58100ca176c3fc40658cd2033c25a811900c9028e000830b0fc220bc03d8837152a195419540818b6a026451487e100f6064c38940578fee20d4472830b121a02fc445403d806a02ec1ac800115061e4c3b085b5007a015c6df840f00ff1394334800100fe06843f8407f8cd2032c3fc86730a06105c1d940578cd20a8c05d835900022a0c3c987610f321c143c6879b128a1cc427985b50a4e28a401983e70a7a064c1fb8a59181e2ab43f487f1016e103c2c682670fce0e4c11c8057026d00f615180bb0fee23942c68c5f032628a4065403581760d640008a830f261d842da85210cd204ec0678035007a03f40cd83130a1e150a01ec4b9061620a201ac69d00fe033c06b80810361006e015897d000200d4072803d01e603f4051801b122a107c44a40f392fa00f408a830b01ed00f63fb880101e61bb452682470079028e015897d0146041c48a889505722a52083c2cd0dda0c8c2fe847318c2195467240a3805602ec04a835b06e62454051818a81fb20d43f0807b08f6209207bc97d107e20d441b8c61019e1264075c2bd1b4e2422072c035005600041ab8521027620a406dc0cf0616026e28c887e806b00ac4be80950476026c06d8801006a033c0c284e5033a247a06dc1f306e607bc0ca808b12c6103c1c182ce806b0a8c40080cf09ca247c29f84b51a6a117c08684eb01d6135c01a8d291b86106c60f409b80020d5c015823b12fa0254460813b1a320d1c0ec88b0812b00ac04d8371018a025406d8669055a008c05440db8056026c04a80c506e20f043fb88350046191c1858ca700bd0256062837105ba069404a866909ca258c6d3409586e2031416e87f718a205cc04a890c818b031c06a87f6813700ac00085210276031404d40d7855a19a468c896301a30b741848d10818b000406280a10275031603d83130535028605080db1161028606a84e50cd2101a04dc0d501360a6c189849e813719a41b684e512c6369c16e409581d6042a03cc41715b100ae03c800710ee026c3f280bb00020d644e787930ec221a401f85b50056208c07180991ade0252015c0bb054616340278dc304a2064c01588711452292a04dc0070fca001c43c800106ae218c43b86ed0136038c239886910de21c4330849917ae2ce44e1827908b609b41d183c9063d026e003800106ae218c43b887900f221c443482a30006374402886ed0b1a013c6e68dc302a209440f8826f12aa0f6c0028027005618ac095810d085e111c35a86ab097612f4274409590de2f5c4384079800e1f94003803f02e604d4071886f019201de643810a807f0d9443140398276000200ec4f109c6051a008c55d0ac214342d9400180f2000401f8011003a04e43fb87f10cd205ec4b183850f3900761d6813906162cc454a890d036a222a008c079007e000409c80110fc21fdc1a5866904e50046000803f00f2007401c801102720eb404a8abf0f1a1cbc03b866906ed01de03c803f000204e41d682cd0646239441a804f019608640ae807704ae03941ec87a903ae2d2204ac3ad0272307454a809511420e745a44097822e021e5988a94803b04e42c4801d024100e60438001007e01e401c87f701aa0f0c244403980f200fc1858038810f000401f8079010b02143f087f701aa0d2a042c139088203f46bf8834807f01e401f81f306221f9407183a510e2116c2948647058628c4437406b817a03343c4403f807e0174008869d000201e40038823043201ac0428259073e0d741578b4902de0ec407b842905920c940cf812d06d206ea042c011017601e40008007104601ac21385af0006217c10c87b109e60f041a28681157e1e343c9879710de21a44a287610eb221c4027855d0032149c64b81d10326019c0e785650ac6104c068895b0bd6141c0b3852280d7000c10c83c10b12021c434804f0b1a37346e1808503e209bc0d183aa807f000403c803f0b120174003806a812b20d4450839f055d01ae0b9815b104621bc15780c902d20554035848d00c6328a01fc15b007e056410c87e08023000404b801100f2200419c8914807f05640b982aa803b057410c813907320f8c1cf8155023e025404d82b70b3600fa008c00100f200744a080790ad2000409c8663118a0e042fe801102bd00762b48941003a00f204bc0a1012e33b4050809700f220fc1fd8c88812f000403c85691282025c0af40a1922a1fdc04bc079000215a412780e30ad21294197817702a902162c9829d018901b60ad827e80b3056c10c85f6800301e405d800102da) (q (ReplayFast.packedGroup 6 0x1074171400b803e005c00581f30616038c09c83ad010d002e00f80010176005c0098823043221c424c803310f2198410d8025084e00a4434804f1672060c0c489730516073c59f87690ebe1ca40dd85a703f22e3400581fe8067005c00f801310e2208c00080bb000a19ec27980290066109c2d78c5d0d3d00ce00b8869009e3734052817f033e060a014c017003e00a4009c4f9075a04e400989630ed9007e00387f70072007c00b87e5027200ca018c01710f204e44be8cdd1715007e00b8489078a007c09340258dda17fa00fc1390fee258c33481a9070a103c16e4005806a007c02c80050a42005c01284b905d200c2012c01f004a01660028521002e0a6c431815d0cd203540a582b905c900d6187801f000a020c1748001072e04ea018c469098d00960188000803f00145f3800507fa000400280170276007c220803e803f00142908829093e208a002c01f000a01fc138400f90de0c4408b4005803e005c00287f701620e6c02e4005803e005c0ad800100da05cc0018295004a03242e683c3053a0f641d0871f0746018c0a6814309e204c4002800f00b5009600b801f02e601b4000815b00d1007e00b801f0fce0c2c04283f8803f007c0128098803f005c00f8035010a0f1201ac489003f007c02c801700ce021402f8305019205cc00b815b0002208c43880350932106c0888d3507a218fc00d405f802e056c1e0805f00010246185822280b31fdc445830b0135007e02c8675003e027403fc07f00060094255886e803f016433a801702b6000405080a301621f8410c81e104fe17342c880e10156160c2f6801f031202444f9871f079e1e7417e80af029102c605880d5039502c600b83c30395028e00b815b000201b40b9800301920cfc1e185cd053a0f641d0871f0746018c0a6814309e229a40988acb18960c82050c059002e056c00087f700da05cc034c5cd053a0f6438f806311ae239202cc0590142009405b87f8804b198427f801702b605cc064814d00d2028c0128a51096e194c2ec40a38192198427f842304420b6a050c0590133222c1c387f70d3a005c0ad80c512fa0eb414387f480b3005c0338085078a000400b806702b60f0402c805f80be02644124059802e0214182809b019205cc00b8001104621c401a80590932173458388750339026e00b8001106a008c04cc0590c1a173204bc0d301821e72048c4fd09e22c32033c3c106160c44033408b802e086c12c83ad0cc604fc4c7889a810305dc335407f818e0cd2014c82310e200a44344067844621fa032c8711646128a01ec0cf078500ce3348091078500be323834301fe301a011c427002e148441a8117060a21bc1aa88e480372bec00cc4c5097d005e01980170176006c00080191a5a008c3fc87f10a06147419540238176006c00080190616005c0198669005e07cc25c8d2d0336033c04d80231b521e4c3b08a0107ee01941ea84b48067019c00bc01b005e00640f984b90176000418888630f6221943f2801710c20c2c42f8b2310e1006600c87e1012e00f4045801900661fe43f8807f05ae103a019c097003200f4000802f0cf6006c05d85b10bce149c04089450f362a6459f803316f22d74073825d0a161d2c3808281179e0d640ba409780320172045c7f7003300f400c808b019e19a404b807b060e072204bc0030176006c2d8860d000200bc067866909ca025c442869d0b9a047444e810500fd025e0c280350a4e0d64650408b8032019e017801b0c1a000434e85cd0019006601e80670032001c411406780ce00f200cc001005e19ec05d801b0b6213b401a8da918ba001c00c887080cf21bc1828116807b1344000813b000e00fc2908669019e00f468c84a1131e034201ec0bb003600bc000867b0a421a74003803f019e1394334833101422a6c0d8879305761d8425a81d505c500be01e801b000202ec306802f1a5a019c185808b11de173444a891f082e003433a895b0a061384195408b8176006c0008d2d0116080418580bb003600046968885111a175c445408b86e6198c0f9898f01160ae4059833518c2009c0e3817f0b71022e185888b09620af454a4067805e02ec00d80011a5a00f41ab88c1116222e429085030d1a0caa017c00106ae00bc03388c1080220fa033c02f007a026403387e1104a0cd4059802706e6025a033c3730cc607bc03387f90cc60dcc0f7806703ee19dc3f340678006263c0458790805f0264017883f11de200401e8001123e006c30685cd11b61f64014811d016222ac0c98066805f028c3f080a3013200f41b981ef005e2434269896303721e1a017c1ef06e6032c3e487c10932258c03a802e8197198c1b980cb03260b7c32781f6819702dc3f680b0816f19cc0fb40a3807a198c04c8373131e03dc01e866301320dcc4c7800106ae07bc04583e5005e1d543c384530162064c033823e8133000401e8357003602ec46088b1105222e409d86631a322e240bc820880d70fb41f0403d8036000405d806b1a5a0c4443c88690616217c437866110e200f456b849908aa140c07a84f707d60fa406c406b80d60264003882302ca217a035c06b060a21a2035c00105d2026400d80bb0b620e1c18287b110ca208c43c88710cc212641c885270162064c1e2806710c2028c29e83f7096a301c0ff806b09f602dc07c40a38176) (ReplayFast.packedGroup 6 0xc4028813500ae040c3398c5900920b2c04d804c80ff041c005817500ae040c08280ff01d630944738049801602f43398048809b2cd40ed85c304ca0812024cb030202175200bc01f001604dc071801f06c2006402880010016040c0ba81070146023c20c8049010a0284356848d002e01cc65185c91362040c08380a30002007c09a812911b204b404a8326802f04d4064817303ba005c06240498206041c0518361026a002c02b80ff0d7e03ac27b83ef018a012416481248033002c08186730932004c06880188003007c026807f000202240ad815f02860262000c01f02be013433a81350016015c0818029021213dc27d800100da05c44d84037806e063a026c01f009a056c57a4019820619cc3ba8018809b040c026815f028621a2009c0570936151c00980d108910266186882e8127040c2ba8bc10add00b6016800a80e30c3c61a403f81ce0e2c072400b807e01c428d800a811304d40bc8c34807b02140508cd48017002c01f80571b9600f458f4083826a05e406e849d02720384089407f8206013409a805700fe02e416181e702a2058c21883b880ff040c0af8159009a19d41c18789058a0512038c7f1003a1fe2029c56900e101360af815902ca057c09a8057015a05ec35f83ef095a0a1a01fc7f90fe21264311816c803f001c005401d8602030200bc49b06be048c00e894e80271a640a5400b8016004c01f82b900ae005c00f804d010601fc067811d152a02240ae808b070603740298555036213f40f240838206015c2b0849b127d01fe15c8017003e01343f8405380ae037425b855f0189005e15c8057002e013409d80cf023a323c044841901160e0c06e8115010612d2026c057028603dc07c817d012605741c180dd0a3e16641254017857219d408180f3030a014c00b8383027603740678023191e03a420c8a45126d005e07d80f3057219d408180570116079c4578191002e049c2fc804d040500fe009803f11de05a4400405380ae01fc04c809e807f002c00982ff0572053433a8057007e0e946c082fb03ce014c3f880cf023a137a029c2b9003e015c0a180930706037428f855f049500fe005801305fe0ae402b803f019e047454a874101120d6c03e808b0706037407485c7025e014c22540e9823a139c224805381d210ea01fc053007d045633a81030aea15bc0f4859f0b8500fe15c814d05fe045401f810309e61ffc22c87f10bc21fe407c89b880030bc4000418f88ba00020c5cdaf00010626202800081bb0374000417182e200020c2c4430001060e1c6800082ff08f4000417d8a1200020bdc2bf000105e6158800082eb11bc000414f829e00020b6c2f5000105a60e6800082cf0c540004165887200020b0c2d50001057e0d7800082bb06f4000415b86a60002038c071000105660df800082a706ac000415188ee0002084c109000105361688000812705f40004005800a024a0a5c3490001052620a8000828f06640004145850a00020a1c767000104fe1198000827305140004137849a000209ac3ff0001029e05380008263054c000412d84a60002093c985000101be0378000824316f4000411f8a8a0002030c0610001047629b80008233246c000411586060002089c5310001043622b8000820f15fc000410594f20002081c52d000103fe3d9800081fb154c00040fb86f6000207cc57d000103de3d3800081eb0b9c00040f38af60002075cc330001039e4ae800081cb118c00040e181f60002020c0410001037e5cf800081af274c00040d38a9a000201dc03b0001034651c8000819723e400040c588120002060c0df000102ee120800081730cf400040b7932e0002059cc93000102c65fb8000815f2fac00040ab96e20002052cb930001028e5248000814316fc000409f8ab2000204ec5490001026e0d3800081330704000408b835a0002043c587000102162e880008107153c000407f88160002036c55b000101a6297800080cf17140004065836e0002031c6670001017e32f800080b7100c00040598b16000202bc6650001014e000830305d200042bd81c30fe100fe000866500f62e2c000807b12c6274a009c03f00161f9400086650025013624d84f4807b000433a80b900a500e6000852d0cca156c12184088047000406782a88017008c005803100020734442803580660c2c03d403386ce0002018c001019e14b4332857f149206dc0378dbd0879002e3fc803100161fc2018c001036e1e9c3f840238fca038c000846f10d1007e00085670a5a19942bd85930886027c2b78c590cba106424e8b60802f00042bd8ce8801700042be850905cd001629d8001800a0d5c0004005803e0014290800b1116045c1888521000621bc02b85208017001400f83050a42005c4378139075a002c331813f0fe9002e19180010b9a18341858022800b007c005800509b20eda002c01f00160014012c3110099001600b803d00020014018821b06fa009404588770d0e00cc43880010176126433b80f117ae130c2098507153225845bc4013805221c2002c017007a21c401980170006004c01e8001000a126433b80f117ae0194261841b157e141c2308b390f1a31ac3cd8cfd08b500ce00b803d198500a60018ad701e211c45658a3080270e6c411400b800e007c00588b909322f9c4318669019e005c414815d0206))) (q (q (ReplayFast.packedGroup 6 0x2434078833304de0bda008c00500be016c50980110a2900560b7806a802304d402f8499002e060c51840098032004c0018009095621bc004c00500120094438400f8032004c0078003000a04d402f805b02c200440ff8153014a01b41c5801b0ad20e942ab86b71b0a311c169801504160114103401b80220014004891c8027004c00cc7f7003600141b9801d00320cd405b840e80331fe402d8499018205b403a8019018600ec045844a8037001408787f7000a0f143fc800980b604d402f8499018205b433b84f709f6006c00484750cba00ec01389c2803313ec27b81870d45004602d8005010e04d402f86ed00ce0f7c075844f0021001600c8005003e05a4486401f8032007c1888870803f001400f8003003220da00fc01f03e6038a00fc019000a007c00c890c803f000403088368033001400c801f017e04f40278501028d007e00f80e3001f0ba4007401f8006004a00cc1690932034400f80190cee03c46358080803f000403080e2803b01940318149003e192c3288659179a0b8a002c7f9000a007401087f700c6016c24c80c102da01d4061818b038a136c275822908ca043406f40218fee007424c807502da030c0c580a9003f0194098401d8fee0f14002816b02da030402d8059002e036405880470166010423284330546124200bc0570a522c841d183a51426145a002c005002e0b340318371018e0fcc05780910015005e00b8004803319dc0788aed00962ec447b401782e6005c00988fb01920c4403b401782e6004c174811700ae016c06484b5146a0d8c08581110cb60e0c076804b14f6078c38f82f88027038c0ba8cfe800b1fdc002837101aa034a008c64b00110016002816a8013194432c806919a900160a487f9012e05b2000c01100020024002852105720b3433a80010646029c282811d059a19d40008323014e1ea41e5802a802300042908013000200444458035015100460098001020e00443fb401381c6000448680010fee0624472401180c60004081812100de01940ef81db013e2d2402183ee8017018c03d80b7131e1db406b82548013001c000886e800b1fdc000c0050002007c008867500ae0ae401780828003007c09a80050016004433a80010206004c00b8019083213ec00e82c3058a0b043aa80090142168c2d2848f0af1007600f84fb026a002c00886750002015c0818145005e335406585a30b4a15e40c081e9042a0ebc0e985dd0d620ca2005c00b00ae040c5eb849918b203444e14019800a005c00c802d003e04d40118871182e022200cc01f002200b400081350016015c0148569016a14540ab807d042d005e0098869003e001400b8013005a026404440178026001400580170cb60b0c16280d10ea9005e009800b000a007c33a80170e8205140bb84a9082201da00bc0050016015c00c865b05860b1400b83ef095d006600f80050cea004402b8001005a004c09a8023083200740a28019005e1adc1e58020805f04d401e40218016106433a82f903ce00841c1401d826a007435b803f0b9d008e02b8103005e3162008c675026a002c02b849b09ee0ee40a282c5002e1122002c0050ace007c0058011006e008c018841900920134300800b006201242b3804d018a033c09a8057096e077424e80e1010a00e2026c00b019e04d402b8103093613dc5dc814502ce05fc2244049820602841214037802600444734019826a1afc055808519a9005e066817e8027002c0ba8050802300142b3801f026a002c02b81030932034400880cf041a059c16740118016007c01b8103000a159c00980190932034402b813518b2004400080170266012427d88830142168c2d2804d048606341f880bd00a90136081810701fe08aa024c057180e02ac062403780ae0fd200bc2c705921d52009c49900ae13dc28680130bca255c00b87bc8033002c0ba8078802f130c077812a800b002c00b80050031007604280a10fa1006600b801110e201c400b800b02ea239a00bc01f026a002c02b81030ce6126462c80d1002e033c10682bd059d005e00b80111a19005e00f8019001600740088001026a015c018810710d200dc2e780fd002e1f44050813f0d6e04cc27f401780ae13dc2fe81330bc9004600f80170ad2159c00580110092013401180cf06e6318415e841905ba053c049404d803e005c2b38011009201342b4813500ae040c028841900e602140508883093613dc257809d0aea0bcc04940738ace007c09a805702061adc65e807f048613ec66a40518002007c02d80f901ee046408f81ff071d01362b4813500ae0d841cf811b092e17f446289b08093007c2b4856700a2000409a800b00ae040c0188175020e028c0478141083203f42ba80730ade12341378ca30b46055404688830a2216ca008c01f002e15a42b381350016015c0818c590092013403f80850142220c27b850d0022255c2f287bd075204aa03fc5670002007c09a805702061adc65e86b909f6220c2d184a7063a169203cc10301f201e407b404d802e013400f810300ae04d424c800b0ad2159c1b0839f0026121408d8497118a03d449b404d80161264068801f009215a42b38051000204d402b8175020e023c0a080fd091a01cc65181550022129c4414017802e007c00580e300930dcc0194017802e007c005817500fe028447381070016) (ReplayFast.packedGroup 2 0x743f840038002002c00280070012000c20d88e717ae0032005c005000e0024001803311ce0f2c6b44007800622141858009000a002c032800301762392002c0070009002600187f0800b21a4001c019000a000c0b48373014d000e00c8005026a004c001800f0c1a00242b48053074a10b405a80150022)) (q (ReplayFast.packedGroup 1 0x600083130006001400380db0003001c00084b9061200741b58004800f000c2a580048003000c002800110520184458400580061484001805d1a62) (ReplayFast.packedGroup 0 0x80030a41))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h48 h60 h64
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u42 := (R u60 (R u48 (R u44 Z2235 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2240 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u60 (R u44 (R u28 Z3062 28) 44) 60)
  have u58 := (R u60 (R u44 (R u28 Z3068 28) 44) 60)
  have u52 := (R u60 (R u44 (R u28 Z3072 28) 44) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3958 u12 12),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1012,Z1751,Z2850⟩,⟨⟨(R u71 Z322 71),Z4036,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1198,(R u48 Z2026 48),(R u57 Z3112 57)⟩,⟨⟨Z574,Z4124,Z574,Z574⟩,(R u28 Z1395 28),(R Z2376 u112 112),Z3328⟩,⟨(R u65 Z843 65),Z1546,Z2679,Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3980,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1070 u69 69),Z1847,Z2895⟩,⟨⟨(R u71 Z368 71),(R Z4056 u42 42),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1225,(R u121 Z2106 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z632,(R Z4146 u43 43),Z632,Z632⟩,Z1487,(R u48 (R u44 Z2453 44) 48),Z3531⟩,⟨Z883,Z1584,(R u101 Z2742 101),Z3883⟩⟩,⟨⟨⟨Z179,Z3998,Z179,Z179⟩,Z1111,(R u101 Z1891 101),(R u121 Z2931 121)⟩,⟨⟨Z473,Z4077,Z473,Z473⟩,(R u121 Z1274 121),(R Z2218 u108 108),Z3210⟩,⟨Z694,Z1508,(R (R Z2565 u52 52) u58 58),Z3632⟩,⟨Z910,Z1606,Z2786,(R Z3915 u36 36)⟩⟩,⟨⟨⟨Z285,Z4018,Z285,Z285⟩,(R u71 Z1161 71),(R u101 Z1937 101),(R u121 Z2978 121)⟩,⟨⟨Z491,(R Z4103 u36 36),Z491,Z491⟩,(R Z1337 u92 92),(R u101 Z2316 101),Z3261⟩,⟨(R u71 Z749 71),Z1530,(R (R Z2615 u52 52) u59 59),Z3778⟩,⟨Z952,(R Z1657 u92 92),Z2806,(R Z3940 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3962,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1021 u92 92),Z1755,Z2857⟩,⟨⟨(R u71 Z331 71),Z4040,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1209,Z2053,(R u121 Z3132 121)⟩,⟨⟨(R Z594 u108 108),Z4130,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u60 (R u28 Z1401 28) 60),(R u48 Z2385 48),Z3372⟩,⟨(R u65 Z851 65),Z1553,Z2686,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3984,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1075 u69 69),(R Z1865 u108 108),Z2906⟩,⟨⟨(R u65 Z415 65),Z4061,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1229,Z2150,Z3192⟩,⟨⟨Z644,Z4157,Z644,Z644⟩,Z1496,(R u57 Z2493 57),Z3566⟩,⟨Z895,Z1589,Z2754,Z3898⟩⟩,⟨⟨⟨Z184,Z4002,Z184,Z184⟩,Z1119,(R u101 Z1898 101),(R u121 Z2935 121)⟩,⟨⟨Z479,Z4084,Z479,Z479⟩,(R u121 Z1280 121),Z2222,(R (R Z3233 u59 59) u64 64)⟩,⟨Z702,Z1512,Z2579,Z3649⟩,⟨Z914,Z1635,Z2792,(R Z3921 u42 42)⟩⟩,⟨⟨⟨Z290,(R Z4022 u36 36),Z290,Z290⟩,(R u71 Z1169 71),(R u101 Z1941 101),(R u121 Z2982 121)⟩,⟨⟨Z522,(R Z4108 u36 36),Z522,Z522⟩,Z1341,Z2325,Z3294⟩,⟨(R u48 Z774 48),Z1534,Z2626,Z3786⟩,⟨Z961,(R u37 (R u1 Z1672 1) 37),Z2813,(R Z3944 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3968 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1028,Z1763,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4045,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1215,(R Z2061 u112 112),(R u121 Z3142 121)⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z4135 u42 42),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,(R u60 (R u28 Z1409 28) 60),Z2424,Z3388⟩,⟨Z859,Z1563,(R Z2698 u124 124),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3988,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1087,(R Z1869 u108 108),Z2910⟩,⟨⟨(R u65 Z427 65),(R Z4067 u36 36),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 Z1242 57),(R Z2165 u108 108),Z3200⟩,⟨⟨(R Z651 u69 69),Z4163,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1500,(R u121 Z2523 121),Z3589⟩,⟨Z902,Z1594,Z2766,Z3903⟩⟩,⟨⟨⟨Z188,(R Z4008 u42 42),Z188,Z188⟩,Z1124,Z1905,(R u121 Z2939 121)⟩,⟨⟨Z483,(R Z4088 u43 43),Z483,Z483⟩,(R Z1313 u58 58),(R u37 Z2291 37),Z3245⟩,⟨(R u71 Z733 71),Z1516,Z2586,Z3675⟩,⟨Z935,Z1646,Z2796,Z3928⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4026 u43 43),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1175 71),(R u37 (R u7 Z1973 7) 37),(R u121 Z3038 121)⟩,⟨⟨Z529,(R Z4113 u36 36),Z529,Z529⟩,Z1379,(R u48 Z2343 48),(R (R Z3313 u112 112) u124 124)⟩,⟨Z795,Z1538,Z2642,Z3821⟩,⟨Z969,(R u101 (R u65 Z1698 65) 101),Z2833,(R (R Z3948 u12 12) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3975,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1056,Z1813,Z2888⟩,⟨⟨(R u71 Z364 71),Z4050,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1221,(R u121 Z2093 121),(R u121 Z3150 121)⟩,⟨⟨Z609,(R Z4141 u43 43),Z609,Z609⟩,Z1470,(R Z2433 u112 112),Z3500⟩,⟨Z875,Z1580,(R u101 Z2734 101),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3993,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1103,(R u37 Z1880 37),(R u57 Z2926 57)⟩,⟨⟨Z467,(R Z4071 u43 43),Z467,Z467⟩,(R u121 Z1265 121),(R Z2169 u108 108),Z3206⟩,⟨Z679,Z1504,Z2537,Z3613⟩,⟨Z906,Z1600,Z2780,Z3910⟩⟩,⟨⟨⟨Z264,Z4013,Z264,Z264⟩,Z1129,(R u101 Z1933 101),(R u121 Z2943 121)⟩,⟨⟨Z487,Z4096,Z487,Z487⟩,Z1332,(R u101 Z2307 101),Z3257⟩,⟨(R u71 Z742 71),Z1520,Z2591,Z3762⟩,⟨Z945,(R Z1653 u92 92),Z2800,Z3935⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4032,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1191,(R u101 (R u71 Z1999 71) 101),Z3105⟩,⟨⟨Z540,(R Z4117 u43 43),Z540,Z540⟩,(R Z1389 u92 92),Z2362,Z3319⟩,⟨(R Z808 u112 112),Z1542,Z2646,Z3827⟩,⟨Z1000,Z1731,Z2839,(R (R Z3952 u12 12) u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3959 u12 12),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1017 u92 92),Z1752,Z2853⟩,⟨⟨(R u71 Z327 71),Z4037,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1200,Z2027,(R u57 Z3116 57)⟩,⟨⟨Z577,Z4125,Z577,Z577⟩,(R u28 Z1396 28),(R Z2377 u112 112),Z3333⟩,⟨(R u65 Z845 65),Z1547,Z2680,Z3837⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3981,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1072 u69 69),Z1848,Z2896⟩,⟨⟨(R u71 Z370 71),(R Z4057 u43 43),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1226,(R u121 Z2109 121),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z635,Z4153,Z635,Z635⟩,Z1489,(R (R u48 Z2459 48) u64 64),Z3534⟩,⟨Z891,Z1585,(R u101 Z2745 101),Z3884⟩⟩,⟨⟨⟨Z181,Z3999,Z181,Z181⟩,Z1112,(R u101 Z1892 101),(R u121 Z2932 121)⟩,⟨⟨Z476,Z4078,Z476,Z476⟩,(R u121 Z1276 121),(R Z2219 u108 108),Z3211⟩,⟨Z699,Z1509,(R (R Z2567 u52 52) u58 58),Z3635⟩,⟨Z911,(R u28 Z1611 28),Z2788,(R Z3916 u36 36)⟩⟩,⟨⟨⟨Z287,Z4019,Z287,Z287⟩,(R u71 Z1163 71),(R u101 Z1938 101),(R u121 Z2979 121)⟩,⟨⟨Z492,(R Z4104 u36 36),Z492,Z492⟩,(R Z1338 u92 92),(R u101 Z2317 101),Z3262⟩,⟨(R u71 Z751 71),Z1531,(R (R Z2616 u52 52) u59 59),Z3780⟩,⟨Z954,(R Z1658 u92 92),Z2807,(R Z3941 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3963,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1022 u92 92),Z1758,Z2858⟩,⟨⟨(R u71 Z332 71),(R Z4041 u42 42),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1210,Z2056,(R u121 Z3136 121)⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4131,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,(R u60 (R u28 Z1403 28) 60),(R u48 Z2392 48),Z3382⟩,⟨(R u65 Z853 65),Z1557,Z2689,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3985,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R Z1866 u108 108),Z2907⟩,⟨⟨(R u65 Z418 65),Z4063,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1231,Z2152,Z3193⟩,⟨⟨(R Z646 u69 69),Z4158,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1497,(R u57 Z2497 57),Z3568⟩,⟨Z897,Z1590,Z2758,Z3899⟩⟩,⟨⟨⟨Z185,Z4004,Z185,Z185⟩,Z1120,(R u101 Z1899 101),(R u121 Z2936 121)⟩,⟨⟨Z480,(R Z4085 u42 42),Z480,Z480⟩,Z1282,Z2276,(R (R Z3234 u59 59) u64 64)⟩,⟨Z703,Z1513,Z2580,Z3651⟩,⟨Z915,Z1636,Z2793,(R Z3922 u42 42)⟩⟩,⟨⟨⟨Z293,Z4023,Z293,Z293⟩,(R u71 Z1171 71),Z1957,(R Z2998 u124 124)⟩,⟨⟨Z523,(R Z4109 u36 36),Z523,Z523⟩,(R u28 Z1346 28),Z2329,Z3299⟩,⟨Z785,Z1535,Z2630,Z3787⟩,⟨Z964,(R u37 (R u1 Z1677 1) 37),Z2815,(R Z3945 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3970,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,Z1765,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z361 71),Z4046,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1217,Z2064,(R u121 Z3143 121)⟩,⟨⟨Z599,(R Z4136 u42 42),Z599,Z599⟩,(R u60 (R u28 Z1412 28) 60),Z2427,Z3390⟩,⟨Z864,Z1566,(R Z2699 u124 124),Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3989,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1094,(R Z1870 u108 108),Z2911⟩,⟨⟨(R u65 Z431 65),Z4068,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u57 Z1248 57),(R Z2166 u108 108),Z3202⟩,⟨Z652,Z1501,(R u121 Z2525 121),Z3591⟩,⟨Z903,Z1595,Z2768,Z3904⟩⟩,⟨⟨⟨Z189,(R Z4009 u43 43),Z189,Z189⟩,Z1126,(R u37 Z1912 37),(R u121 Z2940 121)⟩,⟨⟨Z484,Z4092,Z484,Z484⟩,Z1319,(R u37 Z2294 37),Z3247⟩,⟨(R u71 Z736 71),Z1517,Z2588,Z3706⟩,⟨Z938,Z1647,Z2797,Z3929⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4028,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1177,(R u37 (R u7 Z1974 7) 37),(R u121 Z3039 121)⟩,⟨⟨Z531,(R Z4114 u42 42),Z531,Z531⟩,Z1381,(R u48 Z2345 48),(R (R Z3315 u112 112) u124 124)⟩,⟨Z796,Z1539,Z2643,Z3824⟩,⟨Z970,(R u101 (R u65 Z1703 65) 101),Z2834,(R Z3949 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3976,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1058,Z1814,Z2889⟩,⟨⟨(R u71 Z365 71),Z4052,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1222,(R u121 Z2096 121),Z3155⟩,⟨⟨Z626,(R Z4142 u43 43),Z626,Z626⟩,Z1472,(R u48 (R u44 Z2436 44) 48),Z3501⟩,⟨Z877,Z1581,(R u101 Z2736 101),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3994,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1106,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57)⟩,⟨⟨Z469,Z4073,Z469,Z469⟩,(R u121 Z1268 121),Z2211,Z3207⟩,⟨Z682,Z1505,Z2541,Z3615⟩,⟨Z907,Z1603,Z2781,Z3912⟩⟩,⟨⟨⟨Z267,Z4015,Z267,Z267⟩,(R u7 Z1145 7),(R u101 Z1934 101),(R u121 Z2944 121)⟩,⟨⟨Z488,Z4099,Z488,Z488⟩,Z1333,(R u101 Z2310 101),Z3258⟩,⟨(R u71 Z745 71),Z1527,Z2592,Z3763⟩,⟨Z947,(R Z1654 u92 92),Z2802,Z3936⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4033,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1193,(R u101 (R u71 Z2000 71) 101),(R u57 Z3106 57)⟩,⟨⟨Z541,Z4120,Z541,Z541⟩,(R Z1390 u92 92),Z2372,Z3321⟩,⟨Z811,Z1543,Z2674,Z3828⟩,⟨Z1002,(R (R Z1734 u36 36) u42 42),Z2841,(R Z3954 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3960,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1018 u92 92),Z1753,Z2855⟩,⟨⟨(R u71 Z328 71),(R Z4038 u36 36),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1202,(R u48 Z2031 48),(R u57 Z3117 57)⟩,⟨⟨Z583,Z4128,Z583,Z583⟩,(R u60 (R u28 Z1398 28) 60),(R Z2379 u112 112),Z3339⟩,⟨(R u65 Z847 65),Z1550,Z2683,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3982,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1073 u69 69),Z1850,Z2898⟩,⟨⟨Z386,Z4059,Z386,Z386⟩,Z1227,Z2112,(R Z3183 u58 58)⟩,⟨⟨Z637,Z4154,Z637,Z637⟩,Z1494,Z2488,Z3545⟩,⟨Z892,Z1586,Z2748,(R Z3895 u12 12)⟩⟩,⟨⟨⟨Z182,Z4000,Z182,Z182⟩,Z1115,(R u101 Z1895 101),(R u121 Z2933 121)⟩,⟨⟨Z477,(R Z4080 u36 36),Z477,Z477⟩,(R u121 Z1277 121),(R Z2220 u108 108),Z3231⟩,⟨Z700,Z1510,Z2574,Z3639⟩,⟨Z912,(R Z1630 u64 64),Z2790,Z3919⟩⟩,⟨⟨⟨Z288,Z4020,Z288,Z288⟩,(R u71 Z1165 71),(R u101 Z1939 101),(R u121 Z2980 121)⟩,⟨⟨Z493,(R (R Z4105 u36 36) u42 42),Z493,Z493⟩,Z1339,(R u101 Z2320 101),Z3263⟩,⟨(R u48 Z762 48),Z1532,(R (R Z2618 u52 52) u59 59),Z3783⟩,⟨Z956,Z1659,Z2808,(R Z3942 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3965,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,Z1760,Z2859⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4042 u43 43),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1212,(R Z2058 u112 112),(R u121 Z3137 121)⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R (R Z4132 u42 42) u43 43),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,(R u28 Z1405 28),Z2420,Z3384⟩,⟨(R u65 Z854 65),Z1560,Z2692,Z3873⟩⟩,⟨⟨⟨Z87,Z3986,Z87,Z87⟩,Z1077,Z1867,Z2908⟩,⟨⟨(R u65 Z421 65),Z4064,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1233,Z2161,Z3198⟩,⟨⟨(R Z647 u69 69),Z4160,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1498,(R u121 Z2516 121),Z3570⟩,⟨Z899,Z1591,Z2760,Z3900⟩⟩,⟨⟨⟨Z186,(R Z4005 u36 36),Z186,Z186⟩,Z1121,(R u101 Z1901 101),(R u121 Z2937 121)⟩,⟨⟨Z481,(R Z4086 u42 42),Z481,Z481⟩,Z1288,(R u37 Z2281 37),(R (R Z3236 u59 59) u64 64)⟩,⟨Z704,Z1514,Z2582,Z3663⟩,⟨Z916,Z1641,Z2794,(R Z3923 u43 43)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4024,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u71 Z1172 71),(R u37 (R u7 Z1962 7) 37),(R u121 Z3036 121)⟩,⟨⟨Z525,(R Z4110 u36 36),Z525,Z525⟩,(R Z1367 u59 59),(R u48 Z2332 48),Z3305⟩,⟨Z787,Z1536,Z2639,Z3789⟩,⟨Z966,(R u37 (R u1 Z1678 1) 37),Z2829,(R Z3946 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3971 u42 42),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1051,(R (R Z1787 u36 36) u43 43),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z362 71),Z4048,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1219,(R u57 Z2083 57),(R u121 Z3144 121)⟩,⟨⟨Z602,(R Z4138 u42 42),Z602,Z602⟩,Z1447,(R Z2430 u112 112),Z3425⟩,⟨Z868,Z1568,(R u101 Z2729 101),Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3990 u42 42),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1098,(R u37 Z1873 37),(R u57 Z2923 57)⟩,⟨⟨Z436,Z4069,Z436,Z436⟩,(R u57 Z1253 57),(R Z2167 u108 108),Z3204⟩,⟨Z675,Z1502,(R u121 Z2529 121),Z3593⟩,⟨Z904,Z1597,Z2771,Z3906⟩⟩,⟨⟨⟨Z190,Z4011,Z190,Z190⟩,Z1127,Z1931,(R u121 Z2941 121)⟩,⟨⟨Z485,Z4093,Z485,Z485⟩,Z1320,Z2299,Z3252⟩,⟨(R u71 Z739 71),Z1518,Z2589,Z3733⟩,⟨Z940,Z1648,Z2798,Z3930⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4029,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1182,(R u101 (R u71 Z1988 71) 101),(R u121 Z3040 121)⟩,⟨⟨Z535,(R Z4115 u42 42),Z535,Z535⟩,Z1384,Z2349,(R (R Z3316 u112 112) u124 124)⟩,⟨Z798,Z1540,Z2644,Z3825⟩,⟨Z997,(R u101 (R u65 Z1704 65) 101),Z2836,(R Z3950 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3978,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1064,Z1817,Z2890⟩,⟨⟨(R u71 Z366 71),(R Z4053 u36 36),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1223,(R u121 Z2100 121),Z3158⟩,⟨⟨Z628,(R Z4143 u43 43),Z628,Z628⟩,Z1475,(R u48 (R u44 Z2440 44) 48),Z3505⟩,⟨Z879,Z1582,(R u101 Z2738 101),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3995,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1108,(R u101 Z1889 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z470,Z4074,Z470,Z470⟩,(R u121 Z1270 121),Z2214,Z3208⟩,⟨Z685,Z1506,(R (R Z2562 u52 52) u58 58),Z3619⟩,⟨Z908,Z1604,Z2783,Z3913⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4016,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1146 7),(R u101 Z1935 101),(R u121 Z2945 121)⟩,⟨⟨Z489,Z4100,Z489,Z489⟩,(R Z1335 u92 92),(R u101 Z2311 101),Z3259⟩,⟨(R u71 Z746 71),Z1528,Z2593,Z3775⟩,⟨Z948,(R Z1655 u92 92),Z2803,Z3938⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4034,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1195,Z2011,(R u57 Z3110 57)⟩,⟨⟨Z545,Z4121,Z545,Z545⟩,(R Z1391 u92 92),Z2373,Z3322⟩,⟨(R u1 Z814 1),Z1544,Z2676,Z3829⟩,⟨Z1008,Z1749,Z2843,(R Z3955 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3961,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1020 u92 92),Z1754,Z2856⟩,⟨⟨(R u71 Z330 71),Z4039,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1203,Z2049,(R u57 Z3118 57)⟩,⟨⟨(R Z593 u92 92),Z4129,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u28 Z1399 28),Z2382,Z3341⟩,⟨(R u65 Z849 65),Z1551,Z2685,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3983,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1074 u69 69),Z1856,Z2903⟩,⟨⟨(R u1 Z398 1),Z4060,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1228,Z2148,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z638,Z4156,Z638,Z638⟩,Z1495,(R u57 Z2490 57),Z3551⟩,⟨Z894,Z1588,Z2753,(R Z3896 u12 12)⟩⟩,⟨⟨⟨Z183,Z4001,Z183,Z183⟩,Z1117,(R u101 Z1896 101),(R u121 Z2934 121)⟩,⟨⟨Z478,Z4083,Z478,Z478⟩,(R u121 Z1279 121),(R Z2221 u108 108),(R (R Z3232 u59 59) u64 64)⟩,⟨Z701,Z1511,Z2577,Z3645⟩,⟨Z913,Z1634,Z2791,Z3920⟩⟩,⟨⟨⟨Z289,Z4021,Z289,Z289⟩,(R u71 Z1167 71),(R u101 Z1940 101),(R u121 Z2981 121)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z4106 u36 36) u43 43),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,(R Z1340 u92 92),(R u101 Z2322 101),Z3292⟩,⟨(R u48 Z773 48),Z1533,(R (R Z2619 u52 52) u59 59),Z3784⟩,⟨Z958,(R u37 (R u1 Z1666 1) 37),Z2811,(R Z3943 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3967,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1025,Z1761,Z2862⟩,⟨⟨Z334,Z4044,Z334,Z334⟩,Z1213,(R Z2059 u112 112),(R u121 Z3138 121)⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4134 u42 42),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,(R u60 (R u28 Z1407 28) 60),Z2421,Z3385⟩,⟨(R u65 Z856 65),Z1562,(R Z2694 u124 124),Z3874⟩⟩,⟨⟨⟨Z88,(R Z3987 u36 36),Z88,Z88⟩,Z1082,(R Z1868 u108 108),Z2909⟩,⟨⟨(R u65 Z424 65),Z4066,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1239 57),(R Z2164 u108 108),Z3199⟩,⟨⟨(R Z649 u69 69),Z4161,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1499,(R u121 Z2519 121),Z3572⟩,⟨Z901,Z1592,Z2764,Z3902⟩⟩,⟨⟨⟨Z187,Z4007,Z187,Z187⟩,Z1123,(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121)⟩,⟨⟨Z482,(R Z4087 u43 43),Z482,Z482⟩,(R u28 Z1299 28),(R u37 Z2285 37),Z3240⟩,⟨(R u7 Z720 7),Z1515,Z2583,Z3665⟩,⟨Z917,Z1642,Z2795,(R Z3924 u43 43)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4025 u42 42),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1174 71),(R u37 (R u7 Z1971 7) 37),(R u121 Z3037 121)⟩,⟨⟨Z526,(R Z4112 u36 36),Z526,Z526⟩,Z1378,Z2339,(R (R Z3311 u112 112) u124 124)⟩,⟨Z790,Z1537,Z2641,Z3820⟩,⟨Z968,(R u101 (R u65 Z1692 65) 101),Z2832,(R Z3947 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3972 u43 43),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1054,Z1799,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z363 71),Z4049,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1220,(R (R Z2086 u42 42) u43 43),(R u121 Z3149 121)⟩,⟨⟨Z605,(R Z4139 u42 42),Z605,Z605⟩,Z1469,(R Z2432 u112 112),Z3458⟩,⟨Z871,Z1569,(R u101 Z2732 101),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3991 u43 43),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1102,(R u37 Z1879 37),(R u57 Z2925 57)⟩,⟨⟨Z440,(R Z4070 u42 42),Z440,Z440⟩,(R u57 Z1254 57),Z2168,Z3205⟩,⟨Z678,Z1503,(R u121 Z2532 121),Z3596⟩,⟨Z905,Z1598,Z2772,Z3908⟩⟩,⟨⟨⟨Z261,Z4012,Z261,Z261⟩,Z1128,(R u101 Z1932 101),(R u121 Z2942 121)⟩,⟨⟨Z486,Z4094,Z486,Z486⟩,Z1331,(R u101 Z2304 101),Z3254⟩,⟨(R u71 Z740 71),Z1519,Z2590,Z3756⟩,⟨Z944,Z1652,Z2799,Z3932⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4030,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1186,(R u101 (R u71 Z1997 71) 101),(R u121 Z3041 121)⟩,⟨⟨Z538,(R Z4116 u43 43),Z538,Z538⟩,(R Z1388 u92 92),Z2361,Z3317⟩,⟨Z801,Z1541,Z2645,Z3826⟩,⟨Z999,Z1712,Z2837,(R (R Z3951 u12 12) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3979,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1067,Z1845,Z2892⟩,⟨⟨(R u71 Z367 71),Z4055,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1224,(R u121 Z2102 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z631,(R Z4145 u43 43),Z631,Z631⟩,Z1485,(R u48 (R u44 Z2442 44) 48),Z3530⟩,⟨Z882,Z1583,(R u101 Z2740 101),Z3882⟩⟩,⟨⟨⟨Z178,Z3997,Z178,Z178⟩,Z1109,(R u101 Z1890 101),(R u121 Z2930 121)⟩,⟨⟨Z472,Z4075,Z472,Z472⟩,(R u121 Z1271 121),(R Z2217 u108 108),Z3209⟩,⟨Z688,Z1507,(R (R Z2563 u52 52) u58 58),Z3620⟩,⟨Z909,Z1605,Z2784,Z3914⟩⟩,⟨⟨⟨Z284,Z4017,Z284,Z284⟩,(R u71 Z1158 71),(R u101 Z1936 101),(R u121 Z2977 121)⟩,⟨⟨Z490,Z4102,Z490,Z490⟩,(R Z1336 u92 92),(R u101 Z2313 101),Z3260⟩,⟨(R u71 Z748 71),Z1529,Z2594,Z3776⟩,⟨Z950,Z1656,Z2804,(R Z3939 u12 12)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4035,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1197,(R u48 Z2025 48),(R u57 Z3111 57)⟩,⟨⟨Z573,Z4123,Z573,Z573⟩,(R Z1392 u92 92),Z2374,Z3327⟩,⟨(R u65 Z840 65),Z1545,Z2677,Z3830⟩,⟨Z1009,Z1750,Z2847,(R Z3956 u12 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
