import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 15436636262) (lf 141841429446662) (lf 141841429446662)) (lf 132503030800529) (lf 14832853203) (lf 141304359002361)) (node (node (lf 14027202705) (lf 16913317990) (lf 14027202705) (lf 14027202705)) (lf 35738356244527) (lf 128108474179749) (lf 3506487)) (node (lf 6509830161) (lf 125907840344261) (lf 139104396091627) (lf 1245191)) (node (lf 32438747504683) (lf 62128917192721) (lf 1728691) (lf 105564659515436))) (node (node (node (lf 882795696314450053) (lf 16644636744) (lf 882795696314450053) (lf 882795696314450053)) (lf 1396149973036613654) (lf 139103322218709) (lf 141303956250849)) (node (lf 118209782161559) (lf 106115691405495) (lf 8781695141208057757862) (lf 3457353)) (node (lf 15235063971) (lf 8486466157489704943750) (lf 8855504637150434525356) (lf 1867911)) (node (lf 1351106279510458380) (lf 14698602707) (lf 141303956185305) (lf 13087719478))) (node (node (node (lf 110512261111941) (lf 2064463) (lf 110512261111941) (lf 110512261111941)) (lf 106115288719529) (lf 140202699579551) (lf 3547567)) (node (lf 3959676955) (lf 7084410014100092207262) (lf 136904835915977) (lf 3375457)) (node (lf 1026915284316102788) (lf 12175328519692063703106) (lf 140203773452463) (lf 1597592)) (node (lf 11879702695) (lf 1540279456911376406) (lf 16846250171) (lf 12482895930))) (node (node (node (lf 1302663) (lf 16644751446) (lf 1302663) (lf 1302663)) (lf 7010609527555859234970) (lf 8302034753247350751392) (lf 3522851)) (node (lf 4228112407) (lf 141300197744801) (lf 9150666052578913616040) (lf 3457393)) (node (lf 6715398561535624495238) (lf 14832738501) (lf 141303419314353) (lf 105564391079976)) (node (lf 62125695672337) (lf 136903762043081) (lf 210015244501054) (lf 117660629778496)))) (node (node (node (node (lf 1597573) (lf 2031811) (lf 1597573) (lf 1597573)) (lf 8855301943827497320592) (lf 16846151899) (lf 141304358969585)) (node (node (lf 14161207443) (lf 139654083887216) (lf 14161207443) (lf 14161207443)) (lf 35738356211743) (lf 1044961022799544484) (lf 3506491)) (node (lf 123705863954585) (lf 125908377247941) (lf 139104127639725) (lf 12214255623)) (node (lf 10994736881380318601250) (lf 123709085556881) (lf 16712130775) (lf 14228488236))) (node (node (node (lf 1122439) (lf 1736911) (lf 1122439) (lf 1122439)) (lf 105015642841255) (lf 1826911) (lf 9482770506746634698944)) (node (lf 7895918115861830975622) (lf 106115691372719) (lf 1908841) (lf 3195211)) (node (lf 12013887651) (lf 99135754527527676485877768) (lf 69826572574823) (lf 2031623)) (node (lf 103915728511141) (lf 121510599237843) (lf 1153058410315186392) (lf 14228570166))) (node (node (node (lf 110512261243017) (lf 14363033686) (lf 110512261243017) (lf 110512261243017)) (lf 136901614297257) (lf 9371950412022486253726) (lf 3227913)) (node (lf 120409073901723) (lf 1441187619047604256) (lf 132506789388489) (lf 3514795)) (node (lf 30239724216359) (lf 1794255) (lf 9372026984762097385646) (lf 1736856)) (node (lf 12819226795) (lf 9076798002144061571270) (lf 141304224653533) (lf 123157785346106))) (node (node (node (lf 1695919) (lf 126458870415456) (lf 1695919) (lf 1695919)) (lf 9224218816401005428890) (lf 15504023779) (lf 3506473)) (node (lf 10805829783) (lf 9445602264933595545776) (lf 1630363545496281130) (lf 3252619)) (node (lf 1333122667527872550) (lf 663631) (lf 9445818464107209818288) (lf 13892911144)) (node (lf 106114751783085) (lf 136904298930389) (lf 141304358887615) (lf 131954281152576)))) (node (node (node (node (lf 1597587) (lf 13422420040) (lf 1597587) (lf 1597587)) (lf 12550824099) (lf 9224371956933029675162) (lf 141304358904001)) (node (lf 47832447049751) (lf 34638576148527) (lf 1612349146718330950) (lf 3440961)) (node (lf 123708011454617) (lf 7822338331541218279556) (lf 139104396091597) (lf 12886007872)) (node (lf 102816082649251) (lf 132506252353681) (lf 17114783927) (lf 126455380754476))) (node (node (node (lf 1122313) (lf 1867855) (lf 1122313) (lf 1122313)) (lf 135802505322647) (lf 53332690001951) (lf 3219847)) (node (lf 119307280507017) (lf 140200686117023) (lf 62129453998121) (lf 3359063)) (node (lf 125905692565667) (lf 128107132035269) (lf 69826438291503) (lf 17046683655)) (node (lf 8707655931444491223180) (lf 990910679573217476) (lf 1153058409375531192) (lf 126456051843126))) (node (node (node (lf 5167751181) (lf 16107864176) (lf 5167751181) (lf 5167751181)) (lf 136902151184537) (lf 12986944728738600452128) (lf 3260687)) (node (lf 119859250970779) (lf 1441187619047604256) (lf 128108474212521) (lf 3457383)) (node (lf 100616656707747) (lf 1925339) (lf 13577312605488510992432) (lf 15436284006)) (node (lf 16040583343) (lf 9076798002144061472918) (lf 1153060609606910172) (lf 16644522042))) (node (node (node (lf 9731940489) (lf 139653010145376) (lf 9731940489) (lf 9731940489)) (lf 139100906021037) (lf 15504007331) (lf 3375405)) (node (lf 12819095707) (lf 565315) (lf 16846282987) (lf 3416479)) (node (lf 97318121824393) (lf 1712335) (lf 2023651) (lf 15302197288)) (node (lf 132504104607919) (lf 136903762026649) (lf 140204578693311) (lf 13423370312)))) (node (node (node (node (lf 13221568645) (lf 123158724870216) (lf 13221568645) (lf 13221568645)) (lf 34638307581975) (lf 123709890978005) (lf 141304224751809)) (node (lf 100615582834835) (lf 69823216705567) (lf 128108608413863) (lf 3547567)) (node (lf 159432004911139) (lf 56630687899719) (lf 139104127590573) (lf 1695879)) (node (lf 1053937981860438178) (lf 8855446076609906966672) (lf 141303956299993) (lf 139649520484396))) (node (node (node (lf 84122371432581) (lf 16107044943) (lf 84122371432581) (lf 84122371432581)) (lf 9076653869361651925142) (lf 140202833862871) (lf 3326211)) (node (lf 972878684850667656) (lf 140200551866543) (lf 128108608659625) (lf 3539287)) (node (lf 125905692565637) (lf 8560226109437932765320) (lf 132507192058031) (lf 12215058486)) (node (lf 7449485359) (lf 120960776315076) (lf 16980598971) (lf 139650191573046))) (node (node (node (lf 9961593105864873607174) (lf 123159664394326) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1531963) (lf 141302345474257) (lf 3277079)) (node (lf 1279072873855795212) (lf 106115691421857) (lf 136904835670185) (lf 3178861)) (node (lf 127005875314855) (lf 7315628109) (lf 13577312604388730732592) (lf 17046896766)) (node (lf 62126769446959) (lf 119311441764553) (lf 1153060608667254972) (lf 109964048269376))) (node (node (node (lf 11879456905) (lf 2064612) (lf 11879456905) (lf 11879456905)) (lf 138551150198956) (lf 128108474425541) (lf 3359031)) (node (lf 14966841503) (lf 1859779) (lf 62129722712109) (lf 3441023)) (node (lf 8560118005452542083208) (lf 1712209) (lf 2056403) (lf 16912810024)) (node (lf 106114751766673) (lf 9150593986187843240136) (lf 9445881521099733975230) (lf 15033983072))))) (node (node (node (node (node (lf 1106053) (lf 16107044931) (lf 1106053) (lf 1106053)) (lf 132504104607889) (lf 16846135515) (lf 141304359002353)) (node (node (lf 7674638256168252833928) (lf 139653412798566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738356244511) (lf 130307497435301) (lf 3522871)) (node (lf 6510092321) (lf 125908377215173) (lf 132507057873069) (lf 1245319)) (node (lf 32438613270563) (lf 123709085556937) (lf 1126035161941164210) (lf 13087637548))) (node (node (node (lf 73735) (lf 16913072200) (lf 73735) (lf 73735)) (lf 105015777091751) (lf 139103322218701) (lf 141303956250817)) (node (lf 118209782145171) (lf 106115691405487) (lf 9076843046387410583718) (lf 3490121)) (node (lf 11476983971) (lf 1646665) (lf 1957999) (lf 15436144742)) (node (lf 1351139265060642828) (lf 14430134419) (lf 141303956185273) (lf 109963377180726))) (node (node (node (lf 92919001391241) (lf 2064591) (lf 92919001391241) (lf 92919001391241)) (lf 106115288719513) (lf 8265145767599913156766) (lf 3383707)) (node (lf 6107389979) (lf 9371810785588751483038) (lf 136904835915945) (lf 3408225)) (node (lf 1368103) (lf 1679555) (lf 9372026984762366017742) (lf 13423018056)) (node (lf 12819243183) (lf 12617996333166656798742) (lf 16846119099) (lf 13893058618))) (node (node (node (lf 1433735) (lf 16913186902) (lf 1433735) (lf 1433735)) (lf 9224227824150620029098) (lf 9445746397716005191840) (lf 3375401)) (node (lf 6375596055) (lf 106115557171377) (lf 1925227) (lf 3482023)) (node (lf 8486285992611741450374) (lf 15906480325) (lf 9445818464107210014928) (lf 13087604776)) (node (lf 62126769446953) (lf 119311441666201) (lf 1720444884026638398) (lf 123158187999296)))) (node (node (node (node (lf 1204359) (lf 2064579) (lf 1204359) (lf 1204359)) (lf 12550856883) (lf 14967070875) (lf 141304358969569)) (node (node (lf 14161240211) (lf 2064632) (lf 14161240211) (lf 14161240211)) (lf 69823350956087) (lf 1062975421309026468) (lf 3522875)) (node (lf 123708011454623) (lf 117111747289221) (lf 139104396091621) (lf 12214919222)) (node (lf 102815948431523) (lf 132506252353737) (lf 16712130743) (lf 117659287601196))) (node (node (node (lf 1237127) (lf 14362001487) (lf 1237127) (lf 1237127)) (lf 105015642841239) (lf 53332690034775) (lf 9482761497348356702400)) (node (lf 7896026205551422750854) (lf 106115691372703) (lf 62129454243913) (lf 3244363)) (node (lf 8338730055520019054755) (lf 114912455614661) (lf 62129856897071) (lf 2031751)) (node (lf 103915460010125) (lf 119311307530437) (lf 1153058410315186360) (lf 117659958689846))) (node (node (node (lf 6198790635083801870468) (lf 15034122336) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 136901614297241) (lf 1843297) (lf 3162383)) (node (lf 120409073868947) (lf 175926223028272) (lf 132506789388457) (lf 3539297)) (node (lf 56628540153895) (lf 1925327) (lf 9372022478413690945710) (lf 14362542166)) (node (lf 16040452267) (lf 8191327264458147414166) (lf 141304224653501) (lf 15302344762))) (node (node (node (lf 927837191354318982) (lf 131956428636256) (lf 927837191354318982) (lf 927837191354318982)) (lf 9224227823600260169882) (lf 15772459235) (lf 3522857)) (node (lf 12819112095) (lf 9445602264933595545760) (lf 16040960235) (lf 3449251)) (node (lf 1333122667058085896) (lf 647239) (lf 9445818464106941382832) (lf 14228455464)) (node (lf 132503030849709) (lf 123709622493337) (lf 141304358756543) (lf 16644571200)))) (node (node (node (node (lf 1597603) (lf 13893173320) (lf 1597603) (lf 1597603)) (lf 12550824083) (lf 1810525) (lf 141304358772929)) (node (lf 1252030385236402182) (lf 34638576148511) (lf 1612349146718330918) (lf 3473729)) (node (lf 123708011454609) (lf 8412634141899923931268) (lf 139104396091565) (lf 1597575)) (node (lf 129205167055019) (lf 8855446076609906966728) (lf 16577781975) (lf 131952938975276))) (node (node (node (lf 40134926016521) (lf 1867983) (lf 40134926016521) (lf 40134926016521)) (lf 135801968320663) (lf 69825498701855) (lf 3227907)) (node (lf 828750302635278472) (lf 105015911309487) (lf 132506789404901) (lf 3424599)) (node (lf 95119098552453) (lf 128106595131529) (lf 132507192090855) (lf 17046757502)) (node (lf 8707709976289488486540) (lf 120960776315090) (lf 17114833147) (lf 131953610063926))) (node (node (node (lf 95117487743109) (lf 2031828) (lf 95117487743109) (lf 95117487743109)) (lf 136901614182553) (lf 12986944728738332016672) (lf 3490065)) (node (lf 270363) (lf 175926222913568) (lf 136905372803273) (lf 3506535)) (node (lf 127004935774371) (lf 1053962173398220994) (lf 111225344864161882050265136) (lf 16107372656)) (node (lf 1450033) (lf 1777753) (lf 1153060609606910140) (lf 16912957498))) (node (node (node (lf 10805715085) (lf 15436906598) (lf 10805715085) (lf 10805715085)) (lf 139101174472877) (lf 15772442787) (lf 3457325)) (node (lf 14966579355) (lf 1614019) (lf 16040943787) (lf 3359103)) (node (lf 128104447385737) (lf 1695943) (lf 2023635) (lf 126455112319016)) (node (lf 106114751766697) (lf 136904298930377) (lf 140203773386943) (lf 1736771)))) (node (node (node (node (lf 11074117765) (lf 15302459464) (lf 11074117765) (lf 11074117765)) (lf 170428463505446) (lf 139103322218715) (lf 141304224686305)) (node (lf 118207768879251) (lf 69823216672815) (lf 131407143526599) (lf 3227973)) (node (lf 11208532131) (lf 127008023060679) (lf 130307497500845) (lf 1736839)) (node (lf 1053944579064430763) (lf 14430150867) (lf 141303956299961) (lf 102266795671606))) (node (node (node (lf 92918464454789) (lf 16107823216) (lf 92918464454789) (lf 92918464454789)) (lf 9076626847213796245654) (lf 140202833862815) (lf 3350935)) (node (lf 7969822190145161576584) (lf 140200551866527) (lf 136905372803303) (lf 3391835)) (node (lf 774711505958748292) (lf 8560262138234951729288) (lf 140203907735727) (lf 12483493946)) (node (lf 7449468967) (lf 1761367) (lf 17114816747) (lf 105565599039546))) (node (node (node (lf 1187975) (lf 15302574166) (lf 1187975) (lf 1187975)) (lf 172627486793770) (lf 141302345441489) (lf 3473693)) (node (lf 2214846487) (lf 141300197744829) (lf 9150666052579048063176) (lf 3285391)) (node (lf 100617059360931) (lf 14027432133) (lf 132507192107217) (lf 94569274638376)) (node (lf 35737416605737) (lf 136903762043093) (lf 2089087) (lf 12885549120))) (node (node (node (lf 14026940553) (lf 17047519358) (lf 14026940553) (lf 14026940553)) (lf 138551351550124) (lf 130307497681061) (lf 3408183)) (node (lf 1318945) (lf 1613893) (lf 62129722466349) (lf 3473791)) (node (lf 8560118009301034123400) (lf 62128917192781) (lf 2056371) (lf 139649252048936)) (node (lf 132503030833297) (lf 1794139) (lf 9445881521099197104318) (lf 1867843))))) (node (node (node (node (node (lf 1204357) (lf 16107724912) (lf 1204357) (lf 1204357)) (lf 7084346957107568115856) (lf 14832853147) (lf 141304359002337)) (node (node (lf 10403111059) (lf 16644964464) (lf 10403111059) (lf 10403111059)) (lf 69823350956091) (lf 1062977070778040516) (lf 3359035)) (node (lf 53330676293649) (lf 117111478853765) (lf 139104127639781) (lf 11275395112)) (node (lf 58827831877675) (lf 132505178579145) (lf 17114800375) (lf 109962706092076))) (node (node (node (lf 188423) (lf 139651399532616) (lf 188423) (lf 188423)) (lf 105015777091735) (lf 139103053717709) (lf 141303956119745)) (node (lf 118209782210711) (lf 106115691405471) (lf 9076870068535266164902) (lf 3539273)) (node (lf 12013854883) (lf 99135754527527676485877828) (lf 62129856929895) (lf 16107044871)) (node (lf 103915728511147) (lf 14698569875) (lf 141303956054201) (lf 12214460470))) (node (node (node (lf 110511187435657) (lf 17046683727) (lf 110511187435657) (lf 110511187435657)) (lf 136902151184567) (lf 9371954918371161129118) (lf 3178761)) (node (lf 102815008776339) (lf 9371806279240076607646) (lf 128108608430249) (lf 3440993)) (node (lf 30239321546787) (lf 1794253) (lf 8855513644349823500462) (lf 1245263)) (node (lf 16040468655) (lf 1540282755446259734) (lf 139105067180253) (lf 14228602938))) (node (node (node (lf 1433759) (lf 139652339056726) (lf 1433759) (lf 1433759)) (lf 9224227824150620029082) (lf 9445746397715736690848) (lf 3424553)) (node (lf 6375858207) (lf 106115557171361) (lf 7449976939) (lf 3506545)) (node (lf 8486322024707295297670) (lf 15906611405) (lf 9445818464107210014896) (lf 109962437656616)) (node (lf 62126769446929) (lf 136903762043033) (lf 1720444884026638398) (lf 15302393920)))) (node (node (node (node (lf 1335431) (lf 17046683715) (lf 1335431) (lf 1335431)) (lf 12282388643) (lf 14698569883) (lf 141304358969537)) (node (node (lf 945853788618670227) (lf 17047683198) (lf 945853788618670227) (lf 945853788618670227)) (lf 69823350956079) (lf 1062977070777794724) (lf 3277119)) (node (lf 106113677861009) (lf 125907840311429) (lf 132507057823949) (lf 12482723847)) (node (lf 129204227498147) (lf 123709085524113) (lf 17114783975) (lf 123156845821996))) (node (node (node (lf 1368199) (lf 14362992726) (lf 1368199) (lf 1368199)) (lf 100617327796375) (lf 69825498701915) (lf 3187075)) (node (lf 88520954929289) (lf 140200686117047) (lf 62129454243881) (lf 3293515)) (node (lf 95119098552483) (lf 110514274869385) (lf 69826572574767) (lf 2064391)) (node (lf 6936768500368374268044) (lf 121510330785989) (lf 1153058410315055288) (lf 123157516910646))) (node (node (node (lf 7379454313395251101828) (lf 1867988) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106115288604825) (lf 12986944728738600517712) (lf 3211535)) (node (lf 102265185853586) (lf 175926223028256) (lf 136904835899593) (lf 3359079)) (node (lf 56628540137507) (lf 1794243) (lf 1974385) (lf 15033630816)) (node (lf 12819226791) (lf 9076798002144061571222) (lf 141304224522429) (lf 126456320278586))) (node (node (node (lf 1187857) (lf 16644833376) (lf 1187857) (lf 1187857)) (lf 106115557187757) (lf 15369789603) (lf 3244331)) (node (lf 14966595743) (lf 9445602264933327044768) (lf 15906726115) (lf 3187075)) (node (lf 1333122667527872520) (lf 778319) (lf 9445818463007429755056) (lf 117659019165736)) (node (lf 106114751783081) (lf 136903762026697) (lf 140204578824415) (lf 16913006656)))) (node (node (node (node (lf 873787397950718084) (lf 14228717640) (lf 873787397950718084) (lf 873787397950718084)) (lf 837769598262853778) (lf 6510321755) (lf 141304224751857)) (node (lf 1252047977422446598) (lf 69823216705591) (lf 1612345848116068390) (lf 3506497)) (node (lf 1008911880453079184) (lf 8412670172895966150788) (lf 132507057627309) (lf 13422878792)) (node (lf 129205167022243) (lf 8265082710607389065360) (lf 16577781943) (lf 16644407340))) (node (node (node (lf 1188972292932182022) (lf 15435874383) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 7010591510958326464662) (lf 123710025195735) (lf 3252619)) (node (lf 972865490711134344) (lf 105015911309471) (lf 136904835916005) (lf 3473751)) (node (lf 125905692598437) (lf 8560262142083443769540) (lf 140203907735787) (lf 11275534376)) (node (lf 8707709974640019669132) (lf 118761551708356) (lf 16980599019) (lf 16644489270))) (node (node (node (lf 112159850864772) (lf 2064596) (lf 112159850864772) (lf 112159850864772)) (lf 864792845495894168) (lf 12986944727638820388896) (lf 3211543)) (node (lf 221197) (lf 106115691421881) (lf 136905372803241) (lf 3539303)) (node (lf 100617059377319) (lf 6241787981) (lf 13577312605488510795824) (lf 2031768)) (node (lf 62125695688749) (lf 53332287348809) (lf 1153060609606779068) (lf 139650460008506))) (node (node (node (lf 11879456909) (lf 16107995248) (lf 11879456909) (lf 11879456909)) (lf 105565801365676) (lf 8634112179769926238370) (lf 3522861)) (node (lf 12819095703) (lf 1630403) (lf 9224444023324234498218) (lf 3383707)) (node (lf 6789194545579406164104) (lf 1827023) (lf 2023603) (lf 131952670539816)) (node (lf 97318390276241) (lf 136904298930329) (lf 9445881521099734106334) (lf 1736899)))) (node (node (node (node (lf 13221601413) (lf 126457259802696) (lf 13221601413) (lf 13221601413)) (lf 170428463505430) (lf 139103053766869) (lf 141304224686273)) (node (lf 100615985504407) (lf 69823216672799) (lf 9076870068535266394310) (lf 3375433)) (node (lf 11476967587) (lf 7896134315035445444742) (lf 139104127393965) (lf 14362402902)) (node (lf 1053944579064422562) (lf 14698586323) (lf 136905775456473) (lf 105565330604086))) (node (node (node (lf 92919001325701) (lf 2031695) (lf 92919001325701) (lf 92919001325701)) (lf 9076653869361651826838) (lf 140202699612375) (lf 3449251)) (node (lf 972878685320454280) (lf 140200551833775) (lf 132506789404873) (lf 3490139)) (node (lf 1026915284316102818) (lf 8560262142083443769480) (lf 140203773485287) (lf 12886147136)) (node (lf 91277957943850287122169894) (lf 1540282755513507910) (lf 17114816731) (lf 13087752250))) (node (node (node (lf 1302673) (lf 126458199326806) (lf 1302673) (lf 1302673)) (lf 172627486793754) (lf 141302345375905) (lf 3359011)) (node (lf 4228128799) (lf 141300197744825) (lf 8855486620552901755048) (lf 3375473)) (node (lf 127005875298467) (lf 14832771277) (lf 132507192074417) (lf 100066832859176)) (node (lf 62125695672361) (lf 119311441764505) (lf 210015244632158) (lf 13893107776))) (node (node (node (lf 11879587985) (lf 131956831289446) (lf 11879587985) (lf 11879587985)) (lf 1564735) (lf 130307766132933) (lf 3424567)) (node (lf 6509830175) (lf 178125984538690) (lf 1639370194860736556) (lf 3506559)) (node (lf 8560118009301034107016) (lf 62128917192777) (lf 1859795) (lf 100067101294636)) (node (lf 106114751733905) (lf 1558297154291458074) (lf 9445881518900173848766) (lf 1867971))))) (node (node (node (node (node (lf 1335429) (lf 2031683) (lf 1335429) (lf 1335429)) (lf 8855234388183685070992) (lf 14967070931) (lf 141304359002305)) (node (node (lf 12013723795) (lf 16913399920) (lf 12013723795) (lf 12013723795)) (lf 35738356211759) (lf 1062977070778040484) (lf 3391803)) (node (lf 106113677910169) (lf 125907571875973) (lf 130307900350637) (lf 11543830572)) (node (lf 10994736874783114616866) (lf 132506252353741) (lf 16712130791) (lf 13892943916))) (node (node (node (lf 319495) (lf 1736783) (lf 319495) (lf 319495)) (lf 101717107859607) (lf 1135030266232520908) (lf 9482770506747171700960)) (node (lf 6715326495144419672198) (lf 140200686117051) (lf 9076870067985174806694) (lf 3162443)) (node (lf 15235080355) (lf 99135754491495030974873608) (lf 69826572574827) (lf 16107233392)) (node (lf 103915460059301) (lf 8043744303020015894674) (lf 136904835801273) (lf 13893025846))) (node (node (node (lf 110512261177481) (lf 17047347326) (lf 110512261177481) (lf 110512261177481)) (lf 101717107875993) (lf 9371954918370892693662) (lf 3211529)) (node (lf 120407194820755) (lf 1581121) (lf 136905372803301) (lf 3490145)) (node (lf 56627600613411) (lf 1925325) (lf 9372026984762365821102) (lf 1695896)) (node (lf 11745452199) (lf 122610110881943) (lf 139105067049149) (lf 117660227125306))) (node (node (node (lf 1695903) (lf 15302656096) (lf 1695903) (lf 1695903)) (lf 9224227824150619963546) (lf 9445746396616225063072) (lf 3457321)) (node (lf 10805829787) (lf 7121298999747529801888) (lf 7315742763) (lf 3539313)) (node (lf 1384489) (lf 1695823) (lf 8892402629997261095088) (lf 11274936360)) (node (lf 97318524526761) (lf 123709622493385) (lf 141304358985967) (lf 126456722931776)))) (node (node (node (node (lf 1335443) (lf 17047249022) (lf 1335443) (lf 1335443)) (lf 12282388627) (lf 16846119067) (lf 141304358904033)) (node (node (lf 1237015) (lf 17047715966) (lf 1237015) (lf 1237015)) (lf 69823350956063) (lf 1892455) (lf 3375425)) (node (lf 123705863905425) (lf 125908377182341) (lf 132507057823917) (lf 12483354682)) (node (lf 129205167038635) (lf 132505178546321) (lf 17114783959) (lf 15302230060))) (node (node (node (lf 1630343) (lf 15034081376) (lf 1630343) (lf 1630343)) (lf 105015642742935) (lf 69825498701911) (lf 3195139)) (node (lf 119307817394327) (lf 140200686117039) (lf 57731273269289) (lf 3342667)) (node (lf 125905424130211) (lf 119311039013063) (lf 69826438324327) (lf 2064519)) (node (lf 8707709976289488486564) (lf 121510599237829) (lf 1121531562716496056) (lf 15302311990))) (node (node (node (lf 3020038157) (lf 15436775526) (lf 3020038157) (lf 3020038157)) (lf 136902151184553) (lf 12986944728738600517664) (lf 3244303)) (node (lf 119857371898002) (lf 1441187619047604256) (lf 136904835899561) (lf 3424615)) (node (lf 56628540203047) (lf 1925315) (lf 13577312605488510992464) (lf 1867928)) (node (lf 16040452263) (lf 9076770979996205891734) (lf 139104127525053) (lf 131953878499386))) (node (node (node (lf 82209907429036952849055752) (lf 16913268832) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 139101174472891) (lf 15772475619) (lf 3309867)) (node (lf 10671579287) (lf 9445602263833815416992) (lf 15906726059) (lf 3219847)) (node (lf 92919941079177) (lf 909391) (lf 2056439) (lf 123156577386536)) (node (lf 132503030849705) (lf 119311307448473) (lf 140204578824383) (lf 139650862661696)))) (node (node (node (node (lf 11074084997) (lf 117661166649416) (lf 11074084997) (lf 11074084997)) (lf 1499191) (lf 6510321741) (lf 141304224751841)) (node (lf 87421443301523) (lf 69823216705583) (lf 13208364209916567142438) (lf 3522881)) (node (lf 1335331) (lf 1630279) (lf 139104127590605) (lf 1695751)) (node (lf 837765199746654370) (lf 8855378520966094717072) (lf 16577650871) (lf 16912842796))) (node (node (node (lf 1188989885118226438) (lf 15436734566) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 9076653869361651925158) (lf 140202833862875) (lf 3293443)) (node (lf 972878685320454294) (lf 140200551866551) (lf 128108608659657) (lf 3490135)) (node (lf 125905424130181) (lf 7969930299079227113608) (lf 140203907735783) (lf 11543969836)) (node (lf 8707709976289488437388) (lf 120960574963908) (lf 16980599003) (lf 16912924726))) (node (node (node (lf 112161729912964) (lf 17047388286) (lf 112161729912964) (lf 112161729912964)) (lf 1116998273120780456) (lf 141302345490653) (lf 3227927)) (node (lf 761889) (lf 106115691421873) (lf 132506789159081) (lf 3441003)) (node (lf 127005338443943) (lf 7315497029) (lf 13577312605488242360368) (lf 2064536)) (node (lf 62125695688745) (lf 123709622509781) (lf 1139548160517701820) (lf 13087801408))) (node (node (node (lf 10805715081) (lf 2031844) (lf 10805715081) (lf 10805715081)) (lf 138551351550138) (lf 130307766132963) (lf 3522863)) (node (lf 14966579351) (lf 1728707) (lf 1941613) (lf 3408255)) (node (lf 8560118009301034123428) (lf 1958095) (lf 2056419) (lf 16644374568)) (node (lf 132503030833321) (lf 136903761928345) (lf 9445881521099734106302) (lf 14362894422)))) (node (node (node (node (lf 13221798021) (lf 131954818023496) (lf 13221798021) (lf 13221798021)) (lf 170427993604118) (lf 123709890928845) (lf 141304224555201)) (node (lf 118208171548823) (lf 96114251527134608856825886) (lf 9076870068535266394278) (lf 3424585)) (node (lf 12013838499) (lf 8486430125394151096454) (lf 9298240007368016167116) (lf 15033491552)) (node (lf 1417261) (lf 14295916691) (lf 136905775456441) (lf 12214362166))) (node (node (node (lf 110511187370117) (lf 2031823) (lf 110511187370117) (lf 110511187370117)) (lf 9076653868811560468630) (lf 140202699612319) (lf 3482023)) (node (lf 1269787) (lf 140200551833759) (lf 132506789404841) (lf 3318163)) (node (lf 1026915284114751620) (lf 8560262142083443753096) (lf 140203773485231) (lf 1245251)) (node (lf 11879702699) (lf 1540282755513507862) (lf 17114816699) (lf 109963645616186))) (node (node (node (lf 1433745) (lf 131955757547606) (lf 1433745) (lf 1433745)) (lf 105016045559979) (lf 9445746397716005191888) (lf 3391779)) (node (lf 6375612447) (lf 141300197744817) (lf 9150666052579047833768) (lf 3441009)) (node (lf 127005875364007) (lf 15906513101) (lf 141303419363505) (lf 102265856147496)) (node (lf 62126769446957) (lf 136904298930391) (lf 210015244632126) (lf 14228652096))) (node (node (node (lf 14027071633) (lf 16644882534) (lf 14027071633) (lf 14027071633)) (lf 35738356244535) (lf 130307766132901) (lf 3473719)) (node (lf 53330676293663) (lf 117111747322053) (lf 132507057873125) (lf 3539327)) (node (lf 1400875) (lf 53331750363153) (lf 1859763) (lf 102266124582956)) (node (lf 132504104607913) (lf 14967087323) (lf 9408965512754617893054) (lf 15435874371))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1112506c889098e21ea505c8b90cc528264478a0789aa281630a85b094070e6c1da4a0191660b324ffc4cd10f527f6127891693f715cc1d84411883a10424fcc37f065124be11d8239039a24ba4fbc581076927d62b7823693e70fdc26c8049067527c631188ae91ef054447b49eb895e25ae18c849483d307e40f4806a8c9b193402c48ad8b66211c2da880f10ae22b44b5857913d527be12888bc93d316cc42385b5101e215c456896b0af227a24f6c253117927ae43d89e986120eda4f3c2530eb127962bc846706b60ec233ec6910cfa26da333c4c10b5118fe31f866693c706fc0cd49e182b208da4efc56f13bb18642d546358c6a05b2332c6eb0cc9276e259848693b3185c43846358c6a19924ebc37d08a92756051823a8d571aac1a049d381420f3a4e8c3f70b5d273e0508238939b0f942d649cb899a16a24e4c24b07ea16b24e3c4b9090d271605681749387054411b49c18612122a454c57708d622a42e849bf860e12224dec3e51215265e23484b9132d26ee4d1813702f2121c244836300320c42463c109118d26e6050823a936f052c10d49b5897205da4d9c58304d60e7407780ce82d7052c257816a92d325a42e9836112d526c626386230b55269e20e89a6935f10841f483b88d6314a42178557077a1b740a0c6f50d6104f609e8007028126b620280ce935704340fe824d05d91a3632886db0d1926a609b8178934f0e741db49a588d20c0c25b8488934704dc1878488934314042b1499f8a6611bc24e4435886a0e841e4499d813a01aa4cdc28b059526661ce83b0932f04bc243499589e2160a0f7c1ef00d5264e27f899188d612124c7c5770bed1a9e10181f100d518b631686a706812286294842f0bc51bbe450821a8c5f1bbc317498d8642131418e498b84ca102c2ff49698bb21754280851112d1262629484ad11351176074845c930f0a5410e4985860612124c1c5770bad23be30388ee930318042ea497f8b2208e24bec7e50a161fa24bdc12d02e925e62dc85bf111d24e6151893892ef10bc2f04975856e08e24b9c155056608d24b8c25309b2257a0c4c1a10346139c0c4496f89a616a24b6c57d07650e0e1c1846692d716d44b4c5b706a523ee0bd811b02f91b3647d86cc92cf055403549658b0a18042d449638b1616ba4b0c1f7026a05f24afc3f70b6125760978178929700bc4a5495b88d212124acc519090d255e285848692ab164415f823892a70d8c1b085d092a305640bc491987ea24624a7c5b30ba12536494833b067a0c041cc494b8b5e25262c385890641250e4a1831488bb117408a49478ade09924a2c151041a08ea4a1c33d06760bfc1cc494182220fd405d493f855a16442fb493d802a24ee17982f5067524e6152806a926f0554496c92d055224d62ba823c9267054410682349263070c497c0eb00d524b61548234925707b40aa817a92530dc41b9833c924f0fdc48b492583da01aa491c5130ba524861ce83b2862b0cf419d835b062918f631e86c48ce715f41da465b8ce61b8c32d491f8a32174a48ec4cd0b5d246e1f780b88feb1fd400a49198c2e16c248bc6190b6124561fb83ef10a5244e38d882900d524461cf808c8f7b1ef43878014921f07fc0bd490d9096215c30588528de71bcc165490b8b0e12d42d4490984fe22da483c5dd120b2374360490388ee160a480c8b10cc523fe07980ce91fb16241ed85ac91f71bd436e48f9852a1782354c0590682193437786a891ef08dc11d80f5015123d62be83ab091123ce26385a891e30fa447548ef8b66174a476c5850b5523ae21083b291d3161c25a85aa8cf319e441148b5851622d416548e78d2a1b1e36486c691c712041da48db87e216ba46bc39b079d233646e86dc8de71a0c2ef46798cf21d0a341c8cd0de519e640d867911ae206447187d90d0609f441088150c2a18041f8881f104a0a2c14287a30f7e162c10585af046e08e425484b50286028440e88170a5210bc2ee88db09251b3e37586ce8d07238c3ec88d710321a0c41286011041239618783b691c7186441048d78c2e2082341c8e3103619e438a88130fe2208440a861507ca16241cd881f0b5e12d418f881d079e14a404780a10bbe235c3d146418c821a0a471c81711c310bc321c5e10de6190c46fc68f114d237637a86f291b71b3c37586f8918311a425c849e8cf3208430a86010c2e18642d1859b103e209440c87d90cf223043d146798516206c410874304a61d940f186790c861a3c08182d08cf319e4379821b0bbe050c0a58523103a2366234849e91af087446ac6f90cfb1bac33e48d38df2234637586b2919f0e742c148cd8dea1a3a465c39b079123261cf83b2918f043c03548c582460592461c201008605ea460c24b0e8522fe12588bd87e216b245dc3a50b0522e637a86cc916f076c164c14b059222d610d88b38d1e22c637a8678915f13542d546358dd61a42319c0010c6a18ca34bc6410d2d22b620e842506a522ae15682b704e922a620d842306a5229e08182cc914b017402f82c0914710842e846af849a043431dc043016518e61a086af000218ec31c48a1829e053444fc0590c9a18c6318862f0001227625f815902f50d3e1a780149137052c2494899829e14ac2494897812210c41df437b86f6105c22a4895882a10ac227489386060ec2448c1df0595) (q (ReplayFast.packedGroup 6 0x7740f18780853b0a7414d864c93cb1d1c2da85b713c92ab608084549557050c0b44aa985ee0be42c14aa786d20db422940df8a32175a06ec0dd01be1782552c36f06da177254ac4331529260e4c1848a953b1da454e4aa38a46127a550c6fb0cbe124254fc4f70ba12a76004801300221ab254dc28514e12a661f989ca952f14a42ee4a9585321782549c83f0bb2175428085110b6e2582548c301096e1212547c5230bed2a362c582450b55299e3ee8a66951716142c587b895130c5c291849c950f0a341478636950b0a144bb4a8389d61512540c7a70026002400886d094ff11a425a848694fb25dc3d54a7b893a128c0e7854694f307142a24a77850a29d61658a738d0629c629485de94df0f844e547bd80121ef24b0c00912c129b621684330d51193e0c1864e944300245104a6b80221aea534c6190c021fba533c013002200243644a658cd61a92531c1490a5a086c46a85de94c30f842d44001800219bc0c34a5f8b0e199a524c615144f12ec2d54a218022004c35149e58026004437047bd802600443de49618026004436b494d8c32185c3f1494b8302227a36fc6650dbd251e2c3858910b9250e25a84691277122424383630621203e2c38615101712ec2d4480980ba081a037c04f06fe01ba402c58d0a7a1272400c0ef010a02aa3fec57907651fe629e846f09e90ace105818b025a05440958571047608dc04e82b300d6010c0fa81748fef026404680b31292010c03547f58426292400847f187960f342c9831e8faf11ac2c147a1842608441a6478386ca0d8c1db47138b861c4c132476384160adc2df82628e8300ec04140978aea251a046c213073e025c062808c8e3f15e41da471b817a02cc1ee80aa8e3316041db44a1894215c4252471381960d32383c2f3076d1bd64a6893a8de30dcc4a540158e4e0052374c71f0dd11b8e39786e28dc31c0c37046d78e561b5a368c70b0da11b2638886c88ddb1c6c3fa46bf8e3a1afa35ec7230d791aee39086ba8d6f1ccc35b46ad8e0a1ab2351c7070d451a6638a8698882316dc20846eb86e625821a9c71906a50bd601782f48cab0dcc32a4651805a1942190c37306410c761b9831c863f0dcc18f43538e260d4a009c01306a500260048352802300441a94015900a0052374c7f900291b8e40580148dc31d0400a46d790120052368c7a100291b263eb80148d7f1fdc00a46bd9002005235dc7fd00291ade40780148d5b1d8c00a46a38f06005234cc7f100290d361a6801485eb0bd400a42f785ee00521a1c34300290bce179801485f30be400a43418d7e0d02000c6bf0001195e374865680b31bb402c41bd8d3206f208cc699023119ae34c866a8ceb1a6433a469f8dd61a7a329c6f10ca5192e378864a8d0f1bc434343fd8d920ff2037c6c900dd1a8636486b68cef1b2435146618dc61b8232fc6e30da1197637186a08c9f1bd432744e98dae13a21fec6bd07f9194e35d83fc86831ab41a041bd8cee06f208cc6610231193e32e81188c97197c08c406f8ca601ba02cc64b00b118de3278058800318dc000493b9276250a4b3c24712cd26ee5108a26931b00244dd496985e625a24c5c5c313150c5649d831492e7107c4f248a985f222a24a5c2f51295249e128892688230e74208496185ea26324a4c20b12e5117603f845c9283132c4b0492b848224aa17ec2511281024e0128092806f0bc417e4023804600da01ac0230069231615b8a5e8cab0bd44a4431185e60c42026c0290099012e014804a872f0dc41cb439586e20e521ccc37107310e4e1b88392815300ac05440ab805602aa053c02b014d19460e388c482c700b40b1454586ee15120b0c02d02c105960168164888b0dd422243a785ee0e9a189c2f30625150e1bb85428a8f0ddc2a3454986ee152223ac2f908e911261ba844888870dd4221444786ea111a190c2f506410c7617a831c8a970ddc2a5431f85ea0c7a0ccc1cb03310e361c6806a8c5f194402c4095812a0004317865494bf16442df85fe94bb00ec0ba46f78d0e1bc437b4a5b8296124e29184928d171a6434546858dea1a12498c07d12612966236812a83f7028c11c41eb83f607ac0354a578b82098a1d2c097074a023252ac18d0255294e02180bc94a310a41e440a58b2e029411c4a4f8af617e2526c40307fe17e2525c20b149317040c78262948f14d42fb4a4586ba0d942b44a438a1e1232520c127147f04942c14a3d8a46129a51dc13509190b1602f805d058928e629e85f6931f148c2ab46db86ea0dc423243d1829614a424b43cb879615cc1e8468d8b260c6c1e8429f853e1a3402c46518db61942133c537131e2852130c2670af6098251bc403080a0992517c7c90faa10bc3e34a27944e28ba51ac09b079928ce05083cc94630ddc1b984a492cf08e411b809d12cd28be2b5856d06ca13ac1a94a2d88020ffc1e44a2b86c20d7419a4a2985560aa40354a2785e60bd419a492583fa2492512c2bd057e01aa511c0a1017517f602180828bf717f42b785fa94430ddc1b8856a943f0df42ac49a988d21272020c041135128762348a149437023c21483cc833313cc0cc4a1988560ef234dc6e90d35285e04783c08c931ba43244a158b1a14dc24e46b389560c6419283bd02821a7231ec63d0d65284e2b78a118a22174249bc241126d283e1e783d10742) (ReplayFast.packedGroup 6 0x57411d4b7b888a0ffc5aa4a3189320c7a4cac20d05e9157e0bb807902f1126e4d781590986126c5bd8a310abe05ea044c20f046e07442f4823b01122dec4ca854693ab083c4ea4b7b8afe11bc11b85e90a8d2de62348137025e0bd42514b7787b61d22518c02902b2130c5188b25094615dc2bf8471047608dc55480f503a200ec03549358416161c23484b5094629ec24e815d0b8213ac279858314fe1214135808b003e0bda11ac93504691ef618c83d5085e1ef2475c39b07ae23aa5bac83f0a0a145c4b04b73907e1444280896096e316e42e18ab896df07240e6812a91df14644774ac38b7a163c5614b6d802600440048353042a2aa2216c415085a113a5b5c37d089908f612681fd03da28a4035809d04792da604c891a96cf02842cb8b6587ba235a5b1c0a101652d8620a842d089926762ca899c92a3091c4a84b5f80920fbc12380a101712d76123809d01752d6e05e80e901712d66259895a943b12cc50e431b86362b9a5abc3db0b5d2d561cd83db07652d162c2860b0b51227e26a8b44829305240a2889e96a703dc0534b51916222e410f8495011e0c5c1e74b4f8d72190410f4b4d8b0a12ec2524a158d2e1ae2252c53704ce28542528471169707340b04b4987360f6c2c48afb11ae03dc1d983ff08892b4e3108ad2968f161430485a887c316241f04b458b0a18242d54b43899e16ba5a0c5730769202e2c3880a967f161c25a85ae967b15cc1d94b3b8ae622f259cc5850c1a22f231ec63d089910ae218842b0d5122fe2c588be966f162c12488ae92df0fb44b74a4f81d203b45274b35899e16aa599c4c70b552cc603f8336965f0c0c1dc4b2d895a14ac2ab4b2b89b22ca61f685ae8a5b14b429386a8964f133c09a8176964b130c25243e187c213642d74b2388d22a22590c4ab06320ca258fc0a113a60f2c2c085eb047118f631e83bc8caf195c0494b1d8852232a527ca4f04712c6e1be8452919b178c46687c2941f0b4c4738452814b0f2c1e78a0f0b0203e40524b1994fe28be5178484962b0e6c1d94b1391721a72588c39b07611dfe3bf86fc961711bc2c14b05876a006405c4aff888a2b8620e83b294c30c141da435b898e12141ad856d0ac607142a54a2f803e0c424d7c587098616aa366c6cd0aad25a616888b304391f4e2fa85f7085209f422988e705a11f4621485f48f8f0fdc4e547c386fa12c42ab47bf8b6e10742ea46678b0e0fb433346cd8d9a12423dec4910da61dfe35083bc8ebf1624530470f83a2151233ec1e3051619f44cd470d87d216b2359c61715a501be03787c48d630c6457046698a16174c4b485770909115635086d2853f18042fb406f80de1f2a070c6010b5901be3e887d300de0e7420e8b19076501be35883030f7e0c2418782fb0fa61f443e1870f16221ef42da846b00de15cc1cd839f075a1f1c18e82f30ba2180430b8615145e1f243e783d506fa1acc3e684b514fe046c251406f8f861ac418487bd08d61f4c2da8b1106061efc3e8870f0e1a1f0447887c9135e121c53f84a9098e133c3e6831f0f9e1d7c5828413075e11543dd861915ea174c3cd827302961dfc0ee81690cc619a445888b9136e087c44d889901c214a414f8101006601ba22ac7c906fa078c08182d30d1e1a5446e86c715fe115422883d508520f243e34b0596260eca4d7c7d10fa623c435884810f860c243de846b06061efc58c87c90fa626bc30c86010c2a1eec3ea87cf02062c143af81350efe077c169868f11ba1cec57f82530b5d2c163e4837d0962078c169868f0d221a4c46e86650cc22bfc0b485570286148c294849f0f9926be48585b10b521f342c2858b0b121f543cd87c706321cec12882530f762c2c3af46b18fa61f443e189af134e1f245888b050916121425484b5098e133c26687cd0f9e1d7c3df8b15084a1ef435883b516330fc439d46b18fa616d41be870f0ae60e6c1cf87c707aa0c6458b877f03ba1ac43ea86010fa6174c13a89ef0e752c5e0988139069d2c561db83b90af22c4e2d085d0960b269c3e1857d08d62c141db4b118f86141428b87bc961f11a42514b0d811e10a43f846358c6a0b4a585c28b15c12c262c083b2960f22b455a4b05884a1ef2581c3b70906175a4abc4cb12ad2c061f783b495ff16142c585890faa1e6c517828b0bc103fe07f82cc95fb19843494afb8b120f6c4654af9839a073c2fb41ef840207ba57bc6210b5212ec269831e95eb162c12285ac95e70a2c10e4af1829626dc577c49715db197c33f4aeb810e02aa1c6c46308ce10ec1c64ae98e3e0d843fe499d848628a411b823902be2672573c5970142235a572c19502552b8e106820f05e52b862578adf8296125436a8641136d2b76181867309112b6e466854e95b310bc2ee4a89828223741de8a890bb92b5e2c384a3093a2b560e7816095a716241ef85a8920f241c2264ad18b0a182c54c48ed8c1a23b2567c295159b26dc46a8a7083770a4c1488636837306ec0dc8168959714d42dd85f4959310a42304ac78a4605742534ac5852a177a4bfc2ad12fd2b0e1d08582958305041e04abf828a05a255ec46d09152aee555849e9573210c009800900221b8a55bc1e3059527962db85b50e8e00244f24ab58a161742535ca6b1567142c28b8ab19076004c0048011002929ae43a88330a22004c0048a6a955f))) (q (ReplayFast.packedGroup 6 0x232a36dc42108bd0d2608886da819f28541de4085841616e41a4806900ce09ac0678085001e058c11f4a6d86e601a41bb8587093a29b42388160985b188c5464929809224a24d4c37306ee161c4d44c2b8516086a614c59117050d2e1a4834b14d6210a613c251184b16244e64c23905a2bec4144c2184b61a1c33d4c1f83a215225e5c8731796219a60ec04f06ee0dd442386010be9306e1f48bda96532d5c594831c98330fcc1ef831c8dbf1b7c2a84a1b9436178260bc1c50a8d30562c5824b1371304e0988c0d036903c60788931038601ac03c80b5017a089440049c18262146c4e04c118ede078c4354c0d8a0e3032607c7e30fd21f643f78bb50fcd303628d801298031dbc3b2876d18021dca53eca7d0f59302e3b88873095a21d2604c8750962206a603c28b0de530161f283f70639300e2e983650ba927e601989f898031dd45da877a97ff0a5410d4bfd883a10945404bfb888a01740768bf9809a02d25fbc3ed11252fd6187871886bf15ac1af856497e71704151c2a30326098a5f8c25107ea16c2523c5bb148d2fbe27f848697db084c3684a5789de295a5f5c5010ba528d61d18a3497d321ec14587ae97cf18941f48af497cb090c11c4be384fa09fc2fc85bf00dd029e1cd88cb01ee0c4c00280a697bf2f7c5f0c4c710f12f7e2c485a89547050c5514bd587ea094c5ea4bdd8afa12125edc04f0b512f3e3398484979b26145d4c30307de19ca5bcc8ad16e310742e84b198b0e2c621adc50d06b51fde00587f6856700341594a4f8b22293a57bc65515ed2b962398ae494db0dcc1bb84a0865312bc19440898b2a0222296c36f0a5910ae1b6842a8293009c0a4438d8db60e323fbc2470fed26361b68a6c8deb24a437a44a58b1a1292159c247056524be5d5892e808301044c64b2d89722de247bc00d11ed075e0eb8b2c949f0afc52742678b1a099a5a6c60916992bde0178af694bb07d452e4b598b222ea24e9c59713a5276e23489da964b161c5924b4789762d1a572c21115c92a462348a9093ab165c4ea4b398a162d62559c251167129be2828ab29443162453747f98b761fe2402c46f10091e1e3c38a2092c320fc4b04a31805a28c2545c5c116e11bae01786ea8cab00bc32a4321805e0c8218fc02f063d0a0616582d30502041431b4a65908e00245e64a098246058a027c585009e215a491c4ad03c605a248dc61512450ca60b58a6506511c4e047803101711b1636a866b02d119b61f880050b12162c2b9803d04a62c1432dcb5b0155013e2c2887b009e16142b9830f17ae0ed22cdc0770099013e2c2804f0b36222432d83f104a6282222ec049017a0cf422e80b88cb716143ac459b8b0a1d642a6804f0b0a2f3c43887330caa162443285871106211c2b983f1076a0ecc17d84130cb62094189831907aa036434f86c50b36223a32dc25309b2012405e86f500fe0cf22cdc4cf13fa0c0c3f78825020606261ea89d6822f14242e940d986fa12ac192404f809e19fc32f85851516161c441858910ca1dec5eb814b0ae60ed443d830313d62092027c585111e2a2c2c388830b1221943bd8bd702962f3c43888450e6220342b985710436087c13e809117ba040c143827f00de2f7c3cc81db17b6166c1d987130826173c027813b090e21ea027c56f0aea045c3188633032a1934336826b009e02fc0c4865b01b1166e2c28a8b0b0e220c2c488650ef62f5c447814b043609f410f875917ba09fc0378bdf0f322f6c047856f0aea098c2cd81950e2715cc1da83b306c210745e6459b8ade15d4131858517ae2f7c39988470ae615c435b8713027602341da83b306c22f342778193090e174c03583130b36011448d4bdf8e6615bc2b9857504e2098c0c5818f0e262f3421283b297bb052c3ac821b04fa1ccc42387ef14d209442d88bdb0f3209cc17482eb020e07a25edc4a9029621ec26384cd111220940ee831902d2198c5ecc8b909292d3e5a783c09403280410d4bd787e21d625eac4d50c4216c25e9c30307692f4605b83b5017201dc181804c979f16142b988f1111d2f36423801300221ada5e5c81b176a216a5e4c85307362182573c3d307aa1d544308ae710a52f1e2b88486978b083c36b4bc382b216545dd41b78a3206da5e0c2a1041608da52ec13314b901062688040977f0b6c2e84bbd89a212124c8c4d11321260e187848b130611ac20e842500112eee25c8b0e977309bc1754bb78a0a174a58cc469093a29ec1a384eb16310c76017831c976b12ac29487bc96af16245ab48f7801e23da1bfc37f08a52ece11d80f5046d13a62b2856b06be01fc1ca41858a4a06142744bb1874e160a3e8c5230fa12ebe2fb85f501f2110a5d6c74d07d21d22189c3b507660d841894bab805600b411d455f82ee157c1044ba982aa0af411b4ba782ee005c0bd48f7841a23da5d2c1f5007604cc0be49c3841a270a5d1c57d076d03be04280ee974304dc0be4b9f852a25da5cec86f0c2a21aa5cdc8550c2a21425ccc1df14d21fb25cbc7970c021e625cacb911727188c30c888697231fa430a87ec971f188431287e8971b1f7c30c885497170a545384b898d92188c00a494d929a21ba5c3c029005a05ea219c6010b550a7614e864d086617825c2c8fb02c92e0e1bb83750be92e06023817c81df03bc0544b7f886e16f42fc4b7d841a) (q (ReplayFast.packedGroup 6 0x20842178cc1110a040c58d86c102822374542806f0696023c1df4cc1848e05642ca84bf094615fc11d8bb30162227265fc49b10a5305e25184a108de305a24dc24702b2165460284c3093532ee60a8cbb07e21f7c1f8885707e2212c1f8824b0b2a215452483d307e21dac1fb8849102a21442178c738206078c6394b19896a2c6265ec6150b5532ee60a859507a621b43f5888d0eee218465e885307de222c4108a890f2a09c465d4cbd90da223460a8861085e1fac3bb859507a6040c42983ef10422a2436d8cbb80de32e614288a70d062a12544c103085e076c169868f0d2a21dc363846916362a2425988848db7292c34a86c7089e2c6c20986da94971e5444582cd05a609f40f18a4b106e1b6a60ac3e518292c2e2da8b0a98ff11c463f4cb784ba034c1664c4f81420f745b38b0505e901062bf81590082313a65ac4251935247e139891e993700240098c9a996716ec2de801299630de41924c67848e05646338bbb132a08ea657c24702b208d251cc1590479068e2dd8a3880a313ec02881a2995b056411e817a995716f421e85fe99532f1436b815d046d329e18783b4994b0c3c651c13909153286086810700d5327e28684ff12c1327609b812f0dad256609a8958993700443704c99816e02f404f804300d50a1e14381d90595325e2638bda992b002400880130d75324e373869706ed324613885d29547078c258863f0cc205a45518c68991f12d45874c8d8a4631a214fc5b3053d322e021810f017922760f7889c9913091c11d8c65178929762a08c5e92f729740fa897b0dad321e4e182370dae16045304c8581021592641c519091532062de8c4098ff05742514c7d87de308a63dcbab144a259a4aec15112b931e602f811498ef1f5c6204c758b7616f4620871e98e72c6c638c8e705a531be01c80bc98db2eac51282370472057c04e806a98d701140354c6983c61f0a633c03d048e056411a823b18b224c4059404189720102632c03d0171318e26184d9063d126e25184a10afe08ec11b809903a2126a60ac3dd10a512660508b5707362d9c5828499132a3052630c5b30c0a17d262fc4a70dd6127a62ec53d08de129a62dc505091531662bf815909462e9c4ca4c578b761f5a62ac4b908d2268c627858298a7180c2ea4c45884a3112628c2b7041608fa627c159132a2eea626c15500d5312e2de8c4998821222623c425083a29924cac20f13290e0e20f83e7070530ee2118c3a988b004400480130dd1310e004813a98830c3c1848353187f004400982f28d7b004400980090d7930f62128c3b8a2e253a61cc46d0b0530de20e8b74986b1754601841d12c125d6105897498670c141dc4c318b7e082c2c14bc5841a2f12614c6031569308e25b8469130a2dd41ce841d11253076015802d0469304e411891f0f09276654e89d9111d2a76300860b10dd25ce42b860110a9058608d8160891b14dc24f426792e62a72090c3af091a1214090857f08d600441a980091551088e133853704461282053c39b014e0f3a606c42916352f7e2098450970715f41d6848a96db0ee45a9c47d0ba12b4e5a983c8924b0c0c5ee8bf690270e6c409406780ce2492556c067181903c603380f094eb019c609498380ce260a11ec067047929b60338b6c814b019c052466980ce19a24cec067133907be03381ee8013019c004401180ce00423fac0670fe91fde03387f683d3019c0f442b380ce0aca009c067002528a60338a289263019c4984a2580ce28924b3c06712cd07ae03381ea925f019c49746a780ce1a9a454c0671151231e03388c69273019c49c406b80ce01aa186c51b061926a618583b8861b04e4186848c92c72cb44da492988d20c242c185c10b862582421c2710f2920fe10585b90b0611bc1d98837883a10944b0483380f602040bd482f898612d43b848298986211a409c3d911251da62638ad287bf222c43783df10c51d1e3108bde86ab113c1aa84528db7222c3ca88850b72144c2eb437590c62d5442a4371850a0b321a5c20b0475019e41f884306e20dd4033882f0c2e20a41f486da80cf019c1a588370e8e20a41b9c4c30b0e094c46d434b86e61da41a58bb5102620cc3a348478492258a419c06709b20fdc494437386e60dd461142d194da0b42416c61904de174a3eec6170b591da642188470b6630720f2c31901b1041608281e505a51c5e1c08aac80cf019c3b4437782060b4a1b3c31907790d261f283ca80cf20fc033884280d30fc41dc406793520d2c0338617105e12b430c87dd0206078c16986930cc2180442385290aae0e043e1871706ce1bcc31a8a870c92008a033c06900ce1f743a38c27105a0d24417825106ee204c4af84cd106520ee09181608f4f26dc46a88a086ef09441a58bb5106e161c1bb4069908e013c41d8b8280cf019c3d38069108e30a441dc5b3108501a64d48069069602160f18a7480d326a424780670f4e162c0b3806904fa0a14037820b10860214504883b046d29b657e8556935320dc41984b51351019e1638167042e019c618883714da12d44194c318cfa0d2a033c847009e019a1a5c34b10650d261fa834886ef22f4414406780d2019c1ba83770bf62e0c160c5bf058120ee1258746869720ec41f837706e20d2c26385630c2a210a617c0990475273e2cb89ce942b09fc45348cb87ba) (ReplayFast.packedGroup 6 0x2c6c1bd84e508550456049888c81d7024c42b40a5822a02ea049c0cf01d6024c41480a5048e162c5a18866814b03ac12380930b16033c5a1844f11b62cac05284d50a5d113e07582470126033c2278321093225c426c845c893303ac12380930b16033c22785af109218bc427444f848e162c41f8c630b5d0efe26a84988127024c43640a5848e3372049c88b0fd6033c0758093048e165416180a502b2322443080990206214c1df83d5104201242628c8702f624c405e43bf90c210bc2ca81591912023c12383bf0d1e1b0422784130fee2c2411b47f7889e104c2ca815919120274123827d059e074c3fb804300d625b466547f782b222740bd8885098a2c6c41043bf885e05041df472582b2165425c8b2d12a102960ac8595048e028405289d5128a319417a428d807a0c4a049c0930b2e0c842b9857101d6033c43f887710c2214c653828d10420d560248724851b1cac3948807107a091c5738bb5051a0d54442806f011e132c2858957090a04bc17987f7011a02e402181148e4b0c0c268833a893307bc0bd434b805202e2049c0eb048e0b0c067809306960c8443b8049048e13444ae833d06760c1c49e8ae3013202ec03f892e8697091c0678cdc812703ac12380cf063e02944308853063e024c43f882100de2b9c1464093863e20f4403872910fe20845738355011e024a161c02b005a01840318c1d06960b0a1b8c7fd16d903ae24c83710b16092c06785af01d6133443340eb89321f8c1b880cf049603ac42c8725167e219a392c8190ede162c12585ad173a078c2d784a910d214a418c8a850f92082c379827d046e050c4918a0b092d19e623584f481d70dc42c5824b019e16bc41f80eb063d126624c87ed09320dc412580cf0cf22cfc3f246798932033c1b8858b049616bc2d686150cf213343f24679863e303c41f87e089330dc42c5824b146222fc46d849917c218a224cca310cf212641b8858b049620bc46d449986e228c445f86150cf2033c24c858b0496236c6008683899a1dc233cc371049628c406784990cf22cfc45f861510ea033c1b8849904962cfc2c588db0982216c21781e310360f5440146798b16092c46d8679099a22fc30a885b085e21cc43a81e3152e040c34182d28cf322fc30a8217102e10bc33c83d50e4a31cc43e480386fa040c5074725976a1c9440188390859205e45f861510ba217c40b81e30a5228ce6498c688933092c24c8cba9463033c1b88a3304962cfc42640eb8982162c12580cf014220fc51880b7046a0d2c0754a339466213c2c5824b0b5a16bc42684cd0cf22e6c544cbb510912a160f18a769467092c66e483f8b16092c052c0a101491e2e3c58785176a1e4a1b8c86d06e21faa36dc40d074d0dc665e887f0b2a1ddc06788530206222c36d806f050a0dc434788dd150a17844308bc9085228ca36dc5950db62f2441f46db820616542178877184620841ea8a890db5338629185e2997b32f44364cdf8fd21f944be8a4a99bb165c05080a500ee02e418f803f132901de2cb80a1017202dc03b892e997b32f43f54cc5885e0efa65eccbd091e033c037828510a6229c34788dd150a218465dc0a1197532f665e80a1198932f642980cf197a33164458861085e214c3bb8729100e20f410b810310861a3c46e8a9710ee22142858a4b104210b61ea842c949713245e648439992210c5254cbd891e32ee2cb88d707360c7c1e683b3076a0ffc196844501da02d263cc5b90b0525262c0899513a5033e0678cd712912f2e26a8cbc9293033c446428f825a05d40f381f500d5033e14783f1019e212a32cc4cf10cd18be26a8658819f0a3c1f880cf1976213c2c582470c5d196640a8657976a2142317c3f107ee0f9466a8815176a21445cd88ae81d703ac63c82c28a5f2f2c43a43c382aa05d2147c86d0fd632ec1e9883d100e1ca443f8853122a0f744108cd5051e023c1aac319085e0f0c46886f906a90a3e445885307ba335465d887f122a208406783d3051a024c037428d885e0c643bf8a84812710bc18c877f048e25241058bb5110a1cac3948807107a085c1aa897704fa0a3c1468933047215c404986590c5e01b4035808d0dae21dc09b895686ab040c217831906aa0f0a216c103085e0c6421686ff0dfa1a5c35086c7059a33141e181010cad10b62178319077a040c21783558d72050434b86c1059a3314216810106aa0a34354852f15b1336e34b82cc8e0f0bdc3834c4d983a313411a40cf819e1fac66cc3f10fbd033e067886d07e2212a067c0cf11160fc442a40cf819e223466bc3f110ad033e067877707e21daa067ccbb07a624540818cd907ca0fc466a884f102a2ed418c88511736033c3c4851319ae32462dc8c9099b3040c48a83d310fe214c41083dd10c210bc18c80cf0db6335e0378a850d060dc2067c42f0206076c06782d28db71e5413886da99ab21841f8884899a7082c13182371413071c5044cd18c2a2cca543c18f09e9195e32b8a8698d700a46354ccf8a322af2666c1db0595332e0e88c5e9993076c169437f81a60972080c10106fd331e13880de998b0a3c07f4cc186c23302661c41d084a0ea4585858306a60024009801105f12df62ca8b7c99832ce42858311003e276a65fc5b90ba532ee2ca83d319760564123849b0e5621b43f5888d197e0f741f78861063a)))) (q (q (ReplayFast.packedGroup 6 0xfc438488890c2a325c43d47098fde1dec0f183f1009e1ee443d810305a61a4434986650f1a220c25a8469154620943848bd28f1b052c491468d806605222f1c02711190f2e42b80278796009c43740cf8dee096a013c5e307961f8c04987ad0516009c34683f104a60dcc503886910d61e6c34788910f1a033c433479b91ba29c2346c3cb10d9178e1e5884a88ab11ac62d43cb88aa1fb422a83cb004e024c3cd87e10bc60fc41298373140e1bc43468c0e8f4f0e74570479b8796009c1ee85e304a617822f1c7eb08ab0f2c3cd802708aa094c2f187a70da2218a3d3c45501261eda2f1cb570bc623f23cdc88b08ab0f2c013809308aa0fc41298373140e1bc42f0868d0f360a2c453868f11ba25dc14588a70d1e2374503885d14e2217a3cdc7b10e631ecc3d58bb50f451a3612983f1009213644f9833d05fe1e6a2f0c6f10736162457d88d701ee2bfa22ac7310d1a0a2c1e5802708aa0a2c1cd872b114e1a3c45888dd15e6023c2f0889710ee10a42b887f10606224c61b8bbc8e631a341e583dd0da23352346c0930f690f2e1e588548bc7135431443cb8e621f7c1458853004e094c3d38a0710a21a344278529114e1a3c45888dd15e6178c450808f085221241e586f198c61bc23d3c7df05160f9447088488f370e6402f8081170a20ca346c4c30b0e16ba1bfc46b0a0a121a067cb43099e146409a8bc6804f033c437879b019e1f8c3b780930f5a009c1bf8869101e3044346479f912e1a3a346c587051622d437981430a461a34433437f8516052c56689b710d62e7433d88b10d0e1a3c666878d0a2632443e4837f14011e6e067886c8bbf21ac5ce88f2819f033c2ef87ec8c871a8446f45df913a1e6c2ef80cf01261e7432180270f4e0a543dd879f0b72161c45d87e5194e11a436482130b051e7e06780930f3a009c32185df0f3622743d382950f7609f43f087e5076610742128a67076a1d843f3814b0b72329c23583030a0a1f6460783d5176a0c6430a84c70f3e2d3c64884870aea023c09d811d001e09ac4d6805d01ce2fe23d3c79d0ec21e9c2c388d48f4f1f8421787e70f4e26dc34086a111be337c3ec48df87aa0d9a44ec643019e1e6c2ef8093004e22743f248d9885e0f545b5489d8ae61f843cf854d0e120c7444e8c0e8e1315cc2be89cb06061334384898491ab1f943b0879d0f3e153456687e7121612d444e831d06061c245e6479f8fd22e54479479b8c86177c06780930f3a009c3cf82950f7616241cd8b55076a10742128a670f361f941cd8ca706062354364479f819e1d8404980270c86177c2c4839b0f3a2d541da841d084a299c2da879f0fca329c181846b0fae141446a8215023e29fc24387e7098e2b343f448d581362fec51a48979162237450d821c8f3f2d5420e842514ce16d42c4839b0f361f9465387d704261b223cdc47311a9177e06787ea865b2c342f040cf81261e7c06780930f6e0a2c04980cf0f6e1e6c3218027114e1a3c19685de819f024c067879f8eba190c3cd8027065a1db43ae86d185162382067c6d10f36033c14588df0bbf0a2c45888dd185626dc4bb85df0286217442d8947112d033e36886430f36009c04988d9019e1ec440787af113a12d44858469063a261418187098b920ee2067c0cf0206246c34788dd0f5610bc3d2879f0e1210b43d18a970f5e1ecc2858a4a923716e466482d30efa078c138891b0f652366453868f11ba29f2368c093004e190c3cd86d1065b0a2c2c4839b02060b3434788b115e6023c1e783cd16aa0ed41ff844500ba03b405a8019065a013245dc47111a91b462c4839b0f5e329c46c806f019e22ec347868511ba09742ef85e1017e148c2148afb146a1044368846d12861ec425a890b093e2d5408d85c9090d250e2478a71063e29bc49ec4cd130923662c4839b194e23645fe8b5491b316e423587d717da23561088c7891a7107462048bb819e229a3cdc8bb01261e6a45dc877004e190c1cd8ca701261ed4145825702060b3434788b115e6023c5e846438c861f7a44ec4b508d2161c22e8a7b0a0a29fa44bc5230d1b12d446c46438ed6214c013873110aa190c214842f10920a2c45386930cc21a3c458858915e626dc615808f109e050c426868d101e12d4234881510a2323424f46438516190a41fc61511e520e65ff88d50bc120be10988ba902f0c74227480391a6178a110c61504411fce0a58bfe862b0c5400f833a804f009c1f887f310d91fde20e8c448fe7009c1f887eb0126009c1f883dd0f371ed41458455820621844bb8cdb0dfd009e013884a8443131c3344027804e1f7a075c4550929009e3b5809310a60fdc1f283d3004e0a2c3d440278f521fcc4138849102a10bc453868f0d2a22c40a086c7112e04040754025804a009c110473181261ea2317c5871491113e2c384b5089d14be43f8499895e208222ec4a3093a046c56a444f88d22b5c25180070236250a08ac519192103ae0a4821a819f0a2c142879a8127024c06780eb022a162c123842b968621ea0ebc313003e0ed2075c093019e045412580eb167e21ea075c093022a162c075824b11b61dec4ff80930fde21c4441858b01d6092c46d84a9019e20343988825063e20fc43281d7141906e60dc842a83af0c641ea810303c60df416986910d261a5434f86610d8e27e43e1855903ae) (q (ReplayFast.packedGroup 6 0x11a41ba83bb063a29ec24e845d09d629fa161c5db058e009c12588a684cf022402280d30bb60b1c01380ef0586185c21088bf07be23ac21682d30eba1dd4145879b0d1e0b3444880fb0eb6146445185b50b6e099a169c2d308f110b630b842c88f31ecc40f885f05161ac21efc4210c2e2a642b98bf685a719f4542806f0b72228c28b85050f4e2a02161c089008a034c2ed82c7004e03bc3bc82d30f6e0a2c0a589b70cfa19fc443865f05860f7c2b983b5060627ac41142d38e5e123c2ed82c7004e162c125891b0586236c18f8823110e12a45b3852903c6218c53b831900de082c2a1879705a6106420f8a8b08f22ae22a1cae104fa255c11b44798fae141c1cf8b1717050b4e464820b0bc218bc23c8543183e13cc16982388c5f082c2f084790afa18bc2838a868c5f0e7462083b888f30ec423c85828bc315e42e085c30a2731041d8442d858615bc55a40d3808a0b1c2ed808901de009c43c80d30ee2094c21540d3811201142ed82c7004e21e430b88bf17d21ebc21080ef01a621cc2c3880f0cce21d460481e3156e1a3c34988b10cc2086c0a187fd0842228c1d984f70afa0e6c2a8831d1479034e04480450bb60b1c01388790c2e22fc3d78be9084203bc247867d136e1da433d8687085a01bc12e80d30a262e12069c78f01a622da216c5b9114614043d38a6a8857108459e87dc85a715f42bc89b2808b0b1c2ed808901de009c16987a9109a215430b890b109e011426789d4808b176c163876b008a19f442842d38bb60b1c013858b04962c7c42a40ef87ea009a044c74901de1cd4044875705a61ce4145874f08561d2c21687510b0e203c4ac890b0ea61cdc30b81df11221d3445a868f085e050c46e8ce1118110b6215874b0e920b4c39c842d0da21d32216c4cf0e920b4c39c828b0c2e10842d488a90ade1cdc55a875314e62242215c4cf0e920b4c39c828b0bb60e6c2c486b30b5220fc5a4875308560c7c4ac87370f3e2242215c8130606109420e85c91322326a169c5db0b1610ac423882904921f743a184d50ea21d342f08b6d0ea5022607787350e920fa41ed874d0e961d5c04486d10e7102261f683db063a0fa43a685db0b1609245e588f70ea62dac3a884c3135e05645928c1701122e9c37040ef858e059c077875705a609543a78b3f0e8e131c50242d38e92162c466874d0e9e20fc3a981e3085a109420e8c9b0a0a11ac08182d30d221a4c3328661127a1d0c63484b10a4614a44a18750885b1d3c3a4858b107e1d4c466874d126a1d44081858b107e1d4c0f182d3085a12c4317442d8d2619843488665085a148c4a149358e92078c2568529192610b63e1842d0aa123362c587490c2e10842d4874f058612d43a98751150a1cec10585b90ba211dc28b8505119e326a317cb2f0e8510b63a184f712490b0e31088f281df059c3a482c707d20f6c1f6874d0e961d0c16180ef04aa16942d387571972085c21783d30e8a1cfc380873b041616e4081842d0ea2330c2ea82710e6e33243478b230e9d03be3a482c30e9e03bc3ab42c38b16161c39c8b810ea103be0b383db07da0c7407782c319a21d4a161c3e90e9a0f6c3a5842f07da1d0c18e81e316d623343a8852308d212d424e40ef8bb60b1c13e828505161cec39c820b0b72162c1618237047203bc1358a090c5e24d25b9c7a70842186c5b98b858ffa228a146c04905192e0614583db07da1d2c358874296db2ed43a54b6b87b60fb44f0c74b176a1d0a36dc58b13c1022e04586da965300240098aa8963f0fd43ee449b893620a24acc4b912b1298e294855109ee175a2cac59514c52bde2ca8af6830b13e40c24abb8b222aea377c131199d009601286ee912f091c44b47bb97561eea531c24119590a6e14d8a6290730a5441c45e187b61782586c59519512c262ca8c5495ff0e6c6274af78972319a570c1db0de52b362cb8b1e851f00341474abb848e31ea51cc59514712a8e2ca8c6c94fb15d462c45e384e2178a530c3ef14c10c6e1ec831a949716cc62940418aea0102492c4cd124929262c88c30938311b44e048ef84e623ba051c59701451fde21087f69477181461d4a318b1e32aa14fc585053d03862c280e09437164462849758b2225d20d1c58d0345284e2c68c5c941f165463f44338b0a10ca416c5b91059283632a8b28941718945f849ff98322bda41dc1c710752566234895893c3165443f49b98b2e26e2454c519115225624eac253123113b62898c9088eb13b423a4045898e142c30b88a9090e08841fa8af706b60e2c19e85630ada01140d489c9838a08123b4c6170e9e21d443989510cfa1eba1adc6170442131c285876911520c742438485003e0c441a38423070e0d6c509856d102e06a463f813a8e8f1d4c39c867d0ea10f7e22583df0e8e218a4d6c34706b5255e0a186c5092d25462c589c8928b092c2d649438b0e12d42348aba92370fcc48e48e189ae07bc5c0806a91bf108c2e848d5880a034244ec61b1139229e2c583f50fba2cfc44048a1895e1dda44ec50b1152255a44bcc1d1916259a3e4c59513c1028e1d180a307991eee5d981ef02e91eae267851914750dfe267837e8e132ad46608b388bc714240c781ae8857136442340938a3a175a013c0270126223a1e5c2531685024e049802710e2178c02783cb07e21c24129842a8e13) (ReplayFast.packedGroup 6 0x6941354a5d968a28f65c8873d004e176c5ed4a2f804e1cf2478c8cf18810f162e083c486e3185c47884210ae60dc42d44a1b8032196a507c19b0255267e0bc817b03ee04fa3cfc5910f3d1c3e4cf870f16fd28161378cbe93d7107465a49a58a4a12424cfc43718c1266e5d1848a9287021442b48e387ca16241e5411d8fde16cc0b385d316f2253c2128a6711c62abc08e87e7095a1fac027813d128605a433188b111721cf445f879d0ff326dc13e81a3951e226a08ec7f9034604740e4c25f0392065a4a1c46b0b66050c0a5879d133616041cf82751156250c2fb81950331266e524827491c72de43f7894f084a299c38887e5162e1fac1cf899111c62f6a4c8c3f10e79262645f873c92bb0fb42f086551395255e1f880e09287286c2c882b7136512362c6848c926b17542e98c03083a1414533493387b60c72494c5b90ba9246e1ed8b10923315cc21083b091ff22e44c4428f82a20a3a47bc0850f2a18643c0465b8cb602e21a5c02b0695237e0ab8a5c919b163422e48bb84fe26da45ac3b718ae32042c148a98236047c11b40e381c60872453c10f1942009a44ec5ff0c16110a1bfc13506fd225e1d58bdc90871ae41de475f8bb6182464b470d8af617fa0fdc20f03f50f7e62083de851718043af828a824330f42d985db0a161c345bc812085170f6c4b284cf18c60a2a0bbc12f02ed20d65f58c34905315dc625470d8b6630a215ec5db009e182c386423f8b22055415e823e807700ec099802090272bf4165480f8a22237a401ca3b0a0a29b23ffca6f14d6140443a47f1808e0ce23ebc60b07e62d142d684d904a91e7e15b82368f37108c28e894e8ed3254c28b895a8ebf13643af44f389e6072c2a2471386a61c4a093c00f024e160c20383a68e8f049c0078bb08e270044594464f828e193a379c40b11fd1b460c1825a8a8717042a146b3945e121a33ec5b708361202317c00b00061b82310c1510dad17861f684cd06060cec19a807b0096005c56e44579176115a2a1c4ef04d114be59f831e8a2718542638587101e2ce44cf83af188216dc55a44798af216d42db851285a70fa4169445798f2084c17a442d8f522cdc42843df8a1a12121e2c5c318810de61ba8773096220721bac4ab095a1d92196c58911ad0b3646e88b1065a261a159c1db0c690a2e1ed8589014d0a162358bee8323050c458821a819f134456e408988b2232436b4085808a21dc0678045010a1ed414587550112176c1638027085a10841f588c908b21b5c097889d110a06443ca895904ce21fc0378a9b0dfe1a5c3458cb684cf16e46634191808a033c21685db058e1d54013808908420fac46484590dae04bc44e8885010a1ed40ef8c070a5221fc4cb87a716e9033e02280850f6a02242ed82c70eaa009c216842107d61ddc067887718fa224c43f85790cfa120444240cf810a0b1c02282570eee1ed404485db0eaa009c21683eb1042033c1338884819f0a2c0f184b1156e1a3c34888b10cca2bcc389816c810b01143aa80890bb60b1c013842d08420fac4648085048e033c61980490dae21dc268895c819f021402287550112176c1638027085a10841f588c907be0c7422b845917862f1436b887f02a204bc236889d025622140bf8285032201bc0678a9a83230114042842d0bb60b1c3aa802708ae022421083eb1192116436b812f113a221441083df10c20c745e1887f063212ac5e2815108da04ac142879b0dba14a4123872b0b720acc0c88795118e077c531855704be0de44998461011e10a440183c4850b01143aa80890bb60b1c013842104fa0dd2042c0450eaa02242ed82c7004e10b421083eb010a2cbc22b4085885a022402285db058e1d540138267010a2212133c3eb16e502162168457050a021403780450eaa02242ed82c7004e10841f588c908b21b5c236877703c62a14379887f0db6148c0ae84a711d60c72042c0450eaa02242ed82c7004e10841f588c908b21b5c23687770b72099c240831d110a078c04286f310fe1b6c5634285808a1d5404485db058e009c216842107d6232422b84590dae20843bb828500de16e41338861063a11e443f852f0632120444281e30a520b3436686d50d9e0de434b86f910862a5c07d8ac88903186c55a447982ba283c3d383b909022b946204459861e0ee222bc04510ed10b6022888a87bf2d9c2cb80a1063e0564644437587d62cf444b42cd8a5212ac24842c396ce2182133c20b07362d9c588859712520c7a0e9c4690966276c2428a0f01a7007c179408990a601162ed82c7011203bc02280d304ce094c1b984cf141a009c5ea891906aa220444384cf108e2d5c29487b71046218c14584ab06321e6c347889113361e5c0e98b2702862bbc10d426781a6011416385db011203bc013826705860b343b9890b0c2e1de2166c2c70bb6009c07782cd0c42202c44082d3884210b2166c2c70bb6009c07782cd0c2e0f7c48588350ffe1ec443e881d0516078c4cd88eb09621a3c348885d1162199410d821d01221a340b642cd910e0b1c2ed802701de0b3426683031102161c4858469134a256c1dc8419083e116455c833f0a0e13ac00b813b0236127a166c1e30bb60b1c01382cd0e5e22043db8587121612d4234828b1336115c34788b1043608740a1808f09460c741cd87f0859b176c4408587096a))) (q (ReplayFast.packedGroup 6 0x1bb227fc4ff0ac519b6395872f01e219b4385800d0c321af2336c70f001a002c001866c8e1f0034001800b0d6e1cbc39586010e561c2c006800300161c0c45f86ec8d7b22fc317466d810a1b22334c00d0c5d03c6006800300161bb2055c84f01e221a405587e71102187c334875108420ecc2b989ef10fd19a63a880f10cd221a2240c24d04de120417581fd127119a61f5884e816b133c2d840ab9102213c078886908421d441f580b50b7221fc33480850cda27b460d88830156228c35e83b309ba0e74407879a8d7b19b40788869024228ec3bf467d86a21c3a05ac67d033e0b1c3a880f110d221fc33480850cda0fd44a887dd110622b44b28253016a1d7c35e82750f391af635e84dc8ebf09d42e946bd81e221a4282870f100519f63c8867d0a3221ca33ec085110616cc07888690c0a228c427466d81e221a4312860b0cf910b62b9842c8a87041c48c4379809202841f189371941095625489d106f103c6427888110fe1d441f887b1089603c401385bf0ebe21f433687730fce078c33482550826251c4a581030d261a5433086c710e6272c40e837d0f861f4422840f18f6221fc3a8825508961c8c1288881128e20b413787d709020d941dd885f0aea213c20e83f10d7a295c07885428f63220443f87510896251c3e689c70f611f363e6884f10fe1d4422589470ffa1f9c12887d704aa104c3af887d156621ac441842f11f21bf436388d910e6133440e47fd889621fc3a889470cda1dcc12a875f10fa0b1c334808503c6009c45689c90f6209fc165868f0d2621cc4588661043a023c427841d07e2272c18f881d11ae1ff463449c9889621fc3a88947138f22fc42747fd8a461ff2336c87311021d44225884f10fe19b44a384cf10d61f9a4ddc3af0179217e225894710bd254e150820b04c5045e139811684ab09543a847fd8c022eba12ac87f0896213c5aa83f107721ff41d985810ae60e744dd80271102251c4a985d1175e13ac12a49bb90fe213c1f883b30ae6112c4f78947110126b61298b34931331c44eb45dd92ca249c013452d86fa2d8446c842f082e114c08080fd0a5a17724c0c135190525f665080af126d0d561f7835492db09cc06f494b83c60dda1f1c3e31445251e30c8601004d24fe303893e926b16e413786190ba906ae1268480827f06ac00d813e9233027405948eb898e30b2463c03d174105de0a8817691570e6c1ee83b28ebf1d7c439489f87de2b723afc89f0ebe1f9c311887e913f213c43f875f0fce131c3a8886b84a20fc42d8475f90fe0214441884f10e61d7c1f8875090bf22f4427485d8c06253a41ac4c913091e76302880f0f3a292a3ebc85d128e27323cec5d308361e6e28086bc85df0bbc17582ab00cd1dfe282870f0d7919f644180850fcd1156027860d0bf10b6630c861705b2009a1c1c3b1157a11541ce83828cdb21fc334825307e22d0a334c87f010a013a05ac2510fce021444180b5109d190e5568abc8bcb012426281788ad711a44e3443580f21faa1d0c3a1079210d421e8026874712fc53e87c881370e8c04d83ce89d32a4c41a85b5106d120617782e9021a24e21b8c25d04b603044a542c584a20b141b886230876120442688e9098e26c44768571135a1acc28588548927161c513448189a6257a21dc62304a20fc447e88bd117e16c42b984c709a610b618983b5000a286a1b8c85106e20fc41288887122e133443a4371956622241f8877504a2207c4438619122e23f445e88bf10be15bc2c387b310fa13744db835f10d6228c23e891886bf10bc17ac6430d010b1616382c510aa2e541f8825112e227b417a85b0858b094430c8971135e0ccc2168851102a213c10b889f13e2281c0ff84d517aa215c2c483d3170e212c424842f06320dc413782c50a461dfc2f242c586be13a42b582ed058a0e521c6caa10bc90dc617482ef1942074427443338c3225c41f889ed13fa0bd62b9866d099e0c4a16cc5b313010af62c2896e827b0c1417f8c3e816b02ac05a8ad11115033e06784d106aa268c09782f4816b21e4055c3e7115a108447587a707660ee42c08573073e0bfc12a84810c0a228c2ea837109d617d42fb843b115602ac05a82bd055e0b64395838c816b0f9c21083b9060a0c0c1d9839f0d7621dc006860507ce10841dc8303076615cc2c0896d12ca1f5c2498333016a04f45b788c6892727b43eb448187ce10841dc830310f50eae09e811b18bd0e0e28b835a857b0f9c2c282bd05ca0b541c185f709d60d6a1b8c60508421e6c284835b86a6004c004801105e60bdc1d842558f4e0ecc2b98712823b160450b823a81c30dc407084210c2e11e42e889350a2e0eaa070c371099a12d418f87e7099e1d843ec84a900f228bc2ed858518ea03843008c3d126a0d6c3ce814b075604745bc894f14ce2e0c62b845505f612041e7808f08d61d843ce814b04aa329c04d821f0d9219fc094865f092613d2240c7e30fc20f5418c8baf0a46125c58980d88757141423e85cf1332299a1b8c96506e228ba1c5c319169d01e63f487e5098e01e2090c5850bb6131c0908c9686b718044c441a988d2242c1d5858280f301e466c873c80f31fb452e87e917221f9448585a90ae226b42b78a3d13fe16c439e825306e219f4240897d0cd20d6c5338bc7071626ec19e89a1035201e44e44a6384ca) (q (ReplayFast.packedGroup 6 0xefa334c0030e0d196e001885e8b47000c65045958006326226bc0030b290d4e00187dc80cf000c033423d800608f21a7c00315c50d36001871483df000c0f7434b80062aa21a4c0030f4107a600181e885e7000c17942f980060be21a1c00306990cb6001834e85ef000c17b430180060d0a17ec003145107ae001893081e3000c51240ab8006259a052c00303d501ae00186a680d3000c49c4063800601aa030c7831562147c51b88e480b7092c1f28acd0b5900be23484b5091100b60a984a08057188c2d0877e8053000c37082c706860d341a785db004e1bb422583eb0fee0d6a006c4d7071e1fc2005cad3079d000e0058003001a1b84395806300c2016c01483f1122500a6014872b04a60d2a014c00d0016000c01580850d921cac01486190dc500a6001800d001600ac04286c901e21cac01486990cd221ac26686ba80570034001800b0dc20034001800b0d6e00a434c80f1005a1cac55980a5005618242d183488057002c001800d0e5603c402780290d320fb40344029801a002c00180f10e560c0401780150dc600a435b81210d7500a6006800b000603c4370800d0016000c04286c90e5600a401583f104a202e2017c003001a002c3718301001a002c00180f1005e1afc395802d0dd202ac36482fd176a161c4f786e085fb0034005800301561b24078872b0d6e2acc37040ab801a000c005802d0dd20df418080f105fa1ab432d872b0cda02140f180ab0d6e013c45687d30a4631a416886e517c61b1c6064301801a002c001802d0e561b8c4a386e0805f1cac017802b07b60cb217ec00d0006002c01686e90e5600bc01583d307aa0cb435f40ab801a000c005802d02061ba2016c72b00c6018402d802d07d2244a016c72b00520034001802b001600b417e86e080d3272c35d402d801a002c00186c9010a018c030805b01561aec016830112261b8c395800d0006002c35b860b009e01a4451848f0a0a0d4a055c00d0016000c36480850d6e1cac3058c970d7500b6390802d0155123e247867c84ab123c12a48f9891e29e2279c48f09e5124e24980aa919b233405548df91be02aa1d5c3ab015515ae2b580aa835306a405545e58bca02aa1d1c3a30155123624680aa91d3123c54147698ed202aa22bc4570155144e28980aa9017202c05541d383a602aa460ca5f0155126e24d80aa88eb123c23a47c98f9202aa441cbc3015522064ac80aa8e131c24055487f891e334a392c7250155117622e80aa902f205c055487d963202aa227c44f01550c6e18d80aa90e72df40554869961602aa42fca390155213e55180aa903b23040554041808202aa407ca7d0155201665780aa90072c3405547fd942602aa3f3cb090155088e11180aa8b2b165405547dd95ee02aa3ebcc5f01550dce1b980aa8f9b123c50447b192c602aa3cec48f18151e6e5dd80aa8f232cb405544a5894a02aa3bfca7b01551dce4ad80aa8ebf276c05546678cce02aa3a8cb3901551cce4d780aa8e5f2cfc0554727968e02aa391ca1d01551c7656b80aa8e2b26740554711952202aa387ca7f01551c1640280aa8e07265c05546f5937a02aa35ec9b50155194648580aa82bf057c055415782ae02aa0a9c153015505760ae80aa8a7314e405545418a8202aa29ec53d015514ce29980aa88e311c4055415982b202aa26ec48f09b912d625a80aa8b1b163405545938b2602aa2c3c587015512fe25f80aa897312e405544c3898602aa262c4c50155130626080aa896f12dc05544bd897a02aa317c48f0ca1058e24781628a8b123c2a24165891e0592253c4a70155128625080aa893f127c05544a3894602aa24ec49d015514de29b80aa8a93123c2a4446f88de02aa234c46901550c8624783208a97123c2a544db891e136a18fc48f063d12ce25980aa897712ec05544df891e137a160c8e9015500b6395802f005a161c6474069801a000c00587030dda0b041b1836500d21caa052c72b00c2016c014802b07e202921a4c72b00b600bc014800d0006002c37a83ed0dd90b06397800d0006002c16086c9010a1adc39585b30c02174421286ec86030034001800b010a1adc2d9872e85830b04381800d0006002c3958ab30dd90b061608727068a1cac18083490e4612d439043498e561c0c1a48715099a1c82180c2c10e4e018c1a38547068a00bc016800d094202ac18087150c5e0d26399872b00c200bc014800d000600ac00582fd0dd211145da83490e390c06390802f0e5600a400683010e220cea160c72b001a0b0435e87050cb61c541c2870f0e230fdc31746bd801a000c00587510ebe1b2404287328cb712a4395802f005a12bc39187210b0e2c3a160c06300c2016c16089130e660214388800b0a9a1cac0068003171219b410b80290cd227bc12883f10b12196a160c72b001a000c00585850c120b0433489ef0dd90b0639586090b0a0034001800b05821c544b786ec85830034017872b0cda085c3af8b4d01561c1435e86090bb60d143908c970c5e19b4006800b00061b243958585042e018c03083e50e3a110c18c8be315e2148c2fa82c10bf51d7e39586090b0a00b4014800d0006135438182531666267a3a8c72b09aa00b4014824f121d1af639586090bb61af464b87208e1f1cac017802909a60cf235ec72b001a000c00586bc8e17093c4f846bd87d2) (ReplayFast.packedGroup 6 0x131c30c84cd13de1d4c4f5874308f2246c5b683e8881f103c01384e90b6a16dc62085790b8e0eda207c7550b6a16dc620840f0f4b16dc2da8577090a122428b851909bf004c621440f8b6a16dc62084df07de1c7a206c40d081e160a3b3c52b03aa155a085c10b00c5101e1ff8407076112de25b846913091d162c7843915951c464738a148dc3186425a85aa81af035c41e46d188421752015c60d00550f7e1a283de8cfb048441f462b849a21c20bdc24d02f50d561f783548c5318643704627848a228a312c25310dd187e12686d08a3f043428f44558bb611521bcc24306f1000e120800282431854090461b80be19f2013c61d004d112e22586288c2f112c31343f988960fe2213c44b084d1196225862a872b112c1ca439988960e621c9c44b0725111622584448887112c22144478896111a1d1c4650745118623083a288c7118c1d1445f88be0e8a233c4670745043e08783a28227044c1d1410982120e8a085c10b0745106e20d83a2883310641d1411182220e8a1ebc3d707450e261c483a287230e441d1445b88b60e8a21bc437074510e621c83a2870f0e1c1d1441f883e0e8a211c4230745183e30783a287d70fac1d1442188420e8a1fac3f50745184e30d83a28c0b18141d145dd8c4a0e8a2cfc61307450fa61f483a2891f185c1d1442b8c3e0e8a1f3c3e707450fce29989a0804f180c30d802686db145c38840d781ae1d121b5c3f30745035e06b858706d6210458f88e506d90dae42082510fb6021442280d70c020dac328883086df10cc4ee85ab0c2e009a1b6c8bd104d0dae1f8882685a70944306895e81af1d1406b83d3107a21041b5861705a62f6c505836c85a70dac06b83d31082209c41e861708420b4c59e88bc85a720f42cf82510fb60214169884486d710ac408831f01ae0f4c41e884106de0dac1d188e507aa209c41588fd117e16241cd83cf04a61e942d4808f0ece052c254849715da087a215c0d707a620f442087450856123c2ee442b907a21043a280d707a6185c215848f899a20c2215c83d17b6249c1b6c0850fb5035e06b882686d313641fb89d50bb9035e41e884101ae0e8c1b48845009e0b4e41884210c2e0fa41698c3d0e56123c1ad4369884220f41f4836d010a1f6c49a8be70f821e9441c814b0ece093c21540d7907a210422588e501ae1b0445c88dd154a20f41b48bdb095223821b4c3f10e89035e1b68369089a035c55348e58c32180401342bd8c120af2470c36b06de1242466c0850eb1229e33389330b51009e5178085004e1d6241fc04f107e2c1c2638425083a0ebc4c98a64894b0cbc453422384461292453c32b076921f643e8c050e5d228e30682ad05d9226e0fa81e700c521c62d18155138a24da437c4cf0b16236a436c24710cf02644ba485f80862aea283c20f185d06d60c785070369216636d8bc089a313444df41c183820582262c4c50092135a297c3f71239016e125858b07ca14bc02d484b84161e7a36fc6df0e4120661b0835d067d0d56181835514060c823fbc46d05f1179e2348582889f1cbc602844e8b7311a425a8585093a233438284a30e3a179c244812511e10e8e2dc886c82f712fc0bd83a28fe30c0c4d347e386061d423eec5b508de14cc27a47b18db605643f3839f0f611b460868a5286e31b441b847d385ce173417647cf849a16042b983a9055202f402182fd01550aa62b985810b46043415480aa819f0fbc06747c98c3a28423d6c4710db608342c147a196be0c7c5b3478380d209920bdc1ff05fa010c126817b0edf08bc35741ab84de06aa3a6c2fd05d91cae282894e8e4307740b4471b849a0b7c0338715813a08d2383c2470f91179612381590bc91ba604e80628b7316e4425465987ee23022dcc86f0b7202144a686588dc30fc44f7886b08f22d4c4fd46598cb21fdc04287e30e9a0fc459e89ee8cb3196443386bb8a0a11ac49e4659810a1f8c40c86bb0b16161c2c487ad10b20c643a6886b095219643b7814b092a219c36a85050c8220b45ff806e8d7702143f189ef0e991ab612787328b7321bc4ec85b90e99177e1278b348b73013c4388ab307e227b445f87e30ede1eb42ef8965095216e413e829f0a46219c25a814b1246182e33188b91135177e2ef88668b7314c432888668a63052c4db867f0c7e248a053c30b16ae318c0538b670ea50c2e1298752814f0f6c2c48b5711fa0bac5a18c63014e2bec04f830b111202145c78b7a861716241ed8b5718c62d0c57d88fd0736182c300843d16aa0ed4189830b084d0e3614b853107190bae2c483db16ae318c46b40e985d60704074807d00c5147e0fe85fc81930d8c1dc40618f9e1fa403080c90d750a961cd85930b05032606482a514ad032610882130029018603083510ffe221a030c6e10fd2032415282610a3e01842c087190f061014558406184c615e403042a584fa06b644282c50ea5032600285b90d5a24a44a980c905ba01a415282e10ea600e438d40c98b72098c2c082610d5a0edc3c1830f003e00745588521019207a40d646e18fd2221c27786bb8d5a24d444246ad884a1074558451f861e0d8c28f42ef86ca26a2001c00305dd1206001848086f3000c1bc46a7800625f20d5c003035519f600188a6827b000c09e40d38006034a166c003059919b600188e083a7000c0e943bf8006))))) (q (q (q (ReplayFast.packedGroup 6 0x91c024837909b22cac29783f706420c52058c003015600544108049048e2da44294015848e00540508937027e168c0594015800605bc04c80150157327443b4015848e05bc04e80ab0d4e02c40b9801b00ce189c1fa83f1002a034a0b9c0670c460efc11782ec81a73354055c16f013a0c8c001801b048e02ac11581110552168c0aa80d30b162d0c1df8af503ae183400a884881a702ac11585a31256043417e816f0552044404c80030036091c43081731386034c4704173864616444468bb510a6221426581d6815705bc04c83230006005c021817305fa211c5e286d7015604bc2b9831310a508ae12380bc82e30cb41a18301084e0d6a0b7c9370b46091c059813f8006091c0b7804305fa08d200ac65710ad000e123813f045602cc001813f002a091c02181710e9908ae0018155002a08aa001c015027e000c12388a300ce0b5c38a422b813a08bc4d58062827f07b43154015827e00540aa85a3048e187c37480b6802b091c38d817500860bf400a80ab0b16006c4dc8abb00922084430888d111618742158bb5110904fe48a8247027e0bf416f80430ede05d209fc23d0d4e005400d8247139e08ac0aa81510482026404e80b10466019c0be82e70b420fe4445861d0b9604fc26d4241802a091c4e7823d003608e44bf858b111a20844308bb5110a1874445423d87ea23c2115c2470e3608d40588174827f0fac09f89bb091605ec3e9857708d6185c2a285fe82f70ffc221413f913619a2096c5830bfe0e742214015848e005409681750c5608b4059412d802a091c2a18066802b15d400a81710479005601e8575002a1c2c5e24015848e010c17e862b05da083c106803d002a04b435b86070dc504b61078049041a00f434c801b025a1afc3d086ec825b14a425587bd0bba2f1200dc24702b2196c00d81750d7a00f4021834d05fa1604107820d100a02c414686ec8037196c123801b008605cc407834c80372394086805f06a6196c0bd81590db6091c09f8707137208ec1568099003604b423883ab0a8e0d4427584f104560be412083a704f2000a1d3c4d70986196c0bd82470c2e0e261f580bc85f31c1c36d88690f9e2efc2eb422b874e1eb200dc159048e04fc4dc8707055a1b6c11d809911ca043402f84d70986196c0bd84c501a608ac00d8741017a0be42a38347072623c217cc10d048e02f426b84c30cb605ec0ac86db098a1f5c17c839307d60d4c42642f98afa0d741c483b707f108ae19682f90a8e1f5a09fc8e5021a091c5b188e5021a091c115820f041a034c472810d09ae130c1a9865b02f6131412389ab05ce04fc2fe80bd08b60fe41c9835d0e31239626b84c30cb605ec36d84c5048e0d3417e857f0b02083c106880501a60274050806311be239c47280bd11da185c478c3eb10a523b621587d30e320fe2472c4d709862392473c4d70986196c12382ed11cb1a9c470c3b510a5228e12381750c56010c3a647c587d6187a115c22b01650f5e1eb839b0b1e1f1244dc137061e266a08ec10f0212018a020c573048e01040a8831902390bde1cf82f69127067c13a485987d61f041cb845e9063118c08480cc8fcf0fac21088c883db07b42d147c187de224a268c13709a1121e23484868f6300a455a479184de1d243a9861d140a24a428089ea89db01241f780bc8983009c27642d389820b4a3c1c3a1106116962d085a506dd0906120815910b103161098783018a018a30dc7ef14d222b408b8c470ba9157e25a8469093d134e2698bda80831b6c0ac87e70f8212e43d8804117660e7c0e281ef11361e442af43e387c6028430d892e90e3013c1fa8b428e4b10842e8435386a60264392484580d2098a420c4230ba1200e2948adb14e10a0e061863881ff0a0c07f47c588720f223d2c7a5156901ae401806a858b017c1ca406b9082215c311854d0e920b1413e88450f520a543e2806b05d209bc42a406b8c461d242a682c51082215c42287a9052a1f1413e806b020e2ee442a486f846a08340b1484591d62132420c749108209444764841898e213241fc56d0bd2159a41ec3f50b62177448680850fbd1f0636d87c09063027c222482b850a3122413c39d0832224a27fc53309fd20760388174902f1a6c355481188521b1c228480986d6272a37ac7df1322038223cc6590dea205a014c56f13d200a43d2808508f2171c3ef44798f4a27a404280290fbe202423c84b4901300a43d289e9010a1f7c4ef880384a21d221b8c3f50b59035e06b83708c73035c31c468d81ae1a32140c0d705010a7606b829c8293035c0a441bb81ae06ea354c0d70d510d0606b83408c5b035c316464d81ae193202cc0d700b11aae06b86aa8c6f035c31b402581ae009204acbff130e2e7c0a280948fb70014007813a8f83056440e47a58052214a364cbe50132200a2e3c6190bbd17165ff873a881f019440440298b6a16dc620840f0af200a43e08012881f16dc2da85790f820022014c5b70af216d462087c113d217142db85b5002200a420786c88b8b16d42db8c410af215dc2e385c50909171e26785c6881f16d42db8c410f4a103c2e347c1884a0eda207c4cf081e12d22e3c5b50b6e31042bc8837076d17162e283b688f3103c3a4885313d215bc2638619099a09446138851102a16b44248bb507e9103e4f485b70b6a15bc62087a5081e) (q (ReplayFast.packedGroup 6 0x16920f6c1ed0901080620580f381e6110a0fbc4670bd611820f7c60f0e89079e1f38826839b22e444c41c5851208720dbc6051879067623682110b05066e2c6849c8307009c3d2417d843a023c3574179805217520bbc0290bcd03a607482e882e7083461c416f895a0f420acc469093a1dfc22e84eb0e1d05560a5821e827f229c22e4119896a1dca089c3db1405042e24984bb114e088a068c0d10f11039e15684550bf615ec2dd8545039e08da068c7370f2a042c06880e70f26131c3c740e78e6e042c0688795117e1df41f880e70eb61e5c0898781155e021445681190f1e1e54042804f0f3230f432884cd0f0a0df409f894f0826040c4a582c90d2a20445f1413f8a0a11f43c38133883a266208cc0d10f2a0fc421087e70e4a1e3c22c847d08fe0e0c351411381a21e5455989ef184e1e642c38113084218a43c741138a9a1e543c584cd0f1d03463ca83f110d603445ed410b8f2a1e5c47b8b9681cf1e5407384cf0f1d042621083b281cf1e54129879708661e6447b80e70b6103e61b588c081cf0fc43c440d981420f745b3859707360c7c58283cd132a273c4dc83e3039a03e463540d1810a1e0203fc33f07b20c8203ec02709d101ce23a858280870d442a240218856008408582ec807b04d440e803b84e606da010c11308560bb2007c46f09e900363aa8777004222140068159097e00f2006c777001e0084442803b00ee0eec190800d10ed01060c18118807b000c3f58085111a091c4618abb01e22f1411a8ba7013a07ba006c24700fa05540068073023a01045e2822d007a02ca020c07d02aa047426580030fd6021444682471576010402182010722231c41f80830a1a015a006c07d02aa132c00187eb010a2234123807f1576010402e800c80ff15fc2688bc480fb132c09f80030fd602144468591048e141c64e86d7007a079a039c4cb00061fac042888d0b2201dc1dd824700e62aec020805d00860804117817d193a02e41fc89110166034403f840d08f620fa039c0770776091c2bf8bc5045a268c01e83f90171010626580030fd602144468591048e2aec11c80430402026464e817c8077221400187eb010a2234123820b00822aec100817310ed00863bb80030fd602144468247004200ec43380aa807700843bb803b041e02aa01dc00f0eee000c3f58021010a223455d805d0076026443b8275010a2234429888b073e24442d988d5160500ee3bb80ab0043003c3bb8021007501065e280030fd60214446824710ce18843cf403b80061fac042888d178a2aec02182470b22214c01d81750a0e01f436b84ed00061fac042888d048e2d64425807707762aec02181790dd601cc0ba807d0a9a208426d8041071101ce23887fd141d010603b83bb1576010c12381790dd62b9c42581750b220d4c2368a590632278c2dd8c5709de010424586b505f6197406c403b90a6000c3f58085111a2f1455d804300ba164412381510dae0264436839f122202cc13a80d1080a01f42de817d10ee222c45a84770bad00862a6800f0eee000c3f58085111a091c01e803b00422aec078822b0b02082c429807302aa08b41048063033602cc0be80e7149e09d423280ed09b610445ba898280e700f41238179046a136c04e8ca702ee0faa010c77700ee0eec01d831d0042220c43b40218eee01dc1dd800f00760c74410879502122b9c1be80030fd612ac03b831900da00f40ef82470e52201c4298877004201cc059808f02062b0434786c10dba0b3c229837b112a287c3b380e509f21aa2084c777048e043c42983eb18dd00ee00187eb010a223401d8abb0b022984429403b80ee0eec2f28321007a091c42983ef060a2cc4637400f8eee003c0ce86d710ee214c01e80030fd604241238941026605bc01d8085111a0c3c01080531576018c2bf8a4f130211920cec7770076003c00187eb010a22342c88247041e0264436823f1576255402181f500e6214c1cf891101a20d442de819d10ee04d40be8903036100ee00780030fd6021444682470076083c04c863b1575003e00187eb010a2234123820d10be003a01dc6d700761b5c01e824703ee25ec0ac882100ee0eec00187eb03ee0c7401e810915ce01dc18c8247174a12a401e8c6f0166023c0e28ac10d3907de123803d026605bc48c80628077091c01e813302de00ec031891516b900ee12381f500a62e942fe83310075003e007820d02a225ec55d410983ee043c084824700c605bc0998155051e02141198c4d01e2223435b858b0a0d08ce1238099013a018c147816f02661b5c0df86b68457056436d80770776091c55d80f10afe08d446f86e883ef08f411541c587a6091c02e828f03ea026436b80530076020c17d8cb083370fac05c417780ee0eec123803d061e04dc010817500ea018c55d81c50e3205ec2c880f10e1a2aea010c30f026e0082060c0c301821aa2006c00d0cda0e3c0f7819a80ef05dc60a8177048e01dc0bb80a1048e31944a4417782ee216a0f3c17902ea164410087bb0aba1584078857b0bed06fe2c883f5153a25120cdc483107d05de424862510c105ce26588c682df079c1e1413f848e08340a8812f14b205dc0df81ef03ee027411a82b5050a066a069c399066d02c61558714802b04441c44003802a02c400188150c4a206a00dc6190b59000e2c580030036) (ReplayFast.packedGroup 6 0x161430484930442293416ac85d0ead088612882d50441124e240847f04a2124a25dc48105c611fc263860904a21594249c50b0ead120e2bb85bd19660024008845505e61222171c48104a20b8c3a7822184421d5a240c585136211fe3a78ab300d511ee0a58b5088ef029c3ba447388e6063427a43b18fb2186441143638b7a233a08bc5b5022d0a16567806e83db0d8c1b283b081a307b4068419f833e0a1201ec03d01a100ee01d80d088eb186c068409381260342232cca501a1118626080d0881f067c20741b5836a034222dca6301a111560cf84de889b067c3ed4117822e03420e4c19f03910a0614080d086ff0dfc068426784ce034208ac11501a110ce44080d0885b178c06844238dde0342186c30d01a1106e4e080d0881b29d4068440b974a03421f1c7f501a107a60f480d08333067c0cc40a5814a0342029c05301a106960d280d080af067c02b418f831e03420c6c18d01a10f8628480d087a3067c290418b831603420f9c1f301a104ee0cf813a840b067c1024207833e081a0cbc19f032d06c60d880d0836706cc06843c38a3603421a9c51d01a106be0d780d084f3067c13c430b8a060342172c51501a10b2e28c80d084e309c40684139827203420d3c1a701a107d60fa80d083f307e4068427b833e09ea15fc2a110fd0a360e88544814f029c442428188e62952053c0a706a61d4c185888712ae2142053cb9305020c2c1bc80a70ea60fc445e828b92e202d4216428180061d4a053c30b07c2029a0f6c029123d06ae1268065020e1652072c1ed0355038e07280e284cb18b436c84fc84c7068c3ab41d98c860342079c26504c613cc4c580f30bfd042e014874e81531d540bd80a902160914370874e82171d540bd80a903b21cf4042875905021d4c085874885031cf43a4875502f6021445687590152076439a81a30cce09ce3a1822586fa12c40f1810312961a4c34a86610d8e31a450f852309ee17d42e881b788522f7a0bdc6010c3206da054c75502f61cf405488eb0e9d05ee3a7808507a202a63a7875503b202a43a1895d0e9102a63aa80a9048a1cf404287590ea6076439a81e3034612b4191831f02f60a7c2918a3282f7068c1be8755048a1cf404288ad0eb2076439a81e304fa0afc11282cb051a1a4c34a84130cc21b1c3e185230bea10a40bd844d07a6235c3a440a983b21d4c3aa85ab0e9e00a426680a90e7a2334139874884eb073c0b142738eaa16ac266874303b21cd425681a303c60df401488fd0e9609cc13e82bf156e0a340bd86930bea198429187c284e70c6414f85230d9902a63a1875303461d2447e874b176a1d64054893e83b31d5412481d90eb2180459a874e83b31d541248bcb0ea6068c042873d0c32006c54686ad09b21d0c5da8b770e9504164b680d081ff041407f828103b218da0dbc759010a1cf20d1c75502f3123c0bc873d010a22b43ac874908420fa43928bdb0e9e06dc395847d0266326a0bccbad091e068c3a78179045609d20d1c1a3003615cc0848748834709cc068848f15ea09bc39d873905161d4c16a824f0e6a068c328874e8347052c25687210e9e198c01488b111721fcc3ac804f03450a2e309828b0eb2021439e83c307c61d5420582e5175a119c1c3874f13ca2ad2205c28b0eb2021439e8755175a245c1fcc4c70e9d0f8e30983c30bb214444f283e285170f0c14543e38da21d22145c613051614442808c9b086e0f8c22f8bad0ea90f8e2888501193610dc2d985db0c26156c2fa804f0ea90a2e30985b3051509d620d827487a31d5433e8748878710843a4428b8e4a1d2213ac4231935037e06f80d084b305e411589ea8323143c0684121842e133c12c86f5010a09fc027836f04a61d243ac828b024218044b2875307da0fa43a183c3063a034413a889109561a3c0c8879a878714643d5837f16f2310213ac0850eb204843a9860101a2077c14689eb04ea08aa1dfc3af09090ede43c84cf0ef10eae0ef8376874f15bc2ba85710b0e0a9443043918842175a1c4c03706490b7e3a887a511a60b7a1c1c2030acd0de6035885086a722240428078867f21ec04287e4867b18643ab4337896e0cb4198cb7511150cb63f8888a826304c406843158962208a182c8150962214217fc74309621d4a17ec589009e02143f0416f83ba05bc0a586c480930eec19082c70c4617743068b95111e2ed442a88230eae0fb426c89f300920bfc19e861f07310be641184c7103e12d425486190052052c17c804f104a23bc06887210cc622c445c87f885f3052c41180290a522b3c037826f140a304c27b81dd0dbd04d609a80d082cb0e54419805f00f623ec0b242f198c62d5a174c29504b50b9e52180d085bf00a438440b5849e02d216bcca301a10b26275849c82b3161c25a8158856b2aac2af42378a46066a073c9ad0582092c23c40a98c1a161412282ad01ce17b415a844306a2151457c892d046e021c05442b5855a019407b886f12fd066e23484b503350aa621287c884db09b4068428f888a0ffc58a428d929e13dc4098a1e8513324406842878c12134a0e6c287039a1a3a078c0f1046d0a160cc8197038e127a120c27301a108fe1f485ac847b000c3ac423385e2205c01b422d8c66024431b40b9990a0e5205bc0b70b3602e2115c5b5176d088e2cb8172843f00343da42098b32))) (q (ReplayFast.packedGroup 6 0xdf423580df03d618645cc8a69041200a402780d9101a0f2c3bd821105b2232422c86b706ee224c34981950cc2263c27a421186fa104c1bb81030d1e1a4434a863511621994363872108a2038c34641eb8392037c447887b10ae22340048889009e036410885a90ca2133c3bd814b03ba1d640b481eb0cca1a444a5421190ae2f5c44641f98b5211f409941c9911e21ec0148857111a013c1f489d90b521c9428b850508fa05660998a6481bf223c43d802910ae223416580df13b21c9206fc88f01be09043f780d904e21f5413f81031402223c13887d5048221ec1658857111a002406c82170eb204841f8877b0296056425b8651063a173445540df90f6215c44782cb005222340048889009e072406f8475072208242098c4702061aec235837f104a11943bd837d03c6252c4c487590d261a541ea86610d8e219463484510a4610a42398a350d6d07ae446804f0fde29a44f741d993ce1dea06dc0db0439033e18180cf073e2c0206cc857042207e40ec80d90f720034004844b03d5084643d80d90ef61ee410a888d0492084210ac04f11190846267836e83f31d6443d80d90ef61ee41238871111907de027848f07ea25120ecc0d90ef608f43dc40d98f722234027888f01b21fbc12281d90035036644682c703f21d64446887b03ee002444481e3009e092c4a2872f0a5e276442b8825020603644c483d510c907de447887b111a0b1c0fb81f981de1d620fbc88d1286002444481e3009e059c0fb894b082e105434886930d3e19843ac824b0e5e14bc06c882510ca1f0c18c83d504aa0df450f832509ca08ca0fbc48f03d722fc3ac41d999ae1d620ebc3d503c9074616c8758839300a42ea822b188d01460ee8050838b050c291855e838704a40e441b188561c920c6c18d0819062e1368abd031608441e2884503f206ba00ec3b50ce60e741cf8427003a0f0c232830083530bdc58041798c0a1c9208ec585153a0dc2085c14b0e4214c433180a584fa22e452d829e812311e4017c4b508d21614453871d08ba1c14251802f105204940d440798b0e11a439782c100560b24387406b858a159a00ec13103b100262a68009003a01ac466807880d7024400e82450e7205e4311806b02160244127801d12ba0c7408e80a5001215343ac81b10a261d5a0d8c74b0e86052c1af85c50f221d5a0bcc01d0e9d0476048824f003a1cd2085c58907b623ca052c01d02f102462a6809100f20de400e87570a9a024403c8623003a02941fc85b0814b153404880790c460074052810b0a161d3a085c10b0ba102962a6809100f2007420e83af0ffe02944d8874e814b15c42ce84850e9d024600e800911990076004854d012201e4042801d098e029430a888e81f706445e740a581de2f6a048c01d098e1534311886b06f101ce04881c4803b007421d806b003b0cfc004c1d1023a153400480790b0a18242ed81f707e222fc64b85a9101612a418f82d50f5e206c00e806f1176029442d822100e6291a052c67f0cbe052c4b5407383a218240fb88bf003a0024452811d07e2202c18f85850bb6325c07d839b01362bec2208221062617cc2f88063068e001c0e18395042a01cc2b4401d83ee18240e883f1101616142d482d50bb6325c45f87af0296047440d831f095203ec2a6800900f216fc11f89b70cfe18fc14382bb0572216c1cd822103ae0c4c1da801d03d60294185818f03610ae633f865f06320bd43e88496850f07dc30481d107e2202c2c285a905aa176c64b88bf0f5e08fc4db811d10360c7c07d8009148e17e4110842905ea216a11fc1f70c1207441f8880b0b0a16a416a85db192e22fc3d7814b023a206c18f84a901f61534004807904fa2f8c52385f70852148c110885b07aa0c6424b86d30d420d9a110c3f107360e845aa83b506c232520fbc1d10b0a18240fb8253115d07de426860903ee01bc2a6800900f21dac08e881503a216142ed8b33192e039c12583e50f52212413f86b083ef153400480790c121dac08e881503a216142ed884d1666325c073824b07ca12bc3d4884902960c645ec866310aa11840f5c1db02d107463ab86090bb61d2433e874e823b04741fb82bd0e9104762ed828681f7088430485db01f6047411f85a70c12176c171411d992e1d3a07dc6090b0a03ec52383f50bb6325c0e885f70bf214ec21b811d192a0e1c20f846683a3176c30483f5192e16cc43c40fb87ea176c3048c9701f616ec2de85f10bde32541c381f708be07ac52240fb84fa0dac1fa872708aa176c3048c97047e092c2c281d101f607bc257885b0f5e0c6456f41d1886e17d429d811d08c6106442640fb87ea176c3048c9701f60e1c64a40fb87ea1c9c2ed8609192e08fc125836b0a9a002403c858503ee03ec08e81eb03a20ae42b4806f14da0b9448487ae83ef07dc64a841f883e213222ac3f50bb6182464b881a86d708fc1b586090bb61d2439a83e909aa2f6a1b5c6090bb6094c1fa8c970ee10b8e5ed83f502f305e43ab42d5898e13543b8423f8b0a1824599823f109908862ed836b050d0026304848104a20b8c23f84c7001214342b6835d05a9002623f84c70902093c25d8535044215dc2de8cb30906002400882f303221212110c4bb0a6a11fc2638481049e1614110871300120044009857f05e61214244845503210886240847f04a2) (q (ReplayFast.packedGroup 6 0x29445b410b808a036401783f112ca12a43008651117e013c3e381790b66042c0bdc2250f4500be01781db02ce011406c804f02f2180461e80090ea61cfc054895d05fe326c39c874304221caa017c167008a0364300804f00120e7420e8b7903f22fdc1f8875301520bfc39c810b005d05e630085b3034605e41f481f90179058621b80d88243048420e808501b21d5430085d105961d3a090c12119360d4c21285d102f61d52090c16100de0f8404280d902f21d54027874f01521ce400487530c020b1c090895d04e61cd20b0c2710126326c1f08289010a036430087548127109404941258c0a0362035c24d0b460f742ca404b80960584181806b073a0702035c04b02c222142568331096d012e3aa84a900960c0c4c9819103920cb44b0404b809612a40b3849908d212342c685370e46072418e839b024a258464f882b1326315c0f7806b061e2652092cac3146204941148b4a83930d1c1ef419188d22ea424c413f84fe086a09dc853021b1d24042810d121a002442880d90b0a21344d681bf0f8e039c3b587a9060a04ec03788550216045209dc085021a243406c884d037e1ea400488510b0a26b43b580e704fe14c2086c08501b216144268973021a1dac4d68748821b02144b980d910aa16cc00488510b0a213411287490f8e205207dc555095608da007c18f001d038621c80d8818b15ec4fa40b98172158a059c39d07d610641d9403f96020ee41ce82f7084e00fc40c407180e202ca025c04b10a60054025874880ff0a8c062404b821a12a409f80e10fd607ac11584ad10ee221411f830300fe0c0c0b381910392012c1f7813b01f50726181801702760b9a0c8c3031326017c2a581c90276064203fc07f067104ee09d8c9f047908fe070822b10ee12a409f84ad110a07ac1818993070a258409d8191047b20d45d4875482770e740b387551752227c530813b0f81060e20e818284570384115888a827704ec201811f0b0508ae070813f042b21dc1818215096d088619b8876843b0d942134215934e2dd20f5c57301c204fc43b830303832c043aa40e1827e059c004801501c219542c385e10f390386254813f07da16a400a810d067a0fb40704161904212c4442413f827e07aa035c1c100d60582104c83b09e907ae60481d1801221da09fc1d103b204fc18a888683b3059c2578375103d04fe0e8810d095211a409f84870a0a07ac2588885172a07620f5c821076207662c388a70efd04fe23481d1021a12a40b381d9096220843ec83b1027d076621a8885172a04fe2c38a8d027d074608684a90a9a002421a8499111618740ca87510a160b7c1848533017213fa0e4c38f0705071e0f881c70ace0cac250410d810a036205ec7250a2e14140b740198db6000c00c85a3021a057c1a6857f0b02129c2518ca70a8214e400a84e08033090c63780bd069a00644fb41c5852a0b320c3c30705ad037612d825d030e030c06e4001828a00020d6c5390ac90656309800910ee1e9421088528183096c12e8181018105be21083eb06b5045e004885281f302143f54099813202da07ac39b07b22f4a078c59100c6056c07840ef8be2049a06fc48f01f103761a0866e80c3038c06e8b1a809b208c5da88628093050446886c10df214b200ac0df064601341f8804902ce002406c80f504a200540778619122e006c45f88fd095215bc2c38731022e01840688529021103be06f8323009a0fc4024816701ea0054128800901b2221c43c872f176a0c7c431858907362bec46b809b13a6027c653844508121b8c3db819d0509037e02683f10092002406c80f504a2037c4118879060614bc2668ba9127a15cc32a85b103da0cd419d80ef0bb9037e12883f1010a002430c8917003622fc06f84a90ade045c26682f90f45045e43a87af0a52042412081170baa300c20e8c948213052c305872081eb036404280e18fda038419f40df8b0e27bc33387d8816b2004134826101ea2baa030c08500121fa40d68887052a01bc416826f00c1013606c808510aa1f7c0268927099a2132026c0d9010a1f7c5c6825100122154024804d10fa2132026c009060a205404287df184e2124128885102ce2ed418c83f5107a2bd426e87a902de0342024c0d9010a002423b804910aa2e343ef876b184e09443998369109220545da83f5016a2132024c00908ee036404283f100921fb43b0825306e60da437887d9009a06545da87e105d61e0c06f404d87e2123c59d8108809309441f880490c32245c00d8c270b0e0ccc3b6868307e2002423b80d90eca2ed400a404984a20fc43bc8003009222f4613828a80930dcc12883f10bba012443182eb01be027c14740158bba27bc2c3857304a223f42d8800909ba329c08880150766013420c805d00f611241d14195810a1f645da82fc82b32a2440a40ef80f60e6206fc2f115f50366447888d009e0364254836f0012222406f84b103b1037e446804f01b212a41b78009111220940ac875906d203bc3bd84ad01be21ea0acc88d04a21d6206fc36d10ae223435d830302b10366446888f03d603642e585c903a1036606f888d0012222444781eb0c322e645348209039221ec42b804f01b206546238925104a0df43ac83cb0ef6252c34886930cca1984390878d038a155a0cac75903922234004888910ae223c43d86bb104a) (ReplayFast.packedGroup 6 0x17440db80d8827721dc42681d10fca021408a88ad04e20a246018208816707443f2813b03a21f943a78877010a0454456872507c20d4c0598c9484130f843df8c94840f056c0df42038d1a05b20f8c15b038107464268877007e1d3a0e3c5b716e106b60a88099037d065e1d6830f069e31da0c1c10b032203cc10484a682d3080c08f82ec824304840df82ed02d2081a090c121023e06fa0bdc295018104f60c1817b00c5048e04c81510381014e029811784520742063c011018e0e92029c23d047612f430e85cf022e1f8c212841d0246014c1f98c94824707c40d64053822e08f4120826f0012048c0cb8053106d048e09e823b022e107421284bd08e2004c29980530246128424f832f168104f608b841d047a173c120826f047612f430e813d075a14cc02983f3038e12940cb8123094103a6117822701d108fe2388a3e814b0294429423d822e029630e80a484771874073c0e703a108de0af8196845722ac43040e7832a00a4073850b09661da429980b8845318743d841198b0e12d4164811883f707ec3f6422588322482023c33b066a011c1cc421d8f4e07aa0fdc6f50fc903de1e780f703d50386237819101b2129c070831c83f308e41e381c083df036414681c083db049c2b441eb8bb611120f2c5db088d076e2ed85488393176c2a340d98bea03620e0c5f901b106fe2fb80d8833717ec06c41998b3e03620c8c53d01b1063621f80d8831714fc06c4183856203620bdc2af01b105e621e80d882e3110406c41698a8203620adc2a701b1054615680d8825b14ec06c41278a6a0362090c53701b1047e30880d8823b180c06c411b8c0e036208ac60101b1043630680d88217163406c41058b7a0362079c5bb01b103c62c780d88133164406c4005800a026201ec1f3007900ae2cc802a817b00a405e40ef8262062a03cc4b500f1039e00482de819f170c417400f8b82003a058c009030501f6004807c80b71954453401580b60052052c00909d100de01b8014805f16d40174091823a0052045c0290209020e2c380e680ef090c058407585a60052029c5010fb901162cb81fa80870de401c403f9566005201cc13b0fbd00de129811c805f141433c401d9752033a00bc07711060eec18e4007808a013c0488007099e094c46d810c800f024400383f7099a02940178045009e04ec1818ba9113e121401f871f0772047c467821c800f001c085802f014a0244022804f002e0f943db88230ef20df40f1894b096204ec34786910d260e6c33286610aae148c23d82b4802f0c7400380a50206042c048802f008a013c06c882310c61de41ea81e3129604ec4c48697082a04542dc80e6800f0294081810b005e0244022804f01b2092c297805b021a0fc431288bf11b612a40038459061e329c2098401084e007457482ef03be010c5c18523002e2d6c44e827d059e1a5436388230312218a003c091008a013c125802f014a042c29780d900b60b1c003806f021a236c25483f10e5e189404c81710072083411d808f1046218c1ea872d1046218c3bc831903c600dc1e04039805e0294022804f0122092c297810d07e2189404c81710e5e1f3402280d9012211b408d80390af216ec2de8cb3021a0fc462081ed091500e60a8804501b2013c048824b0a5e00e4117805307e202da029c24b0a5e016c106815d02b6014c117811b02a211b4077893b0bea168405b4053801217a42a288bd06a21d1a01cc10b008a013c048824b02a2057412a815b02360834236802f058e0364052800704ee14bc02d8009047202740788039025a0d8c29188e90a8a010c0c68075035d010e0ef81210dce1a5c4a587788073049c3a380430bfd001e125852f00b616fc10582b7109625d44338007069611b40ce81231366022c1354007849603cc029805f109614bc02d831d000e00e40b1827b033606643b1405392ea0274433884b056e082c2df884f00c61f340e7826b0de6231201cc007049625d442582b7041616fc297805b0012017c01c805302c612d4234872f11b60c3452480af0726022c22d808281e7092c43382b7041616fc297805b0012133c24d8abb138603cc1a5827b081504862ab837d104503fe4598890806f0f5435c86b50d2e197433080ff03ca287c34d8357006d045618c84b103c60f5435286d50dce07944d28a1f06ae08ca085c02f01f7002444340e781ce0fc432840a5801202940178886814b029402280d9153a013c404809107ea194418f85a9095206fc01788230f6e052c08683d710c60c645ec86630f190296022804f01b22a7404883f50b5200bc1db40918eae00be086804501b218042d9804f001205e401782cb024204542e887c7117e26b4048806f0206104c05280fb04fe052c50040fb8b6605ec3d940a5820626b445f875d0e220292017c04501b2013c0bc8601001200bc23b81df02160e7420e8b7903f22fdc27b83f107b61d0c18e837d07561a4c33080fb143d042e02280d90216180461e872b19360fc41ad410b808a03640278179001200bc23b81df0c02104c08183770d2a1b1c08589ad014a22fc048410b808a03643008c3d0e6a096464d84cf0b9e11ac1df8964814b002423b83f10f8e26b43b2831f06fa06242288b1d0ed900be02280d9009e05e4300800903b600bc1f888bf12ca1944254810b0f66052c0b481030cc6)))) (q (q (ReplayFast.packedGroup 6 0x33e445841d1156007a066c4f5046e129a064c01f05622d9c1ee839b054a09ac4ca4005911602dc00b80010052007c12180050236048c22180ed00ba037a05bc6db00520e7420e87ad02ee083c16b834280d3049403440b58562091c0c1409f847a269a029c2b100a5025615882b7055a067a046c39b07ba10740bc80cf119210441e6809f0199015e0af80bc80a7128c11f815c803b222c08d810b00a60004014801f0562007415b824901ca0c7415384a300ae12741c981cf0a3e064409e806314da06340e0407f821600044458029056217445bc85d3084a29b40c880e1038613d2038c42b00d3089405e4027803e0f742c98a3503560872009c2b1056e09241378029003e0ab42eb828d083a0ebc17982690c3e084c03f400f803e0ac41ee85930736033c13581968003222c15882cb059e000436d8bc5002605da000c88b05620b2c16782cd05a6007c0008257004e042c16f800f01921ed444287770fd62084037827f0096078c081837d140225a41688143011e148c253831d07ba02da007c88b004e003c41b8266804f000407c4011804e039a000c88b05960b341698029003e014c10d808b0362104c20e8729100e1ed44428777104220dc025837d002201bc14a829b03da21845e483a707ba03dc0e283170d3a138c1da82fb064e00cc00086ff152a2b1414e80950292148c318867b0c9605fc01740018c821a2c5ff800105d10046445808b084a1074165802903620904068821b05620b3c00f80ef0dae0bdc0cb808d07c600440f4806905ba0b840c781b3016a01c20cbc01f05620f742c9845701ed055e1218bc50d9101ae15b801f003a0ac424e849f063a055c03540cf873a033c0cb826b0685057e0b0841908c5057615884a315aa127200bc01f003a005a02dc28b089a074a00fc755033a1d5c01487550b0e0a3c15882bd003e18642d4805b08ba1c74251826d047d007e2c3828f00120ac41228a8d141a16bc0868079093a00ac0af835109d60464142801f069e0a1a009c39d05ee09740ae81310502004a171c2b1056e09241ce82f704aa0ab216fc11d01cd086e08d80d083f7091c1ad41c98436029a0cec00703f5065e2e1819c81e703cc134415f8db60ac4251849d02be13c40e44037832e00da16cc7f7006d046608c8036817b02f401b40b1816200da111c223006d061e0c38036805f00bc01b42d797ea00da025c04b006d005e00b8036800f001c01b40ef81de00da00ec01d006d01e603c803681eb03d401b4139827200da09ac135006d0b565d4803685970b2c01b42d3886600da068c0d1006d0b3e2328036826304c401b426784ce00da045c08b006d020e0418036807b00f401b417382e600da0cec19d006d00ee01d803682ef05dc01b42cd896e00da014c029006d079e0f380368593216401b41b5836a00da162c355006d005600a8036858320d401b42bd8b8e00da15dc5df006d0ae62278036856f12e401b42b58ad600da158c469006d0abe3b98036855b1c0c01b42a78ed200da151c79b006d0a7e5978036851f12d401b428d890a00da145c75f006d074e0e980368513238c01b428798ee00da142c897006d09ee359803684ef178401b4089811200da139c423006d09b647a803684d7329c01b4269988200da12ec41b006d09664c1803684ab2dd401b42538f6200da125ca21006d09264d18036848f141401b423d88fa00da097c12f006d04de09b80368477132401b422f8a2e00da114c48b006d089e23580368437132c01b42098a1600da103c303006d07f6266803681430f6c1cd81f716290016001824307ba0c6c050800510e62bfa0dbc25d0dee2e7a059c1b710a9021604280b283ef28b407bc0f7079107c620782ec83df098c128809083db25dc48288d883a301d43a441cb83960722096c1cf0391010e0218434820b0f4c1ee8cc510c10296052888480ef01b409e406580ee04b403281ad020a066a0dbc88b007e1d5a0c4c3ff03dd03ee07d888a830b25e410341058af604144e7844282e300fc3b5416f849a09443bb4169830a1b3c4d24043807e010a096c12d00ed006e3bb801b0ef101de12181510132168c0b4807700c5006e027825107ee006a033c0f1115a046c0fe8067027a05c40e04121915a17440e38163106e017445281270241058e45685d1084a20dc1ca81ec8277208409d818901e2218209dc31f10420df44eb818908a20f4c5e48a5110c104860df819b01e2110a007c3e1001d045604c80a8813b045408e8884801f06440074077813a01dc0b1820d17c9038608580f3032206fa06fc10b027a048206cc97903e1032645681250e4a0d4c1f080c902de0584208842107d61f9c41840c992f209c436840b383f61faa01bc87903a21f9401b8877001221d405981df06ee07443f2808510ee04543a7884d07e22f6c25480b3009e27b43b888bf0f5e00dc004887503be22b43fd86910d261994330878d0cb2206c1088a9f143d00de0e887e50166065443a8085024a1d3c43b803705c607dc3b884a90f5e21341fa8085009e04940ca88ad08421c9406483d109d606fc13e853101be03840a187211202086a059c1d10fca0214456874f10ee002408a804f10ea02cc081884d117e0fc44f687af17b61dc4254894b03c61a3c349869511621984363813b0f9622ec32c881b06fa287c3e184f70a46) (q (ReplayFast.packedGroup 6 0x1ed43aa802b0eee22840a58853106e049c017817f007609f461089b6807706fc01d80f107aa218201dc001033606fc21480f110c20c640758366800700040a882430006047c032402b849a00aa00ec8530002222c00e8217001a0c7c3aa800316ce1ca44038821043e218457388a1176a0c6421780a504de0904037838d10861a2c00f869d13f200ec06b86310532193201dc001028e010200fc00102820d9a00ec8530002222c3aa801d001a0c7c00f854d06ea14a441087b50eee2ed4567810910c22f24037824101160f740fb88370aea063c5f981db005d007e000888b0eaa00740068729100e20843da8777014a09bc120806f052a1fcc33d867f0d0e18fc0b5803301ad0076000800d049a00ac2948729100e208442987b509562ed41be801f10c22f2401d806f052a007440186ff0df613ec27c868b0cc205ec0f085568077000413783dd001a0c7c45581ab0c3e20dc0fb80630aea2fca015c001001a029c0e4861d0412045c0ff856d06ba059200fc00100520b2c120809303e604d401d8259035e0154317803c80370c641c4400d801a02cc0fe89270346000400680b30c32092c19081fd124e00ac3a4401982aa2404390400d801a011c429400d8eaa02cc014801b0006090c00c800d0236086c0a8812300b6007c429400d90a6000400c88850a52006c00684ad100e1ca43aa80b3040e0fbc07a805310c201bc2178ad90dfe1bf437d868b0cea198402281dd00a215442ab84f90702030414c82970d52105406183fc808b081c1f7813304aa0b54022401b80c201a442980010166086c08d87b50eaa00a410382c507de006c025814b0e4204243318523116226dc13e8b41037d01a644280198032214a030c7b510a600043aa80b3040e0b141f782d500321ddc0998885009609542948229021204e409881a8803f02cc10383ef080e007c221405b820e07c200fc24300520e6c00f822315fd014e0008243000600a41378b41057d0126202809700020d440c4404584e60112023c0b30856005c01481e707ce10840fd81b08033081c059823b0052187410482a9051a071c00c4045830e06a2016c8ff000100ae13b83ed040e07f40048047049e2cac51589fa804f0fbc14f401f808a028c1558151080e07aa00ecb8b000100662b885770afe089c389400b840213cc13040018032067400c8587051e0004158801d048a2a342d78027003e002a013c0190002074200ec001003a1d2200fcc05093a00ac1a384eb04f5007600c8587051e0004158808300ea09442d782b9180a00ac03c8347023204dc18840198002214a00bc029045e2102008c42b01a1003e071829301b62c6a005c0010e9100161e780870015000600f8001007e0672000c01f111600a400780b704aa000405e81b101f20492000c00f002e000444582150052032418e80b704aa016c4428821001a012c43088070e52004400287eb00270df41ea81dd1296040c34886930d2a262415986650cc21b1c20b8033143e31a422984f903710046445800f0db608544108017000200a4064831d016e095402d888506fa21841ea801f056203e421782430022004c2098037106e241c0f682290a4609f445480cc80271ca4403888b0052003c06488610db60854410801700020c7405b825500b6221407c8013003e090c2e885d705b6055c00c82d70472023c082401387aa0122008c88b001e1b6c10a802901920c7405b8255003e082c150826f02ee055c2eb83a90031003e445801f001e0fac034801f1116003c1f5807101f1003e3da88070002222c014822110420044442800f0026095400e87770096009c430831d016a20dc2e8811b0fd607741bb81030d1e1a4415988b10cca01cc3468720804f00044458221002222140078013003a1ddc0ee87b50096095441088070052007c15882a5004e1fac10888aa804f222c08d8a0500fd007644582550216000401482b1056e0b8c15a82af02ee02ac13482130322025427a4013801e042c110888b000200a400f82b1073a10740468177063a0b5c1a4801300a600745bc85d70236224a00ec09f1115004e007810b11160e740bb801f083a0b5c1a4806f04420ac4046831d002222143da8001003a0a8c3f5814304fe03fc09f400f844220844458011110a0df400087b5100e1ca401482b101f200b412a80130eee012c0ee800f10c210bc03087c30ab2148c29384fb004e01bc13785d7082620dc46c84f50d961b0c0bf86750cd6068455f80d50ca618e2013c42f052a20e40f68145082a18e2007c00111160884008888503ba012c41088070e52007c1ee839b001e01bc0e2829b0cc619c436e8abf02da01443e180330a4e05ec31c8283131a1a2420a83fc8027222c07c8255044200444428821100e1ca400082b7056a0abc0558269004e138c4308013085e0f540378295173e07b437f86fd082e1a2c3638101018100b644582210022221407c882106fa1ed44038729000200a41fd841d019e2184217802d0eee012c0ee80610f86156429384f709f6175c137806f1072051431c406183ba0f5436e86e70dca22c446e866b0d8e01841018720805b088418e835101f2222c008802d0aea0a8c096806a805b0ac415b824904420c741a8888b0022007c05f8153025e00b40e5812a817f21841a883450dae031c0f28411017e032c0378295036d) (ReplayFast.packedGroup 5 0x309c00580290ead002e00080030022043457a8151048a013c15d8123035a07e41e3802a800b00040018011021a013c004800d058e001400e81d9001600fc12880430b5a005400f87a90002052c390866319aa0c645ec401f80060064005401580060054005c01d000a000c0088009001a1d4c3ab821b0e7e1c043a1874b0e720df41ea802f00de09bc005401d80060044086804f057605c439a4015807e003440a4005800600440868c27000a1d22005c00100060044086804f0012056c0c2800b01b1001600080030022013c006831f07b62bec1cd811302f20014079828680230004001800d058e004401f82510122007400a815900850076000801f000600441288091007e00341638043003a18646128158803b000429488230f6e0074144877903ba00b436e87c2803f000c0088019807e006442a401d8002013407d401184c61d24000800d0006002418f801113c21d4a00cc61901a100462c480a080071d54008800310a604440cc800f111500460018755002200642a6888b10a610ac00b80290486044400683eb084202f40448467073a05cc1cb807b00be020405d8231004100460008003001a20843da80190a5212ac008810900061d5400c888b0a9a1ddc429842b002e044400683eb08421f141cb8466802300444454019800622140ca888a801f0fac02b40038002003400e80030a9a1ca4403882109560df43aa888b0052046c10d803b00de003c0b381dd003221841ea8853005e1ed40a88243024606b402d84290886148c0e3801f09ee0092017c001063212ac0a58329007a1c841c580330cc6193c11640198002003c445801d04361d54001800d104212ac18f80f10032214a015c235041a09d200cc00116ce2d943da808f02960062012c6dd0aa5003e445801d0236000c2a6803b00de086c3aa800d1042214c01783d5000200344108319043e12ac403800f0d8222c40a088b9077a0f042488495085210c410c8523033601dc012400f8002003441084ab063205a410f877706fa201c39480350d021b4c00784911132148c02084290056066a020c001063218f40808415082e1aa2017c00102de1ddc08d8029001a0c7c4308bc901e2019c1ee8b65119609ac04d817901561b5c16c82551482160c2e88175025220dc056802f0316165201ac00109560c640b4837d0cee1a8459081d7143208cc20b837b0e2e03f401a86450c9201640dd81d5030214ac3b3814f037a1b9a01ec001052214ac578403b823600a4137815b140a24a40248254805709f40be813c8007007444588850056026400180a88057000400e888b023622141048a0500de045c00688210052))) (q (ReplayFast.packedGroup 4 0x81c48a80f5004e01b4190842501a5002600280010006002c3f58103000e00340ef8807010a1ddc162882106ee12ac1be86910d261a5434f86610d8e155c50f813b0a4a13ec20984150d561a6c00883d500110046002800b0455003600180050002001c005888b100e1fac042804502062084255800d1296078c34986950cc21b1c6348a1f027614941ac841504c9003600180050002001c005888b008a20841be84ab0fd6040c40380850eee087c0e6800d00de09fc50a8a010d1e1a4c34a814d0d0a1984363825b0276105c06e852509ce153a006c1350596002c1338271106e109412c81b5085a07d402a40078006002c4458029010a221404e807d000e08240588837084a089c09382c109ea02e40e4800d1126097c0c981bf033603c4221805d040a058a006c0030016222c0428885000e20dc1048029044e049c27a82c1016201f404e8461034e06941148121013200da005c00303390026000837d0035001e08e8252800b00140038754800b1cf4001c00303de000c008810d009e00141228151001a0054004857b005225e40628be504f203a2004c001002200140a88003048a043402782bb001a002400a805b00162bd409181ad08860d442a288f9039e0bb40578234802b000c00c800d8022001408a87568017000c008810d000a) (q (ReplayFast.packedGroup 2 0x222a003c125017a005c1ce8005000210840ca8125017a003c0b0810f059100060018001000a002c3f58729100e001c00680090096252c34886650f1a1ed4008832300260c7c161401180060014000800b100e1fac003800d00121ca4025894b0d22199439081470c62191c08182b30062153444588210046) (ReplayFast.packedGroup 0 0x40018038800300240018005010a000400340098016))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h10 h14 h26 h58 h64
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u28 := (R u58 (R u26 (R u10 Z1304 10) 26) 58)
  have u30 := (R u58 (R u26 (R u10 Z1307 10) 26) 58)
  have u18 := (R u58 (R u26 (R u10 Z1308 10) 26) 58)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u58 (R u57 (R u26 Z2950 26) 57) 58)
  have u62 := (R u58 (R u57 (R u26 Z2953 26) 57) 58)
  have u50 := (R u58 (R u57 (R u26 Z2955 26) 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z4094,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,Z1227,(R u101 Z2307 101),Z3291⟩,⟨⟨(R u71 Z370 71),(R Z4160 u62 62),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1555,Z2583,Z3578⟩,⟨(R u14 Z773 14),Z1750,Z2781,(R Z3895 u12 12)⟩,⟨Z1025,Z2031,(R u121 Z2944 121),Z4002⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4111 u60 60),(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R Z1366 u28 28) u59 59),Z2367,Z3307⟩,⟨Z529,Z1580,Z2643,Z3656⟩,⟨(R u65 Z847 65),Z1817,Z2802,(R Z3928 u50 50)⟩,⟨(R (R Z1097 u18 18) u30 30),(R u121 Z2102 121),Z3095,Z4037⟩⟩,⟨⟨⟨Z183,(R Z4128 u62 62),Z183,Z183⟩,Z1425,Z2427,Z3339⟩,⟨(R u14 Z602 14),Z1600,Z2681,Z3758⟩,⟨(R Z916 u90 90),(R u37 (R Z1888 u5 5) 37),Z2850,(R Z3947 u12 12)⟩,⟨(R u71 Z1161 71),(R (R Z2194 u41 41) u59 59),(R u121 Z3149 121),Z4054⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4144 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1494,Z2483,Z3486⟩,⟨(R u7 Z722 7),Z1642,Z2699,Z3829⟩,⟨Z964,(R u101 Z1936 101),Z2903,Z3984⟩,⟨Z1198,Z2257,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4098 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1232,(R u101 Z2316 101),Z3295⟩,⟨⟨(R u65 Z428 65),Z4164,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1559,(R Z2591 u122 122),Z3595⟩,⟨Z791,Z1755,Z2788,Z3905⟩,⟨(R Z1049 u5 5),Z2052,(R u121 Z3028 121),(R Z4008 u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4115 u42 42),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1378,Z2382,Z3314⟩,⟨Z541,Z1584,Z2647,Z3663⟩,⟨(R u65 Z854 65),Z1843,Z2811,(R Z3933 u60 60)⟩,⟨Z1113,Z2144,(R Z3099 u122 122),(R Z4041 u42 42)⟩⟩,⟨⟨⟨Z187,(R Z4132 u42 42),Z187,Z187⟩,Z1429,Z2434,Z3353⟩,⟨Z641,(R (R Z1627 u28 28) u30 30),Z2685,Z3763⟩,⟨Z922,(R u101 Z1895 101),Z2857,(R (R Z3951 u12 12) u42 42)⟩,⟨(R u71 Z1169 71),Z2217,Z3198,Z4058⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4148,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1498,(R u121 Z2516 121),Z3514⟩,⟨(R u71 Z736 71),Z1654,(R (R Z2722 u49 49) u61 61),Z3854⟩,⟨(R (R Z992 u18 18) u28 28),(R u37 (R u7 Z1962 7) 37),Z2909,Z3989⟩,⟨Z1210,Z2261,Z3246,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4103,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1279 121),Z2325,Z3299⟩,⟨Z512,Z1564,(R (R Z2615 u49 49) u59 59),Z3616⟩,⟨Z803,Z1760,Z2793,Z3910⟩,⟨Z1060,Z2057,(R u121 Z3038 121),Z4012⟩⟩,⟨⟨⟨Z141,(R Z4120 u50 50),Z141,Z141⟩,Z1386,Z2389,Z3320⟩,⟨Z581,Z1589,Z2666,Z3716⟩,⟨Z897,Z1856,Z2824,Z3937⟩,⟨Z1125,(R Z2164 u122 122),(R Z3104 u122 122),Z4045⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z4136 u42 42),(R u14 Z267 14),(R u14 Z267 14)⟩,Z1439,(R Z2459 u64 64),Z3386⟩,⟨(R (R Z649 u69 69) u78 78),(R (R Z1631 u28 28) u64 64),Z2689,Z3789⟩,⟨Z945,(R u101 Z1901 101),(R Z2881 u64 64),(R Z3955 u12 12)⟩,⟨(R u71 Z1175 71),Z2221,(R Z3205 u122 122),(R Z4062 u60 60)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4152,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1535,(R u121 Z2529 121),Z3527⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1666 1) 37),(R u101 Z2740 101),Z3875⟩,⟨Z1002,(R u101 (R u71 Z1988 71) 101),(R u121 Z2936 121),(R Z3993 u50 50)⟩,⟨Z1217,Z2265,Z3253,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4107,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1358,Z2356,Z3303⟩,⟨Z522,Z1569,Z2630,Z3620⟩,⟨(R (R (R Z833 u18 18) u25 25) u49 49),Z1773,Z2797,Z3920⟩,⟨(R Z1072 u69 69),Z2061,Z3084,Z4016⟩⟩,⟨⟨⟨Z178,Z4124,Z178,Z178⟩,Z1390,Z2414,Z3327⟩,⟨(R Z596 u74 74),Z1594,Z2677,Z3724⟩,⟨Z909,Z1867,Z2839,(R Z3943 u12 12)⟩,⟨(R u7 Z1139 7),(R (R Z2169 u74 74) u122 122),(R u121 Z3138 121),Z4049⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4140,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1447,Z2475,Z3427⟩,⟨(R (R u14 Z676 14) u30 30),Z1635,Z2693,Z3810⟩,⟨Z952,(R u37 Z1913 37),(R Z2885 u64 64),(R Z3959 u12 12)⟩,⟨Z1191,Z2251,(R Z3210 u122 122),Z4067⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R Z4156 u50 50) u62 62),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1551 u78 78) u90 90),Z2570,Z3572⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1704 65) 101),Z2757,Z3883⟩,⟨Z1020,Z2011,(R u121 Z2940 121),(R Z3997 u62 62)⟩,⟨Z1222,Z2270,Z3260,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4095,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1228,(R u101 Z2310 101),Z3292⟩,⟨⟨Z386,Z4161,Z386,Z386⟩,Z1556,Z2586,Z3579⟩,⟨(R u14 Z774 14),Z1752,Z2783,(R Z3896 u12 12)⟩,⟨Z1028,Z2048,(R (R u121 Z2945 121) u122 122),Z4004⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4112 u62 62),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1372,Z2369,Z3308⟩,⟨Z535,Z1581,Z2644,Z3658⟩,⟨(R u65 Z849 65),Z1818,Z2806,Z3930⟩,⟨(R (R Z1102 u18 18) u30 30),(R u121 Z2106 121),Z3096,Z4038⟩⟩,⟨⟨⟨Z184,(R Z4129 u62 62),Z184,Z184⟩,Z1426,Z2430,Z3341⟩,⟨(R u14 Z609 14),Z1603,Z2682,Z3759⟩,⟨Z917,(R u101 Z1890 101),Z2853,(R Z3948 u12 12)⟩,⟨(R u71 Z1163 71),(R Z2195 u59 59),(R u121 Z3150 121),Z4055⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4145 u62 62),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1495,Z2484,Z3508⟩,⟨(R u7 Z723 7),Z1643,Z2700,Z3830⟩,⟨Z966,(R u101 Z1937 101),Z2906,Z3986⟩,⟨Z1200,Z2258,(R (R Z3236 u59 59) u64 64),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4100 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1274 121),(R u101 Z2317 101),Z3296⟩,⟨⟨(R u65 Z431 65),(R (R Z4165 u60 60) u62 62),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1560,(R Z2592 u122 122),Z3596⟩,⟨Z794,Z1756,Z2790,Z3906⟩,⟨Z1054,Z2054,(R u121 Z3029 121),Z4009⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4116,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1379,Z2383,Z3316⟩,⟨Z545,Z1585,Z2653,Z3665⟩,⟨Z859,Z1845,Z2813,(R Z3934 u60 60)⟩,⟨Z1119,Z2145,(R Z3100 u122 122),Z4042⟩⟩,⟨⟨⟨Z188,(R Z4133 u42 42),Z188,Z188⟩,Z1430,Z2435,Z3382⟩,⟨Z644,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2686,Z3764⟩,⟨Z926,(R u101 Z1896 101),Z2858,(R Z3952 u12 12)⟩,⟨(R u71 Z1171 71),Z2218,Z3199,(R Z4059 u50 50)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4149,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1499,(R u121 Z2519 121),Z3515⟩,⟨(R u71 Z739 71),Z1655,(R u101 Z2729 101),Z3861⟩,⟨(R (R Z994 u18 18) u28 28),(R u37 (R u7 Z1971 7) 37),Z2910,(R Z3990 u42 42)⟩,⟨Z1212,Z2262,Z3247,(R Z4076 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4104,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1280 121),Z2329,Z3300⟩,⟨(R (R Z514 u9 9) u12 12),Z1565,(R (R Z2616 u49 49) u59 59),Z3617⟩,⟨Z804,Z1761,Z2794,Z3914⟩,⟨Z1064,Z2058,(R u121 Z3039 121),Z4013⟩⟩,⟨⟨⟨Z160,(R Z4121 u50 50),Z160,Z160⟩,Z1387,Z2392,Z3321⟩,⟨(R Z593 u74 74),Z1590,Z2674,Z3719⟩,⟨Z902,Z1860,Z2833,Z3938⟩,⟨Z1126,(R (R Z2166 u74 74) u122 122),(R u121 Z3132 121),Z4046⟩⟩,⟨⟨⟨Z285,(R (R Z4137 u42 42) u60 60),Z285,Z285⟩,Z1440,(R Z2460 u64 64),Z3397⟩,⟨(R u14 (R u10 Z653 10) 14),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2690,Z3791⟩,⟨Z947,(R u101 (R Z1904 u69 69) 101),Z2882,(R Z3956 u12 12)⟩,⟨Z1182,Z2223,(R Z3206 u122 122),(R Z4063 u62 62)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4153 u50 50),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1541,(R u121 Z2532 121),Z3531⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101),Z3880⟩,⟨Z1012,(R u101 (R u71 Z1997 71) 101),(R u121 Z2937 121),Z3994⟩,⟨Z1219,Z2266,Z3257,(R Z4085 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z4108 u50 50),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2358,Z3304⟩,⟨Z523,Z1571,Z2632,Z3635⟩,⟨(R u65 Z840 65),Z1799,Z2798,(R Z3922 u42 42)⟩,⟨(R Z1073 u69 69),(R u121 Z2093 121),Z3085,Z4034⟩⟩,⟨⟨⟨Z179,Z4125,Z179,Z179⟩,Z1391,Z2418,Z3328⟩,⟨Z597,Z1595,Z2678,Z3735⟩,⟨(R Z911 u90 90),Z1868,Z2841,(R Z3944 u12 12)⟩,⟨(R u7 Z1148 7),Z2170,(R u121 Z3142 121),Z4050⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4141 u50 50),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2478,Z3455⟩,⟨(R u7 Z710 7),Z1636,Z2694,Z3823⟩,⟨Z954,(R u101 Z1932 101),Z2888,Z3980⟩,⟨Z1193,Z2252,Z3211,Z4068⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z4157 u50 50),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1552 u78 78) u90 90),Z2574,Z3574⟩,⟨Z758,Z1712,Z2769,Z3884⟩,⟨Z1021,Z2025,(R u121 Z2941 121),Z3998⟩,⟨Z1224,Z2276,Z3261,(R Z4091 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4096,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1229,(R u101 Z2311 101),Z3293⟩,⟨⟨(R u65 Z424 65),(R Z4162 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1557,(R Z2588 u122 122),Z3589⟩,⟨Z778,Z1753,Z2784,Z3900⟩,⟨Z1032,Z2049,(R u121 Z3026 121),Z4005⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4113,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1373,Z2372,Z3309⟩,⟨Z538,Z1582,Z2645,Z3660⟩,⟨(R u65 Z851 65),Z1839,Z2807,Z3931⟩,⟨Z1104,(R u121 Z2109 121),Z3097,Z4039⟩⟩,⟨⟨⟨Z185,Z4130,Z185,Z185⟩,Z1427,Z2432,Z3351⟩,⟨Z637,Z1605,Z2683,Z3760⟩,⟨Z919,(R u101 Z1891 101),Z2855,(R Z3949 u12 12)⟩,⟨(R u71 Z1165 71),(R (R Z2196 u41 41) u59 59),Z3192,(R Z4056 u42 42)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4146,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1496,Z2486,Z3510⟩,⟨(R u7 Z725 7),Z1644,(R u37 Z2703 37),Z3831⟩,⟨Z969,(R u101 Z1939 101),Z2907,Z3987⟩,⟨Z1202,Z2259,(R (R Z3237 u59 59) u61 61),(R Z4073 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4101,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1276 121),(R u101 Z2320 101),Z3297⟩,⟨⟨(R Z436 u74 74),(R Z4166 u60 60),(R Z436 u74 74),(R Z436 u74 74)⟩,Z1562,(R Z2593 u122 122),Z3610⟩,⟨Z801,Z1757,Z2791,Z3907⟩,⟨Z1056,Z2055,(R u121 Z3036 121),Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4117,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1381,Z2385,Z3318⟩,⟨Z577,Z1586,Z2654,Z3668⟩,⟨Z891,Z1848,Z2815,(R Z3935 u62 62)⟩,⟨Z1123,Z2148,(R Z3101 u122 122),Z4043⟩⟩,⟨⟨⟨Z190,(R (R Z4134 u42 42) u50 50),Z190,Z190⟩,Z1437,(R Z2456 u64 64),Z3384⟩,⟨(R (R Z646 u69 69) u78 78),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2687,Z3784⟩,⟨Z932,(R u101 Z1898 101),Z2859,(R Z3953 u12 12)⟩,⟨(R u71 Z1172 71),Z2219,Z3200,Z4060⟩⟩,⟨⟨⟨Z334,(R Z4150 u60 60),Z334,Z334⟩,Z1528,(R u121 Z2523 121),Z3521⟩,⟨(R u71 Z740 71),Z1657,(R u101 Z2732 101),Z3866⟩,⟨(R (R Z996 u18 18) u28 28),(R u37 (R u7 Z1973 7) 37),Z2911,Z3991⟩,⟨Z1213,Z2263,Z3251,(R Z4077 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4105 u42 42),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1282 u90 90),(R u14 Z2333 14),Z3301⟩,⟨(R (R Z515 u9 9) u12 12),Z1566,(R (R Z2618 u49 49) u59 59),Z3618⟩,⟨(R Z808 u78 78),Z1763,Z2795,Z3916⟩,⟨Z1067,Z2059,(R u121 Z3040 121),(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),Z4122,(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,Z1388,Z2409,Z3322⟩,⟨(R Z594 u74 74),Z1591,Z2675,Z3721⟩,⟨Z903,Z1865,Z2834,(R Z3940 u12 12)⟩,⟨Z1127,(R (R Z2167 u74 74) u122 122),(R u121 Z3136 121),(R Z4047 u60 60)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R (R Z4138 u42 42) u62 62),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R Z1441 u90 90),(R Z2461 u64 64),Z3424⟩,⟨(R u14 (R u10 Z657 10) 14),Z1633,Z2691,Z3792⟩,⟨Z948,(R u37 Z1907 37),(R Z2883 u64 64),(R (R Z3957 u12 12) u60 60)⟩,⟨Z1186,Z2228,(R Z3207 u122 122),Z4064⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z4154 u50 50),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1547 u78 78) u90 90),Z2537,Z3534⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1698 65) 101),Z2748,Z3881⟩,⟨Z1017,(R u101 (R u71 Z1999 71) 101),(R u121 Z2938 121),Z3995⟩,⟨Z1220,Z2268,Z3258,(R Z4086 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4109,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2361,Z3305⟩,⟨Z525,Z1572,Z2641,Z3652⟩,⟨(R u65 Z843 65),Z1813,Z2799,Z3924⟩,⟨(R Z1075 u69 69),(R u121 Z2096 121),Z3086,Z4035⟩⟩,⟨⟨⟨Z181,(R Z4126 u60 60),Z181,Z181⟩,Z1392,Z2420,Z3333⟩,⟨(R Z598 u74 74),Z1597,Z2679,Z3739⟩,⟨(R Z912 u90 90),Z1869,Z2843,(R Z3945 u12 12)⟩,⟨Z1151,(R (R Z2191 u41 41) u59 59),(R u121 Z3143 121),Z4052⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4142,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2481,Z3477⟩,⟨(R u7 Z713 7),Z1639,Z2696,Z3826⟩,⟨Z958,(R u101 Z1933 101),Z2892,Z3982⟩,⟨Z1195,Z2253,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4069⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4158,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1553,Z2579,Z3575⟩,⟨(R u14 Z762 14),(R (R (R Z1737 u2 2) u42 42) u50 50),(R (R Z2778 u50 50) u62 62),Z3885⟩,⟨Z1022,Z2028,(R u121 Z2942 121),Z4000⟩,⟨Z1225,(R (R Z2299 u41 41) u61 61),Z3262,(R Z4092 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4097 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1231,(R u101 Z2313 101),Z3294⟩,⟨⟨(R u65 Z427 65),(R Z4163 u62 62),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1558,(R Z2589 u122 122),Z3591⟩,⟨Z790,Z1754,Z2786,Z3902⟩,⟨(R Z1046 u5 5),Z2051,(R u121 Z3027 121),Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4114 u42 42),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1375,(R Z2379 u78 78),Z3311⟩,⟨Z540,Z1583,Z2646,Z3661⟩,⟨(R u65 Z853 65),Z1841,Z2808,Z3932⟩,⟨Z1107,Z2112,Z3098,Z4040⟩⟩,⟨⟨⟨Z186,Z4131,Z186,Z186⟩,Z1428,Z2433,Z3352⟩,⟨Z638,Z1606,Z2684,Z3762⟩,⟨Z921,(R u101 Z1892 101),Z2856,(R Z3950 u12 12)⟩,⟨(R u71 Z1167 71),Z2203,Z3194,Z4057⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4147 u50 50),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1497,Z2487,Z3512⟩,⟨(R u71 Z733 71),Z1653,(R u37 Z2710 37),Z3832⟩,⟨Z970,Z1958,Z2908,Z3988⟩,⟨Z1209,Z2260,Z3239,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4102,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1277 121),(R u101 Z2322 101),Z3298⟩,⟨⟨Z493,(R Z4167 u62 62),Z493,Z493⟩,Z1563,Z2594,Z3614⟩,⟨Z802,Z1758,Z2792,Z3908⟩,⟨Z1058,Z2056,(R u121 Z3037 121),(R Z4011 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4119,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1384,Z2388,Z3319⟩,⟨Z579,Z1588,Z2657,Z3670⟩,⟨Z894,Z1849,Z2817,(R Z3936 u62 62)⟩,⟨Z1124,Z2154,(R Z3102 u122 122),(R Z4044 u50 50)⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z4135 u42 42),(R u14 Z261 14),(R u14 Z261 14)⟩,Z1438,(R Z2458 u64 64),Z3385⟩,⟨(R (R Z647 u69 69) u78 78),(R (R Z1630 u30 30) u64 64),Z2688,Z3787⟩,⟨Z935,(R u101 Z1899 101),(R Z2880 u64 64),(R (R Z3954 u12 12) u50 50)⟩,⟨(R u71 Z1174 71),Z2220,Z3204,Z4061⟩⟩,⟨⟨⟨Z360,(R Z4151 u62 62),Z360,Z360⟩,Z1530,(R u121 Z2525 121),Z3524⟩,⟨(R u71 Z742 71),Z1658,(R u101 Z2736 101),Z3868⟩,⟨Z999,(R u37 (R u7 Z1974 7) 37),(R u121 Z2935 121),Z3992⟩,⟨Z1215,Z2264,Z3252,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4106,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1341,(R u14 Z2344 14),Z3302⟩,⟨Z520,Z1568,(R Z2619 u59 59),Z3619⟩,⟨Z811,Z1765,Z2796,Z3918⟩,⟨(R Z1070 u69 69),Z2060,(R u121 Z3041 121),(R Z4015 u62 62)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),Z4123,(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,Z1389,Z2411,Z3325⟩,⟨(R Z595 u74 74),Z1592,Z2676,Z3722⟩,⟨Z906,Z1866,Z2837,(R Z3941 u12 12)⟩,⟨Z1128,(R (R Z2168 u74 74) u122 122),(R u121 Z3137 121),(R Z4048 u62 62)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R Z4139 u42 42),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R Z1442 u90 90),Z2464,Z3425⟩,⟨(R u14 (R u10 Z665 10) 14),Z1634,Z2692,Z3805⟩,⟨Z950,(R u37 Z1911 37),(R Z2884 u64 64),(R (R Z3958 u12 12) u62 62)⟩,⟨Z1189,Z2250,(R Z3209 u122 122),Z4066⟩⟩,⟨⟨⟨(R u71 Z365 71),(R (R Z4155 u50 50) u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1549 u78 78) u90 90),Z2568,Z3543⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1703 65) 101),Z2753,Z3882⟩,⟨Z1018,(R u101 (R u71 Z2000 71) 101),(R u121 Z2939 121),(R Z3996 u60 60)⟩,⟨Z1221,Z2269,Z3259,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4110,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2366,Z3306⟩,⟨Z526,Z1577,Z2642,Z3654⟩,⟨(R u65 Z845 65),Z1814,Z2800,Z3926⟩,⟨Z1076,(R u121 Z2100 121),Z3087,Z4036⟩⟩,⟨⟨⟨Z182,(R Z4127 u60 60),Z182,Z182⟩,Z1393,Z2424,Z3335⟩,⟨Z599,Z1598,Z2680,Z3756⟩,⟨(R Z915 u90 90),Z1870,Z2847,(R Z3946 u12 12)⟩,⟨(R u71 Z1158 71),(R (R Z2193 u41 41) u59 59),(R u121 Z3144 121),Z4053⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4143,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1475,Z2482,Z3479⟩,⟨(R u7 Z714 7),Z1641,Z2698,Z3828⟩,⟨Z961,(R u101 Z1934 101),Z2894,Z3983⟩,⟨Z1197,Z2255,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4070 u42 42)⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z4159 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1554,Z2580,Z3577⟩,⟨Z768,Z1749,Z2780,Z3886⟩,⟨Z1023,Z2029,(R u121 Z2943 121),Z4001⟩,⟨Z1226,(R u101 Z2304 101),Z3263,Z4093⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
