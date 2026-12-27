import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2471822 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 26941189365801) (lf 15101305037) (lf 3227973)) (node (lf 10403111059) (lf 12953526425) (lf 9076870068535266164902) (lf 1245208)) (node (lf 981886983952621714) (lf 1646789) (lf 1974385) (lf 981886983952621714)) (node (lf 1368103) (lf 1728659) (lf 141304291786944) (lf 1368103))) (node (node (lf 7231862348606289805445) (lf 132503030833321) (lf 140202833862815) (lf 3342673)) (node (lf 1237015) (lf 1417373) (lf 132506789404873) (lf 1966192)) (node (lf 14966579355) (lf 48933166964745) (lf 2023603) (lf 14966579355)) (node (lf 1035923583082487970) (lf 1540282755513507862) (lf 3383707) (lf 1035923583082487970))) (node (node (lf 900812294115631236) (lf 1499191) (lf 123709890896033) (lf 3359079)) (node (lf 118209782210711) (lf 69823216705567) (lf 9224444023324234498218) (lf 118209782210711)) (node (lf 53330676293649) (lf 1925339) (lf 17114816731) (lf 53330676293649)) (node (lf 8560081976655523119240) (lf 5973401625) (lf 3195163) (lf 8560081976655523119240))) (node (node (lf 2214731789) (lf 35737953558553) (lf 129757943185604) (lf 3449251)) (node (lf 119307280507017) (lf 96718788228421268019740704) (lf 69826438324327) (lf 119307280507017)) (node (lf 8338730055520019054755) (lf 53331750395921) (lf 2105473) (lf 8338730055520019054755)) (node (lf 11068262641749675245580) (lf 6376087579) (lf 3473719) (lf 11068262641749675245580)))) (node (node (node (lf 10872832132) (lf 35737416605737) (lf 1826911) (lf 3342663)) (node (lf 15944596496389) (lf 1414164371814563866) (lf 62129454243913) (lf 126455112319016)) (node (lf 51129237069837) (lf 1613957) (lf 132507192107185) (lf 51129237069837)) (node (lf 56628003282983) (lf 14832787605) (lf 3195139) (lf 56628003282983))) (node (node (lf 40134925950981) (lf 8855234388183685070992) (lf 1144036915530088606) (lf 3473751)) (node (lf 47830836387863) (lf 35738356244527) (lf 132506789159081) (lf 47830836387863)) (node (lf 1318945) (lf 99135754527527676485877768) (lf 1859795) (lf 1318945)) (node (lf 57727112241189) (lf 9076798002144061571270) (lf 3244303) (lf 57727112241189))) (node (node (lf 42332338626565) (lf 1396146674501730326) (lf 9445746397716005126304) (lf 3441003)) (node (lf 963870386419851410) (lf 140200686117047) (lf 1639371844329750572) (lf 963870386419851410)) (node (lf 123708011454623) (lf 6241787981) (lf 2089087) (lf 123708011454623)) (node (lf 1400875) (lf 5973286937) (lf 3359011) (lf 1400875))) (node (node (lf 5436088337) (lf 3825655833) (lf 129757942939812) (lf 3187075)) (node (lf 7969714099905612644488) (lf 12953575585) (lf 13503584176538450182190) (lf 7969714099905612644488)) (node (lf 11342749859) (lf 62128917192721) (lf 70927023743073) (lf 11342749859)) (node (lf 7449485359) (lf 14832853147) (lf 3391803) (lf 7449485359)))) (node (node (node (lf 2483200005) (lf 62126769446957) (lf 69825498701855) (lf 3457353)) (node (lf 10268876947) (lf 12550758555) (lf 57731273269289) (lf 1523770)) (node (lf 8117288054694580748428) (lf 179227241021511) (lf 9445818464107210014896) (lf 8117288054694580748428)) (node (lf 100616656707747) (lf 14832672917) (lf 3293443) (lf 100616656707747))) (node (node (lf 40134926082057) (lf 1466515) (lf 106390194929471083827036192) (lf 3195229)) (node (lf 10256777044239291965458) (lf 35738356211743) (lf 7449960491) (lf 10256777044239291965458)) (node (lf 18143888220177) (lf 8560226109437932765320) (lf 17114783975) (lf 18143888220177)) (node (lf 89464347826477860678582308) (lf 9076798002144061472918) (lf 3178773) (lf 89464347826477860678582308))) (node (node (lf 918828892453732493) (lf 7010591510958326464662) (lf 1925347) (lf 3342703)) (node (lf 84628054252200188107210772) (lf 140200551833759) (lf 16175177933) (lf 84628054252200188107210772)) (node (lf 123708011454609) (lf 14832738501) (lf 140204310257855) (lf 123708011454609)) (node (lf 10994736874783114616866) (lf 123709622509769) (lf 3506473) (lf 10994736874783114616866))) (node (node (lf 11879456905) (lf 3825541145) (lf 1612349146718330950) (lf 3383707)) (node (lf 7969822190145161560200) (lf 12953526433) (lf 140203907735783) (lf 7969822190145161560200)) (node (lf 11611218085) (lf 132506252353741) (lf 8657969217) (lf 11611218085)) (node (lf 11879702695) (lf 16846119067) (lf 3375425) (lf 11879702695)))) (node (node (node (lf 13221568645) (lf 91882494649641645491191824) (lf 123710025195735) (lf 3244363)) (node (lf 10268876933) (lf 1532061) (lf 7047028777) (lf 1638472)) (node (lf 10805829783) (lf 15436677319) (lf 9445818463007429755056) (lf 10805829783)) (node (lf 100617059360931) (lf 120960373522580) (lf 3449251) (lf 100617059360931))) (node (node (lf 92919001391241) (lf 12550824099) (lf 141302345490653) (lf 3375457)) (node (lf 100615985504407) (lf 34638576148527) (lf 16846266603) (lf 100615985504407)) (node (lf 53330676293661) (lf 876635) (lf 16577781943) (lf 53330676293661)) (node (lf 92919941079177) (lf 6510288983) (lf 3424537) (lf 92919941079177))) (node (node (lf 1433745) (lf 9076653869361651826838) (lf 15772442787) (lf 3482023)) (node (lf 88520954929301) (lf 11806208975238511067168) (lf 1957999) (lf 88520954929301)) (node (lf 2885984291) (lf 15906480269) (lf 9445881521099733975230) (lf 2885984291)) (node (lf 1053937981860438178) (lf 14564270233) (lf 3309873) (lf 1053937981860438178))) (node (node (lf 1204243) (lf 106115288719529) (lf 9076870068535266394310) (lf 3539327)) (node (lf 10404368998033204142098) (lf 9445602264933327044768) (lf 140203773452463) (lf 10404368998033204142098)) (node (lf 11611185285) (lf 132506252353681) (lf 141304358904001) (lf 11611185285)) (node (lf 12819226791) (lf 53332555702301) (lf 3522881) (lf 12819226791))))) (node (node (node (node (lf 1204357) (lf 35737416622125) (lf 15101304989) (lf 3293509)) (node (lf 7748434236364146507923) (lf 12416524441) (lf 9076870067985174806694) (lf 1277980)) (node (lf 1286173) (lf 13490495621) (lf 111225898279995991999184944) (lf 1286173)) (node (lf 30239321546787) (lf 14698569875) (lf 141304291655872) (lf 30239321546787))) (node (node (lf 1122313) (lf 106114751733905) (lf 140202699612375) (lf 3359063)) (node (lf 30238247673875) (lf 105565599924380) (lf 16175145161) (lf 2080894)) (node (lf 12819095703) (lf 48933703852041) (lf 2056419) (lf 12819095703)) (node (lf 1035927981531660455) (lf 1540279456911376406) (lf 3326217) (lf 1035927981531660455))) (node (node (lf 900812294652502148) (lf 34638307581975) (lf 123709622460577) (lf 3457383)) (node (lf 819742003801809042) (lf 140200686117051) (lf 1941613) (lf 819742003801809042)) (node (lf 87046201075363972919820304) (lf 15705260236) (lf 17114816699) (lf 87046201075363972919820304)) (node (lf 8560118005452542083208) (lf 6510288969) (lf 3391773) (lf 8560118005452542083208))) (node (node (lf 5435957261) (lf 4362543159) (lf 129757943185572) (lf 3473785)) (node (lf 88520954912905) (lf 11806492703664302850080) (lf 69826438291503) (lf 88520954912905)) (node (lf 1351717) (lf 62128917192777) (lf 8658083953) (lf 1351717)) (node (lf 11068532857727317475340) (lf 1558297154291458074) (lf 3506487) (lf 11068532857727317475340)))) (node (node (node (lf 1089541) (lf 26941055115281) (lf 53332690034775) (lf 3375433)) (node (lf 1243008891927830546) (lf 172627486793770) (lf 62129454243881) (lf 1376296)) (node (lf 10478164982626875818004) (lf 1630279) (lf 132507192074417) (lf 10478164982626875818004)) (node (lf 56628540153895) (lf 14161584277) (lf 3227907) (lf 56628540153895))) (node (node (lf 22541666230281) (lf 1499315) (lf 1843297) (lf 3490135)) (node (lf 47832447000599) (lf 35738356244511) (lf 1080992019110232232) (lf 47832447000599)) (node (lf 18144022470681) (lf 99135754527527676485861384) (lf 1859763) (lf 18144022470681)) (node (lf 57727649128487) (lf 8191327264458147414166) (lf 3293455) (lf 57727649128487))) (node (node (lf 24740957921293) (lf 11437260579666835849238) (lf 9445746397715736690848) (lf 3457387)) (node (lf 1253401) (lf 140200686117039) (lf 1639371844329504812) (lf 1253401)) (node (lf 106113677861009) (lf 7315529805) (lf 1720445434923434078) (lf 106113677861009)) (node (lf 32438613270563) (lf 15101272279) (lf 3375401) (lf 32438613270563))) (node (node (lf 5436219409) (lf 35737953443865) (lf 1892455) (lf 3219847)) (node (lf 7969822190145161576596) (lf 17248559295) (lf 132507192090855) (lf 7969822190145161576596)) (node (lf 11342749859) (lf 12396644407632368042000) (lf 70927023743041) (lf 11342749859)) (node (lf 7449468971) (lf 14967070931) (lf 3506491) (lf 7449468971)))) (node (node (node (lf 78582687194285503361908741) (lf 35737416572945) (lf 69825364418591) (lf 3490121)) (node (lf 1220755) (lf 9224227823600260169882) (lf 7584161865) (lf 1572928)) (node (lf 4228128799) (lf 179227241136199) (lf 8892402629997261095088) (lf 4228128799)) (node (lf 127004935774371) (lf 120960776290500) (lf 3350935) (lf 127004935774371))) (node (node (lf 9740205143287027277828) (lf 12550856883) (lf 106390194929469984315408416) (lf 3277151)) (node (lf 87421443301523) (lf 69823350956087) (lf 1630363545496281130) (lf 87421443301523)) (node (lf 35736342732825) (lf 8560262138234951729288) (lf 17114783959) (lf 35736342732825)) (node (lf 89464347826474012186542088) (lf 9076798001593970114710) (lf 3195157) (lf 89464347826474012186542088))) (node (node (lf 918828892453707908) (lf 9076653869361651925158) (lf 1859747) (lf 3375473)) (node (lf 84628054252196339615170568) (lf 1581121) (lf 16175177901) (lf 84628054252196339615170568)) (node (lf 8264866511433774596240) (lf 15906480325) (lf 140203773386943) (lf 8264866511433774596240)) (node (lf 10994736881380318601250) (lf 123709622509721) (lf 3522857) (lf 10994736881380318601250))) (node (node (lf 14026940553) (lf 12953526455) (lf 1612349146718330918) (lf 3441023)) (node (lf 32437673631771) (lf 12953460897) (lf 132507192058031) (lf 32437673631771)) (node (lf 11342749829) (lf 132506252353737) (lf 8657838145) (lf 11342749829)) (node (lf 11745452199) (lf 9224371956933029675162) (lf 3408193) (lf 11745452199)))) (node (node (node (lf 11074183301) (lf 106114751783081) (lf 140202833862875) (lf 3260747)) (node (lf 1253525) (lf 1581229) (lf 16175145191) (lf 1753174)) (node (lf 12819112095) (lf 15436792007) (lf 2056439) (lf 12819112095)) (node (lf 127005875298467) (lf 120960776175764) (lf 3457285) (lf 127005875298467))) (node (node (lf 110512261243017) (lf 1466533) (lf 123710025212065) (lf 3440993)) (node (lf 118209782161559) (lf 34638576148511) (lf 15906726059) (lf 118209782161559)) (node (lf 35736342700049) (lf 181426532859980) (lf 16577650871) (lf 35736342700049)) (node (lf 97318121824393) (lf 53332287348761) (lf 3473689) (lf 97318121824393))) (node (node (lf 1433759) (lf 9076653868811560468630) (lf 15906709701) (lf 3252619)) (node (lf 84122774184073) (lf 11806492703664705568816) (lf 62129856929895) (lf 84122774184073)) (node (lf 1306066984232058915) (lf 1712209) (lf 9445881521099197104318) (lf 1306066984232058915)) (node (lf 1053944579064430763) (lf 1008925627905540248) (lf 3359031) (lf 1053944579064430763))) (node (node (lf 1543675923) (lf 106115288719513) (lf 9076870068535266394278) (lf 100065759117336)) (node (lf 120409073868947) (lf 1613893) (lf 1080995317913796782) (lf 120409073868947)) (node (lf 1417381) (lf 1008921229187940496) (lf 141304358772929) (lf 1417381)) (node (lf 16040452263) (lf 1567303803656044572) (lf 3547567) (lf 16040452263))))) (node (node (node (node (lf 1335429) (lf 35737416622121) (lf 14832738461) (lf 3211591)) (node (lf 1220629) (lf 106115288604825) (lf 1908841) (lf 105564391079976)) (node (lf 18143888236565) (lf 13490495621) (lf 111225898279995991730552880) (lf 18143888236565)) (node (lf 56627600613411) (lf 14564352197) (lf 141303352131776) (lf 56627600613411))) (node (node (lf 22541666164741) (lf 132504104607913) (lf 140202699579551) (lf 3408215)) (node (lf 47830433718291) (lf 1564735) (lf 16175145129) (lf 47830433718291)) (node (lf 14966579351) (lf 99135754527527676485877828) (lf 2056403) (lf 14966579351)) (node (lf 1035927981531652258) (lf 12617996333166656798742) (lf 3162383) (lf 1035927981531652258))) (node (node (lf 900812294652559497) (lf 1396149973103861798) (lf 9445746397716005191888) (lf 3506535)) (node (lf 963857191877664914) (lf 106115691372719) (lf 62129722712109) (lf 963857191877664914)) (node (lf 106113677910169) (lf 1679437) (lf 16846250171) (lf 106113677910169)) (node (lf 8560118009301034123400) (lf 53332287234073) (lf 3522845) (lf 8560118009301034123400))) (node (node (lf 5435957257) (lf 31339772715033) (lf 127558517031076) (lf 3506553)) (node (lf 119307280490633) (lf 12953575609) (lf 13503521126143666995246) (lf 119307280490633)) (node (lf 24741763391523) (lf 53331750363153) (lf 8658083937) (lf 24741763391523)) (node (lf 11068532859376786243596) (lf 14967087323) (lf 3522871) (lf 11068532859376786243596)))) (node (node (node (lf 1409359877) (lf 62125695672361) (lf 69825498701911) (lf 3408201)) (node (lf 1243006692703223812) (lf 172627486793754) (lf 7047274569) (lf 1409068)) (node (lf 10478164982626875817996) (lf 56630687899719) (lf 132507057856689) (lf 10478164982626875817996)) (node (lf 56628540137507) (lf 14832836805) (lf 3252619) (lf 56628540137507))) (node (node (lf 40133852274697) (lf 1532083) (lf 106390194929471084095537232) (lf 3539287)) (node (lf 47832446984211) (lf 69823350956091) (lf 7449976939) (lf 47832446984211)) (node (lf 35736342749213) (lf 8560262142083443769540) (lf 1728691) (lf 35736342749213)) (node (lf 57727112241161) (lf 9076798002144061571222) (lf 3326223) (lf 57727112241161))) (node (node (lf 24740957888517) (lf 105015777091751) (lf 9445746396616225063072) (lf 3195245)) (node (lf 18143619768329) (lf 140200686117023) (lf 16175177963) (lf 18143619768329)) (node (lf 123705863905425) (lf 6241755205) (lf 1720445434923434046) (lf 123705863905425)) (node (lf 58827831877675) (lf 14564384969) (lf 3424553) (lf 58827831877675))) (node (node (lf 82209907429036952849055752) (lf 4362543145) (lf 61029942616103) (lf 3416479)) (node (lf 7969822186296669536392) (lf 141300197744817) (lf 140203907735787) (lf 7969822186296669536392)) (node (lf 11611185315) (lf 12396716473473078755344) (lf 70927023611969) (lf 11611185315)) (node (lf 7449468967) (lf 14967070875) (lf 3522875) (lf 7449468967)))) (node (node (node (lf 10000343173) (lf 62126769446953) (lf 12913153249393756520478) (lf 3539273)) (node (lf 10537345173) (lf 1581243) (lf 7584161833) (lf 117661166649416)) (node (lf 4228112407) (lf 127008023060679) (lf 9445818464107209818288) (lf 4228112407)) (node (lf 100617059377319) (lf 120960776290452) (lf 3375365) (lf 100617059377319))) (node (node (lf 92919001325701) (lf 12282388643) (lf 123710025212121) (lf 3318163)) (node (lf 100615582834835) (lf 69823350956079) (lf 16040960235) (lf 100615582834835)) (node (lf 53328528777241) (lf 8560262142083443753096) (lf 17114783927) (lf 53328528777241)) (node (lf 89464347826477860678582280) (lf 1777753) (lf 3227927) (lf 89464347826477860678582280))) (node (node (lf 148437157003280) (lf 9076653869361651925142) (lf 15772475619) (lf 3441009)) (node (lf 84628054252200188107210760) (lf 70922862583857) (lf 15906480301) (lf 84628054252200188107210760)) (node (lf 1335331) (lf 13758931085) (lf 9445881521099734106334) (lf 1335331)) (node (lf 129205167022243) (lf 15101272265) (lf 3195179) (lf 129205167022243))) (node (node (lf 14027202705) (lf 12416639145) (lf 1612345848116068390) (lf 3473791)) (node (lf 32437539397651) (lf 17248559281) (lf 140203907735727) (lf 32437539397651)) (node (lf 1384613) (lf 123709085524113) (lf 70926084087873) (lf 1384613)) (node (lf 12819226795) (lf 1810525) (lf 3440961) (lf 12819226795)))) (node (node (node (lf 13221666949) (lf 132503030849705) (lf 140202833862871) (lf 3342667)) (node (lf 1286293) (lf 1581213) (lf 15638257865) (lf 1835104)) (node (lf 14966595743) (lf 1646665) (lf 2023651) (lf 14966595743)) (node (lf 127005875364007) (lf 1761367) (lf 3482023) (lf 127005875364007))) (node (node (lf 756688309946753156) (lf 1351829) (lf 123710025179297) (lf 3490145)) (node (lf 100615985488019) (lf 69823216705591) (lf 16040943787) (lf 100615985488019)) (node (lf 53328528744465) (lf 1794253) (lf 1693423835615526968) (lf 53328528744465)) (node (lf 6789194545579406164104) (lf 5973401673) (lf 3490073) (lf 6789194545579406164104))) (node (node (lf 11678236816) (lf 1515577) (lf 15637979301) (lf 3375481)) (node (lf 119307280507029) (lf 11806492703664705568800) (lf 69826572574823) (lf 119307280507029)) (node (lf 11208532131) (lf 53331750395977) (lf 9445881518900173848766) (lf 11208532131)) (node (lf 1417261) (lf 1794139) (lf 3408183) (lf 1417261))) (node (node (lf 1812111379) (lf 101717107875993) (lf 8781695141208057757862) (lf 109961363914776)) (node (lf 981871590655615122) (lf 178125984563269) (lf 1144046262788374702) (lf 981871590655615122)) (node (lf 11611185285) (lf 1761491) (lf 141303419248833) (lf 11611185285)) (node (lf 16040583343) (lf 15101305051) (lf 3178821) (lf 16040583343))))) (node (node (node (node (lf 1335443) (lf 62126769446959) (lf 1008927827197264028) (lf 3227975)) (node (lf 15944596496403) (lf 864792845495894168) (lf 7584161895) (lf 109962437656616)) (node (lf 51129237069845) (lf 1679557) (lf 111225898279994892218925104) (lf 51129237069845)) (node (lf 30239724216359) (lf 14832787653) (lf 3162371) (lf 30239724216359))) (node (node (lf 40133852209157) (lf 132504104607889) (lf 1008928926708973726) (lf 3424599)) (node (lf 30238650343447) (lf 35738356244535) (lf 15638012073) (lf 30238650343447)) (node (lf 14966841503) (lf 99135754527523827993837576) (lf 2056371) (lf 14966841503)) (node (lf 1384489) (lf 122610110881943) (lf 3211535) (lf 1384489))) (node (node (lf 15944059559941) (lf 1396149973103861782) (lf 9445746397716005191840) (lf 3539303)) (node (lf 963870386419859607) (lf 106115691372703) (lf 62129722466349) (lf 963870386419859607)) (node (lf 123705863954585) (lf 5436448837) (lf 16846119099) (lf 123705863954585)) (node (lf 8560118009301034107016) (lf 6510288921) (lf 3178785) (lf 8560118009301034107016))) (node (node (lf 3288604689) (lf 3825655849) (lf 129757540286628) (lf 3539321)) (node (lf 6789122479188201341064) (lf 12953575601) (lf 13503584177088541573166) (lf 6789122479188201341064)) (node (lf 24741763391493) (lf 62127843385361) (lf 8658083905) (lf 24741763391493)) (node (lf 4228259887) (lf 16846135515) (lf 3359035) (lf 4228259887)))) (node (node (node (lf 2483101701) (lf 35737416605713) (lf 53332690001951) (lf 3424585)) (node (lf 10268876947) (lf 172627285327898) (lf 7047274537) (lf 1490998)) (node (lf 10478164982626875768844) (lf 179226167279687) (lf 132506789224625) (lf 10478164982626875768844)) (node (lf 56628540203047) (lf 14564237461) (lf 3285391) (lf 56628540203047))) (node (node (lf 40134926016521) (lf 1466531) (lf 106390194929471084095537184) (lf 3391835)) (node (lf 47832447049751) (lf 35738356211759) (lf 7315742763) (lf 47832447049751)) (node (lf 35736342749209) (lf 7969930299079227113608) (lf 1126035161941164210) (lf 35736342749209)) (node (lf 26940786647049) (lf 9076770979996205891734) (lf 3490065) (lf 26940786647049))) (node (node (lf 86321394720901) (lf 105015642742935) (lf 1892579) (lf 3309935)) (node (lf 48929945346057) (lf 140200551833775) (lf 15906726061) (lf 48929945346057)) (node (lf 123708011454617) (lf 15906513101) (lf 1720445434923302974) (lf 123708011454617)) (node (lf 10994520702001000833058) (lf 14564384921) (lf 3457321) (lf 10994520702001000833058))) (node (node (lf 10805715081) (lf 4362543129) (lf 57731273252903) (lf 3359103)) (node (lf 7969822190145161576584) (lf 12953526449) (lf 132507192090799) (lf 7969822190145161576584)) (node (lf 1351843) (lf 123709085556937) (lf 8657969249) (lf 1351843)) (node (lf 7449600047) (lf 14698569883) (lf 3350935) (lf 7449600047)))) (node (node (node (lf 11074084997) (lf 62125695639569) (lf 12913288357382577635358) (lf 3195211)) (node (lf 10268876933) (lf 1532077) (lf 62129453998121) (lf 126457259802696)) (node (lf 6375596055) (lf 14362935495) (lf 9445818464106941382832) (lf 6375596055)) (node (lf 127005875314855) (lf 118761350267028) (lf 3391749) (lf 127005875314855))) (node (node (lf 110511187370117) (lf 12282388627) (lf 123710025212113) (lf 3342687)) (node (lf 118207768879251) (lf 69823350956063) (lf 15906726115) (lf 118207768879251)) (node (lf 53328528777233) (lf 876621) (lf 16577781975) (lf 53328528777233)) (node (lf 89464347826477860678565896) (lf 53332287348809) (lf 3375385) (lf 89464347826477860678565896))) (node (node (lf 1302673) (lf 9076626847213796245654) (lf 15504007331) (lf 3457393)) (node (lf 84628054252200188107194376) (lf 70922862583841) (lf 1080994218401956012) (lf 84628054252200188107194376)) (node (lf 2617548835) (lf 15906611405) (lf 9445881521099734106302) (lf 2617548835)) (node (lf 837765199746654370) (lf 15101272217) (lf 3522861) (lf 837765199746654370))) (node (node (lf 7674638256168252833928) (lf 12416639129) (lf 13208364209916567142438) (lf 3506559)) (node (lf 50031738724379) (lf 17248559265) (lf 140203773485287) (lf 50031738724379)) (node (lf 11342749829) (lf 132505178546321) (lf 141304358904033) (lf 11342749829)) (node (lf 16040452267) (lf 53332555816989) (lf 3473729) (lf 16040452267)))) (node (node (node (lf 13221798021) (lf 132504104607919) (lf 123710025162911) (lf 3178833)) (node (lf 1220741) (lf 12953428125) (lf 15638257833) (lf 1884262)) (node (lf 10671579287) (lf 44535120453641) (lf 2023635) (lf 10671579287)) (node (lf 819750800968704162) (lf 1540282755513507910) (lf 3547567) (lf 819750800968704162))) (node (node (lf 900803498022609028) (lf 101167016476820) (lf 141302345474257) (lf 3514795)) (node (lf 118209782145171) (lf 69823216705583) (lf 16846250155) (lf 118209782145171)) (node (lf 53330676293657) (lf 1925325) (lf 17114816747) (lf 53330676293657)) (node (lf 8560118009301034123428) (lf 48934106505241) (lf 3522841) (lf 8560118009301034123428))) (node (node (lf 1187857) (lf 35737953558569) (lf 15906414757) (lf 3424633)) (node (lf 88520954929289) (lf 11806492703664705503264) (lf 62129856897071) (lf 88520954929289)) (node (lf 11476983971) (lf 62128917192781) (lf 9408965512754617893054) (lf 11476983971)) (node (lf 26941055131685) (lf 6376104027) (lf 3424567) (lf 26941055131685))) (node (node (lf 10134659219) (lf 12953526441) (lf 9076843046387410583718) (lf 117657945423896)) (node (lf 981886983952629915) (lf 178125984538628) (lf 1144045712696983726) (lf 981886983952629915)) (node (lf 1351813) (lf 1794259) (lf 141304291786976) (lf 1351813)) (node (lf 1450033) (lf 14832853149) (lf 3195205) (lf 1450033))))))
set_option maxRecDepth 524288 in
private def p2471822 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13bc28a478383da07a40d8476b814e1daa3c0c24303691dfe2ea85a688af14e422b819b08f51df615e854c8ef7176410c4779842604ec17144af859212ba3bbc1330e65186e012861a8eeb05940c181b08ee704ec2cb477188a6119a3b7c12f05b91db60db815703691dae15d82468ed304fc16e4767805604c406b476582720b72007c1b1001e06d23b1c2ad0cb51d8601881b28ebf04bc15582dc8b8f081415482da8287171c0a1475588221d523aec4d908f51d6e156854e8eb30ab4338475789ba152a3aac2c10a9d1b1e24584dd0d8d1d4e15687228e530604050825a8d77174c2cf86ba8e230ab40f046bb845606dc0da8163030208fc12b80850142034a34ac07f018919fe0fc81a08cfb05fc182466f8d760e7a2d4c2ad05b619bc3384325889e16a42d785070a0a130c26c846108f20bec18583248ce313742a6466d8b2e181c188466b830206ca334c02b027a035a0e5c031092e06da0adc1cb02b5198611780088cb7082416d465980620f143884657830e195a20ac6330829195e0c187368c9b034c2ed86f88c97178c324c6110745190e39b8187040206d231fc18302ca06ca114c057045101b6025836500d918ee29283948c6b18d434a867c8c6b0ef41e4867e8c630f1c1e1867c8c5f0eac1d68537063118ae228852e86a70d5c1a98398890314b41cc447d88fa147424040fb81f600222f7c3c30c75168e2f785a280ab18d402a40018c6a0002301c6350c0516d632d85b48c0f196c30346178cd6185a2c4c66b0b11184e335864c8bff19ac31845fb8cd617fa2d9c66b0b65166e334859a8ba717ec2e945d78bf6175a307c6610c1d0f8e33683e28b2b19b42ca45e98cda17a2036c63f00d9184631f862a8b9318fc30945a58cb21692009c659002516be32c86568b57196432145a98cb218420adc67102b512ce32484b28b4b192c25943e38c5e0f8a0adc5c902b501b62d7806c80ab16ac02a459b8b4a01522cbc5a900a9004e2cd80128b2b165c00945918b2a004a000c5910001197e12f87288c77124c31d41f783ee197a3a8c537062a11e22c4c58900011d3e0c581b28bdb17ec2f645e78ce2179a3a6c45302c11d2e05f82548e9314ec06082548dbb0f9c1f285588d2f134c23445c780aa169433485c68763134c0b8846887570eac28f83b08d130284124468780321192163c19504a50b1616382c500b91576152870a8ab7156c24c848d0d11156e343848f0d2d088e11186dc8a37157428d855a8e8f008c0d9474581420eb236fc53b0a5d197e25e81d88b0f19a42c380008c03196c30046278cbe198432a45998b32189a30ec2790dbd038e037801501c600fa19dc61d06751d0e38e86b105b91d0628f83928e7f0d9419446e184ae09540fc86e0837309440dc823e8e7b0824356473b847e14b41cb463b8ade0d8c29e863b0cbd1ce628d82528e6f029c051858c8e6b0644366471d8156091a2dfc3c50e3916e633085b88b3f167c2df4733842209bc39945a78b4e0152374c3c704de084439745cf8dd2173a2cec59d0b9d1cce2b886ac8e63065c129472f8ae604e435645cd8cc217321aac35508cd1cb624d84628e570a9412a4729854e062c38587278da206d2087c10f0b991c9605f82568e4704cc16e47218176095238fc2a504a51c7609a803101ad1c6e24f846281bf037c0de47198322094a30dc167036d163e19d858f0c350ae60c382b904891c5e29e80d10e2b19942dec63f0b790c1618284648e270f0c29e4711892e0d8c194470f879214f2386c44f0a6e0c5424e847e8e17062c1224709831612440d946238ce2188a383c30707251c162278301093a1192381c17706121192380c0b900b91bfe266845108c11bf604c83968df7089c10f805c8df30af412346f78602118237ac53b04a91bce22984628c2f185c19d46f182ea08fa257c53504a907962a186a283c310342a741d383c2079425781d28ddf14a41ca46ed85960b3402e46eb838a05740e345c38cda170a374c59d0cc50ebe18a8537075d1b9e1c083968dcb0c0423246df832a1b7c16282598a420962371c191046a0942370c11b00b91b7e16282508b8b167c2e246dd8436017236dc37f072918ee21985998b3218ea36ac52908a61b541cb46d98a660eb22e0c66b0b811b5e04980828bab19ac2ea46d581220022041c38101051a1614082830d091ae635c82da85bf19bc16f46d38d8a18e2368c6af0b95176e2ed86710b6d1b3e02a833b0b4e19ac30b46cd84a6095c09180c48d97148411f43858a520e14232463d8c7e18f2364c37d075d1b1e281854b0d8a194a35cc54d0cdf1ae433745e58b3e1792362c6710cdd1ab635682e28d870b6c356c6ad0a791686330865e88db0b742f885f50b4216642ed866f0cbe09142a6846d0a791b0623986410cb91afe206842e8d7b0df41d645df8cc2177a35dc6730cc2189a35cc6710be11a561e086948d6f0df41d4450b81220e041ca450983fe142c28481b102c6118a35ac129004603522d6c6090b2701542c985ac8d67134c0bd84628c8319c432046b18be21abe33885da8d5b197c087c6610be9042e087810b009a03d607a80f30b1b000402a85890cd6169a2c5c0010b1a162a2fcc59f0bf11866000833b0b16196c30c46ab831611ca1afc35f07f210ca354c3f7081610ba353c3b9078e19fa352c3010725) (q (ReplayFast.packedGroup 6 0x151c41f47ab8d8a1abc3d586f88fc700743f147fb88a21fea441c301094e219637288650f2122060cc825081330c2404c839a891313742448470803f007c004487f8a4a15142a3883f07250746104821303a1025e04b817f047d02ee34d80bb0d011cc613a87308deb09d437a484f8d5e1c72337c3bd0cdd20ee136883a8967131425941238246213a41dc5711075072e13881ca908715d442147bf87b21efa389c5730e251ece0a587b2908f069c2ad41f38a66211a0afc1f302bd21f624a81b490f7140c282834b06d51ca639480d48ee71724193456b825e1dca16fc03103690ab62b582ad05bd21e60c881be8f8f1f1c3ed487784c61a3a43ac03901e11cc629c873090e70a5c348475d8d5e1b142e7875d0a991bce0b786f290e31a3c13a868a90df09bc340486d89a61462310c031093206da2d1c5a30c41070601181c090d71144231486986021c14433c81f072d219604c86d490c714ac11f46718d8a19c2430c231011e08fa3a3c1630e8d0ede1db88248f571eac2a747898316173a3a2c5210a5a1d141234033801e00ca0f6c1ed048901ae23f847902ba1e22033c06700d520ae0b7800886670644152882a807700ec18084a706650a5e14b868c85330a64341485f86921aa4367432d8602128c19646e18a7602ec07680eb00de1b823f3c4a30fcd217609c885280d701ac218407b80f60e8a0abc15708e91e6e13e822b0f35216e31e86648f37026c378466f861a19ba33fc67f0f352166247885784121cba3c9c7930ced037605a80dd10a1215604b800890a709b410482e2909f213c11f4851847e1dfe0b7817f001107463bf81d086cb04dc1b245b18b0e16c2427c0570236039c426c0170081212e2b886a09093133c233471389321c4a37ec3090df9211e2a084230abd05f6184817d08cd05160a5814500b90006000864e908b18ac41f4843842a125a420c465107f0c1c1a1483d88a614ba234c30709aa11a241dc215092a1ab208ac11501a920e61528250906f05740cf483588660f7c20b44bf897e0582419c37d1065071624f81c4803b0e4c00e8394838b113c3ec87030fb501d60398075038920ce1e686a4807b01bc01e44cb86820ffa264c68d09a61a82202c30107350d26217834908610ffe341840507fe0d0a19bc4c9066e132a3cac40d0f2920c62b88211105f098c15382da80cb0194282482d84d21c72415c0a104a120a60558248904f0f3c4074825861a0e7a411c7cd04910206129808104a12086180837d01360e5a16fc2df0ce1207e0b7817f103b0e04004481b84921b440d9415f82be067a40cc22b04ee08fa40bc18903691c8629d8720902b0a9c3b248138a761ada408c07b0491203e04d87a2901b09bc16d47d1894a05d43e8480b81460922404c4cf09aa0d0a39fc02f0e7d201e32084748b9f0af412241cb892a1c3c2e781ca900b0c2424048038a2e0d3c2884801827a00ac06a47ff80aa193a3fec5230ab11fee26684628e2709b438947f989a213341a1475d83021d723fbc54509760a4a3f3c6f706020f643c747b3850a00e4073424b84d2092a11cc45904711e6612f87b28e6b001c39a406d826e01b23bcc4a70fcd1c3624e870c8e5b09ac3bc4711889e1cb211cc2390f3115b62b687108eb315ac3ac47258a761c921acc54506b105ce0b9823e8feb01bc02047f386020e5a3f8c30d0c460e8a3f7c1970a721eb2040c53b01011eb624f87ac8e930b143a4805c8fb71f6c01f81c28fdb122426e87bc86cb0d9421847eb86ca0caa259c4db039a12ca3f4c3810fb214b411f47b182c608fa38cc7b1074508d611a8718823f0e0403f83988103020408f417782ee071a3f3c1750dc91f9615e86708fc70e543f0c09300111f7e11b82c500ba02f412a43c5827e09ac1e2411f823e03123eec0eb002a03ba3edc1bf00e2070a392c2370e491f660bb825982d60022128c25904a11ef618683b7081a1ef22d4c56b0b510f1601883c501ad0d662a3834286ab0d641aa47d784e2062c3c247d5847e0a6c14347d3817614ec1e786c88f3b14e43ce46b389361aca3e8c22504fe06fa3e7c4eb08aa11ea059c0b301cd1c36227870d0f121d423e6c187030616323c2c0ab077e1e12369c54f0da610ba3c0c2650b3e174c3c080d48f97113c22981a48f93147c1cb4599824a0322207c5990859102e207840b0d9d1f1e00a801b03851f160c084768b3316641cf47c3813605ec3d147c186c610c23dfc3030df9125e1b184970a091ef623886450c220e7a2edc2490bb6034a3ddc0930f73027c00447b788a605bc3724735845e09d439a47b58d8a07821a8c35108d11ece38586b105c11ec630886448f5f062c3c2c30d0f091e8e11f873b046208bc3d147ad889e11fa3d5c0a1081218ba3d4c3c30e5d1e9e18083cd072d1e961ec83968f470c2400441d983e6057c0ec47698ada1da238fc1810e3d16b62398471031216b418740c38232030a3d0c18b0e1611dc3cfc5ab0bc10096012808901ad1e7613d82c504a609540ce87008f3708ac13b82568f3307540b04797815202942c6424b81560f0412587958bc61e4e30883a08f230c04232878f8a520e5a384c2650e111e360c581b48e1300c4248818b0e1218fc12481b502ce1e2e10587368f1307ec0cf478782f61a5a3c2c64b04910e0e1c182310a5d1ace22786b289df) (ReplayFast.packedGroup 6 0xc4423e860509b217ec2d9858900920bf4034804707ee022c009806100c610c2023c5ff0baa184c023861680d31b4c034842c808f0fec0238591020e0a340e981cf066e1692024c361069201242168137069a022c2c8458f84261e3220ac58f0829181e2c78632826302ac05385970c0e1a7a095c1830262195c04380d502561f32051c247048a028c0c1858891630f3c37e482380ee01723a1c02b10451b9625386e4858f14ec16282c70e91110e2bd8442843b0a9c3a141c382ea1fea0bbc1750506001401a8177012e070c10e81a4915f023c05a81b88def0a0c37b46b184be0a9c44786b10cb5043e08782de817b087c11386fb02ba0b1405e82508167010405948ad83020c2c24146038c06193a455c41d075105260a4815100b91e2e0c580310b0a0b7c31f816704021e2a221c37908861f12368c18b04ca16143688244915314cc20e8558914f026c14080ea90831fec420489b86fe0ff43524897845614e42974887890e1ba2430c13310a51926186864882bb05740d0437186e211323f7c7ef032e1c9418b46bb8d76199a1f8c20d07e11e2613387888453016c11443f18ac6072a1bac375065d0fbe1f783f10a5d1d3e1ba815108951cc6115849f02ea1cc40cb82e7037d1bde0ba88608de309c444b43eb829e03aa1c9c3e507d60e4a34ec3d51135111624e844f0ded0476222844d023a054402e86fb09e6145a34bc2650de1074610281d08b0b12443a7433d867a221a06fc28501bd15fe130869682970a140a543b1894a0ec2215c42b0afd160e215858282a710ac0a944078856101a1edc42b07b515f6215858486f710ac1bd44278856109a225c44b0d391126224869c888f111c34e4445888a1a72226c44d0d3905360a6869c82a3054434e4147828e1a720a4c1490d39106620c869c87fb0ff434e414f829e1a7221ec43d0d390f2e1e5869c87a70f4c34e43d187a21a7221fc43f0d391106220869c8887110c34e437986f21a721bac3750d390dce1b9869c887710ec34e4437886e1a7220fc41f0d391086210869c8837106c34e441d883a1a7221cc4390d390dc61b8869c8803100434e436f86de1a722bbc5770d39100e201869c886b10d434e457b8afa1a721ebc3d70d3911fe2bd869c87ab0f5434e435186ae0d4218ac537062a11fa412c4770f3e09223b9c3bd10491d7615e875c8dab0c041ec86d48c3b0c2c3b940df828a065406f861c914b08ac13a823e90eb08ac139823e8ffb128c3724509845e05a413f823e8297052c43a446b8ffa11ac28d81450a120be2434c3d910d106e611582770c3a1ecc0a282c50372039a3c8c45300110e161808791070a0e62451c01f072d22861328788913f0e043bf8384913b0e3c11f489b911a024c43448998da21be244bc4990e1d025e13b822b012d0b861e786e0840f081c15782e0875f0f341d7425987b20962098c0d701a604c439b4895862e11fa096c2ab025a0b723e2c2c505f10bb614282ed044602e412846718c821374243830d0f8a19c241cc05f00b91fc605280d28ecf0df429b852e833f07c40cf469f861e11d2321c5d30b3e1d9c018864301a519c63f880a10ac620e4338446b89ea0b2c28d400788d6001a30cc6190d3d2236446869e8ebb1d7434f47318e621a7a3f7c7ef0d3d21a6434869e908f11ac423406b80d61a7a0e2c1c50d3d1eb63d6869e8d671acc34f47518ea21a7a386c70d0d3d1f3e3e7869e8e231c4434f479d8f3a1a7a22bc4570d3d0c96192869e8ab711ac2ad47058e0a1a7a1d7c3af0d3d06760ce869e8327064c34f419b83361a7a18ac3150d3d13ce279869e89f313e434f44f789ee1a7a275c4eb0d3d065e0cb869e8a6314c434f45378a6e1a7a24fc49f0d3d14e629c869e893b127434f44a189421a7a0d1c46b0345068623581a089f711ac27d41a588d60692241c4830d3d11f623e869e88f711ec34f447f88fe1a7a23cc4790d3d13c6278869e88ab115434f444f889e1a7a18dc46b063513fe23584fe863311ac18c449b89361a7a255c46b0955224e11284a50a311d3e018874e912305ec228884880770f6401d4177806a05da442c37d079e0e52432c30107b2219236bc2310dad220e106861a8ffb14743fe467f8a66155a079c0f30519001e13b822b000e02d433f82548c8718fc321486390121dc238dc18b0ffd1866227871a82cb05940b3861881b30c240bf886308cd030e06c807f0185096644184a70e060962415c2110ae214f431385069047085c0da47ab857a1eaa378c76b10450b7e24882de8a8b1514442454d86ee145a15fc22b04ea1bc20f5c2bf051607ac2a6401b8036024c415466d87420e7c057866c90db129443640bf845602fa447c2a70e1505ce115827502e522363bf870491170464062410187020dfc080486b82ea12940e347ff861a123423a4115845609cc1294113822604523b7c7ff09cd1d2e38180088d2f0ac43b744cf81561a6a254c4cf10d508de11b874a82e312a40b883010d2d07060e080d4910f20fc443488986ae135a3cbc76d036a06243cb46c3842a1254361479586d210ca390c2a70d1d1bd60b2818502b5150e2a18690817f02fc37a46bf845609dc39043bb87761afa3a2c301094e05d4232879108a61eea30fc0ab07761e5438e459b88121d121b6c59b0c3e0db2443c4d108c1151e2a3852e910b))) (q (ReplayFast.packedGroup 6 0x14cc36c83a901420c2c412406180c21a8c1e882b30d2501861cf808d0502033c0a7803307a6062c247826707a20bb415282f903fe06d4011868901dd00ce10b80610066158c2b88501019e02340c5848f04ce069c12086930d46053c032828102360f5c14880a10192023c07880230e4e0922148c08d019e0f5c03080330ae21a4c140814f013603aa08dc05b059a08a408d406580c200cc2b88064806701840c5848f04ce0bb401981b5042a08340a5c68d00cb0a6c349403385da0184067808d0196062c2478267042e052c32e86630c8216bc23b80650a0a0c7c01985a310f5052e17680cf011a032c0c5848f04ce14f435586410ca60194281850506960c8c0a5421780c208543498061041a075614d868c82970dac2d1803280cb085c03240db8a521efc36a40618d42033c0308693011a0a040c5848f04ce0f5c04d87a3008e058c01182ed0365018634d80cf091e099c030814b0d320c343d04061811a026c06783d708260a9415982a70d46150c348806107fa10041a184ed0aae14743e4822d011a1a6c067826702960c243fc869909820ef40ea87af0012028414880da80c30f5c1ca86db0a3e155c27684f5068601841b84413819e15dc1e882b30d451046431868c87f70a0404d877f0e75033e06783b907860ed404683ed8d36208434c43d1873e099c385439f891e17842d586aa87271a6c4198698826f20d421840cf873e0bb4046818b091e099c29e86ab0ac215cc2b785650c8e19142f286110e16092415280a10316099c24786a10d261a8c140809b014e1a6c23584090ee61a641ec83010fce0e4c3fc40a7879e0df429986c90fe60c62046c18b091e099c340808d019e0f1c176839f0a7a1aac2b085730ade159432386450b3e17942e4870b04920a94053869b0d421a8c34c837d106614cc1e684a30fe61b7404987f90de61ee2053c0a70316090416f858503ce058c3c58031034e1a3426481370cd21fac04282fb08ce14ac3ea408d8316123c133808d08e504de02a877a819f1a0409b83c907a2062c24782670d361a6418081cf106610041a180cf0c8e1aaa067c4510bca174c12480cf036a06cc106816310921a3209bc3d10316123c133869b073e14f409b86ab06fa0f2c20e86470db2179434443d187a20c7418c848f03161a0417682670d3601a435186ab0c8e179412485cf0f1621ca176c48f05da172a1f5c3c907a31a6434d86a109460c040e788330dfe10041a1439f8316123c360408d8c8e17944144011802220442d8808c86e705ec34643698e26189c421430582fe1274182436187aa1a921a6c8910d190d2629d827c866f134c346433589ba15a432086c50a96122c26e836306d2103420885ac86231f3c2758537062e11f20b6c16d0d190c0e3f9840506fe0d5c1a142fd903a1f8a03ac51710060dec03a805900e61bac0d242f5857a0a2a0e2c3c1082602a43c9854e832f1fbc0cb81c485db190435542b181561922087c2050312043c2e3423786fa08da157c58b015e165a13ec3cb0d6d093e21983df086108de1e587aa835b1c6423840ed81d61fd4076416b845614a428f837d07020dfc3bf846308ce20fc180830900120c5c255819b035a1d320a6c16b0299086e1cc839b06fa0f6a10cc545108907be1e8841d11521d3c37641ed8d5e09220f4c303013e0e5a090c3ed0242109a0e9c37d07960e520e7c3d5113506ee15781ec83730ac4123414182821e52019c03310f906be04d839a835b12f4241414386fa0f3c317412b8ae62052044c6670b3e0354069865d0d5e1dac15c8249028602240954027804e00b439b41ab889e1194233849b09ad00460068011036506a624c82710ec106561be853b046e228a0c3c1ef03d220320c1c1630cd501263f180490735053622986e482970dcc1ea869d06360cb2093c1270299051e1eb83ea823711fc08d4145866a0f3418d41238af6046e0a482f881cb116425f852e81c30fbc1f940df862e120a06ec27704560f4c37040b984ee02e402d822b013608fc06e811b02460f6407540dd84a209540ae853880ef0de403b40db8122020a01cc1470071022e0c080da808f053c1eb80f08073011c01c827d01ba022c17c82c5049e026c3d940dd808e09f411182e7017209440dd809b01cd011e02380de81b70c341de87190ffd00e601c8195028a064406e827d01b61f74457800881b7037401c819501b6064405a885481b7051413e814b0e0203aa01cc22b04fa0bb40de8039058a094406d823e81bb0bd413e80dd038e038407281b8829b0f9421340dd894a08ac13e80dd095e10ac1eb4147915e1f6209bc5630d45041e115879c811709f40de80df00721f12034c3cb06fa14cc4554063894e0e12030c14d028e0172024c38106060022009c013057a0acc34882950d25011e10d8144807706bc10c81670c7e1622009c40d0aca0e74009826704d2011c18d81e10cde1a2c340803b0d31011e009826704d210341dc856503c219dc308839f06161a2c3408049089e127c37b81930e95004e20683b90aca187c023865d0a7a078433c86770bca1844122839f0302004c185846f00931a2c34087ad0506026c0ba86ca808f15943da40138306061c0c581810aca099c30f840d0772121424a8499035606a40d681e10cf219dc33a86c50bda175c308863d074202b4336839f0616) (q (ReplayFast.packedGroup 6 0x3f608180fc81ff040c07f411182221a0a064c0c90d05013e02786828857152421544bf8a92160a25ec5490b0112be2a484fe895b152427e44298a9210a2254c55f0d45122e2aa86a288ff1564351447d8aae1a8a23bc51b0d45108621086a288e711fc351446f89ee1a8a166c2cd0d450b2e16586a2859f0b3c35142d185a21a8a211c4230d4511ae27c86a285870b0c35142c985921a8a234c5510d45116627a86a288a713b4351444189e21a8a219c5530d45109e2bc86a2884b14c4351441f8a821a8a20ec53f0d45106e29986a2882714d43514323879a1af2154c2650c8509ae248878a821f09ac0874261877a19c2001c0030645097e12f82a8832f1e6c0cb421d84c2087214ec26d0d85098e2b386b883bb124c14e408d87b202320b6c16d03b905062ba81408257098c0954177894a05da208c2710c41100e2b3875287f7159c3b1433987b20ce2182c44f0609070e25281c287db097c447427984f21cc206cc09f01b1075e06681d682e7027c0b943eb87921a621e9c26d0d150d4e3dd835281bf113c34e80de83db02ac0f641af87ae06ba1e8c5210d0a08fa12cc0db04b10c8e0488322855714141b18698855300bc2c740f3855603ca102c20505520b621d9c15b02f90eb61a3836c867f106c35140c18a76030420f83ac867b0ff41a142a7867e0cf2122c2a704890ec62438732875f15dc35143ab839e0f5418084a30dfe0d0c19e85290231061e0c384e48753107435143a78a4e1ce2059c6fb044e02ca198c37f07ae0ff41ca4145828a0cc20afc15f098105460a88076873f1fe4350439d81360f5c14087a281db02dc07643938d36004c347437187ce0e62119c2330a8d0dae24c8698858f06443e3428584f20b1a08cc4010e0d031e27985108187046406181d3018d039e0a4844109dd00d6142803501e2039c1d38598802f14ac00b8686813b0274341433981361fcc40f8864864702d4076432186fa1e9a110c301039e088218fc6990fda1a6a04ac0950d050966180825901220e043d2430388061a0a176c6810e3a1a6a15dc22f10790a8e18083d901361b9c1fd42a190ce21d214fc7350f750a761b183c306550a6e1be83ae8523081440b4229810e1fc2110c16d08210296052808701a1085e0fb868a8373227423240af815e06e20fec4a50ff507de34786810d361f5c34c41f384ca02ac32641dd82b6118a046c08d0d1906ae0ee81aa82fb05f434641ef83ba08a20f1c7d50d19076e359868c83b3077444441d790da1a320e8c4a90d1905ee1d8868c82e305c4346417988d21a320adc8090d1905663e1868c827b07740ec41318f0e1a32096c1dd03ed014e0ee80528237077426b405183ba0142085c1dd03ad04260ee81da81f3135434640ef83ba0a8a067c1790d190336110868c81930a8434640a782ea1e8a047c1fd09f501a6116823e80cf1374019401f82de007a030c5f10cb50046019818b091e099c008853d076a01840338693111e0a9c35885dd0bc21abc34685e90b3a16ac2f88475061600ac0468699077a0c8434d865f0366032403484030d461a0c270812d051605640e8408d82f6026c18080db11220c0c23340678d02123c13380110a7a01841e386f107820fac3498393054e0854201879902661a0a030c267091e004429e80610d020b4c133848f0a7a00cc1e386f107820fac26e86990d360e4c35181cf0802033c1a1853f03dd01861da802b029e062c24782670502026c45380470f4602840118163103500ae1da83c307720fb2008c011005600ee14e86828057197413386af111e1a4a008c65d0cce17142eb85d300560184133848f0316190435782490142223c01986930502026c14d868d0022058c05387a30d360f6438d86988023032c0c586af0492028438582bb0b9e0ae42f381b10366056c046820b0046004425884ad01ce0a3c0f181290212042a015c18b0cba099c35785cf0d461a04077848f03161974320808f04ce1abc38582bb054a09242e782b9111e199431e86670ba6179c01984d910160f1c033851b081200ec15d85d30056046c2d3876f0b820ce425880f9051d019e0c582670cba1abc12480ab091e1904050870b054a00cc26c806708121a6c299855f0a4a0ecc185847480cf023c133818b0cba1abc40580ef0e160aec12482b9111e199c2e986930af200ec24786670cca18f4133865d0d5e023c1e3818b04920ae42e9864102361a82015c02b00ce1e0201dc6930316123c133813d019a01542d381b50366176401d820d0d1a0a7c341411b83161d0c3e0813081df099c32e86af111e1a4c133848f011e1974357870b05760a940c582490572199431e86670ba6190401984d900c21a0405583c7026a1a6c0f980ef0d4215e428d867f0812109429f84310df60d0c1ad84d10a290186133865d0d5e062c03040ef826a062c26d874306be04c43678363049d023e133865d0d5e1c2c152818b0b9e223c01984d9011e1a8c1338249019e146c20e84cf0d010236106808c811f099c32e86af111e062c12480a1011d033e23f8692811f1a4c0a783d7114d0236105876e80c3173c351403380c2033c047843900660234064c09b03a5023e1cf808d019e00cc1e9839d0316099c12480a107560c64032c31d07d90186067803300c2107404683d30316123c13380650a4a22a41cf855c80cb) (ReplayFast.packedGroup 6 0xaa40b3804d0b29041634e869907d6032c0c9868b06d61a3c134810507fa10041a183bf0d42158c29e865d052a0f921dfc49b0ff504160e980a38d360a54082869080171a2c3478269089e0f1c2b280130d3614dc1df8699093200c4378865d0cce199433186af0ba617242d7863f0556002c35080a30ecd064e227849f0e0605d413f8465020e1c143ed823f0372064c1c583910fc5077624a8269078e15bc29e865d0cce199433186af0b3e174c2e485af11060aac18281dd0012200403c8696855708342278699055600c432c84d9115a06d2208c805020d028e24d82a70eba0d64348400b845a041c348800b0df2173c15c80a30e6d05e61b98425089e127c381817903a20d0c20f837f07060aec004440b884a113c24f81750c32119423c8307088211bc08d43ef81be0584235810883b310041cc411f886a047c0ec43bf893a1edc386428d889e08b40f2876682bf113c24d82a7084a1104213815f077611ec23c848b00b2089c2508837062e108c4204265889e0f2c43f8766833314ec11582c50e92066408a41f385fa027c0244105857a099401883bf015607cc38e85dd0bc617a42de828d020a0352157c27104ce19ea056c0ad055d024604880b5028d0f9634783158d221abc3408269057a08dc17641f58ea207d418a81fb09590ee614a868b07670044348429b84fe1a2a11ac2c90469023e1f2808e83bb0284055829b0d3504360f281dc8097012c086437786ee0b32085c52b021613021c2c29904510506216814108150d9e34985730d1e205443942db816a1caa088c1b10e3e0b6a080c399020204421a2c46b09f9030e1e5840101850cf6212841d08de11f20cac3cb03290c8e04d83d7083a097431d40c387520c8c0618446853f104c14f88a486270a64348411f88de122a062c11f01890b0e01883bf0e520b7a13dc4b109cd0976200833c848f0a9423b4245854a11f40f288190451090e212841d08a907d625b84b50ea10776161847c837f0cfc26b407180e221320d9c4330891061620e847e82fb0b24209847c80db15941dc8271026a01b429e415f884a0b341dd8492825b14ac33e810680d315cc034825d04ee0a0c347868b0d62123c1048691053200ac397406985a601a41e982bf09e901a60af812d00d21a420afc3b507720f0c34d8699047e0df40f48106825b04b440c868e825b15cc008868b025a14f424682590d3104b62b980110d16197433386af0bf209144178831030207fc35084a5037d018e34c82a50d02033c0af868f04520acc0f2829702fa05d40a684a70f760e141a88063080e0fa41f28293025a12a20bec51d02ea1b9434c415f82be14743bc415f84ea08d43dd82be82af05d414b8229082609d445282350f7502c6058858b061a06140ab81b28263128c18081308257009438a853c820f08c433040a381560284121818b0146181434d829b06261cfc34c40cf845e08c4004817f0a560c242328485019e041c0fa852d03ba1ccc169822f046200240bf852b0612119c0af84cb073d033e296822f046200240ee8107045609bc116852b019e0c240be83b308ca0cdc26583fd090a212c29e86910d1e199c2fc812a84531c8434841f5827e146a0eec3b503d20faa085c22f045a149c290810b025a07d423e415f845a03ba083c22f046200243dd88048113091c05083230796159c2cd854e80d71094237841d02be120a02fc44f05f6126401883c9034e058c22e841100d618742e8400582fe027c0058031063a090413880cb076a069c00286f10ac215bc1e5869b042e02ac22781ab08ce0d54200834f00420114037829500be11243488409074218b42cf85e504521a5a002c20d02fe002c002803102b20b4c13886670cca174c15485c90eea06d40438587031617f422781ab08ce0d141a982ff06fa0cac0ee869b052a0d9c05580890d2103fe08380570a7209ec115809b0076214422780b50dae0fbc07f44938882109c23e446d859211cc17c426184c21a6a0a1c57107a614f205dc6810d3602ec0a14169882614ec18f406380c61b9422883fe82b3124c34c8487092a1a2c0ba870482ab04fc159856708d903c604d856704560b8434d856d0d2221cc42e8298804f02143dd80d701a2055401340eb82d221e200cc3d70a02026c269839f075613dc06c801902de0bf205bc2d309ea1e6c1e9401981361a641eb8567099a029c27b80d902b21a2c1e9816f001200641b58003077a14f43478667056601962fc865a80331a6c032843b06fa026c07880eb072e02dc00c800902de13da032c0650d360df431780b7013613dc00f8396887f1334288843f0a25146e099830284fb0ea420d827c8a2b08ac36f44ff877a1a6a27ec42508f913362668357067913ee34584f980661a3a27bc3d7101d13d643b8692859b0b34165805c89db0ebc27641c78a2e071c1bc803e89e321bc34944ef8af60b2417c81230876116423b44ed8826122a272c44f112d135e20982c908fd1356138868a8777107c20e8342818f087c063406d90b60eea017c02f041601b2250c4a10a990c8e1be83cb08360ea4191862e812b02544424327861a0efc19344d387fa1b6a268c4cb0db5133e25a81d888ab1154237848b09060ea418b4103881211fa047c48b011e11fa077c10301dd054e0818152880f040c20340538206014a028c10300a1)))) (q (q (ReplayFast.packedGroup 6 0xe0440e877f0612113c1158539018e027418180b50a4a019402681d3062e0afc11f804506aa013c0d5846f09060674126805d084212a2022c309004201140378057020102d62728399083a20fa051c41d02d618aa03cc83f068603e4233404d888a1c1424e87b7060a0dcc40e84e506a612e408d400583b6126c1158539089e05bc0cd845702c20efc42084f3000a0422014c001045614e413980290592045412a819b009a025c05a8008809b08ac13981d5005214e416481150336013434c819d04f21a2c03286a1041a056412a8681018615842b7833d002605241a1883f08da1eec20081ef10ea0654062402984f21a2c01d827303aa14e401486a102b208342b180a30d32030c03c8680818709c41f580310d761bc2051c6a102b2113c1518301088a127434e87b7060a1a040fa8009103a1a6c049839907ea01b2014c2790d1600ec29c844f09360a9c02f8089005201e614a80fe80531a6424d822b04e6075413c8539089e1a041f5806b052a01e40b7819b08ae05841df802881130c240bf846480f3126c29c80090086014c03c819d02921f7c113807680f314e42278725112901ae0188271093209cc1158565026a1bc4333859f0ba603542df80a1010a095c0c1887480bf126c2278301088a1edc18287f9001220740498371070501361158065088a0c1440e84e506a6107408d402989e60422009c473083e06fa002c37f0465000622780050d1e1a0402f80cb0d161a6413380010d26004c350884b042a00a4212804d064601ac3488229105e0a742f883bd0d5e1b1434d80890ecd01ae191809b0662109402f868b00261a8410a884b01961a6424c844f045a0a34297869b062e0e041de877f02860a7433182a50b5e01ac261850309b211f423c84a908b610e40d7406b889e119c035883e809b1a4c350821510961264133857d0e260f0c1b4866709b217e40268857105e0c4a026c09b06e6091414e40298d26212c350868100be1a2c13380cb0d32026c159804d07ae0cc403c865b0be20a741de869b06fa14dc11b86fd00520e5a03cc2b3042a099c34c82970d2220bc14e85f1077a08dc34d404d87860a72009c05f0d16032c34c84990d1e099c04d81db0146030c2b287130786004c32e88570d360df41e785370f561bf41cb84d100531a4408382188003032c34c805f0d16026c347844f03aa0a0407086a1041a03b42128001064601341ce4001841a126413383c306c615bc29e86670cc6174c2d78775092e141c26184c501b2041c11f816302de06dc3c18009005213a403c800081db0a0402f868b01961a6424c8267013603b41ce8047028e058c01180a1052a06dc44c869081db158c02f868b01961a6424c826701360f0c1b180130a7a1a6c331837d079e14dc413839708ba0c92070c05f0d16032c34c84990d1e099c227849b02be028c009856507861a6c29e8537052a19743ae86908197026c43440c3884a113c24d844100ca0ce423c852d046208bc18b88b10011028e04d83310d3a0f5c02f844f093621040bf816f05fa097418884eb033e10fa02fc09b089e127c381828302ea1bdc330823e809b05fc0b7881d047614ba005c3cf01d90016065868f000a1a4c067804d0016017c143868b0412019442586a102b2028c34e83eb0d321ddc0e5809d0f610196212844f0936110415383bb08f21d9c29783170702223202fc44f093e05d420584650e0a0c5c18383bb0ecd002e02686930d1e09a42b382b300be1a2c005869d06d60fac29e80650ccd017e34786930566159c0678269089e127c0ba861908ca1c1418383eb00be1a8408d8159097214f43b3865d109e1a6a02fc68f00be05d438286190d260acc2b380cf04d2032c26680c302660b742f886af062a0994416869a818705d430c868f00be133428087050d260acc2b38269019602740e982990d360bb434883e50bba177c10e85f10bd219cc0e2813b05ea1df40f58055039a193c0c3405f82ea113c24f8465060e1a4c1598567019e09a4009869b0a6e1d9c1ac86910ed21d742f8404d8d26033c34782690196076c1b980c910961a84382813302b20fac34c853d0cce17e42cf8207004e0a5c0f18691080605e2002c68f0196113c0ea803b03261a2c026842502be1a8410680a30d3a11cc34c800502fe05bc02f81070012207406380e1012607641a1400588e6032c0c9815f084a113c00285270a5a041c184809f08ce120408f8396800b1a3c2278425052a032c0c9868b0d3a1a6401883eb08e6057c3508269018e0014042809f01260024070834301861a6c05585db03020fba070c425089e1074121846f067a1d9c0c0848b054a1a6c204824a800b113c21280c70d3a1a6423980cb03261a2c11f82ef05ca0bc419e8343107e0d54200846707360e641a780050a4a112402183450842208a063c41f067e0ff41bf80e0814712542128269089e0f1c2b7853d0cce199433185d30b9216bc155849d0f6e0c14096881d03ba14bc0f28690809b032c0c9868b00761a3c005869d0d3201340b183f10d42028c24d844f054e15ec0bf816f0012024c29b83cb03a6134c2668343018e20dc3e7404d8196064c005869d0d320fac345836b00761a3c1348105010a0134350856307e214f40b382a90ccd01360428031089e126c2bd871108ca133417d838f023a0d6c19586150c1a) (q (ReplayFast.packedGroup 6 0x1f443454035818e002c139853b00d61a2c3e8822510d60afc0c8801505d602fc004402f8502006c05982f8803b0ff41f9400b803a002c0178035034e11cc0a7828100360c8c04d839d07ae011c198816f02fe01c40208073103a08ec17c844b072e11a4422400b8d1e0004017803504ce006c0d383b90ac2026c34c83c3006613640c58281003a00f40b7817f04760024005869b0f5e1ffc05086470106179409082470e1500f6413823f0a42149c208848b024e11f201ac02f05021a2c0ba84f7005e007401a82810d1605d401d86f701761404169809b0a120f443f4823f0012149c20880d9007a0d4c2034035805e007417582f703aa0a0434586f702ea02ec28082d3013614241e8823f0012149c20880d9006a133c254402f8d1e000400d8045003a00bc18c827d03ed0116000801d005e031c0228681003601bc18c868b04fa000424382690d360c340558785030201b4152804d09b206b2036c0ab0c9620b2026c27f02ea11cc23b840908420e94111862d037a0be42cf86b4808b1a8400b868a805f000400e8045034e0abc017856f077100be3408001018e1f5c026803309b2062c00d86310d36106c086869103aa00ec09a806d0572092438485cb0ba21bd42de802f004a1cda036c001006217842f1859d0b7a09ac06a404d884e1a82022c681000201142b7801b0c62121c134853d0cca031c1b182b10c7a197435785a1003a0a54348876b03aa12cc01d8135049e0d7c3038136808b000400e801b018e1a8421386810d160a6c1348175000a1f44112818100ea1e1422c869b0f96069420d846308ca14243fc838b0089005e213801b02ea09fc002822510d6013409182f900b2038c01f8017047d0136174806c803b000400e84dd09f2013400e82810d1605d427b800105021a2c0ba801b104e0c7a026c68f003a031c00084870ac61a0414a82690e1e1a4432e86c500990076063868f003a02ec00082950d2212440c581a70502099c1dc85650f1217842ce809b073a1d1c023401d8d1e031c00e81d50d020abc14a80010316031434840c780361a6200ec00100361a8434c868b0d0212340ba829504fe00140fe87d1044a0fac1348691030202242e787850d5e1a6c32e853d0ac215941e5837d038e10fc00e408981120002062c8a1057a17742f086d10bd2167417a81df05bd02ee00082810d161bdc0ba86a1000a05dc3c880090136029c11781b8816b00042068623076d023e164847709ae114c291883f08cd01be000831904fa18d2036c22508e60b341bc88930a2e13340d9406580020c34207836500bb0fdc1fc86ce807b00041a0808e80370a8c000801b016a11cc3408301039e0f5402e806f06361a6c345803d078209c4200834308a210740328085013e024c1c48107001214bc0b7841308ce1a3c25d84b5031602ac3a681a30bb60b2c011806c816b0004340801b06020eac1ea806f0d421a2c26e84870ac609c427d81d50542083404f8093001205bc3b884c30a06194c32a86c70c821684204853d078211c434d830b102502260fd84ae80db11dc21b832e80cb114418087f30f9214b41c0877f08ce08fc25a82e508f900f6239806f07aa073c18083610e8210140f985290a5a14941c0877f013e1dc4032803d06de0d0a01ec32f007a1132032c001097612d40b0817d08fa0b2c0d1405d87aa0df408c81cf08e60ea420d874f06860b340c2401b8546000401d801b06361a0434d86a7026a01bc3458271091e0224139822b03aa017420982c904a609540c0806501420a5435086910ade083429e87170cce19942d080870ba618f425981b10d520d7c0b2405d800209c42478301026a1594206806d0a7a0fd432e86670cca167c31e843100ba0d6c19a80230d42035c251832d010a028e44f83988113000434582710d3600ec18081350d1e13ec1c9818b0156136404485610ade1a8425182490bc616f430880d50742008c204814506ee11da044c001031609c4247853d03da1972037c27f00bd019600084a3084e1edc0d0805900b607c40a982f880bf05d40a687790a561eec11f405d80020c04206843106b60cd40a284a30d41006e01d80570d160004180837d10660c8400d809f01261a3c004879102de1dc43fe83570d42101c03383e708360aea02bc3cd0e89006e180837d10660c841e681e901261e4428a83e7080e1eec1ab801b0ee1013e1ea8303013a1012026c7e50001011620f82ba8053026c1b98818800b12943504001800214e411580290d26001403286a1009a212c34c806f0d16028c22785390d260014115806500ae0134037804f0d421a2c10a83d30d320564425868107d6072c01886f10eee058c33386650cc6174c2e485af036a0aac0c0804500ba0582027c3730456013a002c693045614e42b380050d42013434c806f0d160f4c02f80890d02028e04d809704ee0b8440c869b02de0ef400482db0539022634c81590ace0fac37887770cce17e41fd831280bf0dcc02f809b1031017e34586930d0203241f58133107500162b38539089e126c0ed82a700be0014044869900de207434583d309ca12641ac869107f617c42fa86c50b421d6c378853d08120ef405d406f84ea065a02ec09d0606074c14c80df08d611bc0844057889e107c1bf8896809f056c0518078808b113c1158539018e02741818299016a) (ReplayFast.packedGroup 6 0x4e42b98699091a1c3c3d486670cca07fc101820f0bf2167c31e80410f76009c347887101d5010600580150eca0a940ba80cf0272004c11f887101de15fc0f285930c6e01041fa8351080e10bc1ee83e9082e0a4c055813d0381010600981e504360c2441f837f0db60f6c20d8423057603ec1f9403f910e000201ec859000100ee18e8015006a15cc0d3805700be018c34d88710eca17c4357882c8073000400a8573006a00e434c848d0e1e199c2fc813900260b7415281570016000400a8573091a1c3c33385f902720b743d481e70ba6167c32e8641078e1a2c1b38031078a1cb409582410226035404385970b6a02c201cc035002a0f1c09c831d02621a8400080150ae6121c29e86670bf220ec16e80630d1500d634080010192027400a8573078e04fc0178699003e0ec4350402f8002123438786670bf2005416e88530d160afc1c2401f813a0c0425186ff0f6e0ffc0518048803b0f543a2401b86e60c040e783d504420d343dd878f00f1005e094844a802700043408013002e006c00a826f0ace04cc35084dd090e084439986e905c60f241e082630be217cc2fb82b5056e190436285c30b5e11c43ab85050a060c3c1a584c50c1210542c983df07c2012a00dc001002e004c340814b0266006c350868b042a0ab4439401b80021a040a5856704de004c3508487003614f41da874507d5006e000865d0d8a1d6443940178002032400986810d4200541378211053216a4348401380021a0400983ab07d6005413785670036156c29e86670bf21a2c00b83fb0d22218414c40178d0209bc00b80c88037000400a85670d0209bc00983ab07d614040ba80050d32123429e865d0cce17e400e8275003500762b3868104de1a3c1f282b30e460a6200dc2bf058e1eea009c681002a004c00d80010d0209bc09f83c70aca1a2c247873c80371a0400a801304de159406481310d321a2c37886670bf2005e20188728027140400280130002069c137813f078e159400b80850f7602743db8699091a14f438b87a90cce028410185f90b3e1d9401382a50d1e21c43714017800209bc1e382bf02aa1a3a009c00b097e004a00ac00b0d25004e0008501000a0cdc0eb817b02ea03340b8830703fa14441bd8059095d002e00b80150016104c1398013003a0afc11a87e0802b0004340800b045609cc00d869907d6007400a86a1003e1a2c0ba8295057e1a440498791001206440b081c9005e1a6c18684890c8e19142f6861105160ccc1d1402f801614ec01f401f8002158c00d8699001609cc01a86f10a76098432e401d80ca002a00ac001003600bc34c857b002a007c34d830d0d161a0426a848d0076010c01c823d01261e44004803d0082011c0ff86fb05e600740c082df100e172a00ec093005e002c11e857b0a0208ac13986cd074e0944040851f024a0074022839f0722119a023c02f0af6002c139804c807300bc2bd800b0076075443a816f00122074029805d0072100402340538002002c13980bc807300bc2bd800b04e6017417c84cd08020ff40738342803f0004017857b001600ec13981d500360c641be83490796030420c81190df601c402980430072010421d82f8802f00bc005827301360e741eb8091003e0a82009c001005e006c18c827d0026002c209822b04e60b2412a81d5002e024c34a888b03de11b200bc001001609cc11584130592094c017847310ea05bc0bf815d103a07c40fd846d08ee10ec21e839480270004280802f002e002c209822b04e60b2412a84730026006c18c827d00e201ac11e80930d2a1e444458421108211b4286808e80e3002c13987f901b101ae000800b04e608ac20982c904a600bc239887502de057440e821f09de0172032c17f013e21d201ec03d03a901760058875005e09cc1ca83990886117422f8518809b048c17c888b1101011e0298040808b00bc005822b04e6111c22481b90a1e110a020c02f00160b1417382e900ed00e6017800b04e607541be83cb0fc6030408c81990df6014c0a8402f800200e4005802f05921afc34d80c7082608ac13982550142022c08a4039805e00ec0058413045609cc1648255014204540c081d5003618c414a86810d321a4409a80390d160afc11a807f02e6002201cc001091a00c413880d50b6e16ec2f386f50b3a06a40da816703be080410580f5051d00d60008487001609cc0ea801b041a030a017c0010082002c00d8035018e0f0c13980390d16211c01d809704561594022869b081a0c343f687bd0cde1a8427184e103c20a5405a82a50d22182c31c809b05821cfc428885f025200ba022c0010016006c18c87d3006901060008035018e010434d82950d22158400580390d16006c42387bd09c2138c186840d078600ec33780b50ee6182c31c86250eaa1cfc032805d0b260d7419d80f707c5010600582eb0d7d00f61aa8052806b006c3188035007a1a840208001018e00ec005801b0d0205a4035868a80830004005801b063e05a401fc00b04560a1402c82bf052a05d40ea837d02e6024c004819101ca04243a6403d8076159400580c70d020054345806b0de214ec32e80b50d3500560058273003605d40fe87d1044a129443582bf0112005428b8073007d00d600d86310856000401d8565018e1a0401a869b081a1dcc31486230b5619743ff86f10302))) (q (q (ReplayFast.packedGroup 5 0x136426e84df09b6130c26384510c7a1074085846102820e1c1c6869b08360032013c00b0002001434980c901360c043d283810efe01a200fc00b00020014349868b02ea01a200ec005000200542b980c901361a8400f8699091a004c13687130412197433386c50bf2174c00e868f00220c4a00ec22b0039009600280010e26199c2e985f90cba1b1432080c9041209b4246857301360254208869b061a0074347818b08e90076002809b04ee2064078841302c60442009c0130d15006e00283d90809004e00080050d421bdc0bb82830cc22142006c845072d001600584f10d02001400a80cf001a0ed41f583c1039e1a6c009841b06fa04641a183bb0c5500360008015005e006c09980cf000a004c012800d0d16123c10486ad003a0c6434c827d00621a6c1868027082600e430a862d0c8e0c9c194877307461ffc1a38117014206040c4825b06da0b3c1688838804f07dc000401d8756212a006c001002a00bc0998005002605d400e831904fa0a7c34c869b061a1a3c0558785074606340c7862d0b3e179405280d501a202bc016800c804b00042438776801b00342c6401b800200540178133000a004c00d831900de09f434c869b091a0c34013868b00620a5c348883b007600d42f885f50b721734307802505220c9c194834705fe180c01e403b80020054002802f0266004c00d806f0d320c6413e869b004e1a2c10b82970d2200ec41d86a1075e13242098031091a0dcc15282d500721854316832705f6119c3b98523020500d60008015005e04cc013868b000a006c009831904fa0a5c348820500de20ec34c8031091a1a6c16c8213006a02a407980d50b7a17aa01ac00100620c342cb80550c02193c01e85b70c16009401a403d8002179c320803d051500ee000883b00620c34246870f0d5a043c3338665042617e42e4875f064e0eb419440278002001400d869900260c6413e869b061a01bc1b98015053e0a5c013402f800200540028013013a0c0c064804f0532074c03786990d221a6c246830d004e104c15f868b041200c401785710076167c2f685d30072186c148876d027604bc16b856b0b261e5c2c5865101a601ec03e8629051216ac01ec27b08e100ee0008015013a03240028013009e01bc18182990d321a440e9869b091a0c3401382bf0d1600bc42580310c2a18b4323832705f60e6423887730a4a136420484ec8073000406785f90b3e174c16c82a5058500be0008031002a0824186848d005e1c3c08786670cca15ac2e985c90c02186c01ac32706520d1c17f40278d1e08a403640058d02000400a8035078e00e401e803f0d421a2c0e180050076) (ReplayFast.packedGroup 4 0x400280130136002c00b80070d1d005e00080050cce174c2fc865d0d5e00540078019042a15c41368009013600341eb818b10fa008c42981290d1203a2005c00b0002001433185af0cce17e400a800f003208542b880090026121c280800d01360cc41eb806709ba12f43478505017203741ad8429002e214a004c001000a004c0078501013600340468373003e12ac0e8825c800f025c40c841302de001c00440198d16004e002809b001a0f5c00e400f801600040028013034e026c00683d70d2602dc35083ab06321a6400c827d0d360094007868f04ee08ac0018850801f000410483bd091e00cc0c587af0ffe191c2f285d30376097c3ba800f01590096002800100520a5c347869103160fb43cf87fe8033002c0008005001a1a8434980b70026159c00c82770d1e0acc008870b0d221abc0308296803f0014000800d06620f5c00d850b01321bbc255816d0011007614180a68027001404d8012801b0014005800d01361a4c09c801d0d16004c12c8175057e0a0c34c84f5047e17bc1fa8410803b002c0008005001a1a4c247826d003a00ac42b401d8016001400086930ae600a414b83b30d1d0036002800b00021a4c064809b003a15cc28084870afa007c0d3826d004e1a6425583c306c60094389836910560fd41ff84cb0cca)) (q (ReplayFast.packedGroup 2 0x9f427f4009800a000400780150ae20064001868f00221a4414c822d0026003404d833107ae0c0406d801b0fe6119c12e83810012207411c81a303f2016c07e87f680130004002809b06420c6c006801b08020c0400483d7006e00841ba805080070014009809b001a0f5c13b822b10a20e043f98002800f) (ReplayFast.packedGroup 1 0x2809b001a0f5c00087f3103e0022000c001001e006400a800700061a3c03384870026050c00683190d32)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471822 : (runProg 6 (evenMask 217) (s2471822,get4 s2471822 0) p2471822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h90 h94 h114 h126
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u106 := (R (R (R Z4138 u42 42) u62 62) u126 126)
  have good : Claims4 f s2471822 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1183,(R u106 Z2366 106),Z3635⟩,⟨(R u65 Z424 65),(R u90 Z1432 90),Z2645,(R (R Z3958 u62 62) u126 126)⟩,⟨(R Z651 u69 69),(R u114 (R u106 Z1752 106) 114),Z2859,(R Z651 u69 69)⟩,⟨Z917,(R u121 (R u106 Z2100 106) 121),(R (R Z3312 u124 124) u126 126),Z917⟩⟩,⟨⟨Z87,Z1221,Z2418,Z3696⟩,⟨Z493,(R u94 (R u90 Z1543 90) 94),Z2679,(R (R Z4163 u62 62) u126 126)⟩,⟨(R u71 Z746 71),Z1827,(R u121 Z2938 121),(R u71 Z746 71)⟩,⟨(R Z966 u67 67),(R (R Z2193 u41 41) u59 59),Z3341,(R Z966 u67 67)⟩⟩,⟨⟨(R Z190 u67 67),Z1341,Z2476,Z3784⟩,⟨Z538,Z1569,Z2748,Z538⟩,⟨Z778,(R u101 Z1901 101),(R u121 Z3143 121),Z778⟩,⟨Z1019,(R u60 Z2233 60),Z3443,Z1019⟩⟩,⟨⟨(R u7 Z336 7),Z1400,(R (R u114 Z2588 114) u122 122),Z3861⟩,⟨Z581,Z1631,Z2817,Z581⟩,⟨Z859,Z2026,Z3264,Z859⟩,⟨(R Z1097 u30 30),(R u37 Z2291 37),Z3577,(R Z1097 u30 30)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1193,Z2382,Z3651⟩,⟨Z451,(R (R Z1468 u25 25) u30 30),Z2653,Z3994⟩,⟨Z661,(R u114 (R u106 Z1758 106) 114),Z2889,Z661⟩,⟨Z924,(R u106 Z2150 106),Z3319,Z924⟩⟩,⟨⟨Z157,Z1231,(R Z2434 u103 103),Z3721⟩,⟨Z500,Z1555,Z2692,Z500⟩,⟨Z758,Z1843,(R u121 Z2942 121),Z758⟩,⟨Z974,Z2217,Z3385,Z974⟩⟩,⟨⟨Z260,(R (R Z1365 u25 25) u59 59),Z2485,Z3805⟩,⟨(R Z545 u67 67),Z1586,(R (R Z2775 u50 50) u62 62),(R Z545 u67 67)⟩,⟨Z794,(R u37 Z1907 37),Z3211,Z794⟩,⟨Z1023,(R u60 Z2243 60),Z3477,Z1023⟩⟩,⟨⟨(R u7 Z343 7),(R u60 Z1404 60),(R (R u114 Z2593 114) u122 122),Z3866⟩,⟨Z594,(R u94 Z1635 94),(R Z2832 u39 39),Z594⟩,⟨(R u90 Z892 90),Z2031,Z3272,(R u90 Z892 90)⟩,⟨(R u7 Z1139 7),(R u101 Z2311 101),Z3591,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1197,Z2392,Z3656⟩,⟨(R u106 Z470 106),(R u94 Z1481 94),Z2657,(R (R Z4063 u62 62) u126 126)⟩,⟨Z700,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2907,Z700⟩,⟨Z945,(R u106 Z2161 106),Z3325,Z945⟩⟩,⟨⟨Z161,(R u121 (R u90 Z1271 90) 121),Z2460,Z3743⟩,⟨(R Z519 u3 3),Z1559,(R u37 Z2716 37),(R Z519 u3 3)⟩,⟨Z769,Z1867,(R u121 Z3036 121),Z769⟩,⟨Z992,Z2221,Z3412,Z992⟩⟩,⟨⟨(R Z297 u69 69),Z1388,(R u121 (R u114 Z2519 114) 121),Z3825⟩,⟨Z569,Z1598,(R u114 Z2791 114),Z569⟩,⟨Z804,(R u101 Z1936 101),Z3256,Z804⟩,⟨(R Z1046 u5 5),Z2254,Z3514,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z366 71),(R u60 Z1414 60),(R (R Z2615 u49 49) u59 59),Z3881⟩,⟨Z598,(R u94 Z1644 94),Z2837,Z598⟩,⟨(R u114 Z903 114),Z2051,(R u60 Z3282 60),(R u114 Z903 114)⟩,⟨(R u71 Z1161 71),(R u101 Z2322 101),Z3614,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1206,Z2409,Z3665⟩,⟨(R u106 Z481 106),(R u94 (R u90 Z1532 90) 94),(R u60 Z2667 60),(R (R Z4112 u62 62) u126 126)⟩,⟨(R u71 Z736 71),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2911,(R u71 Z736 71)⟩,⟨Z954,(R (R u106 Z2168 106) u122 122),Z3333,Z954⟩⟩,⟨⟨Z184,(R u121 Z1279 121),Z2464,Z3758⟩,⟨Z525,Z1564,(R u101 Z2734 101),Z525⟩,⟨Z774,(R u37 Z1885 37),(R u121 Z3040 121),Z774⟩,⟨Z999,(R u60 Z2229 60),Z3434,Z999⟩⟩,⟨⟨(R u71 Z321 71),Z1392,(R u121 Z2532 121),Z3830⟩,⟨Z573,(R Z1627 u30 30),Z2806,Z573⟩,⟨(R u1 Z817 1),(R u101 Z1941 101),Z3260,(R u1 Z817 1)⟩,⟨(R Z1072 u69 69),(R u106 Z2264 106),Z3550,(R Z1072 u69 69)⟩⟩,⟨⟨Z387,Z1425,Z2641,Z3886⟩,⟨(R Z621 u5 5),Z1657,Z2850,(R Z621 u5 5)⟩,⟨(R u90 Z907 90),Z2057,Z3299,(R u90 Z907 90)⟩,⟨(R u71 Z1172 71),Z2344,Z3619,(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1184,(R u106 Z2368 106),Z3639⟩,⟨Z436,(R u90 Z1434 90),Z2646,(R (R Z3978 u62 62) u126 126)⟩,⟨Z652,(R u106 Z1753 106),Z2881,Z652⟩,⟨Z919,(R u121 Z2109 121),(R (R Z3313 u124 124) u126 126),Z919⟩⟩,⟨⟨Z141,Z1225,Z2420,Z3716⟩,⟨Z496,(R (R u94 Z1550 94) u126 126),(R u114 Z2685 114),(R (R Z4167 u62 62) u126 126)⟩,⟨(R u71 Z748 71),Z1836,(R u121 Z2939 121),(R u71 Z748 71)⟩,⟨(R Z968 u67 67),(R (R Z2194 u41 41) u59 59),Z3359,(R Z968 u67 67)⟩⟩,⟨⟨(R Z191 u67 67),Z1358,Z2479,Z3789⟩,⟨(R Z540 u67 67),Z1583,Z2753,(R Z540 u67 67)⟩,⟨Z782,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3144 121),Z782⟩,⟨Z1020,(R u60 Z2240 60),Z3452,Z1020⟩⟩,⟨⟨(R u7 Z338 7),(R u60 Z1401 60),(R (R u114 Z2589 114) u122 122),Z3862⟩,⟨Z583,(R Z1632 u30 30),Z2824,Z583⟩,⟨Z864,Z2028,(R u60 Z3269 60),Z864⟩,⟨(R Z1101 u30 30),(R (R Z2299 u41 41) u61 61),Z3578,(R Z1101 u30 30)⟩⟩⟩,⟨⟨⟨Z35,Z1194,Z2383,Z3652⟩,⟨(R (R Z463 u26 26) u42 42),(R (R (R Z1469 u25 25) u30 30) u61 61),Z2654,(R (R Z3997 u62 62) u126 126)⟩,⟨(R Z675 u30 30),Z1765,Z2892,(R Z675 u30 30)⟩,⟨Z926,(R u106 Z2152 106),Z3321,Z926⟩⟩,⟨⟨Z158,(R u121 (R u90 Z1265 90) 121),Z2435,Z3722⟩,⟨Z503,Z1556,(R Z2698 u124 124),Z503⟩,⟨Z759,Z1844,(R u121 Z2943 121),Z759⟩,⟨Z977,Z2218,Z3388,Z977⟩⟩,⟨⟨Z261,(R Z1366 u59 59),Z2486,Z3806⟩,⟨Z546,Z1588,(R (R Z2779 u50 50) u62 62),Z546⟩,⟨Z801,(R u37 Z1908 37),(R (R Z3232 u59 59) u61 61),Z801⟩,⟨Z1028,(R u106 Z2250 106),Z3508,Z1028⟩⟩,⟨⟨(R u7 Z344 7),Z1411,Z2594,Z3868⟩,⟨Z595,(R u94 Z1636 94),Z2833,Z595⟩,⟨(R u114 Z894 114),(R Z2033 u39 39),Z3273,(R u114 Z894 114)⟩,⟨(R u7 Z1145 7),(R u101 Z2313 101),Z3595,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨Z61,Z1199,Z2401,Z3658⟩,⟨(R u106 (R u90 Z476 90) 106),Z1499,(R u60 Z2664 60),(R (R Z4077 u62 62) u126 126)⟩,⟨(R u7 Z713 7),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2908,(R u7 Z713 7)⟩,⟨Z947,(R (R u106 Z2164 106) u122 122),Z3328,Z947⟩⟩,⟨⟨(R Z163 u3 3),(R u121 Z1274 121),Z2461,Z3754⟩,⟨Z520,Z1560,(R (R Z2722 u49 49) u61 61),Z520⟩,⟨Z770,Z1868,(R u121 Z3037 121),Z770⟩,⟨Z994,Z2222,Z3413,Z994⟩⟩,⟨⟨(R Z298 u69 69),Z1389,(R u121 (R u114 Z2523 114) 121),Z3826⟩,⟨Z570,Z1606,(R u114 Z2792 114),Z570⟩,⟨Z806,(R u101 Z1937 101),Z3257,Z806⟩,⟨(R Z1049 u5 5),Z2256,Z3515,(R Z1049 u5 5)⟩⟩,⟨⟨(R u71 Z367 71),(R u90 Z1421 90),(R (R Z2616 u49 49) u59 59),Z3883⟩,⟨Z602,(R u94 Z1646 94),Z2839,Z602⟩,⟨(R u90 Z904 90),Z2054,(R u60 Z3283 60),(R u90 Z904 90)⟩,⟨(R u71 Z1167 71),Z2325,Z3615,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1213,Z2411,Z3666⟩,⟨(R u106 (R u90 Z482 90) 106),(R u94 (R u90 Z1537 90) 94),(R u114 Z2674 114),(R (R Z4145 u62 62) u126 126)⟩,⟨(R u71 Z739 71),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z2935 121),(R u71 Z739 71)⟩,⟨Z958,(R (R u106 Z2169 106) u122 122),Z3334,Z958⟩⟩,⟨⟨Z187,(R u94 (R u90 Z1319 90) 94),Z2465,Z3760⟩,⟨Z529,Z1565,(R u101 Z2736 101),Z529⟩,⟨Z775,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z3041 121),Z775⟩,⟨Z1002,Z2230,Z3436,Z1002⟩⟩,⟨⟨(R u71 Z330 71),Z1393,(R u114 Z2579 114),Z3854⟩,⟨Z574,(R Z1628 u30 30),Z2807,Z574⟩,⟨(R (R Z833 u25 25) u49 49),Z2011,Z3261,(R (R Z833 u25 25) u49 49)⟩,⟨(R Z1073 u69 69),(R Z2274 u124 124),Z3572,(R Z1073 u69 69)⟩⟩,⟨⟨(R u1 Z389 1),Z1426,Z2642,Z3943⟩,⟨Z644,Z1712,(R Z2855 u103 103),Z644⟩,⟨(R u114 (R u90 Z908 90) 114),(R Z2059 u103 103),Z3300,(R u114 (R u90 Z908 90) 114)⟩,⟨(R u71 Z1174 71),(R (R Z2354 u42 42) u62 62),Z3620,(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1187,(R u106 Z2373 106),Z3644⟩,⟨Z440,Z1437,Z2647,Z3984⟩,⟨Z653,(R u114 Z1754 114),Z2884,Z653⟩,⟨Z921,(R u106 Z2145 106),(R (R Z3316 u124 124) u126 126),Z921⟩⟩,⟨⟨Z155,Z1226,Z2427,Z3718⟩,⟨Z497,Z1553,(R u114 Z2686 114),Z497⟩,⟨(R u71 Z749 71),Z1839,(R u121 Z2940 121),(R u71 Z749 71)⟩,⟨(R Z969 u67 67),(R Z2195 u59 59),Z3382,(R Z969 u67 67)⟩⟩,⟨⟨(R Z192 u67 67),(R (R Z1363 u25 25) u59 59),Z2482,Z3791⟩,⟨(R Z541 u67 67),Z1584,Z2757,(R Z541 u67 67)⟩,⟨Z790,Z1905,(R u121 Z3149 121),Z790⟩,⟨Z1021,Z2241,Z3458,Z1021⟩⟩,⟨⟨(R u7 Z341 7),Z1402,(R (R u114 Z2591 114) u122 122),Z3863⟩,⟨Z587,(R u94 Z1633 94),(R Z2829 u39 39),Z587⟩,⟨Z865,Z2029,(R u60 Z3270 60),Z865⟩,⟨(R Z1102 u30 30),(R u101 Z2304 101),Z3579,(R Z1102 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1195,Z2388,Z3653⟩,⟨(R (R Z464 u26 26) u42 42),(R (R (R Z1470 u25 25) u30 30) u61 61),(R u60 Z2655 60),(R (R Z4015 u62 62) u126 126)⟩,⟨(R Z676 u30 30),Z1773,Z2898,(R Z676 u30 30)⟩,⟨Z932,(R u106 Z2154 106),Z3322,Z932⟩⟩,⟨⟨Z159,(R u121 (R u90 Z1268 90) 121),Z2456,Z3724⟩,⟨Z509,Z1557,(R u37 Z2703 37),Z509⟩,⟨Z761,Z1865,(R u121 Z2944 121),Z761⟩,⟨Z980,Z2219,Z3390,Z980⟩⟩,⟨⟨Z264,Z1372,Z2487,Z3811⟩,⟨Z551,Z1589,(R u114 Z2780 114),Z551⟩,⟨Z802,(R u37 Z1910 37),(R (R Z3233 u59 59) u61 61),Z802⟩,⟨Z1032,(R u106 Z2251 106),Z3510,Z1032⟩⟩,⟨⟨Z360,(R u60 Z1412 60),Z2601,Z3875⟩,⟨Z596,Z1641,Z2834,Z596⟩,⟨(R u114 Z897 114),(R Z2035 u39 39),Z3274,(R u114 Z897 114)⟩,⟨(R u7 Z1148 7),(R u101 Z2317 101),Z3596,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1200,(R Z2404 u39 39),Z3660⟩,⟨(R u106 Z479 106),(R u94 (R u90 Z1527 90) 94),(R u60 Z2665 60),Z4106⟩,⟨(R u7 Z722 7),Z1799,Z2909,(R u7 Z722 7)⟩,⟨Z948,(R (R u106 Z2166 106) u122 122),Z3329,Z948⟩⟩,⟨⟨Z181,(R u121 Z1276 121),Z2462,Z3756⟩,⟨Z522,Z1562,(R u101 Z2729 101),Z522⟩,⟨Z771,Z1870,(R u121 Z3038 121),Z771⟩,⟨Z995,Z2223,Z3425,Z995⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1390,(R u121 Z2525 121),Z3828⟩,⟨Z571,Z1615,(R u114 Z2798 114),Z571⟩,⟨Z811,(R u101 Z1938 101),Z3258,Z811⟩,⟨Z1067,(R u106 Z2260 106),Z3519,Z1067⟩⟩,⟨⟨(R u71 Z370 71),(R u90 Z1422 90),(R (R Z2618 u49 49) u59 59),Z3884⟩,⟨Z605,(R u94 Z1647 94),Z2841,Z605⟩,⟨(R u114 (R u90 Z905 90) 114),Z2055,Z3284,(R u114 (R u90 Z905 90) 114)⟩,⟨(R u71 Z1169 71),Z2329,Z3616,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1215,Z2414,Z3670⟩,⟨(R u106 (R u90 Z485 90) 106),(R u94 (R u90 Z1538 90) 94),(R u114 Z2676 114),(R (R Z4151 u62 62) u126 126)⟩,⟨(R u71 Z740 71),Z1818,(R u121 Z2936 121),(R u71 Z740 71)⟩,⟨Z961,Z2170,Z3335,Z961⟩⟩,⟨⟨(R Z188 u67 67),(R u94 (R u90 Z1331 90) 94),Z2468,Z3762⟩,⟨Z531,Z1566,(R u101 Z2742 101),Z531⟩,⟨Z776,(R u101 Z1891 101),(R u60 (R Z3077 u59 59) 60),Z776⟩,⟨Z1017,(R u60 Z2231 60),Z3437,Z1017⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1394,(R u114 Z2583 114),Z3858⟩,⟨Z576,(R Z1629 u30 30),Z2811,Z576⟩,⟨(R u65 Z840 65),Z2022,Z3262,(R u65 Z840 65)⟩,⟨Z1076,Z2276,Z3574,Z1076⟩⟩,⟨⟨(R u1 Z392 1),Z1428,Z2643,Z3948⟩,⟨(R Z647 u69 69),(R (R (R Z1733 u33 33) u42 42) u50 50),(R Z2856 u103 103),(R Z647 u69 69)⟩,⟨(R u114 Z909 114),(R u121 (R u106 Z2093 106) 121),Z3310,(R u114 Z909 114)⟩,⟨(R u71 Z1175 71),(R u106 Z2356 106),Z3632,(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1191,(R Z2379 u126 126),Z3645⟩,⟨Z441,(R Z1445 u124 124),(R u60 Z2652 60),Z3987⟩,⟨Z659,(R u114 (R u106 Z1755 106) 114),Z2885,Z659⟩,⟨Z922,(R u106 Z2148 106),Z3317,Z922⟩⟩,⟨⟨Z156,Z1228,(R Z2430 u103 103),Z3719⟩,⟨Z499,Z1554,(R u114 Z2689 114),Z499⟩,⟨(R u71 Z751 71),Z1842,(R u121 Z2941 121),(R u71 Z751 71)⟩,⟨Z970,Z2203,Z3384,Z970⟩⟩,⟨⟨Z258,(R (R Z1364 u25 25) u59 59),Z2484,Z3792⟩,⟨(R Z544 u67 67),Z1585,Z2769,(R Z544 u67 67)⟩,⟨Z791,(R u37 Z1906 37),(R u121 Z3150 121),Z791⟩,⟨Z1022,(R u60 Z2242 60),Z3469,Z1022⟩⟩,⟨⟨(R u7 Z342 7),(R u60 Z1403 60),(R (R u114 Z2592 114) u122 122),Z3864⟩,⟨Z593,(R u94 Z1634 94),(R Z2830 u39 39),Z593⟩,⟨Z876,Z2030,(R u60 Z3271 60),Z876⟩,⟨(R u7 Z1137 7),(R u101 Z2310 101),Z3589,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1196,Z2389,Z3654⟩,⟨(R u90 Z469 90),(R (R (R Z1472 u25 25) u30 30) u61 61),(R u60 Z2656 60),(R (R Z4048 u62 62) u126 126)⟩,⟨(R Z678 u30 30),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2904,(R Z678 u30 30)⟩,⟨Z935,(R u106 Z2158 106),Z3324,Z935⟩⟩,⟨⟨Z160,(R u121 (R u90 Z1270 90) 121),Z2458,Z3735⟩,⟨Z512,Z1558,(R u37 Z2710 37),Z512⟩,⟨Z764,Z1866,(R (R u121 Z2945 121) u122 122),Z764⟩,⟨Z982,Z2220,Z3397,Z982⟩⟩,⟨⟨Z284,Z1384,(R u121 (R u114 Z2516 114) 121),Z3824⟩,⟨Z555,Z1597,(R u114 Z2786 114),Z555⟩,⟨Z803,(R u101 Z1934 101),(R (R Z3234 u59 59) u61 61),Z803⟩,⟨(R Z1044 u5 5),(R u106 Z2253 106),Z3512,(R Z1044 u5 5)⟩⟩,⟨⟨(R u71 Z365 71),(R u60 Z1413 60),Z2604,Z3880⟩,⟨Z597,(R u94 Z1643 94),Z2836,Z597⟩,⟨(R u114 (R u90 Z899 90) 114),Z2048,(R u60 Z3281 60),(R u114 (R u90 Z899 90) 114)⟩,⟨(R u7 Z1149 7),(R u101 Z2320 101),Z3613,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1201,(R Z2408 u39 39),Z3663⟩,⟨(R u90 Z480 90),(R u94 (R u90 Z1531 90) 94),Z2666,Z4109⟩,⟨(R u7 Z723 7),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2910,(R u7 Z723 7)⟩,⟨Z952,(R (R u106 Z2167 106) u122 122),Z3330,Z952⟩⟩,⟨⟨Z182,(R u121 Z1277 121),Z2463,Z3757⟩,⟨Z523,Z1563,(R u101 Z2732 101),Z523⟩,⟨Z773,(R u37 Z1876 37),(R u121 Z3039 121),Z773⟩,⟨Z996,Z2228,Z3432,Z996⟩⟩,⟨⟨(R u71 Z320 71),Z1391,(R u121 Z2529 121),Z3829⟩,⟨Z572,Z1616,(R Z2803 u126 126),Z572⟩,⟨(R u1 Z814 1),(R u101 Z1939 101),Z3259,(R u1 Z814 1)⟩,⟨(R Z1070 u69 69),(R u106 Z2262 106),Z3534,(R Z1070 u69 69)⟩⟩,⟨⟨Z386,(R u90 Z1423 90),(R Z2619 u59 59),Z3885⟩,⟨Z609,(R u94 Z1648 94),Z2843,Z609⟩,⟨(R u114 Z906 114),Z2056,Z3298,(R u114 Z906 114)⟩,⟨(R u71 Z1171 71),Z2333,Z3617,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1217,Z2415,Z3689⟩,⟨(R u106 (R u90 Z486 90) 106),(R u94 Z1540 94),(R u114 Z2677 114),(R (R Z4160 u62 62) u126 126)⟩,⟨(R u71 Z742 71),Z1825,(R u121 Z2937 121),(R u71 Z742 71)⟩,⟨(R Z964 u67 67),(R (R Z2191 u41 41) u59 59),Z3339,(R Z964 u67 67)⟩⟩,⟨⟨(R Z189 u67 67),(R (R u90 Z1338 90) u122 122),Z2475,Z3763⟩,⟨Z535,Z1568,(R u101 Z2746 101),Z535⟩,⟨Z777,(R u101 Z1892 101),(R u121 Z3142 121),Z777⟩,⟨Z1018,Z2232,Z3439,Z1018⟩⟩,⟨⟨Z334,Z1399,(R u114 Z2586 114),Z3860⟩,⟨Z577,(R Z1630 u30 30),Z2813,Z577⟩,⟨(R u65 Z849 65),Z2025,Z3263,(R u65 Z849 65)⟩,⟨Z1077,(R u37 Z2278 37),Z3575,Z1077⟩⟩,⟨⟨(R u65 Z415 65),(R u90 Z1431 90),Z2644,Z3952⟩,⟨(R Z649 u69 69),(R (R (R Z1737 u33 33) u42 42) u50 50),(R Z2858 u103 103),(R Z649 u69 69)⟩,⟨(R u114 (R u90 Z910 90) 114),(R u121 (R u106 Z2096 106) 121),(R (R Z3311 u124 124) u126 126),(R u114 (R u90 Z910 90) 114)⟩,⟨Z1182,(R u106 Z2362 106),Z3633,Z1182⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471822 ok2471822)
